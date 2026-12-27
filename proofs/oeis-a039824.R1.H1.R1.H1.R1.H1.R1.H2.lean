import OMAReductions.R_oeis_a039824_R1_H1_R1_H1_R1_H1_R1

-- Step oeis-a039824.R1.H1.R1.H1.R1.H1.R1.H2: hypothesis H2 of reduction oeis-a039824.R1.H1.R1.H1.R1.H1.R1
-- Credit: @Cameron-Lyons
-- H2 := ∀ n k : ℕ, 300 < n → 65 ≤ n → (n^2+35)/4 < k → k+2 < n^2-(n^2-n+4)/2 →     (P n).coeff (k+1) ≤ (P n).coeff k → (P n).coeff (k+2) ≤ (P n).coeff (k+1)

-- Source: https://oeis.org/A039824, conjecture of Ralf Stephan.
-- Credit: @Dugongue for the statement and @frido22 for the first reduction.
-- Credit: @HBreitkreutz and @csjune for the range reductions, which also
-- use positional evaluation for small n. Credit: @walterreade for the split.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/119371
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/126096
-- Both propagation branches follow from the same stronger inequality.
--
-- Proof outline. Normalize P_n(exp(it)) and bound its Fourier integral
-- near both 0 and pi, using the odd exponents in the latter estimate.
-- This gives negative second differences in a strip about n(n-1)/2
-- and a positive first difference near the strip's left side. Convolution
-- with the next factor preserves the initial strict increase. Starting
-- at a kernel-checked row 300 this prevents any earlier decrease.

/-!
For a product with nonnegative coefficients, evaluation at a sufficiently
large power of two packs its coefficients into disjoint fields. The high
bit of every field is reserved for comparison. One subtraction can thus
certify all adjacent comparisons, including the change of direction at m.

Everything below, including the finite evaluations, is checked by the kernel.
-/

namespace Profile39824
open Polynomial Finset OMA.S_oeis_a039824 OMA.R_oeis_a039824_R1

/-- Base 2^s repunit with t digits. -/
def ones (s t : ℕ) : ℕ := ((1 <<< (s*t)) - 1) / ((1 <<< s) - 1)

theorem ones_eq {s : ℕ} (hs : 0 < s) (t : ℕ) :
    ones s t = ∑ i ∈ range t, (2^s)^i := by
  have h : 1 < 2^s := Nat.one_lt_two_pow hs.ne'
  unfold ones
  simp only [Nat.shiftLeft_eq, one_mul, pow_mul]
  rw [← geom_sum_mul_of_one_le h.le, Nat.mul_div_cancel _ (by omega)]

/-- The factor at field-width s evaluated without constructing any polynomials. -/
def term (s i : ℕ) : ℕ := 1 + (ones (2*s) i <<< s)

/-- Divide a product into halves so large factors only appear near the root.
For 0 ≤ len ≤ 2^d this evaluates factors start+1 through start+len. -/
def tree (s : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, a, l => if l = 0 then 1 else term s (a+1)
  | d+1, a, l =>
    if l = 0 then 1 else if l = 1 then term s (a+1) else
    tree s d a (l/2) * tree s d (a+l/2) (l-l/2)

lemma tree_eq (s d a l : ℕ) (hl : l ≤ 2^d) :
    tree s d a l = ∏ i ∈ range l, term s (a+i+1) := by
  induction d generalizing a l with
  | zero =>
    have h : l = 0 ∨ l = 1 := by simp only [pow_zero] at hl; omega
    rcases h with rfl | rfl <;> simp [tree]
  | succ d ih =>
    by_cases h : l = 0
    · subst l; simp [tree]
    by_cases h' : l = 1
    · subst l; simp [tree]
    rw [pow_succ] at hl
    rw [tree, if_neg h, if_neg h', ih _ _ (by omega), ih _ _ (by omega)]
    have e := prod_range_add (fun i => term s (a+i+1)) (l/2) (l-l/2)
    rw [show l/2+(l-l/2)=l by omega] at e
    simpa only [← add_assoc] using e.symm

lemma eval_step (n x : ℕ) :
    (P (n+1)).eval x = (P n).eval x * (1 + ∑ j ∈ range (n+1), x^(2*j+1)) := by
  rw [product_step (factor := fun i => 1 + ∑ j ∈ range i, (X : ℕ[X]) ^ (2*j+1))
    (fun _ => rfl)]
  simp only [eval_mul, eval_add, eval_one, eval_finsetSum, eval_pow, eval_X]

lemma tree_eval {s : ℕ} (hs : 0 < s) (n d : ℕ) (hn : n ≤ 2^d) :
    tree s d 0 n = (P n).eval (2^s) := by
  rw [tree_eq s d 0 n hn]
  clear hn
  induction n with
  | zero => simp [P]
  | succ n ih =>
    rw [prod_range_succ, ih, eval_step, zero_add]
    congr 1
    unfold term
    rw [Nat.shiftLeft_eq, ones_eq (by omega), Finset.sum_mul]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [show 2*s=s*2 by omega, pow_mul, ← pow_mul, pow_succ]

lemma eval_one_eq (n : ℕ) : (P n).eval 1 = (n+1).factorial := by
  induction n with
  | zero => simp [P]
  | succ n ih =>
    rw [eval_step, ih, Nat.factorial_succ (n+1)]
    simp [add_comm, mul_comm]

lemma deg_eq (n : ℕ) : (P n).natDegree = n^2 :=
  (product_data (factor := fun i => 1 + ∑ j ∈ range i, (X : ℕ[X]) ^ (2*j+1))
    (fun _ => rfl) n).2

lemma coeff_le (n i : ℕ) : (P n).coeff i ≤ (n+1).factorial := by
  rw [← eval_one_eq, eval_eq_sum_range]
  simp only [one_pow, mul_one]
  by_cases hi : i < (P n).natDegree + 1
  · exact Finset.single_le_sum (f := (P n).coeff) (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    exact Nat.zero_le _

/-- Packed fields, indexed from the least significant one. -/
def pack (s l : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range l, f i * (2^s)^i

lemma pack_step (s l : ℕ) (f : ℕ → ℕ) :
    pack s (l+1) f = 2^s * pack s l (fun j => f (j+1)) + f 0 := by
  unfold pack
  rw [sum_range_succ', pow_zero, mul_one, Finset.mul_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [pow_succ]
  ring

lemma pack_add (s l : ℕ) (f g : ℕ → ℕ) :
    pack s l (fun j => f j + g j) = pack s l f + pack s l g := by
  simp only [pack, add_mul, sum_add_distrib]

lemma pack_head {s : ℕ} (hs : 0 < s) (l m b : ℕ) (hm : m ≤ l) :
    pack s l (fun i => if i < m then b else 0) = b * ones s m := by
  rw [ones_eq hs, Finset.mul_sum, pack]
  symm
  calc
    _ = ∑ i ∈ range m, (if i < m then b else 0) * (2^s)^i :=
      sum_congr rfl fun i hi => by rw [if_pos (mem_range.mp hi)]
    _ = _ := by
      refine sum_subset (range_mono hm) ?_
      intro i _ hi
      simp only [mem_range] at hi
      rw [if_neg hi, zero_mul]

lemma pack_const {s : ℕ} (hs : 0 < s) (l b : ℕ) :
    pack s l (fun _ => b) = b * ones s l := by
  rw [ones_eq hs, Finset.mul_sum, pack]

lemma pack_shift (n s : ℕ) (h : (P n).coeff 0 < 2^s) :
    ((P n).eval (2^s)) >>> s = pack s (n^2+1) (fun i => (P n).coeff (i+1)) := by
  have he : (P n).eval (2^s) = pack s (n^2+1+1) (P n).coeff :=
    eval_eq_sum_range' (by rw [deg_eq]; omega) _
  rw [Nat.shiftRight_eq_div_pow, he, pack_step, add_comm,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt h, zero_add]

lemma high_bit (w x : ℕ) (hx : x < 2^(w+1)) :
    x.testBit w = decide (2^w ≤ x) := by
  by_cases h : x < 2^w
  · rw [Nat.testBit_lt_two_pow h, decide_eq_false (by omega)]
  rw [pow_succ] at hx
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
  rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow (by omega),
    decide_eq_true (by omega)]
  rfl

lemma pack_test (w l : ℕ) (f : ℕ → ℕ) (hf : ∀ j < l, f j < 2^(w+1))
    (i : ℕ) (hi : i < l) :
    (pack (w+1) l f).testBit (i*(w+1)+w) = decide (2^w ≤ f i) := by
  induction l generalizing f i with
  | zero => omega
  | succ l ih =>
    rw [pack_step, Nat.testBit_two_pow_mul_add _ (hf 0 (by omega))]
    cases i with
    | zero =>
      rw [zero_mul, zero_add, if_pos (by omega)]
      exact high_bit w _ (hf _ (by omega))
    | succ i =>
      rw [Nat.succ_mul, if_neg (by omega),
        show i*(w+1)+(w+1)+w-(w+1) = i*(w+1)+w by omega]
      exact ih (fun j => f (j+1)) (fun j hj => hf _ (by omega)) i (by omega)

end Profile39824

namespace Profile39824
open Polynomial Finset OMA.S_oeis_a039824

/-- Mask that selects the comparison bit of each of the first l fields. -/
def mask (w l : ℕ) : ℕ := ones (w+1) l <<< w

lemma mask_test {w l i : ℕ} :
    (mask w l).testBit (i*(w+1)+w) = decide (i < l) := by
  let f (j : ℕ) := if j < l then 2^w else 0
  have hf : ∀ j < l+i+1, f j < 2^(w+1) := by
    intro j _
    have ht := Nat.two_pow_pos w
    unfold f
    rw [pow_succ]
    split <;> omega
  have e : mask w l = pack (w+1) (l+i+1) f := by
    unfold mask f
    rw [Nat.shiftLeft_eq, mul_comm, pack_head (by omega) _ _ _ (by omega)]
  rw [e, pack_test w _ f hf _ (by omega)]
  by_cases h : i < l
  · simp [f, h]
  · simp [f, h]

/-- The m initial fields are tested for strict increase by subtracting an
extra one. The rest are tested for strict decrease. -/
def compareWord (w n m v : ℕ) : ℕ :=
  mask w (n^2+1) + (v >>> (w+1)) - (v + ones (w+1) m)

def gap (w m : ℕ) (c : ℕ → ℕ) (i : ℕ) : ℕ :=
  2^w + c (i+1) - (c i + if i < m then 1 else 0)

lemma gap_fits (w m : ℕ) (c : ℕ → ℕ) (hc : ∀ i, c i < 2^w) (i : ℕ) :
    gap w m c i < 2^(w+1) := by
  have h := hc (i+1)
  unfold gap
  rw [pow_succ]
  omega

lemma compare_eq (w n m : ℕ) (hm : m ≤ n^2-5) (hc : ∀ i, (P n).coeff i < 2^w) :
    compareWord w n m ((P n).eval (2^(w+1))) =
      pack (w+1) (n^2+1) (gap w m (P n).coeff) := by
  let c := (P n).coeff
  let l := n^2+1
  have hV : (P n).eval (2^(w+1)) = pack (w+1) l c :=
    eval_eq_sum_range' (by unfold l; rw [deg_eq]; omega) _
  have hH : mask w (n^2+1) = pack (w+1) l (fun _ => 2^w) := by
    rw [mask, Nat.shiftLeft_eq, mul_comm, pack_const (by omega)]
  have hM : ones (w+1) m = pack (w+1) l (fun i => if i < m then 1 else 0) := by
    rw [pack_head (by omega) _ _ _ (by unfold l; omega), one_mul]
  have h0 : (P n).coeff 0 < 2^(w+1) := by have := hc 0; rw [pow_succ]; omega
  have eqn : (fun i => 2^w + c (i+1)) =
      (fun i => gap w m c i + (c i + if i < m then 1 else 0)) := by
    funext i
    have h : c i < 2^w := hc i
    unfold gap
    split <;> omega
  unfold compareWord
  rw [pack_shift n _ h0, hV, hH, hM]
  change pack (w+1) l (fun _ => 2^w) + pack (w+1) l (fun j => c (j+1)) -
      (pack (w+1) l c + pack (w+1) l (fun i => if i < m then 1 else 0)) = _
  rw [← pack_add, eqn, pack_add, pack_add, Nat.add_sub_cancel]

/-- Strict rise followed by strict fall along the full interval whose
injectivity is at issue in the first reduction. -/
def Shape (n m : ℕ) : Prop :=
  m ≤ n^2-5 ∧ ∀ i < n^2-5,
    (i < m → (P n).coeff i < (P n).coeff (i+1)) ∧
    (m ≤ i → (P n).coeff (i+1) < (P n).coeff i)

def passes (w n m : ℕ) : Bool :=
  (compareWord w n m (tree (w+1) 9 0 n) &&& mask w (n^2-5)) == mask w m

theorem read_check (w n m : ℕ) (hb : (n+1).factorial < 1 <<< w)
    (hn : n ≤ 2^9) (hm : m ≤ n^2-5) (hq : passes w n m = true) : Shape n m := by
  rw [Nat.shiftLeft_eq, one_mul] at hb
  have hc (i : ℕ) := lt_of_le_of_lt (coeff_le n i) hb
  unfold passes at hq
  rw [beq_iff_eq, tree_eval (by omega) n 9 hn, compare_eq w n m hm hc] at hq
  refine ⟨hm, fun i hi => ?_⟩
  have h := congrArg (fun a : ℕ => a.testBit (i*(w+1)+w)) hq
  rw [Nat.testBit_and, mask_test, mask_test, decide_eq_true hi, Bool.and_true,
    pack_test _ _ _ (fun j _ => gap_fits _ _ _ hc j) _ (by omega)] at h
  have ht := Nat.two_pow_pos w
  unfold gap at h
  constructor
  · intro hlt
    rw [if_pos hlt, decide_eq_true hlt] at h
    have := of_decide_eq_true h
    omega
  · intro hge
    rw [if_neg (not_lt.mpr hge), decide_eq_false (not_lt.mpr hge)] at h
    have := of_decide_eq_false h
    omega

end Profile39824

/-! Normalized factors for Stephan's product, and elementary trigonometric estimates. -/
noncomputable section
namespace Wave39824
open Finset
open scoped Real

def cis (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)

@[simp] theorem cis_re (t : ℝ) : (cis t).re = Real.cos t :=
  Complex.exp_ofReal_mul_I_re t

@[simp] theorem cis_im (t : ℝ) : (cis t).im = Real.sin t :=
  Complex.exp_ofReal_mul_I_im t

@[simp] theorem norm_cis (t : ℝ) : ‖cis t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I t

@[simp] theorem cis_zero : cis 0 = 1 := by simp [cis]

theorem cis_add (s t : ℝ) : cis (s+t) = cis s * cis t := by
  simp [cis, add_mul, Complex.exp_add]

theorem cis_nat (t : ℝ) (r : ℕ) : cis ((r:ℝ)*t) = cis t ^ r := by
  induction r with
  | zero => simp
  | succ r h => rw [Nat.cast_succ, add_mul, one_mul, cis_add, h, pow_succ]

theorem cis_cont : Continuous cis := by unfold cis; fun_prop

def angle (r j : ℕ) (t : ℝ) := (2*(j:ℝ)+1-r)*t

def amp (r : ℕ) (t : ℝ) := ∑ j ∈ range r, Real.cos (angle r j t)

def fac (r : ℕ) (t : ℝ) : ℂ :=
  (1 + cis ((r:ℝ)*t) * (amp r t : ℂ)) / ((r:ℂ)+1)

def wave (n : ℕ) (t : ℝ) : ℂ := ∏ r ∈ Icc 1 n, fac r t

theorem amp_vector (r : ℕ) (t : ℝ) :
    (amp r t : ℂ) = ∑ j ∈ range r, cis (angle r j t) := by
  apply Complex.ext
  · simp only [Complex.ofReal_re, Complex.re_sum, cis_re, amp]
  · rw [Complex.ofReal_im, Complex.im_sum]
    simp only [cis_im]
    have h := sum_range_reflect (fun j => Real.sin (angle r j t)) r
    have e : (∑ j ∈ range r, Real.sin (angle r (r-1-j) t)) =
        ∑ j ∈ range r, -Real.sin (angle r j t) := by
      refine sum_congr rfl (fun j hj => ?_)
      have hj' := mem_range.mp hj
      rw [← Real.sin_neg]
      congr 1
      unfold angle
      rw [Nat.cast_sub (by omega : j ≤ r-1), Nat.cast_sub (by omega : 1 ≤ r)]
      push_cast
      ring
    rw [sum_neg_distrib] at e
    linarith

theorem fac_series (r : ℕ) (t : ℝ) :
    fac r t = (1 + ∑ j ∈ range r, cis t ^ (2*j+1)) / ((r:ℂ)+1) := by
  rw [fac, amp_vector, mul_sum]
  congr 2
  refine sum_congr rfl (fun j _ => ?_)
  rw [← cis_add, ← cis_nat]
  unfold angle
  congr 1
  push_cast
  ring

theorem amp_sin (r : ℕ) (t : ℝ) :
    amp r t * Real.sin t = Real.sin ((r:ℝ)*t) := by
  let f (j : ℕ) := Real.sin ((2*(j:ℝ)-r)*t)
  have e : (∑ j ∈ range r, (f (j+1)-f j)) = 2 * Real.sin t * amp r t := by
    rw [amp, mul_sum]
    refine sum_congr rfl (fun j _ => ?_)
    rw [Real.two_mul_sin_mul_cos]
    unfold f angle
    rw [show t - (2*(j:ℝ)+1-r)*t = -((2*(j:ℝ)-r)*t) by ring,
      show t + (2*(j:ℝ)+1-r)*t = (2*((j+1:ℕ):ℝ)-r)*t by push_cast; ring,
      Real.sin_neg]
    ring
  rw [sum_range_sub] at e
  dsimp [f] at e
  rw [show (2*(r:ℝ)-r)*t = (r:ℝ)*t by ring, Nat.cast_zero,
    show (2*0-(r:ℝ))*t = -((r:ℝ)*t) by ring, Real.sin_neg] at e
  linarith

theorem sine_lower {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 5*t/6 ≤ Real.sin t := by
  rcases h0.eq_or_lt with h|h
  · simp [← h]
  have h3 := mul_le_mul_of_nonneg_left (show t^2 ≤ 1 by nlinarith) h0
  linarith [Real.sin_gt_sub_cube h]

theorem cos_upper_loss (t : ℝ) : 1 - Real.cos t ≤ t^2/2 := by
  have he := Real.cos_two_mul_eq_one_sub (t/2)
  rw [show 2*(t/2) = t by ring] at he
  nlinarith [Real.sin_sq_le_sq (x := t/2)]

theorem cos_lower_loss {t : ℝ} (h : |t| ≤ 2) : t^2/3 ≤ 1-Real.cos t := by
  have h0 : 0 ≤ |t|/2 := by positivity
  have hs := sine_lower h0 (by linarith)
  have he := Real.cos_two_mul_eq_one_sub (|t|/2)
  rw [show 2*(|t|/2) = |t| by ring, Real.cos_abs] at he
  have hb := pow_le_pow_left₀ (by positivity) hs 2
  nlinarith [sq_abs t, sq_nonneg t]

theorem sq_progression (n : ℕ) (v : ℝ) :
    (∑ j ∈ range n, (2*(j:ℝ)+v)^2) =
      n*v^2 + 2*n*((n:ℝ)-1)*v + 2*n*((n:ℝ)-1)*(2*(n:ℝ)-1)/3 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

theorem sq_angles (r : ℕ) (t : ℝ) :
    ∑ j ∈ range r, (angle r j t)^2 = r*((r:ℝ)^2-1)*t^2/3 := by
  have ez (j : ℕ) : (angle r j t)^2 = (2*(j:ℝ)+(1-r))^2 * t^2 := by
    unfold angle
    ring
  simp_rw [ez]
  rw [← sum_mul, sq_progression]
  ring

theorem amp_bounds {r : ℕ} {t : ℝ} (ht : 0 ≤ t) (h : (r:ℝ)*t ≤ 2) :
    r - r*((r:ℝ)^2-1)*t^2/6 ≤ amp r t ∧
    amp r t ≤ r - r*((r:ℝ)^2-1)*t^2/9 := by
  have ba (j : ℕ) (hj : j ∈ range r) : |angle r j t| ≤ 2 := by
    have hb : (j:ℝ)+1 ≤ r := by exact_mod_cast mem_range.mp hj
    unfold angle
    rw [abs_mul, abs_of_nonneg ht]
    apply le_trans _ h
    apply mul_le_mul_of_nonneg_right _ ht
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) j]
  have lo := sum_le_sum (s := range r) (f := fun j => (angle r j t)^2/3)
    (g := fun j => 1-Real.cos (angle r j t)) (fun j hj => cos_lower_loss (ba j hj))
  have hi := sum_le_sum (s := range r) (f := fun j => 1-Real.cos (angle r j t))
    (g := fun j => (angle r j t)^2/2) (fun j _ => cos_upper_loss _)
  rw [← sum_div, sq_angles, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one] at lo
  rw [← sum_div, sq_angles, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one] at hi
  unfold amp
  constructor <;> linarith


end Wave39824
end

/-! Norm bounds at the two ends of the Fourier interval. -/
noncomputable section
namespace Wave39824
open Finset
open scoped Real ComplexConjugate

lemma norm_denom (r : ℕ) : ‖(r:ℂ)+1‖ = (r:ℝ)+1 := by
  simpa using Complex.norm_natCast (r+1)

lemma norm_fac (r : ℕ) (t : ℝ) :
    ‖fac r t‖ = ‖1 + cis ((r:ℝ)*t) * (amp r t:ℂ)‖ / ((r:ℝ)+1) := by
  rw [fac, norm_div, norm_denom]

lemma fac_upper (r : ℕ) (t : ℝ) :
    ‖fac r t‖ ≤ (1 + |amp r t|) / ((r:ℝ)+1) := by
  rw [norm_fac]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simpa [norm_mul, Complex.norm_real] using
    (norm_add_le (1:ℂ) (cis ((r:ℝ)*t) * (amp r t:ℂ)))

lemma fac_le_one (r : ℕ) (t : ℝ) : ‖fac r t‖ ≤ 1 := by
  have ha : |amp r t| ≤ (r:ℝ) := calc
    |amp r t| ≤ ∑ j ∈ range r, |Real.cos (angle r j t)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ range r, (1:ℝ) := sum_le_sum fun _ _ => Real.abs_cos_le_one _
    _ = r := by simp
  apply (fac_upper r t).trans
  rw [div_le_iff₀ (by positivity : 0 < (r:ℝ)+1)]
  linarith

lemma cis_pi_sub (s : ℝ) : cis (π-s) = -(conj (cis s)) := by
  apply Complex.ext <;> simp [Real.cos_pi_sub, Real.sin_pi_sub]

lemma reflected_norm (r : ℕ) (s : ℝ) :
    ‖fac r (π-s)‖ = ‖1 - cis ((r:ℝ)*s) * (amp r s:ℂ)‖ / ((r:ℝ)+1) := by
  have hs : ∑ j ∈ range r, cis s ^ (2*j+1) =
      cis ((r:ℝ)*s) * (amp r s:ℂ) := by
    rw [amp_vector, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [← cis_nat, ← cis_add]
    unfold angle
    congr 1
    push_cast
    ring
  have ha : (∑ j ∈ range r, cis (π-s) ^ (2*j+1)) =
      -(conj (cis ((r:ℝ)*s) * (amp r s:ℂ))) := by
    rw [← hs, map_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [cis_pi_sub, map_pow, (show Odd (2*j+1) from ⟨j, by omega⟩).neg_pow]
  rw [fac_series, norm_div, norm_denom, ha, ← sub_eq_add_neg,
    show (1:ℂ) - conj (cis ((r:ℝ)*s) * (amp r s:ℂ)) =
      conj (1 - cis ((r:ℝ)*s) * (amp r s:ℂ)) by rw [map_sub, map_one],
    Complex.norm_conj]

lemma norm_one_sub_sq (a x : ℝ) :
    ‖1 - cis x * (a:ℂ)‖^2 = (a-1)^2 + 2*a*(1-Real.cos x) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, cis_re, cis_im, Complex.sub_im, Complex.mul_im, Complex.one_im]
  linear_combination a^2 * Real.sin_sq_add_cos_sq x

lemma reflected_first {s : ℝ} (hs : 0 ≤ s) : ‖fac 1 (π-s)‖ ≤ s/2 := by
  have h : amp 1 s = 1 := by simp [amp, angle]
  rw [reflected_norm, h, Nat.cast_one, one_mul]
  norm_num
  have hh := norm_one_sub_sq 1 s
  norm_num at hh
  nlinarith [cos_upper_loss s, norm_nonneg (1 - cis s)]

lemma amp_crude {r : ℕ} {t : ℝ} (ht : 0 ≤ t) (h : (r:ℝ)*t ≤ 2) :
    (r:ℝ)/3 ≤ amp r t := by
  have hr := Nat.cast_nonneg (α := ℝ) r
  have q : ((r:ℝ)*t)^2 ≤ 4 := by nlinarith [mul_nonneg hr ht]
  linarith [(amp_bounds ht h).1, mul_le_mul_of_nonneg_left q hr,
    mul_nonneg hr (sq_nonneg t)]

lemma amp_large {r : ℕ} {s : ℝ} (hr : 2 ≤ r) (hs : 0 ≤ s)
    (hs' : s ≤ 1/150) (h : (r:ℝ)*s ≤ 2) : 3/2 ≤ amp r s := by
  by_cases he : 5 ≤ r
  · have hb : (5:ℝ) ≤ r := by exact_mod_cast he
    linarith [amp_crude hs h]
  have hb : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hu : (r:ℝ) ≤ 5 := by exact_mod_cast (le_of_not_ge he)
  have q : ((r:ℝ)*s)^2 ≤ 1 := by
    have h1 : (r:ℝ)*s ≤ 1 := by nlinarith
    nlinarith [show 0 ≤ (r:ℝ)*s by positivity]
  linarith [(amp_bounds hs h).1, mul_le_mul_of_nonneg_left q (Nat.cast_nonneg r),
    show 0 ≤ (r:ℝ)*s^2 by positivity]

lemma norm_one_sub_upper {a : ℝ} (ha : 3/2 ≤ a) (x : ℝ) :
    ‖1 - cis x * (a:ℂ)‖ ≤ a-1+3/2*x^2 := by
  have h0 : 0 ≤ a-1+3/2*x^2 := by nlinarith [sq_nonneg x]
  have hu := mul_le_mul_of_nonneg_left (cos_upper_loss x) (show 0 ≤ a by linarith)
  have he : ‖1 - cis x * (a:ℂ)‖^2 ≤ (a-1+3/2*x^2)^2 := by
    rw [norm_one_sub_sq]
    nlinarith only [hu, mul_nonneg (show 0 ≤ 2*a-3 by linarith) (sq_nonneg x),
      sq_nonneg (x^2)]
  exact le_of_sq_le_sq he h0

def cost (r : ℕ) : ℝ := (r:ℝ)*(r-26)/9

theorem fac_gaussian {s : ℝ} {r : ℕ} (hs : 0 ≤ s) (hr : (r:ℝ)*s ≤ 2) :
    ‖fac r s‖ ≤ Real.exp (-cost r * s^2) := by
  have h0 := Nat.cast_nonneg (α := ℝ) r
  have hpos : 0 ≤ amp r s := by linarith [amp_crude hs hr]
  apply (fac_upper r s).trans
  apply le_trans _ (Real.add_one_le_exp _)
  rw [abs_of_nonneg hpos, div_le_iff₀ (by positivity : 0 < (r:ℝ)+1)]
  unfold cost
  linarith [(amp_bounds hs hr).2, show 0 ≤ (r:ℝ)*(r+1)*s^2 by positivity]

theorem reflected_gaussian {s : ℝ} {r : ℕ} (h2 : 2 ≤ r) (hs : 0 ≤ s)
    (ht : s ≤ 1/150) (hr : (r:ℝ)*s ≤ 2) :
    ‖fac r (π-s)‖ ≤ ((r:ℝ)-1)/(r+1) * Real.exp (-cost r * s^2) := by
  have hx : (2:ℝ) ≤ r := by exact_mod_cast h2
  have h0 : 0 ≤ (r:ℝ)-1 := by linarith
  have hh := norm_one_sub_upper (amp_large h2 hs ht hr) ((r:ℝ)*s)
  rw [reflected_norm, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) h0)
  unfold cost
  linarith [hh, (amp_bounds hs hr).2,
    show 0 ≤ ((r:ℝ)-2)*r*s^2 from mul_nonneg
      (mul_nonneg (by linarith) (by positivity)) (sq_nonneg _)]

end Wave39824
end

/-! The Gaussian envelopes and the suppression of the second peak. -/
noncomputable section
namespace Wave39824
open Finset
open scoped Real

def envelope (n : ℕ) (s : ℝ) : ℝ := Real.exp (-((n:ℝ)^3/32) * s^2)

lemma sum_cost (n : ℕ) :
    ∑ r ∈ Icc 1 n, cost r = n*((n:ℝ)+1)*(2*n-77)/54 := by
  induction n with
  | zero => simp
  | succ n h =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ n+1), h]
    unfold cost
    push_cast
    ring

lemma drop_first {n : ℕ} (hn : 1 ≤ n) :
    Icc 1 n = insert 1 (Icc 2 n) := by
  ext i
  simp only [mem_insert, mem_Icc]
  omega

lemma sum_cost_lower {n : ℕ} (hn : 300 ≤ n) :
    (n:ℝ)^3/32 ≤ ∑ r ∈ Icc 1 n, cost r := by
  rw [sum_cost]
  have ha : (300:ℝ) ≤ n := by exact_mod_cast hn
  have hb : 0 ≤ 2*(n:ℝ)-77-27/16*n := by linarith
  linarith only [mul_nonneg (sq_nonneg (n:ℝ)) hb,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (show 0 ≤ 2*(n:ℝ)-77 by linarith)]

lemma exp_prod_bound {n : ℕ} {S : Finset ℕ} (s : ℝ)
    (h : (n:ℝ)^3/32 ≤ ∑ r ∈ S, cost r) :
    ∏ r ∈ S, Real.exp (-cost r * s^2) ≤ envelope n s := by
  rw [← Real.exp_sum, ← sum_mul, sum_neg_distrib, envelope]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) (sq_nonneg _))

lemma ratio_prod (n : ℕ) (h : 1 ≤ n) :
    ∏ r ∈ Icc 2 n, ((r:ℝ)-1)/(r+1) = (2:ℝ) / (n*(n+1)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h0 : n = 0
    · subst n
      norm_num
    rw [prod_Icc_succ_top (by omega : 2 ≤ n+1), ih (by omega)]
    have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    push_cast
    field_simp
    ring

theorem wave_near {n : ℕ} (hn : 300 ≤ n) {s : ℝ}
    (hs : 0 ≤ s) (ht : (n:ℝ)*s ≤ 2) :
    ‖wave n s‖ ≤ envelope n s := by
  rw [wave, Complex.norm_prod]
  apply le_trans _ (exp_prod_bound s (sum_cost_lower hn))
  apply prod_le_prod (fun r _ => norm_nonneg _)
  intro r hr
  have ha : (r:ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hr).2
  exact fac_gaussian hs ((mul_le_mul_of_nonneg_right ha hs).trans ht)

theorem wave_far {n : ℕ} (hn : 300 ≤ n) {s : ℝ}
    (hs : 0 ≤ s) (ht : (n:ℝ)*s ≤ 2) :
    ‖wave n (π-s)‖ ≤ s / (n*(n+1:ℝ)) * envelope n s := by
  have h1 : 1 ≤ n := by omega
  have ha : (300:ℝ) ≤ n := by exact_mod_cast hn
  have hb : s ≤ 1/150 := by nlinarith
  have hnot : 1 ∉ Icc 2 n := by simp
  have hp : (n:ℝ)^3/32 ≤ ∑ r ∈ Icc 2 n, cost r := by
    have hcost := sum_cost_lower hn
    rw [drop_first h1, sum_insert hnot] at hcost
    have hneg : cost 1 ≤ 0 := by norm_num [cost]
    linarith
  have he : ∏ r ∈ Icc 2 n, ‖fac r (π-s)‖ ≤ 2/((n:ℝ)*(n+1)) * envelope n s := by
    have hbnd : (∏ r ∈ Icc 2 n, ‖fac r (π-s)‖) ≤
        ∏ r ∈ Icc 2 n, (((r:ℝ)-1)/(r+1) * Real.exp (-cost r * s^2)) := by
      apply prod_le_prod (fun r _ => norm_nonneg _)
      intro r hr
      have hu : (r:ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hr).2
      exact reflected_gaussian (mem_Icc.mp hr).1 hs hb
        ((mul_le_mul_of_nonneg_right hu hs).trans ht)
    rw [prod_mul_distrib, ratio_prod n h1] at hbnd
    exact hbnd.trans (mul_le_mul_of_nonneg_left (exp_prod_bound s hp) (by positivity))
  rw [wave, Complex.norm_prod, drop_first h1, prod_insert hnot]
  have hle := mul_le_mul (reflected_first hs) he
    (prod_nonneg (fun r _ => norm_nonneg _)) (by positivity)
  calc
    _ ≤ _ := hle
    _ = _ := by ring

end Wave39824
end

/-! Exponential cancellation away from the two endpoints. -/
noncomputable section
namespace Wave39824
open Finset
open scoped Real

lemma middle_sin {n : ℕ} (hn : 300 ≤ n) {t : ℝ}
    (hl : 2/(n:ℝ) ≤ t) (hu : t ≤ π - 2/n) : (99/50:ℝ) ≤ n * Real.sin t := by
  have h : (300:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  have h0 : (0:ℝ) < 2/n := by positivity
  have h1 : (2:ℝ)/n ≤ 1/150 := by rw [div_le_iff₀ hp]; linarith
  have hh : Real.sin (2/n) ≤ Real.sin t := by
    have he : -(π/2) ≤ 2/(n:ℝ) := by linarith [Real.pi_pos]
    by_cases hx : t ≤ π/2
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two he hx hl
    rw [← Real.sin_pi_sub t]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two he (by linarith) (by linarith)
  have hb : ((2:ℝ)/n)^2 ≤ 1/100 := by nlinarith
  have hmin : (99/100:ℝ)*(2/n) ≤ Real.sin t := by
    have h3 := mul_le_mul_of_nonneg_right hb h0.le
    linarith [Real.sin_gt_sub_cube h0]
  rw [show (99/100:ℝ)*(2/n) = (99/50:ℝ)/n by ring, div_le_iff₀ hp] at hmin
  linarith

lemma middle_fac {n : ℕ} (hn : 300 ≤ n) {t : ℝ}
    (ht : 99/50 ≤ n * Real.sin t) (r : ℕ) :
    (4*n ≤ 5*r → ‖fac r t‖ ≤ 2/3) ∧ (3*n ≤ 5*r → ‖fac r t‖ ≤ 7/8) := by
  have h : (300:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 ≤ Real.sin t := by
    by_contra! he
    nlinarith
  have hb : |amp r t| * Real.sin t ≤ 1 := by
    rw [← abs_of_nonneg hp, ← abs_mul, amp_sin]
    exact Real.abs_sin_le_one _
  have hc : 1 + |amp r t| ≤ 51/100*(n:ℝ) := by
    linarith [mul_le_mul_of_nonneg_left ht (abs_nonneg (amp r t)),
      mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α := ℝ) n)]
  have hr : 0 < (r:ℝ)+1 := by positivity
  constructor
  · intro hr'
    have hx : 4*(n:ℝ) ≤ 5*(r:ℝ) := by exact_mod_cast hr'
    apply (fac_upper r t).trans
    rw [div_le_iff₀ hr]
    linarith
  · intro hr'
    have hx : 3*(n:ℝ) ≤ 5*(r:ℝ) := by exact_mod_cast hr'
    apply (fac_upper r t).trans
    rw [div_le_iff₀ hr]
    linarith

lemma prod_split {m n : ℕ} (h : m ≤ n) (f : ℕ → ℝ) :
    (∏ r ∈ Icc 1 n, f r) = (∏ r ∈ Icc 1 m, f r) * ∏ r ∈ Icc (m+1) n, f r := by
  have he : Icc 1 n = Icc 1 m ∪ Icc (m+1) n := by
    ext r
    simp only [mem_union, mem_Icc]
    omega
  rw [he, prod_union]
  rw [disjoint_left]
  intro r hr hr'
  have := mem_Icc.mp hr
  have := mem_Icc.mp hr'
  omega

lemma decay_blocks (m : ℕ) (hm : 60 ≤ m) :
    (3/5:ℝ)^m * (5*((m:ℝ)+1))^5 ≤ 1/2 := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hp : (60:ℝ) ≤ m := by exact_mod_cast hm
    rw [pow_succ, Nat.cast_succ]
    have h : (5*((m:ℝ)+1+1))^5 ≤ (62/61 * (5*(m+1:ℝ)))^5 := by
      apply pow_le_pow_left₀ (by positivity)
      linarith
    calc
      _ ≤ (3/5:ℝ)^m * (3/5) * (62/61 * (5*((m:ℝ)+1)))^5 := by gcongr
      _ = ((3/5:ℝ)^m * (5*((m:ℝ)+1))^5) * (3/5 * (62/61)^5) := by ring
      _ ≤ (1/2:ℝ) * (3/5 * (62/61)^5) := by gcongr
      _ ≤ 1/2 := by norm_num

theorem wave_middle {n : ℕ} (hn : 300 ≤ n) {t : ℝ}
    (hl : 2/(n:ℝ) ≤ t) (hu : t ≤ π - 2/n) :
    ‖wave n t‖ ≤ 1/(2*(n:ℝ)^5) := by
  have ht := middle_sin hn hl hu
  let m := n/5
  have hmn : 5*m ≤ n := by omega
  have hm : 60 ≤ m := by omega
  let F := fun r => ‖fac r t‖
  have h0 (r : ℕ) : 0 ≤ F r := norm_nonneg _
  have h1 : ∏ r ∈ Icc 1 (n-2*m), F r ≤ 1 :=
    prod_le_one (fun r _ => h0 r) (fun r _ => fac_le_one r t)
  have h2 : ∏ r ∈ Icc (n-2*m+1) (n-m), F r ≤ (7/8:ℝ)^m := by
    have hc : (Icc (n-2*m+1) (n-m)).card = m := by rw [Nat.card_Icc]; omega
    have hx : ∏ r ∈ Icc (n-2*m+1) (n-m), F r ≤ ∏ _r ∈ Icc (n-2*m+1) (n-m), (7/8:ℝ) := by
      apply prod_le_prod (fun r _ => h0 r)
      intro r hr
      have := mem_Icc.mp hr
      exact (middle_fac hn ht r).2 (by omega)
    simpa only [prod_const, hc] using hx
  have h3 : ∏ r ∈ Icc (n-m+1) n, F r ≤ (2/3:ℝ)^m := by
    have hc : (Icc (n-m+1) n).card = m := by rw [Nat.card_Icc]; omega
    have hx : ∏ r ∈ Icc (n-m+1) n, F r ≤ ∏ _r ∈ Icc (n-m+1) n, (2/3:ℝ) := by
      apply prod_le_prod (fun r _ => h0 r)
      intro r hr
      have := mem_Icc.mp hr
      exact (middle_fac hn ht r).1 (by omega)
    simpa only [prod_const, hc] using hx
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [wave, Complex.norm_prod]
  change (∏ r ∈ Icc 1 n, F r) ≤ _
  rw [prod_split (show n-m ≤ n by omega), prod_split (show n-2*m ≤ n-m by omega)]
  calc
    _ ≤ 1 * (7/8:ℝ)^m * (2/3:ℝ)^m := by
      exact mul_le_mul (mul_le_mul h1 h2 (prod_nonneg (fun r _ => h0 r)) zero_le_one) h3
        (prod_nonneg (fun r _ => h0 r)) (by positivity)
    _ ≤ (3/5:ℝ)^m := by
      rw [one_mul, ← mul_pow]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ ≤ 1/(2*(n:ℝ)^5) := by
      rw [le_div_iff₀ (by positivity : 0 < 2*(n:ℝ)^5)]
      have hle : (n:ℝ) ≤ 5*((m:ℝ)+1) := by
        exact_mod_cast (show n ≤ 5*(m+1) by omega)
      have hq : (3/5:ℝ)^m * (n:ℝ)^5 ≤ (3/5:ℝ)^m * (5*((m:ℝ)+1))^5 := by gcongr
      linarith [decay_blocks m hm]

end Wave39824
end

/-! Tracking the phase near zero without a choice of branch for a product. -/
noncomputable section
namespace Wave39824
open Finset
open scoped Real

def turn (r : ℕ) (t : ℝ) : ℂ :=
  cis t * (amp r t:ℂ) + cis (-(((r:ℝ)-1)*t))

def phase (r : ℕ) (t : ℝ) := Complex.arg (turn r t)

lemma fac_id (r : ℕ) (t : ℝ) :
    ((r:ℂ)+1)*fac r t = 1 + cis ((r:ℝ)*t) * (amp r t:ℂ) := by
  rw [fac, mul_div_cancel₀]
  exact_mod_cast (show r+1 ≠ 0 by omega)

lemma fac_turn (r : ℕ) (t : ℝ) :
    ((r:ℂ)+1)*fac r t = cis (((r:ℝ)-1)*t) * turn r t := by
  rw [fac_id, turn, mul_add, ← mul_assoc, ← cis_add, ← cis_add,
    add_neg_cancel, cis_zero, show ((r:ℝ)-1)*t + t = r*t by ring, add_comm]

lemma turn_re (r : ℕ) (t : ℝ) : (turn r t).re =
    Real.cos t * amp r t + Real.cos (((r:ℝ)-1)*t) := by
  simp [turn, Complex.mul_re]

lemma turn_im (r : ℕ) (t : ℝ) : (turn r t).im =
    Real.sin ((r:ℝ)*t) - Real.sin (((r:ℝ)-1)*t) := by
  simp [turn, Complex.mul_im, mul_comm, sub_eq_add_neg]
  simpa only [mul_comm] using amp_sin r t

lemma turn_re_lower {r : ℕ} {t : ℝ} (hr : 1 ≤ r)
    (ht : 0 ≤ t) (hu : t ≤ 1/2) (hi : (r:ℝ)*t ≤ 1) :
    (r:ℝ)/2 ≤ (turn r t).re := by
  have h1 : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hx : 0 ≤ ((r:ℝ)-1)*t := by exact mul_nonneg (by linarith) ht
  have hy : ((r:ℝ)-1)*t ≤ 1 := by linarith
  have h3 : 0 ≤ Real.cos (((r:ℝ)-1)*t) := by
    have hb : (((r:ℝ)-1)*t)^2 ≤ 1 := by nlinarith
    linarith [cos_upper_loss (((r:ℝ)-1)*t)]
  have hc : 3/4 ≤ Real.cos t := by nlinarith [cos_upper_loss t]
  have hq : ((r:ℝ)*t)^2 ≤ 1 := by nlinarith [show 0 ≤ (r:ℝ)*t by positivity]
  have ha : (5:ℝ)/6*r ≤ amp r t := by
    linarith [(amp_bounds ht (show (r:ℝ)*t ≤ 2 by linarith)).1,
      mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg r), show 0 ≤ (r:ℝ)*t^2 by positivity]
  rw [turn_re]
  linarith [mul_le_mul hc ha (by positivity) (by linarith)]

lemma phase_bounds {r : ℕ} {t : ℝ} (hr : 1 ≤ r)
    (ht : 0 ≤ t) (hu : t ≤ 1/2) (hi : (r:ℝ)*t ≤ 1) :
    0 ≤ phase r t ∧ phase r t ≤ 2*t/r := by
  have h1 : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hx : 0 ≤ ((r:ℝ)-1)*t := mul_nonneg (by linarith) ht
  have hy : ((r:ℝ)-1)*t ≤ r*t := by linarith
  have hl : 0 ≤ (turn r t).im := by
    rw [turn_im]
    exact sub_nonneg.mpr (Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_gt_three]) hy)
  have hh : (turn r t).im ≤ t := by
    rw [turn_im]
    have h := Real.abs_sin_sub_sin_le ((r:ℝ)*t) (((r:ℝ)-1)*t)
    rw [abs_of_nonneg (sub_nonneg.mpr hy)] at h
    linarith [(abs_le.mp h).2]
  have hp := turn_re_lower hr ht hu hi
  have hpos : 0 < (turn r t).re := by linarith
  have ha := Complex.arg_nonneg_iff.mpr hl
  have hb := (le_abs_self _).trans_lt
    (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hpos))
  refine ⟨ha, (Real.le_tan ha hb).trans ?_⟩
  rw [Complex.tan_arg, div_le_div_iff₀ hpos (by linarith : 0 < (r:ℝ))]
  nlinarith [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) r)]

lemma fac_polar (r : ℕ) (t : ℝ) :
    fac r t = (‖fac r t‖:ℂ) * cis (((r:ℝ)-1)*t + phase r t) := by
  have h := fac_turn r t
  have hm := congrArg norm h
  simp only [norm_mul, norm_denom, norm_cis, one_mul] at hm
  have e : (((r:ℝ)+1)*‖fac r t‖:ℝ) = ‖turn r t‖ := hm
  have hcast := congrArg (fun x : ℝ => (x:ℂ)) e
  simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_natCast,
    Complex.ofReal_one] at hcast
  have hx : (‖turn r t‖:ℂ) * cis (phase r t) = turn r t :=
    Complex.norm_mul_exp_arg_mul_I _
  apply mul_left_cancel₀ (show (r:ℂ)+1 ≠ 0 by exact_mod_cast (show r+1 ≠ 0 by omega))
  rw [h, cis_add, ← mul_assoc, hcast]
  rw [mul_left_comm (‖turn r t‖:ℂ) (cis (((r:ℝ)-1)*t)) (cis (phase r t)), hx]

def center (n : ℕ) : ℕ := ∑ r ∈ Icc 1 n, (r-1)

lemma center_succ (n : ℕ) : center (n+1) = center n + n := by
  unfold center
  rw [sum_Icc_succ_top (by omega : 1 ≤ n+1), Nat.add_sub_cancel]

lemma center_eq (n : ℕ) : 2*center n + n = n^2 := by
  induction n with
  | zero => simp [center]
  | succ n ih => rw [center_succ]; nlinarith

def theta (n : ℕ) (t : ℝ) := ∑ r ∈ Icc 1 n, phase r t

lemma theta_bounds_aux {n : ℕ} {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/2)
    (hn : (n:ℝ)*t ≤ 1) :
    0 ≤ theta n t ∧ theta n t ≤ 2*(min n 16:ℕ)*t + (n:ℝ)*t/8 := by
  induction n with
  | zero => simp [theta]
  | succ n ih =>
    have hs := phase_bounds (by omega : 1 ≤ n+1) ht hu hn
    have hn1 : (n:ℝ)*t ≤ 1 := by push_cast at hn; linarith
    obtain ⟨hl,hr⟩ := ih hn1
    have hsum : theta (n+1) t = theta n t + phase (n+1) t := by
      unfold theta
      rw [sum_Icc_succ_top (by omega : 1 ≤ n+1)]
    rw [hsum]
    refine ⟨add_nonneg hl hs.1, ?_⟩
    by_cases hk : n < 16
    · rw [min_eq_left (by omega : n+1 ≤ 16)]
      rw [min_eq_left (by omega : n ≤ 16)] at hr
      have hb : phase (n+1) t ≤ 2*t := hs.2.trans (div_le_self (by positivity)
        (by exact_mod_cast (show 1 ≤ n+1 by omega)))
      push_cast at *
      linarith
    · rw [min_eq_right (by omega : 16 ≤ n+1)]
      rw [min_eq_right (by omega : 16 ≤ n)] at hr
      have hc : (16:ℝ) ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast (show 16 ≤ n+1 by omega)
      have hb : phase (n+1) t ≤ t/8 := by
        apply hs.2.trans
        rw [div_le_iff₀ (by positivity : 0 < ((n+1:ℕ):ℝ))]
        nlinarith
      push_cast at *
      linarith

theorem theta_bounds {n : ℕ} {t : ℝ} (h : 300 ≤ n) (ht : 0 ≤ t)
    (hn : (n:ℝ)*t ≤ 1) : 0 ≤ theta n t ∧ theta n t ≤ (n:ℝ)*t/4 := by
  have hh : (300:ℝ) ≤ n := by exact_mod_cast h
  have hu : t ≤ 1/2 := by nlinarith
  obtain ⟨hl,hr⟩ := theta_bounds_aux ht hu hn
  rw [min_eq_right (by omega : 16 ≤ n)] at hr
  norm_num at hr
  exact ⟨hl, by nlinarith⟩

theorem wave_polar (n : ℕ) (t : ℝ) : wave n t =
    (‖wave n t‖:ℂ) * cis ((center n:ℝ)*t + theta n t) := by
  induction n with
  | zero => simp [wave, center, theta]
  | succ n ih =>
    have h1 : wave (n+1) t = wave n t * fac (n+1) t := by
      unfold wave
      rw [prod_Icc_succ_top (by omega : 1 ≤ n+1)]
    have h2 : theta (n+1) t = theta n t + phase (n+1) t := by
      unfold theta
      rw [sum_Icc_succ_top (by omega : 1 ≤ n+1)]
    rw [h1, h2, center_succ, norm_mul, Complex.ofReal_mul, Nat.cast_add]
    rw [show ((center n:ℝ)+n)*t+(theta n t+phase (n+1) t) =
        ((center n:ℝ)*t + theta n t) + ((((n+1:ℕ):ℝ)-1)*t+phase (n+1) t) by push_cast; ring]
    rw [cis_add, show (wave n t * fac (n+1) t) =
        ((‖wave n t‖:ℂ) * cis ((center n:ℝ)*t + theta n t)) *
        ((‖fac (n+1) t‖:ℂ) * cis ((((n+1:ℕ):ℝ)-1)*t+phase (n+1) t)) from
          congrArg₂ (· * ·) ih (fac_polar _ _)]
    ring

end Wave39824
end

/-! A lower bound for the product on the main part of the integral. -/
noncomputable section
namespace Wave39824
open Finset
open scoped Real

def weight (r : ℕ) : ℝ := r*((r:ℝ)+2)/6

lemma weight_sum (n : ℕ) :
    ∑ r ∈ Icc 1 n, weight r = n*((n:ℝ)+1)*(2*n+7)/36 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ n+1), ih]
    unfold weight
    push_cast
    ring

lemma weight_upper {n : ℕ} (h : 300 ≤ n) :
    ∑ r ∈ Icc 1 n, weight r ≤ (n:ℝ)^3/16 := by
  rw [weight_sum]
  have hn : (300:ℝ) ≤ n := by exact_mod_cast h
  have hf : 0 ≤ (n:ℝ) := by positivity
  linarith only [mul_nonneg hf (show 0 ≤ (n:ℝ)-7 by linarith),
    mul_nonneg (sq_nonneg (n:ℝ)) (show 0 ≤ (n:ℝ)-40 by linarith)]

lemma fac_lower_re (r : ℕ) (t : ℝ) :
    amp r t + Real.cos ((r:ℝ)*t) ≤ ((r:ℝ)+1)*‖fac r t‖ := by
  let z := cis (-((r:ℝ)*t)) * (((r:ℂ)+1)*fac r t)
  have h : z = cis (-((r:ℝ)*t)) + (amp r t:ℂ) := by
    unfold z
    rw [fac_id, mul_add, mul_one, ← mul_assoc, ← cis_add, neg_add_cancel, cis_zero, one_mul]
  have he : ‖z‖ = ((r:ℝ)+1)*‖fac r t‖ := by
    unfold z
    rw [norm_mul, norm_cis, one_mul, norm_mul, norm_denom]
  have hh := Complex.re_le_norm z
  rw [he, h, Complex.add_re, cis_re, Real.cos_neg, Complex.ofReal_re] at hh
  exact (add_comm _ _).le.trans hh

lemma fac_loss {r : ℕ} {t : ℝ} (ht : 0 ≤ t) (h : (r:ℝ)*t ≤ 2) :
    1 - ‖fac r t‖ ≤ weight r * t^2 := by
  have ha := (amp_bounds ht h).1
  have hb := cos_upper_loss ((r:ℝ)*t)
  have hc := fac_lower_re r t
  apply le_of_mul_le_mul_left _ (show 0 < (r:ℝ)+1 by positivity)
  unfold weight
  linarith [show 0 ≤ (r:ℝ)*t^2 by positivity]

lemma prod_loss (s : Finset ℕ) (f : ℕ → ℝ) (h0 : ∀ r, 0 ≤ f r)
    (h1 : ∀ r, f r ≤ 1) : 1 - ∏ r ∈ s, f r ≤ ∑ r ∈ s, (1-f r) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha]
    have hs : ∏ r ∈ s, f r ≤ 1 :=
      prod_le_one (fun r _ => h0 r) (fun r _ => h1 r)
    linarith [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr (h1 a))]

theorem wave_lower {n : ℕ} {t : ℝ} (hn : 300 ≤ n)
    (ht : 0 ≤ t) (h : (n:ℝ)*t ≤ 2) :
    1 - (n:ℝ)^3*t^2/16 ≤ ‖wave n t‖ := by
  rw [wave, Complex.norm_prod]
  have hu := prod_loss (Icc 1 n) (fun r => ‖fac r t‖)
    (fun _ => norm_nonneg _) (fun r => fac_le_one r t)
  have ha : (∑ r ∈ Icc 1 n, (1-‖fac r t‖)) ≤ ∑ r ∈ Icc 1 n, weight r * t^2 := by
    apply sum_le_sum
    intro r hr
    have he : (r:ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hr).2
    exact fac_loss ht ((mul_le_mul_of_nonneg_right he ht).trans h)
  rw [← sum_mul] at ha
  linarith [mul_le_mul_of_nonneg_right (weight_upper hn) (sq_nonneg t)]

end Wave39824
end

/-! Two integrands for the first and second coefficient differences. -/
noncomputable section
namespace Wave39824
open Finset
open scoped Real

def spin (n : ℕ) (x t : ℝ) := wave n t * cis (-(x*t))

def twist (n : ℕ) (x t : ℝ) := ((center n:ℝ) - x)*t + theta n t

def bend (n k : ℕ) (t : ℝ) := 2*(1-Real.cos t)*(spin n k t).re

def climb (n k : ℕ) (t : ℝ) :=
  (6/(n:ℝ)) * (2*Real.sin (t/2)) * (spin n ((k:ℝ)+1/2) t).im

lemma spin_cont (n : ℕ) (x : ℝ) : Continuous (spin n x) := by
  unfold spin wave fac amp angle cis
  fun_prop

lemma norm_spin (n : ℕ) (x t : ℝ) : ‖spin n x t‖ = ‖wave n t‖ := by
  rw [spin, norm_mul, norm_cis, mul_one]

lemma spin_polar (n : ℕ) (x t : ℝ) :
    spin n x t = (‖wave n t‖:ℂ) * cis (twist n x t) := by
  unfold spin twist
  conv_lhs => rw [wave_polar]
  rw [mul_assoc, ← cis_add]
  congr 2
  ring

lemma spin_re (n : ℕ) (x t : ℝ) :
    (spin n x t).re = ‖wave n t‖ * Real.cos (twist n x t) := by
  rw [spin_polar]
  simp [Complex.mul_re]

lemma spin_im (n : ℕ) (x t : ℝ) :
    (spin n x t).im = ‖wave n t‖ * Real.sin (twist n x t) := by
  rw [spin_polar]
  simp [Complex.mul_im]

lemma spin_re_le (n : ℕ) (x t : ℝ) : |(spin n x t).re| ≤ ‖wave n t‖ := by
  simpa only [norm_spin] using Complex.abs_re_le_norm (spin n x t)

lemma spin_im_le (n : ℕ) (x t : ℝ) : |(spin n x t).im| ≤ ‖wave n t‖ := by
  simpa only [norm_spin] using Complex.abs_im_le_norm (spin n x t)

structure Control (n : ℕ) (f : ℝ → ℝ) : Prop where
  cont : Continuous f
  bound (t : ℝ) : |f t| ≤ 4 * ‖wave n t‖
  small (t : ℝ) (ht : 0 ≤ t) (hu : (n:ℝ)*t ≤ 2) :
    |f t| ≤ (6/(n:ℝ))*t * ‖wave n t‖
  nonneg (t : ℝ) (ht : 0 ≤ t) (hu : (n:ℝ)*t ≤ 1) : 0 ≤ f t
  lower (t : ℝ) (ht : 0 ≤ t) (hu : (n:ℝ)*t ≤ 1/4) :
    3/5*t^2 * ‖wave n t‖ ≤ f t

lemma twist_central {n k : ℕ} (hn : 300 ≤ n)
    (hl : -(5/4:ℝ)*n ≤ (k:ℝ)-center n) (hh : (k:ℝ)-center n ≤ n)
    {t : ℝ} (ht : 0 ≤ t) (hu : (n:ℝ)*t ≤ 1) :
    -(n:ℝ)*t ≤ twist n k t ∧ twist n k t ≤ 3/2*n*t := by
  obtain ⟨h1,h2⟩ := theta_bounds hn ht hu
  unfold twist
  constructor <;> linarith [mul_le_mul_of_nonneg_right hl ht, mul_le_mul_of_nonneg_right hh ht]

lemma twist_left {n k : ℕ} (hn : 300 ≤ n)
    (hl : (n:ℝ)/5 ≤ (center n:ℝ)-k-1/2) (hh : (center n:ℝ)-k-1/2 ≤ n/3)
    {t : ℝ} (ht : 0 ≤ t) (hu : (n:ℝ)*t ≤ 1) :
    (n:ℝ)*t/5 ≤ twist n ((k:ℝ)+1/2) t ∧ twist n ((k:ℝ)+1/2) t ≤ 7/12*n*t := by
  obtain ⟨h1,h2⟩ := theta_bounds hn ht hu
  unfold twist
  constructor <;> linarith [mul_le_mul_of_nonneg_right hl ht, mul_le_mul_of_nonneg_right hh ht]

theorem control_bend {n k : ℕ} (hn : 300 ≤ n)
    (hl : -(5/4:ℝ)*n ≤ (k:ℝ)-center n) (hh : (k:ℝ)-center n ≤ n) :
    Control n (bend n k) := by
  have hn' : (300:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hcos (t : ℝ) : 0 ≤ 2*(1-Real.cos t) := by linarith [Real.cos_le_one t]
  constructor
  · unfold bend
    exact (show Continuous (fun t : ℝ => 2*(1-Real.cos t)) by fun_prop).mul
      (Complex.continuous_re.comp (spin_cont n k))
  · intro t
    rw [bend, abs_mul, abs_of_nonneg (hcos t)]
    exact mul_le_mul (by linarith [Real.neg_one_le_cos t]) (spin_re_le _ _ _)
      (abs_nonneg _) (by norm_num)
  · intro t ht hu
    have hx : t ≤ 6/(n:ℝ) := by rw [le_div_iff₀ hn0]; linarith
    have hb : 2*(1-Real.cos t) ≤ 6/n*t := by
      linarith [cos_upper_loss t, mul_le_mul_of_nonneg_right hx ht]
    rw [bend, abs_mul, abs_of_nonneg (hcos t)]
    exact mul_le_mul hb (spin_re_le _ _ _) (abs_nonneg _) (by positivity)
  · intro t ht hu
    have hx := twist_central hn hl hh ht hu
    have ha : 0 ≤ Real.cos (twist n k t) :=
      Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [hx.1, Real.pi_gt_three])
        (by linarith [hx.2, Real.pi_gt_three])
    rw [bend, spin_re]
    exact mul_nonneg (hcos t) (mul_nonneg (norm_nonneg _) ha)
  · intro t ht hu
    have hx := twist_central hn hl hh ht (by linarith)
    have hq : (twist n k t)^2 ≤ (3/8:ℝ)^2 := by
      apply sq_le_sq.mpr
      rw [abs_of_pos (by norm_num : 0 < (3/8:ℝ)), abs_le]
      constructor <;> linarith [hx.1, hx.2]
    have hco : 9/10 ≤ Real.cos (twist n k t) := by
      linarith [cos_upper_loss (twist n k t)]
    have ht2 : |t| ≤ 2 := by rw [abs_of_nonneg ht]; nlinarith
    have hlo : 2/3*t^2 ≤ 2*(1-Real.cos t) := by linarith [cos_lower_loss ht2]
    rw [bend, spin_re]
    calc
      _ = 2/3*t^2 * (‖wave n t‖ * (9/10)) := by ring
      _ ≤ _ := mul_le_mul hlo (mul_le_mul_of_nonneg_left hco (norm_nonneg _))
        (by positivity) (hcos _)

theorem control_climb {n k : ℕ} (hn : 300 ≤ n)
    (hl : (n:ℝ)/5 ≤ (center n:ℝ)-k-1/2) (hh : (center n:ℝ)-k-1/2 ≤ n/3) :
    Control n (climb n k) := by
  have hn' : (300:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have he : 0 < 6/(n:ℝ) := by positivity
  have hx (t : ℝ) (ht : 0 ≤ t) (hu : (n:ℝ)*t ≤ 1) :
      0 ≤ twist n ((k:ℝ)+1/2) t ∧ twist n ((k:ℝ)+1/2) t ≤ 1 := by
    have hz := twist_left hn hl hh ht hu
    exact ⟨le_trans (by positivity) hz.1, by linarith [hz.2]⟩
  constructor
  · unfold climb
    exact (show Continuous (fun t : ℝ => (6/(n:ℝ)) * (2*Real.sin (t/2))) by fun_prop).mul
      (Complex.continuous_im.comp (spin_cont n ((k:ℝ)+1/2)))
  · intro t
    have hi : 6/(n:ℝ) ≤ 2 := by rw [div_le_iff₀ hn0]; linarith
    have hm : 6/(n:ℝ)*(2*|Real.sin (t/2)|) ≤ 4 := by
      nlinarith [Real.abs_sin_le_one (t/2)]
    rw [climb, abs_mul, abs_mul, abs_of_pos he, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul hm (spin_im_le _ _ _) (abs_nonneg _) (by norm_num)
  · intro t ht _
    have hs := Real.abs_sin_le_abs (x := t/2)
    rw [abs_of_nonneg (by positivity : 0 ≤ t/2)] at hs
    rw [climb, abs_mul, abs_mul, abs_of_pos he, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
    apply mul_le_mul _ (spin_im_le _ _ _) (abs_nonneg _) (by positivity)
    exact mul_le_mul_of_nonneg_left (by linarith) he.le
  · intro t ht hu
    have hs : 0 ≤ Real.sin (t/2) := Real.sin_nonneg_of_nonneg_of_le_pi
      (by positivity) (by nlinarith [Real.pi_gt_three])
    have hp := hx t ht hu
    have hθ : 0 ≤ Real.sin (twist n ((k:ℝ)+1/2) t) :=
      Real.sin_nonneg_of_nonneg_of_le_pi hp.1 (by linarith [hp.2, Real.pi_gt_three])
    rw [climb, spin_im]
    positivity
  · intro t ht hu
    have hu' : (n:ℝ)*t ≤ 1 := by linarith
    have hp := hx t ht hu'
    have hs : 5/6*t ≤ 2*Real.sin (t/2) := by
      linarith [sine_lower (t := t/2) (by positivity) (by nlinarith)]
    have hθ : (n:ℝ)*t/6 ≤ Real.sin (twist n ((k:ℝ)+1/2) t) := by
      linarith [(twist_left hn hl hh ht hu').1, sine_lower hp.1 hp.2]
    rw [climb, spin_im]
    calc
      _ ≤ 5/6*t^2 * ‖wave n t‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num)
          (sq_nonneg t)) (norm_nonneg _)
      _ = 6/(n:ℝ) * (5/6*t) * (‖wave n t‖ * ((n:ℝ)*t/6)) := by field_simp
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hs he.le)
        (mul_le_mul_of_nonneg_left hθ (norm_nonneg _)) (by positivity)
        (mul_nonneg he.le (le_trans (by positivity) hs))

end Wave39824
end

/-! Integrating the two Gaussian envelopes. -/
noncomputable section
namespace Wave39824
open MeasureTheory
open scoped Real Interval

lemma env_pos (n : ℕ) (t : ℝ) : 0 < envelope n t := Real.exp_pos _

lemma env_cont (n : ℕ) : Continuous (envelope n) := by
  unfold envelope
  fun_prop

lemma exp_large (n : ℕ) (hn : 300 ≤ n) :
    (n:ℝ)^2/10 ≤ Real.exp (n/32) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have ha : (8/3:ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hb := Real.add_one_le_exp (3/8)
    have he : Real.exp (300/32) = Real.exp 1^9 * Real.exp (3/8) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      norm_num
    change (300:ℝ)^2/10 ≤ Real.exp (300/32)
    rw [he]
    exact le_trans (by norm_num : (300:ℝ)^2/10 ≤ (8/3:ℝ)^9 * (3/8+1))
      (mul_le_mul (pow_le_pow_left₀ (by positivity) ha 9) hb (by positivity)
        (by positivity))
  | succ n hn ih =>
    have h : (300:ℝ) ≤ n := by exact_mod_cast hn
    rw [Nat.cast_succ, add_div, Real.exp_add]
    refine le_trans ?_ (mul_le_mul ih (Real.add_one_le_exp (1/32)) (by positivity)
      (Real.exp_pos _).le)
    nlinarith

lemma env_first {n : ℕ} (hn : 300 ≤ n) :
    envelope n (1/(n:ℝ)) ≤ 10/(n:ℝ)^2 := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [envelope, show -((n:ℝ)^3/32) * (1/(n:ℝ))^2 = -(n/32) by field_simp,
    Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  linarith [exp_large n hn]

lemma integral_env {n : ℕ} (hn : 300 ≤ n) (a b : ℝ) :
    (∫ t in a..b, t * envelope n t) ≤ 16/(n:ℝ)^3 * envelope n a := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  let F (t : ℝ) := -(16/(n:ℝ)^3) * envelope n t
  have hF (x : ℝ) : HasDerivAt F (x*envelope n x) x := by
    have h := ((((hasDerivAt_id' x).pow 2).const_mul (-((n:ℝ)^3/32))).exp).const_mul
      (-(16/(n:ℝ)^3))
    unfold F envelope
    convert! h using 1
    <;> norm_num
    <;> try field_simp
    <;> ring
  have hc : Continuous (fun t => t * envelope n t) := continuous_id.mul (env_cont n)
  have e : (∫ t in a..b, t * envelope n t) = F b - F a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x) (hc.intervalIntegrable a b)
  rw [e]
  unfold F
  have := env_pos n b
  linarith [show 0 ≤ 16/(n:ℝ)^3 * envelope n b by positivity]

lemma neg_integral_bound {n : ℕ} (hn : 300 ≤ n) {f : ℝ → ℝ} (hc : Continuous f)
    {a b c : ℝ} (hab : a ≤ b) (h0 : 0 ≤ c)
    (hu : ∀ t, a ≤ t → t ≤ b → |f t| ≤ c * (t * envelope n t)) :
    -(c * (16/(n:ℝ)^3 * envelope n a)) ≤ ∫ t in a..b, f t := by
  have hg : Continuous (fun t => -(c*(t*envelope n t))) :=
    (continuous_const.mul (continuous_id.mul (env_cont n))).neg
  have ho : (∫ t in a..b, -(c*(t*envelope n t))) ≤ ∫ t in a..b, f t := by
    apply intervalIntegral.integral_mono_on hab (hg.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
    intro t ht
    exact (abs_le.mp (hu t ht.1 ht.2)).1
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at ho
  exact le_trans (neg_le_neg (mul_le_mul_of_nonneg_left (integral_env hn a b) h0)) ho

end Wave39824
end

/-! A positive lower bound for the integral up to 1/n. -/
noncomputable section
namespace Wave39824
open MeasureTheory
open scoped Real Interval

def cut (n : ℕ) : ℝ := 4 * Real.sqrt n / (n:ℝ)^2

def minor (n : ℕ) (t : ℝ) : ℝ := 3/5*t^2 - 3*(n:ℝ)^3/80*t^4

lemma minor_cont (n : ℕ) : Continuous (minor n) := by
  unfold minor
  fun_prop

lemma cut_props {n : ℕ} (hn : 300 ≤ n) :
    0 ≤ cut n ∧ (n:ℝ)*cut n ≤ 1/4 ∧
    (n:ℝ)^3*(cut n)^2 = 16 ∧ (n:ℝ)^2*cut n = 4 * Real.sqrt n := by
  have ha : (300:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have hh := Real.sq_sqrt hp.le
  unfold cut
  refine ⟨by positivity, ?_, ?_, ?_⟩
  · have hs : 16*Real.sqrt n ≤ (n:ℝ) := by
      have hq : 17 ≤ Real.sqrt n := by nlinarith [Real.sqrt_nonneg (n:ℝ)]
      nlinarith
    field_simp
    linarith
  · rw [div_pow, mul_pow, hh]
    field_simp
    <;> ring
  · field_simp

lemma minor_integral (n : ℕ) (b : ℝ) :
    (∫ t in (0:ℝ)..b, minor n t) = b^3/5 - 3*(n:ℝ)^3*b^5/400 := by
  have h1 : Continuous (fun t : ℝ => 3/5*t^2) := by fun_prop
  have h2 : Continuous (fun t : ℝ => 3*(n:ℝ)^3/80*t^4) := by fun_prop
  unfold minor
  rw [intervalIntegral.integral_sub (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_pow, integral_pow]
  norm_num
  <;> ring

lemma minor_cut {n : ℕ} (hn : 300 ≤ n) :
    87/(n:ℝ)^5 ≤ ∫ t in (0:ℝ)..cut n, minor n t := by
  have ha : (300:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have hs : 17 ≤ Real.sqrt n := by nlinarith [Real.sq_sqrt hp.le, Real.sqrt_nonneg (n:ℝ)]
  obtain ⟨_,_,h2,h3⟩ := cut_props hn
  rw [minor_integral, div_le_iff₀ (by positivity : 0 < (n:ℝ)^5)]
  have h4 : (n:ℝ)^3 * (cut n)^5 = 16 * (cut n)^3 := by
    linear_combination (cut n)^3 * h2
  have h5 : (n:ℝ)^5*(cut n)^3 = 64 * Real.sqrt n := by
    calc
      _ = ((n:ℝ)^3*(cut n)^2) * ((n:ℝ)^2*cut n) := by ring
      _ = _ := by rw [h2, h3]; ring
  linarith only [congrArg (fun x : ℝ => x * (n:ℝ)^5) h4, h5, hs]

theorem Control.core {n : ℕ} {f : ℝ → ℝ} (h : Control n f) (hn : 300 ≤ n) :
    87/(n:ℝ)^5 ≤ ∫ t in (0:ℝ)..1/n, f t := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨h0,hb,_,_⟩ := cut_props hn
  have hu : cut n ≤ 1/(n:ℝ) := by rw [le_div_iff₀ hp]; linarith
  have hi : (∫ t in (0:ℝ)..cut n, minor n t) ≤ ∫ t in (0:ℝ)..cut n, f t := by
    apply intervalIntegral.integral_mono_on h0 ((minor_cont n).intervalIntegrable _ _)
      (h.cont.intervalIntegrable _ _)
    intro t ht
    have ht' := ht.1
    have hv : (n:ℝ)*t ≤ 1/4 := (mul_le_mul_of_nonneg_left ht.2 hp.le).trans hb
    apply le_trans _ (h.lower t ht' hv)
    have hc := wave_lower hn ht' (by linarith : (n:ℝ)*t ≤ 2)
    unfold minor
    linarith [mul_le_mul_of_nonneg_left hc (sq_nonneg t)]
  have he : 0 ≤ ∫ t in cut n..1/n, f t := by
    apply intervalIntegral.integral_nonneg hu
    intro t ht
    have hu' := ht.2
    rw [le_div_iff₀ hp] at hu'
    exact h.nonneg t (h0.trans ht.1) (by linarith)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (h.cont.intervalIntegrable 0 (cut n)) (h.cont.intervalIntegrable _ _)]
  exact (minor_cut hn).trans (hi.trans (le_add_of_nonneg_right he))

end Wave39824
end

/-! The parts of either integral outside the central lobe. -/
noncomputable section
namespace Wave39824
open MeasureTheory
open scoped Real Interval

theorem Control.shoulder {n : ℕ} {f : ℝ → ℝ} (h : Control n f) (hn : 300 ≤ n) :
    -(4/(n:ℝ)^5) ≤ ∫ t in (1:ℝ)/n..2/n, f t := by
  have ha : (300:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have hab : 1/(n:ℝ) ≤ 2/n := by gcongr; norm_num
  have hc := neg_integral_bound hn h.cont hab (show 0 ≤ 6/(n:ℝ) by positivity)
  have hx : 6/(n:ℝ) * (16/(n:ℝ)^3 * envelope n (1/n)) ≤ 4/(n:ℝ)^5 := by
    calc
      _ ≤ 6/(n:ℝ) * (16/(n:ℝ)^3 * (10/(n:ℝ)^2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (env_first hn)
          (by positivity)) (by positivity)
      _ ≤ _ := by field_simp; linarith
  apply le_trans (neg_le_neg hx)
  apply hc
  intro t hl hu
  have ht : 0 ≤ t := le_trans (by positivity) hl
  have he : (n:ℝ)*t ≤ 2 := by rw [le_div_iff₀ hp] at hu; linarith
  rw [← mul_assoc]
  exact (h.small t ht he).trans (mul_le_mul_of_nonneg_left (wave_near hn ht he) (by positivity))

theorem Control.middle {n : ℕ} {f : ℝ → ℝ} (h : Control n f) (hn : 300 ≤ n) :
    -(8/(n:ℝ)^5) ≤ ∫ t in (2:ℝ)/n..π-2/n, f t := by
  have ha : (300:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have h1 : 2/(n:ℝ) ≤ 1 := by rw [div_le_iff₀ hp]; linarith
  have hab : 2/(n:ℝ) ≤ π - 2/n := by linarith [Real.pi_gt_three]
  let c := (2:ℝ)/(n:ℝ)^5
  have hc : Continuous (fun _ : ℝ => -c) := continuous_const
  have he : (∫ _t in (2:ℝ)/n..π-2/n, -c) ≤ ∫ t in (2:ℝ)/n..π-2/n, f t := by
    apply intervalIntegral.integral_mono_on hab (hc.intervalIntegrable _ _) (h.cont.intervalIntegrable _ _)
    intro t ht
    have hh := (h.bound t).trans
      (mul_le_mul_of_nonneg_left (wave_middle hn ht.1 ht.2) (by norm_num))
    rw [show 4*(1/(2*(n:ℝ)^5)) = c by unfold c; ring] at hh
    exact (abs_le.mp hh).1
  apply le_trans _ he
  rw [intervalIntegral.integral_const, smul_eq_mul]
  have hu : π - 2/(n:ℝ) - 2/n ≤ 4 := by linarith [Real.pi_lt_four, show 0 ≤ (2:ℝ)/n by positivity]
  have hx := mul_le_mul_of_nonneg_right hu (show 0 ≤ c by unfold c; positivity)
  rw [show (8:ℝ)/(n:ℝ)^5 = 4*c by unfold c; ring]
  linarith

theorem Control.opposite {n : ℕ} {f : ℝ → ℝ} (h : Control n f) (hn : 300 ≤ n) :
    -(64/(n:ℝ)^5) ≤ ∫ t in π-2/n..π, f t := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hg : Continuous (fun s : ℝ => f (π-s)) :=
    h.cont.comp (continuous_const.sub continuous_id)
  have hl : (0:ℝ) ≤ 2/n := by positivity
  have hu : 0 ≤ 4/((n:ℝ)*(n+1)) := by positivity
  have hq : -(4/((n:ℝ)*(n+1)) * (16/(n:ℝ)^3 * envelope n 0)) ≤
      ∫ s in (0:ℝ)..2/n, f (π-s) := by
    apply neg_integral_bound hn hg hl hu
    intro s hs ht
    have he : (n:ℝ)*s ≤ 2 := by rw [le_div_iff₀ hp] at ht; linarith
    apply le_trans ((h.bound (π-s)).trans (mul_le_mul_of_nonneg_left
      (wave_far hn hs he) (by norm_num)))
    exact le_of_eq (by ring)
  rw [intervalIntegral.integral_comp_sub_left, sub_zero] at hq
  apply le_trans _ hq
  rw [neg_le_neg_iff, show envelope n 0 = 1 by simp [envelope] ]
  field_simp
  <;> nlinarith

end Wave39824
end

noncomputable section
namespace Wave39824
open MeasureTheory
open scoped Real Interval

/-- The positive central contribution exceeds all three possible losses. -/
theorem Control.positive {n : ℕ} {f : ℝ → ℝ} (h : Control n f) (hn : 300 ≤ n) :
    0 < ∫ t in (0:ℝ)..π, f t := by
  have hI (a b : ℝ) : IntervalIntegrable f volume a b :=
    h.cont.intervalIntegrable _ _
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI 0 (π-2/n)) (hI _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (hI 0 (2/n)) (hI _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (hI 0 (1/n)) (hI _ _)]
  refine lt_of_lt_of_le ?_ (add_le_add (add_le_add (add_le_add
    (h.core hn) (h.shoulder hn)) (h.middle hn)) (h.opposite hn))
  ring_nf
  positivity

end Wave39824
end

/-! Recover the coefficients directly by integrating each finite Fourier series. -/
noncomputable section
namespace Wave39824
open Finset Polynomial MeasureTheory OMA.S_oeis_a039824
open scoped Real Interval

def scale (n : ℕ) : ℝ := ∏ r ∈ Icc 1 n, ((r:ℝ)+1)

lemma scale_pos (n : ℕ) : 0 < scale n :=
  prod_pos fun r _ => by positivity

lemma eval_wave (n : ℕ) (t : ℝ) :
    (P n).eval₂ (Nat.castRingHom ℂ) (cis t) = (scale n : ℂ) * wave n t := by
  rw [P, eval₂_finsetProd, scale, Complex.ofReal_prod, wave, ← prod_mul_distrib]
  refine prod_congr rfl (fun r hr => ?_)
  rw [eval₂_add, eval₂_one, eval₂_finsetSum, Complex.ofReal_add, Complex.ofReal_natCast,
    Complex.ofReal_one, fac_series, mul_div_cancel₀ _ (show (r:ℂ)+1 ≠ 0 by
      exact_mod_cast (show r+1 ≠ 0 by omega))]
  simp only [eval₂_X_pow]

def cosWave (n k : ℕ) (t : ℝ) := (spin n k t).re

lemma cosWave_cont (n k : ℕ) : Continuous (cosWave n k) :=
  Complex.continuous_re.comp (spin_cont _ _)

lemma cosWave_series {n m : ℕ} (hm : (P n).natDegree < m) (k : ℕ) (t : ℝ) :
    scale n * cosWave n k t =
    ∑ j ∈ range m, ((P n).coeff j : ℝ) * Real.cos (((j:ℝ)-k)*t) := by
  have hh : (scale n:ℂ) * spin n k t =
      ∑ j ∈ range m, ((P n).coeff j:ℂ) * cis (((j:ℝ)-k)*t) := by
    rw [spin, ← mul_assoc, ← eval_wave, eval₂_eq_sum_range' _ hm, sum_mul]
    refine sum_congr rfl (fun j hj => ?_)
    change ((P n).coeff j:ℂ) * cis t ^ j * cis (-((k:ℝ)*t)) = _
    rw [← cis_nat, mul_assoc, ← cis_add, sub_mul, sub_eq_add_neg]
  have he := congrArg Complex.re hh
  rw [Complex.re_sum] at he
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.natCast_re, Complex.natCast_im, cis_re] at he
  exact he

lemma cosine_int (j k : ℕ) :
    (∫ t in (0:ℝ)..π, Real.cos (((j:ℝ)-k)*t)) = if j = k then π else 0 := by
  split_ifs with he
  · subst j
    simp
  have hx : (j:ℝ)-k ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast he)
  have hz : Real.sin (((j:ℝ)-k)*π) = 0 := by
    simpa only [Int.cast_sub, Int.cast_natCast] using Real.sin_int_mul_pi ((j:ℤ)-k)
  rw [intervalIntegral.integral_comp_mul_left Real.cos hx, integral_cos, hz]
  simp

theorem recover (n k : ℕ) :
    (∫ t in (0:ℝ)..π, cosWave n k t) = ((P n).coeff k:ℝ) * (π / scale n) := by
  let m := (P n).natDegree+k+1
  have hm : (P n).natDegree < m := by omega
  have hk : k ∈ range m := mem_range.mpr (by omega)
  let u (j : ℕ) (t : ℝ) := ((P n).coeff j:ℝ) * Real.cos (((j:ℝ)-k)*t)
  have hu (j : ℕ) : Continuous (u j) := by unfold u; fun_prop
  have hf : (fun t => scale n * cosWave n k t) =
      (fun t => ∑ j ∈ range m, u j t) := funext (cosWave_series hm k)
  have hc : (∫ t in (0:ℝ)..π, scale n * cosWave n k t) = ((P n).coeff k:ℝ)*π := by
    rw [hf, intervalIntegral.integral_finsetSum
      (f := u) (fun j hj => (hu j).intervalIntegrable _ _)]
    unfold u
    simp_rw [intervalIntegral.integral_const_mul, cosine_int]
    simp [mul_ite, hk]
  rw [intervalIntegral.integral_const_mul] at hc
  rw [← mul_div_assoc, eq_div_iff (scale_pos n).ne', mul_comm]
  exact hc

end Wave39824
end

noncomputable section
namespace Wave39824
open Finset Polynomial MeasureTheory OMA.S_oeis_a039824
open scoped Real Interval

lemma translated (n k : ℕ) (x y t : ℝ) (h : (k:ℝ) = x+y) :
    cosWave n k t = (spin n x t).re * Real.cos (y*t) +
      (spin n x t).im * Real.sin (y*t) := by
  have e : spin n (k:ℝ) t = spin n x t * cis (-(y*t)) := by
    unfold spin
    rw [mul_assoc, ← cis_add, h, show -((x+y)*t) = -(x*t) + -(y*t) by ring]
  rw [cosWave, e, Complex.mul_re, cis_re, cis_im, Real.cos_neg, Real.sin_neg]
  ring

lemma bend_formula (n k : ℕ) : bend n (k+1) = fun t =>
    (2*cosWave n (k+1) t - cosWave n k t) - cosWave n (k+2) t := by
  funext t
  rw [translated n k ((k:ℝ)+1) (-1) t (by ring),
    translated n (k+2) ((k:ℝ)+1) 1 t (by push_cast; ring),
    neg_one_mul, one_mul, Real.cos_neg, Real.sin_neg, bend, cosWave, Nat.cast_add, Nat.cast_one]
  ring

lemma climb_formula (n k : ℕ) : climb n k = fun t =>
    6/(n:ℝ) * (cosWave n (k+1) t - cosWave n k t) := by
  funext t
  rw [translated n k ((k:ℝ)+1/2) (-(1/2)) t (by ring),
    translated n (k+1) ((k:ℝ)+1/2) (1/2) t (by push_cast; ring),
    neg_mul, Real.cos_neg, Real.sin_neg, show (1/2:ℝ)*t=t/2 by ring, climb]
  ring

/-- Strict concavity in a band more than two row-lengths wide. -/
theorem central_curve {n k : ℕ} (hn : 300 ≤ n)
    (hl : 4*center n ≤ 4*(k+1)+5*n) (hh : k+1 ≤ center n+n) :
    (P n).coeff k + (P n).coeff (k+2) < 2*(P n).coeff (k+1) := by
  have h1 : 4*(center n:ℝ) ≤ 4*((k+1:ℕ):ℝ)+5*n := by exact_mod_cast hl
  have h2 : ((k+1:ℕ):ℝ) ≤ (center n:ℝ)+n := by exact_mod_cast hh
  have h := (control_bend (k := k+1) hn (by linarith) (by linarith)).positive hn
  have hc : Continuous (fun t => 2*cosWave n (k+1) t - cosWave n k t) :=
    (continuous_const.mul (cosWave_cont _ _)).sub (cosWave_cont _ _)
  have htwo : Continuous (fun t => 2*cosWave n (k+1) t) :=
    continuous_const.mul (cosWave_cont _ _)
  rw [bend_formula, intervalIntegral.integral_sub (hc.intervalIntegrable _ _)
    ((cosWave_cont n (k+2)).intervalIntegrable _ _), intervalIntegral.integral_sub
    (htwo.intervalIntegrable _ _)
    ((cosWave_cont n k).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    recover, recover, recover] at h
  have h3 : ((P n).coeff k:ℝ) + ((P n).coeff (k+2):ℝ) < 2*((P n).coeff (k+1):ℝ) := by
    apply lt_of_mul_lt_mul_right _ (div_pos Real.pi_pos (scale_pos n)).le
    linarith
  exact_mod_cast h3

theorem central_rise {n k : ℕ} (hn : 300 ≤ n)
    (hl : 2*n + 10*k + 5 ≤ 10*center n) (hh : 6*center n ≤ 2*n+6*k+3) :
    (P n).coeff k < (P n).coeff (k+1) := by
  have h1 : 2*(n:ℝ)+10*k+5 ≤ 10*(center n:ℝ) := by exact_mod_cast hl
  have h2 : 6*(center n:ℝ) ≤ 2*n+6*(k:ℝ)+3 := by exact_mod_cast hh
  have h := (control_climb (k := k) hn (by linarith) (by linarith)).positive hn
  rw [climb_formula, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    ((cosWave_cont n (k+1)).intervalIntegrable _ _)
    ((cosWave_cont n k).intervalIntegrable _ _), recover, recover] at h
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h3 := pos_of_mul_pos_right h (by positivity : (0:ℝ) ≤ 6/n)
  have h4 := lt_of_mul_lt_mul_right (sub_pos.mp h3) (div_pos Real.pi_pos (scale_pos n)).le
  exact_mod_cast h4

end Wave39824
end

namespace Wave39824
open Finset Polynomial OMA.S_oeis_a039824

/-- The preceding integer just to the left of the central interval used for the climb. -/
def leftIndex (n : ℕ) := center n - n/4 - 1

lemma left_up {n : ℕ} (hn : 300 ≤ n) :
    (P n).coeff (leftIndex n) < (P n).coeff (leftIndex n + 1) := by
  have e := center_eq n
  have h2 : 3*n ≤ n^2 := by nlinarith
  apply central_rise hn <;> unfold leftIndex <;> omega

lemma convolve_up {n i : ℕ}
    (h : ∀ j ≤ i, (P n).coeff j < (P n).coeff (j+1)) :
    (P (n+1)).coeff i < (P (n+1)).coeff (i+1) := by
  have e : P (n+1) = P n * (1 + ∑ j ∈ range (n+1), X ^ (2*j+1)) := by
    unfold P
    rw [prod_Icc_succ_top (by omega : 1 ≤ n+1)]
  rw [e, mul_add, mul_one, Finset.mul_sum, coeff_add, coeff_add, finsetSum_coeff, finsetSum_coeff]
  refine Nat.add_lt_add_of_lt_of_le (h i le_rfl) (sum_le_sum fun j _ => ?_)
  rw [coeff_mul_X_pow', coeff_mul_X_pow']
  by_cases hji : 2*j+1 ≤ i
  · rw [if_pos hji, if_pos (by omega), show i+1-(2*j+1) = i-(2*j+1)+1 by omega]
    exact (h _ (by omega)).le
  · rw [if_neg hji]
    exact Nat.zero_le _

/-- Descend from a positive difference at the endpoint of a concave strip. -/
lemma go_left {n i : ℕ} (hn : 300 ≤ n) (hi : i ≤ leftIndex n)
    (hl : 4*center n ≤ 4*(i+1)+5*n) :
    (P n).coeff i < (P n).coeff (i+1) := by
  generalize he : leftIndex n - i = d
  induction d generalizing i with
  | zero =>
    have e : i = leftIndex n := by omega
    subst i
    exact left_up hn
  | succ d ih =>
    have hu : (P n).coeff (i+1) < (P n).coeff (i+2) := ih (i := i+1) (by omega) (by omega) (by omega)
    have hc := central_curve (k := i) hn hl (by unfold leftIndex at hi; omega)
    omega

set_option maxRecDepth 5000 in
theorem base300 : Profile39824.Shape 300 44855 :=
  Profile39824.read_check 2050 300 44855 (by decide +kernel) (by decide) (by decide) (by decide +kernel)

/-- Before the central strip, convolve differences in the previous row.
Within the strip, start at its right endpoint and use strict concavity. -/
theorem up_to_left {n : ℕ} (hn : 300 ≤ n) :
    ∀ i ≤ leftIndex n, (P n).coeff i < (P n).coeff (i+1) := by
  induction n, hn using Nat.le_induction with
  | base =>
    intro i hi
    have e := center_eq 300
    norm_num at e
    unfold leftIndex at hi
    exact (base300.2 i (by omega)).1 (by omega)
  | succ n hn ih =>
    intro i hi
    by_cases hold : i ≤ leftIndex n
    · exact convolve_up fun j hj => ih j (hj.trans hold)
    · apply go_left (by omega) hi
      rw [center_succ]
      unfold leftIndex at hold
      omega

theorem strict_extended (n k : ℕ) (hn : 300 ≤ n)
    (hk : k+2 ≤ center n+n+1)
    (hd : (P n).coeff (k+1) ≤ (P n).coeff k) :
    (P n).coeff (k+2) < (P n).coeff (k+1) := by
  have h : ¬ k ≤ leftIndex n := fun h => (up_to_left hn k h).not_ge hd
  unfold leftIndex at h
  have hc := central_curve (k := k) hn (by omega) (by omega)
  omega

theorem strict (n k : ℕ) (hn : 300 ≤ n)
    (hk : k+2 < n^2-(n^2-n+4)/2)
    (hd : (P n).coeff (k+1) ≤ (P n).coeff k) :
    (P n).coeff (k+2) < (P n).coeff (k+1) := by
  have e := center_eq n
  exact strict_extended n k hn (by omega) hd

end Wave39824

theorem OMA.solution : OMA.R_oeis_a039824_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro n k hl _ _ hk h
  exact (Wave39824.strict n k (by omega) hk h).le
