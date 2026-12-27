import OMAStatements.S_arxiv_2603_29973
import Mathlib

/- Sun's three type X series for 1/π (Conjecture 2.1, arXiv:2603.29973).
Adapted from Amogh Shrivastava, Proof of Z.-W. Sun’s type X series for 1/π,
aiXiv 2612.10105v1, Theorem 1.1. The telescoping certificates come from
the accompanying mathematical data. The elliptic evaluations below use
real differential equations and Wallis's product.

1. Trinomial coefficients, Legendre polynomials and local analytic bounds. -/

namespace Sun
noncomputable section
open Polynomial
variable {K : Type} [Field K]

def quad (b c : K) : K[X] := X^2 + C b * X + C c

def T (b c : K) (n : ℕ) := ((quad b c)^n).coeff n
def U (b c : K) (n : ℕ) := (X * (quad b c)^n).coeff n

@[simp] theorem T0 (b c : K) : T b c 0 = 1 := by simp [T]
@[simp] theorem U0 (b c : K) : U b c 0 = 0 := by simp [U]

lemma qder (b c : K) (n : ℕ) :
    derivative (quad b c ^ (n+1)) = C ((n:K)+1) *
      (C 2 * (X * quad b c ^ n) + C b * quad b c ^ n) := by
  rw [derivative_pow]
  simp [quad, derivative_add, derivative_mul, derivative_X, derivative_C, derivative_pow]
  ring

variable [CharZero K]
lemma Trec (b c : K) (n : ℕ) : T b c (n+1) = 2 * U b c n + b * T b c n := by
  have h := congrArg (fun f : K[X] => f.coeff n) (qder b c n)
  simp only [coeff_derivative, coeff_C_mul, coeff_add] at h
  apply mul_right_cancel₀ (show (n:K)+1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero n)
  unfold T U
  rw [h, mul_comm]

lemma Urec (b c : K) (n : ℕ) :
    ((n:K)+2)*U b c (n+1) = ((n:K)+1)*(b * U b c n + 2*c*T b c n) := by
  have h := congrArg (fun f : K[X] => f.coeff (n+1))
    (congrArg (fun g => X * (X * g)) (qder b c n))
  have p : ∀ P : K[X], (X * derivative P).coeff n = P.coeff n * n := by
    intro P
    cases n <;> simp [coeff_derivative]
  simp only [coeff_X_mul, p, mul_add, mul_left_comm (X : K[X]) (C _), coeff_C_mul, coeff_add] at h
  have h' := congrArg (fun f : K[X] => f.coeff n)
    (show quad b c ^ (n+1) = X * (X * quad b c ^ n) + C b * (X * quad b c ^ n) +
      C c * quad b c ^ n by rw [pow_succ']; unfold quad; ring)
  simp only [coeff_add, coeff_C_mul] at h'
  unfold U T
  rw [coeff_X_mul]
  linear_combination 2*((n:K)+1)*h' - h

def P (n : ℕ) (x : K) := T (2*x) (x^2-1) n / 2^n
def R (n : ℕ) (x : K) := U (2*x) (x^2-1) n / 2^n
@[simp] lemma P0 (x : K) : P 0 x = 1 := by simp [P]
omit [CharZero K] in
@[simp] lemma R0 (x : K) : R 0 x = 0 := by simp [R]

lemma Prec (n : ℕ) (x : K) : P (n+1) x = x * P n x + R n x := by
  unfold P R
  rw [Trec, pow_succ]
  field_simp
  ring

lemma Rrec (n : ℕ) (x : K) :
    R (n+1) x = ((n:K)+1)/(n+2) * (x * R n x + (x^2-1) * P n x) := by
  have hn : (n:K)+2 ≠ 0 := by exact_mod_cast (show n+2 ≠ 0 by omega)
  unfold P R
  rw [pow_succ]
  field_simp
  linear_combination (2:K)^n * Urec (2*x) (x^2-1) n

lemma Pthree (n : ℕ) (x : K) :
    ((n:K)+2)*P (n+2) x = (2*n+3)*x*P (n+1) x - (n+1)*P n x := by
  have hn : (n:K)+2 ≠ 0 := by exact_mod_cast (show n+2 ≠ 0 by omega)
  rw [Prec (n+1), Rrec, Prec]
  field_simp
  ring

lemma Tscale (n : ℕ) (x s : K) :
    T (s*x) ((s^2*(x^2-1))/4) n = s^n * P n x ∧
    U (s*x) ((s^2*(x^2-1))/4) n = s^(n+1) * R n x / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : (n:K)+2 ≠ 0 := by exact_mod_cast (show n+2 ≠ 0 by omega)
    constructor
    · rw [Trec, ih.1, ih.2, Prec, pow_succ]
      ring
    · apply mul_left_cancel₀ hn
      rw [Urec, ih.1, ih.2, Rrec, pow_succ s (n+1), pow_succ]
      field_simp
      ring

end
end Sun

namespace Sun
noncomputable section
variable {K : Type} [NontriviallyNormedField K] [CharZero K]
lemma Pan (n : ℕ) (x : K) : AnalyticAt K (P n) x ∧ AnalyticAt K (R n) x := by
  induction n with
  | zero =>
    rw [show (P 0 : K → K) = fun _ => 1 from funext P0,
        show (R 0 : K → K) = fun _ => 0 from funext R0]
    exact ⟨analyticAt_const, analyticAt_const⟩
  | succ n ih =>
    rw [funext (Prec (K:=K) n), funext (Rrec (K:=K) n)]
    obtain ⟨a,b⟩ := ih
    constructor <;> fun_prop

lemma Pder (n : ℕ) (x : K) (hx : x^2-1 ≠ 0) :
    HasDerivAt (P n) (((n:K)+1)*R n x/(x^2-1)) x ∧
    HasDerivAt (R n) (n * P n x) x := by
  induction n with
  | zero =>
    simp only [R0,P0,Nat.cast_zero, mul_zero,zero_mul,zero_div]
    rw [show (P 0 : K → K) = fun _ => 1 from funext P0,
        show (R 0 : K → K) = fun _ => 0 from funext R0]
    exact ⟨hasDerivAt_const _ _,hasDerivAt_const _ _⟩
  | succ n ih =>
    have hn : (n:K)+2 ≠ 0 := by exact_mod_cast (show n+2 ≠ 0 by omega)
    rw [funext (Prec (K:=K) n), funext (Rrec (K:=K) n)]
    have I := hasDerivAt_id' x
    constructor
    · convert (I.mul ih.1).add ih.2 using 1
      all_goals first | rfl | (push_cast; field_simp; ring)
    · convert (((I.mul ih.2).add (((I.pow 2).sub_const 1).mul ih.1)).const_mul
        (((n:K)+1)/(n+2))) using 1
      all_goals first | rfl | (simp only [Pi.pow_apply,Nat.cast_succ,show (2:ℕ)-1=1 from rfl,pow_one]; field_simp; ring)

end
end Sun

namespace Sun
noncomputable section
open Complex Filter Topology
lemma shrink {u v : ℂ} {C a : ℝ} (hu : ‖u+v‖ ≤ C) (hv : ‖u-v‖ ≤ C)
    (ha : 0 ≤ a) (ha' : a ≤ 1) : ‖u+(a:ℂ)*v‖ ≤ C := by
  have h : u+(a:ℂ)*v = (((1+a)/2 : ℝ):ℂ)*(u+v) + (((1-a)/2 : ℝ):ℂ)*(u-v) := by
    push_cast
    ring
  rw [h]
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ (1+a)/2),
    Real.norm_of_nonneg (by linarith : 0 ≤ (1-a)/2)]
  nlinarith

lemma Pbound {x w : ℂ} {B : ℝ} (hw : w ≠ 0) (hb : 0 ≤ B)
    (hp : ‖x+w‖ + ‖(x^2-1-w^2)/w‖ ≤ B)
    (hm : ‖x-w‖ + ‖(x^2-1-w^2)/w‖ ≤ B) (n : ℕ) :
    ‖P n x‖ ≤ B^n ∧ ‖R n x / w‖ ≤ B^n := by
  suffices hh : ‖P n x + R n x / w‖ ≤ B^n ∧ ‖P n x - R n x / w‖ ≤ B^n by
    constructor
    · simpa using shrink hh.1 hh.2 le_rfl (show (0:ℝ) ≤ 1 by norm_num)
    · have hv : ‖R n x / w - P n x‖ ≤ B^n := by rw [norm_sub_rev]; exact hh.2
      have hu := hh.1
      rw [add_comm] at hu
      simpa using shrink hu hv le_rfl (show (0:ℝ) ≤ 1 by norm_num)
  induction n with
  | zero => simp
  | succ n ih =>
    let v := (x*R n x+(x^2-1)*P n x)/w
    have pt : ‖P n x‖ ≤ B^n := by
      simpa using shrink ih.1 ih.2 le_rfl (show (0:ℝ) ≤ 1 by norm_num)
    have plus : ‖P (n+1) x + v‖ ≤ B^(n+1) := by
      rw [show P (n+1) x + v = (x+w)*(P n x+R n x/w)+(x^2-1-w^2)/w*P n x by
        unfold v; rw [Prec]; field_simp; ring]
      apply (norm_add_le _ _).trans
      rw [norm_mul,norm_mul,pow_succ' B n]
      refine le_trans (add_le_add (mul_le_mul_of_nonneg_left ih.1 (norm_nonneg _))
        (mul_le_mul_of_nonneg_left pt (norm_nonneg _))) ?_
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right hp (by positivity)
    have minus : ‖P (n+1) x - v‖ ≤ B^(n+1) := by
      rw [show P (n+1) x - v = (x-w)*(P n x-R n x/w)-(x^2-1-w^2)/w*P n x by
        unfold v; rw [Prec]; field_simp; ring]
      apply (norm_sub_le _ _).trans
      rw [norm_mul,norm_mul,pow_succ' B n]
      refine le_trans (add_le_add (mul_le_mul_of_nonneg_left ih.2 (norm_nonneg _))
        (mul_le_mul_of_nonneg_left pt (norm_nonneg _))) ?_
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right hm (by positivity)
    have ha : 0 ≤ ((n:ℝ)+1)/(n+2) := by positivity
    have ha' : ((n:ℝ)+1)/(n+2) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have h1 := shrink plus minus ha ha'
    have h2 := shrink (v := -v) (by simpa [sub_eq_add_neg] using minus)
      (by simpa using plus) ha ha'
    push_cast at h1 h2
    rw [Rrec, mul_div_assoc]
    exact ⟨h1, by simpa only [mul_neg, ← sub_eq_add_neg] using h2⟩
end
end Sun

namespace Sun
noncomputable section
open Complex Filter Topology
lemma small_shift {x : ℝ} (hx : x^2 ≤ 1) :
    ∃ w : ℂ, w ≠ 0 ∧ ‖(x:ℂ)+w‖ + ‖((x:ℂ)^2-1-w^2)/w‖ < 11/10 ∧
    ‖(x:ℂ)-w‖ + ‖((x:ℂ)^2-1-w^2)/w‖ < 11/10 := by
  rcases hx.eq_or_lt with h|h
  · have hh : (x:ℂ)^2 = 1 := by exact_mod_cast h
    have hv : ‖(x:ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> nlinarith
    refine ⟨((1/40:ℝ):ℂ), by norm_num, ?_, ?_⟩
    · rw [hh, sub_self, zero_sub, neg_div, sq, mul_div_cancel_right₀ _ (by norm_num : ((1/40:ℝ):ℂ) ≠ 0), norm_neg]
      have hs := norm_add_le (x:ℂ) ((1/40:ℝ):ℂ)
      norm_num at hv hs ⊢
      linarith
    · rw [hh, sub_self, zero_sub, neg_div, sq, mul_div_cancel_right₀ _ (by norm_num : ((1/40:ℝ):ℂ) ≠ 0), norm_neg]
      have hs := norm_sub_le (x:ℂ) ((1/40:ℝ):ℂ)
      norm_num at hv hs ⊢
      linarith
  · let r := Real.sqrt (1-x^2)
    have hr : 0 < r := Real.sqrt_pos.2 (by linarith)
    have he : r^2 = 1-x^2 := Real.sq_sqrt (by linarith)
    have hh : (x:ℂ)^2-1-(r*I)^2 = 0 := by
      rw [mul_pow, I_sq, ← ofReal_pow r, he]; push_cast; ring
    refine ⟨r*I, mul_ne_zero (by exact_mod_cast hr.ne') I_ne_zero, ?_, ?_⟩
    · rw [hh, zero_div, norm_zero, add_zero]
      have hu : ‖(x:ℂ)+r*I‖^2 = 1 := by
        simp [Complex.sq_norm, normSq_apply]; nlinarith
      nlinarith
    · rw [hh, zero_div, norm_zero, add_zero]
      have hu : ‖(x:ℂ)-r*I‖^2 = 1 := by
        simp [Complex.sq_norm, normSq_apply]; nlinarith
      nlinarith

lemma nearP {x : ℝ} (hx : x^2 ≤ 1) :
    ∀ᶠ z in 𝓝 (x:ℂ), ∀ n, ‖P n z‖ ≤ (11/10:ℝ)^n := by
  obtain ⟨w,hw,hp,hm⟩ := small_shift hx
  have cp : Continuous (fun z : ℂ => ‖z+w‖ + ‖(z^2-1-w^2)/w‖) := by fun_prop
  have cm : Continuous (fun z : ℂ => ‖z-w‖ + ‖(z^2-1-w^2)/w‖) := by fun_prop
  filter_upwards [cp.continuousAt.eventually (gt_mem_nhds hp),
    cm.continuousAt.eventually (gt_mem_nhds hm)] with z h1 h2 n
  exact (Pbound hw (by norm_num) (le_of_lt h1) (le_of_lt h2) n).1
end
end Sun

namespace Sun
noncomputable section
open Filter Topology Set

def base {K : Type} [Field K] (k : ℕ) (x y z : K) : K :=
  (k.centralBinom:K) * z^k * P k x * P (2*k) y

lemma castP (n : ℕ) (x : ℝ) : Complex.ofReal (P n x) = P n (x:ℂ) ∧ Complex.ofReal (R n x) = R n (x:ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Prec, Rrec]
    push_cast
    simp [ih.1,ih.2]

lemma castBase (k : ℕ) (x y z : ℝ) : Complex.ofReal (base k x y z) = base k (x:ℂ) (y:ℂ) (z:ℂ) := by
  unfold base
  push_cast
  rw [(castP _ _).1, (castP _ _).1]

lemma baseBound {x y z : ℂ} (hx : ∀ n, ‖P n x‖ ≤ (11/10:ℝ)^n)
    (hy : ∀ n, ‖P n y‖ ≤ (11/10:ℝ)^n) (hz : ‖z‖ < 1/6) (k : ℕ) :
    ‖base k x y z‖ ≤ (9/10:ℝ)^k := by
  have h : (k.centralBinom:ℝ) ≤ 4^k := by exact_mod_cast Nat.centralBinom_le_four_pow k
  unfold base
  rw [norm_mul,norm_mul,norm_mul,Complex.norm_natCast,norm_pow]
  calc
    _ ≤ 4^k*(1/6:ℝ)^k*(11/10)^k*(11/10)^(2*k) := by
      gcongr
      · exact hx k
      · exact hy (2*k)
    _ ≤ _ := by
      rw [pow_mul, ← mul_pow, ← mul_pow, ← mul_pow]
      gcongr
      norm_num

def series (j : ℕ) (x y z : ℝ → ℝ) (k : ℕ) (p : ℝ) :=
  (k:ℝ)^j * base k (x p) (y p) (z p)

lemma baseSum {x y z : ℝ → ℝ} {p : ℝ} (hx : x p ^2 ≤ 1)
    (hy : y p ^2 ≤ 1) (hz : |z p| < 1/6) (j : ℕ) :
    Summable (fun k => series j x y z k p) := by
  apply Summable.of_norm
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    ?_ (summable_pow_mul_geometric_of_norm_lt_one j (r:=(9/10:ℝ)) (by norm_num))
  intro k
  unfold series
  rw [norm_mul, norm_pow, Real.norm_natCast, ← Complex.norm_real (base ..), castBase]
  exact mul_le_mul_of_nonneg_left
    (baseBound (nearP hx).self_of_nhds (nearP hy).self_of_nhds
      (by simpa [Real.norm_eq_abs] using hz) k) (by positivity)
end
end Sun

/- 2. Convergence of all derivatives by local uniform convergence over ℂ. -/

namespace Sun
noncomputable section
open Filter Topology Set
def rest (f : ℂ → ℂ) (x : ℝ) := (f x).re

lemma restAn {x : ℝ} {f : ℂ → ℂ} (h : AnalyticAt ℂ f (x:ℂ)) : AnalyticAt ℝ (rest f) x := by
  have ha : AnalyticAt ℝ f (x:ℂ) := h.restrictScalars
  exact (Complex.reCLM.analyticAt _).comp (ha.comp (Complex.ofRealCLM.analyticAt x))

lemma restD {x : ℝ} {f : ℂ → ℂ} (h : AnalyticAt ℂ f (x:ℂ)) :
    deriv (rest f) =ᶠ[𝓝 x] rest (deriv f) := by
  filter_upwards [Complex.continuous_ofReal.continuousAt.eventually h.eventually_analyticAt] with y hy
  exact hy.differentiableAt.hasDerivAt.real_of_complex.deriv

def Jets (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (p : ℝ) :=
  AnalyticAt ℝ f p ∧ (∀ n, AnalyticAt ℝ (F n) p) ∧
  ∀ r, Tendsto (fun n => iteratedDeriv r (F n) p) atTop (𝓝 (iteratedDeriv r f p))
lemma iterAn {f : ℂ → ℂ} {z : ℂ} (h : AnalyticAt ℂ f z) (n : ℕ) : AnalyticAt ℂ (iteratedDeriv n f) z := by
  induction n with
  | zero => simpa
  | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv

lemma restIter {x : ℝ} {f : ℂ → ℂ} (h : AnalyticAt ℂ f (x:ℂ)) (r : ℕ) :
    iteratedDeriv r (rest f) =ᶠ[𝓝 x] rest (iteratedDeriv r f) := by
  induction r with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    exact ih.deriv.trans (restD (iterAn h n))

def block {K : Type} [AddCommMonoid K] (g : ℕ → K → K) (n : ℕ) (x : K) :=
  ∑ k ∈ Finset.range n, g k x

lemma normJets {g : ℕ → ℂ → ℂ} {U : Set ℂ} {u : ℕ → ℝ} {p : ℝ}
    (hu : Summable u) (hg : ∀ k, DifferentiableOn ℂ (g k) U) (hU : IsOpen U)
    (hb : ∀ k, ∀ z ∈ U, ‖g k z‖ ≤ u k) (hp : (p:ℂ) ∈ U) :
    Jets (fun n => rest (block g n)) (rest (fun w => ∑' k, g k w)) p := by
  let F := fun (t : Finset ℕ) w => ∑ i ∈ t, g i w
  let f := fun w => ∑' k, g k w
  have h0 : TendstoLocallyUniformlyOn F f atTop U :=
    (tendstoUniformlyOn_tsum hu hb).tendstoLocallyUniformlyOn
  have hF : ∀ t, DifferentiableOn ℂ (F t) U :=
    fun _ => DifferentiableOn.fun_sum (fun i _ => hg i)
  have hf := h0.differentiableOn (Eventually.of_forall hF) hU
  have ha : AnalyticAt ℂ f (p:ℂ) := hf.analyticAt (hU.mem_nhds hp)
  have hA : ∀ t, AnalyticAt ℂ (F t) (p:ℂ) :=
    fun t => (hF t).analyticAt (hU.mem_nhds hp)
  refine ⟨restAn ha, fun n => restAn (hA (Finset.range n)), fun r => ?_⟩
  have hlim : TendstoLocallyUniformlyOn (fun t => iteratedDeriv r (F t))
      (iteratedDeriv r f) atTop U := by
    induction r with
    | zero => simpa
    | succ n ih =>
      simp only [iteratedDeriv_succ]
      apply ih.deriv _ hU
      exact Eventually.of_forall fun t z hz =>
        (iterAn ((hF t).analyticAt (hU.mem_nhds hz)) n).differentiableAt.differentiableWithinAt
  change Tendsto (fun n => iteratedDeriv r (rest (F (Finset.range n))) p)
    atTop (𝓝 (iteratedDeriv r (rest f) p))
  simp_rw [(restIter ha r).eq_of_nhds, fun t => (restIter (hA t) r).eq_of_nhds]
  exact (Complex.continuous_re.continuousAt.tendsto.comp (hlim.tendsto_at hp)).comp tendsto_finset_range
end
end Sun

namespace Sun
noncomputable section
open Filter Topology Set
def Lift (x : ℝ → ℝ) (p : ℝ) :=
  ∃ f : ℂ → ℂ, AnalyticAt ℂ f (p:ℂ) ∧ ∀ᶠ (t : ℝ) in 𝓝 p, f t = (x t:ℂ)

lemma seriesJets {x y z : ℝ → ℝ} {p : ℝ} (lx : Lift x p) (ly : Lift y p) (lz : Lift z p)
    (hx : x p ^2 ≤ 1) (hy : y p ^2 ≤ 1) (hz : |z p| < 1/6) (j : ℕ) :
    Jets (block (series j x y z)) (fun t => ∑' k, series j x y z k t) p := by
  obtain ⟨a,ha,ea⟩ := lx
  obtain ⟨b,hb,eb⟩ := ly
  obtain ⟨c,hc,ec⟩ := lz
  let g := fun (k : ℕ) (t : ℂ) => (k:ℂ)^j * base k (a t) (b t) (c t)
  have hs : ∀ᶠ (t : ℝ) in 𝓝 p, ∀ k, g k t = (series j x y z k t : ℂ) := by
    filter_upwards [ea,eb,ec] with t e1 e2 e3 k
    unfold g series
    rw [e1,e2,e3,Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast,castBase]
  have hf : (fun t => ∑' k, series j x y z k t) =ᶠ[𝓝 p] rest (fun w => ∑' k, g k w) := by
    filter_upwards [hs] with t ht
    unfold rest
    simp_rw [ht]
    rw [← Complex.ofReal_tsum, Complex.ofReal_re]
  have hF (n : ℕ) : block (series j x y z) n =ᶠ[𝓝 p] rest (block g n) := by
    filter_upwards [hs] with t ht
    unfold rest block
    simp_rw [ht]
    rw [← Complex.ofReal_sum, Complex.ofReal_re]
  have ha' := ha.continuousAt.tendsto
  have hb' := hb.continuousAt.tendsto
  have hc' := hc.continuousAt.norm.tendsto
  rw [ea.self_of_nhds] at ha'
  rw [eb.self_of_nhds] at hb'
  rw [ec.self_of_nhds, Complex.norm_real, Real.norm_eq_abs] at hc'
  let u := fun k : ℕ => (k:ℝ)^j * (9/10:ℝ)^k
  have hloc : ∀ᶠ t in 𝓝 (p:ℂ), ∀ k, DifferentiableAt ℂ (g k) t ∧ ‖g k t‖ ≤ u k := by
    filter_upwards [ha.eventually_analyticAt,hb.eventually_analyticAt,hc.eventually_analyticAt,
      ha'.eventually (nearP hx),hb'.eventually (nearP hy),hc'.eventually (gt_mem_nhds hz)]
      with t at' bt ct e1 e2 e3 k
    constructor
    · have ha₁ := (Pan k (a t)).1.comp at'
      have hb₁ := (Pan (2*k) (b t)).1.comp bt
      exact (analyticAt_const.mul (((analyticAt_const.mul (ct.pow k)).mul ha₁).mul hb₁)).differentiableAt
    · unfold g u
      rw [norm_mul, norm_pow, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left (baseBound e1 e2 e3 k) (by positivity)
  obtain ⟨U,hu,ho,hp⟩ := mem_nhds_iff.mp hloc
  have ht : Summable u := summable_pow_mul_geometric_of_norm_lt_one j (by norm_num)
  obtain ⟨h0,h1,h2⟩ := normJets (g:=g) ht
    (fun k t h => ((hu h k).1).differentiableWithinAt) ho (fun k _ h => (hu h k).2) hp
  refine ⟨h0.congr hf.symm, fun n => (h1 n).congr (hF n).symm, fun r => ?_⟩
  simp_rw [hf.iteratedDeriv_eq r, fun n => (hF n).iteratedDeriv_eq r]
  exact h2 r
end
end Sun

/- 3. A kernel polynomial checker. Split positive and negative coefficients
and recover bivariate polynomials from bounded digits in two bases. -/

namespace Sun.Pack
open Polynomial
private lemma digits (b : ℕ) (hb : 0 < b) (n : ℕ) (f g : ℕ → ℕ)
    (hf : ∑ i ∈ Finset.range n, f i < b) (hg : ∑ i ∈ Finset.range n, g i < b)
    (he : ∑ i ∈ Finset.range n, f i * b^i = ∑ i ∈ Finset.range n, g i * b^i) :
    ∀ i < n, f i = g i := by
  induction n generalizing f g with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ'] at hf hg
    simp only [Finset.sum_range_succ' (n:=n),pow_succ,pow_zero,mul_one,
      ← mul_assoc,← Finset.sum_mul] at he
    have z := congrArg (fun u => u % b) he
    simp only [add_comm (_ * b) _, Nat.add_mul_mod_self_right] at z
    rw [Nat.mod_eq_of_lt (show f 0 < b by omega), Nat.mod_eq_of_lt (show g 0 < b by omega)] at z
    rw [z] at he
    have h := Nat.eq_of_mul_eq_mul_right hb (Nat.add_right_cancel he)
    intro i hi
    cases i with
    | zero => exact z
    | succ i =>
      exact ih (fun j => f (j+1)) (fun j => g (j+1)) (by omega) (by omega) h i (by omega)

lemma unique {b : ℕ} {p q : ℕ[X]} (hp : p.eval 1 < b) (hq : q.eval 1 < b)
    (he : p.eval b = q.eval b) : p = q := by
  let n := p.natDegree + q.natDegree + 1
  have ha : p.natDegree < n := by unfold n; omega
  have hb : q.natDegree < n := by unfold n; omega
  have bp : 0 < b := by omega
  rw [eval_eq_sum_range' ha] at hp
  rw [eval_eq_sum_range' hb] at hq
  simp only [one_pow,mul_one] at hp hq
  rw [eval_eq_sum_range' ha,eval_eq_sum_range' hb] at he
  apply Polynomial.ext
  intro i
  by_cases hi : i < n
  · exact digits b bp n p.coeff q.coeff hp hq he i hi
  · rw [coeff_eq_zero_of_natDegree_lt (show p.natDegree < i by omega),
      coeff_eq_zero_of_natDegree_lt (show q.natDegree < i by omega)]

noncomputable def readAt {S : Type} [CommSemiring S] (a b : S) : S[X][X] →+* S :=
  (evalRingHom b).comp (mapRingHom (evalRingHom a))

lemma unique₂ {a b : ℕ} {p q : ℕ[X][X]}
    (hp : readAt 1 1 p < a) (hq : readAt 1 1 q < a)
    (hr : readAt a 1 p < b) (hs : readAt a 1 q < b)
    (he : readAt a b p = readAt a b q) : p = q := by
  have h : p.map (evalRingHom a) = q.map (evalRingHom a) := unique hr hs he
  apply Polynomial.ext
  intro i
  have hc := congrArg (fun r : ℕ[X] => r.coeff i) h
  simp only [coeff_map,coe_evalRingHom] at hc
  have aux (r : ℕ[X][X]) : (r.coeff i).eval 1 ≤ readAt 1 1 r := by
    change _ ≤ (r.map (evalRingHom 1)).eval 1
    rw [eval_eq_sum_range' (p := r.map (evalRingHom 1)) (n := (r.map (evalRingHom 1)).natDegree+i+1) (by omega)]
    simp only [one_pow,mul_one,coeff_map,coe_evalRingHom]
    exact Finset.single_le_sum (f := fun j => (r.coeff j).eval 1)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (show i < (r.map (evalRingHom 1)).natDegree+i+1 by omega))
  exact unique ((aux p).trans_lt hp) ((aux q).trans_lt hq) hc
end Sun.Pack

namespace Sun.Pack
open Polynomial
inductive E
| nat (n : ℕ)
| p
| k
| neg (a : E)
| add (a b : E)
| mul (a b : E)
instance (n : ℕ) : OfNat E n := ⟨E.nat n⟩
instance : Add E := ⟨E.add⟩
instance : Mul E := ⟨E.mul⟩
instance : Neg E := ⟨E.neg⟩
instance : Sub E := ⟨fun a b => a + -b⟩
instance : Pow E ℕ := ⟨fun a n => Nat.rec (motive:=fun _ => E) 1 (fun _ t => a*t) n⟩

def split {R : Type} [CommSemiring R] (x y : R) : E → R × R
  | .nat n => (n,0)
  | .p => (x,0)
  | .k => (y,0)
  | .neg a => (split x y a).swap
  | .add a b =>
    let u := split x y a
    let v := split x y b
    (u.1+v.1,u.2+v.2)
  | .mul a b =>
    let u := split x y a
    let v := split x y b
    (u.1*v.1+u.2*v.2,u.1*v.2+u.2*v.1)

lemma split_map {R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (x y : R) (e : E) :
    Prod.map f f (split x y e) = split (f x) (f y) e := by
  induction e with
  | nat n => simp [split]
  | p => simp [split]
  | k => simp [split]
  | neg a ih => simp [split, ← ih, Prod.map]
  | add a b i j => simp [split, ← i, ← j, Prod.map]
  | mul a b i j => simp [split, ← i, ← j, Prod.map]

noncomputable def val (x y : ℝ) : E → ℝ
  | .nat n => n
  | .p => x
  | .k => y
  | .neg a => -val x y a
  | .add a b => val x y a + val x y b
  | .mul a b => val x y a * val x y b

lemma split_val (x y : ℝ) (e : E) :
    val x y e = (split x y e).1 - (split x y e).2 := by
  induction e <;> simp [val,split, *] <;> ring

def test (a b : ℕ) (e : E) : Bool :=
  let u := split 1 1 e
  let v := split a 1 e
  let w := split a b e
  decide (u.1 < a ∧ u.2 < a ∧ v.1 < b ∧ v.2 < b ∧ w.1 = w.2)

theorem sound (e : E) {a b : ℕ} (h : test a b e = true) (x y : ℝ) : val x y e = 0 := by
  let u := split (C X : ℕ[X][X]) X e
  have hu (c d : ℕ) : Prod.map (readAt c d) (readAt c d) u = split c d e := by
    unfold u
    rw [split_map]
    simp [readAt]
  have he : u.1 = u.2 := by
    unfold test at h
    simp only [decide_eq_true_eq, ← hu,Prod.map_fst,Prod.map_snd] at h
    exact unique₂ h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
  let f : ℕ[X][X] →+* ℝ := eval₂RingHom (eval₂RingHom (Nat.castRingHom ℝ) x) y
  have hv : Prod.map f f u = split x y e := by
    unfold u
    rw [split_map (R:=ℕ[X][X]) (S:=ℝ) f (C X) X e]
    simp [f]
  rw [split_val, ← hv, Prod.map_fst, Prod.map_snd, he, sub_self]
end Sun.Pack

/- 4. Connection and shift matrices for the four Legendre products.
The Euler operator raises the common denominator exponent by one. -/

namespace Sun.Pack
open E

def dp : E → E
| .nat _ => 0
| .p => 1
| .k => 0
| .neg x => -dp x
| .add x y => dp x + dp y
| .mul x y => dp x*y + x*dp y

def up : E → E
| .nat n => .nat n
| .p => p
| .k => k+1
| .neg x => -up x
| .add x y => up x+up y
| .mul x y => up x*up y

structure Row where
  a : E
  b : E
  c : E
  d : E

def Row.scale (v : Row) (x : E) : Row := ⟨x*v.a,x*v.b,x*v.c,x*v.d⟩
def Row.map (v : Row) (f : E → E) : Row := ⟨f v.a,f v.b,f v.c,f v.d⟩
instance : Add Row := ⟨fun v w => ⟨v.a+w.a,v.b+w.b,v.c+w.c,v.d+w.d⟩⟩
instance : Sub Row := ⟨fun v w => ⟨v.a-w.a,v.b-w.b,v.c-w.c,v.d-w.d⟩⟩

structure Curve where
  L : E
  Q : E
  X : E
  Y : E
  Z : E
  D : E
  om : E
  zz : E
  ax : E
  bx : E
  ay : E
  byy : E
  yy : E
  coeff : Row
  sat : Row
  c0 : E
  c1 : E
  c2 : E

def mst (t : Curve) (v : Row) : Row :=
  let r := k*t.zz-t.om
  let a := (k+1)*t.ax
  let b := (k+1)*t.bx
  let c := (2*k+1)*t.ay
  let d := (2*k+1)*t.byy
  ⟨(r-b-d)*v.a - a*v.b - d*v.c,
   (r+b-d)*v.b + a*v.a - d*v.d,
   (r-b+t.yy+d)*v.c - a*v.d + c*v.a,
   (r+b+t.yy+d)*v.d + a*v.c + c*v.b⟩

def adv (t : Curve) (i : ℕ) (v : Row) : Row :=
  (v.map dp).scale (p*t.D) + mst t v - v.scale (E.nat i*p*dp t.D)

def den (t : Curve) := (k+1)^2*(k+2)*(2*k+3)*t.Q^2*t.L
def sst (t : Curve) (v : Row) : Row :=
  let u := v.map up
  let a := (k+2)*t.L
  let b := -(k+1)*t.L
  let c := (2*k+3)*t.X
  let d := -(2*k+1)*(2*k+3)*t.Q
  let e := (4*k+3)*(2*k+3)*t.Q
  let f := -(4*k+5)*(2*k+1)*t.Y
  let g := (4*k+5)*(4*k+3)*t.Y-(2*k+2)^2*t.Q
  Row.scale ⟨b*(d*u.b + f*u.d), a*(d*u.a + f*u.c)+c*(d*u.b+f*u.d),
     b*(e*u.b + g*u.d),a*(e*u.a+g*u.c)+c*(e*u.b+g*u.d)⟩ ((2*k+1)*t.Z)

def first : Row := ⟨1,0,0,0⟩
def second (t : Curve) : Row :=
  first.scale ((t.c0-t.c2*k)*t.D) + (adv t 0 first).scale t.c1

def opG (t : Curve) : Row :=
  let v := adv t 0 first
  let w := adv t 1 v
  first.scale (t.coeff.a*t.D^3) + v.scale (t.coeff.b*t.D^2) +
    w.scale (t.coeff.c*t.D) + (adv t 2 w).scale t.coeff.d

def opS (t : Curve) : Row :=
  let v := second t
  let w := adv t 1 v
  v.scale (t.sat.a*t.D^2) + w.scale (t.sat.b*t.D) + (adv t 2 w).scale t.sat.c

def resid (t : Curve) (op cert : Row) : Row :=
  (op+cert).scale (den t) - sst t cert

end Sun.Pack

namespace Sun.Pack
open E

def oneG (t : Curve) : Row :=
  ⟨k*t.zz-t.om-(k+1)*t.bx-(2*k+1)*t.byy,(k+1)*t.ax,(2*k+1)*t.ay,0⟩
def oneS (t : Curve) : Row :=
  let u := oneG t
  ⟨(t.c0-t.c2*k)*t.D+t.c1*u.a,t.c1*u.b,t.c1*u.c,0⟩
def quickG (t : Curve) : Row :=
  let v := oneG t
  let w := adv t 1 v
  Row.mk (t.coeff.a*t.D^3) 0 0 0 + v.scale (t.coeff.b*t.D^2) +
    w.scale (t.coeff.c*t.D) + (adv t 2 w).scale t.coeff.d
def quickS (t : Curve) : Row :=
  let v := oneS t
  let w := adv t 1 v
  v.scale (t.sat.a*t.D^2) + w.scale (t.sat.b*t.D) + (adv t 2 w).scale t.sat.c
end Sun.Pack

namespace Sun.Pack
noncomputable section
open E
@[simp] theorem vnat (x y : ℝ) (n : ℕ) : val x y (E.nat n) = n := rfl
@[simp] theorem vzero (x y : ℝ) : val x y 0 = 0 := by change ((0:ℕ):ℝ) = _; simp
@[simp] theorem vone (x y : ℝ) : val x y 1 = 1 := by change ((1:ℕ):ℝ) = _; simp
@[simp] theorem vnum (x y : ℝ) (n : ℕ) : val x y (OfNat.ofNat n) = n := rfl
@[simp] theorem vp (x y : ℝ) : val x y p = x := rfl
@[simp] theorem vk (x y : ℝ) : val x y k = y := rfl
@[simp] theorem vneg (x y : ℝ) (a : E) : val x y (-a) = -val x y a := rfl
@[simp] theorem vadd (x y : ℝ) (a b : E) : val x y (a+b) = val x y a + val x y b := rfl
@[simp] theorem vsub (x y : ℝ) (a b : E) : val x y (a-b) = val x y a - val x y b := rfl
@[simp] theorem vmul (x y : ℝ) (a b : E) : val x y (a*b) = val x y a * val x y b := rfl
@[simp] theorem vpow (x y : ℝ) (a : E) (n : ℕ) : val x y (a^n) = val x y a ^ n := by
  induction n with
  | zero => change ((1:ℕ):ℝ) = _; simp
  | succ n h => change val x y (a*a^n) = _; rw [vmul,h,pow_succ']

lemma vder (x y : ℝ) (a : E) : HasDerivAt (fun t => val t y a) (val x y (dp a)) x := by
  induction a with
  | nat n => simpa [dp,val] using hasDerivAt_const x (n:ℝ)
  | p => simpa [dp,val] using hasDerivAt_id' x
  | k => simpa [dp,val] using hasDerivAt_const x y
  | neg a h => exact h.neg
  | add a b h i => exact h.add i
  | mul a b h i => exact h.mul i

lemma vup (x y : ℝ) (a : E) : val x y (up a) = val x (y+1) a := by
  induction a <;> simp [up,val, *]

def dot (v : Row) (x y : ℝ) (a b c d : ℝ) :=
  val x y v.a * a + val x y v.b * b + val x y v.c * c + val x y v.d * d

lemma dot_add (u v : Row) (x y a b c d : ℝ) :
    dot (u+v) x y a b c d = dot u x y a b c d + dot v x y a b c d := by
  change dot ⟨u.a+v.a,u.b+v.b,u.c+v.c,u.d+v.d⟩ x y a b c d = _
  simp only [dot,vadd]
  ring
end
end Sun.Pack

namespace Sun.Pack
noncomputable section
open E

lemma dot_sub (u v : Row) (x y a b c d : ℝ) :
    dot (u-v) x y a b c d = dot u x y a b c d - dot v x y a b c d := by
  change dot ⟨u.a-v.a,u.b-v.b,u.c-v.c,u.d-v.d⟩ x y a b c d = _
  simp only [dot,vsub]
  ring
lemma dot_scale (v : Row) (w : E) (x y a b c d : ℝ) :
    dot (v.scale w) x y a b c d = val x y w * dot v x y a b c d := by
  simp only [dot,Row.scale,vmul]
  ring
lemma dot_first (x y a b c d : ℝ) : dot first x y a b c d = a := by
  simp [first,dot]

structure Vec where
  a : ℝ → ℝ
  b : ℝ → ℝ
  c : ℝ → ℝ
  d : ℝ → ℝ

def act (F : Vec) (y : ℝ) (v : Row) (x : ℝ) :=
  dot v x y (F.a x) (F.b x) (F.c x) (F.d x)
def part (F : Vec) (y : ℝ) (v : Row) (x : ℝ) :=
  dot v x y (deriv F.a x) (deriv F.b x) (deriv F.c x) (deriv F.d x)

structure Motion (F : Vec) (t : Curve) (x y : ℝ) : Prop where
  ha : DifferentiableAt ℝ F.a x
  hb : DifferentiableAt ℝ F.b x
  hc : DifferentiableAt ℝ F.c x
  hd : DifferentiableAt ℝ F.d x
  conn : ∀ v, val x y t.D * x * part F y v x = act F y (mst t v) x

lemma act_der {F : Vec} {t : Curve} {x y : ℝ} (h : Motion F t x y) (v : Row) :
    HasDerivAt (act F y v) (act F y (v.map dp) x + part F y v x) x := by
  have h1 := (vder x y v.a).mul h.ha.hasDerivAt
  have h2 := (vder x y v.b).mul h.hb.hasDerivAt
  have h3 := (vder x y v.c).mul h.hc.hasDerivAt
  have h4 := (vder x y v.d).mul h.hd.hasDerivAt
  convert ((h1.add h2).add h3).add h4 using 1
  all_goals first | rfl | (simp only [act,part,dot,Row.map]; ring)

def scaled (F : Vec) (t : Curve) (y : ℝ) (i : ℕ) (v : Row) (x : ℝ) :=
  act F y v x / val x y t.D ^ i

lemma step {F : Vec} {t : Curve} {x y : ℝ} (h : Motion F t x y) (v : Row)
    (i : ℕ) (hd : val x y t.D ≠ 0) :
    x * deriv (scaled F t y i v) x = scaled F t y (i+1) (adv t i v) x := by
  have hh := (act_der h v).div ((vder x y t.D).pow i) (pow_ne_zero _ hd)
  change x * deriv (act F y v / ((fun r => val r y t.D)^i)) x = _
  rw [hh.deriv]
  simp only [Pi.pow_apply, scaled, adv,act,dot_sub,dot_add,dot_scale,vmul,vnat,vp]
  have he := h.conn v
  unfold act at he
  rw [← he]
  cases i with
  | zero => simp; field_simp
  | succ i =>
    simp only [Nat.succ_sub_one, Nat.cast_succ, pow_succ]
    field_simp
end
end Sun.Pack

namespace Sun
noncomputable section
def th (h : ℝ → ℝ) (p : ℝ) : ℝ := p * deriv h p

namespace Pack
open E Filter Topology

lemma actOne {F : Vec} {t : Curve} {x y : ℝ} (h : Motion F t x y)
    (hd : val x y t.D ≠ 0) : th F.a x = scaled F t y 1 (oneG t) x := by
  have he := h.conn first
  simp only [part, act, mst,first,dot,vadd,vmul,vsub,vzero,vone,vk,
    one_mul,mul_one,mul_zero,add_zero,sub_zero,zero_mul,zero_add] at he
  unfold th scaled act
  rw [eq_div_iff (pow_ne_zero _ hd),pow_one,mul_comm _ (val x y t.D),← mul_assoc,he]
  simp only [oneG,dot,vadd,vmul,vsub,vzero,vone,vk,zero_mul,add_zero]

lemma actSat {F : Vec} {t : Curve} {x y : ℝ} (h : Motion F t x y)
    (hd : val x y t.D ≠ 0) :
    scaled F t y 1 (oneS t) x =
      (val x y t.c0 - val x y t.c2*y)*F.a x + val x y t.c1*th F.a x := by
  rw [actOne h hd]
  simp only [scaled,act,oneS,dot,vmul,vadd,vsub,vk,vzero,pow_one]
  simp only [oneG,vzero]
  field_simp
  ring

lemma nextStep {F : Vec} {t : Curve} {x y : ℝ} {v : Row} {i : ℕ} {f : ℝ → ℝ}
    (h : ∀ᶠ z in 𝓝 x, Motion F t z y ∧ val z y t.D ≠ 0)
    (he : f =ᶠ[𝓝 x] scaled F t y i v) :
    th f =ᶠ[𝓝 x] scaled F t y (i+1) (adv t i v) := by
  filter_upwards [h, he.eventuallyEq_nhds] with z hz e
  unfold th
  rw [e.deriv_eq]
  exact step hz.1 v i hz.2

def applied (r : Row) (y : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  val x y r.a*f x + val x y r.b*th f x + val x y r.c*th (th f) x +
  val x y r.d*th (th (th f)) x

lemma runG {F : Vec} {t : Curve} {x y : ℝ}
    (h : ∀ᶠ z in 𝓝 x, Motion F t z y ∧ val z y t.D ≠ 0) :
    applied t.coeff y F.a x = scaled F t y 3 (quickG t) x := by
  have h1 : th F.a =ᶠ[𝓝 x] scaled F t y 1 (oneG t) :=
    h.mono fun _ hz => actOne hz.1 hz.2
  have h2 := nextStep h h1
  have h3 := nextStep h h2
  have hd := h.self_of_nhds.2
  unfold applied
  rw [h3.eq_of_nhds,h2.eq_of_nhds,h1.eq_of_nhds]
  simp only [scaled,act,quickG,dot_add,dot_scale]
  have he : dot ⟨t.coeff.a*t.D^3,0,0,0⟩ x y (F.a x) (F.b x) (F.c x) (F.d x) =
      val x y t.coeff.a * val x y t.D^3 * F.a x := by simp [dot]
  rw [he]
  simp only [vmul,vpow,pow_one]
  field_simp
  ring

lemma runS {F : Vec} {t : Curve} {x y : ℝ}
    (h : ∀ᶠ z in 𝓝 x, Motion F t z y ∧ val z y t.D ≠ 0)
    (hd0 : t.sat.d = 0) :
    applied t.sat y (scaled F t y 1 (oneS t)) x = scaled F t y 3 (quickS t) x := by
  have h2 := nextStep (v:=oneS t) (i:=1) h EventuallyEq.rfl
  have h3 := nextStep h h2
  have hd := h.self_of_nhds.2
  unfold applied
  rw [hd0,vzero,zero_mul,add_zero,h3.eq_of_nhds,h2.eq_of_nhds]
  simp only [scaled,act,quickS,dot_add,dot_scale,vmul,vpow,pow_one]
  field_simp
  ring
end Pack
end
end Sun

namespace Sun.Pack
noncomputable section
open E
def valid (a b : ℕ) (v : Row) := test a b v.a && test a b v.b && test a b v.c && test a b v.d
lemma zero_act {v : Row} {a b : ℕ} (h : valid a b v = true) (F : Vec) (x y : ℝ) :
    act F y v x = 0 := by
  simp only [valid, Bool.and_eq_true] at h
  simp only [act,dot,sound _ h.1.1.1 x y,sound _ h.1.1.2 x y,sound _ h.1.2 x y,
    sound _ h.2 x y,zero_mul,add_zero]

def Update (F H : Vec) (t : Curve) (x y : ℝ) :=
  val x y (den t) ≠ 0 ∧ ∀ v, act F y (sst t v) x = val x y (den t) * act H (y+1) v x

lemma teles {F H : Vec} {t : Curve} {x y : ℝ} {a b : ℕ} {op v : Row}
    (h : valid a b (resid t op v) = true) (hs : Update F H t x y) :
    act F y op x = act H (y+1) v x - act F y v x := by
  have hr := zero_act h F x y
  simp only [resid,act,dot_sub,dot_scale,dot_add] at hr
  have hh := hs.2 v
  unfold act at hh ⊢
  rw [hh] at hr
  exact eq_sub_iff_add_eq.mpr (mul_left_cancel₀ hs.1 (sub_eq_zero.mp hr))
end
end Sun.Pack

namespace Sun.Pack
noncomputable section
open E

@[simp] lemma vt2 (x y : ℝ) : val x y 2 = 2 := by change ((2:ℕ):ℝ) = _; norm_num
@[simp] lemma vt3 (x y : ℝ) : val x y 3 = 3 := by change ((3:ℕ):ℝ) = _; norm_num
@[simp] lemma vt4 (x y : ℝ) : val x y 4 = 4 := by change ((4:ℕ):ℝ) = _; norm_num
@[simp] lemma vt5 (x y : ℝ) : val x y 5 = 5 := by change ((5:ℕ):ℝ) = _; norm_num

def tensor (r u v s w : ℝ → ℝ) : Vec :=
  ⟨fun x => r x * u x * s x, fun x => r x * v x * s x,
    fun x => r x * u x * w x, fun x => r x * v x * w x⟩

private lemma shift_alg (r u v s w r' v' s' w' a b c d e f g m h l A B C D : ℝ)
    (hu : a*v'= b*u+c*v)
    (hs : h*s'= d*s+e*w) (hw : h*w'= f*s+g*w) (hr : l*r'=m*r) :
    m * (b*(d*B+f*D)) * (r*u*s) + m*(a*(d*A+f*C)+c*(d*B+f*D))*(r*v*s)
      + m*(b*(e*B+g*D))*(r*u*w) + m*(a*(e*A+g*C)+c*(e*B+g*D))*(r*v*w) =
    (l*a*h)*(A*(r'*v*s')+B*(r'*v'*s')+C*(r'*v*w')+D*(r'*v'*w')) := by
  calc
    _ = (m*r)*(A*(a*v)*(d*s+e*w)+B*(b*u+c*v)*(d*s+e*w)+
      C*(a*v)*(f*s+g*w)+D*(b*u+c*v)*(f*s+g*w)) := by ring
    _ = _ := by rw [← hr,←hu,←hs,←hw]; ring

set_option maxHeartbeats 800000 in
lemma shift_aux (r u v s w r' v' s' w' : ℝ → ℝ) (t : Curve) (x n : ℝ)
    (hL : val x n t.L ≠ 0) (hQ : val x n t.Q ≠ 0) (hn : 0 ≤ n)
    (hu : ((n+2)*val x n t.L)*v' x =
      -(n+1)*val x n t.L*u x+(2*n+3)*val x n t.X*v x)
    (hs : ((2*n+2)*(2*n+3)*val x n t.Q)*s' x =
      -(2*n+1)*(2*n+3)*val x n t.Q*s x+(4*n+3)*(2*n+3)*val x n t.Q*w x)
    (hw : ((2*n+2)*(2*n+3)*val x n t.Q)*w' x =
      -(4*n+5)*(2*n+1)*val x n t.Y*s x+
        ((4*n+5)*(4*n+3)*val x n t.Y-(2*n+2)^2*val x n t.Q)*w x)
    (hr : ((n+1)*val x n t.Q/2)*r' x=(2*n+1)*val x n t.Z*r x) :
    Update (tensor r u v s w) (tensor r' v v' s' w') t x n := by
  constructor
  · simp only [den,vmul,vpow,vadd,vk,vone,vt2,vt3]
    exact mul_ne_zero (mul_ne_zero (by positivity) (pow_ne_zero _ hQ)) hL
  intro z
  have he := shift_alg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (val x (n+1) z.a)
    (val x (n+1) z.b) (val x (n+1) z.c) (val x (n+1) z.d) hu hs hw hr
  simp only [act,tensor,dot,sst,den,Row.scale,Row.map,vmul,vpow,vadd,vsub,vneg,vup,
    vk,vone,vt2,vt3,vt4,vt5]
  rw [he]
  congr 1
  ring
end
end Sun.Pack

namespace Sun.Pack
noncomputable section
def wt (n : ℕ) (z w : ℝ → ℝ) (x : ℝ) :=
  (n.centralBinom : ℝ)* z x ^n / w x

def basis (n : ℕ) (u v z w : ℝ → ℝ) :=
  tensor (wt n z w) (fun x => P n (u x)) (fun x => P (n+1) (u x))
    (fun x => P (2*n) (v x)) (fun x => v x * P (2*n+1) (v x))

structure AtCurve (t : Curve) (u v z : ℝ → ℝ) (x y : ℝ) : Prop where
  L : val x y t.L ≠ 0
  Q : val x y t.Q ≠ 0
  X : val x y t.X = u x * val x y t.L
  Y : val x y t.Y = v x ^2 * val x y t.Q
  Z : val x y t.Z = z x * val x y t.Q

lemma shiftBasis {t : Curve} {x : ℝ} {u v z : ℝ → ℝ} (w : ℝ → ℝ)
    (n : ℕ) (h : AtCurve t u v z x n) :
    Update (basis n u v z w) (basis (n+1) u v z w) t x n := by
  unfold basis
  rw [show 2*(n+1)=2*n+2 by omega]
  apply shift_aux _ _ _ _ _ _ _ _ _ t x n h.L h.Q (by positivity)
  · rw [h.X]
    linear_combination (val x n t.L) * Pthree n (u x)
  · have hv := Pthree (2*n) (v x)
    push_cast at hv
    linear_combination (2*n+3)*val x n t.Q * hv
  · rw [h.Y]
    have hv := Pthree (2*n) (v x)
    have hv' := Pthree (2*n+1) (v x)
    push_cast at hv hv'
    linear_combination (2*n+2)*val x n t.Q * (v x) * hv' +
      (4*n+5)*val x n t.Q*(v x)^2 * hv
  · rw [h.Z]
    unfold wt
    have hn : ((n:ℝ)+1)*((n+1).centralBinom:ℝ) =
        2*(2*n+1)*(n.centralBinom:ℝ) := by exact_mod_cast Nat.succ_mul_centralBinom_succ n
    rw [pow_succ]
    linear_combination (val x n t.Q * z x ^n * z x / (2*w x)) * hn
end
end Sun.Pack

namespace Sun.Pack
noncomputable section
structure Rate (d x : ℝ) (f : ℝ → ℝ) (q : ℝ) : Prop where
  diff : DifferentiableAt ℝ f x
  eq : d * deriv f x = q

variable {d x q h : ℝ} {f g : ℝ → ℝ}

lemma Rate.mul (a : Rate d x f q) (b : Rate d x g h) :
    Rate d x (fun t => f t * g t) (q*g x+f x*h) := by
  refine ⟨a.diff.mul b.diff, ?_⟩
  change d * deriv (f*g) x = _
  rw [(a.diff.hasDerivAt.mul b.diff.hasDerivAt).deriv,← a.eq,← b.eq]
  ring

lemma Rate.adjust (a : Rate d x f q) (e : q = h) : Rate d x f h := e ▸ a

lemma makeRate {r : ℝ} (a : HasDerivAt f r x) (e : d*r = q) :
    Rate d x f q := ⟨a.differentiableAt,by rw [a.deriv,e]⟩

set_option maxHeartbeats 1200000 in
lemma motion_aux {r u v s w : ℝ → ℝ} {t : Curve} {y : ℝ}
    (hd : d = val x y t.D * x)
    (hr : Rate d x r ((y*val x y t.zz-val x y t.om)*r x))
    (hu : Rate d x u ((y+1)*(val x y t.ax*v x-val x y t.bx*u x)))
    (hv : Rate d x v ((y+1)*(val x y t.bx*v x-val x y t.ax*u x)))
    (hs : Rate d x s ((2*y+1)*(val x y t.ay*w x-val x y t.byy*s x)))
    (hw : Rate d x w (val x y t.yy*w x+(2*y+1)*val x y t.byy*(w x-s x))) :
    Motion (tensor r u v s w) t x y := by
  have h1 := (hr.mul hu).mul hs
  have h2 := (hr.mul hv).mul hs
  have h3 := (hr.mul hu).mul hw
  have h4 := (hr.mul hv).mul hw
  refine ⟨h1.diff,h2.diff,h3.diff,h4.diff, fun v' => ?_⟩
  rw [←hd]
  simp only [part,act,tensor,mst,dot,vadd,vsub,vmul,vk,vone,vt2]
  linear_combination (val x y v'.a)*h1.eq + (val x y v'.b)*h2.eq +
    (val x y v'.c)*h3.eq + (val x y v'.d)*h4.eq
end
end Sun.Pack

namespace Sun.Pack
noncomputable section
variable {a b x d : ℝ} {u : ℝ → ℝ}

lemma rateP (n : ℕ) (hu : DifferentiableAt ℝ u x) (hu1 : u x ^ 2 - 1 ≠ 0)
    (ha : d * deriv u x = a * (u x ^ 2 - 1)) (hb : b = a*u x) :
    Rate d x (fun t => P n (u t)) (((n:ℝ)+1)*(a*P (n+1) (u x)-b*P n (u x))) ∧
    Rate d x (fun t => P (n+1) (u t)) (((n:ℝ)+1)*(b*P (n+1) (u x)-a*P n (u x))) := by
  have h := (Pder n (u x) hu1).1.comp x hu.hasDerivAt
  constructor
  · apply makeRate h
    rw [Prec,hb]
    field_simp
    linear_combination R n (u x)*ha
  · have h' := ((hu.hasDerivAt.mul h).add ((Pder n (u x) hu1).2.comp x hu.hasDerivAt))
    simp only [show (fun t => P (n+1) (u t)) = (fun t => u t * P n (u t) + R n (u t)) by
      ext t; exact Prec _ _]
    apply makeRate h'
    simp only [Function.comp_apply,Prec,hb]
    field_simp
    linear_combination ((n:ℝ)+1)*((u x^2-1)*P n (u x)+ u x*R n (u x))*ha

lemma rateQ (n : ℕ) (hu : DifferentiableAt ℝ u x) (hu1 : u x ^ 2 - 1 ≠ 0)
    (ha : d * deriv u x = a*u x * (u x ^ 2 - 1)) (hb : b = a*u x^2)
    {c : ℝ} (hc : c = a*(u x^2-1)) :
    Rate d x (fun t => P (2*n) (u t))
      ((2*(n:ℝ)+1)*(a*(u x*P (2*n+1) (u x))-b*P (2*n) (u x))) ∧
    Rate d x (fun t => u t*P (2*n+1) (u t))
      (c*(u x*P (2*n+1) (u x))+(2*(n:ℝ)+1)*b*(u x*P (2*n+1) (u x)-P (2*n) (u x))) := by
  have hv := rateP (2*n) hu hu1 ha (b:=b) (by rw [hb]; ring)
  push_cast at hv
  constructor
  · apply hv.1.adjust
    ring
  · apply ((makeRate hu.hasDerivAt ha).mul hv.2).adjust
    rw [hc,hb]
    ring

lemma rateW (n : ℕ) {z w : ℝ → ℝ} (hz : DifferentiableAt ℝ z x)
    (hw : DifferentiableAt ℝ w x) (hz0 : z x ≠ 0) (hw0 : w x ≠ 0)
    (ha : d * deriv z x = a*z x) (hb : d * deriv w x = b*w x) :
    Rate d x (wt n z w) (((n:ℝ)*a-b)*wt n z w x) := by
  have h := ((hz.hasDerivAt.pow n).const_mul (n.centralBinom:ℝ)).div hw.hasDerivAt hw0
  apply makeRate h
  simp only [wt,Pi.pow_apply]
  cases n with
  | zero =>
    simp
    field_simp
    linear_combination -hb
  | succ n =>
    simp only [Nat.succ_sub_one, Nat.cast_succ, pow_succ]
    field_simp
    linear_combination ((n+1).centralBinom:ℝ)*(((n:ℝ)+1)*w x*ha-z x*hb)
end
end Sun.Pack

namespace Sun.Pack
noncomputable section
structure Param (t : Curve) (u v z w : ℝ → ℝ) (x y : ℝ) : Prop extends AtCurve t u v z x y where
  d0 : val x y t.D ≠ 0
  z0 : z x ≠ 0
  w0 : w x ≠ 0
  u0 : u x ^2 - 1 ≠ 0
  v0 : v x ^2 - 1 ≠ 0
  du : DifferentiableAt ℝ u x
  dv : DifferentiableAt ℝ v x
  dz : DifferentiableAt ℝ z x
  dw : DifferentiableAt ℝ w x
  ax : val x y t.D * x * deriv u x = val x y t.ax * (u x^2 - 1)
  bx : val x y t.bx = val x y t.ax * u x
  ay : val x y t.D * x * deriv v x = val x y t.ay * v x * (v x^2 - 1)
  byy : val x y t.byy = val x y t.ay * v x^2
  yy : val x y t.yy = val x y t.ay * (v x^2 - 1)
  zz : val x y t.D * x * deriv z x = val x y t.zz * z x
  om : val x y t.D * x * deriv w x = val x y t.om * w x

lemma motionBasis {t : Curve} {x : ℝ} {u v z w : ℝ → ℝ} (n : ℕ)
    (h : Param t u v z w x n) : Motion (basis n u v z w) t x n := by
  obtain ⟨h1,h2⟩ := rateP n h.du h.u0 h.ax h.bx
  obtain ⟨h3,h4⟩ := rateQ n h.dv h.v0 h.ay h.byy h.yy
  exact motion_aux rfl (rateW n h.dz h.dw h.z0 h.w0 h.zz h.om) h1 h2 h3 h4
end
end Sun.Pack

namespace Sun
noncomputable section
open Filter Topology
variable {f g : ℝ → ℝ} {F G : ℕ → ℝ → ℝ} {p : ℝ}

lemma Jets.const (h : AnalyticAt ℝ f p) : Jets (fun _ => f) f p :=
  ⟨h,fun _ => h,fun _ => tendsto_const_nhds⟩

lemma Jets.converge (h : Jets F f p) :
    Tendsto (fun n => F n p) atTop (𝓝 (f p)) := by simpa using h.2.2 0

lemma Jets.der (h : Jets F f p) : Jets (fun n => deriv (F n)) (deriv f) p := by
  refine ⟨h.1.deriv,fun i => (h.2.1 i).deriv,fun r => ?_⟩
  simpa only [iteratedDeriv_succ'] using h.2.2 (r+1)

lemma Jets.add (h : Jets F f p) (k : Jets G g p) :
    Jets (fun n => F n + G n) (f+g) p := by
  refine ⟨h.1.add k.1,fun i => (h.2.1 i).add (k.2.1 i),fun r => ?_⟩
  rw [iteratedDeriv_add h.1.contDiffAt k.1.contDiffAt]
  have aux (i : ℕ) : iteratedDeriv r (F i + G i) p = iteratedDeriv r (F i) p + iteratedDeriv r (G i) p :=
    iteratedDeriv_add (h.2.1 i).contDiffAt (k.2.1 i).contDiffAt
  simp_rw [aux]
  exact (h.2.2 r).add (k.2.2 r)

lemma Jets.sub (h : Jets F f p) (k : Jets G g p) :
    Jets (fun n => F n - G n) (f-g) p := by
  refine ⟨h.1.sub k.1,fun i => (h.2.1 i).sub (k.2.1 i),fun r => ?_⟩
  rw [iteratedDeriv_sub h.1.contDiffAt k.1.contDiffAt]
  have aux (i : ℕ) : iteratedDeriv r (F i - G i) p = iteratedDeriv r (F i) p - iteratedDeriv r (G i) p :=
    iteratedDeriv_sub (h.2.1 i).contDiffAt (k.2.1 i).contDiffAt
  simp_rw [aux]
  exact (h.2.2 r).sub (k.2.2 r)

lemma Jets.mul (h : Jets F f p) (k : Jets G g p) :
    Jets (fun n => F n * G n) (f*g) p := by
  refine ⟨h.1.mul k.1,fun i => (h.2.1 i).mul (k.2.1 i),fun r => ?_⟩
  rw [iteratedDeriv_mul h.1.contDiffAt k.1.contDiffAt]
  have aux (i : ℕ) : iteratedDeriv r (F i * G i) p = ∑ j ∈ Finset.range (r+1), (r.choose j : ℝ)*iteratedDeriv j (F i) p*iteratedDeriv (r-j) (G i) p :=
    iteratedDeriv_mul (h.2.1 i).contDiffAt (k.2.1 i).contDiffAt
  simp_rw [aux]
  exact tendsto_finsetSum _ fun i _ =>
    (tendsto_const_nhds.mul (h.2.2 i)).mul (k.2.2 (r-i))

lemma Jets.euler (h : Jets F f p) : Jets (fun n => th (F n)) (th f) p :=
  (Jets.const (analyticAt_id (𝕜:=ℝ) (z:=p))).mul h.der

end
end Sun

/- 5. Passing the telescoping identities to the analytic sums. -/

namespace Sun.Pack
noncomputable section
open Filter Topology
def Fast (f : ℕ → ℝ) : Prop :=
  ∀ j : ℕ, Tendsto (fun n : ℕ => (n:ℝ)^j*f n) atTop (𝓝 0)

lemma Fast.valMul (e : E) (x : ℝ) {f : ℕ → ℝ} (h : Fast f) :
    Fast (fun n => val x n e * f n) := by
  induction e generalizing f with
  | nat a =>
    intro j
    simp only [vnat,mul_left_comm (_ ^ j) (a:ℝ)]
    simpa using (h j).const_mul (a:ℝ)
  | p =>
    intro j
    simp only [vp,mul_left_comm (_ ^ j) x]
    simpa using (h j).const_mul x
  | k =>
    intro j
    simpa only [vk,pow_succ,mul_assoc] using h (j+1)
  | add a b i l =>
    intro j
    simp only [val, add_mul, mul_add]
    simpa using (i h j).add (l h j)
  | mul a b i l =>
    simp only [val,mul_assoc]
    exact i (l h)
  | neg a i =>
    intro j
    simp only [val, neg_mul,mul_neg]
    simpa using (i h j).neg

lemma realPbound {x : ℝ} (h : x^2 ≤ 1) (n : ℕ) : ‖P n x‖ ≤ (11/10:ℝ)^n := by
  rw [← Complex.norm_real, (castP n x).1]
  exact (nearP h).self_of_nhds n

lemma fastBasis {u v z w : ℝ → ℝ} {x : ℝ} (hu : u x^2 ≤ 1) (hv : v x^2 ≤ 1)
    (hz : |z x| < 1/6) (i j : ℕ) (a : ℝ) :
    Fast (fun n => wt n z w x * P (n+i) (u x) * (a * P (2*n+j) (v x))) := by
  intro r
  have ts := ((summable_pow_mul_geometric_of_norm_lt_one r (r:=(9/10:ℝ))
    (by norm_num)).mul_right ((11/10)^i*(11/10)^j*‖a‖/‖w x‖)).tendsto_atTop_zero
  apply squeeze_zero_norm' _ ts
  apply Eventually.of_forall
  intro n
  have h : (n.centralBinom : ℝ) ≤ 4^n := by exact_mod_cast Nat.centralBinom_le_four_pow n
  simp only [wt,norm_mul,norm_div,norm_pow,Real.norm_eq_abs, Nat.abs_cast]
  have h1 := realPbound hu (n+i)
  have h2 := realPbound hv (2*n+j)
  rw [Real.norm_eq_abs] at h1 h2
  have h3 : 4^n*(1/6:ℝ)^n*(11/10)^n*(11/10)^(2*n) ≤ (9/10)^n := by
    rw [pow_mul,←mul_pow,←mul_pow,←mul_pow]
    gcongr
    norm_num
  calc
    _ ≤ (n:ℝ)^r * (4^n*(1/6)^n / |w x| * (11/10)^(n+i) * (|a| *(11/10)^(2*n+j))) := by
      gcongr
    _ = (n:ℝ)^r * (4^n*(1/6)^n*(11/10)^n*(11/10)^(2*n)) *
        ((11/10)^i*(11/10)^j*|a|/|w x|) := by rw [pow_add,pow_add]; ring
    _ ≤ _ := by gcongr

lemma certLimit {u v z w : ℝ → ℝ} {x : ℝ} (hu : u x^2 ≤ 1) (hv : v x^2 ≤ 1)
    (hz : |z x| < 1/6) (c : Row) :
    Tendsto (fun n => act (basis n u v z w) n c x) atTop (𝓝 0) := by
  have h := fastBasis (w:=w) hu hv hz
  have e1 := Fast.valMul c.a x (h 0 0 1) 0
  have e2 := Fast.valMul c.b x (h 1 0 1) 0
  have e3 := Fast.valMul c.c x (h 0 1 (v x)) 0
  have e4 := Fast.valMul c.d x (h 1 1 (v x)) 0
  simpa only [act,basis,tensor,dot,pow_zero,one_mul,Nat.add_zero,zero_add] using
    (((e1.add e2).add e3).add e4)

end
end Sun.Pack

namespace Sun
noncomputable section
open Filter Topology
variable {f g : ℝ → ℝ} {p : ℝ}

lemma anTh (h : AnalyticAt ℝ f p) : AnalyticAt ℝ (th f) p :=
  analyticAt_id.mul h.deriv

lemma thEq (h : f =ᶠ[𝓝 p] g) : th f =ᶠ[𝓝 p] th g := by
  filter_upwards [h.eventuallyEq_nhds] with x hx
  unfold th
  rw [hx.deriv_eq]

lemma thSub (h : AnalyticAt ℝ f p) (k : AnalyticAt ℝ g p) :
    th (f-g) =ᶠ[𝓝 p] th f - th g := by
  filter_upwards [h.eventually_analyticAt,k.eventually_analyticAt] with x hx kx
  simp only [th,deriv_sub hx.differentiableAt kx.differentiableAt,Pi.sub_apply,mul_sub]

namespace Pack
lemma applyEq (r : Row) (y : ℝ) (h : f =ᶠ[𝓝 p] g) : applied r y f p = applied r y g p := by
  unfold applied
  rw [h.eq_of_nhds,(thEq h).eq_of_nhds,(thEq (thEq h)).eq_of_nhds,
    (thEq (thEq (thEq h))).eq_of_nhds]

lemma applySub (r : Row) (y : ℝ) (h : AnalyticAt ℝ f p) (k : AnalyticAt ℝ g p) :
    applied r y (f-g) p = applied r y f p - applied r y g p := by
  have h1 := thSub h k
  have h2 := (thEq h1).trans (thSub (anTh h) (anTh k))
  have h3 := (thEq h2).trans (thSub (anTh (anTh h)) (anTh (anTh k)))
  simp only [applied,h1.eq_of_nhds,h2.eq_of_nhds,h3.eq_of_nhds,Pi.sub_apply]
  ring

lemma telescope {F : ℕ → ℝ → ℝ} {C : ℕ → ℝ} (r : Row) (d : ℝ)
    (h : Jets F f p) (h0 : F 0 = 0) (c0 : C 0 = 0) (hc : Tendsto C atTop (𝓝 0))
    (he : ∀ n, applied r 0 (F (n+1) - F n) p = (C (n+1)-C n)/d) :
    applied r 0 f p = 0 := by
  have sum (n : ℕ) : applied r 0 (F n) p = C n / d := by
    induction n with
    | zero =>
      have z : th 0 = 0 := by ext u; simp [th]
      simp [h0,c0,applied,z]
    | succ n ih =>
      have e := he n
      rw [applySub r 0 (h.2.1 _) (h.2.1 _), ih, sub_div] at e
      exact sub_left_inj.mp e
  have hh : Tendsto (fun n => applied r 0 (F n) p) atTop (𝓝 (applied r 0 f p)) :=
    ((((h.converge.const_mul _).add (h.euler.converge.const_mul _)).add
      (h.euler.euler.converge.const_mul _)).add (h.euler.euler.euler.converge.const_mul _))
  simp_rw [sum] at hh
  exact (tendsto_nhds_unique hh (hc.div_const d)).trans (zero_div d)

end Pack
end
end Sun

namespace Sun.Pack
noncomputable section
open Filter Topology
variable {u v z w : ℝ → ℝ} {x : ℝ} {t : Curve}

def normSum (u v z w : ℝ → ℝ) (j : ℕ) (x : ℝ) :=
  (∑' n, series j u v z n x) / w x
def partialSum (u v z w : ℝ → ℝ) (j n : ℕ) (x : ℝ) :=
  block (series j u v z) n x / w x
def satFn (t : Curve) (f g : ℝ → ℝ) (x : ℝ) :=
  (val x 0 t.c0 * f x + val x 0 t.c1 * th f x) - val x 0 t.c2 * g x

structure Regular (u v z w : ℝ → ℝ) (x : ℝ) : Prop where
  lu : Lift u x
  lv : Lift v x
  lz : Lift z x
  hu : u x ^2 ≤ 1
  hv : v x ^2 ≤ 1
  hz : |z x| < 1/6
  aw : AnalyticAt ℝ w x
  w0 : w x ≠ 0

lemma Regular.jets (h : Regular u v z w x) (j : ℕ) :
    Jets (partialSum u v z w j) (normSum u v z w j) x := by
  have e := (seriesJets h.lu h.lv h.lz h.hu h.hv h.hz j).mul (Jets.const (h.aw.inv h.w0))
  unfold partialSum normSum
  simp only [div_eq_mul_inv]
  exact e

lemma vanalytic (e : E) : AnalyticAt ℝ (fun p => val p 0 e) x := by
  induction e with
  | nat n => exact analyticAt_const
  | p => exact analyticAt_id
  | k => exact analyticAt_const
  | neg a i => exact i.neg
  | add a b i j => exact i.add j
  | mul a b i j => exact i.mul j

lemma Regular.satJets (h : Regular u v z w x) (t : Curve) :
    Jets (fun n => satFn t (partialSum u v z w 0 n) (partialSum u v z w 1 n))
      (satFn t (normSum u v z w 0) (normSum u v z w 1)) x :=
  (((Jets.const (vanalytic t.c0)).mul (h.jets 0)).add
    ((Jets.const (vanalytic t.c1)).mul (h.jets 0).euler)).sub
    ((Jets.const (vanalytic t.c2)).mul (h.jets 1))

@[simp] theorem partialZero (j : ℕ) : partialSum u v z w j 0 = 0 := by
  ext x; simp [partialSum,block]

lemma partialDiff (n j : ℕ) :
    partialSum u v z w j (n+1) - partialSum u v z w j n =
      fun p => (n:ℝ)^j * (basis n u v z w).a p := by
  ext p
  simp only [Pi.sub_apply, partialSum,block,Finset.sum_range_succ,add_div,add_sub_cancel_left,
    series,base,basis,tensor,wt]
  ring

lemma diffG (n : ℕ) :
    partialSum u v z w 0 (n+1) - partialSum u v z w 0 n = (basis n u v z w).a := by
  simp [partialDiff]

def Independent (e : E) := ∀ p y, val p y e = val p 0 e
def FixedRow (r : Row) := Independent r.a ∧ Independent r.b ∧ Independent r.c ∧ Independent r.d
structure Fixed (t : Curve) : Prop where
  D : Independent t.D
  coeff : FixedRow t.coeff
  sat : FixedRow t.sat
  c0 : Independent t.c0
  c1 : Independent t.c1
  c2 : Independent t.c2
  last : t.sat.d = 0

lemma FixedRow.apply {r : Row} (h : FixedRow r) (f : ℝ → ℝ) (x y : ℝ) :
    applied r 0 f x = applied r y f x := by
  unfold applied
  rw [h.1 x y,h.2.1 x y,h.2.2.1 x y,h.2.2.2 x y]

lemma diffS (n : ℕ) (h : Regular u v z w x) (ht : Fixed t)
    (hp : ∀ᶠ p in 𝓝 x, Param t u v z w p n) :
    satFn t (partialSum u v z w 0 (n+1)) (partialSum u v z w 1 (n+1)) -
      satFn t (partialSum u v z w 0 n) (partialSum u v z w 1 n) =ᶠ[𝓝 x]
      scaled (basis n u v z w) t n 1 (oneS t) := by
  have hs := thSub ((h.jets 0).2.1 (n+1)) ((h.jets 0).2.1 n)
  rw [diffG] at hs
  filter_upwards [hp,hs] with p hp' hs'
  have e0 := congrFun (diffG (u:=u) (v:=v) (z:=z) (w:=w) n) p
  have e1 := congrFun (partialDiff (u:=u) (v:=v) (z:=z) (w:=w) n 1) p
  rw [actSat (motionBasis n hp') hp'.d0,ht.c0 p n,ht.c1 p n,ht.c2 p n,hs']
  simp only [Pi.sub_apply,satFn,pow_one] at e0 e1 ⊢
  linear_combination val p 0 t.c0 * e0 - val p 0 t.c2 * e1
end
end Sun.Pack

namespace Sun.Pack
noncomputable section
def freeze : E → E
| .nat n => .nat n
| .p => .p
| .k => 0
| .neg e => -freeze e
| .add e f => freeze e + freeze f
| .mul e f => freeze e * freeze f

lemma vfreeze (e : E) (x y : ℝ) : val x y (freeze e) = val x 0 e := by
  induction e <;> simp [freeze,val, *]

def edge (t : Curve) (c : Row) :=
  freeze (c.a*t.L*t.Q + c.b*t.X*t.Q + c.c*t.Y*t.L + c.d*t.X*t.Y)

lemma certZero {u v z : ℝ → ℝ} (w : ℝ → ℝ) {t : Curve} {c : Row}
    {a b : ℕ} {x : ℝ} (h : AtCurve t u v z x 0) (hc : test a b (edge t c) = true) :
    act (basis 0 u v z w) 0 c x = 0 := by
  have e := sound _ hc x 0
  simp only [edge,vfreeze,vadd,vmul,h.X,h.Y] at e
  have e1 : P 1 (u x) = u x := by simpa using Prec 0 (u x)
  have e2 : P 1 (v x) = v x := by simpa using Prec 0 (v x)
  apply mul_left_cancel₀ (mul_ne_zero h.L h.Q)
  simp only [act,basis,tensor,dot,mul_zero,P0,zero_add,e1,e2]
  linear_combination wt 0 z w x * e

structure Certified (t : Curve) (op c : Row) : Prop where
  validOp : ∃ a b, valid a b (resid t op c) = true
  validZero : ∃ a b, test a b (edge t c) = true
end
end Sun.Pack

namespace Sun.Pack
noncomputable section
open Filter Topology
variable {u v z w : ℝ → ℝ} {x : ℝ} {t : Curve}

lemma both {c e : Row} (h : Regular u v z w x) (ht : Fixed t)
    (hc : Certified t (quickG t) c) (he : Certified t (quickS t) e)
    (hp : ∀ᶠ p in 𝓝 x, ∀ y, Param t u v z w p y) :
    applied t.coeff 0 (normSum u v z w 0) x = 0 ∧
    applied t.sat 0 (satFn t (normSum u v z w 0) (normSum u v z w 1)) x = 0 := by
  have ha := fun y => (hp.self_of_nhds y).toAtCurve
  have hm (n : ℕ) : ∀ᶠ p in 𝓝 x, Motion (basis n u v z w) t p n ∧ val p n t.D ≠ 0 :=
    hp.mono fun _ hy => ⟨motionBasis n (hy _),(hy _).d0⟩
  have hcert {op r : Row} (hr : Certified t op r) (n : ℕ) :
      scaled (basis n u v z w) t n 3 op x =
      (act (basis (n+1) u v z w) (n+1:ℕ) r x - act (basis n u v z w) n r x) /
      val x 0 t.D ^ 3 := by
    obtain ⟨a,b,hv⟩ := hr.validOp
    unfold scaled
    rw [teles hv (shiftBasis w n (ha _)),ht.D x n,Nat.cast_add,Nat.cast_one]
  have hzero {op r : Row} (hr : Certified t op r) :
      act (basis 0 u v z w) (0:ℕ) r x = 0 := by
    obtain ⟨a,b,hv⟩ := hr.validZero
    rw [Nat.cast_zero]
    exact certZero w (ha 0) hv
  constructor
  · refine telescope _ (val x 0 t.D ^ 3) (h.jets 0) (partialZero _) (hzero hc)
      (certLimit h.hu h.hv h.hz c) (fun n => ?_)
    rw [diffG, ht.coeff.apply _ _ n, runG (hm n), hcert hc n]
  · have h0 : satFn t (partialSum u v z w 0 0) (partialSum u v z w 1 0) = 0 := by
      ext p; simp [satFn,th]
    refine telescope _ (val x 0 t.D ^ 3) (h.satJets t) h0 (hzero he)
      (certLimit h.hu h.hv h.hz e) (fun n => ?_)
    rw [applyEq _ _ (diffS n h ht (hp.mono fun _ hp' => hp' _)),
      ht.sat.apply _ _ n,runS (hm n) ht.last,hcert he n]
end
end Sun.Pack

namespace Sun
noncomputable section
open Filter Topology ComplexOrder
variable {f g : ℝ → ℝ} {x : ℝ}

lemma Lift.an (h : Lift f x) : AnalyticAt ℝ f x := by
  obtain ⟨a,ha,ea⟩ := h
  apply (restAn ha).congr
  filter_upwards [ea] with t ht
  simp [rest,ht]

lemma Lift.ratio (h : Lift f x) (k : Lift g x) (hg : g x ≠ 0) :
    Lift (fun p => f p / g p) x := by
  obtain ⟨a,ha,ea⟩ := h
  obtain ⟨b,hb,eb⟩ := k
  have h0 : b x ≠ 0 := by rw [eb.self_of_nhds]; exact_mod_cast hg
  refine ⟨a/b,ha.div hb h0,?_⟩
  filter_upwards [ea,eb] with t ht kt
  simp [ht,kt]

lemma Lift.sqrt (h : Lift f x) (hf : 0 < f x) :
    Lift (fun p => Real.sqrt (f p)) x := by
  have hs := h.an.continuousAt.eventually (lt_mem_nhds hf)
  obtain ⟨a,ha,ea⟩ := h
  have h0 : a x ∈ Complex.slitPlane := by
    rw [ea.self_of_nhds,Complex.ofReal_mem_slitPlane]; exact hf
  have hc := Complex.differentiableOn_sqrt.analyticAt (Complex.isOpen_slitPlane.mem_nhds h0)
  refine ⟨_,hc.comp ha,?_⟩
  filter_upwards [ea,hs] with t ht kt
  rw [Function.comp_apply, ht, Complex.sqrt_of_nonneg (by simpa using kt.le),
    Complex.ofReal_re]

namespace Pack
lemma liftVal (e : E) (x : ℝ) : Lift (fun p => val p 0 e) x := by
  induction e with
  | nat n => exact ⟨fun _ => (n:ℂ),analyticAt_const,Eventually.of_forall (fun _ => by simp)⟩
  | p => exact ⟨id,analyticAt_id,Eventually.of_forall (fun _ => rfl)⟩
  | k => exact ⟨fun _ => 0,analyticAt_const,Eventually.of_forall (fun _ => by simp)⟩
  | neg a i =>
    obtain ⟨b,hb,eb⟩ := i
    refine ⟨-b,hb.neg,?_⟩
    filter_upwards [eb] with p hp
    simp [val,hp]
  | add a b i j =>
    obtain ⟨c,hc,ec⟩ := i
    obtain ⟨d,hd,ed⟩ := j
    refine ⟨c+d,hc.add hd,?_⟩
    filter_upwards [ec,ed] with p hp kp
    simp [val,hp,kp]
  | mul a b i j =>
    obtain ⟨c,hc,ec⟩ := i
    obtain ⟨d,hd,ed⟩ := j
    refine ⟨c*d,hc.mul hd,?_⟩
    filter_upwards [ec,ed] with p hp kp
    simp [val,hp,kp]
end Pack
end
end Sun

/- 6. The two rational curves and their intervals. -/

namespace Sun.Pack
noncomputable section
open Filter Topology

def frac (e f : E) (p : ℝ) := val p 0 e / val p 0 f
def radical (e f : E) (p : ℝ) := Real.sqrt (frac e f p)

def xu (t : Curve) := frac t.X t.L
def yv (t : Curve) := radical t.Y t.Q
def zf (t : Curve) := frac t.Z t.Q
def wf (t : Curve) (V : E) := radical t.Q V

variable {t : Curve} {V : E} {x : ℝ}

structure Inside (t : Curve) (V : E) (x : ℝ) : Prop where
  l : 0 < val x 0 t.L
  q : 0 < val x 0 t.Q
  y : 0 < val x 0 t.Y
  v : 0 < val x 0 V
  bxu : val x 0 t.X ^2 ≤ val x 0 t.L ^2
  byv : val x 0 t.Y ≤ val x 0 t.Q
  bzf : 6*|val x 0 t.Z| < val x 0 t.Q

lemma Inside.sy (h : Inside t V x) : 0 < frac t.Y t.Q x := div_pos h.y h.q
lemma Inside.sw (h : Inside t V x) : 0 < frac t.Q V x := div_pos h.q h.v
lemma Inside.v2 (h : Inside t V x) : yv t x ^ 2 = frac t.Y t.Q x := Real.sq_sqrt h.sy.le
lemma Inside.w2 (h : Inside t V x) : wf t V x ^ 2 = frac t.Q V x := Real.sq_sqrt h.sw.le
lemma Inside.reg (h : Inside t V x) : Regular (xu t) (yv t) (zf t) (wf t V) x := by
  have hl {e f : E} (he : val x 0 f ≠ 0) : Lift (frac e f) x :=
    (liftVal e x).ratio (liftVal f x) he
  refine ⟨hl h.l.ne', (hl h.q.ne').sqrt h.sy, hl h.q.ne', ?_, ?_, ?_,
    ((hl h.v.ne').sqrt h.sw).an, (Real.sqrt_pos.mpr h.sw).ne'⟩
  · unfold Pack.xu frac
    rw [div_pow, div_le_one (pow_pos h.l _)]
    exact h.bxu
  · rw [h.v2]
    exact (div_le_one h.q).mpr h.byv
  · unfold Pack.zf frac
    rw [abs_div,abs_of_pos h.q,div_lt_iff₀ h.q]
    linarith [h.bzf]

def jac (x : ℝ) (e f : E) := val x 0 (dp e) * val x 0 f - val x 0 e * val x 0 (dp f)
lemma fracD {e f : E} (hf : val x 0 f ≠ 0) :
    deriv (frac e f) x = jac x e f / val x 0 f ^2 :=
  ((vder x 0 e).div (vder x 0 f) hf).deriv

lemma radD {e f : E} (hf : val x 0 f ≠ 0) (he : 0 < frac e f x) :
    deriv (radical e f) x = (jac x e f / val x 0 f ^2) / (2 * radical e f x) :=
  (((vder x 0 e).div (vder x 0 f) hf).sqrt he.ne').deriv

structure Interior (t : Curve) (V : E) (x : ℝ) : Prop extends Inside t V x where
  strictX : val x 0 t.X ^2 < val x 0 t.L ^2
  strictY : val x 0 t.Y < val x 0 t.Q
  z : val x 0 t.Z ≠ 0
  d : val x 0 t.D ≠ 0

structure Formulas (t : Curve) (V : E) (x y : ℝ) : Prop where
  L : val x y t.L = val x 0 t.L
  Q : val x y t.Q = val x 0 t.Q
  X : val x y t.X = val x 0 t.X
  Y : val x y t.Y = val x 0 t.Y
  Z : val x y t.Z = val x 0 t.Z
  D : val x y t.D = val x 0 t.D
  ax : val x 0 t.D * x * jac x t.X t.L =
    val x y t.ax * (val x 0 t.X ^2 - val x 0 t.L ^2)
  bx : val x y t.bx * val x 0 t.L = val x y t.ax * val x 0 t.X
  ay : val x 0 t.D * x * jac x t.Y t.Q =
    2 * val x y t.ay * val x 0 t.Y * (val x 0 t.Y - val x 0 t.Q)
  byy : val x y t.byy * val x 0 t.Q = val x y t.ay * val x 0 t.Y
  yy : val x y t.yy * val x 0 t.Q = val x y t.ay * (val x 0 t.Y - val x 0 t.Q)
  zz : val x 0 t.D * x * jac x t.Z t.Q =
    val x y t.zz * val x 0 t.Z * val x 0 t.Q
  om : val x 0 t.D * x * jac x t.Q V =
    2 * val x y t.om * val x 0 t.Q * val x 0 V
end
end Sun.Pack

namespace Sun.Pack
noncomputable section
lemma substParam {t : Curve} {V : E} {x y : ℝ}
    (h : Interior t V x) (e : Formulas t V x y) :
    Param t (xu t) (yv t) (zf t) (wf t V) x y := by
  have hl := h.l.ne'
  have hq := h.q.ne'
  have hv := h.v.ne'
  have r := h.reg
  have hy : yv t x ≠ 0 := (Real.sqrt_pos.mpr h.sy).ne'
  have hw := r.w0
  refine ⟨⟨by rwa [e.L],by rwa [e.Q],?_,?_,?_⟩,by rw [e.D]; exact h.d,div_ne_zero h.z hq,hw,?_,?_,
    r.lu.an.differentiableAt,r.lv.an.differentiableAt,r.lz.an.differentiableAt,
    r.aw.differentiableAt,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [e.X,e.L]; exact (div_mul_cancel₀ _ hl).symm
  · rw [e.Y,e.Q,h.v2]; exact (div_mul_cancel₀ _ hq).symm
  · rw [e.Z,e.Q]; exact (div_mul_cancel₀ _ hq).symm
  · apply sub_ne_zero.mpr
    unfold xu frac
    rw [div_pow]
    exact ((div_lt_one (pow_pos h.l _)).mpr h.strictX).ne
  · rw [h.v2]; exact sub_ne_zero.mpr ((div_lt_one h.q).mpr h.strictY).ne
  · rw [e.D]
    unfold xu
    rw [fracD hl]
    unfold frac
    field_simp
    linear_combination e.ax
  · unfold xu frac
    field_simp
    exact e.bx
  · rw [e.D, show deriv (yv t) x = _ from radD hq h.sy]
    change _ * _ * (_ / (2 * yv t x)) = _
    field_simp
    simp only [h.v2,frac]
    field_simp
    linear_combination e.ay
  · rw [h.v2]
    unfold frac
    field_simp
    exact e.byy
  · rw [h.v2]
    unfold frac
    field_simp
    linear_combination e.yy
  · rw [e.D]
    unfold zf
    rw [fracD hq]
    unfold frac
    field_simp
    linear_combination e.zz
  · rw [e.D, show deriv (wf t V) x = _ from radD hv h.sw]
    change _ * _ * (_ / (2 * wf t V x)) = _
    field_simp
    rw [h.w2]
    unfold frac
    field_simp
    linear_combination e.om
end
end Sun.Pack

/- 7. Shrivastava’s four polynomial certificates, multiplied by the
common denominators for the normalized Euler equations. -/

namespace Sun.Pack
open E
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
def certAG0 : E := 4*(2*p - 1)^3*(4*p^2 + 1)^3*(64*k^3*p^5 - 984*k^3*p^4 + 444*k^3*p^3 + 357*k^3*p^2 + 66*k^3*p + k^3 + 144*k^2*p^5 - 612*k^2*p^4 - 342*k^2*p^3 + 495*k^2*p^2 + 78*k^2*p - 3*k^2 + 84*k*p^5 - 18*k*p^4 - 272*k*p^3 + 163*k*p^2 + 30*k*p - 3*k + 12*p^5 + 6*p^4 - 18*p^3 - 6*p^2 + 6*p)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
def certAG1 : E := 4*(k + 1)*(p + 1)*(2*p - 1)^3*(4*p^2 + 1)^3*(64*k^2*p^4 - 376*k^2*p^3 - 156*k^2*p^2 - 13*k^2*p + 3*k^2 + 64*k*p^4 + 44*k*p^3 - 186*k*p^2 - 13*k*p + 3*k + 12*p^4 + 18*p^3 - 6*p)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
def certAG2 : E := -4*(2*k + 1)*(p + 1)*(2*p - 1)^2*(4*p^2 + 1)^3*(64*k^2*p^5 - 680*k^2*p^4 + 192*k^2*p^3 + 10*k^2*p^2 - 26*k^2*p + 104*k*p^5 - 280*k*p^4 + 114*k*p^3 + 32*k*p^2 - 13*k*p + 3*k + 24*p^5 - 18*p^3 - 6*p)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
def certAG3 : E := -4*(k + 1)*(2*k + 1)*(p + 1)^2*(2*p - 1)^2*(4*p^2 + 1)^3*(64*k*p^4 - 200*k*p^3 - 40*k*p^2 - 4*k*p - 3*k + 24*p^4 + 24*p^3 + 6*p^2 + 6*p)
def certAG : Row := ⟨certAG0, certAG1, certAG2, certAG3⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
def certAsat0 : E := 4*(2*p - 1)^3*(4*p^2 + 1)^3*(512*k^3*p^8 - 4608*k^3*p^7 - 3616*k^3*p^6 - 4896*k^3*p^5 - 5464*k^3*p^4 + 502*k^3*p^3 + 785*k^3*p^2 + 4*k^3*p - 15*k^3 + 1536*k^2*p^8 - 3136*k^2*p^7 - 14896*k^2*p^6 - 9920*k^2*p^5 + 3108*k^2*p^4 + 5214*k^2*p^3 + 2341*k^2*p^2 - 94*k^2*p - 25*k^2 + 1088*k*p^8 + 848*k*p^7 - 6416*k*p^6 - 4912*k*p^5 + 2936*k*p^4 + 2659*k*p^3 + 404*k*p^2 - 273*k*p + 10*k + 192*p^8 + 304*p^7 - 544*p^6 - 736*p^5 + 468*p^4 + 511*p^3 - 121*p^2 - 79*p + 5)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
def certAsat1 : E := 4*(k + 1)*(p + 1)*(2*p - 1)^3*(4*p^2 + 1)^3*(512*k^2*p^7 - 1024*k^2*p^6 - 1568*k^2*p^5 - 1984*k^2*p^4 - 2328*k^2*p^3 - 654*k^2*p^2 + 37*k^2*p + 15*k^2 + 768*k*p^7 + 1664*k*p^6 - 2128*k*p^5 - 4192*k*p^4 - 1772*k*p^3 - 262*k*p^2 + 187*k*p - 5*k + 192*p^7 + 496*p^6 - 48*p^5 - 784*p^4 - 316*p^3 + 195*p^2 + 74*p - 5)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
def certAsat2 : E := -4*(2*k + 1)*(p + 1)*(2*p - 1)^2*(4*p^2 + 1)^3*(512*k^2*p^8 - 2816*k^2*p^7 + 992*k^2*p^6 + 2192*k^2*p^5 - 2280*k^2*p^4 - 1396*k^2*p^3 - 344*k^2*p^2 + 10*k^2*p + 10*k^2 + 1152*k*p^8 - 1184*k*p^7 - 3568*k*p^6 - 2416*k*p^5 - 1832*k*p^4 - 1278*k*p^3 - 97*k*p^2 + 83*k*p + 384*p^8 + 416*p^7 - 1008*p^6 - 608*p^5 + 464*p^4 + 118*p^3 + 165*p^2 + 74*p - 5)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
def certAsat3 : E := -4*(k + 1)*(2*k + 1)*(p + 1)^2*(2*p - 1)^2*(4*p^2 + 1)^3*(512*k*p^7 - 256*k*p^6 + 736*k*p^5 + 1968*k*p^4 + 872*k*p^3 + 176*k*p^2 - 12*k*p - 5*k + 384*p^7 + 800*p^6 - 208*p^5 - 816*p^4 - 352*p^3 - 234*p^2 - 69*p + 5)
def certAsat : Row := ⟨certAsat0, certAsat1, certAsat2, certAsat3⟩
def curveA : Curve := ⟨p + 1,
  4*p^2 + 1,
  1 - p,
  (2*p - 1)^2,
  -p*(p + 1),
  2*(p + 1)*(2*p - 1)*(4*p^2 + 1),
  8*p^2*(p + 1)*(2*p - 1),
  -2*(2*p - 1)*(4*p^2 - 2*p - 1),
  (p + 1)*(2*p - 1)*(4*p^2 + 1),
  -(p - 1)*(2*p - 1)*(4*p^2 + 1),
  -(p + 1)*(2*p + 1)*(4*p^2 + 1),
  -(p + 1)*(2*p - 1)^2*(2*p + 1),
  4*p*(p + 1)*(2*p + 1),
  ⟨-2*p*(30*p - 1), -2*p*(94*p - 5), -6*p*(32*p - 3), -(4*p - 1)*(16*p + 1)⟩,
  ⟨4*p^2*(4*p - 7), -48*p^3 + 12*p^2 + 10*p - 1, (4*p - 1)*(8*p^2 + 6*p - 1), 0⟩,
  -2*p*(6*p + 5),
  -16*p^2 + 4*p + 5,
  10*(4*p + 1)⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
def certBG0 : E := 4*(4*p - 1)*(8*p - 1)^3*(64*p^3 + 32*p^2 - 12*p + 1)^3*(1572864*k^3*p^9 - 1851392*k^3*p^8 + 888832*k^3*p^7 - 350208*k^3*p^6 + 73216*k^3*p^5 + 9216*k^3*p^4 - 4544*k^3*p^3 + 544*k^3*p^2 - 72*k^3*p + 4*k^3 + 2359296*k^2*p^9 - 4128768*k^2*p^8 + 2512896*k^2*p^7 - 652800*k^2*p^6 + 33792*k^2*p^5 + 17088*k^2*p^4 - 1440*k^2*p^3 - 24*k^2*p^2 - 48*k^2*p + 3*k^2 + 819200*k*p^9 - 1789952*k*p^8 + 1290240*k*p^7 - 412160*k*p^6 + 68352*k*p^5 - 10816*k*p^4 + 2880*k*p^3 - 328*k*p^2 + 4*k*p - 98304*p^9 + 110592*p^8 - 36864*p^7 - 9216*p^6 + 12288*p^5 - 4416*p^4 + 768*p^3 - 48*p^2)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
def certBG1 : E := -16*p*(k + 1)*(4*p - 1)*(8*p - 1)^3*(8*p^2 - 4*p + 1)*(64*p^3 + 32*p^2 - 12*p + 1)^3*(32768*k^2*p^6 - 23040*k^2*p^5 + 10880*k^2*p^4 - 4736*k^2*p^3 + 704*k^2*p^2 - 56*k^2*p + 10*k^2 + 32768*k*p^6 - 47616*k*p^5 + 19328*k*p^4 - 2624*k*p^3 - 64*k*p^2 - 32*k*p + 10*k - 3072*p^6 + 1920*p^5 - 192*p^4 - 384*p^3 + 192*p^2 - 42*p + 3)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
def certBG2 : E := -4*(2*k + 1)*(4*p - 1)*(8*p - 1)^2*(8*p^2 - 4*p + 1)*(64*p^3 + 32*p^2 - 12*p + 1)^3*(655360*k^2*p^9 + 442368*k^2*p^8 - 1560576*k^2*p^7 + 746496*k^2*p^6 - 81408*k^2*p^5 - 11200*k^2*p^4 + 3456*k^2*p^3 - 592*k^2*p^2 + 64*k^2*p - 3*k^2 + 425984*k*p^9 + 49152*k*p^8 - 706560*k*p^7 + 437760*k*p^6 - 105216*k*p^5 + 19840*k*p^4 - 3168*k*p^3 + 232*k*p^2 - 4*k*p - 98304*p^9 + 55296*p^7 - 16896*p^6 - 4608*p^5 + 4032*p^4 - 768*p^3 + 48*p^2)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
def certBG3 : E := 16*p*(k + 1)*(2*k + 1)*(4*p - 1)*(8*p - 1)^2*(8*p^2 - 4*p + 1)^2*(64*p^3 + 32*p^2 - 12*p + 1)^3*(20480*k*p^6 + 11776*k*p^5 - 20096*k*p^4 + 4928*k*p^3 - 528*k*p^2 + 64*k*p - 4*k - 3072*p^6 - 1536*p^5 + 960*p^4 - 48*p^3 - 168*p^2 + 42*p - 3)
def certBG : Row := ⟨certBG0, certBG1, certBG2, certBG3⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
def certBsat0 : E := -4*(4*p - 1)*(8*p - 1)^3*(64*p^3 + 32*p^2 - 12*p + 1)^3*(1855425871872*k^3*p^17 - 5257039970304*k^3*p^16 + 5257039970304*k^3*p^15 - 2989297238016*k^3*p^14 + 1178112884736*k^3*p^13 - 337675026432*k^3*p^12 + 74024222720*k^3*p^11 - 12715294720*k^3*p^10 + 1646723072*k^3*p^9 - 140574720*k^3*p^8 - 7303168*k^3*p^7 + 6519808*k^3*p^6 - 1688576*k^3*p^5 + 255104*k^3*p^4 - 21696*k^3*p^3 + 1328*k^3*p^2 - 64*k^3*p + 2*k^3 + 2473901162496*k^2*p^17 - 6957847019520*k^2*p^16 + 7975754268672*k^2*p^15 - 4963103145984*k^2*p^14 + 1665474232320*k^2*p^13 - 94380228608*k^2*p^12 - 202465869824*k^2*p^11 + 118170714112*k^2*p^10 - 38264012800*k^2*p^9 + 8564342784*k^2*p^8 - 1425340416*k^2*p^7 + 180835328*k^2*p^6 - 17278720*k^2*p^5 + 1069824*k^2*p^4 - 11104*k^2*p^3 - 3792*k^2*p^2 + 236*k^2*p - 4*k^2 + 773094113280*k*p^17 - 1971389988864*k*p^16 + 2243583541248*k*p^15 - 1277417226240*k*p^14 + 202320642048*k*p^13 + 235793285120*k*p^12 - 217808109568*k*p^11 + 101039341568*k*p^10 - 31088656384*k*p^9 + 6746161152*k*p^8 - 1041677312*k*p^7 + 112748544*k*p^6 - 8510080*k*p^5 + 441024*k*p^4 - 9200*k*p^3 - 768*k*p^2 + 58*k*p - k + 154618822656*p^17 - 115964116992*p^16 - 124017180672*p^15 + 267160387584*p^14 - 238534262784*p^13 + 143539568640*p^12 - 66197913600*p^11 + 24160567296*p^10 - 6876069888*p^9 + 1466769408*p^8 - 222541824*p^7 + 22444032*p^6 - 1396224*p^5 + 54144*p^4 - 1824*p^3 + 48*p^2)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
def certBsat1 : E := 16*p*(k + 1)*(4*p - 1)*(8*p - 1)^3*(8*p^2 - 4*p + 1)*(64*p^3 + 32*p^2 - 12*p + 1)^3*(57982058496*k^2*p^14 - 115964116992*k^2*p^13 + 93012885504*k^2*p^12 - 49325015040*k^2*p^11 + 18721800192*k^2*p^10 - 5284560896*k^2*p^9 + 1099235328*k^2*p^8 - 146907136*k^2*p^7 + 5842944*k^2*p^6 + 2706944*k^2*p^5 - 755200*k^2*p^4 + 111104*k^2*p^3 - 10848*k^2*p^2 + 616*k^2*p - 16*k^2 + 19327352832*k*p^14 - 57982058496*k*p^13 + 67645734912*k*p^12 - 39359348736*k*p^11 + 11489771520*k*p^10 - 59506688*k*p^9 - 1420754944*k*p^8 + 646914048*k*p^7 - 161550336*k*p^6 + 25735680*k*p^5 - 2614144*k*p^4 + 171520*k*p^3 - 8800*k*p^2 + 392*k*p - 10*k + 4831838208*p^14 - 1207959552*p^13 - 4479516672*p^12 + 6109003776*p^11 - 4399693824*p^10 + 2285764608*p^9 - 925802496*p^8 + 292116480*p^7 - 68818944*p^6 + 11427072*p^5 - 1240896*p^4 + 80928*p^3 - 3168*p^2 + 108*p - 3)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
def certBsat2 : E := 4*(2*k + 1)*(4*p - 1)*(8*p - 1)^2*(8*p^2 - 4*p + 1)*(64*p^3 + 32*p^2 - 12*p + 1)^3*(-1546188226560*k^2*p^16 + 1372242051072*k^2*p^15 - 37849399296*k^2*p^14 - 398727315456*k^2*p^13 + 249766608896*k^2*p^12 - 79753641984*k^2*p^11 + 14275837952*k^2*p^10 - 1161822208*k^2*p^9 - 85180416*k^2*p^8 + 41562112*k^2*p^7 - 7468032*k^2*p^6 + 970496*k^2*p^5 - 93696*k^2*p^4 + 4672*k^2*p^3 - 48*k^2*p^2 - 4*k^2*p + 154618822656*k*p^17 - 560493232128*k*p^16 + 250450280448*k*p^15 + 132573560832*k*p^14 - 126533763072*k*p^13 + 21242052608*k*p^12 + 23065001984*k*p^11 - 21315321856*k*p^10 + 9516875776*k*p^9 - 2727018496*k*p^8 + 531204096*k*p^7 - 71628288*k*p^6 + 6740352*k*p^5 - 415808*k*p^4 + 9568*k*p^3 + 760*k*p^2 - 58*k*p + k + 154618822656*p^17 + 57982058496*p^16 - 203742511104*p^15 + 93516201984*p^14 + 14042529792*p^13 - 39699087360*p^12 + 28487712768*p^11 - 14111342592*p^10 + 5077794816*p^9 - 1271095296*p^8 + 210604032*p^7 - 21986304*p^6 + 1380096*p^5 - 53760*p^4 + 1824*p^3 - 48*p^2)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
def certBsat3 : E := -16*p*(k + 1)*(2*k + 1)*(4*p - 1)*(8*p - 1)^2*(8*p^2 - 4*p + 1)^2*(64*p^3 + 32*p^2 - 12*p + 1)^3*(-28991029248*k*p^13 + 11475615744*k*p^12 + 4353687552*k*p^11 - 5665456128*k*p^10 + 2622619648*k*p^9 - 680034304*k*p^8 + 105357312*k*p^7 - 6668288*k*p^6 - 1198592*k*p^5 + 422912*k*p^4 - 66688*k*p^3 + 6704*k*p^2 - 384*k*p + 10*k + 4831838208*p^14 + 4227858432*p^13 - 4253024256*p^12 + 795869184*p^11 + 836763648*p^10 - 822214656*p^9 + 479133696*p^8 - 201412608*p^7 + 57974784*p^6 - 10734336*p^5 + 1214208*p^4 - 79968*p^3 + 3144*p^2 - 108*p + 3)
def certBsat : Row := ⟨certBsat0, certBsat1, certBsat2, certBsat3⟩
def curveB : Curve := ⟨8*p^2 - 4*p + 1,
  64*p^3 + 32*p^2 - 12*p + 1,
  4*p*(2*p - 1),
  (8*p - 1)^2,
  -2*p*(8*p^2 - 4*p + 1),
  2*(4*p - 1)*(8*p - 1)*(8*p^2 - 4*p + 1)*(64*p^3 + 32*p^2 - 12*p + 1),
  8*p*(8*p - 1)^2*(8*p^2 - 1)*(8*p^2 - 4*p + 1),
  2*(4*p - 1)*(8*p - 1)*(512*p^4 - 320*p^3 + 40*p^2 - 8*p + 1),
  -8*p*(8*p - 1)*(8*p^2 - 4*p + 1)*(64*p^3 + 32*p^2 - 12*p + 1),
  -32*p^2*(2*p - 1)*(8*p - 1)*(64*p^3 + 32*p^2 - 12*p + 1),
  (8*p^2 - 4*p + 1)*(32*p^2 - 4*p + 1)*(64*p^3 + 32*p^2 - 12*p + 1),
  (8*p - 1)^2*(8*p^2 - 4*p + 1)*(32*p^2 - 4*p + 1),
  -4*p*(4*p - 1)^2*(8*p^2 - 4*p + 1)*(32*p^2 - 4*p + 1),
  ⟨4*p*(16*p - 1), 6*p*(32*p - 3), 6*p*(32*p - 5), (4*p - 1)*(16*p - 1)⟩,
  ⟨48*p^2*(16*p - 1)*(1280*p^3 - 192*p^2 + 12*p - 5), -884736*p^6 + 245760*p^5 - 48640*p^4 + 1024*p^3 + 448*p^2 - 32*p + 1, (16*p - 1)*(12288*p^5 - 3072*p^4 + 832*p^3 + 96*p^2 - 20*p + 1), 0⟩,
  8*p*(24*p^2 - 3*p - 1),
  2*(4*p - 1)*(6*p - 1),
  -3*(4*p - 1)*(64*p^2 + 1)⟩
end Sun.Pack

namespace Sun.Pack
@[simp] lemma vt6 (x y : ℝ) : val x y 6 = 6 := by change ((6:ℕ):ℝ) = _; norm_num
@[simp] lemma vt7 (x y : ℝ) : val x y 7 = 7 := by change ((7:ℕ):ℝ) = _; norm_num
@[simp] lemma vt8 (x y : ℝ) : val x y 8 = 8 := by change ((8:ℕ):ℝ) = _; norm_num
@[simp] lemma vt10 (x y : ℝ) : val x y 10 = 10 := by change ((10:ℕ):ℝ) = _; norm_num
@[simp] lemma vt12 (x y : ℝ) : val x y 12 = 12 := by change ((12:ℕ):ℝ) = _; norm_num
@[simp] lemma vt16 (x y : ℝ) : val x y 16 = 16 := by change ((16:ℕ):ℝ) = _; norm_num
@[simp] lemma vt20 (x y : ℝ) : val x y 20 = 20 := by change ((20:ℕ):ℝ) = _; norm_num
@[simp] lemma vt24 (x y : ℝ) : val x y 24 = 24 := by change ((24:ℕ):ℝ) = _; norm_num
@[simp] lemma vt30 (x y : ℝ) : val x y 30 = 30 := by change ((30:ℕ):ℝ) = _; norm_num
@[simp] lemma vt32 (x y : ℝ) : val x y 32 = 32 := by change ((32:ℕ):ℝ) = _; norm_num
@[simp] lemma vt40 (x y : ℝ) : val x y 40 = 40 := by change ((40:ℕ):ℝ) = _; norm_num
@[simp] lemma vt48 (x y : ℝ) : val x y 48 = 48 := by change ((48:ℕ):ℝ) = _; norm_num
@[simp] lemma vt64 (x y : ℝ) : val x y 64 = 64 := by change ((64:ℕ):ℝ) = _; norm_num
@[simp] lemma vt94 (x y : ℝ) : val x y 94 = 94 := by change ((94:ℕ):ℝ) = _; norm_num
@[simp] lemma vt96 (x y : ℝ) : val x y 96 = 96 := by change ((96:ℕ):ℝ) = _; norm_num
@[simp] lemma vt192 (x y : ℝ) : val x y 192 = 192 := by change ((192:ℕ):ℝ) = _; norm_num
@[simp] lemma vt320 (x y : ℝ) : val x y 320 = 320 := by change ((320:ℕ):ℝ) = _; norm_num
@[simp] lemma vt448 (x y : ℝ) : val x y 448 = 448 := by change ((448:ℕ):ℝ) = _; norm_num
@[simp] lemma vt512 (x y : ℝ) : val x y 512 = 512 := by change ((512:ℕ):ℝ) = _; norm_num
@[simp] lemma vt832 (x y : ℝ) : val x y 832 = 832 := by change ((832:ℕ):ℝ) = _; norm_num
@[simp] lemma vt1024 (x y : ℝ) : val x y 1024 = 1024 := by change ((1024:ℕ):ℝ) = _; norm_num
@[simp] lemma vt1280 (x y : ℝ) : val x y 1280 = 1280 := by change ((1280:ℕ):ℝ) = _; norm_num
@[simp] lemma vt3072 (x y : ℝ) : val x y 3072 = 3072 := by change ((3072:ℕ):ℝ) = _; norm_num
@[simp] lemma vt12288 (x y : ℝ) : val x y 12288 = 12288 := by change ((12288:ℕ):ℝ) = _; norm_num
@[simp] lemma vt48640 (x y : ℝ) : val x y 48640 = 48640 := by change ((48640:ℕ):ℝ) = _; norm_num
@[simp] lemma vt245760 (x y : ℝ) : val x y 245760 = 245760 := by change ((245760:ℕ):ℝ) = _; norm_num
@[simp] lemma vt884736 (x y : ℝ) : val x y 884736 = 884736 := by change ((884736:ℕ):ℝ) = _; norm_num
end Sun.Pack

namespace Sun.Pack
noncomputable section
open E
def jE (a b : E) := dp a * b - a * dp b
lemma vj (x : ℝ) (a b : E) : val x 0 (jE a b) = jac x a b := by simp [jE,jac]
def rules (t : Curve) (v : E) :=
  [t.D*p*jE t.X t.L - t.ax*(t.X^2-t.L^2),
   t.bx*t.L-t.ax*t.X,
   t.D*p*jE t.Y t.Q-2*t.ay*t.Y*(t.Y-t.Q),
   t.byy*t.Q-t.ay*t.Y,
   t.yy*t.Q-t.ay*(t.Y-t.Q),
   t.D*p*jE t.Z t.Q-t.zz*t.Z*t.Q,
   t.D*p*jE t.Q v-2*t.om*t.Q*v]

structure Static (t : Curve) : Prop extends Fixed t where
  L : Independent t.L
  Q : Independent t.Q
  X : Independent t.X
  Y : Independent t.Y
  Z : Independent t.Z
  ax : Independent t.ax
  bx : Independent t.bx
  ay : Independent t.ay
  byy : Independent t.byy
  yy : Independent t.yy
  zz : Independent t.zz
  om : Independent t.om

lemma proveRules {t : Curve} {V : E} (h : Static t)
    (hr : (rules t V).all (test (2^64) (2^1800)) = true) (x y : ℝ) :
    Formulas t V x y := by
  simp only [rules,List.all_cons,List.all_nil,Bool.and_eq_true,and_true] at hr
  obtain ⟨a,b,c,d,e,f,g⟩ := hr
  have all := And.intro (sound _ a x 0) (And.intro (sound _ b x 0) (And.intro
    (sound _ c x 0) (And.intro (sound _ d x 0) (And.intro (sound _ e x 0)
    (And.intro (sound _ f x 0) (sound _ g x 0))))))
  simp only [vsub,vmul,vj,vp,vt2,vpow,sub_eq_zero] at all
  refine ⟨h.L x y,h.Q x y,h.X x y,h.Y x y,h.Z x y,h.D x y,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    simp only [h.ax x y,h.bx x y,h.ay x y,h.byy x y,h.yy x y,h.zz x y,h.om x y]
    tauto

def VA : E := 1
def VB : E := 1-4*p
lemma staA : Static curveA := by
  constructor
  · constructor <;> first | exact fun _ _ => rfl | exact ⟨fun _ _ => rfl,fun _ _ => rfl,
      fun _ _ => rfl,fun _ _ => rfl⟩ | rfl
  all_goals exact fun _ _ => rfl

lemma staB : Static curveB := by
  constructor
  · constructor <;> first | exact fun _ _ => rfl | exact ⟨fun _ _ => rfl,fun _ _ => rfl,
      fun _ _ => rfl,fun _ _ => rfl⟩ | rfl
  all_goals exact fun _ _ => rfl

lemma formA : ∀ x y, Formulas curveA VA x y := proveRules (V:=VA) staA (by decide +kernel)
lemma formB : ∀ x y, Formulas curveB VB x y := proveRules (V:=VB) staB (by decide +kernel)
end
end Sun.Pack

namespace Sun.Pack
noncomputable section
open Set Real
def stopB := (2 - √3)/8
lemma stopBmem : stopB ∈ Ioo 0 (1/28) := by
  unfold stopB
  constructor <;> nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), Real.sqrt_nonneg 3]

lemma insideA {x : ℝ} (hx : x ∈ Icc 0 (1/9)) : Inside curveA VA x := by
  obtain ⟨h0,h1⟩ := hx
  have hl : 0 < x+1 := by linarith
  have hm : 2*x-1 < 0 := by linarith
  constructor <;> simp [curveA,VA]
  all_goals first
    | positivity
    | exact sq_pos_of_ne_zero hm.ne
    | nlinarith
    | rw [abs_of_nonneg h0,abs_of_pos hl]; nlinarith

lemma innerA {x : ℝ} (hx : x ∈ Ioo 0 (1/9)) : Interior curveA VA x := by
  have h := insideA (Ioo_subset_Icc_self hx)
  obtain ⟨h0,h1⟩ := hx
  have hl : 0 < x+1 := by linarith
  have hm : 2*x-1 < 0 := by linarith
  refine ⟨h,?_,?_,?_,?_⟩ <;> simp [curveA]
  all_goals first | positivity | nlinarith | (repeat' apply And.intro) <;> nlinarith

lemma insideB {x : ℝ} (hx : x ∈ Icc 0 stopB) : Inside curveB VB x := by
  obtain ⟨h0,h1⟩ := hx
  have h2 := h1.trans_lt stopBmem.2
  have hl : 0 < 8*x^2-4*x+1 := by nlinarith
  have h3 : 0 ≤ x^3 := by positivity
  have hm : 8*x-1 < 0 := by linarith
  have hq : 0 < 64*x^3+32*x^2-12*x+1 := by nlinarith
  have hu : 0 < (4*x-1)^2 := sq_pos_of_ne_zero (by linarith)
  constructor <;> simp [curveB,VB]
  all_goals first
    | assumption
    | exact sq_pos_of_ne_zero hm.ne
    | nlinarith [mul_nonneg h0 hu.le]
    | rw [abs_of_nonneg h0,abs_of_pos hl]; nlinarith [mul_le_mul_of_nonneg_left (show 8*x^2-4*x+1 ≤ 1 by nlinarith) h0]

lemma innerB {x : ℝ} (hx : x ∈ Ioo 0 stopB) : Interior curveB VB x := by
  have h := insideB (Ioo_subset_Icc_self hx)
  obtain ⟨h0,h1⟩ := hx
  have h2 := h1.trans stopBmem.2
  have hl : 0 < 8*x^2-4*x+1 := by nlinarith
  have h3 : 0 < x^3 := by positivity
  have hm : 8*x-1 < 0 := by linarith
  have hq : 0 < 64*x^3+32*x^2-12*x+1 := by nlinarith
  have hu : 0 < (4*x-1)^2 := sq_pos_of_ne_zero (by linarith)
  refine ⟨h,?_,?_,?_,?_⟩ <;> simp [curveB]
  all_goals first | nlinarith [mul_pos h0 hu] | (repeat' constructor) <;> nlinarith
end
end Sun.Pack

/- 8. Vanishing of the auxiliary solution by its order at the origin. -/

namespace Sun
noncomputable section
open Filter Topology Set

def lead (n : ℕ) (g : ℝ → ℝ) (p : ℝ) := (n:ℝ) * g p + th g p
lemma anLead (n : ℕ) {g : ℝ → ℝ} (h : AnalyticAt ℝ g 0) :
    AnalyticAt ℝ (lead n g) 0 := (analyticAt_const.mul h).add (anTh h)

lemma thFactor {f g : ℝ → ℝ} {n : ℕ} (h : AnalyticAt ℝ g 0)
    (e : ∀ᶠ p in 𝓝 (0:ℝ), f p = p^n * g p) :
    ∀ᶠ p in 𝓝 (0:ℝ), th f p = p^n * lead n g p := by
  have he : f =ᶠ[𝓝 0] (fun p => p^n*g p) := e
  filter_upwards [he.eventuallyEq_nhds,h.eventually_analyticAt] with p hp hg
  unfold lead th
  have hd := (hasDerivAt_pow n p).mul hg.differentiableAt.hasDerivAt
  rw [hp.deriv_eq]
  change p * deriv ((fun t : ℝ => t^n) * g) p = _
  rw [hd.deriv]
  cases n with
  | zero => simp
  | succ n => simp only [Nat.succ_sub_one,pow_succ]; ring

lemma indicial {f a b c d : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (h0 : f 0 = 0)
    (ha : ContinuousAt a 0) (hb : ContinuousAt b 0)
    (hc : ContinuousAt c 0) (hd : ContinuousAt d 0)
    (he : ∀ᶠ p in 𝓝[>] (0:ℝ),
      a p*f p + b p*th f p + c p*th (th f) p + d p*th (th (th f)) p = 0)
    (hh : ∀ n : ℕ, 0 < n → (n = 1 → deriv f 0 ≠ 0) →
      a 0 + b 0*n + c 0*(n:ℝ)^2 + d 0*(n:ℝ)^3 ≠ 0) :
    ∀ᶠ p in 𝓝 (0:ℝ), f p = 0 := by
  by_contra hn
  obtain ⟨n,g,hg,hg0,hfg⟩ := hf.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hn
  simp only [sub_zero,smul_eq_mul] at hfg
  have hn0 : 0 < n := by
    by_contra! hne
    have ee := hfg.self_of_nhds
    simp [Nat.eq_zero_of_le_zero hne,h0,Ne.symm hg0] at ee
  have hn1 : n = 1 → deriv f 0 ≠ 0 := by
    intro e
    subst n
    have h : f =ᶠ[𝓝 0] (fun p => p*g p) := by simpa [EventuallyEq] using hfg
    rw [h.deriv_eq]
    change deriv ((fun t : ℝ => t) * g) 0 ≠ 0
    rw [((hasDerivAt_id' (0:ℝ)).mul hg.differentiableAt.hasDerivAt).deriv]
    simpa using hg0
  have h1 := thFactor hg hfg
  have h2 := thFactor (anLead n hg) h1
  have h3 := thFactor (anLead n (anLead n hg)) h2
  let L := lead n
  have H : ContinuousAt (fun p => a p*g p + b p*L g p + c p*L (L g) p +
      d p*L (L (L g)) p) 0 :=
    (((ha.mul hg.continuousAt).add (hb.mul (anLead n hg).continuousAt)).add
      (hc.mul (anLead n (anLead n hg)).continuousAt)).add
        (hd.mul (anLead n (anLead n (anLead n hg))).continuousAt)
  have ez : a 0*g 0 + b 0*L g 0 + c 0*L (L g) 0 + d 0*L (L (L g)) 0 = 0 := by
    apply tendsto_nhds_unique (H.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0)))
    apply tendsto_const_nhds.congr'
    filter_upwards [he, self_mem_nhdsWithin, hfg.filter_mono nhdsWithin_le_nhds,
      h1.filter_mono nhdsWithin_le_nhds,h2.filter_mono nhdsWithin_le_nhds,
      h3.filter_mono nhdsWithin_le_nhds] with p e hp e0 e1 e2 e3
    rw [e0,e1,e2,e3] at e
    apply mul_left_cancel₀ (pow_ne_zero n (ne_of_gt (show 0 < p from hp)))
    unfold L
    linear_combination -e
  apply mul_ne_zero (hh n hn0 hn1) hg0
  simp only [L,lead,th,zero_mul,add_zero] at ez
  linear_combination ez
end
end Sun

namespace Sun.Pack
noncomputable section
open Filter Topology

variable {u v z w : ℝ → ℝ}
lemma initBlock (r : Regular u v z w 0) (hz : z 0 = 0) (hv : v 0 = 1) (j : ℕ) :
    (∑' n, series j u v z n 0) = (0:ℝ)^j ∧
    HasDerivAt (fun x => ∑' n, series j u v z n x) (2 * deriv z 0 * u 0) 0 := by
  have h := seriesJets r.lu r.lv r.lz r.hu r.hv r.hz j
  have der (n : ℕ) : HasDerivAt (series j u v z n)
      (if n = 1 then 2 * deriv z 0 * u 0 else 0) 0 := by
    have hn := ((Pan n (u 0)).1.comp r.lu.an).differentiableAt.hasDerivAt
    have hm := ((Pan (2*n) (v 0)).1.comp r.lv.an).differentiableAt.hasDerivAt
    have e := ((((r.lz.an.differentiableAt.hasDerivAt.pow n).const_mul
      (n.centralBinom:ℝ)).mul hn).mul hm).const_mul ((n:ℝ)^j)
    cases n with
    | zero =>
      have h0 : series j u v z 0 = fun _ => (0:ℝ)^j := by
        ext x; simp [series,base,Nat.centralBinom]
      rw [h0]; exact hasDerivAt_const _ _
    | succ n =>
      apply e.congr_deriv
      cases n with
      | zero =>
        norm_num [Function.comp_apply,Pi.pow_apply,hz,hv,Nat.centralBinom,Nat.choose,
          show ∀ x : ℝ, P 1 x = x from fun x => by simpa using Prec 0 x,
          show P 2 (1:ℝ) = 1 from by
            rw [Prec 1,Rrec 0,Prec 0]; norm_num]
      | succ n =>
        simp [Function.comp_apply,Pi.pow_apply,hz]
  constructor
  · rw [tsum_eq_single 0]
    · simp [series,base,Nat.centralBinom]
    · intro n hn; simp [series,base,hz,zero_pow hn]
  · have ht := h.der.converge
    have ed : ∀ᶠ n in atTop, deriv (block (series j u v z) n) 0 = 2 * deriv z 0 * u 0 := by
      filter_upwards [eventually_ge_atTop 2] with n hn
      have hd := HasDerivAt.fun_sum (u:=Finset.range n) (fun i _ => der i)
      simpa [show 1 < n by omega] using! hd.deriv
    have e := tendsto_nhds_unique ht (tendsto_const_nhds.congr' (ed.mono fun _ h => h.symm))
    rw [← e]
    exact h.1.differentiableAt.hasDerivAt

lemma initSum (r : Regular u v z w 0) (hz : z 0 = 0) (hv : v 0 = 1) (hw : w 0 = 1)
    (j : ℕ) :
    normSum u v z w j 0 = (0:ℝ)^j ∧
    deriv (normSum u v z w j) 0 = 2 * deriv z 0 * u 0 - (0:ℝ)^j * deriv w 0 := by
  obtain ⟨h,e⟩ := initBlock r hz hv j
  constructor
  · simp [normSum,h,hw]
  · exact (e.div r.aw.differentiableAt.hasDerivAt r.w0).deriv.trans (by simp [hw,h])

lemma initS {t : Curve} {f g : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0)
    (hf0 : f 0 = 1) (hg0 : g 0 = 0) (hc : val 0 0 t.c0 = 0)
    (hd : val 0 0 (dp t.c0) + val 0 0 t.c1 * deriv f 0 - val 0 0 t.c2 * deriv g 0 = 0) :
    satFn t f g 0 = 0 ∧ deriv (satFn t f g) 0 = 0 := by
  constructor
  · simp [satFn,th,hc,hg0]
  · have h1 := (hasDerivAt_id' (0:ℝ)).mul hf.deriv.differentiableAt.hasDerivAt
    have he := (((vder 0 0 t.c0).mul hf.differentiableAt.hasDerivAt).add
      ((vder 0 0 t.c1).mul h1)).sub ((vder 0 0 t.c2).mul hg.differentiableAt.hasDerivAt)
    exact he.deriv.trans (by simpa [hf0,hg0,hc] using hd)
end
end Sun.Pack

namespace Sun.Pack
noncomputable section
open Set Filter Topology
def sums (t : Curve) (V : E) := normSum (xu t) (yv t) (zf t) (wf t V)
def satellite (t : Curve) (V : E) := satFn t (sums t V 0) (sums t V 1)

lemma satZero {t : Curve} {r : ℝ} {f : ℝ → ℝ} (hr : 0 < r)
    (hf : AnalyticOnNhd ℝ f (Icc 0 r)) (hi : f 0 = 0 ∧ deriv f 0 = 0)
    (ha : val 0 0 t.sat.a = 0) (hb : val 0 0 t.sat.b = -(val 0 0 t.sat.c))
    (hc : val 0 0 t.sat.c ≠ 0) (hd : t.sat.d = 0)
    (he : ∀ p ∈ Ioo 0 r, applied t.sat 0 f p = 0) :
    ∀ p ∈ Icc 0 r, f p = 0 := by
  have h0 : (0:ℝ) ∈ Icc 0 r := left_mem_Icc.mpr hr.le
  apply hf.eqOn_of_preconnected_of_eventuallyEq (g:=fun _ => 0) analyticOnNhd_const
    isPreconnected_Icc h0
  refine indicial (hf 0 h0) hi.1 (vanalytic t.sat.a).continuousAt (vanalytic t.sat.b).continuousAt
    (vanalytic t.sat.c).continuousAt (vanalytic t.sat.d).continuousAt ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT hr] with p hp
    exact he p hp
  · intro n hn h1
    have h2 : 1 < n := by
      have hn1 : n ≠ 1 := fun e => h1 e hi.2
      omega
    have h3 : (1:ℝ) < n := by exact_mod_cast h2
    rw [ha,hb,hd,vzero]
    convert mul_ne_zero (mul_ne_zero hc (show (n:ℝ) ≠ 0 by positivity)) (sub_ne_zero.mpr h3.ne') using 1
    ring

lemma system {t : Curve} {V : E} {c e : Row} {r : ℝ} (hr : 0 < r) (ht : Static t)
    (hc : Certified t (quickG t) c) (he : Certified t (quickS t) e)
    (hi : ∀ ⦃x⦄, x ∈ Icc 0 r → Inside t V x)
    (hj : ∀ ⦃x⦄, x ∈ Ioo 0 r → Interior t V x)
    (hk : ∀ x y, Formulas t V x y)
    (h0 : zf t 0 = 0) (h1 : yv t 0 = 1) (h2 : wf t V 0 = 1)
    (h3 : val 0 0 t.c0 = 0)
    (h4 : val 0 0 (dp t.c0) + val 0 0 t.c1 * (2*deriv (zf t) 0*xu t 0 - deriv (wf t V) 0)
      - val 0 0 t.c2 * (2*deriv (zf t) 0*xu t 0) = 0)
    (ha : val 0 0 t.sat.a = 0) (hb : val 0 0 t.sat.b = -(val 0 0 t.sat.c))
    (hn : val 0 0 t.sat.c ≠ 0) :
    sums t V 0 0 = 1 ∧ AnalyticOnNhd ℝ (sums t V 0) (Icc 0 r) ∧
    (∀ p ∈ Ioo 0 r, applied t.coeff 0 (sums t V 0) p = 0) ∧
    ∀ p ∈ Icc 0 r, satellite t V p = 0 := by
  have hreg := (hi (left_mem_Icc.mpr hr.le)).reg
  have hf := initSum hreg h0 h1 h2 0
  have hg := initSum hreg h0 h1 h2 1
  simp only [pow_zero, pow_one,one_mul,zero_mul,sub_zero] at hf hg
  have hbth (p : ℝ) (hp : p ∈ Ioo 0 r) := both (hi (Ioo_subset_Icc_self hp)).reg
    ht.toFixed hc he (by filter_upwards [isOpen_Ioo.mem_nhds hp] with x h y; exact substParam (hj h) (hk _ y))
  refine ⟨hf.1,fun p hp => ((hi hp).reg.jets 0).1,fun p hp => (hbth p hp).1,
    satZero hr (fun p hp => ((hi hp).reg.satJets t).1) ?_ ha hb hn ht.last
      (fun p hp => (hbth p hp).2)⟩
  exact initS (hreg.jets 0).1 (hreg.jets 1).1 hf.1 hg.1 h3 (by unfold sums; rw [hf.2,hg.2]; exact h4)

end
end Sun.Pack

namespace Sun
noncomputable section
open Real Set
def reg (h : ℝ → ℝ) (r : ℝ) : Prop :=
  h 0 = 1 ∧ ∀ p ∈ Icc 0 r, AnalyticAt ℝ h p
def eqA (h : ℝ → ℝ) (p : ℝ) : Prop :=
  (1 + 12*p - 64*p^2) * th (th (th h)) p +
  (18*p - 192*p^2) * th (th h) p +
  (10*p - 188*p^2) * th h p + (2*p - 60*p^2) * h p = 0
def eqB (h : ℝ → ℝ) (p : ℝ) : Prop :=
  (1 - 20*p + 64*p^2) * th (th (th h)) p +
  (-30*p + 192*p^2) * th (th h) p +
  (-18*p + 192*p^2) * th h p + (-4*p + 64*p^2) * h p = 0
end
end Sun

namespace Sun.Pack
noncomputable section
open Set Real

@[simp] lemma dmul (a b : E) : dp (a*b) = dp a * b + a * dp b := rfl
@[simp] lemma dadd (a b : E) : dp (a+b) = dp a + dp b := rfl
@[simp] lemma dsub (a b : E) : dp (a-b) = dp a - dp b := rfl
@[simp] lemma dneg (a : E) : dp (-a) = -dp a := rfl
@[simp] lemma dpvar : dp E.p = 1 := rfl
@[simp] lemma dp2 (a : E) : dp (a^2) = dp a * (a*1) + a * (dp a * 1 + a * 0) := rfl
@[simp] lemma dp3 (a : E) : dp (a^3) = dp a * a^2 + a * dp (a^2) := rfl
@[simp] lemma dpn1 : dp 1 = 0 := rfl
@[simp] lemma dpn2 : dp 2 = 0 := rfl
@[simp] lemma dpn3 : dp 3 = 0 := rfl
@[simp] lemma dpn4 : dp 4 = 0 := rfl
@[simp] lemma dpn5 : dp 5 = 0 := rfl
@[simp] lemma dpn6 : dp 6 = 0 := rfl
@[simp] lemma dpn8 : dp 8 = 0 := rfl
@[simp] lemma dpn12 : dp 12 = 0 := rfl
@[simp] lemma dpn24 : dp 24 = 0 := rfl
@[simp] lemma dpn32 : dp 32 = 0 := rfl
@[simp] lemma dpn64 : dp 64 = 0 := rfl

lemma systemA {c e : Row} (hc : Certified curveA (quickG curveA) c)
    (he : Certified curveA (quickS curveA) e) :
    reg (sums curveA VA 0) (1/9) ∧
    (∀ p ∈ Ioo 0 (1/9), eqA (sums curveA VA 0) p) ∧
    ∀ p ∈ Icc 0 (1/9), satellite curveA VA p = 0 := by
  have h := insideA (x:=0) (left_mem_Icc.mpr (le_of_lt (by norm_num)))
  have hx : deriv (zf curveA) 0 = -1 := by
    unfold zf
    rw [fracD h.q.ne']
    norm_num [jac,curveA]
  have hw : deriv (wf curveA VA) 0 = 0 := by
    unfold wf
    rw [radD h.v.ne' h.sw]
    norm_num [jac,curveA,VA,radical,frac]
  obtain ⟨h0,h1,h2,h3⟩ := system (r:=(1/9)) (by norm_num) staA hc he
    @insideA @innerA formA (by norm_num [zf,frac,curveA]) (by norm_num [yv,radical,frac,curveA])
    (by norm_num [wf,radical,frac,curveA,VA]) (by simp [curveA]) (by
      rw [hx,hw]
      norm_num [xu,frac,curveA])
    (by norm_num [curveA]) (by norm_num [curveA]) (by norm_num [curveA])
  refine ⟨⟨h0,h1⟩,?_,h3⟩
  intro p hp
  specialize h2 p hp
  generalize sums curveA VA 0 = f at h2 ⊢
  simp [applied,curveA] at h2
  unfold eqA
  linear_combination h2

lemma systemB {c e : Row} (hc : Certified curveB (quickG curveB) c)
    (he : Certified curveB (quickS curveB) e) :
    reg (sums curveB VB 0) stopB ∧
    (∀ p ∈ Ioo 0 stopB, eqB (sums curveB VB 0) p) ∧
    ∀ p ∈ Icc 0 stopB, satellite curveB VB p = 0 := by
  have h := insideB (x:=0) (left_mem_Icc.mpr (le_of_lt stopBmem.1))
  have hx : deriv (zf curveB) 0 = -2 := by
    unfold zf
    rw [fracD h.q.ne']
    norm_num [jac,curveB]
  have hw : deriv (wf curveB VB) 0 = -4 := by
    unfold wf
    rw [radD h.v.ne' h.sw]
    norm_num [jac,curveB,VB,radical,frac]
  obtain ⟨h0,h1,h2,h3⟩ := system (r:=stopB) stopBmem.1 staB hc he
    @insideB @innerB formB (by norm_num [zf,frac,curveB]) (by norm_num [yv,radical,frac,curveB])
    (by norm_num [wf,radical,frac,curveB,VB]) (by simp [curveB]) (by
      rw [hx,hw]
      norm_num [xu,frac,curveB])
    (by norm_num [curveB]) (by norm_num [curveB]) (by norm_num [curveB])
  refine ⟨⟨h0,h1⟩,?_,h3⟩
  intro p hp
  specialize h2 p hp
  generalize sums curveB VB 0 = f at h2 ⊢
  simp [applied,curveB] at h2
  unfold eqB
  linear_combination h2
end
end Sun.Pack

namespace Sun.Pack
set_option maxHeartbeats 4000000 in
theorem checkAG : Certified curveA (quickG curveA) certAG := by
  constructor
  · refine ⟨2^46,2^920,?_⟩
    decide +kernel
  · refine ⟨2^46,2^920,?_⟩
    decide +kernel
end Sun.Pack

namespace Sun.Pack
set_option maxHeartbeats 4000000 in
theorem checkAS : Certified curveA (quickS curveA) certAsat := by
  constructor
  · refine ⟨2^52,2^1200,?_⟩
    decide +kernel
  · refine ⟨2^52,2^1200,?_⟩
    decide +kernel
end Sun.Pack

namespace Sun.Pack
set_option maxHeartbeats 4000000 in
theorem checkBG : Certified curveB (quickG curveB) certBG := by
  constructor
  · refine ⟨2^92,2^2950,?_⟩
    decide +kernel
  · refine ⟨2^92,2^2950,?_⟩
    decide +kernel
end Sun.Pack

namespace Sun.Pack
set_option maxHeartbeats 4000000 in
theorem checkBS : Certified curveB (quickS curveB) certBsat := by
  constructor
  · refine ⟨2^112,2^4500,?_⟩
    decide +kernel
  · refine ⟨2^112,2^4500,?_⟩
    decide +kernel
end Sun.Pack

/- 9. Elliptic series. The coefficients satisfy a Wallis recurrence.
Write E(x) = x(1−x)F′(x). The endpoint limits determine the Wronskian. -/

namespace Sun.Ell
noncomputable section
open Filter Topology Set Real Real.Wallis

def a (n : ℕ) : ℝ := (2*n+1:ℝ)⁻¹ / W n
def b (n : ℕ) : ℝ := (n:ℝ) * a n
def c (n : ℕ) : ℝ := a n / (4*((n:ℝ)+1))

@[simp] lemma a0 : a 0 = 1 := by norm_num [a,W]
@[simp] lemma b0 : b 0 = 0 := by simp [b]
lemma apos (n : ℕ) : 0 < a n := div_pos (by positivity) (W_pos _)
lemma arec (n : ℕ) : a (n+1) = a n * (2*(n:ℝ)+1)^2 / (2*n+2)^2 := by
  have hw := (W_pos n).ne'
  unfold a
  rw [W_succ, Nat.cast_add, Nat.cast_one,show 2*((n:ℝ)+1)+1 = 2*n+3 by ring]
  field_simp
lemma brec (n : ℕ) : b (n+1) - b n = c n := by
  unfold b c
  rw [arec,Nat.cast_succ,show 2*(n:ℝ)+2 = 2*((n:ℝ)+1) by ring]
  field_simp
  ring

lemma amono (n : ℕ) : a (n+1) ≤ a n := by
  rw [arec,div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (by gcongr; linarith) (apos _).le

lemma ale (n : ℕ) : a n ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih => exact (amono n).trans ih

lemma aLim : Tendsto a atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => 2*(n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (f:=fun n : ℕ => (n:ℝ)) (fun n => by linarith [Nat.cast_nonneg (α:=ℝ) n]) tendsto_natCast_atTop_atTop
  simpa using! h.inv_tendsto_atTop.div tendsto_W_nhds_pi_div_two
    (by positivity : π/2 ≠ 0)

lemma bLim : Tendsto b atTop (𝓝 (1/π)) := by
  have he : b = fun n => (1 / W n - a n)/2 := by
    ext n
    have hn := W_pos n
    unfold b a
    field_simp
    ring
  rw [he]
  rw [show 1/π = (1/(π/2)-0)/2 by field_simp; ring]
  exact (((tendsto_const_nhds (x:=(1:ℝ))).div tendsto_W_nhds_pi_div_two
    (by positivity)).sub aLim).div_const 2

lemma cSum : HasSum c (1/π) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (f:=c) (fun n => div_nonneg (apos n).le (by positivity)) _).mpr
  simp_rw [← brec,Finset.sum_range_sub,b0,sub_zero]
  exact bLim

lemma diffSum : HasSum (fun n => a n - a (n+1)) 1 := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun n => sub_nonneg.mpr (amono n)) _).mpr
  simp_rw [Finset.sum_range_sub',a0]
  simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub aLim
end
end Sun.Ell

namespace Sun.Ell
noncomputable section
open Filter Topology Set Real

def ser (d : ℕ → ℝ) (x : ℝ) := ∑' n, d n * x^n

lemma serJets {d : ℕ → ℝ} (hd : ∀ i, |d i| ≤ 1) {x : ℝ} (hx : |x| < 1) :
    Jets (block (fun i p => d i * p^i)) (ser d) x := by
  obtain ⟨r,hr,hr'⟩ := exists_between hx
  have hr0 := (abs_nonneg x).trans_lt hr
  let g (n : ℕ) (z : ℂ) := (d n:ℂ) * z^n
  have h := normJets (p:=x) (g:=g) (U:=Metric.ball 0 r)
    (summable_geometric_of_lt_one hr0.le hr') (by intro i; unfold g; fun_prop)
    Metric.isOpen_ball (by
      intro i z hz
      rw [Metric.mem_ball,dist_zero_right] at hz
      simp only [g,norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_pow]
      simpa using mul_le_mul (hd i) (pow_le_pow_left₀ (norm_nonneg z) hz.le i)
        (by positivity) zero_le_one)
    (by simpa [Metric.mem_ball,Real.norm_eq_abs])
  have e : rest (fun z => ∑' i, g i z) = ser d := by
    ext p
    dsimp [rest,ser,g]
    simp_rw [← Complex.ofReal_pow,← Complex.ofReal_mul,← Complex.ofReal_tsum,
      Complex.ofReal_re]
  have e' : (fun n => rest (block g n)) = block (fun i p => d i * p^i) := by
    ext n p
    dsimp [rest,block,g]
    simp_rw [← Complex.ofReal_pow,← Complex.ofReal_mul,← Complex.ofReal_sum,
      Complex.ofReal_re]
  rwa [e,e'] at h

lemma serSum {d : ℕ → ℝ} (hd : ∀ i, |d i| ≤ 1) {x : ℝ} (hx : |x| < 1) :
    Summable (fun n => d n * x^n) := by
  apply Summable.of_norm
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    (summable_geometric_of_lt_one (abs_nonneg x) hx)
  intro i
  rw [norm_mul,norm_pow,Real.norm_eq_abs,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (by positivity) (hd i)

lemma thSum {d : ℕ → ℝ} (hd : ∀ i, |d i| ≤ 1) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ => (n:ℝ)*d n * x^n) (x * deriv (ser d) x) := by
  have hs : Summable (fun n : ℕ => (n:ℝ)*d n*x^n) := by
    apply Summable.of_norm
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
      (summable_pow_mul_geometric_of_norm_lt_one 1 (r:=|x|) (by simpa using hx))
    intro i
    simp only [norm_mul,norm_pow,Real.norm_eq_abs,Nat.abs_cast,pow_one]
    gcongr
    exact mul_le_of_le_one_right (by positivity) (hd i)
  have j := (serJets hd hx).der.converge.const_mul x
  suffices (∑' n : ℕ, (n:ℝ)*d n*x^n) = x * deriv (ser d) x by
    rw [← this]
    exact hs.hasSum
  apply tendsto_nhds_unique hs.hasSum.tendsto_sum_nat
  apply j.congr'
  apply Eventually.of_forall
  intro n
  have e := HasDerivAt.fun_sum (u:=Finset.range n) (fun i _ =>
    (hasDerivAt_pow i x).const_mul (d i))
  change x * deriv (fun y => ∑ i ∈ Finset.range n, d i * y ^ i) x = ∑ i ∈ Finset.range n, (i:ℝ)*d i*x^i
  rw [e.deriv,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  cases i with
  | zero => simp
  | succ i => simp only [Nat.succ_sub_one,pow_succ]; ring
end
end Sun.Ell

namespace Sun.Ell
noncomputable section
open Filter Topology Set Real
def F := ser a
def E (x : ℝ) := x * ser c x
def q (x : ℝ) := x*(1-x)
lemma aBound (n : ℕ) : |a n| ≤ 1 := by rw [abs_of_pos (apos n)]; exact ale n
lemma cpos (n : ℕ) : 0 < c n := div_pos (apos n) (by positivity)
lemma cBound (n : ℕ) : |c n| ≤ 1 := by
  rw [abs_of_pos (cpos n)]
  exact (div_le_one (by positivity)).mpr (by linarith [ale n, Nat.cast_nonneg (α:=ℝ) n])

lemma anF {x : ℝ} (hx : |x| < 1) : AnalyticAt ℝ F x := (serJets aBound hx).1
lemma anE {x : ℝ} (hx : |x| < 1) : AnalyticAt ℝ E x := analyticAt_id.mul (serJets cBound hx).1
@[simp] lemma F0 : F 0 = 1 := by
  unfold F ser
  rw [tsum_eq_single 0]
  · simp
  · intro i hi; simp [zero_pow hi]
@[simp] lemma E0 : E 0 = 0 := by simp [E]

lemma peel {d : ℕ → ℝ} {x : ℝ} (h : Summable (fun i => d i*x^i)) :
    (1-x)*ser d x = d 0 + x * ser (fun i => d (i+1) - d i) x := by
  unfold ser
  conv_rhs => rw [← tsum_mul_left]
  have aux (i : ℕ) : x * ((d (i+1)-d i)*x^i) = d (i+1)*x^(i+1)-x*(d i*x^i) := by
    rw [pow_succ]; ring
  simp_rw [aux]
  rw [((summable_nat_add_iff 1).mpr h).tsum_sub (h.mul_left x),tsum_mul_left]
  have e := h.tsum_eq_zero_add
  simp only [pow_zero,mul_one] at e
  linear_combination e

lemma pair {x : ℝ} (hx : |x| < 1) : q x * deriv F x = E x ∧ deriv E x = F x / 4 := by
  constructor
  · have h : HasSum (fun n => b n*x^n) (x * deriv F x) := thSum aBound hx
    have e := peel h.summable
    simp only [b0,brec,zero_add] at e
    unfold ser at e
    rw [h.tsum_eq] at e
    unfold q E ser
    linear_combination e
  · have he := (hasDerivAt_id' x).mul (serJets cBound hx).1.differentiableAt.hasDerivAt
    have h := (show HasSum (fun n => c n*x^n) (ser c x) from (serSum cBound hx).hasSum).add
      (thSum cBound hx)
    have e : HasSum (fun n : ℕ => c n*x^n + (n:ℝ)*c n*x^n) (F x / 4) := by
      have hs : HasSum (fun n => a n*x^n/4) (F x/4) := (serSum aBound hx).hasSum.div_const 4
      rw [show (fun n : ℕ => c n*x^n + (n:ℝ)*c n*x^n) = fun n => a n*x^n/4 from ?_]
      · exact hs
      ext i
      unfold c
      field_simp
      ring
    exact he.deriv.trans (by simpa using h.unique e)

lemma endLim {d : ℕ → ℝ} {r : ℝ} (hd : ∀ i, 0 ≤ d i) (hr : HasSum d r) :
    Tendsto (fun t => ser d (1-t)) (𝓝[>] 0) (𝓝 r) := by
  have hc : ContinuousOn (ser d) (Icc 0 1) :=
    continuousOn_tsum (f:=fun i x => d i * x^i) (fun i => by fun_prop) hr.summable
      (fun i x hx => by
        rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hd i) (pow_nonneg hx.1 _))]
        exact mul_le_of_le_one_right (hd i) (pow_le_one₀ hx.1 hx.2))
  have et : Tendsto (fun t : ℝ => 1-t) (𝓝[>] 0) (𝓝[Icc 0 1] 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub
        (show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds)
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
    exact ⟨sub_nonneg.mpr ht.2.le,sub_le_self _ ht.1.le⟩
  have e : ser d 1 = r := by simpa [ser] using hr.tsum_eq
  rw [← e]
  exact (hc 1 (by simp)).tendsto.comp et

lemma endE : Tendsto (fun t => E (1-t)) (𝓝[>] 0) (𝓝 (1/π)) := by
  have he := (tendsto_const_nhds (x:=(1:ℝ))).sub
    (show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds)
  simpa [E] using he.mul (endLim (fun n => (cpos n).le) cSum)
end
end Sun.Ell

namespace Sun.Ell
noncomputable section
open Filter Topology Set Real

lemma endF : Tendsto (fun t => t*F (1-t)) (𝓝[>] 0) (𝓝 0) := by
  have he := (tendsto_const_nhds (x:=(1:ℝ))).sub
    (show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds)
  have hd := endLim (fun n => sub_nonneg.mpr (amono n)) diffSum
  have hl := (tendsto_const_nhds (x:=(1:ℝ))).sub (he.mul hd)
  simp only [sub_zero,mul_one,sub_self] at hl
  apply hl.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with x hx
  have h := peel (serSum aBound (x:=1-x) (by rw [abs_of_pos (sub_pos.mpr hx.2)]; linarith [hx.1]))
  have en : ser (fun i => a (i+1)-a i) (1-x) = -ser (fun i => a i-a (i+1)) (1-x) := by
    unfold ser
    rw [← tsum_neg]
    apply tsum_congr
    intro i
    ring
  rw [en,a0] at h
  unfold F
  linear_combination -h

def wr (t : ℝ) := E t*F (1-t) + F t*E (1-t)
lemma wrLim : Tendsto wr (𝓝[>] 0) (𝓝 (1/π)) := by
  have hx : |(0:ℝ)| < 1 := by simp
  have hD := ((serJets cBound hx).1.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s:=Ioi 0))).mul endF
  have hF := ((anF hx).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s:=Ioi 0))).mul endE
  have h := hD.add hF
  rw [F0,mul_zero,one_mul,zero_add] at h
  apply h.congr'
  filter_upwards with x
  simp only [wr,E]; ring

lemma wrD {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : HasDerivAt wr 0 x := by
  obtain ⟨h0,h1⟩ := hx
  have ha : |x| < 1 := by rwa [abs_of_pos h0]
  have hb : |1-x| < 1 := by rw [abs_of_pos (sub_pos.mpr h1)]; linarith
  have hi := (hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id' x)
  have e1 := (anE ha).differentiableAt.hasDerivAt.mul
    ((anF hb).differentiableAt.hasDerivAt.comp x hi)
  have e2 := (anF ha).differentiableAt.hasDerivAt.mul
    ((anE hb).differentiableAt.hasDerivAt.comp x hi)
  apply (e1.add e2).congr_deriv
  simp only [Function.comp_apply,(pair ha).2,(pair hb).2,
    ← (pair ha).1,← (pair hb).1,q]
  ring

theorem wronskian {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    E x*F (1-x) + F x*E (1-x) = 1/π := by
  have e (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : wr t = wr x :=
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun _ h => (wrD h).differentiableAt.differentiableWithinAt)
      (fun _ h => (wrD h).deriv) ht hx
  exact tendsto_nhds_unique (tendsto_const_nhds.congr'
    ((show ∀ᶠ t in 𝓝[>] 0, t ∈ Ioo (0:ℝ) 1 from Ioo_mem_nhdsGT zero_lt_one).mono
      (fun t ht => (e t ht).symm))) wrLim
end
end Sun.Ell

/- 10. Pullbacks. In the coordinate with derivative Θ = C(t)t d/dt,
both h(p(t)) and M(t) F(s(t))² solve Θ³y + 4B Θy + 2(ΘB)y = 0.
The indicial equation at t = 0 determines the analytic solution. -/

namespace Sun.Pack
noncomputable section
open Filter Topology Set
variable {d x q h : ℝ} {f g : ℝ → ℝ}

lemma Rate.plus (a : Rate d x f q) (b : Rate d x g h) :
    Rate d x (fun t => f t + g t) (q+h) := by
  apply makeRate (a.diff.hasDerivAt.add b.diff.hasDerivAt)
  rw [mul_add,a.eq,b.eq]

lemma Rate.minus (a : Rate d x f q) (b : Rate d x g h) :
    Rate d x (fun t => f t - g t) (q-h) := by
  apply makeRate (a.diff.hasDerivAt.sub b.diff.hasDerivAt)
  rw [mul_sub,a.eq,b.eq]

lemma Rate.smul (a : Rate d x f q) (r : ℝ) :
    Rate d x (fun t => r * f t) (r*q) := by
  apply makeRate (a.diff.hasDerivAt.const_mul r)
  rw [mul_left_comm,a.eq]

lemma Rate.byDiv (a : Rate d x f q) (b : Rate d x g h) (e : g x ≠ 0) :
    Rate d x (fun t => f t / g t) ((q*g x-f x*h)/g x^2) := by
  apply makeRate (a.diff.hasDerivAt.div b.diff.hasDerivAt e)
  rw [← a.eq,← b.eq]
  ring

lemma Rate.chain (a : Rate d x f q) {z : ℝ} (b : HasDerivAt g z (f x)) :
    Rate d x (fun t => g (f t)) (q*z) := by
  apply makeRate (b.comp x a.diff.hasDerivAt)
  rw [← a.eq]; ring

structure Triple (d B T x : ℝ) (f g h : ℝ → ℝ) : Prop where
  fst : Rate d x f (g x)
  snd : Rate d x g (h x)
  trd : Rate d x h (-4*B*g x-2*T*f x)

lemma Triple.sub {B T : ℝ} {h i j k : ℝ → ℝ} (a : Triple d B T x f g h)
    (b : Triple d B T x i j k) : Triple d B T x (f-i) (g-j) (h-k) :=
  ⟨a.fst.minus b.fst, a.snd.minus b.snd, (a.trd.minus b.trd).adjust (by
    simp only [Pi.sub_apply]; ring)⟩
end
end Sun.Pack

namespace Sun.Pack
noncomputable section
open Filter Topology Set
variable {C B T f g h : ℝ → ℝ} {n : ℕ}

def nextLead (C : ℝ → ℝ) (n : ℕ) (u : ℝ → ℝ) := C * lead n u
lemma leadRate {u : ℝ → ℝ} (hc : AnalyticAt ℝ C 0) (hu : AnalyticAt ℝ u 0)
    (he : ∀ᶠ t in 𝓝[>] (0:ℝ), f t = t^n*u t)
    (hd : ∀ᶠ t in 𝓝[>] (0:ℝ), Rate (C t*t) t f (g t)) :
    AnalyticAt ℝ (nextLead C n u) 0 ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ), g t = t^n * nextLead C n u t := by
  refine ⟨hc.mul (anLead n hu),?_⟩
  have e : ∀ᶠ t in 𝓝 (0:ℝ), t ∈ Ioi (0:ℝ) → f t = t^n * u t :=
    eventually_nhdsWithin_iff.mp he
  have ha := thFactor (f:=fun t => t^n*u t) hu (Eventually.of_forall fun _ => rfl)
  filter_upwards [hd,self_mem_nhdsWithin,ha.filter_mono nhdsWithin_le_nhds,
    e.eventually_nhds.filter_mono nhdsWithin_le_nhds] with t h1 ht h2 h3
  have eq : f =ᶠ[𝓝 t] (fun t => t^n*u t) := by
    filter_upwards [h3,isOpen_Ioi.mem_nhds ht] with s hs h; exact hs h
  rw [← h1.eq,eq.deriv_eq,mul_assoc]
  unfold th at h2
  rw [h2]
  simp only [nextLead,Pi.mul_apply]
  ring

lemma tripleZero (hc : AnalyticAt ℝ C 0) (hc0 : C 0 = 1)
    (hb : ContinuousAt B 0) (hb0 : B 0 = 0) (ht : ContinuousAt T 0) (ht0 : T 0 = 0)
    (hf : AnalyticAt ℝ f 0) (hf0 : f 0 = 0)
    (hs : ∀ᶠ t in 𝓝[>] (0:ℝ), Triple (C t*t) (B t) (T t) t f g h) :
    ∀ᶠ t in 𝓝 (0:ℝ), f t = 0 := by
  by_contra hn
  obtain ⟨n,u,hu,hu0,he⟩ := hf.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hn
  simp only [sub_zero,smul_eq_mul] at he
  have hn0 : (n:ℝ) ≠ 0 := by
    have hn' : n ≠ 0 := by
      intro en
      have e := he.self_of_nhds
      simp [en,hf0,Ne.symm hu0] at e
    exact_mod_cast hn'
  have ⟨ha,ea⟩ := leadRate hc hu (he.filter_mono nhdsWithin_le_nhds)
    (hs.mono fun t ht => ht.fst)
  have ⟨hd,ed⟩ := leadRate hc ha ea (hs.mono fun t ht => ht.snd)
  have ⟨hk,ek⟩ := leadRate (g:=fun t => -4*B t*g t-2*T t*f t) hc hd ed
    (hs.mono fun t ht => ht.trd)
  let L := nextLead C n
  have H : ContinuousAt (fun t => -4*B t*L u t-2*T t*u t) 0 :=
    ((continuousAt_const.mul hb).mul ha.continuousAt).sub
      ((continuousAt_const.mul ht).mul hu.continuousAt)
  have eq : (fun t => -4*B t*L u t-2*T t*u t) =ᶠ[𝓝[>] 0] L (L (L u)) := by
    filter_upwards [ek,self_mem_nhdsWithin,ea,he.filter_mono nhdsWithin_le_nhds]
      with t e ht' e1 e0
    rw [e1,e0] at e
    apply mul_left_cancel₀ (pow_ne_zero n (ne_of_gt (show 0 < t from ht')))
    unfold L
    linear_combination e
  have hz := tendsto_nhds_unique ((H.tendsto.mono_left nhdsWithin_le_nhds).congr' eq)
    (hk.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  simp [hb0,ht0,L,nextLead,lead,th,hc0,hn0,hu0] at hz
end
end Sun.Pack

namespace Sun.Ell
noncomputable section
open Filter Topology Set Pack
variable {d x i b t : ℝ} {M s U B : ℝ → ℝ}

def lhs (M s : ℝ → ℝ) (x : ℝ) := M x * F (s x)^2
def mid (s : ℝ → ℝ) (x : ℝ) := F (s x)*E (s x)
def rhs (M s : ℝ → ℝ) (x : ℝ) := E (s x)^2 / M x

def g1 (M s U : ℝ → ℝ) (i x : ℝ) :=
  2 * (U x * lhs M s x + i * mid s x)
def g2 (M s U B : ℝ → ℝ) (i x : ℝ) :=
  2 * ((U x * U x - B x) * lhs M s x + 2*i*(U x*mid s x) + i^2 * rhs M s x)

lemma squareAlg {L N R : ℝ → ℝ} {w : ℝ}
    (hU : Rate d x U (-(U x)^2-B x-i*w)) (hB : Rate d x B t)
    (hL : Rate d x L (2*(U x*L x+i*N x))) (hN : Rate d x N (i*R x+w*L x))
    (hR : Rate d x R (-(2*U x)*R x+2*w*N x)) :
    Triple d (B x) t x L (fun p => 2*(U p*L p+i*N p))
      (fun p => 2*((U p*U p-B p)*L p+2*i*(U p*N p)+i^2*R p)) := by
  refine ⟨hL,?_,?_⟩
  · apply (((hU.mul hL).plus (hN.smul i)).smul 2).adjust
    ring
  · apply ((((((hU.mul hU).minus hB).mul hL).plus
      ((hU.mul hN).smul (2*i))).plus (hR.smul (i^2))).smul 2).adjust
    ring

lemma square (hm : M x ≠ 0) (hs : |s x| < 1)
    (hM : Rate d x M (2*U x*M x)) (hS : Rate d x s (i*q (s x)/M x))
    (hU : Rate d x U (-(U x)^2-B x-i*(i*q (s x)/(4*M x^2)))) (hB : Rate d x B t) :
    Triple d (B x) t x (lhs M s) (g1 M s U i) (g2 M s U B i) := by
  have hf : Rate d x (fun p => F (s p)) (i*E (s x)/M x) := by
    apply (hS.chain (anF hs).differentiableAt.hasDerivAt).adjust
    rw [← (pair hs).1]; ring
  have he : Rate d x (fun p => E (s p)) (i*q (s x)*F (s x)/(4*M x)) := by
    apply (hS.chain (anE hs).differentiableAt.hasDerivAt).adjust
    rw [(pair hs).2]; ring
  apply squareAlg (N:=mid s) (R:=rhs M s) hU hB
  · unfold lhs
    simp only [sq]
    apply (hM.mul (hf.mul hf)).adjust
    unfold mid
    field_simp; ring
  · apply (hf.mul he).adjust
    unfold lhs rhs
    field_simp
  · unfold rhs
    simp only [sq]
    apply ((he.mul he).byDiv hM hm).adjust
    unfold mid
    field_simp; ring
end
end Sun.Ell

namespace Sun.Ell
noncomputable section
open Pack

def poly (a b x : ℝ) := a*x+b*x*x
def dpoly (a b x : ℝ) := a*x+2*b*x*x

def Ode (a b r s : ℝ) (h : ℝ → ℝ) (p : ℝ) :=
  (1 + poly (2*a) b p) * th (th (th h)) p +
    3*poly a b p * th (th h) p +
    (dpoly a b p + 4*poly r s p) * th h p + 2*dpoly r s p*h p = 0

lemma odeA {h : ℝ → ℝ} {p : ℝ} (he : eqA h p) : Ode 6 (-64) 1 (-15) h p := by
  unfold Ode poly dpoly
  unfold eqA at he
  linear_combination he
lemma odeB {h : ℝ → ℝ} {p : ℝ} (he : eqB h p) : Ode (-10) 64 (-2) 16 h p := by
  unfold Ode poly dpoly
  unfold eqB at he
  linear_combination he

variable {p v h : ℝ → ℝ} {d x a b r s : ℝ}
lemma polyRate (hp : Rate d x p (v x*p x)) (a b : ℝ) :
    Rate d x (fun t => poly a b (p t)) (v x * dpoly a b (p x)) := by
  apply ((hp.smul a).plus ((hp.smul b).mul hp)).adjust
  unfold dpoly
  ring

def pg (v p h : ℝ → ℝ) (t : ℝ) := v t * th h (p t)
def ph (a b : ℝ) (v p h : ℝ → ℝ) (t : ℝ) :=
  poly a b (p t)*th h (p t)+v t*v t*th (th h) (p t)

lemma pull (hp : Rate d x p (v x*p x)) (hv : Rate d x v (poly a b (p x)))
    (hv2 : v x^2 = 1 + poly (2*a) b (p x)) (ha : AnalyticAt ℝ h (p x))
    (he : Ode a b r s h (p x)) :
    Triple d (poly r s (p x)) (v x*dpoly r s (p x)) x
      (h ∘ p) (pg v p h) (ph a b v p h) := by
  have e (f : ℝ → ℝ) (hf : AnalyticAt ℝ f (p x)) :
      Rate d x (fun t => f (p t)) (v x * th f (p x)) := by
    apply (hp.chain hf.differentiableAt.hasDerivAt).adjust
    unfold th
    ring
  have e1 := e _ (anTh ha)
  have e2 := e _ (anTh (anTh ha))
  refine ⟨e _ ha,?_,?_⟩
  · apply (hv.mul e1).adjust
    unfold ph
    ring
  · apply (((polyRate hp a b).mul e1).plus ((hv.mul hv).mul e2)).adjust
    unfold pg
    simp only [Function.comp_apply]
    unfold Ode at he
    linear_combination v x*he + v x*th (th (th h)) (p x)*hv2
end
end Sun.Ell

namespace Sun.Ell
noncomputable section
open Filter Topology Set Pack

structure Param (p C v : ℝ → ℝ) (a b t : ℝ) : Prop where
  analytic : AnalyticAt ℝ p t
  anC : AnalyticAt ℝ C t
  anV : AnalyticAt ℝ v t
  slope : Rate (C t*t) t p (v t*p t)
  rateV : Rate (C t*t) t v (poly a b (p t))
  sq : v t^2 = 1 + poly (2*a) b (p t)

structure Side (p C M s U : ℝ → ℝ) (r l i t : ℝ) : Prop where
  anM : AnalyticAt ℝ M t
  ans : AnalyticAt ℝ s t
  hm : 0 < M t
  hs : |s t| < 1
  hM : Rate (C t*t) t M (2*U t*M t)
  hS : Rate (C t*t) t s (i*q (s t)/M t)
  hU : Rate (C t*t) t U (-(U t)^2-poly r l (p t)-i*(i*q (s t)/(4*M t^2)))

def Evaluates (h p v M s U : ℝ → ℝ) (i t : ℝ) :=
  h (p t) = M t * F (s t)^2 ∧
  v t * th h (p t) = 2*(U t*h (p t) + i*(F (s t)*E (s t)))

lemma matchCurve {h p C v M s U : ℝ → ℝ} {a b r l i z R : ℝ}
    (hr : reg h R) (he : ∀ x ∈ Ioo 0 R, Ode a b r l h x)
    (hz : 0 < z) (hR : 0 < R) (hp : MapsTo p (Icc 0 z) (Icc 0 R))
    (hpos : ∀ t ∈ Ioo 0 z, 0 < p t)
    (hpath : ∀ t ∈ Icc 0 z, Param p C v a b t)
    (hside : ∀ t ∈ Icc 0 z, Side p C M s U r l i t)
    (hp0 : p 0 = 0) (hc0 : C 0 = 1) (hm0 : M 0 = 1) (hs0 : s 0 = 0)
    (x : ℝ) (hx : x ∈ Icc 0 z) : Evaluates h p v M s U i x := by
  have o : (0:ℝ) ∈ Icc 0 z := left_mem_Icc.mpr hz.le
  have ha : AnalyticOnNhd ℝ (h ∘ p) (Icc 0 z) :=
    fun t ht => (hr.2 _ (hp ht)).comp (hpath t ht).analytic
  have hb : AnalyticOnNhd ℝ (lhs M s) (Icc 0 z) :=
    fun t ht => (hside t ht).anM.mul (((anF (hside t ht).hs).comp (hside t ht).ans).pow 2)
  let B := fun t => poly r l (p t)
  let T := fun t => v t * dpoly r l (p t)
  have tr (t : ℝ) (ht : t ∈ Icc 0 z) := hpath t ht
  have tr' (t : ℝ) (ht : t ∈ Icc 0 z) :=
    square (hside t ht).hm.ne' (hside t ht).hs (hside t ht).hM (hside t ht).hS
      (B:=B) (hside t ht).hU (polyRate (tr t ht).slope r l)
  have ht0 := tr 0 o
  have pc := ht0.analytic.continuousAt
  have vc := ht0.anV.continuousAt
  have hB : ContinuousAt B 0 := by unfold B poly; fun_prop
  have hT : ContinuousAt T 0 := by unfold T dpoly; fun_prop
  have eq : h ∘ p =ᶠ[𝓝 0] lhs M s := by
    have hh : ∀ᶠ t in 𝓝[>] (0:ℝ), Triple (C t*t) (B t) (T t) t
        ((h ∘ p) - lhs M s) (pg v p h - g1 M s U i) (ph a b v p h - g2 M s U B i) := by
      have et := pc.eventually (gt_mem_nhds (show p 0 < R by rwa [hp0]))
      filter_upwards [Ioo_mem_nhdsGT hz,et.filter_mono nhdsWithin_le_nhds] with t ht ht'
      have m := Ioo_subset_Icc_self ht
      exact (pull (tr t m).slope (tr t m).rateV (tr t m).sq (hr.2 _ (hp m))
        (he _ ⟨hpos t ht,ht'⟩)).sub (tr' t m)
    have e := tripleZero ht0.anC hc0 hB (by simp [B,poly,hp0]) hT
      (by simp [T,dpoly,hp0]) ((ha 0 o).sub (hb 0 o))
      (by simp [lhs,hp0,hs0,hm0,hr.1]) hh
    exact e.mono fun t ht => sub_eq_zero.mp ht
  have eq' := ha.eqOn_of_preconnected_of_eventuallyEq hb isPreconnected_Icc o eq
  have hd := derivWithin_congr eq' (eq' hx)
  have ud := uniqueDiffOn_Icc hz x hx
  rw [(ha x hx).differentiableAt.derivWithin ud,
      (hb x hx).differentiableAt.derivWithin ud] at hd
  refine ⟨eq' hx,?_⟩
  have ed := ((tr x hx).slope.chain (hr.2 _ (hp hx)).differentiableAt.hasDerivAt).eq
  change C x * x * deriv (h ∘ p) x = _ at ed
  rw [hd,(tr' x hx).fst.eq] at ed
  change 2*(U x * lhs M s x + i*mid s x) = _ at ed
  rw [show h (p x) = lhs M s x from eq' hx]
  unfold th
  unfold mid at ed
  linear_combination -ed
end
end Sun.Ell

namespace Sun.Ell
noncomputable section
open Pack

def Mof (m : ℝ → ℝ) (x : ℝ) := Real.sqrt (m x)
def sof (m j : ℝ → ℝ) (x : ℝ) := (1-j x*Mof m x)/2

lemma qsof {m : ℝ → ℝ} (j : ℝ → ℝ) {t : ℝ} (h : 0 < m t) :
    q (sof m j t) = (1-j t^2*m t)/4 := by
  unfold q sof Mof
  linear_combination - (j t)^2/4 * Real.sq_sqrt h.le

lemma sideOf {p C m j U : ℝ → ℝ} {r l i t w : ℝ}
    (am : Lift m t) (aj : AnalyticAt ℝ j t) (hm : 0 < m t)
    (hw : (1-j t^2*m t)/4 = w) (hw0 : 0 < w ∨ (w = 0 ∧ j t = 1 ∧ m t = 1))
    (dm : Rate (C t*t) t m (4*U t*m t))
    (dj : Rate (C t*t) t j (-2*U t*j t - 2*i*w/m t))
    (du : Rate (C t*t) t U (-(U t)^2-poly r l (p t)-i*(i*w/(4*m t)))) :
    Side p C (Mof m) (sof m j) U r l i t := by
  have hM : 0 < Mof m t := Real.sqrt_pos.mpr hm
  have h2 : Mof m t ^2 = m t := Real.sq_sqrt hm.le
  have hq := (qsof j hm).trans hw
  have hS : |sof m j t| < 1 := by
    rcases hw0 with e|⟨_,a,b⟩
    · unfold q at hq
      rw [abs_lt]; constructor <;> nlinarith
    · simp [sof,Mof,a,b]
  have mrate : Rate (C t*t) t (Mof m) (2*U t*Mof m t) := by
    apply makeRate (dm.diff.hasDerivAt.sqrt hm.ne')
    change _ * (_ / (2 * Mof m t)) = _
    field_simp
    linear_combination dm.eq - 4*U t*h2
  have ma : AnalyticAt ℝ (Mof m) t := by
    exact (am.sqrt hm).an
  refine ⟨ma, ((analyticAt_const.sub (aj.mul ma)).div analyticAt_const (by norm_num)),
    hM,hS,mrate,?_,by rw [hq,h2]; exact du⟩
  have cn : Rate (C t*t) t (fun _ => 1) 0 := makeRate (hasDerivAt_const _ _) (by ring)
  rw [hq]
  have e := (cn.minus (dj.mul mrate)).smul (1/2)
  convert e using 1
  · ext x
    unfold sof
    ring
  · field_simp
    linear_combination -2*i*w*h2
end
end Sun.Ell

/- 11. Explicit rational functions for the two elliptic arguments of
each family. M = √m, s = (1 − jM)/2, and w = s(1−s). -/

namespace Sun.Pack
noncomputable section
lemma liftFrac (e f : E) {x : ℝ} (h : val x 0 f ≠ 0) : Lift (frac e f) x :=
  (liftVal e x).ratio (liftVal f x) h
lemma rateFrac (e f : E) {x d r : ℝ} (h : val x 0 f ≠ 0)
    (he : d * (jac x e f / val x 0 f ^ 2) = r) : Rate d x (frac e f) r :=
  ⟨(liftFrac e f h).an.differentiableAt,by rw [fracD h]; exact he⟩

@[simp] lemma dp4 (a : E) : dp (a^4) = dp a * a^3 + a * dp (a^3) := rfl
@[simp] lemma dp5 (a : E) : dp (a^5) = dp a * a^4 + a * dp (a^4) := rfl
@[simp] lemma vt9 (x y : ℝ) : val x y 9 = 9 := by change ((9:ℕ):ℝ) = _; norm_num
@[simp] lemma dpn9 : dp 9 = 0 := rfl
@[simp] lemma dpn10 : dp 10 = 0 := rfl
@[simp] lemma vt14 (x y : ℝ) : val x y 14 = 14 := by change ((14:ℕ):ℝ) = _; norm_num
@[simp] lemma dpn14 : dp 14 = 0 := rfl
@[simp] lemma dpn20 : dp 20 = 0 := rfl
@[simp] lemma dpn30 : dp 30 = 0 := rfl
@[simp] lemma vt36 (x y : ℝ) : val x y 36 = 36 := by change ((36:ℕ):ℝ) = _; norm_num
@[simp] lemma dpn36 : dp 36 = 0 := rfl
@[simp] lemma vt46 (x y : ℝ) : val x y 46 = 46 := by change ((46:ℕ):ℝ) = _; norm_num
@[simp] lemma dpn46 : dp 46 = 0 := rfl
@[simp] lemma vt72 (x y : ℝ) : val x y 72 = 72 := by change ((72:ℕ):ℝ) = _; norm_num
@[simp] lemma dpn72 : dp 72 = 0 := rfl
@[simp] lemma vt100 (x y : ℝ) : val x y 100 = 100 := by change ((100:ℕ):ℝ) = _; norm_num
@[simp] lemma dpn100 : dp 100 = 0 := rfl
@[simp] lemma vt216 (x y : ℝ) : val x y 216 = 216 := by change ((216:ℕ):ℝ) = _; norm_num
@[simp] lemma dpn216 : dp 216 = 0 := rfl
end
end Sun.Pack
namespace Sun.Ell
noncomputable section
open Pack Set Real
open Pack.E (p)

lemma discAux {D x y a b : ℝ} (hd : D ≠ 0)
    (h : y^2 = D^2 + (2*a*x*D + b*x*x)) :
    (y/D)^2 = 1 + poly (2*a) b (x/D) := by
  unfold poly
  field_simp
  linear_combination h

lemma qAux {D L R j m w : ℝ} (hd : D ≠ 0) (hl : L ≠ 0) (hr : R ≠ 0)
    (h : (D^2*L - j^2*m)*R = 4*w*(D^2*L)) :
    (1 - (j/D)^2*(m/L))/4 = w/R := by
  field_simp
  linear_combination h

def pA := frac (p*(1-4*p)*(1-5*p)) ((20*p^2-8*p+1)^2)
def cA := frac ((1-4*p)*(1-5*p)) ((20*p^2-8*p+1))
def vA := frac ((1-20*p^2)*(20*p^2-10*p+1)) ((20*p^2-8*p+1)^2)
def mA1 := frac ((20*p^2-8*p+1)^3) ((1-4*p))
def jA1 := frac (100*p^2-30*p+1) ((20*p^2-8*p+1))
def uA1 := frac (p*(5*p-1)*(100*p^2-46*p+5)) ((20*p^2-8*p+1)^2)
def wA1 := frac (16*p*(1-5*p)^5) ((1-4*p))
def mA5 := frac ((20*p^2-8*p+1)^3) ((1-4*p)^5)
def jA5 := frac (4*p^2-6*p+1) ((20*p^2-8*p+1))
def uA5 := frac (p*(5*p-1)*(20*p^2-14*p+1)) ((20*p^2-8*p+1)^2)
def wA5 := frac (16*p^5*(1-5*p)) ((1-4*p)^5)
set_option maxHeartbeats 1600000 in
lemma pathA (x : ℝ) (hx : x ∈ Icc 0 (7/100)) :
    Param pA cA vA 6 (-64) x := by
  obtain ⟨h0,h1⟩ := hx
  have hU : 0 < (1-4*x) := by linarith
  have hV : 0 < (1-5*x) := by linarith
  have hQ : 0 < 20*x^2-8*x+1 := by nlinarith
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · unfold pA; apply Lift.an; apply liftFrac; norm_num; positivity
  · unfold cA; apply Lift.an; apply liftFrac; norm_num; positivity
  · unfold vA; apply Lift.an; apply liftFrac; norm_num; positivity
  · unfold pA
    refine rateFrac _ _ ?_ ?_
    · norm_num; positivity
    norm_num [jac,frac,poly,cA,vA]
    field_simp [hU.ne',hQ.ne']
    ring
  · unfold vA
    refine rateFrac _ _ ?_ ?_
    · norm_num; positivity
    norm_num [jac,frac,poly,cA,pA]
    field_simp [hU.ne',hQ.ne']
    ring
  · unfold vA pA frac
    apply discAux
    · norm_num; positivity
    norm_num
    ring

set_option maxHeartbeats 4000000 in
lemma sideA1 (x : ℝ) (hx : x ∈ Icc 0 (7/100)) :
    Side pA cA (Mof mA1) (sof mA1 jA1) uA1 1 (-15) 1 x := by
  obtain ⟨h0,h1⟩ := hx
  have hU : 0 < (1-4*x) := by linarith
  have hV : 0 < (1-5*x) := by linarith
  have hQ : 0 < 20*x^2-8*x+1 := by nlinarith
  apply sideOf (w:=wA1 x)
  · unfold mA1; apply liftFrac; norm_num; positivity
  · unfold jA1; apply Lift.an; apply liftFrac; norm_num; positivity
  · norm_num [mA1,frac]; positivity
  · unfold jA1 mA1 wA1 frac
    apply qAux
    · norm_num; positivity
    · norm_num; positivity
    · norm_num; positivity
    norm_num
    ring
  · rcases h0.eq_or_lt with he|he
    · right
      subst x
      norm_num [mA1,jA1,wA1,frac]
    · left; norm_num [wA1,frac]; positivity
  · unfold mA1
    refine rateFrac _ _ ?_ ?_
    · norm_num; positivity
    norm_num [jac,frac,poly,cA,uA1]
    field_simp [hU.ne']
    ring
  · unfold jA1
    refine rateFrac _ _ ?_ ?_
    · norm_num; positivity
    norm_num [jac,frac,poly,mA1,cA,uA1,wA1]
    field_simp [hU.ne']
    ring
  · unfold uA1
    refine rateFrac _ _ ?_ ?_
    · norm_num; positivity
    norm_num [jac,frac,poly,cA,pA,mA1,wA1]
    field_simp [hU.ne']
    ring

set_option maxHeartbeats 4000000 in
lemma sideA5 (x : ℝ) (hx : x ∈ Icc 0 (7/100)) :
    Side pA cA (Mof mA5) (sof mA5 jA5) uA5 1 (-15) 5 x := by
  obtain ⟨h0,h1⟩ := hx
  have hU : 0 < (1-4*x) := by linarith
  have hV : 0 < (1-5*x) := by linarith
  have hQ : 0 < 20*x^2-8*x+1 := by nlinarith
  apply sideOf (w:=wA5 x)
  · unfold mA5; apply liftFrac; norm_num; positivity
  · unfold jA5; apply Lift.an; apply liftFrac; norm_num; positivity
  · norm_num [mA5,frac]; positivity
  · norm_num [mA5,jA5,wA5,frac]
    field_simp [hU.ne',hQ.ne']
    ring
  · rcases h0.eq_or_lt with he|he
    · right
      subst x
      norm_num [mA5,jA5,wA5,frac]
    · left; norm_num [wA5,frac]; positivity
  · unfold mA5
    refine rateFrac _ _ ?_ ?_
    · norm_num; positivity
    norm_num [jac,frac,poly,cA,uA5]
    field_simp [hU.ne',hQ.ne']
    ring
  · unfold jA5
    refine rateFrac _ _ ?_ ?_
    · norm_num; positivity
    norm_num [jac,frac,poly,mA5,cA,uA5,wA5]
    field_simp [hU.ne',hQ.ne']
    ring
  · unfold uA5
    refine rateFrac _ _ ?_ ?_
    · norm_num; positivity
    norm_num [jac,frac,poly,cA,pA,mA5,wA5]
    field_simp [hU.ne',hQ.ne']
    ring

def pB := frac (p*(1-9*p)) ((1-8*p))
def cB := frac ((1-9*p)) (1)
def vB := frac ((1-6*p)*(1-12*p)) ((1-8*p))
def mB1 := frac ((1-8*p)) (1)
def jB1 := frac (216*p^2-36*p+1) ((1-8*p))
def uB1 := frac (2*p*(9*p-1)) ((1-8*p))
def wB1 := frac (16*p*(1-9*p)^3) ((1-8*p))
def mB3 := frac (1) ((1-8*p))
def jB3 := frac (24*p^2-12*p+1) ((1-8*p))
def uB3 := frac (-2*p*(9*p-1)) ((1-8*p))
def wB3 := frac (16*p^3*(1-9*p)) ((1-8*p)^3)
set_option maxHeartbeats 1600000 in
lemma pathB (x : ℝ) (hx : x ∈ Icc 0 (1/24)) :
    Param pB cB vB (-10) 64 x := by
  obtain ⟨h0,h1⟩ := hx
  have hU : 0 < (1-8*x) := by linarith
  have hV : 0 < (1-9*x) := by linarith
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · unfold pB; apply Lift.an; apply liftFrac; norm_num; positivity
  · unfold cB; apply Lift.an; apply liftFrac; norm_num
  · unfold vB; apply Lift.an; apply liftFrac; norm_num; positivity
  · unfold pB
    refine rateFrac _ _ ?_ ?_
    · norm_num; positivity
    norm_num [jac,frac,poly,cB,vB]
    field_simp [hU.ne']
    ring
  · unfold vB
    refine rateFrac _ _ ?_ ?_
    · norm_num; positivity
    norm_num [jac,frac,poly,cB,pB]
    field_simp [hU.ne']
    ring
  · unfold vB pB frac
    apply discAux
    · norm_num; positivity
    norm_num
    ring

set_option maxHeartbeats 4000000 in
lemma sideB1 (x : ℝ) (hx : x ∈ Icc 0 (1/24)) :
    Side pB cB (Mof mB1) (sof mB1 jB1) uB1 (-2) 16 1 x := by
  obtain ⟨h0,h1⟩ := hx
  have hU : 0 < (1-8*x) := by linarith
  have hV : 0 < (1-9*x) := by linarith
  apply sideOf (w:=wB1 x)
  · unfold mB1; apply liftFrac; norm_num
  · unfold jB1; apply Lift.an; apply liftFrac; norm_num; positivity
  · norm_num [mB1,frac]; linarith
  · unfold jB1 mB1 wB1 frac
    apply qAux
    · norm_num; positivity
    · norm_num
    · norm_num; positivity
    norm_num
    ring
  · rcases h0.eq_or_lt with he|he
    · right
      subst x
      norm_num [mB1,jB1,wB1,frac]
    · left; norm_num [wB1,frac]; positivity
  · unfold mB1
    refine rateFrac _ _ ?_ ?_
    · norm_num
    rw [mul_assoc 4]
    unfold uB1 frac
    rw [show val x 0 (1-8*p) / val x 0 1 = val x 0 (1-8*p) by simp,
        div_mul_cancel₀ _ (show val x 0 (1-8*p) ≠ 0 by simpa using hU.ne')]
    norm_num [jac,frac,cB]
    ring
  · unfold jB1
    refine rateFrac _ _ ?_ ?_
    · norm_num; positivity
    norm_num [jac,frac,poly,mB1,cB,uB1,wB1]
    field_simp [hU.ne']
    ring
  · unfold uB1
    refine rateFrac _ _ ?_ ?_
    · norm_num; positivity
    norm_num [jac,frac,poly,cB,pB,mB1,wB1]
    field_simp [hU.ne']
    ring

set_option maxHeartbeats 4000000 in
lemma sideB3 (x : ℝ) (hx : x ∈ Icc 0 (1/24)) :
    Side pB cB (Mof mB3) (sof mB3 jB3) uB3 (-2) 16 3 x := by
  obtain ⟨h0,h1⟩ := hx
  have hU : 0 < (1-8*x) := by linarith
  have hV : 0 < (1-9*x) := by linarith
  apply sideOf (w:=wB3 x)
  · unfold mB3; apply liftFrac; norm_num; positivity
  · unfold jB3; apply Lift.an; apply liftFrac; norm_num; positivity
  · norm_num [mB3,frac]; linarith
  · unfold jB3 mB3 wB3 frac
    apply qAux
    · norm_num; positivity
    · norm_num; positivity
    · norm_num; positivity
    norm_num
    ring
  · rcases h0.eq_or_lt with he|he
    · right
      subst x
      norm_num [mB3,jB3,wB3,frac]
    · left; norm_num [wB3,frac]; positivity
  · unfold mB3
    refine rateFrac _ _ ?_ ?_
    · norm_num; positivity
    norm_num [jac,frac,poly,cB,uB3]
    field_simp [hU.ne']
    ring
  · unfold jB3
    refine rateFrac _ _ ?_ ?_
    · norm_num; positivity
    norm_num [jac,frac,poly,mB3,cB,uB3,wB3]
    field_simp [hU.ne']
    ring
  · unfold uB3
    refine rateFrac _ _ ?_ ?_
    · norm_num; positivity
    norm_num [jac,frac,poly,cB,pB,mB3,wB3]
    field_simp [hU.ne']
    ring

end
end Sun.Ell

namespace Sun.Ell
noncomputable section
open Set Real Pack
lemma below {p C v : ℝ → ℝ} {z R a b : ℝ} (hz : 0 < z) (hs : p z ≤ R)
    (h : ∀ t ∈ Icc 0 z, Param p C v a b t)
    (he : ∀ t ∈ Ioo 0 z, 0 < C t ∧ 0 < v t ∧ 0 < p t)
    (hp : p 0 = 0) : MapsTo p (Icc 0 z) (Icc 0 R) := by
  have hm : MonotoneOn p (Icc 0 z) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun t ht =>
      (h t ht).analytic.continuousAt.continuousWithinAt)
    · exact fun t ht => (h t (interior_subset ht)).slope.diff.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      obtain ⟨c,w,u⟩ := he t ht
      apply nonneg_of_mul_nonneg_left _ (mul_pos c ht.1)
      rw [show deriv p t * (C t*t) = C t*t*deriv p t by ring,
        (h t (Ioo_subset_Icc_self ht)).slope.eq]
      exact (mul_pos w u).le
  intro t ht
  exact ⟨hp ▸ hm (left_mem_Icc.mpr hz.le) ht ht.1,
    (hm ht (right_mem_Icc.mpr hz.le) ht.2).trans hs⟩

lemma posA (x : ℝ) (hx : x ∈ Ioo 0 (7/100)) : 0 < cA x ∧ 0 < vA x ∧ 0 < pA x := by
  obtain ⟨h0,h1⟩ := hx
  have hU : 0 < 1-4*x := by linarith
  have hV : 0 < 1-5*x := by linarith
  have hQ : 0 < 20*x^2-8*x+1 := by nlinarith
  have hW : 0 < 1-20*x^2 := by nlinarith
  have hY : 0 < 20*x^2-10*x+1 := by nlinarith
  norm_num [pA,cA,vA,frac]
  exact ⟨by positivity,by positivity,by positivity⟩

lemma posB (x : ℝ) (hx : x ∈ Ioo 0 (1/24)) : 0 < cB x ∧ 0 < vB x ∧ 0 < pB x := by
  obtain ⟨h0,h1⟩ := hx
  have hU : 0 < 1-8*x := by linarith
  have hV : 0 < 1-9*x := by linarith
  have hW : 0 < 1-6*x := by linarith
  have hY : 0 < 1-12*x := by linarith
  norm_num [pB,cB,vB,frac]
  exact ⟨by linarith,by positivity,by positivity⟩

lemma evalA {h : ℝ → ℝ} (hr : reg h (1/9))
    (he : ∀ p ∈ Ioo 0 (1/9), eqA h p) {z : ℝ} (hz : z ∈ Ioc 0 (7/100)) (hs : pA z ≤ (1/9)) :
    Evaluates h pA vA (Mof mA1) (sof mA1 jA1) uA1 1 z ∧
    Evaluates h pA vA (Mof mA5) (sof mA5 jA5) uA5 5 z := by
  have hpath := fun t (ht : t ∈ Icc 0 z) => pathA t ⟨ht.1,ht.2.trans hz.2⟩
  have hpos := fun t (ht : t ∈ Ioo 0 z) => posA t ⟨ht.1,ht.2.trans_le hz.2⟩
  have p0 : pA 0 = 0 := by norm_num [pA,frac]
  have mp := below hz.1 hs hpath hpos p0
  have hC : cA 0 = 1 := by norm_num [cA,frac]
  constructor
  · exact matchCurve hr (fun _ hp => odeA (he _ hp)) hz.1 (by norm_num) mp
      (fun t ht => (hpos t ht).2.2) hpath
      (fun t ht => sideA1 t ⟨ht.1,ht.2.trans hz.2⟩) p0 hC
      (by norm_num [Mof,mA1,frac]) (by norm_num [sof,Mof,mA1,jA1,frac])
      z (right_mem_Icc.mpr hz.1.le)
  · exact matchCurve hr (fun _ hp => odeA (he _ hp)) hz.1 (by norm_num) mp
      (fun t ht => (hpos t ht).2.2) hpath
      (fun t ht => sideA5 t ⟨ht.1,ht.2.trans hz.2⟩) p0 hC
      (by norm_num [Mof,mA5,frac]) (by norm_num [sof,Mof,mA5,jA5,frac])
      z (right_mem_Icc.mpr hz.1.le)

lemma evalB {h : ℝ → ℝ} (hr : reg h ((2-√3)/8))
    (he : ∀ p ∈ Ioo 0 ((2-√3)/8), eqB h p) {z : ℝ} (hz : z ∈ Ioc 0 (1/24)) (hs : pB z ≤ ((2-√3)/8)) :
    Evaluates h pB vB (Mof mB1) (sof mB1 jB1) uB1 1 z ∧
    Evaluates h pB vB (Mof mB3) (sof mB3 jB3) uB3 3 z := by
  have hpath := fun t (ht : t ∈ Icc 0 z) => pathB t ⟨ht.1,ht.2.trans hz.2⟩
  have hpos := fun t (ht : t ∈ Ioo 0 z) => posB t ⟨ht.1,ht.2.trans_le hz.2⟩
  have p0 : pB 0 = 0 := by norm_num [pB,frac]
  have mp := below hz.1 hs hpath hpos p0
  have hC : cB 0 = 1 := by norm_num [cB,frac]
  constructor
  · exact matchCurve hr (fun _ hp => odeB (he _ hp)) hz.1 (by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]) mp
      (fun t ht => (hpos t ht).2.2) hpath
      (fun t ht => sideB1 t ⟨ht.1,ht.2.trans hz.2⟩) p0 hC
      (by norm_num [Mof,mB1,frac]) (by norm_num [sof,Mof,mB1,jB1,frac])
      z (right_mem_Icc.mpr hz.1.le)
  · exact matchCurve hr (fun _ hp => odeB (he _ hp)) hz.1 (by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]) mp
      (fun t ht => (hpos t ht).2.2) hpath
      (fun t ht => sideB3 t ⟨ht.1,ht.2.trans hz.2⟩) p0 hC
      (by norm_num [Mof,mB3,frac]) (by norm_num [sof,Mof,mB3,jB3,frac])
      z (right_mem_Icc.mpr hz.1.le)
end
end Sun.Ell

/- 12. Special points. The last two use complementary arguments and a common transformed argument. -/

namespace Sun.Ell
noncomputable section
open Real Set Pack

lemma fracEq {e f : Pack.E} {t y : ℝ} (hf : 0 < val t 0 f)
    (he : val t 0 e = y*val t 0 f) : frac e f t = y := (div_eq_iff hf.ne').mpr he

def tA : ℝ := (3-√5)/20
lemma tAmem : tA ∈ Ioc 0 (7/100) := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have hh := Real.sqrt_nonneg 5
  unfold tA
  constructor <;> nlinarith

set_option maxHeartbeats 1800000 in
lemma ptA :
    pA tA = 1/20 ∧
    vA tA = 6/5 ∧
    uA1 tA = -1/5 ∧
    jA1 tA = 0 := by
  have h := tAmem
  have U : 0 < 1-4*tA := by linarith [h.2]
  have Q : 0 < 20*tA^2-8*tA+1 := by nlinarith [h.2]
  have h2 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have h3 : (√5)^3 = 5*√5 := by rw [pow_succ,h2]
  have h4 : (√5)^4 = 25 := by rw [pow_succ,h3]; linear_combination 5*h2
  have h5 : (√5)^5 = 25*√5 := by rw [pow_succ,h4]
  have h6 : (√5)^6 = 125 := by rw [pow_succ,h5]; linear_combination 25*h2
  refine ⟨?_ ,?_ ,?_ ,?_ ⟩
  · unfold pA
    apply fracEq
    · norm_num; positivity
    norm_num [tA]
    ring_nf
    simp only [*]
    ring
  · unfold vA
    apply fracEq
    · norm_num; positivity
    norm_num [tA]
    ring_nf
    simp only [*]
    ring
  · unfold uA1
    apply fracEq
    · norm_num; positivity
    norm_num [tA]
    ring_nf
    simp only [*]
    ring
  · unfold jA1
    apply fracEq
    · norm_num; positivity
    norm_num [tA]
    ring_nf
    simp only [*]
    ring
def tB : ℝ := (3-√3)/36
lemma tBmem : tB ∈ Ioc 0 (1/24) := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have hh := Real.sqrt_nonneg 3
  unfold tB
  constructor <;> nlinarith

set_option maxHeartbeats 1800000 in
lemma ptB :
    pB tB = (2-√3)/8 ∧
    vB tB = 3/2-√3/2 ∧
    uB1 tB = -1/2+√3/4 ∧
    jB1 tB = 0 := by
  have h := tBmem
  have U : 0 < 1-8*tB := by linarith [h.2]
  have h2 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have h3 : (√3)^3 = 3*√3 := by rw [pow_succ,h2]
  have h4 : (√3)^4 = 9 := by rw [pow_succ,h3]; linear_combination 3*h2
  have h5 : (√3)^5 = 9*√3 := by rw [pow_succ,h4]
  have h6 : (√3)^6 = 27 := by rw [pow_succ,h5]; linear_combination 9*h2
  refine ⟨?_ ,?_ ,?_ ,?_ ⟩
  · unfold pB
    apply fracEq
    · norm_num; linarith
    norm_num [tB]
    ring_nf
    simp only [*]
    ring
  · unfold vB
    apply fracEq
    · norm_num; linarith
    norm_num [tB]
    ring_nf
    simp only [*]
    ring
  · unfold uB1
    apply fracEq
    · norm_num; linarith
    norm_num [tB]
    ring_nf
    simp only [*]
    ring
  · unfold jB1
    apply fracEq
    · norm_num; linarith
    norm_num [tB]
    ring_nf
    simp only [*]
    ring
def tD : ℝ := (5-√5)/40
lemma tDmem : tD ∈ Ioc 0 (7/100) := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have hh := Real.sqrt_nonneg 5
  unfold tD
  constructor <;> nlinarith

set_option maxHeartbeats 1800000 in
lemma ptD :
    pA tD = 1/9 ∧
    vA tD = 5*√5/9 ∧
    uA1 tD = -√5/12-1/6 ∧
    jA1 tD = -10/3+√5 ∧
    uA5 tD = 1/6-√5/12 ∧
    jA5 tD = √5/5+2/3 ∧
    mA1 tD = 27*√5/640+81/640 ∧
    mA5 tD = 405/128-135*√5/128 := by
  have h := tDmem
  have U : 0 < 1-4*tD := by linarith [h.2]
  have Q : 0 < 20*tD^2-8*tD+1 := by nlinarith [h.2]
  have h2 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have h3 : (√5)^3 = 5*√5 := by rw [pow_succ,h2]
  have h4 : (√5)^4 = 25 := by rw [pow_succ,h3]; linear_combination 5*h2
  have h5 : (√5)^5 = 25*√5 := by rw [pow_succ,h4]
  have h6 : (√5)^6 = 125 := by rw [pow_succ,h5]; linear_combination 25*h2
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · unfold pA
    apply fracEq
    · norm_num; positivity
    norm_num [tD]
    ring_nf
    simp only [*]
    ring
  · unfold vA
    apply fracEq
    · norm_num; positivity
    norm_num [tD]
    ring_nf
    simp only [*]
    ring
  · unfold uA1
    apply fracEq
    · norm_num; positivity
    norm_num [tD]
    ring_nf
    simp only [*]
    ring
  · unfold jA1
    apply fracEq
    · norm_num; positivity
    norm_num [tD]
    ring_nf
    simp only [*]
    ring
  · unfold uA5
    apply fracEq
    · norm_num; positivity
    norm_num [tD]
    ring_nf
    simp only [*]
    ring
  · unfold jA5
    apply fracEq
    · norm_num; positivity
    norm_num [tD]
    ring_nf
    simp only [*]
    ring
  · unfold mA1
    apply fracEq
    · norm_num; linarith
    norm_num [tD]
    ring_nf
    simp only [*]
    ring
  · unfold mA5
    apply fracEq
    · norm_num; positivity
    norm_num [tD]
    ring_nf
    simp only [*]
    ring
def tL : ℝ := (3-√5)/48
lemma tLmem : tL ∈ Ioc 0 (1/24) := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have hh := Real.sqrt_nonneg 5
  unfold tL
  constructor <;> nlinarith

set_option maxHeartbeats 1800000 in
lemma ptL :
    pB tL = 1/64 ∧
    vB tL = 3*√5/8 ∧
    uB1 tL = -1/32 ∧
    jB1 tL = -9/8+3*√5/4 ∧
    uB3 tL = 1/32 ∧
    jB3 tL = 3/8+√5/4 ∧
    mB1 tL = √5/6+1/2 ∧
    mB3 tL = 9/2-3*√5/2 := by
  have h := tLmem
  have U : 0 < 1-8*tL := by linarith [h.2]
  have h2 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have h3 : (√5)^3 = 5*√5 := by rw [pow_succ,h2]
  have h4 : (√5)^4 = 25 := by rw [pow_succ,h3]; linear_combination 5*h2
  have h5 : (√5)^5 = 25*√5 := by rw [pow_succ,h4]
  have h6 : (√5)^6 = 125 := by rw [pow_succ,h5]; linear_combination 25*h2
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · unfold pB
    apply fracEq
    · norm_num; linarith
    norm_num [tL]
    ring_nf
    simp only [*]
    ring
  · unfold vB
    apply fracEq
    · norm_num; linarith
    norm_num [tL]
    ring_nf
    simp only [*]
    ring
  · unfold uB1
    apply fracEq
    · norm_num; linarith
    norm_num [tL]
    ring_nf
    simp only [*]
    ring
  · unfold jB1
    apply fracEq
    · norm_num; linarith
    norm_num [tL]
    ring_nf
    simp only [*]
    ring
  · unfold uB3
    apply fracEq
    · norm_num; linarith
    norm_num [tL]
    ring_nf
    simp only [*]
    ring
  · unfold jB3
    apply fracEq
    · norm_num; linarith
    norm_num [tL]
    ring_nf
    simp only [*]
    ring
  · unfold mB1
    apply fracEq
    · norm_num
    norm_num [tL]
    ring_nf
  · unfold mB3
    apply fracEq
    · norm_num; linarith
    norm_num [tL]
    ring_nf
    simp only [*]
    ring
end
end Sun.Ell

namespace Sun.Ell
noncomputable section
open Set Real
lemma Fpos {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : 0 < F x := by
  have h : |x| < 1 := by rw [abs_of_pos hx.1]; exact hx.2
  have he := (serSum aBound h).le_tsum 0 (fun n _ => mul_nonneg (apos n).le (pow_nonneg hx.1.le n))
  exact (mul_pos (apos 0) (pow_pos hx.1 _)).trans_le he

lemma half {h p v m j u : ℝ → ℝ} {t : ℝ}
    (he : Evaluates h p v (Mof m) (sof m j) u 1 t) (hj : j t = 0) :
    v t * th h (p t) - 2*u t*h (p t) = 1/π := by
  have e := he.2
  have w := wronskian (x:=1/2) (by norm_num)
  rw [show 1-(1/2:ℝ) = 1/2 by norm_num] at w
  rw [show sof m j t = 1/2 by simp [sof,hj]] at e
  linear_combination e + w

lemma cmFirst {h : ℝ → ℝ} (hr : reg h (1/9))
    (he : ∀ p ∈ Ioo 0 (1/9), eqA h p) :
    th h (1/20) + h (1/20)/3 = 5/(6*π) := by
  obtain ⟨hp,hv,hu,hj⟩ := ptA
  have e := half (evalA hr he tAmem (by rw [hp]; norm_num)).1 hj
  rw [hp,hv,hu] at e
  linear_combination 5/6*e

lemma cmThird {h : ℝ → ℝ} (hr : reg h ((2-√3)/8))
    (he : ∀ p ∈ Ioo 0 ((2-√3)/8), eqB h p) :
    th h ((2-√3)/8) + (3-√3)/6*h ((2-√3)/8) = (3+√3)/(3*π) := by
  obtain ⟨hp,hv,hu,hj⟩ := ptB
  have e := half (evalB hr he tBmem hp.le).1 hj
  rw [hp,hv,hu] at e
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  linear_combination (3+√3)/3*e +
    (th h ((2-√3)/8)/6 + h ((2-√3)/8)/6) * hs

lemma mRatio {m n : ℝ → ℝ} {x y r : ℝ}
    (h : n y = r^2*m x) (hr : 0 < r) : Mof n y = r*Mof m x := by
  unfold Mof
  rw [h,Real.sqrt_mul (sq_nonneg r),Real.sqrt_sq hr.le]

lemma crossData :
    Mof mB1 tL = (8*√5/9)*Mof mA1 tD ∧
    Mof mB3 tL = (8*√5/15)*Mof mA5 tD ∧
    sof mB1 jB1 tL = 1 - sof mA1 jA1 tD ∧
    sof mB3 jB3 tL = sof mA5 jA5 tD := by
  obtain ⟨_,_,_,h1,_,h2,h3,h4⟩ := ptD
  obtain ⟨_,_,_,k1,_,k2,k3,k4⟩ := ptL
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have e1 : Mof mB1 tL = (8*√5/9)*Mof mA1 tD := by
    refine mRatio ?_ (by positivity)
    rw [k3,h3,div_pow,mul_pow,hs]; ring
  have e2 : Mof mB3 tL = (8*√5/15)*Mof mA5 tD := by
    refine mRatio ?_ (by positivity)
    rw [k4,h4,div_pow,mul_pow,hs]; ring
  refine ⟨e1,e2,?_,?_⟩
  · unfold sof
    rw [e1,h1,k1]
    linear_combination -Mof mA1 tD/3*hs
  · unfold sof
    rw [e2,h2,k2]
    linear_combination -Mof mA5 tD/15*hs
end
end Sun.Ell

namespace Sun.Ell
noncomputable section
open Real Set

lemma crossAlg {X Y a b f g e d k : ℝ}
    (ratio : g = √3*√5/5 * f)
    (w : e*g+f*d = 1/π)
    (ma : (5*√5/9)*Y = 2*((-√5/12-1/6)*X+1*(f*e)))
    (na : (5*√5/9)*Y = 2*((1/6-√5/12)*X+5*k))
    (mb : b = 2*((-1/32)*a+1*(g*d)))
    (nb : b = 2*((1/32)*a+3*k))
    (ab : a = 8*√5/15*X) :
    Y+2*X/5 = 3*√3/(5*π) := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have ht := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have hq : (√3*√5/5)^2 = 3/5 := by rw [div_pow,mul_pow,hs,ht]; norm_num
  have w' : 3/5*(f*e)+g*d = √3*√5/5*(1/π) := by
    rw [ratio] at w ⊢
    linear_combination √3*√5/5*w - f*e*hq
  have eq : √5/3*Y + 2*√5/15*X = √3*√5/5*(1/π) := by
    linear_combination w' + 3/10*ma + 3/10*na + 1/2*mb - 1/2*nb - 1/16*ab
  apply mul_left_cancel₀ (by positivity : √5/3 ≠ 0)
  linear_combination eq

lemma cmCross {h g : ℝ → ℝ} (hr : reg h (1/9))
    (he : ∀ p ∈ Ioo 0 (1/9), eqA h p)
    (gr : reg g ((2-√3)/8)) (ge : ∀ p ∈ Ioo 0 ((2-√3)/8), eqB g p) :
    th h (1/9) + 2*h (1/9)/5 = 3*√3/(5*π) := by
  obtain ⟨pa,va,ua,_,ua',_⟩ := ptD
  obtain ⟨pb,vb,ub,_,ub',_⟩ := ptL
  obtain ⟨m,n,e1,e2⟩ := crossData
  have ha := evalA hr he tDmem pa.le
  have hb := evalB gr ge tLmem (by
    rw [pb]; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)])
  simp only [Evaluates,pa,va,ua,ua'] at ha
  simp only [Evaluates,pb,vb,ub,ub',e1,e2,m,n] at hb
  have a := (sideA1 tD ⟨tDmem.1.le,tDmem.2⟩)
  have b := (sideB1 tL ⟨tLmem.1.le,tLmem.2⟩)
  have hI : sof mA1 jA1 tD ∈ Ioo (0:ℝ) 1 := by
    have h1 := (abs_lt.mp a.hs).2
    have h2 := (abs_lt.mp b.hs).2
    rw [e1] at h2
    exact ⟨by linarith,h1⟩
  have hJ : 1-sof mA1 jA1 tD ∈ Ioo (0:ℝ) 1 := by
    constructor <;> linarith [hI.1,hI.2]
  have ab : g (1/64) = 8*√5/15*h (1/9) := by
    rw [hb.2.1,ha.2.1]; ring
  have ratio : F (1-sof mA1 jA1 tD) = √3*√5/5 * F (sof mA1 jA1 tD) := by
    have hx := Fpos hI
    have hy := Fpos hJ
    have hq : (√3*√5/5)^2 = 3/5 := by
      rw [div_pow,mul_pow,Real.sq_sqrt (by norm_num),Real.sq_sqrt (by norm_num)]
      norm_num
    apply (sq_eq_sq₀ hy.le (by positivity)).mp
    rw [mul_pow,hq]
    apply mul_left_cancel₀ (mul_ne_zero (by positivity : 8*√5/9 ≠ 0) a.hm.ne')
    rw [← hb.1.1,ab,ha.1.1]
    ring
  exact crossAlg ratio (wronskian hI) ha.1.2 ha.2.2 hb.1.2 hb.2.2 ab
end
end Sun.Ell

/- 13. The original coefficients and signed geometric factors. -/

namespace Sun.Pack
noncomputable section
open OMA.S_arxiv_2603_29973

lemma coeffCast (k : ℕ) (b c : ℤ) :
    (trinomial k b c : ℝ) = T (b:ℝ) (c:ℝ) k := by
  let g := Int.castRingHom ℝ
  change g (trinomial k b c) = _
  unfold trinomial T quad
  rw [← Polynomial.coeff_map]
  simp [g]

lemma termId {c d e f : ℤ} {s l x y z zz : ℝ} (a b : ℤ) (k : ℕ)
    (hc : (c:ℝ) = s*x) (hd : (d:ℝ) = s^2*(x^2-1)/4)
    (hy : y ≠ 0) (he : (e:ℝ)^2 = l*y^2) (hf : (f:ℝ) = ((e:ℝ)^2-l)/4)
    (hz : z = s*l/zz) :
    term a b c d e f zz k = ((a:ℝ)*k+b) * base k x y z := by
  have h1 : (trinomial k c d:ℝ) = s^k*P k x := by
    rw [coeffCast,hc,hd]; exact (Tscale _ _ _).1
  have h2 : (trinomial (2*k) e f:ℝ) = l^k*P (2*k) y := by
    let r := (e:ℝ)/y
    have hr : r^2 = l := by
      unfold r; rw [div_pow,he,mul_div_cancel_right₀ _ (pow_ne_zero _ hy)]
    have he' : (e:ℝ) = r*y := (div_mul_cancel₀ _ hy).symm
    have hf' : (f:ℝ) = r^2*(y^2-1)/4 := by rw [hf,he,hr]; ring
    rw [coeffCast,hf',he',(Tscale _ _ _).1,pow_mul,hr]
  unfold term base
  rw [h1,h2,hz,div_pow,mul_pow]
  unfold Nat.centralBinom
  ring

lemma seriesId {t : Curve} {V : E} {p : ℝ} {c d e f : ℤ} {s l zz : ℝ} (a b : ℤ)
    (h : Inside t V p) (hc : (c:ℝ) = s*xu t p) (hd : (d:ℝ) = s^2*((xu t p)^2-1)/4)
    (he : (e:ℝ)^2 = l*(yv t p)^2) (hf : (f:ℝ) = ((e:ℝ)^2-l)/4)
    (hz : zf t p = s*l/zz) :
    HasSum (term a b c d e f zz)
      (wf t V p * ((a:ℝ)*sums t V 1 p + (b:ℝ)*sums t V 0 p)) := by
  have h0 := h.reg
  have hs := baseSum h0.hu h0.hv h0.hz
  have ht := ((hs 1).hasSum.mul_left (a:ℝ)).add ((hs 0).hasSum.mul_left (b:ℝ))
  convert! ht using 1
  · ext k
    rw [termId a b k hc hd (show yv t p ≠ 0 from (Real.sqrt_pos.mpr h.sy).ne') he hf hz]
    simp only [series,pow_zero,pow_one,one_mul]
    ring
  · unfold sums normSum
    have hw := h0.w0
    field_simp
end
end Sun.Pack

namespace Sun.Pack
noncomputable section
open Set Real OMA.S_arxiv_2603_29973
lemma satExpand {t : Curve} {V : E} {p : ℝ} (h : satellite t V p = 0) :
    val p 0 t.c0 * sums t V 0 p + val p 0 t.c1 * th (sums t V 0) p -
      val p 0 t.c2 * sums t V 1 p = 0 := h

lemma x2 (hs : satellite curveA VA (1/9) = 0)
    (he : th (sums curveA VA 0) (1/9) + 2*sums curveA VA 0 (1/9)/5 = 3*√3/(5*π)) :
    HasSum (term 585 136 8 (-9) 7 (-9) (-((85:ℝ)^2))) (85*√255/(6*π)) := by
  have h := insideA (x:=1/9) (by norm_num)
  have H : HasSum (term 585 136 8 (-9) 7 (-9) (-((85:ℝ)^2)))
      (wf curveA VA (1/9) * ((585:ℤ)*sums curveA VA 1 (1/9)+(136:ℤ)*sums curveA VA 0 (1/9))) := by
    apply seriesId _ _ (s:=10) (l:=85) h
    all_goals try rw [h.v2]
    all_goals norm_num [xu,zf,frac,curveA]
  have hw : wf curveA VA (1/9) = √85/9 := by
    refine (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp ?_
    rw [Real.sq_sqrt h.sw.le,div_pow,sq_sqrt (by norm_num)]
    norm_num [frac,curveA,VA]
  have e : √255 = √85*√3 := by rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 85)]; norm_num
  have hs' := satExpand hs
  generalize sums curveA VA 0 = f at hs' he H
  generalize sums curveA VA 1 = g at hs' H
  norm_num [curveA] at hs'
  rw [hw] at H
  push_cast at H
  convert H using 1
  rw [e]
  linear_combination (9*√85/2)*hs' - (425*√85/18)*he

lemma x3 (hs : satellite curveA VA (1/20) = 0)
    (he : th (sums curveA VA 0) (1/20) + sums curveA VA 0 (1/20)/3 = 5/(6*π)) :
    HasSum (term 16 3 19 (-20) 9 (-5) (-((202:ℝ)^2))) (43*√101/(75*π)) := by
  have h := insideA (x:=1/20) (by norm_num)
  have H : HasSum (term 16 3 19 (-20) 9 (-5) (-((202:ℝ)^2)))
      (wf curveA VA (1/20) * ((16:ℤ)*sums curveA VA 1 (1/20)+(3:ℤ)*sums curveA VA 0 (1/20))) := by
    apply seriesId _ _ (s:=21) (l:=101) h
    all_goals try rw [h.v2]
    all_goals norm_num [xu,zf,frac,curveA]
  have hw : wf curveA VA (1/20) = √101/10 := by
    refine (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp ?_
    rw [Real.sq_sqrt h.sw.le,div_pow,sq_sqrt (by norm_num)]
    norm_num [frac,curveA,VA]
  have hs' := satExpand hs
  generalize sums curveA VA 0 = f at hs' he H
  generalize sums curveA VA 1 = g at hs' H
  norm_num [curveA] at hs'
  rw [hw] at H
  push_cast at H
  convert H using 1
  linear_combination (2*√101/15)*hs' - (86*√101/125)*he
end
end Sun.Pack

namespace Sun.Pack
noncomputable section
open Set Real OMA.S_arxiv_2603_29973

lemma lastRad {w : ℝ} (hw : 0 < w) (e : w^2 = 19*(2*√3-3)/12) :
    w*((5+4*√3)*((3+√3)/(3*π))) = √(38*(120+73*√3))/(6*π) := by
  have h : 2*w*(5+4*√3)*(3+√3) = √(38*(120+73*√3)) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [Real.sq_sqrt (by positivity),mul_pow,mul_pow,mul_pow,e]
    have h2 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
    have h3 : (√3)^3 = 3*√3 := by rw [pow_succ,h2]
    have h4 : (√3)^4 = 9 := by rw [pow_succ,h3]; linear_combination 3*h2
    have h5 : (√3)^5 = 9*√3 := by rw [pow_succ,h4]
    ring_nf
    simp only [h2,h3,h4,h5]; ring
  rw [← h]; ring

lemma lastCalc {X Y Z : ℝ}
    (hs : (41/8-25*√3/8)*X + (9/4-√3/2)*Y - (-18+12*√3)*Z = 0)
    (he : Y + (3-√3)/6*X = (3+√3)/(3*π)) :
    24*Z + 5*X = (5+4*√3)*((3+√3)/(3*π)) := by
  have h2 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have e1 : (4+8*√3/3)*(-18+12*√3) = 24 := by linear_combination 32*h2
  have e2 : (4+8*√3/3)*(9/4-√3/2) = 5+4*√3 := by linear_combination -4/3*h2
  have e3 : (4+8*√3/3)*(41/8-25*√3/8)+5 = (5+4*√3)*((3-√3)/6) := by
    linear_combination -23/3*h2
  linear_combination -(4+8*√3/3)*hs + (5+4*√3)*he - Z*e1 + Y*e2 + X*e3

lemma x1 (hs : satellite curveB VB stopB = 0) (he : th (sums curveB VB 0) stopB +
    (3-√3)/6*sums curveB VB 0 stopB = (3+√3)/(3*π)) :
    HasSum (term 24 5 1 (-12) 8 (-3) ((76:ℝ)^2)) (√(38*(120+73*√3))/(6*π)) := by
  have h := insideB (x:=stopB) (right_mem_Icc.mpr stopBmem.1.le)
  have hl := h.l
  have h2 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have h3 : (√3)^3 = 3*√3 := by rw [pow_succ,h2]
  norm_num [curveB] at hl
  have hu : xu curveB stopB = -1/7 := by
    norm_num [xu,frac,curveB]
    field_simp
    unfold stopB
    ring_nf
    simp only [h2]; ring
  have H : HasSum (term 24 5 1 (-12) 8 (-3) ((76:ℝ)^2))
      (wf curveB VB stopB * ((24:ℤ)*sums curveB VB 1 stopB+(5:ℤ)*sums curveB VB 0 stopB)) := by
    apply seriesId _ _ (s:=-7) (l:=76) h
    · rw [hu]; norm_num
    · rw [hu]; norm_num
    · rw [h.v2]
      unfold frac
      rw [← mul_div_assoc,eq_div_iff h.q.ne']
      norm_num [curveB,stopB]
      ring_nf
      simp only [h2,h3]
      ring
    · norm_num
    · unfold zf frac
      rw [div_eq_iff h.q.ne']
      norm_num [curveB,stopB]
      ring_nf
      simp only [h2,h3]
      ring
  have hw : wf curveB VB stopB ^ 2 = 19*(2*√3-3)/12 := by
    rw [h.w2]
    unfold frac
    rw [div_eq_iff h.v.ne']
    norm_num [curveB,VB,stopB]
    ring_nf
    simp only [h2,h3]; ring
  have hs' := satExpand hs
  generalize sums curveB VB 0 stopB = X at hs' he H
  generalize th (sums curveB VB 0) stopB = Y at hs' he
  generalize sums curveB VB 1 stopB = Z at hs' H
  have hs0 : (41/8-25*√3/8)*X + (9/4-√3/2)*Y - (-18+12*√3)*Z = 0 := by
    norm_num [curveB,stopB] at hs'
    ring_nf at hs'
    simp only [h2,h3] at hs'
    linear_combination hs'
  push_cast at H
  rw [lastCalc hs0 he,lastRad (w:=wf curveB VB stopB) (Real.sqrt_pos.mpr h.sw) hw] at H
  exact H
end
end Sun.Pack

open Sun.Pack Sun.Ell in
theorem OMA.solution : type_of% @OMA.S_arxiv_2603_29973.main := by
  obtain ⟨a,ha,sa⟩ := systemA checkAG checkAS
  obtain ⟨b,hb,sb⟩ := systemB checkBG checkBS
  exact ⟨x1 (sb stopB (Set.right_mem_Icc.mpr stopBmem.1.le)) (cmThird b hb),
    x2 (sa (1/9) (by norm_num)) (cmCross a ha b hb),
    x3 (sa (1/20) (by norm_num)) (cmFirst a ha)⟩
