import OMAStatements.S_arxiv_1901_03883

/-!
# Polynomially bounded shifts and the lower kernel estimate

Maria F. Gamal’, arXiv:1901.03883, Introduction.

We prove that the intertwiner itself is onto. The proof works with
polynomials until the final passage to the given Hilbert spaces.
For a polynomial f let A send r to the analytic part of f times the
complex conjugate of r. Its symmetric antilinear Hankel matrix is finite.
At scale t consider the inverse W of I + A²/t². Its shift displacement
gives two polynomials p and Xq. If both are small at a, their divided
difference gives a bounded test which A sends close to a multiple of the
reproducing kernel at a. We combine tests by the parallelogram law and
a product of analytic factors. The estimate for the part left uncovered
uses a polynomial version of the H² corona argument, inspired by Treil
and Wick, arXiv:math/0409494. Finally a two-scale inequality telescopes.

The scalar product br is linear in its first argument. X denotes the
polynomial variable and U denotes the intertwiner.
-/

noncomputable section
namespace OMA.S_arxiv_1901_03883
open Filter Topology Polynomial MeasureTheory
open scoped ComplexConjugate InnerProductSpace
abbrev P := Polynomial ℂ
abbrev CC := C(ℂ, ℂ)

/- Boundary average and an area average with diagonal moments 1/(n+1)². -/

def ev : P →ₐ[ℂ] CC where
  toFun p := ⟨fun z => p.eval z, p.continuous⟩
  map_zero' := by ext z; simp
  map_one' := by ext z; simp
  map_mul' := by intros; ext z; simp
  map_add' := by intros; ext z; simp
  commutes' c := by ext z; simp [Algebra.algebraMap_eq_smul_one]
@[simp] lemma ev_apply (p : P) (z : ℂ) : ev p z = p.eval z := rfl

open Real in
def av (r : ℝ) : CC →ₗ[ℂ] ℂ where
  toFun f := circleAverage f 0 r
  map_add' f g := circleAverage_add f.continuous.continuousOn.circleIntegrable'
    g.continuous.continuousOn.circleIntegrable'
  map_smul' a f := circleAverage_fun_smul (f := ⇑f) (a := a)

abbrev B := av 1

def rad (f : CC) (r s : ℝ) := av (Real.sqrt (r*s)) f
lemma rad_cont (f : CC) : Continuous (Function.uncurry (rad f)) := by
  exact (Real.Continuous.circleAverage (c := 0) f.continuous).comp (continuous_fst.mul continuous_snd).sqrt

lemma rad_int (f : CC) : Continuous (fun r : ℝ => ∫ s in (0:ℝ)..1, rad f r s) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (rad_cont f) 0 1

lemma radd (f g : CC) (r : ℝ) :
    (∫ s in (0:ℝ)..1, rad (f+g) r s) =
    (∫ s in (0:ℝ)..1, rad f r s) + (∫ s in (0:ℝ)..1, rad g r s) := by
  have hc (a : CC) : Continuous (rad a r) :=
    (Real.Continuous.circleAverage (c := 0) a.continuous).comp (continuous_const.mul continuous_id).sqrt
  have e : rad (f+g) r = fun s => rad f r s + rad g r s :=
    funext fun s => map_add (av (Real.sqrt (r*s))) f g
  rw [e]
  exact intervalIntegral.integral_add ((hc f).intervalIntegrable _ _)
    ((hc g).intervalIntegrable _ _)

def G : CC →ₗ[ℂ] ℂ where
  toFun f := ∫ r in (0:ℝ)..1, ∫ s in (0:ℝ)..1, rad f r s
  map_add' f g := by
    simp_rw [radd]
    exact intervalIntegral.integral_add ((rad_int f).intervalIntegrable _ _)
      ((rad_int g).intervalIntegrable _ _)
  map_smul' a f := by simp only [rad, map_smul, RingHom.id_apply, intervalIntegral.integral_smul]

def Pos (L : CC →ₗ[ℂ] ℂ) (K : Set ℂ) : Prop := ∀ f, (∀ z ∈ K, 0 ≤ (f z).re) → 0 ≤ (L f).re

lemma av_pos (r : ℝ) : Pos (av r) {z | ‖z‖ = |r|} := by
  intro f h
  change 0 ≤ Complex.reCLM (Real.circleAverage f 0 r)
  rw [← Complex.reCLM.circleAverage_comp_comm f.continuous.continuousOn.circleIntegrable']
  conv_lhs => rw [← Real.circleAverage_const (0:ℝ) 0 r]
  exact Real.circleAverage_mono continuousOn_const.circleIntegrable'
    (Complex.reCLM.continuous.comp f.continuous).continuousOn.circleIntegrable'
    fun z hz => h z (by simpa [Metric.mem_sphere] using hz)

lemma B_pos : Pos B {z | ‖z‖ = 1} := by simpa [B] using av_pos 1

lemma int_re {f : ℝ → ℂ} (hf : Continuous f)
    (h : ∀ x ∈ Set.Icc (0:ℝ) 1, 0 ≤ (f x).re) :
    0 ≤ (∫ x in (0:ℝ)..1, f x).re := by
  change 0 ≤ Complex.reCLM (∫ x in (0:ℝ)..1, f x)
  rw [← ContinuousLinearMap.intervalIntegral_comp_comm _ (hf.intervalIntegrable _ _)]
  exact intervalIntegral.integral_nonneg zero_le_one h

lemma G_pos : Pos G {z | ‖z‖ ≤ 1} := by
  intro f h
  apply int_re (rad_int f)
  intro r hr
  have hc : Continuous (rad f r) := (Real.Continuous.circleAverage (c := 0) f.continuous).comp (continuous_const.mul continuous_id).sqrt
  apply int_re hc
  intro s hs
  refine av_pos _ f (fun z hz => h z ?_)
  change ‖z‖ = _ at hz
  change ‖z‖ ≤ 1
  rw [hz, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_one.mpr (mul_le_one₀ hr.2 hs.1 hs.2)

lemma av_star (r : ℝ) (f : CC) : av r (star f) = conj (av r f) :=
  Complex.conjCLE.toContinuousLinearMap.circleAverage_comp_comm
    f.continuous.continuousOn.circleIntegrable'

lemma av_mono_gt (r : ℝ) {m n : ℕ} (h : n < m) (a b : ℂ) :
    av r (ev (monomial m a) * star (ev (monomial n b))) = 0 := by
  let p : P := monomial (m-n) (a * conj b * (r^2 : ℝ)^n)
  have h1 : av r (ev (monomial m a) * star (ev (monomial n b))) = av r (ev p) := by
    apply Real.circleAverage_congr_sphere
    intro z hz
    have hn : ‖z‖ = |r| := by simpa [Metric.mem_sphere] using hz
    have he : z * conj z = (↑(r^2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn, sq_abs]
    simp only [ContinuousMap.mul_apply, ContinuousMap.star_apply, ev_apply, eval_monomial,
      Complex.star_def, map_mul, map_pow, p]
    rw [← he, mul_pow, show z^m = z^(m-n) * z^n by rw [← pow_add, Nat.sub_add_cancel h.le]]
    ring
  rw [h1]
  have he : av r (ev p) = p.eval 0 := p.differentiable.diffContOnCl.circleAverage
  rw [he, show p.eval 0 = _ from eval_monomial, zero_pow (Nat.sub_ne_zero_of_lt h), mul_zero]

lemma av_mono (r : ℝ) (m n : ℕ) (a b : ℂ) :
    av r (ev (monomial m a) * star (ev (monomial n b))) =
      if m=n then a * conj b * (↑(r^2 : ℝ) : ℂ)^n else 0 := by
  rcases lt_trichotomy m n with h|rfl|h
  · rw [if_neg h.ne, ← star_star (ev (monomial m a) * _), av_star, star_mul, star_star,
      av_mono_gt r h, map_zero]
  · rw [if_pos rfl]
    conv_rhs => rw [← Real.circleAverage_const (a * conj b * (↑(r^2 : ℝ) : ℂ)^m) 0 r]
    apply Real.circleAverage_congr_sphere
    intro z hz
    have hn : ‖z‖ = |r| := by simpa [Metric.mem_sphere] using hz
    have he : z * conj z = (↑(r^2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn, sq_abs]
    simp only [ContinuousMap.mul_apply, ContinuousMap.star_apply, ev_apply, eval_monomial,
      Complex.star_def, map_mul, map_pow, ← he, mul_pow]
    ring
  · rw [if_neg h.ne', av_mono_gt r h]

lemma G_mono (m n : ℕ) (a b : ℂ) :
    G (ev (monomial m a) * star (ev (monomial n b))) =
      if m=n then a * conj b / ((n:ℂ)+1)^2 else 0 := by
  change (∫ r in (0:ℝ)..1, ∫ s in (0:ℝ)..1, av (Real.sqrt (r*s)) _) = _
  simp_rw [av_mono]
  by_cases h : m = n
  · simp only [if_pos h]
    have he : (∫ s in (0:ℝ)..1, (↑(s^n) : ℂ)) = 1 / ((n:ℂ)+1) := by
      rw [intervalIntegral.integral_ofReal, integral_pow]; simp
    have eq : (∫ r in (0:ℝ)..1, ∫ s in (0:ℝ)..1,
        a * conj b * (↑((Real.sqrt (r*s))^2) : ℂ)^n) =
        ∫ r in (0:ℝ)..1, ∫ s in (0:ℝ)..1,
        (a * conj b * (↑(r^n) : ℂ)) * (↑(s^n) : ℂ) := by
      apply intervalIntegral.integral_congr
      intro r hr
      apply intervalIntegral.integral_congr
      intro s hs
      rw [Set.uIcc_of_le zero_le_one] at hr hs
      simp only [Real.sq_sqrt (mul_nonneg hr.1 hs.1), Complex.ofReal_mul,
        Complex.ofReal_pow, mul_pow, mul_assoc]
    rw [eq]
    simp_rw [intervalIntegral.integral_const_mul, he]
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, he]
    rw [show a * conj b / ((n:ℂ)+1)^2 = a * conj b * (1 / ((n:ℂ)+1))^2 by rw [div_pow, one_pow, mul_one_div]]
    ring
  · simp [h]

lemma B_mono (m n : ℕ) (a b : ℂ) :
    B (ev (monomial m a) * star (ev (monomial n b))) =
    if m=n then a * conj b else 0 := by simp [B, av_mono]

lemma green_poly (p q : P) :
    G (ev (derivative p) * star (ev (derivative q))) =
      B (ev p * star (ev q)) - p.eval 0 * conj (q.eval 0) := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr =>
    simp only [map_add, add_mul, eval_add, hp, hr]
    ring
  | monomial m a =>
    induction q using Polynomial.induction_on' with
    | add q s hq hs =>
      simp only [map_add, star_add, mul_add, eval_add, hq, hs]
      ring
    | monomial n b =>
      rw [B_mono, eval_monomial, eval_monomial]
      cases m <;> cases n
      · simp
      · simp
      · simp
      · rename_i m n
        rw [derivative_monomial_succ, derivative_monomial_succ, G_mono]
        simp only [Nat.succ.injEq, pow_succ, mul_zero, map_zero, sub_zero,
          map_mul, map_add, map_natCast, map_one]
        split_ifs with h
        · subst m
          have hn : (n:ℂ)+1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
          field_simp
        · rfl

/- Formal Wirtinger derivatives of finite sums of polynomial products. Jet records the value, the two first derivatives and the mixed derivative. -/

inductive Jet : CC → CC → CC → CC → Prop
  | atom (p q : P) : Jet (ev p * star (ev q)) (ev (derivative p) * star (ev q))
      (ev p * star (ev (derivative q))) (ev (derivative p) * star (ev (derivative q)))
  | add {f a b c g d e h} : Jet f a b c → Jet g d e h → Jet (f+g) (a+d) (b+e) (c+h)

variable {f a b c g d e h : CC}

lemma Jet.green (j : Jet f a b c) : G c = B f - f 0 := by
  induction j with
  | atom p q => exact green_poly p q
  | add _ _ i k => rw [map_add, map_add, ContinuousMap.add_apply, i, k]; ring

lemma Jet.mul (j : Jet f a b c) (k : Jet g d e h) :
    Jet (f*g) (a*g+f*d) (b*g+f*e) (c*g+b*d+a*e+f*h) := by
  induction j with
  | add _ _ i l =>
    convert i.add l using 1 <;> ring
  | atom p q =>
    induction k with
    | add _ _ i l => convert i.add l using 1 <;> ring
    | atom r s =>
      have w := Jet.atom (p*r) (q*s)
      simp only [derivative_mul, map_add, map_mul, star_mul, star_add] at w
      convert w using 1 <;> ring

lemma jet_ev (p : P) : Jet (ev p) (ev (derivative p)) 0 0 := by
  simpa using Jet.atom p 1


lemma jet_one : Jet 1 0 0 0 := by simpa using jet_ev 1
lemma jet_zero : Jet 0 0 0 0 := by simpa using jet_ev 0
lemma Jet.neg (j : Jet f a b c) : Jet (-f) (-a) (-b) (-c) := by
  have hn : Jet (-1) 0 0 0 := by simpa only [map_neg, map_one, derivative_neg, derivative_one, neg_zero, map_zero] using jet_ev (-1)
  convert hn.mul j using 1 <;> ring
lemma Jet.sub (j : Jet f a b c) (k : Jet g d e h) : Jet (f-g) (a-d) (b-e) (c-h) := by
  simpa only [sub_eq_add_neg] using j.add k.neg

/- Truncating the geometric series controls three derivatives of the residual, counting the value as order zero. -/

def CompJ (_x dx dy dxy r s t : CC) :=
  Jet r (s*dx) (s*dy) (t*dy*dx+s*dxy)

lemma CompJ.next {x dx dy dxy r s t : CC} (h : Jet x dx dy dxy)
    (j : CompJ x dx dy dxy r s t) :
    CompJ x dx dy dxy (1+(1-x)*r) ((1-x)*s-r) ((1-x)*t-s-s) := by
  unfold CompJ at *
  convert (jet_one.add ((jet_one.sub h).mul j)) using 1 <;> ring

lemma approx_scalar {x r s t : ℂ} {u d : ℝ} (hd : 0 < d) (hu : 0 ≤ u)
    (hx : ‖1-x‖ ≤ 1-4*d) (h : ‖1-x*r‖ ≤ u)
    (i : d * ‖r+x*s‖ ≤ u) (j : d^2 * ‖s+s+x*t‖ ≤ u) :
    let R := 1+(1-x)*r
    let S := (1-x)*s-r
    let T := (1-x)*t-s-s
    ‖1-x*R‖ ≤ u*(1-2*d) ∧ d*‖R+x*S‖ ≤ u*(1-2*d) ∧
      d^2 * ‖S+S+x*T‖ ≤ u*(1-2*d) := by
  dsimp only
  have hh := mul_le_mul hx h (norm_nonneg _) ((norm_nonneg _).trans hx)
  rw [show 1-x*(1+(1-x)*r) = (1-x)*(1-x*r) by ring, norm_mul]
  refine ⟨hh.trans (by linarith only [mul_nonneg hd.le hu]), ?_, ?_⟩
  · rw [show 1+(1-x)*r+x*((1-x)*s-r) = (1-x)*(r+x*s)+(1-x*r) by ring]
    apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) hd.le).trans
    rw [norm_mul]
    have z := mul_le_mul hx i (by positivity) ((norm_nonneg _).trans hx)
    linarith only [z,mul_nonneg hd.le hu,mul_le_mul_of_nonneg_left h hd.le]
  · rw [show (1-x)*s-r+((1-x)*s-r)+x*((1-x)*t-s-s) =
        (1-x)*(s+s+x*t)-((r+x*s)+(r+x*s)) by ring]
    apply (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (sq_nonneg d)).trans
    rw [norm_mul]
    have z := mul_le_mul hx j (by positivity) ((norm_nonneg _).trans hx)
    have w := mul_le_mul_of_nonneg_left (norm_add_le (r+x*s) (r+x*s)) (sq_nonneg d)
    linarith only [z,w,mul_le_mul_of_nonneg_left i hd.le]

lemma Jet.approx {x dx dy dxy : CC} {d : ℝ} (hd : 0 < d)
    (j : Jet x dx dy dxy) (hx : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖1 - x z‖ ≤ 1-4*d)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ r s t, CompJ x dx dy dxy r s t ∧ ∀ z : ℂ, ‖z‖ ≤ 1 →
      ‖1 - x z*r z‖ ≤ ε ∧ d*‖r z + x z*s z‖ ≤ ε ∧ d^2 * ‖s z + s z + x z*t z‖ ≤ ε := by
  have hd' : 0 ≤ 1-2*d := by linarith [(norm_nonneg _).trans (hx 0 (by simp))]
  have aux (n : ℕ) : ∃ r s t, CompJ x dx dy dxy r s t ∧ ∀ z : ℂ, ‖z‖ ≤ 1 →
      ‖1-x z*r z‖ ≤ (1-2*d)^n ∧ d*‖r z+x z*s z‖ ≤ (1-2*d)^n ∧
      d^2 * ‖s z+s z+x z*t z‖ ≤ (1-2*d)^n := by
    induction n with
    | zero => exact ⟨0,0,0,by simpa [CompJ] using jet_zero,by simp⟩
    | succ n ih =>
      obtain ⟨r,s,t,hc,h⟩ := ih
      refine ⟨_,_,_,hc.next j,fun z hz => ?_⟩
      obtain ⟨h1,h2,h3⟩ := h z hz
      rw [pow_succ]
      exact approx_scalar hd (by positivity) (hx z hz) h1 h2 h3
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hε (show 1-2*d < 1 by linarith)
  obtain ⟨r,s,t,hc,h⟩ := aux n
  exact ⟨r,s,t,hc,fun z hz => ⟨(h z hz).1.trans hn.le,
    (h z hz).2.1.trans hn.le,(h z hz).2.2.trans hn.le⟩⟩

abbrev Avg := CC →ₗ[ℂ] ℂ
def qf (L : Avg) (u : CC) := (L (u*star u)).re
def nrm (L : Avg) (u : CC) := Real.sqrt (qf L u)
def hn (p : P) := nrm B (ev p)

lemma sqval (u : CC) (z : ℂ) : ((u * star u) z).re = ‖u z‖^2 := by
  simp only [ContinuousMap.mul_apply, ContinuousMap.star_apply, Complex.star_def,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

variable {L : Avg} {K : Set ℂ}
lemma Pos.mono (l : Pos L K) {u v : CC} (h : ∀ z ∈ K, (u z).re ≤ (v z).re) :
    (L u).re ≤ (L v).re := by
  simpa only [map_sub, Complex.sub_re, sub_nonneg] using l (v-u) fun z hz => by
    simpa only [ContinuousMap.sub_apply, Complex.sub_re, sub_nonneg] using h z hz
lemma Pos.sq (l : Pos L K) (u : CC) : nrm L u ^ 2 = qf L u :=
  Real.sq_sqrt (l _ (fun z _ => by rw [sqval]; positivity))
lemma nrm_nn (L : Avg) (u : CC) : 0 ≤ nrm L u := Real.sqrt_nonneg _

lemma Pos.norm (l : Pos L K) {u v : CC} (h : ∀ z ∈ K, ‖u z‖ ≤ (v z).re) :
    ‖L u‖ ≤ (L v).re := by
  have hv : 0 ≤ (L v).re := l v fun z hz => (norm_nonneg _).trans (h z hz)
  rcases (norm_nonneg (L u)).eq_or_lt with he|he
  · exact he.ge.trans hv
  apply le_of_mul_le_mul_left _ he
  have q := l.mono (u := conj (L u) • u) (v := (↑‖L u‖ : ℂ) • v) (by
    intro z hz
    simp only [ContinuousMap.smul_apply, smul_eq_mul, Complex.re_ofReal_mul]
    exact (Complex.re_le_norm _).trans (by rw [norm_mul, Complex.norm_conj]
                                           exact mul_le_mul_of_nonneg_left (h z hz) he.le))
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.ofReal_re, Complex.re_ofReal_mul, pow_two] at q
  exact q

lemma Pos.cauchy (l : Pos L K) {u v w : CC} (h : ∀ z ∈ K, ‖w z‖ ≤ ‖u z‖ * ‖v z‖) :
    ‖L w‖ ≤ nrm L u * nrm L v := by
  have aux (t : ℝ) :
      0 ≤ qf L u * (t*t) + (-2 * ‖L w‖)*t + qf L v := by
    have ht := l.norm (u := (↑(2*t) : ℂ) • w)
      (v := (↑(t^2) : ℂ) • (u * star u) + v * star v) (by
        intro z hz
        rw [ContinuousMap.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2), ContinuousMap.add_apply,
          Complex.add_re, ContinuousMap.smul_apply, smul_eq_mul, Complex.re_ofReal_mul, sqval, sqval]
        apply (mul_le_mul_of_nonneg_left (h z hz) (by positivity : 0 ≤ 2*|t|)).trans
        linarith only [sq_nonneg (|t| *‖u z‖-‖v z‖),
          congrArg (fun x => x * ‖u z‖ ^ 2) (sq_abs t)])
    rw [map_smul, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      map_add, Complex.add_re, map_smul, smul_eq_mul, Complex.re_ofReal_mul] at ht
    unfold qf
    linarith [mul_le_mul_of_nonneg_right (le_abs_self (2*t)) (norm_nonneg (L w))]
  have hd := discrim_le_zero aux
  unfold discrim at hd
  refine le_of_sq_le_sq ?_ (mul_nonneg (nrm_nn _ _) (nrm_nn _ _))
  rw [mul_pow,l.sq,l.sq]
  linarith

lemma Pos.bound (l : Pos L K) {u v : CC} {A : ℝ} (ha : 0 ≤ A)
    (h : ∀ z ∈ K, ‖u z‖ ≤ A * ‖v z‖) : nrm L u ≤ A * nrm L v := by
  refine le_of_sq_le_sq ?_ (mul_nonneg ha (nrm_nn _ _))
  rw [mul_pow, l.sq, l.sq]
  have e := l.mono (u := u * star u) (v := (↑(A^2) : ℂ) • (v*star v)) (by
    intro z hz
    rw [sqval, ContinuousMap.smul_apply, smul_eq_mul, Complex.re_ofReal_mul, sqval, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (h z hz) _)
  rwa [map_smul, smul_eq_mul, Complex.re_ofReal_mul] at e

lemma Pos.cs (l : Pos L K) {u v w : CC} {A : ℝ} (ha : 0 ≤ A)
    (h : ∀ z ∈ K, ‖w z‖ ≤ A * ‖u z‖ * ‖v z‖) :
    ‖L w‖ ≤ A * nrm L u * nrm L v := by
  have he (z : ℂ) : ‖((↑A : ℂ) • u) z‖ = A * ‖u z‖ := by
    rw [ContinuousMap.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ha]
  refine (l.cauchy (u := (↑A : ℂ) • u) (v := v) ?_).trans
    (mul_le_mul_of_nonneg_right (l.bound ha (fun z _ => (he z).le)) (nrm_nn _ _))
  exact fun z hz => by rw [he]; exact h z hz

lemma Pos.tri (l : Pos L K) (u v : CC) : nrm L (u+v) ≤ nrm L u + nrm L v := by
  have e (a b : CC) : (L (a*star b)).re ≤ nrm L a * nrm L b := by
    refine (Complex.re_le_norm _).trans (l.cauchy ?_)
    intro z _
    simp
  refine le_of_sq_le_sq ?_ (add_nonneg (nrm_nn _ _) (nrm_nn _ _))
  rw [l.sq, add_sq, l.sq, l.sq]
  unfold qf
  simp only [star_add, add_mul, mul_add, map_add, Complex.add_re]
  linarith [e u v, e v u]

lemma Pos.minus (l : Pos L K) (u v : CC) : nrm L (u-v) ≤ nrm L u + nrm L v := by
  rw [sub_eq_add_neg]
  have hh : nrm L (-v) = nrm L v := by
    unfold nrm qf
    rw [star_neg,show -v * -star v = v * star v by ring]
  exact (l.tri u (-v)).trans_eq (congrArg _ hh)

abbrev der (p : P) := ev (derivative p)
lemma green_der (p : P) : nrm G (der p) ≤ hn p := by
  refine le_of_sq_le_sq ?_ (nrm_nn _ _)
  rw [hn,G_pos.sq,B_pos.sq,qf,qf,der,green_poly,Complex.sub_re,Complex.mul_conj,
    Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  exact sub_le_self _ (by positivity)

def Schur (f : P) := ∀ z : ℂ, ‖z‖ ≤ 1 → ‖f.eval z‖ ≤ 1
lemma Schur.prod {p : P} (hp : Schur p) (u : CC) (l : Pos L K)
    (hk : ∀ z ∈ K, ‖z‖ ≤ 1) : nrm L (ev p * u) ≤ nrm L u := by
  refine (l.bound (A := 1) zero_le_one ?_).trans_eq (one_mul _)
  intro z hz
  rw [ContinuousMap.mul_apply,norm_mul]
  exact mul_le_mul_of_nonneg_right (hp z (hk z hz)) (norm_nonneg _)

lemma Schur.mul {p : P} (hp : Schur p) (q : P) : hn (p*q) ≤ hn q := by
  rw [hn, map_mul]
  exact hp.prod _ B_pos (fun _ hz => le_of_eq hz)

lemma Schur.der_bound {p : P} (hp : Schur p) (q : P) : nrm G (der p * ev q) ≤ 2 * hn q := by
  have h : der p * ev q = der (p*q) - ev p * der q := by
    simp only [der,derivative_mul,map_add,map_mul]
    ring
  rw [h,two_mul]
  exact (G_pos.minus _ _).trans (add_le_add ((green_der _).trans (hp.mul q))
    ((hp.prod _ G_pos fun _ hz => hz).trans (green_der _)))

lemma Jet.sum {ι : Type} (S : Finset ι) {f a b c : ι → CC}
    (h : ∀ i, Jet (f i) (a i) (b i) (c i)) :
    Jet (∑ i ∈ S, f i) (∑ i ∈ S, a i) (∑ i ∈ S, b i) (∑ i ∈ S, c i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using jet_zero
  | @insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

def mix {ι : Type} [Fintype ι] (p q : ι → P) := ∑ i, ev (p i) * star (ev (q i))
def dv {ι : Type} (p : ι → P) := fun i => derivative (p i)
lemma jet_mix {ι : Type} [Fintype ι] (p q : ι → P) :
    Jet (mix p q) (mix (dv p) q) (mix p (dv q)) (mix (dv p) (dv q)) :=
  Jet.sum Finset.univ fun i => Jet.atom (p i) (q i)

lemma Pos.factor {q u : CC} (l : Pos L K) (r : CC) {M : ℝ} (hM : 0 ≤ M)
    (hr : ∀ z ∈ K, ‖r z‖ ≤ M) :
    ‖L (r * q * star u)‖ ≤ M * nrm L q * nrm L u := by
  apply l.cs hM
  intro z hz
  simp only [ContinuousMap.mul_apply, norm_mul, ContinuousMap.star_apply, norm_star]
  gcongr
  exact hr _ hz

abbrev Trio := Fin 3 → P
def Small (g : CC) (M : ℝ) := ∀ z : ℂ, ‖z‖ ≤ 1 → ‖g z‖ ≤ M
lemma Small.star {u : CC} {M} (h : Small u M) : Small (star u) M := by
  intro z hz
  simpa using h z hz
lemma small_ev {p : P} (h : Schur p) : Small (ev p) 1 := h
lemma Small.prod {u v : CC} {M} (h : Small u 1) (k : Small v M) : Small (u*v) M := by
  intro z hz
  rw [ContinuousMap.mul_apply, norm_mul]
  exact (mul_le_mul (h z hz) (k z hz) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

lemma nrm_add_three (p : Fin 3 → CC) (M : ℝ) (h : ∀ i, nrm L (p i) ≤ M)
    (l : Pos L K) : nrm L (∑ i, p i) ≤ 3*M := by
  rw [Fin.sum_univ_three]
  exact (l.tri _ _).trans ((add_le_add ((l.tri _ _).trans (add_le_add (h 0) (h 1))) (h 2)).trans_eq
    (by ring))

lemma G_bound_dx {F : Trio} (hf : ∀ i, Schur (F i)) (u : P) :
    nrm G (mix (dv F) F * ev u) ≤ 6*hn u := by
  rw [mix, Finset.sum_mul]
  refine (nrm_add_three _ (2*hn u) (fun i => ?_) G_pos).trans_eq (by ring)
  refine (G_pos.bound (A := 1) (v := der (F i)*ev u) zero_le_one ?_).trans
    ((one_mul _).le.trans ((hf i).der_bound u))
  intro z hz
  rw [show ev (dv F i) * star (ev (F i)) * ev u = star (ev (F i)) * (der (F i) * ev u)
    by unfold dv der;ring, ContinuousMap.mul_apply, norm_mul]
  exact mul_le_mul_of_nonneg_right ((small_ev (hf i)).star z hz) (norm_nonneg _)

def err (u w p : P) (dx r s b : CC) :=
  (der u*ev w*r + ev u*der w*r + ev u*ev w*s*dx)*star (der p)*b

lemma hn_nn (p : P) : 0 ≤ hn p := nrm_nn _ _
lemma err_bound {F : Trio} (hf : ∀ i, Schur (F i)) (u w : P) (i : Fin 3)
    {r s b : CC} {M : ℝ} (hm : 0 ≤ M) (hr : Small r M) (hs : Small s M) (hb : Small b 1) :
    ‖G (err u w (F i) (mix (dv F) F) r s b)‖ ≤ 16*M*hn u*hn w := by
  have hw := hn_nn w
  have hu := hn_nn u
  have hi := (hf i).der_bound
  have h1 : ‖G (der u*ev w*r*star (der (F i))*b)‖ ≤ M*hn u*(2*hn w) := by
    refine (G_pos.cs (u := der u) (v := der (F i)*ev w) hm ?_).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (green_der _) hm) (hi _) (nrm_nn _ _) (by positivity))
    intro z hz
    simp only [ContinuousMap.mul_apply, norm_mul, ContinuousMap.star_apply, norm_star]
    calc
      _ ≤ ‖der u z‖ * ‖ev w z‖ * M * ‖der (F i) z‖ * 1 := by
        gcongr
        · exact hr z hz
        · exact hb z hz
      _ = _ := by ring
  have h2 : ‖G (ev u*der w*r*star (der (F i))*b)‖ ≤ M*(2*hn u)*hn w := by
    refine (G_pos.cs (u := der (F i)*ev u) (v := der w) hm ?_).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (hi _) hm) (green_der _) (nrm_nn _ _) (by positivity))
    intro z hz
    simp only [ContinuousMap.mul_apply, norm_mul, ContinuousMap.star_apply, norm_star]
    calc
      _ ≤ ‖ev u z‖ * ‖der w z‖ * M * ‖der (F i) z‖ * 1 := by
        gcongr
        · exact hr z hz
        · exact hb z hz
      _ = _ := by ring
  have h3 : ‖G (ev u*ev w*s*mix (dv F) F*star (der (F i))*b)‖ ≤ M*(6*hn u)*(2*hn w) := by
    refine (G_pos.cs (u := mix (dv F) F*ev u) (v := der (F i)*ev w) hm ?_).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (G_bound_dx hf _) hm) (hi _) (nrm_nn _ _) (by positivity))
    intro z hz
    simp only [ContinuousMap.mul_apply, norm_mul, ContinuousMap.star_apply, norm_star]
    calc
      _ ≤ ‖ev u z‖ * ‖ev w z‖ * M * ‖mix (dv F) F z‖ * ‖der (F i) z‖ * 1 := by
        gcongr
        · exact hs z hz
        · exact hb z hz
      _ = _ := by ring
  simp only [err,add_mul,map_add]
  exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3).trans_eq
    (by ring))

/- Cancellation in the mixed derivative. The minors vanish when w is pointwise proportional to F. -/

def minor (F w : Trio) (i j : Fin 3) := F j*w i - F i*w j

lemma sum_minor (F w : Trio) (i : Fin 3) :
    (∑ j, ev (minor F w i j) * star (ev (F j))) =
      mix F F * ev (w i) - ev (F i) * mix w F := by
  unfold mix
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [minor,map_sub,map_mul]
  ring

lemma sum_dminor (F w : Trio) (i : Fin 3) :
    (∑ j, der (minor F w i j) * star (ev (F j))) =
      mix (dv F) F * ev (w i) + mix F F * der (w i) -
      der (F i) * mix w F - ev (F i) * mix (dv w) F := by
  unfold mix
  simp only [Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [der,dv,minor,map_sub,derivative_mul,map_add,map_mul]
  ring

def extra (u p : P) (dx y dy s t : CC) :=
  ((der u*y+ev u*dy)*ev p*s+ev u*y*(der p*s+ev p*t*dx))*star (der p)

lemma split_minor (F w : Trio) (i : Fin 3) (u : P) (r s t : CC) :
    err u (w i) (F i) (mix (dv F) F) r s 1 +
      extra u (F i) (mix (dv F) F) (mix w F) (mix (dv w) F) s t =
    err u (w i) (F i) (mix (dv F) F) (r+mix F F*s) (s+s+mix F F*t) 1 -
      ∑ j, err u (minor F w i j) (F i) (mix (dv F) F) s t (star (ev (F j))) := by
  have he : (∑ j, err u (minor F w i j) (F i) (mix (dv F) F) s t (star (ev (F j)))) =
      ((der u*s+ev u*t*mix (dv F) F)* (∑ j, ev (minor F w i j) * star (ev (F j))) +
       ev u*s* (∑ j, der (minor F w i j) * star (ev (F j)))) * star (der (F i)) := by
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    unfold err
    ring
  rw [he,sum_minor,sum_dminor]
  unfold err extra
  ring

lemma main_jet (F w : Trio) (u : P) {r s t : CC}
    (j : CompJ (mix F F) (mix (dv F) F) (mix F (dv F)) (mix (dv F) (dv F)) r s t) :
    G (∑ i, (err u (w i) (F i) (mix (dv F) F) (r+mix F F*s) (s+s+mix F F*t) 1 -
      ∑ k, err u (minor F w i k) (F i) (mix (dv F) F) s t (star (ev (F k))))) =
      B (ev u*mix w F*r) - (ev u*mix w F*r) 0 := by
  unfold CompJ at j
  rw [← (((jet_ev u).mul (jet_mix w F)).mul j).green]
  simp_rw [← split_minor]
  congr 1
  generalize mix (dv F) F = dx
  generalize mix w F = y
  generalize mix (dv w) F = dy
  simp only [zero_mul, add_zero, zero_add, mix, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold err extra der dv
  ring

def tiny : ℝ := 1/1000
lemma tiny_pos : 0 < tiny := by norm_num [tiny]
def k1 (d : ℝ) := (1+tiny)/d
def k2 (d : ℝ) := (k1 d+tiny)/d
def k3 (d : ℝ) := (2*k2 d+tiny)/d
def cap (d : ℝ) := 1+k1 d+k2 d+k3 d

lemma cap_pos {d : ℝ} (hd : 0 < d) : 0 < cap d := by
  unfold cap k3 k2 k1 tiny
  positivity

lemma small_coeff {x dx dy dxy : CC} {d : ℝ} (hd : 0 < d)
    (j : Jet x dx dy dxy) (hx : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖1 - x z‖ ≤ 1-4*d) :
    ∃ r s t, CompJ x dx dy dxy r s t ∧ Small (1-x*r) tiny ∧ Small (r+x*s) tiny ∧
       Small (s+s+x*t) tiny ∧ Small r (cap d) ∧ Small s (cap d) ∧ Small t (cap d) := by
  have hp := tiny_pos
  obtain ⟨r,s,t,hj,h⟩ := j.approx hd hx _ (by positivity : 0 < min tiny (min (d*tiny) (d^2*tiny)))
  have h1 : Small (1-x*r) tiny := fun z hz => (h z hz).1.trans (min_le_left _ _)
  have h2 : Small (r+x*s) tiny := fun z hz =>
    le_of_mul_le_mul_left ((h z hz).2.1.trans ((min_le_right _ _).trans (min_le_left _ _))) hd
  have h3 : Small (s+s+x*t) tiny := fun z hz =>
    le_of_mul_le_mul_left ((h z hz).2.2.trans ((min_le_right _ _).trans (min_le_right _ _))) (by positivity)
  have hlow (z : ℂ) (hz : ‖z‖ ≤ 1) : d ≤ ‖x z‖ := by
    have ht := norm_sub_le (1-x z) (-x z)
    rw [sub_neg_eq_add, sub_add_cancel, norm_one, norm_neg] at ht
    linarith [hx z hz]
  have h4 : Small r (k1 d) := by
    intro z hz
    apply (le_div_iff₀' hd).mpr
    refine (mul_le_mul_of_nonneg_right (hlow z hz) (norm_nonneg _)).trans ?_
    rw [← norm_mul, ← sub_sub_cancel 1 (x z*r z)]
    exact (norm_sub_le _ _).trans (add_le_add (norm_one.le) (h1 z hz))
  have h5 : Small s (k2 d) := by
    intro z hz
    apply (le_div_iff₀' hd).mpr
    refine (mul_le_mul_of_nonneg_right (hlow z hz) (norm_nonneg _)).trans ?_
    rw [← norm_mul, ← add_sub_cancel_left (r z) (x z*s z)]
    exact (norm_sub_le _ _).trans ((add_le_add (h2 z hz) (h4 z hz)).trans_eq (add_comm _ _))
  have h6 : Small t (k3 d) := by
    intro z hz
    apply (le_div_iff₀' hd).mpr
    refine (mul_le_mul_of_nonneg_right (hlow z hz) (norm_nonneg _)).trans ?_
    rw [← norm_mul, ← add_sub_cancel_left (s z+s z) (x z*t z)]
    refine (norm_sub_le _ _).trans ?_
    exact (add_le_add (h3 z hz) ((norm_add_le _ _).trans (add_le_add (h5 z hz) (h5 z hz)))).trans_eq
      (by ring)
  have hk1 : 0 ≤ k1 d := by unfold k1; positivity
  have hk2 : 0 ≤ k2 d := by unfold k2; positivity
  have hk3 : 0 ≤ k3 d := by unfold k3; positivity
  exact ⟨r,s,t,hj,h1,h2,h3,fun z hz => (h4 z hz).trans (by unfold cap;linarith),
    fun z hz => (h5 z hz).trans (by unfold cap;linarith),
    fun z hz => (h6 z hz).trans (by unfold cap;linarith)⟩

structure Proj (F : Trio) (u : P) (v w : Trio) : Prop where
  ht : ∀ i, (w i).eval 0 = 0
  bd : ∀ i z, ‖z‖ = 1 → ev (w i) z = ev (F i) z * star (ev u) z - star (ev (v i)) z

lemma B_eq {u v : CC} (h : ∀ z, ‖z‖ = 1 → u z = v z) : B u = B v := by
  apply Real.circleAverage_congr_sphere
  intro z hz
  exact h z (by simpa [Metric.mem_sphere] using hz)

lemma nrm_eq {u v : CC} (h : ∀ z, ‖z‖ = 1 → u z = v z) : nrm B u = nrm B v := by
  unfold nrm qf
  rw [B_eq (u := u*star u) (v := v*star v) fun z hz => by simp [h z hz]]

lemma nrm_star (u : CC) : nrm B (star u) = nrm B u := by
  unfold nrm qf
  rw [star_star,mul_comm]

variable {F v w : Trio} {u : P} {V : ℝ}

lemma Proj.wb (h : Proj F u v w) (hf : ∀ i, Schur (F i)) (hv : ∀ i, hn (v i) ≤ V)
    (i : Fin 3) : hn (w i) ≤ hn u + V := by
  rw [hn,nrm_eq (v := ev (F i)*star (ev u)-star (ev (v i))) (h.bd i)]
  apply (B_pos.minus _ _).trans
  rw [nrm_star]
  exact add_le_add (((hf i).prod _ B_pos fun _ e => le_of_eq e).trans_eq (nrm_star _)) (hv i)

lemma Proj.mb (h : Proj F u v w) (hf : ∀ i, Schur (F i)) (hv : ∀ i, hn (v i) ≤ V)
    (i j : Fin 3) : hn (minor F w i j) ≤ 2*V := by
  have e : hn (minor F w i j) =
      nrm B (ev (F i)*star (ev (v j))-ev (F j)*star (ev (v i))) := by
    apply nrm_eq
    intro z hz
    simp only [minor,map_sub,map_mul,ContinuousMap.sub_apply,ContinuousMap.mul_apply,h.bd _ z hz]
    ring
  rw [e,two_mul]
  exact (B_pos.minus _ _).trans (add_le_add
    ((((hf i).prod _ B_pos fun _ e => le_of_eq e).trans_eq (nrm_star _)).trans (hv j))
    ((((hf j).prod _ B_pos fun _ e => le_of_eq e).trans_eq (nrm_star _)).trans (hv i)))

lemma Proj.boundary (h : Proj F u v w) (r : CC) :
    B (ev u*star (ev u)) =
    B ((1-mix F F*r)*ev u*star (ev u)) + B (ev u*mix w F*r) +
      ∑ i, B (star (ev (F i))*r*ev u*star (ev (v i))) := by
  rw [← map_sum, ← map_add, ← map_add]
  refine B_eq (fun z hz => ?_)
  have he : mix w F z = mix F F z * star (ev u) z -
      ∑ i, star (ev (F i)) z * star (ev (v i)) z := by
    simp only [mix,ContinuousMap.sum_apply,ContinuousMap.mul_apply,Finset.sum_mul,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [h.bd i z hz]
    ring
  simp only [ContinuousMap.add_apply,ContinuousMap.mul_apply,ContinuousMap.sub_apply,
    ContinuousMap.one_apply,ContinuousMap.sum_apply, he]
  rw [show (∑ i, star (ev (F i)) z * r z * ev u z * star (ev (v i)) z) =
      (∑ i, star (ev (F i)) z * star (ev (v i)) z)*r z*ev u z by
        rw [Finset.sum_mul,Finset.sum_mul];apply Finset.sum_congr rfl; intros;ring]
  ring

/- Three-function H² corona estimate, uniform in the degrees. -/

lemma three_sum (p : Fin 3 → ℂ) (M : ℝ) (h : ∀ i, ‖p i‖ ≤ M) : ‖∑ i, p i‖ ≤ 3*M := by
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => h i).trans_eq (by simp))

lemma Proj.green (h : Proj F u v w) (hf : ∀ i, Schur (F i)) (hv : ∀ i, hn (v i) ≤ V)
    {r s t : CC} {M : ℝ}
    (j : CompJ (mix F F) (mix (dv F) F) (mix F (dv F)) (mix (dv F) (dv F)) r s t)
    (h1 : Small (r+mix F F*s) tiny) (h2 : Small (s+s+mix F F*t) tiny)
    (hm : 0 ≤ M) (hs : Small s M) (ht : Small t M) :
    ‖B (ev u*mix w F*r)‖ ≤ 3*(16*tiny*hn u*(hn u+V) + 3*(16*M*hn u*(2*V))) := by
  have hu := hn_nn u
  have h0 : (ev u*mix w F*r) 0 = 0 := by
    simp [mix,ContinuousMap.sum_apply,h.ht]
  have hh := main_jet F w u j
  rw [h0,sub_zero] at hh
  rw [← hh,map_sum]
  apply three_sum
  intro i
  rw [map_sub,map_sum]
  apply (norm_sub_le _ _).trans
  apply add_le_add
  · exact (err_bound hf _ _ _ tiny_pos.le h1 h2 (by intro z hz; simp)).trans
      (mul_le_mul_of_nonneg_left (h.wb hf hv i) (mul_nonneg (by have := tiny_pos;positivity) hu))
  apply three_sum
  intro k
  exact (err_bound hf _ _ _ hm hs ht (small_ev (hf k)).star).trans
    (mul_le_mul_of_nonneg_left (h.mb hf hv i k) (by positivity))

def cost (d : ℝ) := 1000*(1+cap d)

lemma h2_corona {d : ℝ} (hd : 0 < d) (hf : ∀ i, Schur (F i))
    (hx : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖1-mix F F z‖ ≤ 1-4*d)
    (h : Proj F u v w) (hv : ∀ i, hn (v i) ≤ V) : hn u ≤ cost d * V := by
  have hu := hn_nn u
  have hm := (cap_pos hd).le
  have hV := (hn_nn _).trans (hv 0)
  obtain ⟨r,s,t,j,h0,h1,h2,hr,hs,ht⟩ := small_coeff hd (jet_mix F F) hx
  have eg := h.green hf hv j h1 h2 hm hs ht
  have e0 := B_pos.factor (q := ev u) (u := ev u) (1-mix F F*r) tiny_pos.le
    fun z hz => h0 z (le_of_eq hz)
  have e1 : ‖∑ i, B (star (ev (F i))*r*ev u*star (ev (v i)))‖ ≤ 3*(cap d * hn u * V) := by
    apply three_sum
    intro i
    exact (B_pos.factor _ hm (fun z hz => (Small.prod (small_ev (hf i)).star hr) z
      (le_of_eq hz))).trans (mul_le_mul_of_nonneg_left (hv i) (mul_nonneg hm hu))
  have bound : hn u ^ 2 ≤ tiny*hn u*hn u +
      3*(16*tiny*hn u*(hn u+V)+3*(16*cap d*hn u*(2*V))) + 3*(cap d*hn u*V) := by
    rw [hn,B_pos.sq,qf,h.boundary r]
    exact (Complex.re_le_norm _).trans ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add e0 eg)) e1))
  rcases hu.eq_or_lt with he | he
  · rw [← he]
    unfold cost
    positivity
  apply le_of_mul_le_mul_left _ he
  unfold cost
  unfold tiny at bound
  linarith only [bound,mul_nonneg hu hV,mul_nonneg (mul_nonneg hm hu) hV]

/- Analytic projection on the unit circle and the Hankel pairing. -/

def Split (p u v w : P) := w.eval 0 = 0 ∧ ∀ z : ℂ, ‖z‖ = 1 →
    w.eval z = p.eval z * conj (u.eval z) - conj (v.eval z)

lemma split_mono (m n : ℕ) (a b : ℂ) :
    ∃ v w, Split (monomial m a) (monomial n b) v w := by
  have he (z : ℂ) (hz : ‖z‖ = 1) (i : ℕ) : z^i * conj z ^ i = 1 := by
    rw [← mul_pow,Complex.mul_conj, Complex.normSq_eq_norm_sq,hz]
    simp
  rcases le_or_gt m n with h|h
  · refine ⟨monomial (n-m) (b*conj a),0,eval_zero,fun z hz => ?_⟩
    simp only [eval_monomial,eval_zero,map_mul,map_pow,starRingEnd_self_apply]
    rw [show conj z ^ n = conj z ^ (n-m) * conj z ^ m by
      rw [← pow_add, Nat.sub_add_cancel h]]
    linear_combination -a * conj b * conj z ^ (n-m) * he z hz m
  · refine ⟨0,monomial (m-n) (a*conj b),?_,fun z hz => ?_⟩
    · rw [eval_monomial,zero_pow (Nat.sub_ne_zero_of_lt h),mul_zero]
    simp only [eval_monomial,eval_zero,map_mul,map_pow,map_zero,sub_zero]
    rw [show z ^ m = z ^ (m-n) * z ^ n by rw [← pow_add,Nat.sub_add_cancel h.le]]
    linear_combination -a * conj b * z ^ (m-n) * he z hz n

lemma split_ex (p u : P) : ∃ v w, Split p u v w := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb =>
    obtain ⟨v,w,h1,h2⟩ := ha
    obtain ⟨x,y,h3,h4⟩ := hb
    refine ⟨v+x,w+y,by simp [h1,h3],fun z hz => ?_⟩
    rw [eval_add,h2 z hz,h4 z hz,eval_add,eval_add,map_add]
    ring
  | monomial m a =>
    induction u using Polynomial.induction_on' with
    | add r s hr hs =>
      obtain ⟨v,w,h1,h2⟩ := hr
      obtain ⟨x,y,h3,h4⟩ := hs
      refine ⟨v+x,w+y,by simp [h1,h3],fun z hz => ?_⟩
      rw [eval_add,h2 z hz,h4 z hz,eval_add,eval_add,map_add,map_add]
      ring
    | monomial n b => exact split_mono m n a b

def back (u p : P) := (split_ex p u).choose
def restP (u p : P) := (split_ex p u).choose_spec.choose
lemma split_ok (u p : P) : Split p u (back u p) (restP u p) :=
  (split_ex p u).choose_spec.choose_spec

lemma proj_ok (F : Trio) (u : P) :
    Proj F u (fun i => back u (F i)) (fun i => restP u (F i)) :=
  ⟨fun i => (split_ok u (F i)).1,fun i => (split_ok u (F i)).2⟩

def br (p q : P) := B (ev p * star (ev q))

lemma B_ev (p : P) : B (ev p) = p.eval 0 :=
  p.differentiable.diffContOnCl.circleAverage

lemma br_back (u p q : P) : br (back u p) q = br u (p*q) := by
  obtain ⟨h0,h⟩ := split_ok u p
  have he : B (ev u * star (ev (p*q))) =
      B (star (ev (restP u p*q)) + ev (back u p)*star (ev q)) := by
    apply B_eq
    intro z hz
    simp only [map_mul, star_mul, ContinuousMap.add_apply, ContinuousMap.mul_apply,
      ContinuousMap.star_apply,ev_apply,Complex.star_def,h z hz,map_sub,starRingEnd_self_apply]
    ring
  rw [map_add,av_star,B_ev,eval_mul,h0,zero_mul,map_zero,zero_add] at he
  exact he.symm

lemma br_symm (p q : P) : conj (br p q) = br q p := by
  unfold br B
  rw [← av_star,star_mul,star_star]

lemma br_add (p q w : P) : br (p+q) w = br p w + br q w := by
  simp only [br,map_add,add_mul]
lemma br_add' (p q w : P) : br p (q+w) = br p q + br p w := by
  simp only [br,map_add,star_add,mul_add]
lemma br_sub (p q w : P) : br (p-q) w = br p w - br q w := by
  simp only [br,map_sub,sub_mul]
lemma br_sub' (p q w : P) : br p (q-w) = br p q - br p w := by
  simp only [br,map_sub,star_sub,mul_sub]
lemma br_smul (x : ℂ) (p q : P) : br (x • p) q = x * br p q := by
  simp only [br,map_smul,smul_mul_assoc,smul_eq_mul]
lemma br_smul' (x : ℂ) (p q : P) : br p (x • q) = conj x * br p q := by
  rw [← br_symm,br_smul,map_mul,br_symm]

@[simp] lemma br_zero (p : P) : br 0 p = 0 := by simp [br]
@[simp] lemma br_zero' (p : P) : br p 0 = 0 := by simp [br]
@[simp] lemma br_one (p : P) : br p 1 = p.eval 0 := by simp [br,B_ev]
@[simp] lemma br_one' (p : P) : br 1 p = conj (p.eval 0) := by rw [← br_symm,br_one]

lemma br_X (p : P) (n : ℕ) : br p (X^n) = p.coeff n := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb => rw [br_add,ha,hb,coeff_add]
  | monomial m a =>
    rw [← monomial_one_right_eq_X_pow,br,B_mono,coeff_monomial,map_one,mul_one]

lemma br_ext {p q : P} (h : ∀ w, br p w = br q w) : p = q := by
  ext n
  rw [← br_X,← br_X,h]

lemma br_sq (p : P) : hn p ^ 2 = (br p p).re := B_pos.sq _
lemma br_same (p : P) : br p p = ↑(hn p ^ 2) := by
  apply Complex.ext
  · rw [Complex.ofReal_re,br_sq]
  · have h := congrArg Complex.im (br_symm p p)
    rw [Complex.conj_im] at h
    rw [Complex.ofReal_im]
    linarith

lemma br_norm (p q : P) : ‖br p q‖ ≤ hn p * hn q := by
  refine B_pos.cauchy ?_
  intro z hz
  simp

lemma hn_zero (p : P) : hn p = 0 ↔ p = 0 := by
  constructor
  · intro h
    apply br_ext
    intro q
    rw [br_zero, ← norm_le_zero_iff]
    simpa [h] using br_norm p q
  · rintro rfl
    simp [hn,nrm,qf]

lemma hn_smul (a : ℂ) (p : P) : hn (a • p) = ‖a‖ * hn p := by
  apply (sq_eq_sq₀ (hn_nn _) (mul_nonneg (norm_nonneg _) (hn_nn _))).mp
  rw [br_sq,br_smul,br_smul',← mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    Complex.re_ofReal_mul,mul_pow,br_sq]

lemma hn_tri (p q : P) : hn (p+q) ≤ hn p + hn q := by
  rw [hn,map_add]
  exact B_pos.tri _ _



lemma back_back (f p q : P) : back (back f p) q = back f (p*q) := by
  apply br_ext
  intro w
  rw [br_back,br_back,br_back,mul_assoc]
lemma back_comm (f p q : P) : back (back f p) q = back (back f q) p := by
  rw [back_back,back_back,mul_comm]
lemma back_flip (f p q : P) : br (back f p) q = br (back f q) p := by
  rw [br_back,br_back,mul_comm]
lemma back_adj (f p q : P) : br p (back f q) = br q (back f p) := by
  rw [← br_symm,back_flip,br_symm]
@[simp] lemma back_one (f : P) : back f 1 = f := by
  apply br_ext; intro w;rw [br_back,one_mul]
@[simp] lemma back_zero (f : P) : back f 0 = 0 := by
  apply br_ext; intro w;rw [br_back,zero_mul,br_zero,br_zero']
@[simp] lemma back_zero' (f : P) : back 0 f = 0 := by
  apply br_ext; intro w;rw [br_back,br_zero,br_zero]
lemma back_add (f p q : P) : back f (p+q) = back f p + back f q := by
  apply br_ext;intro w;rw [br_add,br_back,br_back,br_back,add_mul,br_add']
lemma back_sub (f p q : P) : back f (p-q) = back f p - back f q := by
  apply br_ext;intro w;rw [br_sub,br_back,br_back,br_back,sub_mul,br_sub']
lemma back_smul (f : P) (a : ℂ) (p : P) : back f (a • p) = conj a • back f p := by
  apply br_ext;intro w;rw [br_smul,br_back,br_back,smul_mul_assoc,br_smul']
lemma back_lin (f g p : P) : back (f+g) p = back f p + back g p := by
  apply br_ext;intro w;rw [br_add,br_back,br_back,br_back,br_add]
lemma back_scale (a : ℂ) (f p : P) : back (a • f) p = a • back f p := by
  apply br_ext;intro w;rw [br_smul,br_back,br_back,br_smul]
lemma back_diff (f g p : P) : back (f-g) p = back f p - back g p := by
  apply br_ext;intro w;rw [br_sub,br_back,br_back,br_back,br_sub]

lemma back_coeff (f : P) (n m : ℕ) : (back f (X^n)).coeff m = f.coeff (n+m) := by
  rw [←br_X,← br_X,br_back,pow_add]
lemma back_tail (f : P) (n : ℕ) (h : f.natDegree < n) : back f (X^n) = 0 := by
  apply Polynomial.ext
  intro m
  rw [back_coeff,coeff_zero,coeff_eq_zero_of_natDegree_lt (by omega)]
lemma back_small (f p : P) : (back f p).natDegree ≤ f.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n h
  rw [← br_X,back_flip,back_tail f n h,br_zero]

lemma shift_coeff (p : P) (n : ℕ) : (back p X).coeff n = p.coeff (n+1) := by
  simpa [add_comm] using back_coeff p 1 n
lemma left_shift (p : P) : back (X*p) X = p := by
  apply Polynomial.ext;intro n;rw [shift_coeff,coeff_X_mul]
lemma right_shift (p : P) : X * back p X = p - p.eval 0 • (1:P) := by
  apply Polynomial.ext
  intro n
  cases n with
  | zero => simp [coeff_zero_eq_eval_zero]
  | succ n => simp [coeff_X_mul,shift_coeff,coeff_one]

/- For fixed f, back f is A. We first work at scale one. -/

def Rop (f : P) : P →ₗ[ℂ] P where
  toFun p := p + back f (back f p)
  map_add' p q := by simp only [back_add]; abel
  map_smul' c p := by simp only [back_smul,starRingEnd_self_apply,smul_add,RingHom.id_apply]

lemma R_eq (f p : P) : Rop f p = p + back f (back f p) := rfl
lemma R_symm (f p q : P) : br (Rop f p) q = br p (Rop f q) := by
  rw [R_eq,R_eq,br_add,br_add',back_flip f (back f p),back_adj f p]
lemma R_pos (f p : P) : (br (Rop f p) p).re = hn p^2 + hn (back f p)^2 := by
  rw [R_eq,br_add,back_flip f (back f p),Complex.add_re,br_sq,br_sq]
lemma R_inj (f : P) : Function.Injective (Rop f) := by
  intro p q h
  have he : Rop f (p-q) = 0 := by rw [map_sub,h,sub_self]
  have ht := R_pos f (p-q)
  rw [he,br_zero,Complex.zero_re] at ht
  exact sub_eq_zero.mp ((hn_zero _).mp (sq_eq_zero_iff.mp
    (le_antisymm ((le_add_of_nonneg_right (sq_nonneg _)).trans ht.ge) (sq_nonneg _))))

lemma R_surj (f : P) : Function.Surjective (Rop f) := by
  intro p
  let n := f.natDegree+p.natDegree+1
  let D := degreeLT ℂ n
  have hm (u : P) (hu : u.natDegree < n) : u ∈ D :=
    mem_degreeLT.mpr (degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hu))
  have hr : ∀ u ∈ D, Rop f u ∈ D := by
    intro u h
    rw [R_eq]
    exact D.add_mem h (hm _ ((back_small _ _).trans_lt (by unfold n; omega)))
  let g := (Rop f).restrict hr
  have hi : Function.Injective g :=
    fun a b he => Subtype.ext (R_inj f (congrArg Subtype.val he))
  let _ : FiniteDimensional ℂ D := Module.Finite.equiv (degreeLTEquiv ℂ n).symm
  obtain ⟨a,ha⟩ := LinearMap.surjective_of_injective hi ⟨p,hm _ (by unfold n;omega)⟩
  exact ⟨a.val,congrArg Subtype.val ha⟩

def W (f : P) : P →ₗ[ℂ] P :=
  (LinearEquiv.ofBijective (Rop f) ⟨R_inj f,R_surj f⟩).symm.toLinearMap

@[simp] lemma RW (f p : P) : Rop f (W f p) = p :=
  (LinearEquiv.ofBijective (Rop f) ⟨R_inj f,R_surj f⟩).apply_symm_apply p

lemma W_symm (f p q : P) : br (W f p) q = br p (W f q) := by
  simpa using (R_symm f (W f p) (W f q)).symm
lemma W_pos (f p : P) : (br (W f p) p).re = hn (W f p)^2 + hn (back f (W f p))^2 := by
  rw [W_symm]
  simpa using R_pos f (W f p)
lemma W_back (f p : P) : W f (back f p) = back f (W f p) := by
  apply R_inj f
  rw [RW,R_eq,← back_add,← R_eq,RW]
lemma W_error (f p : P) : back f (back f (W f p)) = p - W f p := by
  rw [eq_sub_iff_add_eq,add_comm,← R_eq,RW]
lemma sq_cancel {x y : ℝ} (hy : 0 ≤ y) (h : x^2 ≤ x*y) : x ≤ y := by
  rcases le_or_gt x 0 with hx|hx
  · exact hx.trans hy
  rw [sq] at h
  exact le_of_mul_le_mul_left h hx
lemma W_bound (f p : P) : hn (W f p) ≤ hn p := by
  have h := (Complex.re_le_norm _).trans (br_norm (W f p) p)
  rw [W_pos] at h
  exact sq_cancel (hn_nn _) ((le_add_of_nonneg_right (sq_nonneg _)).trans h)

/- The normalized first column of W and its Hankel image. -/

variable {p q f₀ : P} {β : ℝ}

structure Symb (f p q : P) (β : ℝ) : Prop where
  pos : 0 < β
  p0 : p.eval 0 = β
  wp : W f 1 = (β:ℂ) • p
  aq : back f p = q

lemma symb_ex (f : P) : ∃ p q β, Symb f p q β := by
  have he : W f 1 ≠ 0 := fun h => one_ne_zero (α := P) (by simpa [h] using (RW f 1).symm)
  have hp : 0 < hn (W f 1) := lt_of_le_of_ne (hn_nn _) (Ne.symm (mt (hn_zero _).mp he))
  have hr : 0 < (br (W f 1) 1).re := by rw [W_pos];positivity
  let b := Real.sqrt (br (W f 1) 1).re
  have hb : 0 < b := Real.sqrt_pos.mpr hr
  have hb' : (b:ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have hx : (W f 1).eval 0 = (b:ℂ)^2 := by
    rw [←br_one, ← Complex.ofReal_pow, show b^2 = _ from Real.sq_sqrt hr.le]
    apply Complex.ext
    · simp
    · have ht := congrArg Complex.im ((br_symm (W f 1) 1).trans (W_symm f 1 1).symm)
      rw [Complex.conj_im] at ht
      rw [Complex.ofReal_im];linarith
  let p := (b:ℂ)⁻¹ • W f 1
  refine ⟨p,back f p,b,hb,?_,?_,rfl⟩
  · rw [show p = (b:ℂ)⁻¹ • W f 1 from rfl,eval_smul,smul_eq_mul,hx];field_simp
  · exact (smul_inv_smul₀ hb' _).symm

lemma Symb.rp (h : Symb f₀ p q β) : Rop f₀ p = (β:ℂ)⁻¹ • (1:P) := by
  have hb : (β:ℂ) ≠ 0 := by exact_mod_cast h.pos.ne'
  have he : p = (β:ℂ)⁻¹ • W f₀ 1 := by rw [h.wp,inv_smul_smul₀ hb]
  rw [he,map_smul,RW]
lemma Symb.rq (h : Symb f₀ p q β) : Rop f₀ q = (β:ℂ)⁻¹ • f₀ := by
  rw [← h.aq,R_eq,←back_add,← R_eq,h.rp,back_smul,back_one,map_inv₀,Complex.conj_ofReal]
lemma Symb.bq (h : Symb f₀ p q β) : back f₀ q = (β:ℂ)⁻¹ • (1:P) - p := by
  rw [← h.rp,R_eq,h.aq,add_sub_cancel_left]
lemma Symb.q0 (h : Symb f₀ p q β) : br q f₀ = (β:ℂ)⁻¹ - β := by
  rw [← br_symm,←back_one f₀,back_flip,br_one,h.bq,eval_sub,eval_smul,
    eval_one,smul_eq_mul,mul_one,h.p0,map_sub,map_inv₀,Complex.conj_ofReal]
lemma Symb.wf (h : Symb f₀ p q β) : W f₀ f₀ = (β:ℂ) • q := by
  simpa only [back_one,h.wp,back_smul,Complex.conj_ofReal,h.aq] using W_back f₀ 1

lemma R_shift (f u : P) : back (Rop f (X*u)) X = Rop f u - br u f • f := by
  rw [R_eq,back_lin,left_shift,back_comm f _ X,back_back,mul_comm X u,← back_back f u X,right_shift,
    back_sub,back_smul,back_one,← br_one,back_flip,back_one,br_symm,R_eq]
  abel

lemma shift_eq {u v p : P} (h : back u X = back v X) (hp : p.eval 0 ≠ 0)
    (hb : br u p = br v p) : u = v := by
  have hz : u-v = (u-v).eval 0 • (1:P) := by
    have he := right_shift (u-v)
    rw [back_diff,h,sub_self,mul_zero] at he
    exact sub_eq_zero.mp he.symm
  have he : br (u-v) p = 0 := by rw [br_sub,hb,sub_self]
  rw [hz,br_smul,br_one',mul_eq_zero] at he
  have h0 := he.resolve_right (by simpa using hp)
  rw [h0,zero_smul] at hz
  exact sub_eq_zero.mp hz

lemma Symb.tail (h : Symb f₀ p q β) :
    back (Rop f₀ (X*q)) X = (β:ℂ) • f₀ := by
  rw [R_shift,h.rq,h.q0,← sub_smul,sub_sub_cancel]

lemma Symb.disp (h : Symb f₀ p q β) (u : P) :
    W f₀ u = X * W f₀ (back u X) + br u p • p + br u (X*q) • (X*q) := by
  apply R_inj f₀
  rw [RW]
  have hp : (β:ℂ) ≠ 0 := by exact_mod_cast h.pos.ne'
  refine shift_eq (p := p) ?_ (by rw [h.p0];exact hp) ?_
  · rw [map_add,map_add,map_smul,map_smul,back_lin,back_lin,R_shift,RW,
      back_scale,back_scale,h.tail,h.rp,back_scale,W_symm,h.wf,br_smul',
      Complex.conj_ofReal,← br_back u X q]
    have he : back 1 X = 0 := by simpa using back_tail 1 1 (by simp)
    rw [he,smul_zero,smul_zero,add_zero,smul_smul, mul_comm (br (back u X) q)]
    abel
  · rw [R_symm,h.rp,br_smul',map_inv₀,Complex.conj_ofReal,br_one,
      eval_add,eval_add,eval_smul,eval_smul,eval_mul,eval_mul,eval_X,h.p0]
    simp only [smul_eq_mul,zero_mul,mul_zero,zero_add,add_zero]
    field_simp

/- Iterating the shift displacement gives the Toeplitz identity. -/

lemma mul_disp (p u : P) :
    p * back u p = X * (p * back (back u X) p) + br u p • p := by
  rw [back_comm u X p, ← mul_assoc, mul_comm X p, mul_assoc, right_shift,← br_one,
    back_flip u p,back_one,mul_sub,mul_smul_comm,mul_one,sub_add_cancel]

lemma Symb.toe (h : Symb f₀ p q β) (u : P) :
    W f₀ u = p * back u p + X*q * back u (X*q) := by
  have aux (n : ℕ) :
      W f₀ (X^n) = p * back (X^n) p + X*q * back (X^n) (X*q) := by
    induction n with
    | zero =>
      rw [pow_zero,h.disp,mul_disp p 1,mul_disp (X*q) 1]
      have he : back 1 X = 0 := by simpa using back_tail 1 1 (by simp)
      simp [he]
    | succ n ih =>
      rw [pow_succ',h.disp,mul_disp p (X * X^n),mul_disp (X*q) (X * X^n),left_shift,ih]
      ring
  induction u using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add,ha,hb,back_lin,back_lin];ring
  | monomial m a =>
    rw [← C_mul_X_pow_eq_monomial, C_mul',map_smul,aux,back_scale,back_scale,
      smul_add,mul_smul_comm,mul_smul_comm]

lemma Symb.energy (h : Symb f₀ p q β) (u : P) :
    (br (W f₀ u) u).re = hn (back u p)^2 + hn (back u (X*q))^2 := by
  rw [h.toe,←br_symm,br_add',← br_back,← br_back,br_same,br_same,
    map_add,Complex.conj_ofReal,Complex.conj_ofReal,Complex.add_re,
    Complex.ofReal_re,Complex.ofReal_re]

lemma back_pow_ev (p : P) :
    ∀ᶠ n : ℕ in atTop, ∀ z : ℂ, ‖z‖ = 1 →
    (back (X^n) p).eval z = z^n * conj (p.eval z) := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb =>
    filter_upwards [ha,hb] with n h1 h2 z hz
    rw [back_add,eval_add,h1 _ hz,h2 _ hz,eval_add,map_add,mul_add]
  | monomial m a =>
    filter_upwards [eventually_ge_atTop m] with n hn z hz
    have he : back (X^n) (X^m) = X^(n-m) := by
      apply Polynomial.ext
      intro i
      rw [back_coeff,coeff_X_pow,coeff_X_pow]
      split_ifs <;> first | rfl | omega
    rw [eval_monomial,← C_mul_X_pow_eq_monomial,C_mul',back_smul,he,
      eval_smul,eval_pow,eval_X,smul_eq_mul,map_mul,map_pow]
    have hh : z^m * conj z ^ m = 1 := by
      rw [← mul_pow,Complex.mul_conj, Complex.normSq_eq_norm_sq,hz]
      simp
    rw [show z^n = z^(n-m)*z^m by rw [← pow_add,Nat.sub_add_cancel hn]]
    linear_combination -conj a * z^(n-m) * hh

lemma Symb.boundary (h : Symb f₀ p q β) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖p.eval z‖^2 + ‖(X*q).eval z‖^2 = 1 := by
  obtain ⟨n,h1,h2,h3⟩ := ((back_pow_ev p).and
    ((back_pow_ev (X*q)).and (eventually_gt_atTop f₀.natDegree))).exists
  have he : W f₀ (X^n) = X^n := by
    apply R_inj f₀
    rw [RW,R_eq,back_tail _ n h3,back_zero,add_zero]
  have e := congrArg (eval z) ((h.toe (X^n)).symm.trans he)
  rw [eval_add,eval_mul,eval_mul,h1 z hz,h2 z hz,eval_pow,eval_X] at e
  have h0 : z ≠ 0 := norm_ne_zero_iff.mp (hz.trans_ne one_ne_zero)
  have hh : p.eval z * conj (p.eval z) + (X*q).eval z * conj ((X*q).eval z) = 1 := by
    apply mul_right_cancel₀ (pow_ne_zero n h0)
    linear_combination e
  rw [Complex.mul_conj,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_add] at hh
  exact_mod_cast hh

/- Polynomial representative for evaluation after applying A. -/

lemma max_poly (p : P) {A : ℝ} (h : ∀ z : ℂ, ‖z‖ = 1 → ‖p.eval z‖ ≤ A)
    (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖p.eval z‖ ≤ A := by
  apply Complex.norm_le_of_forall_mem_frontier_norm_le (Metric.isBounded_ball (x := (0:ℂ)) (r := 1))
    p.differentiable.diffContOnCl
  · rw [frontier_ball _ (by norm_num : (1:ℝ) ≠ 0)]
    exact fun w hw => h w (by simpa [Metric.mem_sphere] using hw)
  · rw [closure_ball _ (by norm_num : (1:ℝ) ≠ 0)]
    simpa [Metric.mem_closedBall] using hz

lemma Symb.s1 (h : Symb f₀ p q β) : Schur p :=
  max_poly _ fun z hz => le_of_sq_le_sq (by rw [one_pow,← h.boundary hz];exact le_add_of_nonneg_right (sq_nonneg _)) zero_le_one
lemma Symb.s2 (h : Symb f₀ p q β) : Schur (X*q) :=
  max_poly _ fun z hz => le_of_sq_le_sq (by rw [one_pow,← h.boundary hz];exact le_add_of_nonneg_left (sq_nonneg _)) zero_le_one

lemma br_shift (u v : P) : br (X*u) v = br u (back v X) := by
  rw [← br_symm, ← br_back,br_symm]

lemma eval_shift (u : P) (a : ℂ) : a * (back u X).eval a = u.eval a - u.eval 0 := by
  have h := congrArg (eval a) (right_shift u)
  simpa only [eval_mul,eval_X,eval_sub,eval_smul,smul_eq_mul,eval_one,mul_one] using h

lemma rep_ex (f : P) (a : ℂ) : ∃ r : P, ∀ u : P, br r u = (back f u).eval a := by
  let g := fun n => (back f (X^n)).eval a
  let r := ∑ i ∈ Finset.range (f.natDegree+1), monomial i (g i)
  have h (n : ℕ) : r.coeff n = g n := by
    by_cases hn : n < f.natDegree+1
    · simp [r,finsetSum_coeff,coeff_monomial,Finset.mem_range,hn]
    · simp [r,finsetSum_coeff,coeff_monomial,Finset.mem_range,hn,g,
        back_tail f n (by omega)]
  refine ⟨r, fun u => ?_⟩
  induction u using Polynomial.induction_on' with
  | add p q hp hq => rw [br_add',hp,hq,back_add,eval_add]
  | monomial m b =>
    rw [← C_mul_X_pow_eq_monomial,C_mul',br_smul',br_X,h,back_smul,eval_smul,smul_eq_mul]

def D (f : P) (a : ℂ) := -(W f (rep_ex f a).choose)
lemma br_D (f u : P) (a : ℂ) : br (D f a) u = -(back f (W f u)).eval a := by
  have neg (v : P) : br (-v) u = -br v u := by
    simpa using br_sub 0 v u
  rw [D,neg,W_symm,(rep_ex f a).choose_spec]

lemma br_AD (f u : P) (a : ℂ) :
    br u (back f (D f a)) = (W f u).eval a - u.eval a := by
  rw [back_adj,br_D,W_back,W_error,eval_sub]
  simp

lemma shiftA (f u : P) : back f (X*u) = back (back f u) X := by rw [back_back,mul_comm]

lemma Symb.D_id (h : Symb f₀ p q β) (a : ℂ) :
    X * D f₀ a - a • D f₀ a = (X*q).eval a • p - p.eval a • (X*q) := by
  apply br_ext
  intro u
  rw [br_sub,br_shift,br_smul,br_sub,br_smul,br_smul,br_D,br_D,h.disp u,
    back_add,back_add,shiftA,back_smul,back_smul,h.aq,shiftA,h.bq,
    back_diff,back_scale,br_symm,br_symm]
  have he : back 1 X = 0 := by simpa using back_tail 1 1 (by simp)
  have h0 : (back f₀ (W f₀ (back u X))).eval 0 = (β:ℂ) * br (X*q) u := by
    rw [← br_one,back_flip,back_one,← W_symm,h.wf,br_smul,br_shift]
  rw [he,smul_zero,zero_sub,eval_add,eval_add,eval_smul,eval_smul,eval_neg,
    eval_mul,eval_X,smul_eq_mul,smul_eq_mul]
  have e := eval_shift (back f₀ (W f₀ (back u X))) a
  rw [h0] at e
  have e' := eval_shift p a
  rw [h.p0] at e'
  linear_combination e - br (X*q) u * e'

def distD (a : ℂ) : ℝ := 1-‖a‖^2
lemma distD_pos {a : ℂ} (ha : ‖a‖ < 1) : 0 < distD a := by
  exact sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) ha (by decide))
lemma distD_le (a : ℂ) : distD a ≤ 1 := sub_le_self _ (sq_nonneg _)
lemma Symb.D_bound (h : Symb f₀ p q β) {a : ℂ} (ha : ‖a‖ < 1) :
    Small (ev ((↑(distD a) : ℂ) • D f₀ a)) 4 := by
  apply max_poly
  intro z hz
  have he : (z-a)*(D f₀ a).eval z = (X*q).eval a * p.eval z - p.eval a * (X*q).eval z := by
    have ht := congrArg (eval z) (h.D_id a)
    simpa only [eval_sub,eval_mul,eval_X,eval_smul,smul_eq_mul,sub_mul] using ht
  have hl : distD a ≤ 2*‖z-a‖ := by
    unfold distD
    linarith only [hz,norm_sub_norm_le z a,sq_nonneg (1-‖a‖)]
  rw [eval_smul,smul_eq_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (distD_pos ha)]
  refine (mul_le_mul_of_nonneg_right hl (norm_nonneg _)).trans ?_
  rw [mul_assoc,←norm_mul,he]
  have hb := mul_le_mul (h.s2 a ha.le) (h.s1 z hz.le) (norm_nonneg _) zero_le_one
  have hc := mul_le_mul (h.s1 a ha.le) (h.s2 z hz.le) (norm_nonneg _) zero_le_one
  have hh := norm_sub_le ((X*q).eval a * p.eval z) (p.eval a * (X*q).eval z)
  rw [norm_mul,norm_mul] at hh
  linarith only [hh,hb,hc]

lemma hn_shift (p : P) : hn p ^ 2 = ‖p.eval 0‖^2 + hn (back p X)^2 := by
  have he : br (back p X) (back p X) = br p p - p.eval 0 * conj (p.eval 0) := by
    rw [br_back,right_shift,br_sub',br_smul',br_one,mul_comm]
  rw [br_sq,br_sq,he,Complex.sub_re,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_re]
  ring

def radD (a : ℂ) := Real.sqrt (distD a)
lemma rad_pos {a : ℂ} (ha : ‖a‖ < 1) : 0 < radD a :=
  Real.sqrt_pos.mpr (distD_pos ha)
lemma rad_sq {a : ℂ} (ha : ‖a‖ < 1) : radD a ^ 2 = distD a :=
  Real.sq_sqrt (distD_pos ha).le

lemma eval_bound (u : P) {a : ℂ} (ha : ‖a‖ < 1) :
    radD a * ‖u.eval a‖ ≤ hn u := by
  have hr := (rad_pos ha).le
  have eq : radD a ^ 2 + ‖a‖^2 = 1 := by rw [rad_sq ha,distD,sub_add_cancel]
  have aux (n : ℕ) (p : P) (hp : ∀ i, n ≤ i → p.coeff i = 0) :
      radD a * ‖p.eval a‖ ≤ hn p := by
    induction n generalizing p with
    | zero =>
      have he : p = 0 := Polynomial.ext fun i => by rw [hp i (by omega),coeff_zero]
      rw [he,eval_zero,norm_zero,mul_zero]
      exact hn_nn _
    | succ n ih =>
      have hi := ih (back p X) fun i h => by rw [shift_coeff,hp _ (by omega)]
      calc
        _ = radD a * ‖p.eval 0 + a * (back p X).eval a‖ := by rw [eval_shift];congr 2;ring
        _ ≤ radD a * (‖p.eval 0‖ + ‖a‖ * ‖(back p X).eval a‖) := by
          rw [← norm_mul];gcongr;exact norm_add_le _ _
        _ ≤ radD a * ‖p.eval 0‖ + ‖a‖ * hn (back p X) := by
          linarith only [mul_le_mul_of_nonneg_left hi (norm_nonneg a)]
        _ ≤ hn p := by
          apply le_of_sq_le_sq _ (hn_nn _)
          rw [hn_shift]
          linarith only [sq_nonneg (radD a * hn (back p X) - ‖a‖ * ‖p.eval 0‖),
            congrArg (fun x => x * (‖p.eval 0‖^2 + hn (back p X)^2)) eq]
  exact aux (u.natDegree+1) u fun i h => coeff_eq_zero_of_natDegree_lt (by omega)

lemma self_est (p : P) {K : ℝ} (hK : 0 ≤ K) (h : ‖br p p‖ ≤ K * hn p) : hn p ≤ K := by
  rw [br_same,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),pow_two] at h
  rcases (hn_nn p).eq_or_lt with he|he
  · exact he.ge.trans hK
  exact le_of_mul_le_mul_right h he
lemma Schur.back_le' {p : P} (h : Schur p) (u : P) : hn (back u p) ≤ hn u := by
  apply self_est _ (hn_nn _)
  rw [br_back]
  exact (br_norm _ _).trans (mul_le_mul_of_nonneg_left (h.mul _) (hn_nn _))





lemma back_swap_bound (u p : P) {M : ℝ} (hM : 0 ≤ M) (hu : Small (ev u) M) :
    hn (back u p) ≤ M * hn p := by
  have aux : ‖br (back u p) (back u p)‖ ≤ M * hn p * hn (back u p) := by
    rw [br_back,br,map_mul ev,star_mul,←mul_assoc]
    refine B_pos.cs (u := ev p) (v := ev (back u p)) hM ?_
    intro z hz
    simp only [ContinuousMap.mul_apply,norm_mul,ContinuousMap.star_apply,norm_star]
    calc
      _ = ‖ev u z‖ * (‖ev p z‖ * ‖ev (back u p) z‖) := by ring
      _ ≤ M * (‖ev p z‖ * ‖ev (back u p) z‖) := mul_le_mul_of_nonneg_right
        (hu z (le_of_eq hz)) (by positivity)
      _ = _ := by ring
  exact self_est _ (mul_nonneg hM (hn_nn p)) aux

/- Abstract hypotheses and the near-kernel test. -/

structure Test (N : P → ℝ) (c L C : ℝ) : Prop where
  cp : 0 < c
  lp : 0 < L
  bound : ∀ f r, Small (ev r) 4 → N (back f r) ≤ C * N f
  pos : ∀ f, 0 ≤ N f
  scale : ∀ t : ℝ, 0 < t → ∀ f, N ((t:ℂ) • f) = t*N f
  sign : ∀ f r, N f ^2 + N r ^2 ≤ N (f+r)^2 ∨ N f ^2 + N r ^2 ≤ N (f-r)^2
  witness : ∀ (v : P) (a : ℂ), ‖a‖ < 1 → ∃ u, hn u ≤ L ∧
    c ≤ radD a * ‖u.eval a‖ ∧ ‖br u v‖ ≤ N v

variable {a₀ : ℂ} {τ : ℝ} {N : P → ℝ} {c₀ L₀ C₀ : ℝ}

lemma Symb.eval_bound' (h : Symb f₀ p q β) (ha : ‖a₀‖ < 1)
    (hp : ‖p.eval a₀‖ ≤ τ) (hq : ‖(X*q).eval a₀‖ ≤ τ) (u : P) :
    radD a₀ * ‖(W f₀ u).eval a₀‖ ≤ 2*τ*hn u := by
  have ht := (norm_nonneg _).trans hp
  have hr := (rad_pos ha).le
  rw [h.toe,eval_add,eval_mul,eval_mul]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hr).trans ?_
  rw [norm_mul,norm_mul,mul_add]
  have h1 := (eval_bound (back u p) ha).trans (h.s1.back_le' _)
  have h2 := (eval_bound (back u (X*q)) ha).trans (h.s2.back_le' _)
  linarith only [mul_le_mul hp h1 (mul_nonneg hr (norm_nonneg _)) ht,
    mul_le_mul hq h2 (mul_nonneg hr (norm_nonneg _)) ht]

def testPoly (f m : P) (a : ℂ) := m * ((↑(distD a) : ℂ) • D f a)

lemma test_eq (f m u : P) (a : ℂ) :
    br u (back f (testPoly f m a)) =
      (↑(distD a) : ℂ) * ((W f (m*u)).eval a - m.eval a * u.eval a) := by
  rw [testPoly,mul_comm,← back_back,back_smul,back_scale,br_smul',starRingEnd_self_apply,
    ← br_symm (back _ _) u,br_back,br_symm,br_AD,eval_mul]

lemma Test.hit (T : Test N c₀ L₀ C₀) (h : Symb f₀ p q β) (ha : ‖a₀‖ < 1)
    (hp : ‖p.eval a₀‖ ≤ τ) (hq : ‖(X*q).eval a₀‖ ≤ τ) (ht : 2*τ*L₀ ≤ c₀/512)
    {m : P} (hm : Schur m) (hma : 1/256 ≤ ‖m.eval a₀‖) :
    c₀/512 * radD a₀ ≤ N (back f₀ (testPoly f₀ m a₀)) := by
  obtain ⟨u,hu,hua,hv⟩ := T.witness (back f₀ (testPoly f₀ m a₀)) a₀ ha
  apply le_trans _ hv
  rw [test_eq,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (distD_pos ha),
    ← rad_sq ha,pow_two,mul_assoc,mul_comm (c₀/512)]
  refine mul_le_mul_of_nonneg_left ?_ (rad_pos ha).le
  have h1 := (h.eval_bound' ha hp hq (m*u)).trans
    ((mul_le_mul_of_nonneg_left ((hm.mul u).trans hu)
      (mul_nonneg (by norm_num) ((norm_nonneg _).trans hp))).trans ht)
  have h2 := mul_le_mul hma hua T.cp.le (norm_nonneg _)
  have h3 := norm_sub_norm_le (m.eval a₀*u.eval a₀) ((W f₀ (m*u)).eval a₀)
  rw [norm_mul,norm_sub_rev] at h3
  linarith only [h1,h2,mul_le_mul_of_nonneg_left h3 (rad_pos ha).le]

/- Finite geometric polynomials localize a test while preserving the bound on the signed sum. -/

lemma disk_diff (z : ℂ) (r : ℝ) :
    ‖z-(r:ℂ)‖^2 = ‖z‖^2 - 2*r*z.re + r^2 := by
  rw [Complex.sq_norm,Complex.normSq_sub,Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Complex.conj_ofReal,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
  ring

lemma mask_disk {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) {w : ℂ}
    (hw : ‖w‖ ≤ 1-d/2) (n : ℕ) (hn : ‖w^n‖ ≤ d/16) {b : ℂ}
    (he : b*(1-w) = (↑(d/4):ℂ)*(1-w^n)) :
    ‖1-b‖^2+‖b‖^2 ≤ 1 := by
  have hw1 : d/2 ≤ ‖1-w‖ := by linarith [norm_sub_norm_le (1:ℂ) w,norm_one (α := ℂ)]
  have hw2 : ‖1-w‖ ≤ 2 := by linarith [norm_sub_le (1:ℂ) w,norm_one (α := ℂ)]
  have hw3 : d/2 ≤ (1-w).re := by rw [Complex.sub_re,Complex.one_re];linarith [Complex.re_le_norm w]
  have hx : ‖(1-w)-(↑(d/2):ℂ)‖ ≤ ‖1-w‖ - d^2/16 := by
    apply le_of_sq_le_sq
    · rw [disk_diff]
      linarith only [sq_nonneg (d^2/16),mul_le_mul_of_nonneg_left hw3 hd.le,
        mul_le_mul_of_nonneg_left hw2 (sq_nonneg d)]
    · linarith only [hw1,hd,mul_le_mul_of_nonneg_left hd1 hd.le]
  have hm : ‖1-2*b‖ ≤ 1 := by
    apply le_of_mul_le_mul_right _ (show 0 < ‖1-w‖ by linarith)
    rw [one_mul,← norm_mul,sub_mul,one_mul,mul_assoc,he,
      show 1-w-2*((↑(d/4):ℂ)*(1-w^n)) = 1-w-(↑(d/2):ℂ) + (↑(d/2):ℂ)*w^n
        by push_cast;ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < d/2)]
    linarith only [hx,mul_le_mul_of_nonneg_left hn hd.le,sq_nonneg d]
  have hy := pow_le_pow_left₀ (norm_nonneg _) hm 2
  rw [show 1-2*b = -( (2:ℂ)*b - (↑(1:ℝ):ℂ)) by push_cast;ring,norm_neg,disk_diff,
    norm_mul,Complex.mul_re] at hy
  norm_num at hy
  rw [show 1-b = -(b - (↑(1:ℝ):ℂ)) by push_cast;ring,norm_neg,disk_diff]
  linarith only [hy]

def peak (a : ℂ) (n : ℕ) : P :=
  (↑(distD a/4):ℂ) • ∑ i ∈ Finset.range n, (C (conj a)*X)^i

lemma peak_eq (a z : ℂ) (n : ℕ) :
    (peak a n).eval z * (1-conj a*z) = (↑(distD a/4):ℂ)*(1-(conj a*z)^n) := by
  rw [peak,eval_smul,smul_eq_mul,eval_finsetSum]
  simp only [eval_pow,eval_mul,eval_C,eval_X]
  rw [mul_assoc,geom_sum_mul_neg]

lemma peak_ok {a : ℂ} (ha : ‖a‖ < 1) :
    ∃ b : P, 1/8 ≤ ‖b.eval a‖ ∧ ‖b.eval 0‖ ≤ distD a ∧
      ∀ z : ℂ, ‖z‖ ≤ 1 → ‖1-b.eval z‖^2+‖b.eval z‖^2 ≤ 1 := by
  have hd := distD_pos ha
  have hd1 := distD_le a
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (show 0 < distD a/16 by positivity) ha
  let n := k+1
  have he (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖(conj a*z)^n‖ ≤ distD a/16 := by
    rw [norm_pow,norm_mul,Complex.norm_conj]
    exact (pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right (norm_nonneg a) hz) n).trans
      ((pow_le_pow_of_le_one (norm_nonneg _) ha.le (by unfold n;omega)).trans hk.le)
  refine ⟨peak a n,?_,?_,fun z hz => mask_disk hd hd1 ?_ n (he z hz) (peak_eq a z n)⟩
  · have hh := congrArg norm (peak_eq a a n)
    have eq : 1-conj a*a = (↑(distD a):ℂ) := by
      rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,distD]
      push_cast;ring
    rw [norm_mul,eq,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
      Real.norm_eq_abs,abs_of_pos hd,abs_of_pos (by positivity : 0 < distD a/4)] at hh
    have h0 := norm_sub_norm_le (1:ℂ) ((conj a*a)^n)
    rw [norm_one] at h0
    apply le_of_mul_le_mul_right _ hd
    linarith only [hh,mul_le_mul_of_nonneg_left (show (1:ℝ)/2 ≤ ‖1-(conj a*a)^n‖ by
      linarith [he a ha.le]) hd.le]
  · have hh := peak_eq a 0 n
    simp only [mul_zero,zero_pow (show n ≠ 0 by unfold n;omega),sub_zero,mul_one] at hh
    rw [hh,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < distD a/4)]
    linarith
  · rw [norm_mul,Complex.norm_conj]
    apply (mul_le_of_le_one_right (norm_nonneg _) hz).trans
    unfold distD
    linarith only [sq_nonneg (1-‖a‖)]

/- The unused pointwise budget is measured by the square modulus of the product b. -/

structure Fit (b r : P) : Prop where
  sch : Schur b
  rr : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖r.eval z‖ ≤ 4*(1-‖b.eval z‖^2)

lemma fit_start : Fit 1 0 := ⟨by intro z hz; simp,by intro z hz; simp⟩

def mass (b : P) := 1 - (b.eval 0).re

variable {b₀ r₀ : P}
lemma Fit.nn (h : Fit b₀ r₀) : 0 ≤ mass b₀ :=
  sub_nonneg.mpr ((Complex.re_le_norm _).trans (h.sch 0 (by simp)))
lemma Fit.small (h : Fit b₀ r₀) : Small (ev r₀) 4 := by
  intro z hz
  exact (h.rr _ hz).trans (by linarith only [sq_nonneg ‖b₀.eval z‖])

lemma Fit.defect (h : Fit b₀ r₀) : hn (1-b₀)^2 ≤ 2*mass b₀ := by
  have he : hn b₀ ≤ hn 1 := by simpa using h.sch.mul 1
  have he' : hn b₀^2 ≤ 1 := by
    have ht := pow_le_pow_left₀ (hn_nn _) he 2
    simpa [br_sq] using ht
  rw [br_sq,br_sub,br_sub',br_sub',br_one,br_one,br_one',
    Complex.sub_re,Complex.sub_re,Complex.sub_re,eval_one,Complex.one_re,
    Complex.conj_re,← br_sq]
  unfold mass
  linarith

def gain (c : ℝ) := (c/512)^2/2
lemma gain_pos (T : Test N c₀ L₀ C₀) : 0 < gain c₀ := by
  have := T.cp;unfold gain;positivity

def score (N : P → ℝ) (c : ℝ) (f b r : P) := N (back f r)^2 - gain c * mass b

lemma Fit.upper (h : Fit b₀ r₀) (T : Test N c₀ L₀ C₀) (f : P) :
    score N c₀ f b₀ r₀ ≤ (C₀*N f)^2 := by
  exact (sub_le_self _ (mul_nonneg (gain_pos T).le h.nn)).trans
    (pow_le_pow_left₀ (T.pos _) (T.bound f r₀ h.small) 2)

lemma Fit.bump (fit : Fit b₀ r₀) (T : Test N c₀ L₀ C₀) (h : Symb f₀ p q β)
    (ha : ‖a₀‖ < 1) (hp : ‖p.eval a₀‖ ≤ τ) (hq : ‖(X*q).eval a₀‖ ≤ τ)
    (ht : 2*τ*L₀ ≤ c₀/512) (hb : 1/2 ≤ ‖b₀.eval a₀‖) :
    ∃ b r, Fit b r ∧ score N c₀ f₀ b₀ r₀ + gain c₀ * distD a₀ ≤ score N c₀ f₀ b r := by
  obtain ⟨w,hw,h0,hwz⟩ := peak_ok ha
  let b := b₀ * (1-w)
  let m := (b₀*w)^2
  let U := testPoly f₀ m a₀
  have he (z : ℂ) (hz : ‖z‖ ≤ 1) :
      ‖b.eval z‖^2 + ‖m.eval z‖ ≤ ‖b₀.eval z‖^2 := by
    simp only [b,m,eval_pow,eval_mul,eval_sub,eval_one,norm_mul,norm_pow,mul_pow]
    linarith only [mul_le_mul_of_nonneg_left (hwz z hz) (sq_nonneg ‖b₀.eval z‖)]
  have hl (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖b.eval z‖^2 + ‖m.eval z‖ ≤ 1 :=
    (he z hz).trans (by simpa using pow_le_pow_left₀ (norm_nonneg _) (fit.sch z hz) 2)
  have bs : Schur b := fun z hz => le_of_sq_le_sq (by linarith only [hl z hz,norm_nonneg (m.eval z)]) zero_le_one
  have ms : Schur m := fun z hz => by linarith [hl z hz,sq_nonneg ‖b.eval z‖]
  have ma : 1/256 ≤ ‖m.eval a₀‖ := by
    unfold m
    rw [eval_pow,eval_mul,norm_pow,norm_mul]
    have ht' := mul_le_mul hb hw (by norm_num) (norm_nonneg _)
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) ht' 2)
  have hn := T.hit h ha hp hq ht ms ma
  have hN : 2 * gain c₀ * distD a₀ ≤ N (back f₀ U)^2 := by
    have hc := T.cp
    have hdr := rad_pos ha
    have hsq := pow_le_pow_left₀ (by positivity) hn 2
    rw [mul_pow,rad_sq ha] at hsq
    unfold gain U
    linarith only [hsq]
  have hb0 : mass b ≤ mass b₀ + distD a₀ := by
    have hle : (b₀.eval 0*w.eval 0).re ≤ distD a₀ := (Complex.re_le_norm (b₀.eval 0*w.eval 0)).trans
      (by rw [norm_mul];exact (mul_le_mul (fit.sch _ (by simp)) h0
        (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    unfold mass b
    rw [eval_mul,eval_sub,eval_one,mul_sub,mul_one,Complex.sub_re]
    linarith
  have ht' (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖r₀.eval z‖+‖U.eval z‖ ≤ 4*(1-‖b.eval z‖^2) := by
    have hu : ‖U.eval z‖ ≤ ‖m.eval z‖*4 := by
      rw [show U = m * ((↑(distD a₀):ℂ) • D f₀ a₀) from rfl,eval_mul,norm_mul]
      exact mul_le_mul_of_nonneg_left (h.D_bound ha z hz) (norm_nonneg _)
    linarith only [fit.rr _ hz,hu,he z hz]
  obtain ⟨r,hf,hs⟩ : ∃ r, Fit b r ∧ N (back f₀ r₀)^2 + N (back f₀ U)^2 ≤ N (back f₀ r)^2 := by
    rcases T.sign (back f₀ r₀) (back f₀ U) with hel|hel
    · exact ⟨r₀+U,⟨bs,fun z hz => by rw [eval_add];exact (norm_add_le _ _).trans (ht' z hz)⟩,
        by rw [back_add];exact hel⟩
    · exact ⟨r₀-U,⟨bs,fun z hz => by rw [eval_sub];exact (norm_sub_le _ _).trans (ht' z hz)⟩,
        by rw [back_sub];exact hel⟩
  refine ⟨b,r,hf,?_⟩
  unfold score
  linarith only [hN,hs,mul_le_mul_of_nonneg_left hb0 (gain_pos T).le]

/- Every selected point improves the score by a uniformly positive amount at a fixed scale. -/

def Covers (p q b : P) (τ : ℝ) := ∀ z : ℂ, ‖z‖ ≤ 1 →
  τ ≤ ‖p.eval z‖ ∨ τ ≤ ‖(X*q).eval z‖ ∨ τ ≤ ‖1-b.eval z‖

lemma Symb.gap (h : Symb f₀ p q β) (ht : τ ≤ 1/2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℂ, ‖z‖ ≤ 1 → ‖p.eval z‖ ≤ τ →
      ‖(X*q).eval z‖ ≤ τ → δ ≤ distD z := by
  let S := Metric.closedBall (0:ℂ) 1 ∩ {z | ‖p.eval z‖ ≤ τ} ∩ {z | ‖(X*q).eval z‖ ≤ τ}
  have hs : IsCompact S :=
    ((isCompact_closedBall _ _).inter_right (isClosed_le p.continuous.norm continuous_const)).inter_right
      (isClosed_le (X*q).continuous.norm continuous_const)
  have hp (z : ℂ) (hz : z ∈ S) : 0 < distD z := by
    have hl : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hz.1.1
    apply distD_pos
    by_contra! hf
    have he := h.boundary (hl.antisymm hf)
    have h1 : ‖p.eval z‖ ≤ τ := hz.1.2
    have h2 : ‖(X*q).eval z‖ ≤ τ := hz.2
    linarith only [he,pow_le_pow_left₀ (norm_nonneg _) (h1.trans ht) 2,
      pow_le_pow_left₀ (norm_nonneg _) (h2.trans ht) 2]
  by_cases hn : S.Nonempty
  · obtain ⟨z,hz,hm⟩ := hs.exists_isMinOn hn (show ContinuousOn distD S from (continuous_const.sub (continuous_id.norm.pow 2)).continuousOn)
    exact ⟨_,hp z hz,fun a ha h1 h2 => hm (a := a)
      ⟨⟨by simpa [Metric.mem_closedBall] using ha,h1⟩,h2⟩⟩
  exact ⟨1,one_pos,fun a ha h1 h2 =>
    (hn ⟨a,⟨by simpa [Metric.mem_closedBall] using ha,h1⟩,h2⟩).elim⟩

lemma Fit.cover (fit : Fit b₀ r₀) (T : Test N c₀ L₀ C₀) (h : Symb f₀ p q β)
    (ht : 2*τ*L₀ ≤ c₀/512) (ht' : τ ≤ 1/2) :
    ∃ b r, Fit b r ∧ score N c₀ f₀ b₀ r₀ ≤ score N c₀ f₀ b r ∧ Covers p q b τ := by
  obtain ⟨δ,hd,hg⟩ := h.gap ht'
  have hp := gain_pos T
  by_contra! bad
  have aux (n : ℕ) : ∃ b r, Fit b r ∧
      score N c₀ f₀ b₀ r₀ + (n:ℝ)*(gain c₀*δ) ≤ score N c₀ f₀ b r := by
    induction n with
    | zero => exact ⟨_,_,fit,by simp⟩
    | succ n ih =>
      obtain ⟨b,r,hf,hs⟩ := ih
      have he := bad b r hf ((le_add_of_nonneg_right (by positivity)).trans hs)
      unfold Covers at he
      push Not at he
      obtain ⟨a,ha,h1,h2,h3⟩ := he
      have ht0 := hg a ha h1.le h2.le
      have ha' : ‖a‖ < 1 := by
        by_contra! hn
        exact (not_le.mpr (hd.trans_le ht0)) (sub_nonpos.mpr (one_le_pow₀ hn))
      have hb : 1/2 ≤ ‖b.eval a‖ := by
        have hn := norm_sub_norm_le (1:ℂ) (b.eval a)
        rw [norm_one] at hn
        linarith
      obtain ⟨bb,rr,hh,hh'⟩ := hf.bump T h ha' h1.le h2.le ht hb
      refine ⟨_,_,hh,?_⟩
      push_cast
      linarith only [hs,hh',mul_le_mul_of_nonneg_left ht0 hp.le]
  obtain ⟨n,hn⟩ := exists_nat_gt (((C₀*N f₀)^2-score N c₀ f₀ b₀ r₀)/(gain c₀*δ))
  obtain ⟨b,r,hf,hs⟩ := aux n
  linarith only [hs,hf.upper T f₀,(div_lt_iff₀ (mul_pos hp hd)).mp hn]

/- Use the corona estimate on p, Xq and 1-b, each divided by four. -/

def triple (p q b : P) : Trio :=
  ![(4:ℂ)⁻¹ • p, (4:ℂ)⁻¹ • (X*q), (4:ℂ)⁻¹ • (1-b)]

lemma fit_sub (fit : Fit b₀ r₀) {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖1-b₀.eval z‖ ≤ 2 := by
  exact (norm_sub_le _ _).trans (by rw [norm_one];linarith [fit.sch z hz])

lemma scale4 (p : P) (z : ℂ) : ‖((4:ℂ)⁻¹ • p).eval z‖ = 4⁻¹ * ‖p.eval z‖ := by
  rw [eval_smul,smul_eq_mul,norm_mul,norm_inv]
  norm_num

lemma triple_ok (h : Symb f₀ p q β) (fit : Fit b₀ r₀) :
    ∀ i, Schur (triple p q b₀ i) := by
  intro i z hz
  fin_cases i
  · change ‖((4:ℂ)⁻¹ • p).eval z‖ ≤ 1
    rw [scale4]
    linarith [h.s1 z hz]
  · change ‖((4:ℂ)⁻¹ • (X*q)).eval z‖ ≤ 1
    rw [scale4]
    linarith [h.s2 z hz]
  · change ‖((4:ℂ)⁻¹ • (1-b₀)).eval z‖ ≤ 1
    rw [scale4,eval_sub,eval_one]
    linarith [fit_sub fit hz]

lemma mix_val (f : Trio) (z : ℂ) : mix f f z =
    (↑(‖(f 0).eval z‖^2 + ‖(f 1).eval z‖^2 + ‖(f 2).eval z‖^2) : ℂ) := by
  simp only [mix,Fin.sum_univ_three,ContinuousMap.add_apply,ContinuousMap.mul_apply,
    ContinuousMap.star_apply,ev_apply,Complex.star_def,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,Complex.ofReal_add]

lemma triple_bound (h : Symb f₀ p q β) (fit : Fit b₀ r₀)
    (ht : 0 < τ) (hc : Covers p q b₀ τ) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖1 - mix (triple p q b₀) (triple p q b₀) z‖ ≤ 1 - 4*(τ^2/64) := by
  rw [mix_val, ← Complex.ofReal_one, ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  change |1-(‖((4:ℂ)⁻¹ • p).eval z‖^2 + ‖((4:ℂ)⁻¹ • (X*q)).eval z‖^2 +
    ‖((4:ℂ)⁻¹ • (1-b₀)).eval z‖^2)| ≤ _
  rw [scale4,scale4,scale4,eval_sub,eval_one]
  have hh : ‖p.eval z‖^2+‖(X*q).eval z‖^2+‖1-b₀.eval z‖^2 ≤ 6 := by
    linarith only [pow_le_pow_left₀ (norm_nonneg _) (h.s1 z hz) 2,
      pow_le_pow_left₀ (norm_nonneg _) (h.s2 z hz) 2,
      pow_le_pow_left₀ (norm_nonneg _) (fit_sub fit hz) 2]
  rw [abs_of_nonneg (by linarith only [hh])]
  rcases hc z hz with h1|h1|h1 <;>
    linarith only [pow_le_pow_left₀ ht.le h1 2, sq_nonneg ‖p.eval z‖,sq_nonneg ‖(X*q).eval z‖,
      sq_nonneg ‖1-b₀.eval z‖]

lemma scale4_back (q u : P) : hn (back u ((4:ℂ)⁻¹ • q)) ≤ hn (back u q) := by
  rw [back_smul,hn_smul,Complex.norm_conj,norm_inv]
  norm_num
  linarith [hn_nn (back u q)]

def Kcost (τ : ℝ) := cost (τ^2/64)^2

lemma use_cover (h : Symb f₀ p q β) (fit : Fit b₀ r₀)
    (ht : 0 < τ) (hc : Covers p q b₀ τ) (hu : Small (ev u) 2) :
    hn u ^ 2 ≤ Kcost τ * ((br (W f₀ u) u).re + 8*mass b₀) := by
  let V := (br (W f₀ u) u).re + 8*mass b₀
  have hv : V = hn (back u p)^2 + hn (back u (X*q))^2 + 8*mass b₀ := by
    unfold V;rw [h.energy]
  have hn' := fit.nn
  have hv' : 0 ≤ V := by rw [hv];positivity
  have hx : ∀ i, hn (back u (triple p q b₀ i)) ≤ Real.sqrt V := by
    intro i
    fin_cases i
    · apply (scale4_back p u).trans
      apply Real.le_sqrt_of_sq_le
      rw [hv]
      linarith [sq_nonneg (hn (back u (X*q)))]
    · apply (scale4_back (X*q) u).trans
      apply Real.le_sqrt_of_sq_le
      rw [hv]
      linarith [sq_nonneg (hn (back u p))]
    · apply (scale4_back (1-b₀) u).trans
      apply (back_swap_bound u (1-b₀) (by norm_num) hu).trans
      apply Real.le_sqrt_of_sq_le
      rw [hv]
      linarith only [fit.defect,sq_nonneg (hn (back u p)),sq_nonneg (hn (back u (X*q)))]
  have e := h2_corona (by positivity) (triple_ok h fit) (triple_bound h fit ht hc) (proj_ok _ u) hx
  have e' := pow_le_pow_left₀ (hn_nn _) e 2
  rw [mul_pow,Real.sq_sqrt hv'] at e'
  exact e'

/- Restore the scale. The two resolvents commute. -/

def scaled (f : P) (t : ℝ) : P := (t:ℂ)⁻¹ • f
def Z (f : P) (t : ℝ) := W (scaled f t)
def gapV (f : P) (t : ℝ) : P := 1-Z f t 1
def valB (f : P) (t : ℝ) := (br (Z f t f) f).re

variable {t s : ℝ}
lemma Z_err (f : P) (t : ℝ) (u : P) :
    u - Z f t u = ((t:ℂ)^2)⁻¹ • back f (back f (Z f t u)) := by
  unfold Z
  rw [← W_error]
  unfold scaled
  rw [back_scale,back_scale,back_smul,map_inv₀,Complex.conj_ofReal,smul_smul,
    ← pow_two,inv_pow]

lemma Z_mv (f : P) (t : ℝ) (u : P) :
    Z f t (back f (back f u)) = back f (back f (Z f t u)) := by
  have he (v : P) : Rop (scaled f t) v = v + ((t:ℂ)^2)⁻¹ • back f (back f v) := by
    rw [R_eq,scaled,back_scale,back_scale,back_smul,map_inv₀,Complex.conj_ofReal,
      smul_smul,← pow_two,inv_pow]
  apply R_inj (scaled f t)
  have h := congrArg (fun v => back f (back f v)) (RW (scaled f t) u)
  rw [he] at h
  simp only [back_add,back_smul,starRingEnd_self_apply] at h
  rw [Z,RW,he]
  exact h.symm

lemma Z_comm (f : P) (t s : ℝ) (u : P) : Z f t (Z f s u) = Z f s (Z f t u) := by
  apply R_inj (scaled f t)
  have he (v : P) : Rop (scaled f t) v = v + ((t:ℂ)^2)⁻¹ • back f (back f v) := by
    rw [R_eq,scaled,back_scale,back_scale,back_smul,map_inv₀,Complex.conj_ofReal,
      smul_smul,← pow_two,inv_pow]
  change Rop (scaled f t) (W (scaled f t) _) = _
  rw [RW,he,← Z_mv,← map_smul,← map_add,← he]
  exact congrArg _ (RW (scaled f t) u).symm

lemma Z_err' (f : P) (ht : 0 < t) (u : P) :
    (t:ℂ)^2 • (u - Z f t u) = back f (back f (Z f t u)) := by
  rw [Z_err,smul_inv_smul₀ (pow_ne_zero _ (by exact_mod_cast ht.ne' : (t:ℂ) ≠ 0))]

lemma Z_cross (f : P) (ht : 0 < t) (hs : 0 < s) :
    (s:ℂ)^2 • Z f t (gapV f s) = (t:ℂ)^2 • Z f s (gapV f t) := by
  rw [gapV,gapV,← map_smul,← map_smul,Z_err' f hs,Z_err' f ht,Z_mv,Z_mv,Z_comm]

lemma Z_linear (f : P) (ht : 0 < t) :
    gapV f t = gapV f (2*t) + (3:ℂ) • Z f t (gapV f (2*t)) := by
  have he := Z_cross f ht (show 0 < 2*t by positivity)
  push_cast at he
  have eq : (4:ℂ) • Z f t (gapV f (2*t)) = Z f (2*t) (gapV f t) := by
    apply smul_right_injective P (pow_ne_zero 2 (by exact_mod_cast ht.ne' : (t:ℂ) ≠ 0))
    dsimp only
    rw [smul_smul,←he,show (t:ℂ)^2 * 4 = (2*t)^2 by ring]
  rw [gapV,gapV,map_sub,map_sub,Z_comm] at eq
  unfold gapV
  rw [map_sub,Z_comm f t]
  linear_combination (norm := module) -eq

lemma Z_sym (f : P) (t : ℝ) (u v : P) : br (Z f t u) v = br u (Z f t v) :=
  W_symm _ _ _

lemma Z_back (f : P) (ht : 0 < t) (u : P) :
    Z f t (back f u) = back f (Z f t u) := by
  have h := W_back (scaled f t) u
  unfold scaled at h
  rw [back_scale, map_smul,back_scale] at h
  exact smul_right_injective P (inv_ne_zero (by exact_mod_cast ht.ne' : (t:ℂ) ≠ 0)) h

lemma valB_eq (f : P) (ht : 0 < t) : valB f t = t^2*(br (gapV f t) 1).re := by
  have hh : br ((t:ℂ)^2 • gapV f t) 1 = br (Z f t f) f := by
    rw [gapV,Z_err' f ht,back_flip f (back f _),back_one,←Z_back f ht,back_one,Z_sym]
  rw [br_smul, ← Complex.ofReal_pow] at hh
  rw [valB,← hh,Complex.re_ofReal_mul]

lemma value_diff (f : P) (ht : 0 < t) :
    valB f (2*t) - valB f t = 3*t^2 * (br (gapV f (2*t)) (gapV f t)).re := by
  rw [valB_eq f ht,valB_eq f (by positivity : 0 < 2*t)]
  have he := congrArg (fun v => (br v 1).re) (Z_linear f ht)
  rw [br_add,br_smul,Z_sym,Complex.add_re,Complex.mul_re] at he
  norm_num at he
  conv_rhs => arg 2;arg 1;arg 2;unfold gapV
  rw [br_sub',Complex.sub_re]
  simp only [br_one] at he ⊢
  linear_combination -t^2 * he

lemma Z_norm (f p : P) (t : ℝ) : hn (Z f t p) ≤ hn p := W_bound _ _
lemma Z_pos (f p : P) (t : ℝ) : 0 ≤ (br (Z f t p) p).re := by
  rw [Z,W_pos];positivity

lemma gap_sq (f : P) (ht : 0 < t) :
    hn (gapV f (2*t))^2 ≤ (br (gapV f (2*t)) (gapV f t)).re := by
  conv_rhs => arg 1;arg 2;rw [Z_linear f ht]
  rw [br_add',br_smul',←Z_sym,Complex.add_re,Complex.mul_re]
  rw [br_sq]
  norm_num
  linarith only [Z_pos f (gapV f (2*t)) t]

lemma gap_cmp (f : P) (ht : 0 < t) : hn (gapV f (2*t)) ≤ hn (gapV f t) ∧
    hn (gapV f t) ≤ 4 * hn (gapV f (2*t)) := by
  constructor
  · have he := ((gap_sq f ht).trans (Complex.re_le_norm _)).trans (br_norm _ _)
    exact sq_cancel (hn_nn _) he
  · conv_lhs => rw [Z_linear f ht]
    apply (hn_tri _ _).trans
    rw [hn_smul]
    norm_num
    linarith only [Z_norm f (gapV f (2*t)) t]

lemma val_est (f : P) (ht : 0 < t) :
    (3/16)*(t*hn (gapV f t))^2 ≤ valB f (2*t)-valB f t ∧
    valB f (2*t)-valB f t ≤ 3*(t*hn (gapV f t))^2 := by
  rw [value_diff f ht,mul_pow]
  obtain ⟨h1,h2⟩ := gap_cmp f ht
  constructor
  · have he := pow_le_pow_left₀ (hn_nn _) h2 2
    linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg t),
      mul_le_mul_of_nonneg_left (gap_sq f ht) (sq_nonneg t)]
  · have he := ((Complex.re_le_norm _).trans (br_norm (gapV f (2*t)) (gapV f t))).trans
      (mul_le_mul_of_nonneg_right h1 (hn_nn _))
    linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg t)]

lemma valB_low (f : P) (t : ℝ) : 0 ≤ valB f t := Z_pos _ _ _
lemma valB_high (f : P) (t : ℝ) : valB f t ≤ hn f ^ 2 := by
  rw [pow_two]
  exact ((Complex.re_le_norm _).trans (br_norm _ _)).trans
    (mul_le_mul_of_nonneg_right (Z_norm f f t) (hn_nn f))
lemma valB_small (f : P) (ht : 0 < t) : valB f t ≤ t ^2 := by
  rw [valB_eq f ht,gapV,br_sub,Complex.sub_re,br_one (1:P),eval_one,Complex.one_re]
  linarith only [mul_nonneg (sq_nonneg t) (Z_pos f 1 t)]
lemma valB_large (f : P) (ht : 0 < t) :
    t^2 * (hn f ^2 - valB f t) ≤ hn (back f (back f f))*hn f := by
  have he : t^2 * (hn f ^2 - valB f t) =
      (br (Z f t (back f (back f f))) f).re := by
    rw [Z_mv,← Z_err' f ht,br_smul,← Complex.ofReal_pow,Complex.re_ofReal_mul,
      br_sub,Complex.sub_re,br_sq,valB]
  rw [he]
  exact ((Complex.re_le_norm _).trans (br_norm _ _)).trans
    (mul_le_mul_of_nonneg_right (Z_norm _ _ _) (hn_nn f))

lemma gap_small (f : P) (s : ℝ) : Small (ev (gapV f s)) 2 := by
  obtain ⟨p,q,b,h⟩ := symb_ex (scaled f s)
  have hp := h.s1 0 (by simp)
  rw [h.p0] at hp
  intro z hz
  rw [ev_apply,gapV,Z,h.wp,eval_sub,eval_one,eval_smul,smul_eq_mul]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one,norm_mul]
  linarith [mul_le_mul hp (h.s1 z hz) (norm_nonneg _) zero_le_one]

/- Compare t to Jt. The large fixed J makes the cross term absorbable. -/

lemma cross_est (f : P) {J : ℝ} (hj : 0 < J) (ht : 0 < t) :
    J*(J*t)^2*(br (Z f t (gapV f (J*t))) (gapV f (J*t))).re ≤
      (t*hn (gapV f t)) * (J*t*hn (gapV f (J*t))) := by
  have hs := mul_pos hj ht
  have he := congrArg hn (Z_cross f ht hs)
  rw [hn_smul,hn_smul,norm_pow,norm_pow,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hs,abs_of_pos ht] at he
  have ha := ((Complex.re_le_norm _).trans (br_norm (Z f t (gapV f (J*t))) (gapV f (J*t))))
  refine (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ J*(J*t)^2)).trans ?_
  rw [← mul_assoc, mul_assoc J,he]
  have hb := Z_norm f (gapV f t) (J*t)
  linarith only [mul_le_mul_of_nonneg_right hb
    (mul_nonneg (by positivity : 0 ≤ J*t^2) (hn_nn (gapV f (J*t))))]

lemma calc_cross {K J A B x y : ℝ} (hj : 64*K ≤ J) (ha : 0 ≤ A)
    (h1 : x^2 ≤ K*(A+8*B)) (h2 : J*A ≤ y*x) :
    3*x^2 ≤ 3/32*y^2 + 48*K*B := by
  linarith only [h1,h2,mul_le_mul_of_nonneg_right hj ha,sq_nonneg (x-y),sq_nonneg x,sq_nonneg y]

def Hval (f : P) (J t : ℝ) := valB f (2*(J*t)) - valB f (2*t)/2

lemma Hdiff (f : P) (ht : 0 < t) {J : ℝ} (hj : 0 < J) (hk : 64*Kcost τ ≤ J)
    (h : Symb (scaled f t) p q β) (fit : Fit b₀ r₀)
    (htau : 0 < τ) (hc : Covers p q b₀ τ) :
    Hval f J t ≤ Hval f J (t/2) + 48*Kcost τ*(J*t)^2*mass b₀ := by
  have he := use_cover h fit htau hc (gap_small f (J*t))
  have h1 := mul_le_mul_of_nonneg_left he (sq_nonneg (J*t))
  have ha := Z_pos f (gapV f (J*t)) t
  have h2 := cross_est f hj ht
  have h3 := calc_cross (x := J*t*hn (gapV f (J*t))) (y := t * hn (gapV f t))
    (B := (J*t)^2*mass b₀) hk (mul_nonneg (sq_nonneg (J*t)) ha) (by
      unfold Z
      linarith only [h1]) (by linarith only [h2])
  unfold Hval
  rw [show 2*(J*(t/2)) = J*t by ring,show 2*(t/2) = t by ring]
  linarith only [h3,(val_est f ht).1,(val_est f (mul_pos hj ht)).2]

def amp (τ c J : ℝ) := 64*Kcost τ*J^2/gain c

def prize (N : P → ℝ) (τ c J t : ℝ) (f b r : P) :=
    Hval f J t + amp τ c J * (N (back f r)^2 - gain c*t^2*mass b)

lemma amp_nn (T : Test N c₀ L₀ C₀) (τ J : ℝ) : 0 ≤ amp τ c₀ J := by
  have := gain_pos T
  unfold amp Kcost;positivity

lemma prize_eq (T : Test N c₀ L₀ C₀) (τ J : ℝ) (ht : 0 < t) (f b r : P) :
    prize N τ c₀ J t f b r =
    Hval f J t + (amp τ c₀ J*t^2) * score N c₀ (scaled f t) b r := by
  rw [prize,score,scaled,back_scale,← Complex.ofReal_inv,T.scale _ (inv_pos.mpr ht)]
  have := ht.ne'
  field_simp

/- Halving t and changing the test preserves a lower bound for the prize. -/

lemma Test.halve (T : Test N c₀ L₀ C₀) {J : ℝ} (hj : 0 < J) (hk : 64*Kcost τ ≤ J)
    (htau : 0 < τ) (hl : 2*τ*L₀ ≤ c₀/512) (hu : τ ≤ 1/2)
    (f : P) (ht : 0 < t) (fit : Fit b₀ r₀) :
    ∃ b r, Fit b r ∧ prize N τ c₀ J t f b₀ r₀ ≤ prize N τ c₀ J (t/2) f b r := by
  obtain ⟨p,q,β,h⟩ := symb_ex (scaled f t)
  obtain ⟨b,r,hf,he,hc⟩ := fit.cover T h hl hu
  refine ⟨b,r,hf,le_trans (b := prize N τ c₀ J t f b r) ?_ ?_⟩
  · rw [prize_eq T τ J ht,prize_eq T τ J ht]
    exact add_le_add_right (mul_le_mul_of_nonneg_left he
      (mul_nonneg (amp_nn T _ _) (sq_nonneg _))) _
  · have hw := Hdiff f ht hj hk h hf htau hc
    have heq : amp τ c₀ J * gain c₀ = 64*Kcost τ*J^2 := by
      rw [amp,div_mul_cancel₀ _ (gain_pos T).ne']
    unfold prize
    linarith only [hw,congrArg (fun x => x*t^2*mass b) heq]

lemma Test.hbound (T : Test N c₀ L₀ C₀) {J : ℝ} (hj : 0 < J) (hk : 64*Kcost τ ≤ J)
    (htau : 0 < τ) (hl : 2*τ*L₀ ≤ c₀/512) (hu : τ ≤ 1/2)
    (f : P) (ht : 0 < t) :
    Hval f J t ≤ amp τ c₀ J * (C₀ * N f)^2 := by
  let a := fun n : ℕ => t * ((1:ℝ)/2)^n
  have ha (n : ℕ) : 0 < a n := by unfold a;positivity
  have aux (n : ℕ) : ∃ b r, Fit b r ∧ Hval f J t ≤ prize N τ c₀ J (a n) f b r := by
    induction n with
    | zero =>
      have eq : a 0 = t := by simp [a]
      refine ⟨1,0,fit_start,?_⟩
      rw [eq,prize,show mass 1 = 0 by simp [mass],mul_zero,sub_zero]
      exact le_add_of_nonneg_right (mul_nonneg (amp_nn T _ _) (sq_nonneg _))
    | succ n ih =>
      obtain ⟨b,r,hf,he⟩ := ih
      obtain ⟨b',r',hf',he'⟩ := T.halve hj hk htau hl hu f (ha n) hf
      rw [show a (n+1) = a n / 2 by unfold a;rw [pow_succ];ring]
      exact ⟨_,_,hf',he.trans he'⟩
  have hc : Tendsto a atTop (𝓝 0) := by
    simpa [a] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 < 1)).const_mul t
  have hd : Tendsto (fun n => (2*(J*a n))^2 + amp τ c₀ J * (C₀*N f)^2)
      atTop (𝓝 (amp τ c₀ J * (C₀*N f)^2)) := by
    simpa using ((((hc.const_mul J).const_mul 2).pow 2).add_const (amp τ c₀ J * (C₀*N f)^2))
  apply ge_of_tendsto hd
  exact Eventually.of_forall fun n => by
    obtain ⟨b,r,hf,he⟩ := aux n
    apply he.trans
    apply add_le_add
    · exact (sub_le_self _ (div_nonneg (valB_low f (2*a n)) (by norm_num))).trans
          (valB_small f (mul_pos (by norm_num) (mul_pos hj (ha n))))
    · exact mul_le_mul_of_nonneg_left
        ((sub_le_self _ (mul_nonneg (mul_nonneg (gain_pos T).le (sq_nonneg _)) hf.nn)).trans
          (pow_le_pow_left₀ (T.pos _) (T.bound f r hf.small) 2)) (amp_nn T _ _)

lemma Test.root_bound (T : Test N c₀ L₀ C₀) :
    ∃ M : ℝ, 0 < M ∧ ∀ f : P, hn f ≤ M * N f := by
  have hc := T.cp
  have hl := T.lp
  let τ := min (1/2) (c₀/512/(2*L₀))
  have htau : 0 < τ := by unfold τ;positivity
  have hu : τ ≤ 1/2 := min_le_left _ _
  have htl : 2*τ*L₀ ≤ c₀/512 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 2*L₀)).mp (min_le_right ((1:ℝ)/2) (c₀/512/(2*L₀)))
    unfold τ
    linarith only [hh]
  let J := 64*Kcost τ+1
  have hj : 0 < J := by unfold J Kcost;positivity
  have hk : 64*Kcost τ ≤ J := by unfold J;linarith
  let A := amp τ c₀ J
  have hA : 0 ≤ A := amp_nn T _ _
  refine ⟨Real.sqrt (2*A*C₀^2+1),by positivity,?_⟩
  intro f
  suffices he : hn f^2/2 ≤ A*(C₀*N f)^2 by
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (T.pos _))
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    linarith only [he,sq_nonneg (N f)]
  by_contra! he
  let e := hn f^2/2 - A*(C₀*N f)^2
  have ep : 0 < e := sub_pos.mpr he
  let R := hn (back f (back f f))*hn f
  obtain ⟨n,hn'⟩ := exists_nat_gt (R/e)
  let t := ((n:ℝ)+1)/(2*J)
  have ht : 0 < t := by unfold t;positivity
  have hh := T.hbound hj hk htau htl hu f ht
  have hm : e ≤ hn f^2 - valB f (2*(J*t)) := by
    unfold e A
    unfold Hval at hh
    linarith only [hh,valB_high f (2*t)]
  have hb := valB_large f (show 0 < 2*(J*t) by positivity)
  have hr : (n:ℝ) ≤ (2*(J*t))^2 := by
    rw [show 2*(J*t) = n+1 by unfold t;field_simp]
    linarith only [sq_nonneg (n:ℝ),Nat.cast_nonneg (α := ℝ) n]
  exact (not_le.mpr ((div_lt_iff₀ ep).mp hn')) ((mul_le_mul hr hm ep.le (sq_nonneg _)).trans hb)

/- Isometric embedding and finite truncations in coefficient space. -/

abbrev Hardy := lp (fun _ : ℕ => ℂ) 2

def embed : P →ₗ[ℂ] Hardy where
  toFun p := ⟨p.coeff, by
    apply (memℓp_gen_iff (by norm_num)).mpr
    apply summable_of_ne_finset_zero (s := p.support)
    intro n hn
    have he : p.coeff n = 0 := not_ne_iff.mp (mt mem_support_iff.mpr hn)
    simp [he]⟩
  map_add' p q := lp.ext (funext fun i => coeff_add p q i)
  map_smul' a p := lp.ext (funext fun i => coeff_smul a p i)

lemma embed_apply (p : P) (n : ℕ) : embed p n = p.coeff n := rfl

lemma embed_mono (n : ℕ) (a : ℂ) :
    embed (monomial n a) = lp.single (E := fun _ : ℕ => ℂ) 2 n a := by
  apply lp.ext
  funext i
  rw [embed_apply,coeff_monomial]
  by_cases hi : n = i
  · subst i; simp
  rw [if_neg hi,lp.single_apply_ne _ _ _ (Ne.symm hi)]

lemma br_inner (p q : P) : br p q = ⟪embed q,embed p⟫_ℂ := by
  induction q using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add,inner_add_left,br_add',ha,hb]
  | monomial m a =>
    rw [embed_mono,lp.inner_single_left,RCLike.inner_apply,embed_apply,
      ← C_mul_X_pow_eq_monomial,C_mul',br_smul',br_X,mul_comm]

lemma norm_embed (p : P) : ‖embed p‖ = hn p := by
  apply (sq_eq_sq₀ (norm_nonneg _) (hn_nn _)).mp
  rw [br_sq,br_inner,inner_self_eq_norm_sq_to_K]
  change ‖embed p‖ ^ 2 = ((↑‖embed p‖:ℂ)^2).re
  rw [← Complex.ofReal_pow,Complex.ofReal_re]

def cut (y : Hardy) (s : Finset ℕ) := ∑ i ∈ s, monomial i (y i)
lemma cut_limit (y : Hardy) : Tendsto (fun s => embed (cut y s)) atTop (𝓝 y) := by
  simp only [cut,map_sum,embed_mono]
  exact lp.hasSum_single (by norm_num) y

lemma cut_inner (y : Hardy) (p : P) (s : Finset ℕ) (hs : p.support ⊆ s) :
    br (cut y s) p = ⟪embed p,y⟫_ℂ := by
  rw [br_inner,cut,map_sum,inner_sum,lp.inner_eq_tsum]
  apply Eq.trans _ (tsum_eq_sum (s := s) ?_).symm
  · apply Finset.sum_congr rfl
    intro i hi
    rw [embed_mono,lp.inner_single_right]
  · intro i hi
    have he : p.coeff i = 0 := not_ne_iff.mp (fun h => hi (hs (mem_support_iff.mpr h)))
    rw [embed_apply,he,inner_zero_left]

/- Transport the polynomial calculus through the intertwiner. -/

open ContinuousLinearMap
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {U : H →L[ℂ] Hardy} {T₀ : H →L[ℂ] H}

omit [CompleteSpace H] in
lemma shift_inner (ht : ShiftIntertwines T₀ U) (p : P) (x : H) :
    ⟪embed (back p X),U x⟫_ℂ = ⟪embed p,U (T₀ x)⟫_ℂ := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb => rw [back_lin,map_add,map_add,inner_add_left,inner_add_left,ha,hb]
  | monomial n a =>
    rw [embed_mono,lp.inner_single_left]
    cases n with
    | zero =>
      have he : back (monomial 0 a) X = 0 := by
        apply Polynomial.ext
        intro k
        simp [shift_coeff]
      rw [he,map_zero,inner_zero_left,(ht x).1,inner_zero_right]
    | succ n =>
      have he : back (monomial (n+1) a) X = monomial n a := by
        apply Polynomial.ext
        intro k
        simp only [shift_coeff,coeff_monomial,Nat.succ.injEq]
      rw [he,embed_mono,lp.inner_single_left,(ht x).2]

omit [CompleteSpace H] in
lemma action_inner (ht : ShiftIntertwines T₀ U) (p r : P) (x : H) :
    ⟪embed (back p r),U x⟫_ℂ = ⟪embed p,U (aeval T₀ r x)⟫_ℂ := by
  induction r using Polynomial.induction_on generalizing x with
  | C a =>
    rw [aeval_C,ContinuousLinearMap.algebraMap_apply,map_smul,inner_smul_right,
      show C a = a • (1:P) by rw [← C_mul',mul_one],back_smul,back_one,map_smul,
      inner_smul_left,starRingEnd_self_apply]
  | add a b ha hb =>
    rw [back_add,map_add,inner_add_left,ha,hb,map_add,add_apply,map_add,inner_add_right]
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc,← back_back,shift_inner ht,ih,map_mul (aeval T₀) _ X,aeval_X,
      mul_apply_eq_comp]

lemma action_Y (ht : ShiftIntertwines T₀ U) (p r : P) :
    adjoint U (embed (back p r)) = adjoint (aeval T₀ r) (adjoint U (embed p)) := by
  apply ext_inner_right ℂ
  intro x
  rw [adjoint_inner_left,adjoint_inner_left,adjoint_inner_left,action_inner ht]

def XN (U : H →L[ℂ] Hardy) (p : P) := ‖adjoint U (embed p)‖

lemma poly_witness (U : H →L[ℂ] Hardy) {c : ℝ} (hc : 0 < c)
    (he : ∀ a : ℂ, ‖a‖ < 1 → ∃ x : H, ‖x‖ ≤ 1 ∧
      c / Real.sqrt (1 - ‖a‖ ^ 2) ≤ ‖∑' n : ℕ, U x n * a ^ n‖)
    (v : P) (a : ℂ) (ha : ‖a‖ < 1) : ∃ u, hn u ≤ ‖U‖+1 ∧
    c/2 ≤ radD a * ‖u.eval a‖ ∧ ‖br u v‖ ≤ XN U v := by
  obtain ⟨x,hx,h⟩ := he a ha
  let g (n : ℕ) := U x n * a^n
  have hp := rad_pos ha
  have ht : c ≤ radD a * ‖∑' n, g n‖ := (div_le_iff₀' hp).mp h
  have hs : Summable g := by
    by_contra hn
    rw [tsum_eq_zero_of_not_summable hn,norm_zero,mul_zero] at ht
    linarith
  have hy : Tendsto (fun s => radD a * ‖(cut (U x) s).eval a‖) atTop
      (𝓝 (radD a * ‖∑' n, g n‖)) := by
    simp only [cut,eval_finsetSum,eval_monomial]
    have hn : Tendsto (fun s : Finset ℕ => ∑ n ∈ s, g n) atTop (𝓝 (∑' n, g n)) := hs.hasSum
    exact hn.norm.const_mul _
  have h1 := hy.eventually (Ioi_mem_nhds (lt_of_lt_of_le (half_lt_self hc) ht))
  have h2 := (cut_limit (U x)).norm.eventually (Iio_mem_nhds
    (show ‖U x‖ < ‖U‖+1 from lt_of_le_of_lt ((U.le_opNorm x).trans (mul_le_of_le_one_right (norm_nonneg _) hx))
      (by simp)))
  obtain ⟨s,h3,h4,h5⟩ := (h1.and (h2.and (eventually_ge_atTop v.support))).exists
  refine ⟨cut (U x) s,?_,le_of_lt h3,?_⟩
  · rw [← norm_embed]
    exact le_of_lt h4
  rw [cut_inner (U x) v _ h5,← adjoint_inner_left,XN]
  exact (norm_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hx)

lemma Y_test (ht : ShiftIntertwines T₀ U) (hpoly : PolyBounded T₀) {c : ℝ} (hc : 0 < c)
    (he : ∀ a : ℂ, ‖a‖ < 1 → ∃ x : H, ‖x‖ ≤ 1 ∧
      c / Real.sqrt (1 - ‖a‖ ^ 2) ≤ ‖∑' n : ℕ, U x n * a ^ n‖) :
    ∃ C, Test (XN U) (c/2) (‖U‖+1) C := by
  obtain ⟨C,hC,hbound⟩ := hpoly
  refine ⟨C*4,half_pos hc,by positivity,?_,fun _ => norm_nonneg _,?_,?_,poly_witness U hc he⟩
  · intro f r hr
    rw [XN,action_Y ht]
    refine ((adjoint (aeval T₀ r)).le_opNorm _).trans ?_
    rw [adjoint.norm_map]
    exact mul_le_mul_of_nonneg_right (hbound r 4 hr) (norm_nonneg _)
  · intro t ht f
    rw [XN,map_smul,map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht,XN]
  · intro f r
    unfold XN
    rw [map_add,map_add,map_sub,map_sub]
    by_contra! h
    linarith only [h.1,h.2,parallelogram_law_with_norm ℂ (adjoint U (embed f)) (adjoint U (embed r))]

lemma adj_bound (U : H →L[ℂ] Hardy) {M : ℝ} (hm : ∀ f, hn f ≤ M*XN U f) (u : Hardy) :
    ‖u‖ ≤ M*‖adjoint U u‖ := by
  have hs := cut_limit u
  refine le_of_tendsto_of_tendsto hs.norm
    (((adjoint U).continuous.continuousAt.tendsto.comp hs).norm.const_mul M) ?_
  exact Eventually.of_forall fun s => by
    dsimp only [Function.comp_apply]
    rw [norm_embed]
    exact hm _

lemma onto (U : H →L[ℂ] Hardy) (hi : Function.Injective U) (hd : DenseRange U)
    {M : ℝ} (hp : 0 < M) (hm : ∀ f, hn f ≤ M*XN U f) : Function.Surjective U := by
  let m : NNReal := ⟨M,hp.le⟩
  have ha : ∀ u, ‖u‖ ≤ m * ‖adjoint U u‖ := adj_bound U hm
  have hk : LinearMap.ker U.toLinearMap = ⊥ := LinearMap.ker_eq_bot.mpr hi
  have hr : DenseRange (adjoint U) := by
    change Dense (↑(adjoint U).toLinearMap.range : Set H)
    rw [Submodule.dense_iff_topologicalClosure_eq_top, ← Submodule.orthogonal_eq_bot_iff,
      Submodule.orthogonal_closure, orthogonal_range, adjoint_adjoint, hk]
  have hs : Function.Surjective (adjoint U) := by
    have h := ((adjoint U).antilipschitz_of_bound ha).isClosed_range (adjoint U).uniformContinuous
    exact fun y => show y ∈ Set.range (adjoint U) from h.closure_eq ▸ hr y
  have hb : ∀ x, ‖x‖ ≤ m * ‖U x‖ := by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    obtain ⟨u,hu⟩ := hs x
    have hh := (norm_inner_le_norm (U x) u (𝕜 := ℂ)).trans
      (mul_le_mul_of_nonneg_left (ha u) (norm_nonneg _))
    rw [← adjoint_inner_right,hu,inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,
      abs_norm,pow_two] at hh
    apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hx)
    linarith only [hh]
  have hc := (U.antilipschitz_of_bound hb).isClosed_range U.uniformContinuous
  exact fun y => show y ∈ Set.range U from hc.closure_eq ▸ hd y

end OMA.S_arxiv_1901_03883
open OMA.S_arxiv_1901_03883

theorem OMA.solution : type_of% @OMA.S_arxiv_1901_03883.main := by
  intro H iH iI iC T U hb hi hd ht he
  obtain ⟨c,hc,hc'⟩ := he
  obtain ⟨C,test⟩ := Y_test ht hb hc hc'
  obtain ⟨M,hM,hm⟩ := test.root_bound
  have hu := onto U hi hd hM hm
  have hk : LinearMap.ker U.toLinearMap = ⊥ := LinearMap.ker_eq_bot.mpr hi
  have hr : U.toLinearMap.range = ⊤ := LinearMap.range_eq_top.mpr hu
  exact ⟨ContinuousLinearEquiv.ofBijective U hk hr,ht⟩

end
