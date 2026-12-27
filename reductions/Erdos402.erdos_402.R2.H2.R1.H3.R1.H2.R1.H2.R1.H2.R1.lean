import OMAReductions.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1

-- Reduction Erdos402.erdos_402.R2.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1 of step Erdos402.erdos_402.R2.H2.R1.H3.R1.H2.R1.H2.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1

open Finset Real Chebyshev

/- The upper theta estimate follows from a grid below 2^63 and
an explicit formula above it. Interpolation, unsmoothing and all
estimates of the sums over zeros are proved here. In particular,
the inputs about zeta involve no primes or Chebyshev functions.

References for the remaining inputs include Büthe's bound in the
table before Corollary 9.1 of Broadbent et al. (arXiv:2002.11068),
the integrated von Mangoldt explicit formula, Platt and Trudgian
(arXiv:2004.09765), the classical zero-free region with constant 6
and the Riemann-von Mangoldt counting formula. -/

/-- Right endpoints on 23 dyadic intervals with 2^21 cells per interval.
The largest evaluation is at 2^63, within Büthe's range. -/
def H1 : Prop := ∀ k j : ℕ, 19 ≤ k → k ≤ 41 → 2097152 < j → j ≤ 4194304 →
    let y := ((2^k * j : ℕ) : ℝ)
    psi y - y ≤ 0.94 * √y

/-- A one-sided explicit formula for the fourfold forward average.
The difference operator acts on the fourth primitive of each zero
term. The allowance of ten times the box volume accommodates the
constant and trivial-zero terms and a finite truncation. -/
def H2 : Prop := ∀ x : ℝ, 9223372036854775808 ≤ x → ∀ h : ℝ, 0 < h → h ≤ 0.001*x →
    let A := (fun (f : ℝ → ℝ) (y : ℝ) => ∫ t in (0:ℝ)..h, f (y+t))
    let D := (fun (f : ℝ → ℂ) (y : ℝ) => f (y+h) - f y)
    let K := fun (z : ℂ) (t : ℝ) => (t:ℂ)^(z+((4:ℕ):ℂ)) / ∏ i ∈ Finset.range 5, (z+i)
    ∃ S : Finset ℂ, (∀ z ∈ S, riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1) ∧
      A^[4] psi x - h^4*(x+2*h) ≤ 10*h^4 -
        ∑ z ∈ S, ((analyticOrderAt riemannZeta z).toNat : ℝ) * (D^[4] (K z) x).re

/-- A zero-free region incorporating the finite height verification. -/
def H3 : Prop := ∀ z : ℂ, riemannZeta z = 0 → 0 < z.re → z.re < 1 →
    1 < ‖z‖ ∧ (if ‖z‖ ≤ 3000000000000 then z.re = 1/2
        else 1 ≤ 6*log ‖z‖*(1-z.re))

/-- A coarse disk count, with both signs and multiplicities. -/
def H4 : Prop := ∀ T : ℝ, 1 ≤ T → ∀ S : Finset ℂ,
    (∀ z ∈ S, riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ ‖z‖ ≤ T) →
    (∑ z ∈ S, ((analyticOrderAt riemannZeta z).toNat : ℝ)) ≤ T*log T/3

/-- A linear function stays below this exponential past b, by the
tangent inequality for exp at b. -/
lemma line {a b c t : ℝ} (hb : 0 < b) (ht : b ≤ t) (m : 1 ≤ a*b) (s : b ≤ c * exp (a*b)) :
    t ≤ c * exp (a*t) := by
  have ha : 0 ≤ a := by nlinarith
  have w : 0 ≤ a*(t-b) := mul_nonneg ha (by linarith)
  have e := Real.add_one_le_exp (a*(t-b))
  have y : t ≤ b*(a*(t-b)+1) := by nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr m)]
  calc
    _ ≤ b * (a*(t-b)+1) := y
    _ ≤ c * exp (a*b) * exp (a*(t-b)) :=
      mul_le_mul s e (by linarith) (by linarith)
    _ = _ := by rw [mul_assoc, ← Real.exp_add];ring_nf

lemma epow (k : ℕ) : (2.718:ℝ)^k ≤ exp k ∧ exp k ≤ (2.72:ℝ)^k := by
  rw [show (k:ℝ) = (k:ℝ)*1 by ring, Real.exp_nat_mul]
  exact ⟨pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) k,
    pow_le_pow_left₀ (le_of_lt (exp_pos _)) (by linarith [Real.exp_one_lt_d9]) k⟩

lemma lowerLog {x : ℝ} (hx : 1500000000000 ≤ x) : 28 ≤ log x := by
  apply (Real.le_log_iff_exp_le (by linarith : 0 < x)).mpr
  have u := (epow 28).2
  norm_num at u
  linarith

lemma logScale {x b c : ℝ} (hx : 0 < x) (hb : 4 ≤ b) (ht : b ≤ log x)
    (s : b ≤ c * exp (1/4*b)) :
    (log x)^2 ≤ c^2 * √x := by
  have v := line (by linarith : 0 < b) ht (by linarith : 1 ≤ (1/4:ℝ)*b) s
  have t := pow_le_pow_left₀ (by linarith : 0 ≤ log x) v 2
  rw [mul_pow, sq (exp _), ← Real.exp_add, show (1:ℝ)/4*log x + 1/4*log x =
    log x * (1/2) by ring, ← Real.rpow_def_of_pos hx, ← Real.sqrt_eq_rpow] at t
  exact t

lemma smallLog {x : ℝ} (hx : 1500000000000 ≤ x) : (log x)^2 ≤ 0.0256^2*√x := by
  refine logScale (by linarith) (by norm_num : (4:ℝ) ≤ 28) (lowerLog hx) ?_
  have h := (epow 7).1
  norm_num at h ⊢
  linarith

lemma largeLog {x : ℝ} (hx : 32000000000000 ≤ x) : (log x)^2 ≤ 0.014^2*√x := by
  have ht : 31 ≤ log x := by
    apply (Real.le_log_iff_exp_le (by linarith : 0 < x)).mpr
    have u := (epow 31).2
    norm_num at u
    linarith
  refine logScale (by linarith) (by norm_num : (4:ℝ) ≤ 31) ht ?_
  have h := (epow 7).1
  have d := Real.add_one_le_exp (3/32)
  have e := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3/32+1) d 8
  have q := mul_le_mul h e (by positivity) (by positivity)
  rw [← Real.exp_nat_mul,← Real.exp_add] at q
  norm_num at q ⊢
  linarith

/-- Only harmonic mass of low zeros and a single inverse moment
of the high zeros will be needed. Multiplicities are retained. -/
lemma bandBound (bands : ∀ T : ℝ, 3000000000000 ≤ T → ∀ A : Finset ℂ,
    (∀ z ∈ A, riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ T < ‖z‖ ∧ ‖z‖ ≤ 2*T) →
    (∑ z ∈ A, ((analyticOrderAt riemannZeta z).toNat : ℝ)) ≤ 2*T*log (2*T) ∧
    ∀ z ∈ A, 1 ≤ 6*log (2*T)*(1-z.re))
    {T : ℝ} (ht : 3000000000000 ≤ T) (A : Finset ℂ)
    (ha : ∀ z ∈ A, riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ T < ‖z‖ ∧ ‖z‖ ≤ 2*T) :
    (∑ z ∈ A, ((analyticOrderAt riemannZeta z).toNat : ℝ) / (‖z‖^5 * (1-z.re)^10)) ≤
        2*6^10*(log (2*T))^11 / T^4 := by
  obtain ⟨mass, free⟩ := bands T ht A ha
  have pos : 0 < T := by linarith
  have lg : 0 ≤ log (2*T) := log_nonneg (by linarith)
  calc
    _ ≤ ∑ z ∈ A, ((analyticOrderAt riemannZeta z).toNat : ℝ) * ((6*log (2*T))^10 / T^5) := by
      refine Finset.sum_le_sum fun z hz => ?_
      have zr : 0 < 1-z.re := by linarith [(ha z hz).2.2.1]
      have zn : T ≤ ‖z‖ := (ha z hz).2.2.2.1.le
      have zp : 0 < ‖z‖ := lt_of_lt_of_le pos zn
      rw [div_eq_mul_one_div]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      have e := pow_le_pow_left₀ (by norm_num) (free z hz) 10
      rw [one_pow, mul_pow] at e
      calc
        _ ≤ ‖z‖^5 := pow_le_pow_left₀ pos.le zn _
        _ ≤ ‖z‖^5 * ((6*log (2*T))^10 * (1-z.re)^10) := le_mul_of_one_le_right (by positivity) e
        _ = _ := by ring
    _ ≤ 2*T*log (2*T) * ((6*log (2*T))^10 / T^5) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right mass (by positivity)
    _ = _ := by field_simp

lemma dyadicDecay {T : ℝ} (ht : 3000000000000 ≤ T) :
    4*6^10*(log (2*(2*T)))^11 / (2*T)^4 ≤ 2*6^10*(log (2*T))^11 / T^4 := by
  have p : 0 < T := by linarith
  have t : 10 ≤ log (2*T) := by
    apply (le_log_iff_exp_le (by positivity)).2
    have e := (epow 10).2
    norm_num at e
    linarith
  rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity : 2*T ≠ 0)]
  have le : log 2 + log (2*T) ≤ 1.1 * log (2*T) := by linarith [Real.log_two_lt_d9]
  have w := pow_le_pow_left₀ (by linarith [Real.log_two_gt_d9] : 0 ≤ log 2 + log (2*T)) le 11
  rw [mul_pow] at w
  rw [mul_pow, div_mul_eq_div_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith [show 0 ≤ (log (2*T))^11 from pow_nonneg (by linarith) _]

lemma zeroTailAux (bands : ∀ T : ℝ, 3000000000000 ≤ T → ∀ A : Finset ℂ,
    (∀ z ∈ A, riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ T < ‖z‖ ∧ ‖z‖ ≤ 2*T) →
    (∑ z ∈ A, ((analyticOrderAt riemannZeta z).toNat : ℝ)) ≤ 2*T*log (2*T) ∧
    ∀ z ∈ A, 1 ≤ 6*log (2*T)*(1-z.re))
    (n : ℕ) {T : ℝ} (ht : 3000000000000 ≤ T) (S : Finset ℂ)
    (hs : ∀ z ∈ S, riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ T < ‖z‖)
    (hu : ∀ z ∈ S, ‖z‖ ≤ 2^n*T) :
    (∑ z ∈ S, ((analyticOrderAt riemannZeta z).toNat : ℝ) / (‖z‖^5 * (1-z.re)^10)) ≤
        4*6^10*(log (2*T))^11 / T^4 := by
  induction n generalizing T S with
  | zero =>
    have em : S = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro z hz
      have p := hu z hz
      rw [pow_zero,one_mul] at p
      exact (hs z hz).2.2.2.not_ge p
    have l : 0 ≤ log (2*T) := log_nonneg (by linarith)
    rw [em,Finset.sum_empty]
    positivity
  | succ n ih =>
    have hb := bandBound bands ht (S.filter fun z => ‖z‖ ≤ 2*T) (by
      intro z hz
      obtain ⟨m,l⟩ := Finset.mem_filter.mp hz
      obtain ⟨a,b,c,d⟩ := hs z m
      exact ⟨a,b,c,d,l⟩)
    have he := ih (T:=2*T) (by linarith) (S.filter fun z => ¬ ‖z‖ ≤ 2*T) (by
      intro z hz
      obtain ⟨m,l⟩ := Finset.mem_filter.mp hz
      obtain ⟨a,b,c,_⟩ := hs z m
      exact ⟨a,b,c,lt_of_not_ge l⟩) (by
      intro z hz
      rw [← mul_assoc, ← pow_succ]
      exact hu z (Finset.mem_filter.mp hz).1)
    rw [← Finset.sum_filter_add_sum_filter_not S (fun z => ‖z‖ ≤ 2*T)]
    exact (add_le_add hb (he.trans (dyadicDecay ht))).trans (le_of_eq (by ring))

lemma moment (bands : ∀ T : ℝ, 3000000000000 ≤ T → ∀ A : Finset ℂ,
    (∀ z ∈ A, riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ T < ‖z‖ ∧ ‖z‖ ≤ 2*T) →
    (∑ z ∈ A, ((analyticOrderAt riemannZeta z).toNat : ℝ)) ≤ 2*T*log (2*T) ∧
    ∀ z ∈ A, 1 ≤ 6*log (2*T)*(1-z.re))
    (S : Finset ℂ) (hs : ∀ z ∈ S, riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ 3000000000000 < ‖z‖) :
    (∑ z ∈ S, ((analyticOrderAt riemannZeta z).toNat : ℝ) / (‖z‖^5 * (1-z.re)^10)) ≤ 1 / 10^25 := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (∑ z ∈ S, ‖z‖) (by norm_num : (1:ℝ)<2)
  have u : ∀ z ∈ S, ‖z‖ ≤ 2^n*(3000000000000:ℝ) := by
    intro z hz
    have c : ‖z‖ ≤ ∑ y ∈ S, ‖y‖ :=
      single_le_sum (f:=fun t : ℂ => ‖t‖) (fun _ _ => norm_nonneg _) hz
    linarith [show (0:ℝ) < 2^n by positivity]
  apply (zeroTailAux bands n le_rfl S hs u).trans
  have h : log (2*3000000000000) ≤ 30 := by
    apply (log_le_iff_le_exp (by norm_num : (0:ℝ)<2*3000000000000)).mpr
    have p := (epow 30).1
    norm_num at p
    linarith
  have b := pow_le_pow_left₀ (log_nonneg (by norm_num)) h 11
  norm_num at b ⊢
  linarith

/-- The maximum of u^10 exp(-u) is (10/e)^10. -/
lemma absorb {u : ℝ} (h : 0 ≤ u) : u^10 ≤ 500000 * exp u := by
  have v : u ≤ 10 * exp (u/10 - 1) := by linarith [add_one_le_exp (u/10-1)]
  have p := pow_le_pow_left₀ h v 10
  rw [mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat,
      show 10*(u/10-1) = u-10 by ring, exp_sub, ← mul_div_assoc] at p
  apply p.trans
  rw [div_le_iff₀ (exp_pos 10)]
  have e := (epow 10).1
  norm_num at e
  linarith [mul_le_mul_of_nonneg_left (by linarith : (20000:ℝ) ≤ exp 10) (exp_pos u).le]

lemma pay {x b : ℝ} (hx : 1 ≤ x) (hb : b < 1) :
    x ^ b * (log x)^10 * (1-b)^10 ≤ 500000 * x := by
  have u := absorb (mul_nonneg (log_nonneg hx) (sub_nonneg.mpr hb.le))
  have xp : 0 < x := by linarith
  calc
    _ = x ^ b * (log x * (1-b))^10 := by rw [mul_pow, mul_assoc]
    _ ≤ x ^ b * (500000 * exp (log x * (1-b))) :=
      mul_le_mul_of_nonneg_left u (by positivity)
    _ = _ := by
      rw [Real.rpow_def_of_pos xp, mul_left_comm, ← exp_add, show log x*b + log x*(1-b) =
        log x by ring, exp_log xp]

lemma tailSum (bands : ∀ T : ℝ, 3000000000000 ≤ T → ∀ A : Finset ℂ,
    (∀ z ∈ A, riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ T < ‖z‖ ∧ ‖z‖ ≤ 2*T) →
    (∑ z ∈ A, ((analyticOrderAt riemannZeta z).toNat : ℝ)) ≤ 2*T*log (2*T) ∧
    ∀ z ∈ A, 1 ≤ 6*log (2*T)*(1-z.re))
    {x : ℝ} (hx : 1 ≤ x) (S : Finset ℂ)
    (hs : ∀ z ∈ S, riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ 3000000000000 < ‖z‖) :
    (∑ z ∈ S, ((analyticOrderAt riemannZeta z).toNat : ℝ) / ‖z‖^5 * x ^ z.re) * (log x)^10 ≤
        1 / 10^25 * (500000*x) := by
  rw [Finset.sum_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_right (moment bands S hs) (by nlinarith))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro z hz
  have f := (hs z hz).2.2.1
  have p : 0 < 1-z.re := by linarith
  rw [div_mul_eq_div_div, mul_assoc (a:=((analyticOrderAt riemannZeta z).toNat : ℝ) / ‖z‖^5),
    div_mul_eq_mul_div _ ((1-z.re)^10), mul_div_assoc]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity)).mpr (pay hx f)) (by positivity)

lemma dyadicMass (cnt : ∀ T : ℝ, 1 ≤ T → ∀ S : Finset ℂ,
    (∀ z ∈ S, riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ ‖z‖ ≤ T) →
    (∑ z ∈ S, ((analyticOrderAt riemannZeta z).toNat : ℝ)) ≤ T*log T/3)
    (n : ℕ) (S : Finset ℂ)
    (hs : ∀ z ∈ S, riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ ‖z‖ ≤ 2^n) :
    (∑ z ∈ S, ((analyticOrderAt riemannZeta z).toNat : ℝ) / 2^n) ≤ n * log 2 / 3 := by
  rw [← Finset.sum_div]
  have p : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
  have w := cnt _ p S hs
  rw [Real.log_pow] at w
  apply (div_le_iff₀ (by positivity)).2
  linarith

/-- Partial summation on the powers of two. Subtracting the
right-endpoint weight before induction avoids a factor of two. -/
lemma harmonic (cnt : ∀ T : ℝ, 1 ≤ T → ∀ S : Finset ℂ,
    (∀ z ∈ S, riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ ‖z‖ ≤ T) →
    (∑ z ∈ S, ((analyticOrderAt riemannZeta z).toNat : ℝ)) ≤ T*log T/3)
    (n : ℕ) (S : Finset ℂ)
    (hs : ∀ z ∈ S, riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ 1 < ‖z‖ ∧ ‖z‖ ≤ 2^n) :
    (∑ z ∈ S, (((analyticOrderAt riemannZeta z).toNat : ℝ) / ‖z‖ - ((analyticOrderAt riemannZeta z).toNat : ℝ) / 2^n)) ≤
      (n:ℝ) * (n + 1) * log 2 / 6 := by
  induction n generalizing S with
  | zero =>
    have em : S = ∅ := by
      refine Finset.eq_empty_of_forall_notMem ?_
      intro z hz
      obtain ⟨_,_,_,a,b⟩ := hs z hz
      rw [pow_zero] at b
      exact a.not_ge b
    simp [em]
  | succ n ih =>
    have c := dyadicMass cnt (n+1) S (by
      intro z hz
      obtain ⟨a,b,c,_,e⟩ := hs z hz
      exact ⟨a,b,c,e⟩)
    have h := ih (S.filter (fun z => ‖z‖ ≤ 2^n)) (by
      intro z hz
      obtain ⟨m,p⟩ := mem_filter.mp hz
      obtain ⟨a,b,c,d,_⟩ := hs z m
      exact ⟨a,b,c,d,p⟩)
    rw [Finset.sum_filter] at h
    refine le_trans ?_ ((add_le_add h c).trans (le_of_eq (by push_cast;ring)))
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun z _ => ?_
    rw [pow_succ]
    split_ifs with v
    · exact le_of_eq (by ring)
    · have e := div_le_div_of_nonneg_left
        (by positivity : 0 ≤ ((analyticOrderAt riemannZeta z).toNat : ℝ)) (by positivity) (le_of_not_ge v)
      rw [div_mul_eq_div_div]
      linarith

lemma getLow (loc : ∀ z : ℂ, riemannZeta z = 0 → 0 < z.re → z.re < 1 →
    1 < ‖z‖ ∧ (if ‖z‖ ≤ 3000000000000 then z.re = 1/2
        else 1 ≤ 6*log ‖z‖*(1-z.re)))
    (cnt : ∀ T : ℝ, 1 ≤ T → ∀ S : Finset ℂ,
    (∀ z ∈ S, riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ ‖z‖ ≤ T) →
    (∑ z ∈ S, ((analyticOrderAt riemannZeta z).toNat : ℝ)) ≤ T*log T/3) :
    ∀ A : Finset ℂ,
    (∀ z ∈ A, riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ ‖z‖ ≤ 3000000000000) →
    (∀ z ∈ A, z.re = 1/2) ∧
    (∑ z ∈ A, ((analyticOrderAt riemannZeta z).toNat : ℝ) / ‖z‖) ≤ 220 := by
  intro A ha
  have w : ∀ z ∈ A, 1 < ‖z‖ ∧ z.re = 1/2 := by
    intro z hz
    obtain ⟨a,b,c,d⟩ := ha z hz
    simpa only [if_pos d] using loc z a b c
  refine ⟨fun z hz => (w z hz).2, ?_⟩
  have e : ∀ z ∈ A, riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ ‖z‖ ≤ 2^42 := by
    intro z hz
    obtain ⟨a,b,c,d⟩ := ha z hz
    exact ⟨a,b,c,d.trans (by norm_num)⟩
  have m := dyadicMass cnt 42 A e
  have t := harmonic cnt 42 A (by
    intro z hz
    obtain ⟨a,b,c,d⟩ := e z hz
    exact ⟨a,b,c,(w z hz).1,d⟩)
  rw [Finset.sum_sub_distrib] at t
  push_cast at t m
  linarith [log_two_lt_d9]

lemma getBands (loc : ∀ z : ℂ, riemannZeta z = 0 → 0 < z.re → z.re < 1 →
    1 < ‖z‖ ∧ (if ‖z‖ ≤ 3000000000000 then z.re = 1/2
        else 1 ≤ 6*log ‖z‖*(1-z.re)))
    (cnt : ∀ T : ℝ, 1 ≤ T → ∀ S : Finset ℂ,
    (∀ z ∈ S, riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ ‖z‖ ≤ T) →
    (∑ z ∈ S, ((analyticOrderAt riemannZeta z).toNat : ℝ)) ≤ T*log T/3) :
    ∀ T : ℝ, 3000000000000 ≤ T → ∀ A : Finset ℂ,
    (∀ z ∈ A, riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ T < ‖z‖ ∧ ‖z‖ ≤ 2*T) →
    (∑ z ∈ A, ((analyticOrderAt riemannZeta z).toNat : ℝ)) ≤ 2*T*log (2*T) ∧
    ∀ z ∈ A, 1 ≤ 6*log (2*T)*(1-z.re) := by
  intro T ht A ha
  constructor
  · have w := cnt (2*T) (by linarith) A (by
      intro z hz
      obtain ⟨a,b,c,_,e⟩ := ha z hz
      exact ⟨a,b,c,e⟩)
    have l := mul_nonneg (by linarith : 0 ≤ 2*T) (log_nonneg (by linarith : 1 ≤ 2*T))
    linarith
  · intro z hz
    obtain ⟨a,b,c,d,e⟩ := ha z hz
    obtain ⟨m,f⟩ := loc z a b c
    rw [if_neg (by linarith : ¬ ‖z‖ ≤ 3000000000000)] at f
    refine f.trans (mul_le_mul_of_nonneg_right ?_ (by linarith))
    exact mul_le_mul_of_nonneg_left (log_le_log (by linarith) e) (by norm_num)

lemma highLog {x : ℝ} (hx : 9223372036854775808 ≤ x) : (log x)^2 ≤ 0.001^2*√x := by
  have ht : 43 ≤ log x := by
    apply (Real.le_log_iff_exp_le (by linarith : 0 < x)).mpr
    have u := (epow 43).2
    norm_num at u
    linarith
  refine logScale (by linarith) (by norm_num : (4:ℝ) ≤ 43) ht ?_
  have h := (epow 10).1
  have d := Real.add_one_le_exp (3/32)
  have e := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3/32+1) d 8
  have q := mul_le_mul h e (by positivity) (by positivity)
  rw [← Real.exp_nat_mul,← Real.exp_add] at q
  norm_num at q ⊢
  linarith

/-- The choice δ = 1/(3000 log² x) trades the fourth-power
smoothing loss against the tenth logarithmic moment. -/
lemma spectral (form : ∀ x : ℝ, 9223372036854775808 ≤ x → ∀ δ : ℝ, 0 < δ → δ ≤ 0.001 →
    ∃ A B : Finset ℂ,
    (∀ z ∈ A, riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ ‖z‖ ≤ 3000000000000) ∧
    (∀ z ∈ B, riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ 3000000000000 < ‖z‖) ∧
    psi x - x ≤ 2*δ*x + 10 +
      2 * (∑ z ∈ A, ((analyticOrderAt riemannZeta z).toNat : ℝ) / ‖z‖ * x ^ z.re) +
      32 / δ^4 * (∑ z ∈ B, ((analyticOrderAt riemannZeta z).toNat : ℝ) / ‖z‖^5 * x ^ z.re))
    (loc : ∀ z : ℂ, riemannZeta z = 0 → 0 < z.re → z.re < 1 →
    1 < ‖z‖ ∧ (if ‖z‖ ≤ 3000000000000 then z.re = 1/2
        else 1 ≤ 6*log ‖z‖*(1-z.re)))
    (cnt : ∀ T : ℝ, 1 ≤ T → ∀ S : Finset ℂ,
    (∀ z ∈ S, riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ ‖z‖ ≤ T) →
    (∑ z ∈ S, ((analyticOrderAt riemannZeta z).toNat : ℝ)) ≤ T*log T/3)
    {x : ℝ} (hx : 9223372036854775808 ≤ x) :
    (theta x - x)*(log x)^2 ≤ 0.00125*x := by
  let δ := 1 / (3000 * (log x)^2)
  have t := lowerLog (by linarith : 1500000000000 ≤ x)
  have lp : 0 < log x := by linarith
  have xp : 0 < x := by linarith
  have dp : 0 < δ := by unfold δ; positivity
  have du : δ ≤ 0.001 := by
    apply (div_le_iff₀ (by positivity : 0 < 3000*(log x)^2)).mpr
    nlinarith
  obtain ⟨A,B,a,b,v⟩ := form x hx δ dp du
  obtain ⟨rh,wt⟩ := getLow loc cnt A a
  have low : (∑ z ∈ A, ((analyticOrderAt riemannZeta z).toNat : ℝ) / ‖z‖ * x ^ z.re) ≤ 220*√x := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right wt (Real.sqrt_nonneg _))
    rw [Finset.sum_mul]
    refine le_of_eq (Finset.sum_congr rfl fun z hz => ?_)
    rw [rh z hz, Real.sqrt_eq_rpow]
  have high := tailSum (getBands loc cnt) (by linarith : 1 ≤ x) B b
  have f : 2*δ*x*(log x)^2 = x/1500 := by unfold δ; field_simp; ring
  have g : 32/δ^4 = 32*3000^4*(log x)^8 := by
    unfold δ
    rw [div_pow, one_pow, div_div_eq_mul_div]
    ring
  have norm := Real.sq_sqrt xp.le
  have r : 1 ≤ √x := by nlinarith [Real.sqrt_nonneg x]
  have h : (10 + 2*(220*√x)) * (log x)^2 ≤ 0.00045*x := by
    have m := mul_le_mul (by linarith : 10 + 2*(220*√x) ≤ 450*√x)
      (highLog hx) (sq_nonneg _) (by positivity)
    linarith
  rw [g] at v
  have l := mul_le_mul_of_nonneg_right ((sub_le_sub (theta_le_psi x) (le_refl x)).trans v)
    (sq_nonneg (log x))
  linarith only [l,h,f,high,hx,mul_le_mul_of_nonneg_right low (sq_nonneg (log x))]

lemma rightEndpoint (n : ℕ) (lo : 1500000000000 ≤ n) (hi : n < 9223372036854775808) :
    ∃ k j : ℕ, 19 ≤ k ∧ k ≤ 41 ∧ 2097152 < j ∧ j ≤ 4194304 ∧
      n ≤ 2^k * j ∧ 2097152 * (2^k * j) ≤ 2097153 * n := by
  let k := Nat.log 2 n - 21
  have l : 40 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by norm_num; omega)
  have u : Nat.log 2 n < 63 := by
    by_contra! h
    have a := Nat.pow_le_pow_right (by norm_num : 0 < 2) h
    have b := Nat.pow_log_le_self 2 (by omega : n ≠ 0)
    norm_num at a
    omega
  have e : Nat.log 2 n = k+21 := by unfold k;omega
  have a := Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have b := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
  rw [e, pow_add] at a
  rw [e, show (k+21).succ = k+22 by omega, pow_add] at b
  norm_num at a b
  let m : ℕ := 2^k
  have mp : 0 < m := by unfold m; positivity
  have v : 2097152 ≤ n/m := (Nat.le_div_iff_mul_le mp).2 (by rw [mul_comm]; exact a)
  have w : n/m < 4194304 := (Nat.div_lt_iff_lt_mul mp).2 (by rw [mul_comm]; exact b)
  refine ⟨k,n/m+1,by omega,by omega,by omega,by omega,(Nat.lt_mul_div_succ n mp).le,?_⟩
  have d := Nat.mul_div_le n m
  change 2097152 * (m * (n/m+1)) ≤ 2097153*n
  rw [mul_add, mul_one]
  change m * 2097152 ≤ n at a
  omega

lemma sampled {x : ℝ} (p : 0 < x) {a b : ℝ}
    (hc : (log x)^2 ≤ a^2*√x) (hb : log x ≤ b) (l : 0 ≤ log x)
    (gap : theta x - x ≤ 0.95 * √x + 0.00000048*x) :
    (theta x - x)*(log x)^2 ≤ (0.95*a^2 + 0.00000048*b^2)*x := by
  have h := mul_le_mul_of_nonneg_left hc (show 0 ≤ 0.95*√x by positivity)
  have k := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ l hb 2)
    (show 0 ≤ 0.00000048*x by positivity)
  apply (mul_le_mul_of_nonneg_right gap (sq_nonneg _)).trans
  have e : 0.95*√x * (a^2*√x) = 0.95*a^2*x := by
    calc
      _ = 0.95*a^2*(√x)^2 := by ring
      _ = _ := by rw [Real.sq_sqrt p.le]
  rw [e] at h
  linarith

lemma finite (checks : ∀ k j : ℕ, 19 ≤ k → k ≤ 41 → 2097152 < j → j ≤ 4194304 →
    let y := ((2^k * j : ℕ) : ℝ)
    psi y - y ≤ 0.94 * √y)
    (n : ℕ) (lo : 1500000000000 ≤ n) (hi : n < 9223372036854775808) :
    (theta n - (n:ℝ)) * (log n)^2 ≤ 0.00125 * n := by
  obtain ⟨k,j,a,b,c,d,r,s⟩ := rightEndpoint n lo hi
  let y := ((2^k*j : ℕ) : ℝ)
  have yy : (n:ℝ) ≤ y := by unfold y; exact_mod_cast r
  have yy' : 2097152*y ≤ 2097153*(n:ℝ) := by unfold y; exact_mod_cast s
  have e : (1500000000000:ℝ) ≤ n := by exact_mod_cast lo
  have p : 0 < (n:ℝ) := by linarith
  have t : 0 ≤ log n := by linarith [lowerLog e]
  have g : theta n - (n:ℝ) ≤ 0.95 * √(n:ℝ) + 0.00000048*n := by
    have w : √y ≤ 1.001 * √(n:ℝ) := by
      nlinarith [sq_sqrt (show 0 ≤ y by linarith), sq_sqrt p.le, sqrt_nonneg (n:ℝ), sqrt_nonneg y]
    have u : psi y - y ≤ 0.94*√y := checks k j a b c d
    linarith [sqrt_nonneg (n:ℝ), (theta_le_psi n).trans (psi_mono yy)]
  by_cases f : (n:ℝ) ≤ 32000000000000
  · have q : log n ≤ 32 := by
      apply (log_le_iff_le_exp p).mpr
      have z := (epow 32).1
      norm_num at z
      linarith
    exact (sampled p (smallLog e) q t g).trans (mul_le_mul_of_nonneg_right (by norm_num) p.le)
  have q : log n ≤ 44 := by
    apply (log_le_iff_le_exp p).mpr
    have z := (epow 44).1
    norm_num at z
    have v : (n:ℝ) < 9223372036854775808 := by exact_mod_cast hi
    linarith
  exact (sampled p (largeLog (le_of_not_ge f)) q t g).trans
    (mul_le_mul_of_nonneg_right (by norm_num) p.le)

lemma boxLower (h : ℝ) (hh : 0 < h) (n : ℕ) :
    let A := (fun (f : ℝ → ℝ) (y : ℝ) => ∫ t in (0:ℝ)..h, f (y+t))
    Monotone (A^[n] psi) ∧ ∀ x : ℝ, h^n * psi x ≤ A^[n] psi x := by
  intro A
  induction n with
  | zero => exact ⟨psi_mono, by intro x; simp⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have i (x : ℝ) : IntervalIntegrable (fun t => (A^[n] psi) (x+t)) MeasureTheory.volume 0 h :=
      (ih.1.comp (monotone_const.add monotone_id)).intervalIntegrable
    constructor
    · intro x y hxy
      exact intervalIntegral.integral_mono_on hh.le (i x) (i y)
        (fun t _ => ih.1 (by linarith))
    · intro x
      have c := intervalIntegral.integral_mono_on hh.le
        (intervalIntegrable_const (c:=h^n * psi x)) (i x) (fun t ht =>
          (ih.2 x).trans (ih.1 (le_add_of_nonneg_right ht.1)))
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at c
      exact le_trans (le_of_eq (by ring)) c

lemma shiftDeriv {h : ℝ} (hh : 0 < h) (n : ℕ) {f g : ℝ → ℂ}
    (hd : ∀ y : ℝ, 0 < y → HasDerivAt f (g y) y) :
    let D := (fun (f : ℝ → ℂ) (y : ℝ) => f (y+h) - f y)
    ∀ y : ℝ, 0 < y → HasDerivAt (D^[n] f) (D^[n] g y) y := by
  intro D
  induction n with
  | zero => exact hd
  | succ n ih =>
    intro y hy
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (HasDerivAt.comp_add_const y h (ih (y+h) (by linarith))).sub (ih y hy)

lemma diffStep {h : ℝ} (hh : 0 < h) (n : ℕ) {f g : ℝ → ℂ}
    (hd : ∀ y : ℝ, 0 < y → HasDerivAt f (g y) y)
    {x M : ℝ} (hx : 0 < x) :
    let D := (fun (f : ℝ → ℂ) (y : ℝ) => f (y+h) - f y)
    (∀ y ∈ Set.Icc x (x+h), ‖D^[n] g y‖ ≤ M) → ‖D^[n+1] f x‖ ≤ M*h := by
  intro D hb
  have v : x ≤ x+h := by linarith
  have w := (convex_Icc x (x+h)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y hy => (shiftDeriv hh n hd y (hx.trans_le hy.1)).hasDerivWithinAt)
    hb (Set.left_mem_Icc.mpr v) (Set.right_mem_Icc.mpr v)
  rw [add_sub_cancel_left, Real.norm_eq_abs, abs_of_pos hh] at w
  rw [Function.iterate_succ_apply']
  exact w

lemma derivK {z : ℂ} (hz : 0 < z.re) (n : ℕ) :
    let K := (fun (n : ℕ) (t : ℝ) => (t:ℂ)^(z+n) / ∏ i ∈ Finset.range (n+1), (z+i))
    ∀ y : ℝ, 0 < y → HasDerivAt (K (n+1)) (K n y) y := by
  intro K y hy
  have v := ((hasDerivAt_id' (y:ℂ)).cpow_const (c:=z+((n+1:ℕ):ℂ))
    (Complex.ofReal_mem_slitPlane.mpr hy)).comp_ofReal
  have nz : z+((n+1:ℕ):ℂ) ≠ 0 := by
    intro h
    have t := congrArg Complex.re h
    simp at t
    linarith [show 0 ≤ (n:ℝ) by positivity]
  unfold K
  have w := (v.div_const (∏ i ∈ Finset.range (n+1+1), (z+i)))
  rw [Finset.prod_range_succ (n:=n+1), mul_one,
    show z+((n+1:ℕ):ℂ)-1 = z+n by push_cast;ring, mul_comm _ (z+((n+1:ℕ):ℂ)),
    mul_div_mul_left _ _ nz] at w
  rw [Finset.prod_range_succ (n:=n+1), mul_comm _ (z+((n+1:ℕ):ℂ))]
  exact w

lemma smallK {z : ℂ} (hz : 0 < z.re) {h : ℝ} (hh : 0 < h)
    (n : ℕ) {x M : ℝ} (hx : 0 < x) :
    let D := (fun (f : ℝ → ℂ) (y : ℝ) => f (y+h) - f y)
    let K := (fun (n : ℕ) (t : ℝ) => (t:ℂ)^(z+n) / ∏ i ∈ Finset.range (n+1), (z+i))
    (∀ y ∈ Set.Icc x (x+n*h), y^z.re / ‖z‖ ≤ M) →
    ‖D^[n] (K n) x‖ ≤ M*h^n := by
  intro D K
  induction n generalizing x with
  | zero =>
    intro u
    have b := u x (by simp)
    simpa [K, Complex.norm_cpow_eq_rpow_re_of_pos hx, norm_div] using b
  | succ n ih =>
    intro u
    rw [pow_succ, ← mul_assoc]
    apply diffStep hh n (derivK hz n) hx
    intro y hy
    obtain ⟨a,b⟩ := hy
    apply ih (by linarith)
    intro t ht
    obtain ⟨c,d⟩ := ht
    exact u t ⟨a.trans c, by push_cast;linarith⟩

lemma powerAt {x y b : ℝ} (hx : 0 < x) (hy : 0 < y) (hu : y ≤ 1.004*x)
    (h : 0 ≤ b) (hb : b ≤ 5) : y^b ≤ 2*x^b := by
  have w := Real.rpow_le_rpow hy.le hu h
  rw [Real.mul_rpow (by norm_num) hx.le] at w
  refine w.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  apply (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 1.004) hb).trans
  norm_num

lemma allDiff {h : ℝ} (hh : 0 < h) (n : ℕ) {x M : ℝ} {f : ℝ → ℂ} :
    let D := (fun (f : ℝ → ℂ) (y : ℝ) => f (y+h) - f y)
    (∀ y ∈ Set.Icc x (x+n*h), ‖f y‖ ≤ M) → ‖D^[n] f x‖ ≤ 2^n*M := by
  intro D
  induction n generalizing x with
  | zero =>
    intro u
    simpa using u x (by simp)
  | succ n ih =>
    intro u
    rw [Function.iterate_succ_apply']
    apply (norm_sub_le _ _).trans
    have a := ih (x:=x+h) (by
      intro y hy
      obtain ⟨p,q⟩ := hy
      exact u y ⟨by linarith, by push_cast;linarith⟩)
    have b := ih (x:=x) (by
      intro y hy
      obtain ⟨p,q⟩ := hy
      exact u y ⟨p, by push_cast;linarith⟩)
    exact (add_le_add a b).trans (le_of_eq (by ring))

lemma offset {z : ℂ} (hz : 0 < z.re) :
    ‖z‖^5 ≤ ‖∏ i ∈ Finset.range 5, (z+i)‖ := by
  rw [norm_prod]
  calc
    _ = ∏ _i ∈ Finset.range 5, ‖z‖ := by simp
    _ ≤ _ := by
      refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => ?_
      have le : ‖z‖^2 ≤ ‖z+i‖^2 := by
        simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
          Complex.natCast_re,Complex.natCast_im,add_zero]
        nlinarith [show 0 ≤ (i:ℝ) by positivity]
      nlinarith [norm_nonneg z, norm_nonneg (z+i)]

lemma largeK {z : ℂ} (hz : 0 < z.re) (hu : z.re < 1)
    {h x : ℝ} (hh : 0 < h) (hx : 0 < x) (he : h ≤ 0.001*x) :
    let D := (fun (f : ℝ → ℂ) (y : ℝ) => f (y+h) - f y)
    let K := (fun (n : ℕ) (t : ℝ) => (t:ℂ)^(z+n) / ∏ i ∈ Finset.range (n+1), (z+i))
    ‖D^[4] (K 4) x‖ ≤ 32 * x^z.re * x^4 / ‖z‖^5 := by
  intro D K
  have zn : 0 < ‖z‖ := norm_pos_iff.mpr (by intro e; simp [e] at hz)
  have b : ∀ y ∈ Set.Icc x (x+(4:ℕ)*h), ‖K 4 y‖ ≤ 2*x^(z.re+((4:ℕ):ℝ)) / ‖z‖^5 := by
    intro y hy
    obtain ⟨m,p⟩ := hy
    have yp : 0 < y := hx.trans_le m
    unfold K
    rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos yp, Complex.add_re, Complex.natCast_re]
    refine div_le_div₀ (by positivity) ?_ (by positivity) (offset hz)
    exact powerAt hx yp (by norm_num at p;linarith) (by positivity) (by norm_num;linarith)
  apply (allDiff hh 4 (x:=x) (f:=K 4) b).trans
  rw [Real.rpow_add_natCast hx.ne']
  exact le_of_eq (by ring)

/-- Apply the difference bound for high zeros and the derivative bound
for low zeros to the same explicit formula. -/
lemma transfer (E : ∀ x : ℝ, 9223372036854775808 ≤ x → ∀ h : ℝ, 0 < h → h ≤ 0.001*x →
    let A := (fun (f : ℝ → ℝ) (y : ℝ) => ∫ t in (0:ℝ)..h, f (y+t))
    let D := (fun (f : ℝ → ℂ) (y : ℝ) => f (y+h) - f y)
    let K := fun (z : ℂ) (t : ℝ) => (t:ℂ)^(z+((4:ℕ):ℂ)) / ∏ i ∈ Finset.range 5, (z+i)
    ∃ S : Finset ℂ, (∀ z ∈ S, riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1) ∧
      A^[4] psi x - h^4*(x+2*h) ≤ 10*h^4 -
        ∑ z ∈ S, ((analyticOrderAt riemannZeta z).toNat : ℝ) * (D^[4] (K z) x).re) :
    ∀ x : ℝ, 9223372036854775808 ≤ x → ∀ δ : ℝ, 0 < δ → δ ≤ 0.001 →
    ∃ A B : Finset ℂ,
    (∀ z ∈ A, riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ ‖z‖ ≤ 3000000000000) ∧
    (∀ z ∈ B, riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ 3000000000000 < ‖z‖) ∧
    psi x - x ≤ 2*δ*x + 10 +
      2 * (∑ z ∈ A, ((analyticOrderAt riemannZeta z).toNat : ℝ) / ‖z‖ * x ^ z.re) +
      32 / δ^4 * (∑ z ∈ B, ((analyticOrderAt riemannZeta z).toNat : ℝ) / ‖z‖^5 * x ^ z.re) := by
  intro x hx δ p u
  let h := δ*x
  have xp : 0 < x := by linarith
  have hp : 0 < h := mul_pos p xp
  have hu : h ≤ 0.001*x := mul_le_mul_of_nonneg_right u xp.le
  let D := (fun (f : ℝ → ℂ) (y : ℝ) => f (y+h) - f y)
  let K := fun (z : ℂ) (t : ℝ) => (t:ℂ)^(z+((4:ℕ):ℂ)) / ∏ i ∈ Finset.range 5, (z+i)
  let w := fun z : ℂ => ((analyticOrderAt riemannZeta z).toNat : ℝ) * (D^[4] (K z) x).re
  obtain ⟨S,hs,e⟩ := E x hx h hp hu
  let L := S.filter (fun z => ‖z‖ ≤ 3000000000000)
  let U := S.filter (fun z => ¬ ‖z‖ ≤ 3000000000000)
  have l : ∀ z ∈ L, riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ ‖z‖ ≤ 3000000000000 := by
    intro z hz
    obtain ⟨m,a⟩ := mem_filter.mp hz
    obtain ⟨b,c,d⟩ := hs z m
    exact ⟨b,c,d,a⟩
  have r : ∀ z ∈ U, riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ 3000000000000 < ‖z‖ := by
    intro z hz
    obtain ⟨m,a⟩ := mem_filter.mp hz
    obtain ⟨b,c,d⟩ := hs z m
    exact ⟨b,c,d,lt_of_not_ge a⟩
  refine ⟨L,U,l,r,?_⟩
  have signed (z : ℂ) : -w z ≤ ((analyticOrderAt riemannZeta z).toNat : ℝ) * ‖D^[4] (K z) x‖ := by
    unfold w
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left
      ((neg_le_abs _).trans (Complex.abs_re_le_norm _)) (by positivity)
  have low : -(∑ z ∈ L, w z) ≤
      (2 * (∑ z ∈ L, ((analyticOrderAt riemannZeta z).toNat : ℝ) / ‖z‖ * x ^ z.re)) * h^4 := by
    rw [← Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro z hz
    obtain ⟨_,a,b,_⟩ := l z hz
    have s : ‖D^[4] (K z) x‖ ≤ (2*x^z.re / ‖z‖)*h^4 := by
      apply smallK a hp 4 xp
      intro y hy
      obtain ⟨c,d⟩ := hy
      apply div_le_div_of_nonneg_right _ (norm_nonneg _)
      exact powerAt xp (xp.trans_le c) (by norm_num at d;linarith) a.le (by linarith)
    exact ((signed z).trans (mul_le_mul_of_nonneg_left s (by positivity))).trans
      (le_of_eq (by ring))
  have high : -(∑ z ∈ U, w z) ≤
      (32 / δ^4 * (∑ z ∈ U, ((analyticOrderAt riemannZeta z).toNat : ℝ) / ‖z‖^5 * x ^ z.re)) * h^4 := by
    rw [← Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro z hz
    obtain ⟨_,a,b,_⟩ := r z hz
    have s : ‖D^[4] (K z) x‖ ≤ 32*x^z.re * x^4 / ‖z‖^5 := largeK a b hp xp hu
    refine ((signed z).trans (mul_le_mul_of_nonneg_left s (by positivity))).trans (le_of_eq ?_)
    unfold h
    rw [mul_pow]
    field_simp
  have split : ∑ z ∈ L, w z + ∑ z ∈ U, w z = ∑ z ∈ S, w z :=
    Finset.sum_filter_add_sum_filter_not S (fun z => ‖z‖ ≤ 3000000000000) w
  have first := (boxLower h hp 4).2 x
  have eq : h = δ*x := rfl
  change _ - _ ≤ 10*h^4 - ∑ z ∈ S, w z at e
  apply le_of_mul_le_mul_right _ (show 0 < h^4 by positivity)
  have bias : 2*δ*x*h^4 = h^4 * (2*h) := by rw [mul_assoc 2 δ, ← eq];ring
  linarith only [low,high,split,e,first,bias]

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro sample form loc cnt n lo
  by_cases h : n < 9223372036854775808
  · exact finite sample n lo h
  exact spectral (transfer form) loc cnt (by exact_mod_cast le_of_not_gt h)

end OMA.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
