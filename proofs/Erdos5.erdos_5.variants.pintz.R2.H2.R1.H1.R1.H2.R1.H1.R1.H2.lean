import OMAReductions.R_Erdos5_erdos_5_variants_pintz_R2_H2_R1_H1_R1_H2_R1_H1_R1

-- Step Erdos5.erdos_5.variants.pintz.R2.H2.R1.H1.R1.H2.R1.H1.R1.H2: hypothesis H2 of reduction Erdos5.erdos_5.variants.pintz.R2.H2.R1.H1.R1.H2.R1.H1.R1
-- Credit: @evowizz
-- Banks-Freiberg-Maynard (arXiv:1404.5094) Lemma 4.5 (iii): a Selberg upper-bound sieve on n + h j0 with
-- support 1/4 - 2 delta, the Bombieri-Vinogradov expansion, and Lemma 4.4 (after Polymath8b) for the main term.

open Filter Real Finset MeasureTheory
open scoped Classical Nat ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius

namespace T2

def H2 : Prop :=
∀ c : ℝ, 0 < c → ∀ k : ℕ, 0 < k → ∀ δ : ℝ, 0 < δ → δ < 1 / 20 → ∀ (m:ℕ) (F : Fin m → Fin k → ℝ → ℝ),
(∀ j l, ContDiff ℝ (⊤ : ℕ∞) (F j l) ∧ HasCompactSupport (F j l) ∧ ∀ t, 0 ≤ F j l t) →
(∀ j (t : Fin k → ℝ), (∀ l, 0 ≤ t l) → ∏ l, F j l (t l) ≠ 0 → ∑ l, t l ≤ δ) →
∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C : ℝ, C₀ ≤ C → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
∀ K η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ Z : ℕ,
(Z = 1 ∨ (Z.Prime ∧ c * log (log (N:ℝ)) ≤ (Z:ℝ))) →
(∀ q₀ : ℕ, Squarefree q₀ → (q₀:ℝ) < (N:ℝ) ^ (2 * ε) →
(∀ p ∈ q₀.primeFactors, (p:ℝ) < (N:ℝ) ^ ((2 * ε) / log (log (N:ℝ)))) →
∀ x : ℕ, N ≤ x → x ≤ 3 * N → ∃ M : ℕ → ℝ,
(∀ q ∈ (range ⌈(N:ℝ) ^ ((1:ℝ) / 2 - δ)⌉₊).filter (fun q => 0 < q ∧ q₀ ∣ q ∧ q.Coprime Z),
∀ a : ℕ, a.Coprime q →
|(∑ n ∈ (Icc 1 x).filter (fun n => n % q = a % q), Λ n) - (∑ n ∈ Icc 1 x, Λ n) / (φ q : ℝ)| ≤ M q) ∧
(∑ q ∈ (range ⌈(N:ℝ) ^ ((1:ℝ) / 2 - δ)⌉₊).filter (fun q => 0 < q ∧ q₀ ∣ q ∧ q.Coprime Z),
M q) ≤ K * (N:ℝ) / ((φ q₀ : ℝ) * (log (N:ℝ)) ^ C)) →
∀ (h : Fin k → ℕ) (b:ℕ), (∀ i, h i ≤ N) →
(∀ i j, i < j → ∀ p : ℕ, p.Prime → (p:ℤ) ∣ (h j : ℤ) - (h i : ℤ) → (p:ℝ) ≤ ε * log (N:ℝ)) →
(∀ p : ℕ, p.Prime → (p:ℝ) ≤ ε * log (N:ℝ) → p ≠ Z → ∀ i, ¬ p ∣ b + h i) →
∀ W : ℕ, W = ∏ p ∈ (range (⌊ε * log N⌋₊ + 1)).filter (fun p => p.Prime ∧ p ≠ Z), p →
∀ A : ℝ, A = N / W * (W / (φ W * log N)) ^ k →
∀ w : ℕ → ℝ, (∀ n, w n = if ∀ p : ℕ, p.Prime → (p:ℝ) ≤ ε * log N → p ≠ Z → n ≡ b [MOD p] then
(∑ d ∈ Fintype.piFinset fun i => (n + h i).divisors, if (∏ i, d i).Coprime Z then
(∏ i, (μ (d i) : ℝ)) * ∑ j, ∏ l, F j l (log (d l) / log N) else 0) ^ 2 else 0) →
∀ L : Fin k → Fin k → ℝ, (∀ i₀ j₀, L i₀ j₀ =
∫ t in Set.univ.pi fun i => if i = i₀ ∨ i = j₀ then Set.Icc (0:ℝ) 1 else Set.Ici 0,
(∫ u in Set.Ici (0:ℝ), ∫ v in Set.Ici (0:ℝ),
∑ j, ∏ l, deriv (F j l) (Function.update (Function.update t i₀ u) j₀ v l)) ^ 2) →
∀ i₀ j₀, i₀ ≠ j₀ → (∑ n ∈ Ioc N (2 * N), if (n + h i₀).Prime ∧ (n + h j₀).Prime then w n else 0) ≤
(4 / (1 - 8 * δ) + η) * A * L i₀ j₀

end T2

-- ===== from BfmP3 =====

open Filter Real Finset MeasureTheory
open scoped Classical Nat ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius

namespace Target3

def H3 : Prop :=
∀ k : ℕ, ∀ δ : ℝ, 0 < δ → δ < 1 / 20 → ∀ (m:ℕ) (F : Fin m → Fin k → ℝ → ℝ),
(∀ j l, ContDiff ℝ (⊤ : ℕ∞) (F j l) ∧ HasCompactSupport (F j l) ∧ ∀ t, 0 ≤ F j l t) →
(∀ j (t : Fin k → ℝ), (∀ l, 0 ≤ t l) → ∏ l, F j l (t l) ≠ 0 → ∑ l, t l ≤ δ) →
∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C : ℝ, C₀ ≤ C → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
∀ K η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ Z : ℕ, (Z = 1 ∨ Z.Prime) →
(∀ q₀ : ℕ, Squarefree q₀ → (q₀:ℝ) < (N:ℝ) ^ (2 * ε) →
(∀ p ∈ q₀.primeFactors, (p:ℝ) < (N:ℝ) ^ ((2 * ε) / log (log N))) →
∀ x : ℕ, N ≤ x → x ≤ 3 * N → ∃ M : ℕ → ℝ,
(∀ q ∈ (range ⌈(N:ℝ) ^ ((1:ℝ) / 2 - δ)⌉₊).filter (fun q => 0 < q ∧ q₀ ∣ q ∧ q.Coprime Z),
∀ a : ℕ, a.Coprime q →
|(∑ n ∈ (Icc 1 x).filter (fun n => n % q = a % q), Λ n) - (∑ n ∈ Icc 1 x, Λ n) / (φ q : ℝ)| ≤ M q) ∧
(∑ q ∈ (range ⌈(N:ℝ) ^ ((1:ℝ) / 2 - δ)⌉₊).filter (fun q => 0 < q ∧ q₀ ∣ q ∧ q.Coprime Z),
M q) ≤ K * N / (φ q₀ * log N ^ C)) →
∀ (h : Fin k → ℕ) b, (∀ i, h i ≤ N) →
(∀ i j, i < j → ∀ p : ℕ, p.Prime → (p:ℤ) ∣ h j - h i → (p:ℝ) ≤ ε * log N) →
(∀ p : ℕ, p.Prime → (p:ℝ) ≤ ε * log N → p ≠ Z → ∀ i, ¬ p ∣ b + h i) →
∀ W : ℕ, W = ∏ p ∈ (range (⌊ε * log N⌋₊ + 1)).filter (fun p => p.Prime ∧ p ≠ Z), p →
∀ w : ℕ → ℝ, (∀ n, w n = if ∀ p : ℕ, p.Prime → (p:ℝ) ≤ ε * log N → p ≠ Z → n ≡ b [MOD p] then
(∑ d ∈ Fintype.piFinset fun i => (n + h i).divisors, if (∏ i, d i).Coprime Z then
(∏ i, (μ (d i) : ℝ)) * ∑ j, ∏ l, F j l (log (d l) / log N) else 0) ^ 2 else 0) →
∀ i₀, (1 - η) * (N / (φ W * log N) *
∑ d ∈ Fintype.piFinset fun _ => Icc 1 N, ∑ e ∈ Fintype.piFinset fun _ => Icc 1 N,
if d i₀ = 1 ∧ e i₀ = 1 ∧ (∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) ∧ (∏ i, d i * e i).Coprime (W * Z) then
(∏ i, (μ (d i) : ℝ)) * (∑ j, ∏ l, F j l (log (d l) / log N)) * ((∏ i, (μ (e i) : ℝ)) *
∑ j, ∏ l, F j l (log (e l) / log N)) / ∏ i, (φ ((d i).lcm (e i)) : ℝ) else 0) ≤
(∑ n ∈ Ioc N (2 * N), if (n + h i₀).Prime then w n else 0) + η * (N / W * (W / (φ W * log N)) ^ k)


noncomputable def E (t : ℝ) : ℝ := Chebyshev.psi (exp t) * exp (-t) - 1

lemma E_meas : Measurable E := by
  have : Measurable Chebyshev.psi := Chebyshev.psi_mono.measurable
  unfold E; fun_prop

lemma E_bound : ∃ B : ℝ, 1 ≤ B ∧ ∀ t, |E t| ≤ B := by
  refine ⟨log 4 + 5, by linarith [Real.log_pos (by norm_num : (1:ℝ) < 4)], fun t => ?_⟩
  have h1 := Chebyshev.psi_le_const_mul_self (exp_pos t).le
  have h0 := Chebyshev.psi_nonneg (exp t)
  have h2 : Chebyshev.psi (exp t) * exp (-t) ≤ log 4 + 4 := by
    calc _ ≤ (log 4 + 4) * exp t * exp (-t) := by gcongr
      _ = _ := by rw [mul_assoc, ← exp_add]; simp
  have h3 : 0 ≤ Chebyshev.psi (exp t) * exp (-t) := by positivity
  have h4 := Real.log_pos (by norm_num : (1:ℝ) < 4)
  unfold E
  rw [abs_le]; constructor <;> linarith

lemma E_slow {s t : ℝ} (h : s ≤ t) : exp (s - t) * (E s + 1) ≤ E t + 1 := by
  have := Chebyshev.psi_mono (exp_le_exp.2 h)
  have h1 : exp (s - t) * exp (-s) = exp (-t) := by rw [← exp_add]; ring_nf
  unfold E
  calc _ = Chebyshev.psi (exp s) * (exp (s - t) * exp (-s)) := by ring
    _ ≤ Chebyshev.psi (exp t) * exp (-t) := by rw [h1]; gcongr
    _ = _ := by ring

/-- continuous extension of the Laplace transform -/
noncomputable def g (z : ℂ) : ℂ :=
  (ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux (1 : ZMod 1) (1 + z) - 1) / (1 + z)

lemma g_cont : ContinuousOn g {z | 0 ≤ z.re} := by
  unfold g
  refine ContinuousOn.div (ContinuousOn.sub ?_ continuousOn_const) (by fun_prop) ?_
  · refine (ArithmeticFunction.vonMangoldt.continuousOn_LFunctionResidueClassAux (1 : ZMod 1)).comp
      (by fun_prop) ?_
    intro z hz
    simp only [Set.mem_ofPred_eq] at hz ⊢
    simpa using hz
  · intro z hz h
    simp only [Set.mem_ofPred_eq] at hz
    have := congrArg Complex.re h
    simp at this; linarith

lemma laplace_int {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ => Complex.exp (-z * t)) (Set.Ioi 0) := by
  have := integrableOn_exp_mul_complex_Ioi (a := -z) (by simpa using hz) 0
  exact this

lemma laplace_E_int {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ => (E t : ℂ) * Complex.exp (-z * t)) (Set.Ioi 0) := by
  obtain ⟨B, -, hB⟩ := E_bound
  refine (laplace_int hz).bdd_mul (c := B) ?_ ?_
  · exact (Complex.measurable_ofReal.comp E_meas).aestronglyMeasurable
  · exact ae_of_all _ fun t => by simpa using hB t

lemma residue_one : (ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod 1)) = fun n => Λ n := by
  ext n
  simp only [ArithmeticFunction.vonMangoldt.residueClass, Set.indicator_apply]
  rw [if_pos]
  exact Subsingleton.elim _ _

lemma laplace_E {z : ℂ} (hz : 0 < z.re) :
    ∫ t in Set.Ioi (0:ℝ), (E t : ℂ) * Complex.exp (-z * t) = g z := by
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have h1z : 1 + z ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  have hs : 1 < (1 + z).re := by simpa using hz
  have hO : (fun n : ℕ ↦ ∑ k ∈ Icc 1 n, Λ k) =O[atTop] fun n ↦ ((n : ℝ)) ^ (1:ℝ) := by
    refine Asymptotics.IsBigO.of_bound (log 4 + 4) (Eventually.of_forall fun n => ?_)
    have h := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg (α := ℝ) n)
    have h0 := Chebyshev.psi_nonneg n
    have : Chebyshev.psi n = ∑ k ∈ Icc 1 n, Λ k := by
      unfold Chebyshev.psi; rw [Nat.floor_natCast]; rfl
    rw [← this, Real.norm_of_nonneg h0, rpow_one, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact h
  have hL := LSeries_eq_mul_integral_of_nonneg (fun n => Λ n) zero_le_one hs hO
    (fun n => ArithmeticFunction.vonMangoldt_nonneg)
  have hA := ArithmeticFunction.vonMangoldt.eqOn_LFunctionResidueClassAux
    (a := (1 : ZMod 1)) isUnit_one hs
  simp only [residue_one] at hA
  -- substitution
  have hsub : ∫ t in Set.Ioi (1 : ℝ), (∑ k ∈ Icc 1 ⌊t⌋₊, (Λ k : ℂ)) * (t:ℂ) ^ (-((1 + z) + 1)) =
      ∫ t in Set.Ioi (0:ℝ), ((E t : ℂ) + 1) * Complex.exp (-z * t) := by
    have himg : Set.Ioi (1:ℝ) = Real.exp '' Set.Ioi 0 := by
      ext x; constructor
      · intro hx
        have hx : 1 < x := hx
        exact ⟨log x, Real.log_pos hx, Real.exp_log (by linarith)⟩
      · rintro ⟨y, hy, rfl⟩
        exact Real.one_lt_exp_iff.2 hy
    rw [himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    have h1 : (∑ k ∈ Icc 1 ⌊exp t⌋₊, (Λ k : ℂ)) = (Chebyshev.psi (exp t) : ℂ) := by
      unfold Chebyshev.psi; push_cast; rfl
    have h2 : ((exp t : ℝ) : ℂ) ^ (-((1 + z) + 1)) = Complex.exp (-(1 + z + 1) * t) := by
      rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (exp_pos t).ne'), ← Complex.ofReal_log
        (exp_pos t).le, Real.log_exp]
      ring_nf
    simp only [h1, h2, E, abs_of_pos (exp_pos t), Complex.real_smul]
    push_cast
    rw [sub_add_cancel, show -(1 + z + 1) * (t:ℂ) = -t + (-t + -z * t) by ring, Complex.exp_add,
      Complex.exp_add]
    have : Complex.exp t * Complex.exp (-t) = 1 := by rw [← Complex.exp_add]; simp
    linear_combination (Chebyshev.psi (exp t) : ℂ) * Complex.exp (-t) * Complex.exp (-z * t) * this
  have hsplit : ∫ t in Set.Ioi (0:ℝ), ((E t : ℂ) + 1) * Complex.exp (-z * t) =
      (∫ t in Set.Ioi (0:ℝ), (E t : ℂ) * Complex.exp (-z * t)) + 1 / z := by
    simp_rw [add_mul, one_mul]
    rw [integral_add (laplace_E_int hz) (laplace_int hz)]
    congr 1
    have := integral_exp_mul_complex_Ioi (a := -z) (by simpa using hz) 0
    rw [this]; simp
  unfold g
  rw [hA]
  simp only [Nat.totient_one, Nat.cast_one, inv_one, add_sub_cancel_left]
  rw [hL, hsub, hsplit]
  field_simp
  ring


noncomputable def kk (l t : ℝ) : ℝ := 2 * (1 - cos (l * t)) / t ^ 2

lemma kk_nonneg (l t : ℝ) : 0 ≤ kk l t := by
  unfold kk; have := Real.cos_le_one (l * t); positivity [sub_nonneg.2 this]

lemma kk_meas (l : ℝ) : Measurable (kk l) := by unfold kk; fun_prop

lemma kk_le (l t : ℝ) : kk l t ≤ (l ^ 2 + 4) * (1 + t ^ 2)⁻¹ := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [kk]; positivity
  have ht2 : 0 < t ^ 2 := by positivity
  have h1 := Real.one_sub_sq_div_two_le_cos (x := l * t)
  have h2 := Real.neg_one_le_cos (l * t)
  unfold kk
  rw [← div_eq_mul_inv, div_le_div_iff₀ ht2 (by positivity)]
  nlinarith

lemma kk_int (l u : ℝ) : Integrable (fun t => kk l (u - t)) := by
  have h : Integrable (kk l) := by
    refine Integrable.mono' (integrable_inv_one_add_sq.const_mul (l ^ 2 + 4))
      (kk_meas l).aestronglyMeasurable (ae_of_all _ fun t => ?_)
    rw [Real.norm_of_nonneg (kk_nonneg _ _)]; exact kk_le l t
  exact h.comp_sub_left u

lemma kk_fourier {l t : ℝ} (hl : 0 ≤ l) (ht : t ≠ 0) :
    ∫ y in Set.Icc (-l) l, ((l - |y| : ℝ) : ℂ) * Complex.exp (Complex.I * y * t) = kk l t := by
  have hT : (t:ℂ) ≠ 0 := by exact_mod_cast ht
  have hI : Complex.I * (t:ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hT
  have hcont : Continuous fun y : ℝ =>
      ((l - |y| : ℝ) : ℂ) * Complex.exp (Complex.I * y * t) := by fun_prop
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    ← intervalIntegral.integral_add_adjacent_intervals (b := 0)
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  have hexp : ∀ y : ℝ, HasDerivAt (fun y : ℝ => Complex.exp (Complex.I * y * t))
      (Complex.exp (Complex.I * y * t) * (Complex.I * t)) y := by
    intro y
    have := ((Complex.ofRealCLM.hasDerivAt (x := y)).const_mul Complex.I).mul_const (t:ℂ)
    simpa using this.cexp
  have hid : ∀ y : ℝ, HasDerivAt (fun y : ℝ => (y:ℂ)) 1 y := fun y => by
    simpa using (hasDerivAt_id y).ofReal_comp
  have h1 : ∫ y in (-l)..0, ((l - |y| : ℝ) : ℂ) * Complex.exp (Complex.I * y * t) =
      ((l + (0:ℝ)) * Complex.exp (Complex.I * (0:ℝ) * t) / (Complex.I * t) -
        Complex.exp (Complex.I * (0:ℝ) * t) / (Complex.I * t) ^ 2) -
      ((l + (-l:ℝ)) * Complex.exp (Complex.I * (-l:ℝ) * t) / (Complex.I * t) -
        Complex.exp (Complex.I * (-l:ℝ) * t) / (Complex.I * t) ^ 2) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y : ℝ => (l + y) * Complex.exp (Complex.I * y * t) / (Complex.I * t) -
        Complex.exp (Complex.I * y * t) / (Complex.I * t) ^ 2) ?_ (hcont.intervalIntegrable _ _)
    intro y hy
    rw [Set.uIcc_of_le (by linarith)] at hy
    rw [abs_of_nonpos hy.2]
    convert! ((((hid y).const_add (l:ℂ)).mul (hexp y)).div_const (Complex.I * t)).sub
      ((hexp y).div_const ((Complex.I * t) ^ 2)) using 1
    push_cast; field_simp; ring
  have h2 : ∫ y in (0:ℝ)..l, ((l - |y| : ℝ) : ℂ) * Complex.exp (Complex.I * y * t) =
      ((l - (l:ℝ)) * Complex.exp (Complex.I * (l:ℝ) * t) / (Complex.I * t) +
        Complex.exp (Complex.I * (l:ℝ) * t) / (Complex.I * t) ^ 2) -
      ((l - (0:ℝ)) * Complex.exp (Complex.I * (0:ℝ) * t) / (Complex.I * t) +
        Complex.exp (Complex.I * (0:ℝ) * t) / (Complex.I * t) ^ 2) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y : ℝ => (l - y) * Complex.exp (Complex.I * y * t) / (Complex.I * t) +
        Complex.exp (Complex.I * y * t) / (Complex.I * t) ^ 2) ?_ (hcont.intervalIntegrable _ _)
    intro y hy
    rw [Set.uIcc_of_le hl] at hy
    rw [abs_of_nonneg hy.1]
    convert! ((((hid y).const_sub (l:ℂ)).mul (hexp y)).div_const (Complex.I * t)).add
      ((hexp y).div_const ((Complex.I * t) ^ 2)) using 1
    push_cast; field_simp; ring
  rw [h1, h2]
  have hc : (Complex.exp (Complex.I * l * t) + Complex.exp (Complex.I * (-l:ℝ) * t)) =
      2 * Complex.cos (l * t) := by
    rw [Complex.two_cos]; push_cast; ring_nf
  unfold kk
  push_cast at hc ⊢
  have hI2 : (Complex.I * (t:ℂ)) ^ 2 = - (t:ℂ) ^ 2 := by rw [mul_pow, Complex.I_sq]; ring
  rw [hI2]
  simp only [mul_zero, zero_mul, Complex.exp_zero, sub_self, add_neg_cancel, zero_div]
  have hI3 : Complex.I ≠ 0 := Complex.I_ne_zero
  generalize Complex.exp (Complex.I * l * t) = a at *
  generalize Complex.exp (Complex.I * -l * t) = b at *
  generalize Complex.cos (l * t) = c at *
  field_simp
  linear_combination (-Complex.I) * hc

lemma fubini {l : ℝ} (hl : 0 ≤ l) (u : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∫ t in Set.Ioi (0:ℝ), (E t : ℂ) * Complex.exp (-σ * t) * kk l (u - t) =
    ∫ y in Set.Icc (-l) l, ((l - |y| : ℝ) : ℂ) * Complex.exp (Complex.I * y * u) *
      g (σ + Complex.I * y) := by
  obtain ⟨B, -, hB⟩ := E_bound
  have hne : ∀ᵐ t : ℝ, t ≠ u := compl_mem_ae_iff.2 (measure_singleton u)
  have h1 : ∫ t in Set.Ioi (0:ℝ), (E t : ℂ) * Complex.exp (-σ * t) * kk l (u - t) =
      ∫ t in Set.Ioi (0:ℝ), ∫ y in Set.Icc (-l) l, (E t : ℂ) * Complex.exp (-σ * t) *
        (((l - |y| : ℝ) : ℂ) * Complex.exp (Complex.I * y * (u - t : ℝ))) := by
    refine integral_congr_ae ((ae_restrict_of_ae hne).mono fun t ht => ?_)
    simp only
    rw [integral_const_mul, kk_fourier hl (sub_ne_zero.2 (Ne.symm ht))]
  rw [h1, integral_integral_swap]
  · refine setIntegral_congr_fun measurableSet_Icc fun y _ => ?_
    rw [← laplace_E (z := σ + Complex.I * y) (by simpa using hσ), ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only
    have : Complex.exp (-σ * t) * Complex.exp (Complex.I * y * (u - t : ℝ)) =
        Complex.exp (Complex.I * y * u) * Complex.exp (-(σ + Complex.I * y) * t) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; push_cast; ring_nf
    linear_combination (E t : ℂ) * ((l - |y| : ℝ) : ℂ) * this
  · have hf : Integrable (fun t : ℝ => (E t : ℂ) * Complex.exp (-σ * t))
        (volume.restrict (Set.Ioi 0)) := laplace_E_int (z := σ) (by simpa using hσ)
    have hg : Integrable (fun y : ℝ => ((l - |y| : ℝ) : ℂ)) (volume.restrict (Set.Icc (-l) l)) :=
      (Continuous.continuousOn (by fun_prop)).integrableOn_compact isCompact_Icc
    have hp := hf.mul_prod hg
    refine (hp.mul_bdd (c := 1) (g := fun p : ℝ × ℝ =>
      Complex.exp (Complex.I * p.2 * (u - p.1 : ℝ))) (Continuous.aestronglyMeasurable
        (by fun_prop)) (ae_of_all _ fun p => ?_)).congr (ae_of_all _ fun p => ?_)
    · rw [Complex.norm_exp]; simp
    · simp only [Function.uncurry]; ring

lemma limit_id {l : ℝ} (hl : 0 ≤ l) (u : ℝ) :
    ∫ t in Set.Ioi (0:ℝ), (E t : ℂ) * kk l (u - t) =
    ∫ y in Set.Icc (-l) l, ((l - |y| : ℝ) : ℂ) * Complex.exp (Complex.I * y * u) *
      g (Complex.I * y) := by
  obtain ⟨B, hB1, hB⟩ := E_bound
  have hL : Tendsto (fun σ : ℝ => ∫ t in Set.Ioi (0:ℝ), (E t : ℂ) * Complex.exp (-σ * t) *
      kk l (u - t)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ t in Set.Ioi (0:ℝ), (E t : ℂ) * kk l (u - t))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t => B * kk l (u - t))
      (Eventually.of_forall fun σ => ?_) ?_ ((kk_int l u).integrableOn.const_mul B)
      (ae_of_all _ fun t => ?_)
    · have h1 := Complex.measurable_ofReal.comp E_meas
      have h2 := Complex.measurable_ofReal.comp ((kk_meas l).comp (measurable_const.sub
        measurable_id : Measurable fun t : ℝ => u - t))
      have h3 : Measurable fun t : ℝ => Complex.exp (-σ * t) := by fun_prop
      exact ((h1.mul h3).mul h2).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with σ hσ
      refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_
      have hσ : 0 < σ := hσ
      have ht : 0 < t := ht
      have h1 : ‖Complex.exp (-σ * t)‖ ≤ 1 := by
        rw [Complex.norm_exp]; simp; positivity
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (kk_nonneg _ _)]
      refine mul_le_mul_of_nonneg_right ?_ (kk_nonneg _ _)
      calc _ ≤ B * 1 := mul_le_mul (hB t) h1 (norm_nonneg _) (by linarith)
        _ = B := mul_one _
    · have : Tendsto (fun σ : ℝ => (E t : ℂ) * Complex.exp (-σ * t) * kk l (u - t)) (nhds 0)
          (nhds ((E t : ℂ) * Complex.exp (-(0:ℝ) * t) * kk l (u - t))) :=
        (Continuous.tendsto (by fun_prop) 0)
      simpa using this.mono_left nhdsWithin_le_nhds
  have hK : IsCompact ((fun p : ℝ × ℝ => (p.1 : ℂ) + Complex.I * p.2) ''
      (Set.Icc 0 1 ×ˢ Set.Icc (-l) l)) :=
    (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (g_cont.mono (by
    rintro _ ⟨p, hp, rfl⟩
    simpa using hp.1.1))
  have hgy : ∀ σ : ℝ, 0 ≤ σ → Continuous (fun y : ℝ => g (σ + Complex.I * y)) := by
    intro σ hσ
    exact g_cont.comp_continuous (by fun_prop) (fun y => by simpa using hσ)
  have hR : Tendsto (fun σ : ℝ => ∫ y in Set.Icc (-l) l, ((l - |y| : ℝ) : ℂ) *
      Complex.exp (Complex.I * y * u) * g (σ + Complex.I * y)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ y in Set.Icc (-l) l, ((l - |y| : ℝ) : ℂ) * Complex.exp (Complex.I * y * u) *
      g (Complex.I * y))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun y => l * M) ?_ ?_
      (integrable_const _) (ae_of_all _ fun y => ?_)
    · filter_upwards [self_mem_nhdsWithin] with σ hσ
      have := hgy σ (le_of_lt hσ)
      exact Continuous.aestronglyMeasurable (by fun_prop)
    · filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with σ hσ
      refine (ae_restrict_mem measurableSet_Icc).mono fun y hy => ?_
      have h1 : ‖Complex.exp (Complex.I * y * u)‖ = 1 := by rw [Complex.norm_exp]; simp
      rw [norm_mul, norm_mul, h1, mul_one, Complex.norm_real]
      have h2 := hM _ ⟨(σ, y), ⟨⟨hσ.1.le, hσ.2⟩, hy⟩, rfl⟩
      have h3 : |y| ≤ l := abs_le.2 hy
      have h4 : ‖l - |y|‖ ≤ l := by
        rw [Real.norm_of_nonneg (by linarith)]; linarith [abs_nonneg y]
      exact mul_le_mul h4 h2 (norm_nonneg _) hl
    · refine Tendsto.const_mul _ ?_
      have h1 := (g_cont (Complex.I * y) (by simp)).tendsto
      refine h1.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · have : Tendsto (fun σ : ℝ => (σ:ℂ) + Complex.I * y) (nhds 0)
            (nhds (((0:ℝ):ℂ) + Complex.I * y)) := Continuous.tendsto (by fun_prop) 0
        simpa using this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with σ hσ
        simpa using le_of_lt hσ
  refine tendsto_nhds_unique hL (hR.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  exact (fubini hl u hσ).symm

lemma J_tendsto {l : ℝ} (hl : 0 ≤ l) :
    Tendsto (fun u => ∫ t in Set.Ioi (0:ℝ), E t * kk l (u - t)) atTop (nhds 0) := by
  have hRL := Real.tendsto_integral_exp_smul_cocompact (fun y : ℝ =>
    (Set.Icc (-l) l).indicator (fun y : ℝ => ((l - |y| : ℝ) : ℂ) * g (Complex.I * y)) y)
  have ht : Tendsto (fun u : ℝ => -(u / (2 * π))) atTop (cocompact ℝ) := by
    refine Tendsto.mono_right ?_ atBot_le_cocompact
    exact tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const (by positivity))
  have h := hRL.comp ht
  have key : ∀ u : ℝ, ((∫ t in Set.Ioi (0:ℝ), E t * kk l (u - t) : ℝ) : ℂ) =
      ∫ y : ℝ, Real.fourierChar (-(y * (-(u / (2 * π))))) •
        (Set.Icc (-l) l).indicator (fun y : ℝ => ((l - |y| : ℝ) : ℂ) * g (Complex.I * y)) y := by
    intro u
    rw [← integral_complex_ofReal]
    push_cast
    rw [limit_id hl u, ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [Set.indicator_apply]
    split_ifs
    · rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
      have : (((2 * π * -(y * (-(u / (2 * π)))) : ℝ) : ℂ) * Complex.I) = Complex.I * y * u := by
        have : (2 * π * -(y * (-(u / (2 * π)))) : ℝ) = y * u := by field_simp
        rw [this]; push_cast; ring
      rw [this]; push_cast; ring
    · simp
  have h2 : Tendsto (fun u => ((∫ t in Set.Ioi (0:ℝ), E t * kk l (u - t) : ℝ) : ℂ)) atTop
      (nhds ((0:ℝ):ℂ)) := by
    refine (h.congr fun u => ?_).trans (by simp)
    rw [key u]; rfl
  exact (Complex.continuous_re.tendsto _).comp h2

/-- Tauberian step -/
lemma no_window (G : ℝ → ℝ) (hGm : Measurable G) (B : ℝ) (hB1 : 1 ≤ B) (hB : ∀ t, |G t| ≤ B)
    (hJ : ∀ l : ℝ, 0 ≤ l → Tendsto (fun u => ∫ t in Set.Ioi (0:ℝ), G t * kk l (u - t)) atTop
      (nhds 0)) (ε h : ℝ) (hε : 0 < ε) (hh : 0 < h) (hh1 : h ≤ 1) :
    ∀ᶠ v in atTop, ¬ ∀ t ∈ Set.Icc (v - h) (v + h), ε ≤ G t := by
  set D := 8 * B / h ^ 2 with hD
  have hD0 : 0 < D := by positivity
  set l := max (1 / h) ((D * π + 1) / ε) with hl
  have hl0 : 0 < l := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hlh : 1 / l ≤ h := by
    rw [div_le_iff₀ hl0]
    have : 1 / h ≤ l := le_max_left _ _
    rwa [div_le_iff₀ hh, mul_comm] at this
  have hle : D * π + 1 ≤ ε * l := by
    have : (D * π + 1) / ε ≤ l := le_max_right _ _
    rw [div_le_iff₀ hε] at this; linarith [mul_comm l ε]
  have hev := (hJ l hl0.le).eventually (gt_mem_nhds (zero_lt_one' ℝ))
  filter_upwards [hev, eventually_gt_atTop 1] with v hv hv1 hcon
  refine absurd hv (not_lt.2 ?_)
  -- pointwise lower bound
  have hpt : ∀ t, t ≠ v → (Set.Icc (v - 1 / l) (v + 1 / l)).indicator (fun _ => ε * l ^ 2 / 2) t -
      D * (1 + (v - t) ^ 2)⁻¹ ≤ G t * kk l (v - t) := by
    intro t htv
    have hD1 : 0 ≤ D * (1 + (v - t) ^ 2)⁻¹ := by positivity
    have hne : v - t ≠ 0 := sub_ne_zero.2 (Ne.symm htv)
    by_cases h1 : t ∈ Set.Icc (v - 1 / l) (v + 1 / l)
    · rw [Set.indicator_of_mem h1]
      have hG := hcon t ⟨by linarith [h1.1], by linarith [h1.2]⟩
      have hk : l ^ 2 / 2 ≤ kk l (v - t) := by
        have hx : |l * (v - t)| ≤ 1 := by
          rw [abs_mul, abs_of_pos hl0, mul_comm, ← le_div_iff₀ hl0, abs_le]
          constructor <;> linarith [h1.1, h1.2]
        have hcb := Real.cos_bound hx
        have hsq : (l * (v-t)) ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hx
        have h4 : |l * (v - t)| ^ 4 = ((l * (v-t)) ^ 2) ^ 2 := by
          rw [← sq_abs (l * (v-t))]; ring
        rw [h4] at hcb
        have := (abs_le.1 hcb).2
        unfold kk
        rw [le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg (l * (v - t))]
      nlinarith [kk_nonneg l (v - t), mul_le_mul hG hk (by positivity) (by linarith)]
    · rw [Set.indicator_of_notMem h1, zero_sub]
      by_cases h2 : t ∈ Set.Icc (v - h) (v + h)
      · have := mul_nonneg (hε.le.trans (hcon t h2)) (kk_nonneg l (v - t))
        linarith
      · have hsq : h ^ 2 ≤ (v - t) ^ 2 := by
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at h2
          rcases h2 with h2 | h2 <;> nlinarith
        have hkb : kk l (v - t) ≤ 8 / h ^ 2 * (1 + (v - t) ^ 2)⁻¹ := by
          unfold kk
          rw [← div_eq_mul_inv, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
          have h3 := Real.neg_one_le_cos (l * (v - t))
          have h4 : 2 * (1 - cos (l * (v - t))) ≤ 4 := by linarith
          have h5 : h ^ 2 ≤ 1 := pow_le_one₀ hh.le hh1
          calc _ ≤ 4 * (h ^ 2 * (1 + (v - t) ^ 2)) := by gcongr
            _ ≤ _ := by nlinarith [sq_nonneg (v - t)]
        have hGl := (abs_le.1 (hB t)).1
        calc -(D * (1 + (v - t) ^ 2)⁻¹) = -B * (8 / h ^ 2 * (1 + (v - t) ^ 2)⁻¹) := by
              rw [hD]; ring
          _ ≤ -B * kk l (v - t) := by nlinarith
          _ ≤ _ := mul_le_mul_of_nonneg_right hGl (kk_nonneg _ _)
  have hint1 : Integrable (fun t : ℝ => D * (1 + (v - t) ^ 2)⁻¹) :=
    (integrable_inv_one_add_sq.comp_sub_left v).const_mul D
  have hint2 : Integrable ((Set.Icc (v - 1 / l) (v + 1 / l)).indicator
      (fun _ : ℝ => ε * l ^ 2 / 2)) :=
    (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))
  have hint3 : Integrable (fun t => G t * kk l (v - t)) :=
    (kk_int l v).bdd_mul (c := B) hGm.aestronglyMeasurable (ae_of_all _ hB)
  have hne : ∀ᵐ t : ℝ, t ≠ v := compl_mem_ae_iff.2 (measure_singleton v)
  have hmono := integral_mono_ae
    ((hint2.sub hint1).integrableOn (s := Set.Ioi (0:ℝ))) hint3.integrableOn
    ((ae_restrict_of_ae hne).mono fun t ht => hpt t ht)
  refine le_trans ?_ hmono
  simp only [Pi.sub_apply]
  rw [integral_sub hint2.integrableOn hint1.integrableOn]
  have ha : ∫ t in Set.Ioi (0:ℝ), D * (1 + (v - t) ^ 2)⁻¹ ≤ D * π := by
    calc _ ≤ ∫ t : ℝ, D * (1 + (v - t) ^ 2)⁻¹ :=
          setIntegral_le_integral hint1 (ae_of_all _ fun t => by positivity)
      _ = D * π := by
          rw [integral_const_mul, integral_sub_left_eq_self (fun s : ℝ => (1 + s ^ 2)⁻¹) volume v,
            integral_univ_inv_one_add_sq]
  have hsub : Set.Icc (v - 1 / l) (v + 1 / l) ⊆ Set.Ioi 0 := by
    intro t ht
    have : 0 < t := by linarith [ht.1]
    exact this
  have hb : ∫ t in Set.Ioi (0:ℝ), (Set.Icc (v - 1 / l) (v + 1 / l)).indicator
      (fun _ : ℝ => ε * l ^ 2 / 2) t = ε * l := by
    rw [setIntegral_indicator measurableSet_Icc, Set.inter_eq_self_of_subset_right hsub,
      setIntegral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by
        have : 0 < 1 / l := by positivity
        linarith)]
    simp only [smul_eq_mul]
    field_simp
    ring
  rw [hb]
  linarith

lemma E_tendsto : Tendsto E atTop (nhds 0) := by
  obtain ⟨B, hB1, hB⟩ := E_bound
  rw [Metric.tendsto_nhds]
  intro ε₀ hε₀
  set ε := min ε₀ 1 / 2 with hεd
  have hε : 0 < ε := by positivity
  have hε1 : ε ≤ 1 / 2 := by rw [hεd]; linarith [min_le_right ε₀ 1]
  have hεε : ε < ε₀ := by rw [hεd]; linarith [min_le_left ε₀ 1, (by positivity : 0 < min ε₀ 1)]
  have h1 := no_window E E_meas B hB1 hB (fun l hl => J_tendsto hl) (ε / 2) (ε / 8)
    (by positivity) (by positivity) (by linarith)
  have h2 := no_window (fun t => - E t) E_meas.neg B hB1 (fun t => by rw [abs_neg]; exact hB t)
    (fun l hl => by
      have := (J_tendsto hl).neg
      simpa [neg_mul, integral_neg] using this) (ε / 2) (ε / 8)
    (by positivity) (by positivity) (by linarith)
  have h1' := (tendsto_atTop_add_const_right atTop (ε / 8) tendsto_id).eventually h1
  have h2' := (tendsto_atTop_add_const_right atTop (-(ε / 8)) tendsto_id).eventually h2
  filter_upwards [h1', h2'] with u hu1 hu2
  simp only [id] at hu1 hu2
  rw [Real.dist_eq, sub_zero]
  refine lt_of_le_of_lt ?_ hεε
  rw [abs_le]
  constructor
  · by_contra hc
    push Not at hc
    refine hu2 fun t ht => ?_
    have hs := E_slow (s := t) (t := u) (by linarith [ht.2])
    have he := Real.add_one_le_exp (t - u)
    have : 1 - ε / 4 ≤ exp (t - u) := by linarith [ht.1]
    by_contra hc2
    push Not at hc2
    have h3 : 1 - ε / 2 ≤ E t + 1 := by linarith
    have := mul_le_mul this h3 (by linarith) (exp_pos _).le
    nlinarith
  · by_contra hc
    push Not at hc
    refine hu1 fun t ht => ?_
    have hs := E_slow (s := u) (t := t) (by linarith [ht.1])
    have he := Real.add_one_le_exp (u - t)
    have : 1 - ε / 4 ≤ exp (u - t) := by linarith [ht.2]
    have := mul_le_mul this (by linarith : 1 + ε ≤ E u + 1) (by linarith) (exp_pos _).le
    nlinarith

theorem psi_pnt : Tendsto (fun x : ℝ => Chebyshev.psi x / x) atTop (nhds 1) := by
  have h := (E_tendsto.comp Real.tendsto_log_atTop).add_const 1
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  simp only [Function.comp, E]
  rw [Real.exp_neg, Real.exp_log hx]
  field_simp
  ring

noncomputable def lam {k m : ℕ} (F : Fin m → Fin k → ℝ → ℝ) (N Z : ℕ) (d : Fin k → ℕ) : ℝ :=
  if (∏ i, d i).Coprime Z then
    (∏ i, (μ (d i) : ℝ)) * ∑ j, ∏ l, F j l (log (d l) / log N) else 0

theorem lam_support {k m : ℕ} (F : Fin m → Fin k → ℝ → ℝ) (δ : ℝ)
    (hsupp : ∀ j (t : Fin k → ℝ), (∀ l, 0 ≤ t l) → ∏ l, F j l (t l) ≠ 0 → ∑ l, t l ≤ δ)
    (N Z : ℕ) (hN : 2 ≤ N) (d : Fin k → ℕ) (hd : lam F N Z d ≠ 0) :
    (∀ i, 1 ≤ d i) ∧ (∏ i, (d i : ℝ)) ≤ (N : ℝ) ^ δ := by
  unfold lam at hd
  split_ifs at hd with hc
  · have h1 : ∏ i, (μ (d i) : ℝ) ≠ 0 := left_ne_zero_of_mul hd
    have h2 : ∑ j, ∏ l, F j l (log (d l) / log N) ≠ 0 := right_ne_zero_of_mul hd
    have hd1 : ∀ i, 1 ≤ d i := by
      intro i
      have := Finset.prod_ne_zero_iff.mp h1 i (mem_univ _)
      rcases Nat.eq_zero_or_pos (d i) with h | h
      · simp [h] at this
      · exact h
    refine ⟨hd1, ?_⟩
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
    have hN1 : (1 : ℝ) < N := by exact_mod_cast hN
    have hlogN : 0 < log N := Real.log_pos hN1
    have hd1' : ∀ l, (1 : ℝ) ≤ d l := fun l => by exact_mod_cast hd1 l
    have ht : ∀ l, 0 ≤ log (d l) / log N := fun l =>
      div_nonneg (Real.log_nonneg (hd1' l)) hlogN.le
    have hs := hsupp j _ ht hj
    have hpos : 0 < ∏ i, (d i : ℝ) := Finset.prod_pos fun i _ => by linarith [hd1' i]
    rw [← Finset.sum_div, div_le_iff₀ hlogN,
      ← Real.log_prod (fun i _ => by linarith [hd1' i]),
      ← Real.log_rpow (by positivity)] at hs
    exact (Real.log_le_log_iff hpos (by positivity)).mp hs
  · exact absurd rfl hd

lemma abs_mu_real_le_one (n : ℕ) : |((μ n : ℤ) : ℝ)| ≤ 1 := by
  rw [← Int.cast_abs]
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one

lemma lam_abs_le {k m : ℕ} (F : Fin m → Fin k → ℝ → ℝ) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ j l t, |F j l t| ≤ M) (N Z : ℕ) (d : Fin k → ℕ) :
    |lam F N Z d| ≤ m * M ^ k := by
  have hC : 0 ≤ (m : ℝ) * M ^ k := by positivity
  unfold lam
  split_ifs
  · rw [abs_mul, Finset.abs_prod]
    have h1 : ∏ i, |((μ (d i) : ℤ) : ℝ)| ≤ 1 :=
      Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun i _ => abs_mu_real_le_one _)
    have h2 : |∑ j, ∏ l, F j l (log (d l) / log N)| ≤ m * M ^ k := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have : ∀ j ∈ (univ : Finset (Fin m)), |∏ l, F j l (log (d l) / log N)| ≤ M ^ k := by
        intro j _
        rw [Finset.abs_prod]
        calc ∏ l, |F j l (log (d l) / log N)| ≤ ∏ _l : Fin k, M :=
              Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun l _ => hM _ _ _)
          _ = M ^ k := by simp
      refine (Finset.sum_le_sum this).trans ?_
      simp
    calc (∏ i, |((μ (d i) : ℤ) : ℝ)|) * |∑ j, ∏ l, F j l (log (d l) / log N)|
        ≤ 1 * (m * M ^ k) := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
      _ = m * M ^ k := one_mul _
  · simpa using hC

lemma sum_inv_sq_le_two (N : ℕ) : ∑ n ∈ Icc 1 N, 1 / (n : ℝ) ^ 2 ≤ 2 := by
  have h := sum_Ioo_inv_sq_le (α := ℝ) 0 (N + 1)
  have he : Icc 1 N = Ioo 0 (N + 1) := by
    ext x; simp [Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero]
  rw [he]
  simpa [one_div] using h

lemma sum_box_le (k N : ℕ) :
    ∑ d ∈ Fintype.piFinset (fun _ : Fin k => Icc 1 N), ∏ i, 1 / (d i : ℝ) ^ 2 ≤ 2 ^ k := by
  rw [← sum_pow' (Icc 1 N) (fun n : ℕ => 1 / (n : ℝ) ^ 2) k]
  exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) (sum_inv_sq_le_two N) k

lemma sum_lam_le {k m : ℕ} (F : Fin m → Fin k → ℝ → ℝ) (δ : ℝ)
    (hsupp : ∀ j (t : Fin k → ℝ), (∀ l, 0 ≤ t l) → ∏ l, F j l (t l) ≠ 0 → ∑ l, t l ≤ δ)
    (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ j l t, |F j l t| ≤ M) (N Z : ℕ) (hN : 2 ≤ N) :
    ∑ d ∈ Fintype.piFinset (fun _ : Fin k => Icc 1 N), |lam F N Z d| ≤
      m * M ^ k * ((N : ℝ) ^ δ) ^ 2 * 2 ^ k := by
  set C : ℝ := m * M ^ k with hCdef
  set X : ℝ := (N : ℝ) ^ δ with hXdef
  have hC : 0 ≤ C := by positivity
  have hX : 0 ≤ X := by positivity
  have hterm : ∀ d ∈ Fintype.piFinset (fun _ : Fin k => Icc 1 N),
      |lam F N Z d| ≤ C * X ^ 2 * ∏ i, 1 / (d i : ℝ) ^ 2 := by
    intro d _
    by_cases h : lam F N Z d = 0
    · rw [h, abs_zero]
      exact mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => by positivity)
    · obtain ⟨hd1, hprod⟩ := lam_support F δ hsupp N Z hN d h
      have hpos : 0 < ∏ i, (d i : ℝ) :=
        Finset.prod_pos fun i _ => by exact_mod_cast hd1 i
      have he : ∏ i, 1 / (d i : ℝ) ^ 2 = 1 / (∏ i, (d i : ℝ)) ^ 2 := by
        rw [Finset.prod_div_distrib, Finset.prod_const_one, Finset.prod_pow]
      have h1 : 1 ≤ X ^ 2 * ∏ i, 1 / (d i : ℝ) ^ 2 := by
        rw [he, mul_one_div, one_le_div (by positivity)]
        exact pow_le_pow_left₀ hpos.le hprod 2
      calc |lam F N Z d| ≤ C := lam_abs_le F M hM0 hM N Z d
        _ = C * 1 := (mul_one C).symm
        _ ≤ C * (X ^ 2 * ∏ i, 1 / (d i : ℝ) ^ 2) := mul_le_mul_of_nonneg_left h1 hC
        _ = C * X ^ 2 * ∏ i, 1 / (d i : ℝ) ^ 2 := (mul_assoc _ _ _).symm
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_box_le k N) (by positivity)

lemma eventually_log_pow (k : ℕ) (c : ℝ) (hc : 0 < c) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → (log N) ^ k ≤ c * (N : ℝ) ^ (1 / 20 : ℝ) := by
  have h := (isLittleO_log_rpow_rpow_atTop (k : ℝ) (by norm_num : (0 : ℝ) < 1 / 20)).bound hc
  obtain ⟨x0, hx0⟩ := eventually_atTop.mp (h.and (eventually_ge_atTop 1))
  refine ⟨⌈x0⌉₊, fun N hN => ?_⟩
  have hx : x0 ≤ N := (Nat.le_ceil x0).trans (by exact_mod_cast hN)
  obtain ⟨h1, h2⟩ := hx0 N hx
  rw [Real.rpow_natCast, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at h1
  exact (le_abs_self _).trans h1
lemma mem_P_iff {L : ℝ} (hL : 0 ≤ L) (Z p : ℕ) :
    p ∈ (range (⌊L⌋₊ + 1)).filter (fun p => p.Prime ∧ p ≠ Z) ↔ p.Prime ∧ (p:ℝ) ≤ L ∧ p ≠ Z := by
  simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, Nat.le_floor_iff hL]
  tauto

lemma star {k : ℕ} {L : ℝ} {Z b n p : ℕ} {h : Fin k → ℕ}
    (hb : ∀ p : ℕ, p.Prime → (p:ℝ) ≤ L → p ≠ Z → ∀ i, ¬ p ∣ b + h i)
    (hn : ∀ p : ℕ, p.Prime → (p:ℝ) ≤ L → p ≠ Z → n ≡ b [MOD p])
    (hp : p.Prime) (hpL : (p:ℝ) ≤ L) (hpZ : p ≠ Z) (i : Fin k) (hdiv : p ∣ n + h i) : False := by
  apply hb p hp hpL hpZ i
  exact Nat.modEq_zero_iff_dvd.1
    (((hn p hp hpL hpZ).add_right (h i)).symm.trans (Nat.modEq_zero_iff_dvd.2 hdiv))

lemma ne_Z {k : ℕ} {d e : Fin k → ℕ} {Z p : ℕ}
    (hdZ : (∏ i, d i).Coprime Z) (heZ : (∏ i, e i).Coprime Z) (hp : p.Prime) (i : Fin k)
    (hpi : p ∣ d i * e i) : p ≠ Z := by
  rintro rfl
  rcases (Nat.Prime.dvd_mul hp).1 hpi with h | h
  · have := Nat.Coprime.coprime_dvd_left (h.trans (Finset.dvd_prod_of_mem d (mem_univ i))) hdZ
    exact hp.one_lt.ne' ((Nat.coprime_self _).1 this)
  · have := Nat.Coprime.coprime_dvd_left (h.trans (Finset.dvd_prod_of_mem e (mem_univ i))) heZ
    exact hp.one_lt.ne' ((Nat.coprime_self _).1 this)

lemma dvd_of_dvd_de {p a b x : ℕ} (hp : p.Prime) (hpi : p ∣ a * b) (ha : a ∣ x) (hb : b ∣ x) :
    p ∣ x := by
  rcases (Nat.Prime.dvd_mul hp).1 hpi with h | h
  · exact h.trans ha
  · exact h.trans hb

lemma small_of_two {k : ℕ} {L : ℝ} {h : Fin k → ℕ}
    (hh : ∀ i j, i < j → ∀ p : ℕ, p.Prime → (p:ℤ) ∣ (h j : ℤ) - (h i : ℤ) → (p:ℝ) ≤ L)
    {p n : ℕ} (hp : p.Prime) {i j : Fin k} (hij : i ≠ j) (hi : p ∣ n + h i) (hj : p ∣ n + h j) :
    (p:ℝ) ≤ L := by
  have hi' : (p:ℤ) ∣ (n:ℤ) + h i := by exact_mod_cast hi
  have hj' : (p:ℤ) ∣ (n:ℤ) + h j := by exact_mod_cast hj
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact hh i j hlt p hp (by have := dvd_sub hj' hi'; ring_nf at this ⊢; exact this)
  · exact hh j i hlt p hp (by have := dvd_sub hi' hj'; ring_nf at this ⊢; exact this)

lemma bad_case {k : ℕ} {L : ℝ} {Z b n W : ℕ} {P : Finset ℕ} {h d e : Fin k → ℕ}
    (hZ : Z = 1 ∨ Z.Prime)
    (hh : ∀ i j, i < j → ∀ p : ℕ, p.Prime → (p:ℤ) ∣ (h j : ℤ) - (h i : ℤ) → (p:ℝ) ≤ L)
    (hb : ∀ p : ℕ, p.Prime → (p:ℝ) ≤ L → p ≠ Z → ∀ i, ¬ p ∣ b + h i)
    (hP : ∀ p, p ∈ P ↔ p.Prime ∧ (p:ℝ) ≤ L ∧ p ≠ Z) (hW : W = ∏ p ∈ P, p)
    (hdZ : (∏ i, d i).Coprime Z) (heZ : (∏ i, e i).Coprime Z)
    (hc : ¬ ((∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) ∧ (∏ i, d i * e i).Coprime (W * Z)))
    (hn1 : ∀ p : ℕ, p.Prime → (p:ℝ) ≤ L → p ≠ Z → n ≡ b [MOD p])
    (hn2 : ∀ i, d i ∣ n + h i) (hn3 : ∀ i, e i ∣ n + h i) : False := by
  rw [not_and_or] at hc
  rcases hc with hc | hc
  · push Not at hc
    obtain ⟨i, j, hij, hcop⟩ := hc
    obtain ⟨p, hp, hpi, hpj⟩ := Nat.Prime.not_coprime_iff_dvd.1 hcop
    have hi := dvd_of_dvd_de hp hpi (hn2 i) (hn3 i)
    have hj := dvd_of_dvd_de hp hpj (hn2 j) (hn3 j)
    exact star hb hn1 hp (small_of_two hh hp hij hi hj) (ne_Z hdZ heZ hp i hpi) i hi
  · obtain ⟨p, hp, hp1, hp2⟩ := Nat.Prime.not_coprime_iff_dvd.1 hc
    obtain ⟨i, -, hpi⟩ := (Nat.Prime.prime hp).dvd_finsetProd_iff _ |>.1 hp1
    have hpZ := ne_Z hdZ heZ hp i hpi
    have hi := dvd_of_dvd_de hp hpi (hn2 i) (hn3 i)
    rcases (Nat.Prime.dvd_mul hp).1 hp2 with hW' | hZ'
    · rw [hW] at hW'
      obtain ⟨q, hq, hpq⟩ := (Nat.Prime.prime hp).dvd_finsetProd_iff _ |>.1 hW'
      have hqP := (hP q).1 hq
      rw [← (Nat.prime_dvd_prime_iff_eq hp hqP.1).1 hpq] at hqP
      exact star hb hn1 hp hqP.2.1 hpZ i hi
    · rcases hZ with rfl | hZp
      · exact hp.one_lt.ne' (Nat.dvd_one.1 hZ')
      · exact hpZ ((Nat.prime_dvd_prime_iff_eq hp hZp).1 hZ')


-- Adapted from AxiomMath/PrimeGapsLib (Apache 2.0): PrimeGapsTheory/Sieve/CRT.lean
theorem crt2 (a b : ℤ) (hab : IsCoprime a b) (r1 r2 : ℤ) :
    ∃ x : ℤ, x ≡ r1 [ZMOD a] ∧ x ≡ r2 [ZMOD b] := by
  obtain ⟨u, v, huv⟩ := hab
  refine ⟨r1 * (v * b) + r2 * (u * a), Int.modEq_iff_dvd.2 ⟨r1 * u - r2 * u, ?_⟩,
    Int.modEq_iff_dvd.2 ⟨r2 * v - r1 * v, ?_⟩⟩
  · linear_combination (-r1) * huv
  · linear_combination (-r2) * huv

-- Adapted from AxiomMath/PrimeGapsLib (Apache 2.0): PrimeGapsTheory/Sieve/CRT.lean
theorem crt2_equiv (a b : ℤ) (hab : IsCoprime a b) (x : ℤ) (p : ℤ) :
    (p ≡ x [ZMOD a] ∧ p ≡ x [ZMOD b]) ↔ p ≡ x [ZMOD a * b] := by
  rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd, Int.modEq_iff_dvd]
  exact ⟨fun h ↦ hab.mul_dvd h.1 h.2,
    fun h ↦ ⟨(dvd_mul_right a b).trans h, (dvd_mul_left b a).trans h⟩⟩

-- Adapted from AxiomMath/PrimeGapsLib (Apache 2.0): PrimeGapsTheory/Sieve/CRT.lean
theorem crt_equiv {ι : Type*} (s : Finset ι) (M R : ι → ℤ)
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsCoprime (M i) (M j)) :
    ∃ x : ℤ, ∀ p, (∀ i ∈ s, p ≡ R i [ZMOD M i]) ↔ p ≡ x [ZMOD ∏ i ∈ s, M i] := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0, fun p ↦ by simp [Int.ModEq]⟩
  | @insert a s ha ih =>
    obtain ⟨x, hx⟩ := ih fun i hi j hj hij ↦
      hcop i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) hij
    have hcopP : IsCoprime (M a) (∏ i ∈ s, M i) := IsCoprime.prod_right fun i hi ↦
      hcop a (mem_insert_self a s) i (mem_insert_of_mem hi) (by rintro rfl; exact ha hi)
    obtain ⟨y, hy1, hy2⟩ := crt2 (M a) (∏ i ∈ s, M i) hcopP (R a) x
    refine ⟨y, fun p ↦ ?_⟩
    rw [Finset.prod_insert ha, ← crt2_equiv (M a) (∏ i ∈ s, M i) hcopP y p]
    refine ⟨fun hp ↦ ⟨(hp a (mem_insert_self a s)).trans hy1.symm,
      ((hx p).mp fun i hi ↦ hp i (mem_insert_of_mem hi)).trans hy2.symm⟩, ?_⟩
    rintro ⟨hpa, hps⟩ i hi
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · exact hpa.trans hy1
    · exact (hx p).mpr (hps.trans hy2) i hi'

lemma forall_disjSum {α β : Type*} {s : Finset α} {t : Finset β} (Q : α ⊕ β → Prop) :
    (∀ x ∈ s.disjSum t, Q x) ↔ (∀ a ∈ s, Q (Sum.inl a)) ∧ (∀ b ∈ t, Q (Sum.inr b)) := by
  constructor
  · intro H
    exact ⟨fun a ha => H _ (inl_mem_disjSum.2 ha), fun b hb => H _ (inr_mem_disjSum.2 hb)⟩
  · rintro ⟨H1, H2⟩ x hx
    rcases x with a | b
    · exact H1 a (inl_mem_disjSum.1 hx)
    · exact H2 b (inr_mem_disjSum.1 hx)

lemma lcm_dvd_de (a b : ℕ) : a.lcm b ∣ a * b :=
  Nat.lcm_dvd (dvd_mul_right a b) (dvd_mul_left b a)

lemma prime_coprime_lcm {k : ℕ} {P : Finset ℕ} {W p : ℕ} {d e : Fin k → ℕ}
    (hW : W = ∏ p ∈ P, p) (c2 : (∏ i, d i * e i).Coprime W) (hp : p.Prime) (hpP : p ∈ P)
    (i : Fin k) : p.Coprime ((d i).lcm (e i)) := by
  refine (Nat.Prime.coprime_iff_not_dvd hp).2 fun hpl => ?_
  have h1 : p ∣ ∏ i, d i * e i :=
    (hpl.trans (lcm_dvd_de _ _)).trans (Finset.dvd_prod_of_mem (fun i => d i * e i) (mem_univ i))
  have h2 : p ∣ W := hW ▸ Finset.dvd_prod_of_mem (fun p => p) hpP
  have := Nat.Coprime.coprime_dvd_left h1 (Nat.Coprime.coprime_dvd_right h2 c2)
  exact hp.one_lt.ne' ((Nat.coprime_self _).1 this)

lemma moduli_coprime {k : ℕ} {P : Finset ℕ} {W : ℕ} {d e : Fin k → ℕ}
    (hPp : ∀ p ∈ P, p.Prime) (hW : W = ∏ p ∈ P, p)
    (c1 : ∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) (c2 : (∏ i, d i * e i).Coprime W) :
    ∀ x ∈ P.disjSum (univ : Finset (Fin k)), ∀ y ∈ P.disjSum (univ : Finset (Fin k)), x ≠ y →
      IsCoprime ((Sum.elim id (fun i => (d i).lcm (e i)) x : ℕ) : ℤ)
        ((Sum.elim id (fun i => (d i).lcm (e i)) y : ℕ) : ℤ) := by
  intro x hx y hy hxy
  rw [Nat.isCoprime_iff_coprime]
  rcases x with p | i <;> rcases y with p' | j
  · simp only [Sum.elim_inl, id]
    exact (Nat.coprime_primes (hPp p (inl_mem_disjSum.1 hx)) (hPp p' (inl_mem_disjSum.1 hy))).2
      (fun h => hxy (h ▸ rfl))
  · exact prime_coprime_lcm hW c2 (hPp p (inl_mem_disjSum.1 hx)) (inl_mem_disjSum.1 hx) j
  · exact (prime_coprime_lcm hW c2 (hPp p' (inl_mem_disjSum.1 hy)) (inl_mem_disjSum.1 hy) i).symm
  · simp only [Sum.elim_inr]
    have hij : i ≠ j := fun h => hxy (h ▸ rfl)
    exact Nat.Coprime.coprime_dvd_right (lcm_dvd_de _ _)
      (Nat.Coprime.coprime_dvd_left (lcm_dvd_de _ _) (c1 i j hij))

lemma lcm_part {d e m h : ℕ} : (d ∣ m + h ∧ e ∣ m + h) ↔
    (m : ℤ) ≡ -(h : ℤ) [ZMOD ((d.lcm e : ℕ) : ℤ)] := by
  rw [← Nat.lcm_dvd_iff, Int.modEq_iff_dvd, show -(h : ℤ) - m = -((m + h : ℕ) : ℤ) by push_cast; ring,
    dvd_neg, Int.natCast_dvd_natCast]

lemma pred_iff {k : ℕ} {L : ℝ} {Z b n : ℕ} {P : Finset ℕ} {h d e : Fin k → ℕ}
    (hP : ∀ p, p ∈ P ↔ p.Prime ∧ (p:ℝ) ≤ L ∧ p ≠ Z) :
    ((∀ p : ℕ, p.Prime → (p:ℝ) ≤ L → p ≠ Z → n ≡ b [MOD p]) ∧
        (∀ i, d i ∣ n + h i) ∧ (∀ i, e i ∣ n + h i)) ↔
      ∀ x ∈ P.disjSum (univ : Finset (Fin k)),
        (n:ℤ) ≡ (Sum.elim (fun _ => (b:ℤ)) (fun i => -(h i:ℤ)) x)
          [ZMOD ((Sum.elim id (fun i => (d i).lcm (e i)) x : ℕ) : ℤ)] := by
  rw [forall_disjSum]
  simp only [Sum.elim_inl, Sum.elim_inr, id, Int.natCast_modEq_iff, mem_univ, true_implies,
    ← lcm_part, forall_and]
  refine and_congr ?_ Iff.rfl
  constructor
  · intro H p hp
    obtain ⟨h1, h2, h3⟩ := (hP p).1 hp
    exact H p h1 h2 h3
  · intro H p h1 h2 h3
    exact H p ((hP p).2 ⟨h1, h2, h3⟩)

lemma count_bound (N q r : ℕ) (hq : 0 < q) :
    |(#{x ∈ Ioc N (2*N) | x ≡ r [MOD q]} : ℝ) - N / q| ≤ 1 := by
  have h := Nat.Ioc_filter_modEq_card N (2*N) hq r
  set A : ℚ := ((N:ℚ) - r) / q with hA
  set B : ℚ := ((2*N:ℚ) - r) / q with hB
  have hq' : (0:ℚ) < q := by exact_mod_cast hq
  have hAB : B - A = N / q := by rw [hA, hB]; field_simp; ring
  have hAB' : A ≤ B := by rw [hA, hB]; gcongr; linarith [(Nat.cast_nonneg N : (0:ℚ) ≤ N)]
  have h2 : (#{x ∈ Ioc N (2*N) | x ≡ r [MOD q]} : ℤ) = ⌊B⌋ - ⌊A⌋ := by
    rw [h]; push_cast; rw [← hB]
    exact max_eq_left (by linarith [Int.floor_le_floor hAB'])
  have h3 : (#{x ∈ Ioc N (2*N) | x ≡ r [MOD q]} : ℚ) = ((⌊B⌋ - ⌊A⌋ : ℤ) : ℚ) := by
    exact_mod_cast h2
  have h4 : |(#{x ∈ Ioc N (2*N) | x ≡ r [MOD q]} : ℚ) - N / q| ≤ 1 := by
    rw [h3, ← hAB, abs_le]; push_cast
    have := Int.floor_le A; have := Int.floor_le B
    have := Int.lt_floor_add_one A; have := Int.lt_floor_add_one B
    constructor <;> linarith
  have h5 : ((|(#{x ∈ Ioc N (2*N) | x ≡ r [MOD q]} : ℚ) - N / q| : ℚ) : ℝ) ≤ 1 := by
    exact_mod_cast h4
  push_cast at h5
  exact h5

lemma good_count {k : ℕ} {L : ℝ} (N Z b W : ℕ) (P : Finset ℕ) (h d e : Fin k → ℕ)
    (hP : ∀ p, p ∈ P ↔ p.Prime ∧ (p:ℝ) ≤ L ∧ p ≠ Z) (hW : W = ∏ p ∈ P, p)
    (hd : ∀ i, 1 ≤ d i) (he : ∀ i, 1 ≤ e i)
    (c1 : ∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) (c2 : (∏ i, d i * e i).Coprime W) :
    |(#{n ∈ Ioc N (2 * N) | (∀ p : ℕ, p.Prime → (p:ℝ) ≤ L → p ≠ Z → n ≡ b [MOD p]) ∧
        (∀ i, d i ∣ n + h i) ∧ (∀ i, e i ∣ n + h i)} : ℝ) -
      (N : ℝ) / (W * ∏ i, ((d i).lcm (e i) : ℝ))| ≤ 1 := by
  have hPp : ∀ p ∈ P, p.Prime := fun p hp => ((hP p).1 hp).1
  obtain ⟨x, hx⟩ := crt_equiv (P.disjSum (univ : Finset (Fin k)))
    (fun a => ((Sum.elim id (fun i => (d i).lcm (e i)) a : ℕ) : ℤ))
    (Sum.elim (fun _ => (b:ℤ)) (fun i => -(h i:ℤ))) (moduli_coprime hPp hW c1 c2)
  set q : ℕ := W * ∏ i, (d i).lcm (e i) with hq
  have hprod : ∏ a ∈ P.disjSum (univ : Finset (Fin k)),
      ((Sum.elim id (fun i => (d i).lcm (e i)) a : ℕ) : ℤ) = (q : ℤ) := by
    rw [Finset.prod_disjSum, hq, hW]; push_cast; rfl
  have hqpos : 0 < q := Nat.mul_pos (hW ▸ Finset.prod_pos fun p hp => (hPp p hp).pos)
    (Finset.prod_pos fun i _ => Nat.lcm_pos (hd i) (he i))
  have hxq : x ≡ ((x % (q:ℤ)).toNat : ℤ) [ZMOD q] := by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hqpos.ne'))]
    exact (Int.mod_modEq x q).symm
  have hiff : ∀ n : ℕ, ((∀ p : ℕ, p.Prime → (p:ℝ) ≤ L → p ≠ Z → n ≡ b [MOD p]) ∧
        (∀ i, d i ∣ n + h i) ∧ (∀ i, e i ∣ n + h i)) ↔ n ≡ (x % (q:ℤ)).toNat [MOD q] := by
    intro n
    rw [pred_iff hP, hx, hprod, ← Int.natCast_modEq_iff]
    exact ⟨fun H => H.trans hxq, fun H => H.trans hxq.symm⟩
  rw [Finset.filter_congr (fun n _ => hiff n)]
  have := count_bound N q (x % (q:ℤ)).toNat hqpos
  have hqr : (q:ℝ) = W * ∏ i, ((d i).lcm (e i) : ℝ) := by rw [hq]; push_cast; rfl
  rwa [hqr] at this


theorem pair_count {k : ℕ} (N Z : ℕ) (hN : 2 ≤ N) (hZ : Z = 1 ∨ Z.Prime) (ε : ℝ) (hε : 0 < ε)
    (h : Fin k → ℕ) (b : ℕ)
    (hh : ∀ i j, i < j → ∀ p : ℕ, p.Prime → (p:ℤ) ∣ (h j : ℤ) - (h i : ℤ) → (p:ℝ) ≤ ε * log (N:ℝ))
    (hb : ∀ p : ℕ, p.Prime → (p:ℝ) ≤ ε * log (N:ℝ) → p ≠ Z → ∀ i, ¬ p ∣ b + h i)
    (W : ℕ) (hW : W = ∏ p ∈ (range (⌊ε * log N⌋₊ + 1)).filter (fun p => p.Prime ∧ p ≠ Z), p)
    (d e : Fin k → ℕ) (hd : ∀ i, 1 ≤ d i) (he : ∀ i, 1 ≤ e i)
    (hdZ : (∏ i, d i).Coprime Z) (heZ : (∏ i, e i).Coprime Z) :
    |(#{n ∈ Ioc N (2 * N) | (∀ p : ℕ, p.Prime → (p:ℝ) ≤ ε * log N → p ≠ Z → n ≡ b [MOD p]) ∧
        (∀ i, d i ∣ n + h i) ∧ (∀ i, e i ∣ n + h i)} : ℝ) -
      (if (∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) ∧ (∏ i, d i * e i).Coprime (W * Z)
        then (N : ℝ) / (W * ∏ i, ((d i).lcm (e i) : ℝ)) else 0)| ≤ 1 := by
  have hL : 0 ≤ ε * log (N:ℝ) :=
    mul_nonneg hε.le (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N)))
  have hP := fun p => mem_P_iff hL Z p
  split_ifs with hc
  · exact good_count N Z b W _ h d e hP hW hd he hc.1
      (Nat.Coprime.coprime_dvd_right (dvd_mul_right W Z) hc.2)
  · rw [Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun n _ hn =>
      bad_case hZ hh hb hP hW hdZ heZ hc hn.1 hn.2.1 hn.2.2)]
    simp


theorem lam_mem_box {k m : ℕ} (F : Fin m → Fin k → ℝ → ℝ) (δ : ℝ) (hδ1 : δ ≤ 1)
    (hsupp : ∀ j (t : Fin k → ℝ), (∀ l, 0 ≤ t l) → ∏ l, F j l (t l) ≠ 0 → ∑ l, t l ≤ δ)
    (N Z : ℕ) (hN : 2 ≤ N) (d : Fin k → ℕ) (hd : lam F N Z d ≠ 0) :
    d ∈ Fintype.piFinset (fun _ : Fin k => Icc 1 N) := by
  obtain ⟨h1, hp⟩ := lam_support F δ hsupp N Z hN d hd
  rw [Fintype.mem_piFinset]
  intro i
  refine Finset.mem_Icc.2 ⟨h1 i, ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hi0 : d i ≤ ∏ j, d j :=
    Finset.single_le_prod' (f := d) (fun j _ => h1 j) (Finset.mem_univ i)
  have hi : (d i : ℝ) ≤ ∏ j, (d j : ℝ) := by exact_mod_cast hi0
  have : (N : ℝ) ^ δ ≤ N := by
    calc (N : ℝ) ^ δ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 hδ1
      _ = N := Real.rpow_one _
  exact_mod_cast hi.trans (hp.trans this)

theorem lam_coprime {k m : ℕ} (F : Fin m → Fin k → ℝ → ℝ) (N Z : ℕ) (d : Fin k → ℕ)
    (hd : lam F N Z d ≠ 0) : (∏ i, d i).Coprime Z := by
  by_contra hc
  exact hd (by simp [lam, hc])

theorem ite_mul_ite' (P Q : Prop) [Decidable P] [Decidable Q] (a b : ℝ) :
    (if P then a else 0) * (if Q then b else 0) = if P ∧ Q then a * b else 0 := by
  split_ifs <;> simp_all

theorem sum_ite_card {α : Type*} (s : Finset α) (Q : α → Prop) [DecidablePred Q] (c : ℝ) :
    ∑ n ∈ s, (if Q n then c else 0) = c * (#{n ∈ s | Q n} : ℝ) := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem inner_eq {k m : ℕ} (F : Fin m → Fin k → ℝ → ℝ) (δ : ℝ) (hδ1 : δ ≤ 1)
    (hsupp : ∀ j (t : Fin k → ℝ), (∀ l, 0 ≤ t l) → ∏ l, F j l (t l) ≠ 0 → ∑ l, t l ≤ δ)
    (N Z : ℕ) (hN : 2 ≤ N) (h : Fin k → ℕ) (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ Fintype.piFinset (fun i => (n + h i).divisors), lam F N Z d =
      ∑ d ∈ Fintype.piFinset (fun _ : Fin k => Icc 1 N),
        (if ∀ i, d i ∣ n + h i then lam F N Z d else 0) := by
  rw [← Finset.sum_filter]
  symm
  apply Finset.sum_subset
  · intro d hd
    rw [Finset.mem_filter] at hd
    rw [Fintype.mem_piFinset]
    intro i
    exact Nat.mem_divisors.2 ⟨hd.2 i, by omega⟩
  · intro d hd hnot
    by_contra hne
    apply hnot
    rw [Finset.mem_filter]
    refine ⟨lam_mem_box F δ hδ1 hsupp N Z hN d hne, fun i => ?_⟩
    rw [Fintype.mem_piFinset] at hd
    exact Nat.dvd_of_mem_divisors (hd i)

theorem W_pos_le (ε : ℝ) (N Z W : ℕ)
    (hW : W = ∏ p ∈ (range (⌊ε * log N⌋₊ + 1)).filter (fun p => p.Prime ∧ p ≠ Z), p) :
    0 < W ∧ W ≤ primorial ⌊ε * log N⌋₊ := by
  subst hW
  refine ⟨Finset.prod_pos fun p hp => (Finset.mem_filter.1 hp).2.1.pos, ?_⟩
  unfold primorial
  apply Finset.prod_le_prod_of_subset_of_one_le'
  · intro p hp
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, hp.2.1⟩
  · intro p hp _
    exact (Finset.mem_filter.1 hp).2.one_lt.le


lemma card_filter_pi (s : Finset ℕ) (t : ℕ → Finset ℕ) (R : ℕ → ℕ → Prop) :
    #((s.pi t).filter (fun u => ∀ a (h : a ∈ s), R a (u a h))) =
      ∏ a ∈ s, #((t a).filter (R a)) := by
  rw [← Finset.card_pi]
  congr 1
  ext u
  simp only [Finset.mem_filter, Finset.mem_pi]
  constructor
  · rintro ⟨h1, h2⟩ a ha
    exact ⟨h1 a ha, h2 a ha⟩
  · intro h
    exact ⟨fun a ha => (h a ha).1, fun a ha => (h a ha).2⟩

lemma count_none (p : ℕ) {k : ℕ} (D : Fin k → ℕ) (h : ∀ i, ¬ p ∣ D i) :
    #((Icc 1 (p-1)).filter (fun v => ∀ i : Fin k, p ∣ D i → v = i.val + 1)) = p - 1 := by
  rw [Finset.filter_true_of_mem (fun v _ i hi => absurd hi (h i))]
  simp

lemma count_one (p : ℕ) {k : ℕ} (D : Fin k → ℕ) (i : Fin k) (hi : p ∣ D i) (hk : k < p)
    (huniq : ∀ j, p ∣ D j → j = i) :
    #((Icc 1 (p-1)).filter (fun v => ∀ j : Fin k, p ∣ D j → v = j.val + 1)) = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨i.val + 1, ?_⟩
  ext v
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
  constructor
  · rintro ⟨_, h⟩
    exact h i hi
  · rintro rfl
    refine ⟨⟨by omega, by have := i.isLt; omega⟩, fun j hj => by rw [huniq j hj]⟩

lemma count_two (p : ℕ) {k : ℕ} (D : Fin k → ℕ) (i j : Fin k) (hij : i ≠ j)
    (hi : p ∣ D i) (hj : p ∣ D j) :
    #((Icc 1 (p-1)).filter (fun v => ∀ j : Fin k, p ∣ D j → v = j.val + 1)) = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro v _ h
  have h1 := h i hi
  have h2 := h j hj
  exact hij (Fin.ext (by omega))

lemma squarefree_lcm' {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) :
    Squarefree (a.lcm b) := by
  have ha0 := ha.ne_zero
  have hb0 := hb.ne_zero
  rw [Nat.squarefree_iff_factorization_le_one (Nat.lcm_ne_zero ha0 hb0)]
  rw [Nat.squarefree_iff_factorization_le_one ha0] at ha
  rw [Nat.squarefree_iff_factorization_le_one hb0] at hb
  intro p
  rw [Nat.factorization_lcm ha0 hb0]
  simp only [Finsupp.sup_apply]
  exact sup_le (ha p) (hb p)

lemma primeFactors_lcm' {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a.lcm b).primeFactors = (a * b).primeFactors := by
  ext p
  simp only [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hd, -⟩
    exact ⟨hp, hd.trans (Nat.lcm_dvd_mul a b), mul_ne_zero ha hb⟩
  · rintro ⟨hp, hd, -⟩
    refine ⟨hp, ?_, Nat.lcm_ne_zero ha hb⟩
    rcases (Nat.Prime.dvd_mul hp).1 hd with h | h
    · exact h.trans (Nat.dvd_lcm_left a b)
    · exact h.trans (Nat.dvd_lcm_right a b)

lemma totient_lcm' {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) :
    φ (a.lcm b) = ∏ p ∈ (a * b).primeFactors, (p - 1) := by
  have hs := squarefree_lcm' ha hb
  have hn : a.lcm b ≠ 0 := Nat.lcm_ne_zero ha.ne_zero hb.ne_zero
  have h1 := Nat.totient_mul_prod_primeFactors (a.lcm b)
  rw [Nat.prod_primeFactors_of_squarefree hs] at h1
  rw [← primeFactors_lcm' ha.ne_zero hb.ne_zero]
  rw [mul_comm] at h1
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hn) h1

lemma pair_cond {k : ℕ} (P0 : Finset ℕ) (hP0 : ∀ p ∈ P0, p.Prime) (d e : Fin k → ℕ)
    (hd : ∀ i, Squarefree (d i) ∧ ∀ p, p.Prime → p ∣ d i → k < p)
    (he : ∀ i, Squarefree (e i) ∧ ∀ p, p.Prime → p ∣ e i → k < p)
    (hsd : ∀ i p, p.Prime → p ∣ d i → p ∈ P0) (hse : ∀ i p, p.Prime → p ∣ e i → p ∈ P0)
    (hc : ∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) :
    (∏ p ∈ P0, #((Icc 1 (p-1)).filter (fun v => ∀ j : Fin k, p ∣ d j * e j → v = j.val + 1))) *
      ∏ i, φ ((d i).lcm (e i)) = ∏ p ∈ P0, (p - 1) := by
  have hne : ∀ i, d i * e i ≠ 0 := fun i => mul_ne_zero (hd i).1.ne_zero (he i).1.ne_zero
  have hQ' : P0.filter (fun p => ∃ i, p ∣ d i * e i) =
      univ.biUnion (fun i => (d i * e i).primeFactors) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Nat.mem_primeFactors]
    constructor
    · rintro ⟨hp, i, hi⟩
      exact ⟨i, hP0 p hp, hi, hne i⟩
    · rintro ⟨i, hp, hi, -⟩
      refine ⟨?_, i, hi⟩
      rcases (Nat.Prime.dvd_mul hp).1 hi with h | h
      · exact hsd i p hp h
      · exact hse i p hp h
  have hphi : ∏ i, φ ((d i).lcm (e i)) =
      ∏ p ∈ P0.filter (fun p => ∃ i, p ∣ d i * e i), (p - 1) := by
    rw [hQ', Finset.prod_biUnion]
    · exact Finset.prod_congr rfl (fun i _ => totient_lcm' (hd i).1 (he i).1)
    · intro i _ j _ hij
      exact Nat.Coprime.disjoint_primeFactors (hc i j hij)
  have hcnt : ∀ p ∈ P0,
      #((Icc 1 (p-1)).filter (fun v => ∀ j : Fin k, p ∣ d j * e j → v = j.val + 1))
      = if (∃ i, p ∣ d i * e i) then 1 else p - 1 := by
    intro p hp
    split_ifs with h
    · obtain ⟨i, hi⟩ := h
      apply count_one p _ i hi
      · rcases (Nat.Prime.dvd_mul (hP0 p hp)).1 hi with h | h
        · exact (hd i).2 p (hP0 p hp) h
        · exact (he i).2 p (hP0 p hp) h
      · intro j hj
        by_contra hji
        exact (Nat.Prime.not_coprime_iff_dvd.2 ⟨p, hP0 p hp, hj, hi⟩) (hc j i hji)
    · push Not at h
      exact count_none p _ h
  rw [Finset.prod_congr rfl hcnt, hphi, Finset.prod_ite, Finset.prod_const_one, one_mul,
    mul_comm]
  exact Finset.prod_filter_mul_prod_filter_not P0 _ _

lemma pair_not {k : ℕ} (P0 : Finset ℕ) (d e : Fin k → ℕ)
    (hsd : ∀ i p, p.Prime → p ∣ d i → p ∈ P0) (hse : ∀ i p, p.Prime → p ∣ e i → p ∈ P0)
    (hc : ¬ ∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) :
    ∏ p ∈ P0, #((Icc 1 (p-1)).filter (fun v => ∀ j : Fin k, p ∣ d j * e j → v = j.val + 1))
      = 0 := by
  push Not at hc
  obtain ⟨i, j, hij, hnc⟩ := hc
  obtain ⟨p, hp, hpi, hpj⟩ := Nat.Prime.not_coprime_iff_dvd.1 hnc
  apply Finset.prod_eq_zero (i := p)
  · rcases (Nat.Prime.dvd_mul hp).1 hpi with h | h
    · exact hsd i p hp h
    · exact hse i p hp h
  · exact count_two p _ i j hij hpi hpj

lemma sum_sq_expand {α β : Type*} (B : Finset α) (U : Finset β) (x : α → ℝ)
    (f : β → α → ℝ) :
    ∑ d ∈ B, ∑ e ∈ B, x d * x e * ∑ u ∈ U, f u d * f u e =
      ∑ u ∈ U, (∑ d ∈ B, x d * f u d)^2 := by
  rw [eq_comm]
  simp_rw [sq, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  ring

theorem S_nonneg {k : ℕ} (B : Finset (Fin k → ℕ)) (lam : (Fin k → ℕ) → ℝ)
    (hlam : ∀ d ∈ B, lam d ≠ 0 → ∀ i, Squarefree (d i) ∧ ∀ p, p.Prime → p ∣ d i → k < p) :
    0 ≤ ∑ d ∈ B, ∑ e ∈ B, if (∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) then
      lam d * lam e / ∏ i, (φ ((d i).lcm (e i)) : ℝ) else 0 := by
  set P0 : Finset ℕ := B.biUnion (fun d => univ.biUnion (fun i => (d i).primeFactors))
    with hP0def
  have hP0 : ∀ p ∈ P0, p.Prime := by
    intro p hp
    simp only [hP0def, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Nat.mem_primeFactors] at hp
    obtain ⟨_, _, _, h, _⟩ := hp
    exact h
  have hsub : ∀ d ∈ B, (∀ i, d i ≠ 0) → ∀ i p, p.Prime → p ∣ d i → p ∈ P0 := by
    intro d hd hne i p hp hpd
    simp only [hP0def, Finset.mem_biUnion, Finset.mem_univ, true_and, Nat.mem_primeFactors]
    exact ⟨d, hd, i, hp, hpd, hne i⟩
  set U := P0.pi (fun p => Icc 1 (p - 1)) with hU
  let chi : (Fin k → ℕ) → ((a : ℕ) → a ∈ P0 → ℕ) → Prop :=
    fun d u => ∀ p (h : p ∈ P0), ∀ i : Fin k, p ∣ d i → u p h = i.val + 1
  have hUcard : #U = ∏ p ∈ P0, (p - 1) := by
    rw [hU, Finset.card_pi]
    refine Finset.prod_congr rfl (fun p _ => ?_)
    simp
  have hN : (0 : ℝ) < (#U : ℝ) := by
    rw [hUcard]
    exact_mod_cast Finset.prod_pos (fun p hp => by have := (hP0 p hp).two_le; omega)
  have key : ∀ d ∈ B, ∀ e ∈ B, (#U : ℝ) *
      (if (∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) then
        lam d * lam e / ∏ i, (φ ((d i).lcm (e i)) : ℝ) else 0) =
      lam d * lam e * ∑ u ∈ U,
        ((if chi d u then (1:ℝ) else 0) * (if chi e u then (1:ℝ) else 0)) := by
    intro d hd e he
    by_cases hl : lam d = 0 ∨ lam e = 0
    · rcases hl with h | h <;> rw [h] <;>
        simp only [zero_mul, mul_zero, zero_div, ite_self]
    push Not at hl
    obtain ⟨hld, hle⟩ := hl
    have hd' := hlam d hd hld
    have he' := hlam e he hle
    have hsd := hsub d hd (fun i => (hd' i).1.ne_zero)
    have hse := hsub e he (fun i => (he' i).1.ne_zero)
    have hiff : ∀ u, (chi d u ∧ chi e u) ↔ ∀ a (h : a ∈ P0),
        (fun a v => ∀ j : Fin k, a ∣ d j * e j → v = j.val + 1) a (u a h) := by
      intro u
      constructor
      · rintro ⟨h1, h2⟩ a ha j hj
        rcases (Nat.Prime.dvd_mul (hP0 a ha)).1 hj with h | h
        · exact h1 a ha j h
        · exact h2 a ha j h
      · intro h
        exact ⟨fun a ha j hj => h a ha j (dvd_mul_of_dvd_left hj _),
          fun a ha j hj => h a ha j (dvd_mul_of_dvd_right hj _)⟩
    have hcount : ∑ u ∈ U,
        ((if chi d u then (1:ℝ) else 0) * (if chi e u then (1:ℝ) else 0)) =
        ((∏ p ∈ P0, #((Icc 1 (p-1)).filter
          (fun v => ∀ j : Fin k, p ∣ d j * e j → v = j.val + 1)) : ℕ) : ℝ) := by
      have hcf := card_filter_pi P0 (fun p => Icc 1 (p-1))
        (fun a v => ∀ j : Fin k, a ∣ d j * e j → v = j.val + 1)
      have h2 : (∑ u ∈ U,
          ((if chi d u then (1:ℝ) else 0) * (if chi e u then (1:ℝ) else 0))) =
          ((#((P0.pi fun p => Icc 1 (p - 1)).filter (fun u => ∀ (a : ℕ) (h : a ∈ P0) (j : Fin k),
            a ∣ d j * e j → u a h = j.val + 1)) : ℕ) : ℝ) := by
        rw [Finset.card_filter]
        push_cast
        refine Finset.sum_congr rfl (fun u _ => ?_)
        by_cases h : ∀ a (h : a ∈ P0), ∀ j : Fin k, a ∣ d j * e j → u a h = j.val + 1
        · have h' := (hiff u).2 h
          rw [if_pos h, if_pos h'.1, if_pos h'.2]
          norm_num
        · rw [if_neg h]
          by_cases h1 : chi d u
          · have h2 : ¬ chi e u := fun h2 => h ((hiff u).1 ⟨h1, h2⟩)
            rw [if_neg h2]
            norm_num
          · rw [if_neg h1]
            norm_num
      rw [h2]
      congr 1
      convert hcf using 4
    rw [hcount]
    split_ifs with hc
    · have hpc := pair_cond P0 hP0 d e hd' he' hsd hse hc
      have hpos : (∏ i, (φ ((d i).lcm (e i)) : ℝ)) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro i _
        exact_mod_cast (Nat.totient_pos.2 (Nat.pos_of_ne_zero
          (Nat.lcm_ne_zero (hd' i).1.ne_zero (he' i).1.ne_zero))).ne'
      have hY : ((∏ i, φ ((d i).lcm (e i)) : ℕ) : ℝ) = ∏ i, (φ ((d i).lcm (e i)) : ℝ) :=
        Nat.cast_prod _ _
      rw [hUcard, ← hpc, Nat.cast_mul, hY]
      generalize (∏ i, (φ ((d i).lcm (e i)) : ℝ)) = Y at hpos ⊢
      generalize ((∏ p ∈ P0, #((Icc 1 (p-1)).filter
          (fun v => ∀ j : Fin k, p ∣ d j * e j → v = j.val + 1)) : ℕ) : ℝ) = X
      rw [mul_div_assoc', div_eq_iff hpos]
      ring
    · rw [pair_not P0 d e hsd hse hc, Nat.cast_zero, mul_zero, mul_zero]
  have hS : (#U : ℝ) * (∑ d ∈ B, ∑ e ∈ B,
      if (∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) then
        lam d * lam e / ∏ i, (φ ((d i).lcm (e i)) : ℝ) else 0) =
      ∑ u ∈ U, (∑ d ∈ B, lam d * (if chi d u then (1:ℝ) else 0))^2 := by
    rw [← sum_sq_expand, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun d hd => ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun e he => key d hd e he)
  have h0 : 0 ≤ (#U : ℝ) * (∑ d ∈ B, ∑ e ∈ B,
      if (∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) then
        lam d * lam e / ∏ i, (φ ((d i).lcm (e i)) : ℝ) else 0) := by
    rw [hS]
    exact Finset.sum_nonneg (fun u _ => sq_nonneg _)
  exact (mul_nonneg_iff_of_pos_left hN).1 h0


theorem card_divisors_mul_le' (a b : ℕ) :
    (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  rw [Nat.divisors_mul]
  exact Finset.card_mul_le

lemma two_pow_card_primeFactors_le (r : ℕ) (hr : r ≠ 0) :
    2 ^ r.primeFactors.card ≤ r.divisors.card := by
  rw [Nat.card_divisors hr, ← Finset.prod_const]
  apply Finset.prod_le_prod'
  intro p hp
  have : 1 ≤ r.factorization p := by
    have := Nat.support_factorization r ▸ hp
    exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp this)
  omega

theorem le_card_divisors_mul_totient (r : ℕ) : r ≤ r.divisors.card * φ r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  have key := Nat.totient_mul_prod_primeFactors r
  set P := ∏ p ∈ r.primeFactors, (p - 1) with hP
  have hPpos : 0 < P := by
    apply Finset.prod_pos
    intro p hp
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    omega
  have h2 : ∏ p ∈ r.primeFactors, p ≤ 2 ^ r.primeFactors.card * P := by
    rw [hP, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod'
    intro p hp
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    omega
  have h3 : r * P ≤ (2 ^ r.primeFactors.card * φ r) * P := by
    rw [← key]
    calc φ r * ∏ p ∈ r.primeFactors, p ≤ φ r * (2 ^ r.primeFactors.card * P) :=
          Nat.mul_le_mul_left _ h2
      _ = (2 ^ r.primeFactors.card * φ r) * P := by ring
  have h4 : r ≤ 2 ^ r.primeFactors.card * φ r := Nat.le_of_mul_le_mul_right h3 hPpos
  calc r ≤ 2 ^ r.primeFactors.card * φ r := h4
    _ ≤ r.divisors.card * φ r :=
        Nat.mul_le_mul_right _ (two_pow_card_primeFactors_le r hr.ne')

/-- f b n = tau(n)^b / n -/
noncomputable def f (b n : ℕ) : ℝ := ((n.divisors.card : ℝ) ^ b) / n

lemma f_nonneg (b n : ℕ) : 0 ≤ f b n := by
  unfold f; positivity

lemma step (b N : ℕ) :
    ∑ r ∈ Icc 1 N, f (b + 1) r ≤ (∑ r ∈ Icc 1 N, f b r) ^ 2 := by
  -- pointwise bound
  have hpt : ∀ r ∈ Icc 1 N, f (b + 1) r ≤ ∑ d ∈ r.divisors, f b d * f b (r / d) := by
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have e1 : f (b + 1) r = ∑ d ∈ r.divisors, ((r.divisors.card : ℝ) ^ b) / r := by
      rw [Finset.sum_const, nsmul_eq_mul, f, pow_succ]
      ring
    rw [e1]
    apply Finset.sum_le_sum
    intro d hd
    have hdr : d ∣ r := Nat.dvd_of_mem_divisors hd
    obtain ⟨e, rfl⟩ := hdr
    have hd0 : d ≠ 0 := by rintro rfl; simp at hr1
    have he0 : e ≠ 0 := by rintro rfl; simp at hr1
    rw [Nat.mul_div_cancel_left e (Nat.pos_of_ne_zero hd0), f, f, div_mul_div_comm,
      ← mul_pow]
    push_cast
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    exact_mod_cast card_divisors_mul_le' d e
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [← Finset.sum_sigma (Icc 1 N) (fun r => r.divisors) (fun x => f b x.2 * f b (x.1 / x.2))]
  set g : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun x => (x.2, x.1 / x.2) with hg
  have hinj : Set.InjOn g ((Icc 1 N).sigma fun r => r.divisors) := by
    rintro ⟨r1, d1⟩ h1 ⟨r2, d2⟩ h2 heq
    simp only [Finset.mem_coe, Finset.mem_sigma, Nat.mem_divisors] at h1 h2
    simp only [hg, Prod.mk.injEq] at heq
    obtain ⟨rfl, he⟩ := heq
    have : r1 = r2 := by
      rw [← Nat.div_mul_cancel h1.2.1, ← Nat.div_mul_cancel h2.2.1, he]
    subst this; rfl
  have himg := Finset.sum_image (f := fun y : ℕ × ℕ => f b y.1 * f b y.2) hinj
  simp only [hg] at himg
  rw [← himg]
  have hsub : ((Icc 1 N).sigma fun r => r.divisors).image g ⊆ Icc 1 N ×ˢ Icc 1 N := by
    intro y hy
    simp only [Finset.mem_image, Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hy
    obtain ⟨⟨r, d⟩, ⟨⟨hr1, hrN⟩, hdr, -⟩, rfl⟩ := hy
    simp only [hg, Finset.mem_product, Finset.mem_Icc]
    dsimp only at hr1 hrN hdr ⊢
    obtain ⟨e, rfl⟩ := hdr
    have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hr1)
    have he0 : 0 < e := Nat.pos_of_ne_zero (by rintro rfl; simp at hr1)
    rw [Nat.mul_div_cancel_left e hd0]
    refine ⟨⟨hd0, ?_⟩, ⟨he0, ?_⟩⟩
    · exact le_trans (Nat.le_mul_of_pos_right d he0) hrN
    · exact le_trans (Nat.le_mul_of_pos_left e hd0) hrN
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun y _ _ => mul_nonneg (f_nonneg b y.1) (f_nonneg b y.2))).trans ?_
  rw [Finset.sum_product, sq, Finset.sum_mul_sum]

theorem sum_tau_pow_div_le (b N : ℕ) :
    ∑ r ∈ Icc 1 N, ((r.divisors.card : ℝ) ^ b) / r ≤ (1 + Real.log N) ^ (2 ^ b) := by
  change ∑ r ∈ Icc 1 N, f b r ≤ _
  induction b with
  | zero =>
    have h := harmonic_le_one_add_log N
    rw [harmonic_eq_sum_Icc] at h
    push_cast at h
    simpa [f] using h
  | succ b ih =>
    have h0 : 0 ≤ ∑ r ∈ Icc 1 N, f b r := Finset.sum_nonneg (fun r _ => f_nonneg b r)
    calc ∑ r ∈ Icc 1 N, f (b + 1) r ≤ (∑ r ∈ Icc 1 N, f b r) ^ 2 := step b N
      _ ≤ ((1 + Real.log N) ^ (2 ^ b)) ^ 2 := pow_le_pow_left₀ h0 ih 2
      _ = (1 + Real.log N) ^ (2 ^ (b + 1)) := by rw [← pow_mul, pow_succ]

theorem sum_tau_pow_div_totient_le (b N : ℕ) :
    ∑ r ∈ Icc 1 N, ((r.divisors.card : ℝ) ^ b) / (φ r : ℝ) ≤ (1 + Real.log N) ^ (2 ^ (b + 1)) := by
  refine le_trans ?_ (sum_tau_pow_div_le (b + 1) N)
  apply Finset.sum_le_sum
  intro r hr
  have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
  have hphi : (0 : ℝ) < φ r := by exact_mod_cast Nat.totient_pos.mpr hr1
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr1
  rw [div_le_div_iff₀ hphi hrpos, pow_succ, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact_mod_cast le_card_divisors_mul_totient r


theorem psi_interval (η : ℝ) (hη : 0 < η) : ∃ N1 : ℕ, ∀ N : ℕ, N1 ≤ N → ∀ h : ℕ, h ≤ N →
    (1 - η) * N ≤ Chebyshev.psi ((2*N+h : ℕ) : ℝ) - Chebyshev.psi ((N+h : ℕ):ℝ) := by
  obtain ⟨x0, hx0⟩ := (Metric.tendsto_atTop.1 psi_pnt) (η/6) (by positivity)
  refine ⟨⌈x0⌉₊ + 1, fun N hN h hh => ?_⟩
  have hc := Nat.le_ceil x0
  have hNr : ((⌈x0⌉₊ + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hN
  push_cast at hNr
  have key : ∀ x : ℕ, N ≤ x → |Chebyshev.psi x - x| ≤ η/6 * x := by
    intro x hx
    have hxr : (N:ℝ) ≤ x := by exact_mod_cast hx
    have hxpos : (0:ℝ) < x := by linarith [(Nat.cast_nonneg ⌈x0⌉₊ : (0:ℝ) ≤ _)]
    have := hx0 x (by linarith)
    rw [Real.dist_eq] at this
    have e : Chebyshev.psi x - x = x * (Chebyshev.psi x / x - 1) := by field_simp
    rw [e, abs_mul, abs_of_pos hxpos]
    nlinarith [abs_nonneg (Chebyshev.psi x / x - 1)]
  have k1 := key (N+h) (by omega)
  have k2 := key (2*N+h) (by omega)
  have hhr : (h:ℝ) ≤ N := by exact_mod_cast hh
  push_cast at k1 k2 ⊢
  rw [abs_le] at k1 k2
  have := mul_le_mul_of_nonneg_left hhr hη.le
  nlinarith

theorem pp_sum_le (X : ℕ) (hX : 1 ≤ X) :
    ∑ m ∈ Ioc 0 X, (if ¬ m.Prime then Λ m else 0) ≤ 2 * √(X:ℝ) * log X := by
  have := Chebyshev.psi_sub_theta_le (x := X) (by exact_mod_cast hX)
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, Finset.sum_filter] at this
  exact this

lemma min_le_split {D M T s m : ℝ} (hs : 0 < s) (hm : 0 < m) (hM : D ≤ M) (hT : D ≤ T)
    (hM0 : 0 ≤ M) (hT0 : 0 ≤ T) : D ≤ s * (M / m) + (1 / s) * (m * T) := by
  rcases le_or_gt s m with h | h
  · have h1 : T ≤ (1 / s) * (m * T) := by
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hs]; nlinarith
    have h2 : 0 ≤ s * (M / m) := by positivity
    linarith
  · have h1 : M ≤ s * (M / m) := by
      rw [mul_div_assoc', le_div_iff₀ hm]; nlinarith
    have h2 : 0 ≤ (1 / s) * (m * T) := by positivity
    linarith

theorem agg {α : Type*} (G : Finset α) (r : α → ℕ) (D : α → ℝ) (M T : ℕ → ℝ) (s : ℝ) (hs : 0 < s)
    (hD : ∀ P ∈ G, D P ≤ M (r P)) (hDT : ∀ P ∈ G, D P ≤ T (r P))
    (hM0 : ∀ P ∈ G, 0 ≤ M (r P)) (hT0 : ∀ P ∈ G, 0 ≤ T (r P)) :
    ∑ P ∈ G, D P ≤ s * ∑ x ∈ G.image r, M x +
      (1 / s) * ∑ P ∈ G, (#{P' ∈ G | r P' = r P} : ℝ) * T (r P) := by
  have hm : ∀ P ∈ G, (0:ℝ) < #{P' ∈ G | r P' = r P} := fun P hP => by
    have : 0 < #{P' ∈ G | r P' = r P} := Finset.card_pos.2 ⟨P, Finset.mem_filter.2 ⟨hP, rfl⟩⟩
    exact_mod_cast this
  have h1 : ∑ P ∈ G, D P ≤ ∑ P ∈ G, (s * (M (r P) / #{P' ∈ G | r P' = r P}) +
      (1 / s) * (#{P' ∈ G | r P' = r P} * T (r P))) :=
    Finset.sum_le_sum fun P hP => min_le_split hs (hm P hP) (hD P hP) (hDT P hP) (hM0 P hP) (hT0 P hP)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1
  have h2 : ∑ P ∈ G, M (r P) / (#{P' ∈ G | r P' = r P} : ℝ) = ∑ x ∈ G.image r, M x := by
    rw [Finset.sum_comp (fun x => M x / (#{P' ∈ G | r P' = x} : ℝ)) r]
    refine Finset.sum_congr rfl fun x hx => ?_
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hx
    rw [nsmul_eq_mul, mul_div_cancel₀]
    exact (hm P hP).ne'
  rw [h2] at h1
  exact h1

theorem fiber_card_le {k : ℕ} (G : Finset ((Fin k → ℕ) × (Fin k → ℕ))) (R : ℕ) (hR : R ≠ 0) :
    #{P' ∈ G | ∏ i, (P'.1 i).lcm (P'.2 i) = R} ≤ R.divisors.card ^ (2 * k) := by
  have hsub : G.filter (fun P' => ∏ i, (P'.1 i).lcm (P'.2 i) = R) ⊆
      Fintype.piFinset (fun _ : Fin k => R.divisors) ×ˢ Fintype.piFinset (fun _ : Fin k => R.divisors) := by
    intro P' hP'
    rw [Finset.mem_filter] at hP'
    have hdv : ∀ i, (P'.1 i).lcm (P'.2 i) ∣ R := fun i => hP'.2 ▸
      Finset.dvd_prod_of_mem (fun i => (P'.1 i).lcm (P'.2 i)) (mem_univ i)
    rw [Finset.mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset]
    exact ⟨fun i => Nat.mem_divisors.2 ⟨(Nat.dvd_lcm_left _ _).trans (hdv i), hR⟩,
      fun i => Nat.mem_divisors.2 ⟨(Nat.dvd_lcm_right _ _).trans (hdv i), hR⟩⟩
  refine (Finset.card_le_card hsub).trans ?_
  rw [Finset.card_product, Fintype.card_piFinset]
  simp [two_mul, pow_add]

theorem class_exists {k : ℕ} {L : ℝ} (Z b W : ℕ) (P : Finset ℕ) (h d e : Fin k → ℕ) (i0 : Fin k)
    (hh : ∀ i j, i < j → ∀ p : ℕ, p.Prime → (p:ℤ) ∣ (h j : ℤ) - (h i : ℤ) → (p:ℝ) ≤ L)
    (hb : ∀ p : ℕ, p.Prime → (p:ℝ) ≤ L → p ≠ Z → ∀ i, ¬ p ∣ b + h i)
    (hP : ∀ p, p ∈ P ↔ p.Prime ∧ (p:ℝ) ≤ L ∧ p ≠ Z) (hW : W = ∏ p ∈ P, p)
    (hd : ∀ i, 1 ≤ d i) (he : ∀ i, 1 ≤ e i) (hd0 : d i0 = 1) (he0 : e i0 = 1)
    (hdZ : (∏ i, d i).Coprime Z) (heZ : (∏ i, e i).Coprime Z)
    (c1 : ∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) (c2 : (∏ i, d i * e i).Coprime W) :
    ∃ n0 : ℕ, (∀ n : ℕ, ((∀ p : ℕ, p.Prime → (p:ℝ) ≤ L → p ≠ Z → n ≡ b [MOD p]) ∧
        (∀ i, d i ∣ n + h i) ∧ (∀ i, e i ∣ n + h i)) ↔ n ≡ n0 [MOD W * ∏ i, (d i).lcm (e i)]) ∧
      (n0 + h i0).Coprime (W * ∏ i, (d i).lcm (e i)) := by
  have hPp : ∀ p ∈ P, p.Prime := fun p hp => ((hP p).1 hp).1
  obtain ⟨x, hx⟩ := crt_equiv (P.disjSum (univ : Finset (Fin k)))
    (fun a => ((Sum.elim id (fun i => (d i).lcm (e i)) a : ℕ) : ℤ))
    (Sum.elim (fun _ => (b:ℤ)) (fun i => -(h i:ℤ))) (moduli_coprime hPp hW c1 c2)
  set q : ℕ := W * ∏ i, (d i).lcm (e i) with hq
  have hprod : ∏ a ∈ P.disjSum (univ : Finset (Fin k)),
      ((Sum.elim id (fun i => (d i).lcm (e i)) a : ℕ) : ℤ) = (q : ℤ) := by
    rw [Finset.prod_disjSum, hq, hW]; push_cast; rfl
  have hqpos : 0 < q := Nat.mul_pos (hW ▸ Finset.prod_pos fun p hp => (hPp p hp).pos)
    (Finset.prod_pos fun i _ => Nat.lcm_pos (hd i) (he i))
  have hxq : x ≡ ((x % (q:ℤ)).toNat : ℤ) [ZMOD q] := by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hqpos.ne'))]
    exact (Int.mod_modEq x q).symm
  have hiff : ∀ n : ℕ, ((∀ p : ℕ, p.Prime → (p:ℝ) ≤ L → p ≠ Z → n ≡ b [MOD p]) ∧
        (∀ i, d i ∣ n + h i) ∧ (∀ i, e i ∣ n + h i)) ↔ n ≡ (x % (q:ℤ)).toNat [MOD q] := by
    intro n
    rw [pred_iff hP, hx, hprod, ← Int.natCast_modEq_iff]
    exact ⟨fun H => H.trans hxq, fun H => H.trans hxq.symm⟩
  refine ⟨_, hiff, ?_⟩
  obtain ⟨hn1, hn2, hn3⟩ := (hiff _).2 (Nat.ModEq.refl _)
  apply Nat.coprime_of_dvd
  intro p hp hpm hpq
  rcases (Nat.Prime.dvd_mul hp).1 hpq with hW' | hl
  · rw [hW] at hW'
    obtain ⟨q', hq', hpq'⟩ := (Nat.Prime.prime hp).dvd_finsetProd_iff _ |>.1 hW'
    have hqP := (hP q').1 hq'
    rw [← (Nat.prime_dvd_prime_iff_eq hp hqP.1).1 hpq'] at hqP
    exact star hb hn1 hp hqP.2.1 hqP.2.2 i0 hpm
  · obtain ⟨i, -, hpi⟩ := (Nat.Prime.prime hp).dvd_finsetProd_iff _ |>.1 hl
    have hpi' : p ∣ d i * e i := hpi.trans (lcm_dvd_de _ _)
    have hpn := dvd_of_dvd_de hp hpi' (hn2 i) (hn3 i)
    by_cases hii : i = i0
    · subst hii
      rw [hd0, he0, Nat.lcm_one_left] at hpi
      exact hp.one_lt.ne' (Nat.dvd_one.1 hpi)
    · exact star hb hn1 hp (small_of_two hh hp hii hpn hpm) (ne_Z hdZ heZ hp i hpi') i0 hpm

theorem Icc_one_eq (x : ℕ) : Icc 1 x = Ioc 0 x := by ext n; simp; omega

theorem psi_nat (x : ℕ) : Chebyshev.psi (x:ℝ) = ∑ n ∈ Icc 1 x, Λ n := by
  rw [Chebyshev.psi, Nat.floor_natCast, Icc_one_eq]

theorem shift_sum (N q n0 h0 : ℕ) :
    ∑ n ∈ Ioc N (2 * N), (if n ≡ n0 [MOD q] then Λ (n + h0) else 0) =
      (∑ n ∈ (Icc 1 (2*N + h0)).filter (fun n => n % q = (n0 + h0) % q), Λ n) -
      ∑ n ∈ (Icc 1 (N + h0)).filter (fun n => n % q = (n0 + h0) % q), Λ n := by
  rw [Finset.sum_filter, Finset.sum_filter, Icc_one_eq, Icc_one_eq,
    ← Finset.sum_Ioc_consecutive _ (Nat.zero_le (N + h0)) (by omega : N + h0 ≤ 2 * N + h0),
    add_sub_cancel_left]
  have hmap : Ioc (N + h0) (2 * N + h0) = (Ioc N (2 * N)).map (addRightEmbedding h0) := by
    rw [Finset.map_add_right_Ioc]
  rw [hmap, Finset.sum_map]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [addRightEmbedding_apply]
  have : n ≡ n0 [MOD q] ↔ (n + h0) % q = (n0 + h0) % q :=
    ⟨fun H => H.add_right h0, fun H => Nat.ModEq.add_right_cancel' h0 H⟩
  exact if_congr this rfl rfl

theorem inner_le (N q n0 h0 : ℕ) (hq : 0 < q) (hh : h0 ≤ N) :
    ∑ n ∈ Ioc N (2 * N), (if n ≡ n0 [MOD q] then Λ (n + h0) else 0) ≤
      log (3 * N) * (N / q + 1) := by
  have h1 : ∀ n ∈ Ioc N (2 * N), (if n ≡ n0 [MOD q] then Λ (n + h0) else 0) ≤
      (if n ≡ n0 [MOD q] then log (3 * N) else 0) := by
    intro n hn
    rw [Finset.mem_Ioc] at hn
    split_ifs
    · refine ArithmeticFunction.vonMangoldt_le_log.trans ?_
      apply Real.log_le_log (by exact_mod_cast (by omega : 0 < n + h0))
      exact_mod_cast (by omega : n + h0 ≤ 3 * N)
    · rfl
  refine (Finset.sum_le_sum h1).trans ?_
  rw [sum_ite_card]
  have hc := count_bound N q n0 hq
  rw [abs_le] at hc
  have hl : 0 ≤ log (3 * (N:ℝ)) := by
    rcases Nat.eq_zero_or_pos N with h0' | h0'
    · simp [h0']
    · have : (1:ℝ) ≤ N := by exact_mod_cast h0'
      exact Real.log_nonneg (by linarith)
  exact mul_le_mul_of_nonneg_left (by linarith [hc.2]) hl

theorem inner_nonneg (N q n0 h0 : ℕ) :
    0 ≤ ∑ n ∈ Ioc N (2 * N), (if n ≡ n0 [MOD q] then Λ (n + h0) else 0) :=
  Finset.sum_nonneg fun n _ => by split_ifs; exact ArithmeticFunction.vonMangoldt_nonneg; rfl

theorem lower_Y {k m : ℕ} (F : Fin m → Fin k → ℝ → ℝ) (δ : ℝ) (hδ1 : δ ≤ 1)
    (hsupp : ∀ j (t : Fin k → ℝ), (∀ l, 0 ≤ t l) → ∏ l, F j l (t l) ≠ 0 → ∑ l, t l ≤ δ)
    (ε : ℝ) (N : ℕ) (hN : 2 ≤ N) (Z : ℕ) (h : Fin k → ℕ) (b : ℕ) (i0 : Fin k) (hh0 : h i0 ≤ N)
    (w : ℕ → ℝ) (hw : ∀ n, w n = if ∀ p : ℕ, p.Prime → (p:ℝ) ≤ ε * log N → p ≠ Z → n ≡ b [MOD p] then
      (∑ d ∈ Fintype.piFinset fun i => (n + h i).divisors, if (∏ i, d i).Coprime Z then
      (∏ i, (μ (d i) : ℝ)) * ∑ j, ∏ l, F j l (log (d l) / log N) else 0) ^ 2 else 0) :
    (∑ d ∈ Fintype.piFinset (fun _ : Fin k => Icc 1 N), ∑ e ∈ Fintype.piFinset (fun _ : Fin k => Icc 1 N),
      (if d i0 = 1 ∧ e i0 = 1 then lam F N Z d * lam F N Z e *
        ∑ n ∈ Ioc N (2 * N), (if (∀ p : ℕ, p.Prime → (p:ℝ) ≤ ε * log N → p ≠ Z → n ≡ b [MOD p]) ∧
          (∀ i, d i ∣ n + h i) ∧ (∀ i, e i ∣ n + h i) then Λ (n + h i0) else 0) else 0)) -
      (∑ d ∈ Fintype.piFinset (fun _ : Fin k => Icc 1 N), |lam F N Z d|) ^ 2 *
        ∑ m ∈ Ioc 0 (3 * N), (if ¬ m.Prime then Λ m else 0) ≤
      log (3 * N) * ∑ n ∈ Ioc N (2 * N), (if (n + h i0).Prime then w n else 0) := by
  set K := Fintype.piFinset (fun _ : Fin k => Icc 1 N) with hK
  set L := lam F N Z with hL
  set S := ∑ d ∈ K, |L d| with hS
  set V : ℕ → ℝ := fun n => ∑ d ∈ K, if d i0 = 1 ∧ (∀ i, d i ∣ n + h i) then L d else 0 with hV
  set w' : ℕ → ℝ := fun n => if (∀ p : ℕ, p.Prime → (p:ℝ) ≤ ε * log N → p ≠ Z → n ≡ b [MOD p]) then
    V n ^ 2 else 0 with hw'
  have hVS : ∀ n, |V n| ≤ S := by
    intro n
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => ?_)
    split_ifs <;> simp
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hw'0 : ∀ n, 0 ≤ w' n := fun n => by simp only [hw']; split_ifs <;> positivity
  have hw'S : ∀ n, w' n ≤ S ^ 2 := by
    intro n; simp only [hw']
    split_ifs
    · exact sq_le_sq' (abs_le.1 (hVS n)).1 (abs_le.1 (hVS n)).2
    · positivity
  -- step i
  have hstep1 : ∀ n ∈ Ioc N (2 * N), (n + h i0).Prime → w n = w' n := by
    intro n hn hp
    have hn0 : 0 < n := by rw [Finset.mem_Ioc] at hn; omega
    rw [hw n]
    have hinner := inner_eq F δ hδ1 hsupp N Z hN h n hn0
    simp only [lam] at hinner
    rw [hinner]
    simp only [hw']
    congr 2
    refine Finset.sum_congr rfl fun d _ => ?_
    have e1 : (if (∏ i, d i).Coprime Z then
        (∏ i, (μ (d i) : ℝ)) * ∑ j, ∏ l, F j l (log (d l) / log N) else 0) = L d := by
      simp only [hL, lam]
    rw [e1]
    by_cases hLd : L d = 0
    · simp [hLd]
    by_cases hdv : ∀ i, d i ∣ n + h i
    · have hd1 : d i0 = 1 := by
        rcases (Nat.dvd_prime hp).1 (hdv i0) with h1 | h1
        · exact h1
        · exfalso
          obtain ⟨hpos, hprod⟩ := lam_support F δ hsupp N Z hN d hLd
          have hi0 : d i0 ≤ ∏ j, d j := Finset.single_le_prod' (f := d) (fun j _ => hpos j) (mem_univ i0)
          have hi0r : (d i0 : ℝ) ≤ ∏ j, (d j : ℝ) := by exact_mod_cast hi0
          have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
          have : (N : ℝ) ^ δ ≤ N := by
            calc (N : ℝ) ^ δ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 hδ1
              _ = N := Real.rpow_one _
          have h2 : (d i0 : ℝ) ≤ N := hi0r.trans (hprod.trans this)
          rw [h1] at h2
          have h3 : N < n + h i0 := by rw [Finset.mem_Ioc] at hn; omega
          have : ((n + h i0 : ℕ) : ℝ) > N := by exact_mod_cast h3
          linarith
      simp [hdv, hd1]
    · simp [hdv]
  -- step ii
  have hstep2 : ∀ n, Λ (n + h i0) * w' n = ∑ d ∈ K, ∑ e ∈ K,
      (if d i0 = 1 ∧ e i0 = 1 then L d * L e *
        (if (∀ p : ℕ, p.Prime → (p:ℝ) ≤ ε * log N → p ≠ Z → n ≡ b [MOD p]) ∧
          (∀ i, d i ∣ n + h i) ∧ (∀ i, e i ∣ n + h i) then Λ (n + h i0) else 0) else 0) := by
    intro n
    simp only [hw']
    split_ifs with hc
    · have hcT : (∀ p : ℕ, p.Prime → (p:ℝ) ≤ ε * log N → p ≠ Z → n ≡ b [MOD p]) ↔ True :=
        iff_true_intro hc
      simp only [hcT, true_and]
      simp only [hV]
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases h1 : d i0 = 1 <;> by_cases h2 : e i0 = 1 <;>
        by_cases h3 : (∀ i, d i ∣ n + h i) <;> by_cases h4 : (∀ i, e i ∣ n + h i) <;>
        simp [h1, h2, h3, h4] <;> ring
    · simp only [mul_zero]
      symm
      refine Finset.sum_eq_zero fun d _ => Finset.sum_eq_zero fun e _ => ?_
      simp [hc]
  have hsum2 : ∑ n ∈ Ioc N (2 * N), Λ (n + h i0) * w' n = ∑ d ∈ K, ∑ e ∈ K,
      (if d i0 = 1 ∧ e i0 = 1 then L d * L e *
        ∑ n ∈ Ioc N (2 * N), (if (∀ p : ℕ, p.Prime → (p:ℝ) ≤ ε * log N → p ≠ Z → n ≡ b [MOD p]) ∧
          (∀ i, d i ∣ n + h i) ∧ (∀ i, e i ∣ n + h i) then Λ (n + h i0) else 0) else 0) := by
    rw [Finset.sum_congr rfl fun n _ => hstep2 n, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs
    · rw [Finset.mul_sum]
    · simp
  -- step iii
  have hstep3 : ∀ n ∈ Ioc N (2 * N), Λ (n + h i0) * w' n -
      S ^ 2 * (if ¬ (n + h i0).Prime then Λ (n + h i0) else 0) ≤
      log (3 * N) * (if (n + h i0).Prime then w n else 0) := by
    intro n hn
    by_cases hp : (n + h i0).Prime
    · rw [if_pos hp, if_neg (not_not.2 hp), hstep1 n hn hp, mul_zero, sub_zero]
      refine mul_le_mul_of_nonneg_right ?_ (hw'0 n)
      refine ArithmeticFunction.vonMangoldt_le_log.trans ?_
      rw [Finset.mem_Ioc] at hn
      apply Real.log_le_log (by exact_mod_cast (by omega : 0 < n + h i0))
      exact_mod_cast (by omega : n + h i0 ≤ 3 * N)
    · rw [if_neg hp, if_pos hp, mul_zero, sub_nonpos, mul_comm]
      exact mul_le_mul_of_nonneg_right (hw'S n) ArithmeticFunction.vonMangoldt_nonneg
  -- step iv
  have hstep4 : ∑ n ∈ Ioc N (2 * N), (if ¬ (n + h i0).Prime then Λ (n + h i0) else 0) ≤
      ∑ m ∈ Ioc 0 (3 * N), (if ¬ m.Prime then Λ m else 0) := by
    have : ∑ n ∈ Ioc N (2 * N), (if ¬ (n + h i0).Prime then Λ (n + h i0) else 0) =
        ∑ m ∈ (Ioc N (2 * N)).map (addRightEmbedding (h i0)), (if ¬ m.Prime then Λ m else 0) := by
      rw [Finset.sum_map]; rfl
    rw [this]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro x hx
      rw [Finset.mem_map] at hx
      obtain ⟨n, hn, rfl⟩ := hx
      rw [Finset.mem_Ioc] at hn ⊢
      simp only [addRightEmbedding_apply]
      omega
    · intro x _ _
      split_ifs <;> first | exact le_refl _ | exact ArithmeticFunction.vonMangoldt_nonneg
  have hfin := Finset.sum_le_sum hstep3
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum2] at hfin
  have := mul_le_mul_of_nonneg_left hstep4 (sq_nonneg S)
  linarith

noncomputable def Inn (ε : ℝ) (N Z b : ℕ) {k : ℕ} (h : Fin k → ℕ) (i0 : Fin k) (d e : Fin k → ℕ) : ℝ :=
  ∑ n ∈ Ioc N (2 * N), (if (∀ p : ℕ, p.Prime → (p:ℝ) ≤ ε * log N → p ≠ Z → n ≡ b [MOD p]) ∧
    (∀ i, d i ∣ n + h i) ∧ (∀ i, e i ∣ n + h i) then Λ (n + h i0) else 0)

noncomputable def psiN (x : ℕ) : ℝ := ∑ n ∈ Icc 1 x, Λ n

noncomputable def Err (ε : ℝ) (N Z b : ℕ) {k : ℕ} (h : Fin k → ℕ) (i0 : Fin k) (W : ℕ)
    (d e : Fin k → ℕ) : ℝ :=
  Inn ε N Z b h i0 d e - (psiN (2 * N + h i0) - psiN (N + h i0)) / (φ (W * ∏ i, (d i).lcm (e i)) : ℝ)

theorem psiN_mono {x y : ℕ} (hxy : x ≤ y) : psiN x ≤ psiN y :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl hxy)
    fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg

theorem psiN_le (x : ℕ) : psiN x ≤ 6 * x := by
  have h1 := Chebyshev.psi_le_const_mul_self (x := (x:ℝ)) (Nat.cast_nonneg _)
  rw [psi_nat] at h1
  have h4 : log 4 < 2 := by
    have := Real.log_two_lt_d9
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith
  have : (0:ℝ) ≤ x := Nat.cast_nonneg _
  unfold psiN; nlinarith

theorem pair_err {k : ℕ} {L : ℝ} (N Z b W : ℕ) (ε : ℝ) (hL : L = ε * log N) (P : Finset ℕ)
    (h d e : Fin k → ℕ) (i0 : Fin k) (hN : 1 ≤ N) (hh0 : h i0 ≤ N)
    (hh : ∀ i j, i < j → ∀ p : ℕ, p.Prime → (p:ℤ) ∣ (h j : ℤ) - (h i : ℤ) → (p:ℝ) ≤ L)
    (hb : ∀ p : ℕ, p.Prime → (p:ℝ) ≤ L → p ≠ Z → ∀ i, ¬ p ∣ b + h i)
    (hP : ∀ p, p ∈ P ↔ p.Prime ∧ (p:ℝ) ≤ L ∧ p ≠ Z) (hW : W = ∏ p ∈ P, p)
    (hd : ∀ i, 1 ≤ d i) (he : ∀ i, 1 ≤ e i) (hd0 : d i0 = 1) (he0 : e i0 = 1)
    (hdZ : (∏ i, d i).Coprime Z) (heZ : (∏ i, e i).Coprime Z)
    (c1 : ∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) (c2 : (∏ i, d i * e i).Coprime W)
    (q : ℕ) (hq : q = W * ∏ i, (d i).lcm (e i)) (hqN : q ≤ N) (M1 M2 : ℝ)
    (hM1 : ∀ a : ℕ, a.Coprime q → |(∑ n ∈ (Icc 1 (N + h i0)).filter (fun n => n % q = a % q), Λ n) -
      (∑ n ∈ Icc 1 (N + h i0), Λ n) / (φ q : ℝ)| ≤ M1)
    (hM2 : ∀ a : ℕ, a.Coprime q → |(∑ n ∈ (Icc 1 (2 * N + h i0)).filter (fun n => n % q = a % q), Λ n) -
      (∑ n ∈ Icc 1 (2 * N + h i0), Λ n) / (φ q : ℝ)| ≤ M2) :
    |Err ε N Z b h i0 W d e| ≤ M1 + M2 ∧
      |Err ε N Z b h i0 W d e| ≤ (2 * log (3 * N) + 18) * N / (φ q : ℝ) := by
  subst hL
  obtain ⟨n0, hiff, hcop⟩ := class_exists Z b W P h d e i0 hh hb hP hW hd he hd0 he0 hdZ heZ c1 c2
  rw [← hq] at hiff hcop
  have hPp : ∀ p ∈ P, p.Prime := fun p hp => ((hP p).1 hp).1
  have hqpos : 0 < q := hq ▸ Nat.mul_pos (hW ▸ Finset.prod_pos fun p hp => (hPp p hp).pos)
    (Finset.prod_pos fun i _ => Nat.lcm_pos (hd i) (he i))
  have hI : Inn ε N Z b h i0 d e =
      ∑ n ∈ Ioc N (2 * N), (if n ≡ n0 [MOD q] then Λ (n + h i0) else 0) :=
    Finset.sum_congr rfl fun n _ => if_congr (hiff n) rfl rfl
  have hE : Err ε N Z b h i0 W d e = Inn ε N Z b h i0 d e -
      (psiN (2 * N + h i0) - psiN (N + h i0)) / (φ q : ℝ) := by
    rw [Err, ← hq]
  have hφ : (0:ℝ) < φ q := by exact_mod_cast Nat.totient_pos.2 hqpos
  constructor
  · rw [hE, hI, shift_sum]
    have a1 := hM1 (n0 + h i0) hcop
    have a2 := hM2 (n0 + h i0) hcop
    unfold psiN
    rw [abs_le] at a1 a2 ⊢
    constructor
    · have : ((∑ n ∈ Icc 1 (2 * N + h i0), Λ n) - ∑ n ∈ Icc 1 (N + h i0), Λ n) / (φ q : ℝ) =
          (∑ n ∈ Icc 1 (2 * N + h i0), Λ n) / (φ q : ℝ) - (∑ n ∈ Icc 1 (N + h i0), Λ n) / (φ q : ℝ) :=
        sub_div _ _ _
      rw [this]; linarith [a1.1, a1.2, a2.1, a2.2]
    · have : ((∑ n ∈ Icc 1 (2 * N + h i0), Λ n) - ∑ n ∈ Icc 1 (N + h i0), Λ n) / (φ q : ℝ) =
          (∑ n ∈ Icc 1 (2 * N + h i0), Λ n) / (φ q : ℝ) - (∑ n ∈ Icc 1 (N + h i0), Λ n) / (φ q : ℝ) :=
        sub_div _ _ _
      rw [this]; linarith [a1.1, a1.2, a2.1, a2.2]
  · rw [hE]
    have i1 := inner_le N q n0 (h i0) hqpos hh0
    have i0' := inner_nonneg N q n0 (h i0)
    rw [← hI] at i1 i0'
    have p1 : 0 ≤ psiN (2 * N + h i0) - psiN (N + h i0) := sub_nonneg.2 (psiN_mono (by omega))
    have p2 : psiN (2 * N + h i0) - psiN (N + h i0) ≤ 18 * N := by
      have := psiN_le (2 * N + h i0)
      have h0 : 0 ≤ psiN (N + h i0) := Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
      have : ((2 * N + h i0 : ℕ) : ℝ) ≤ 3 * N := by exact_mod_cast (by omega : 2 * N + h i0 ≤ 3 * N)
      linarith
    have hqr : (q:ℝ) ≤ N := by exact_mod_cast hqN
    have hφq : (φ q : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
    have hNr : (1:ℝ) ≤ N := by exact_mod_cast hN
    have hlog : 0 ≤ log (3 * (N:ℝ)) := Real.log_nonneg (by linarith)
    have t1 : (N:ℝ) / q + 1 ≤ 2 * N / φ q := by
      rw [div_add_one (by linarith), div_le_div_iff₀ (by linarith) hφ]
      nlinarith
    have t2 : (psiN (2 * N + h i0) - psiN (N + h i0)) / (φ q : ℝ) ≤ 18 * N / φ q :=
      div_le_div_of_nonneg_right p2 hφ.le
    have t3 : 0 ≤ (psiN (2 * N + h i0) - psiN (N + h i0)) / (φ q : ℝ) := div_nonneg p1 hφ.le
    have t4 : Inn ε N Z b h i0 d e ≤ log (3 * N) * (2 * N / φ q) :=
      i1.trans (mul_le_mul_of_nonneg_left t1 hlog)
    have e1 : (2 * log (3 * N) + 18) * N / (φ q : ℝ) = log (3 * N) * (2 * N / φ q) + 18 * N / φ q := by
      ring
    rw [e1, abs_le]
    have : 0 ≤ log (3 * N) * (2 * N / φ q) := by positivity
    constructor <;> linarith

theorem totient_fin_prod {k : ℕ} (f : Fin k → ℕ) (hf : ∀ i j, i ≠ j → (f i).Coprime (f j)) :
    φ (∏ i, f i) = ∏ i, φ (f i) := by
  have key : ∀ s : Finset (Fin k), φ (∏ i ∈ s, f i) = ∏ i ∈ s, φ (f i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [prod_insert ha, prod_insert ha,
        Nat.totient_mul (Nat.Coprime.prod_right fun i hi => hf a i (fun h => ha (h ▸ hi))), ih]
  exact key univ

theorem totient_q {k : ℕ} (W : ℕ) (d e : Fin k → ℕ)
    (c1 : ∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) (c2 : (∏ i, d i * e i).Coprime W) :
    (φ (W * ∏ i, (d i).lcm (e i)) : ℝ) = φ W * ∏ i, (φ ((d i).lcm (e i)) : ℝ) := by
  have hc : (∏ i, (d i).lcm (e i)).Coprime W :=
    Nat.Coprime.coprime_dvd_left (Finset.prod_dvd_prod_of_dvd _ _ fun i _ => lcm_dvd_de _ _) c2
  rw [Nat.totient_mul hc.symm, totient_fin_prod]
  · push_cast; rfl
  · intro i j hij
    exact Nat.Coprime.coprime_dvd_right (lcm_dvd_de _ _)
      (Nat.Coprime.coprime_dvd_left (lcm_dvd_de _ _) (c1 i j hij))

noncomputable def Gset {k m : ℕ} (F : Fin m → Fin k → ℝ → ℝ) (N Z W : ℕ) (i0 : Fin k) :
    Finset ((Fin k → ℕ) × (Fin k → ℕ)) :=
  (Fintype.piFinset (fun _ : Fin k => Icc 1 N) ×ˢ Fintype.piFinset (fun _ : Fin k => Icc 1 N)).filter
    (fun P => (P.1 i0 = 1 ∧ P.2 i0 = 1 ∧ (∀ i j, i ≠ j → (P.1 i * P.2 i).Coprime (P.1 j * P.2 j)) ∧
      (∏ i, P.1 i * P.2 i).Coprime (W * Z)) ∧ lam F N Z P.1 ≠ 0 ∧ lam F N Z P.2 ≠ 0)

theorem coprime_Z_of {k : ℕ} {W Z : ℕ} (x y : Fin k → ℕ) (hxy : (∏ i, x i * y i).Coprime (W * Z)) :
    (∏ i, x i).Coprime Z := by
  have h1 : (∏ i, x i) ∣ ∏ i, x i * y i := by
    rw [Finset.prod_mul_distrib]; exact dvd_mul_right _ _
  exact Nat.Coprime.coprime_dvd_right (dvd_mul_left Z W) (Nat.Coprime.coprime_dvd_left h1 hxy)

theorem expansion {k m : ℕ} (F : Fin m → Fin k → ℝ → ℝ) (δ : ℝ)
    (hsupp : ∀ j (t : Fin k → ℝ), (∀ l, 0 ≤ t l) → ∏ l, F j l (t l) ≠ 0 → ∑ l, t l ≤ δ)
    (ε : ℝ) (hε : 0 < ε) (N : ℕ) (hN : 2 ≤ N) (Z : ℕ) (hZ : Z = 1 ∨ Z.Prime)
    (h : Fin k → ℕ) (b : ℕ)
    (hh : ∀ i j, i < j → ∀ p : ℕ, p.Prime → (p:ℤ) ∣ (h j : ℤ) - (h i : ℤ) → (p:ℝ) ≤ ε * log (N:ℝ))
    (hb : ∀ p : ℕ, p.Prime → (p:ℝ) ≤ ε * log (N:ℝ) → p ≠ Z → ∀ i, ¬ p ∣ b + h i)
    (W : ℕ) (hW : W = ∏ p ∈ (range (⌊ε * log N⌋₊ + 1)).filter (fun p => p.Prime ∧ p ≠ Z), p)
    (i0 : Fin k) (C0 : ℝ) (hC0 : ∀ d, |lam F N Z d| ≤ C0) :
    (psiN (2 * N + h i0) - psiN (N + h i0)) / φ W *
      (∑ d ∈ Fintype.piFinset fun _ => Icc 1 N, ∑ e ∈ Fintype.piFinset fun _ => Icc 1 N,
      if d i0 = 1 ∧ e i0 = 1 ∧ (∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) ∧
        (∏ i, d i * e i).Coprime (W * Z) then
      (∏ i, (μ (d i) : ℝ)) * (∑ j, ∏ l, F j l (log (d l) / log N)) * ((∏ i, (μ (e i) : ℝ)) *
      ∑ j, ∏ l, F j l (log (e l) / log N)) / ∏ i, (φ ((d i).lcm (e i)) : ℝ) else 0) -
      C0 ^ 2 * ∑ P ∈ Gset F N Z W i0, |Err ε N Z b h i0 W P.1 P.2| ≤
    ∑ d ∈ Fintype.piFinset (fun _ : Fin k => Icc 1 N), ∑ e ∈ Fintype.piFinset (fun _ : Fin k => Icc 1 N),
      (if d i0 = 1 ∧ e i0 = 1 then lam F N Z d * lam F N Z e * Inn ε N Z b h i0 d e else 0) := by
  set K := Fintype.piFinset (fun _ : Fin k => Icc 1 N) with hK
  set L := lam F N Z with hLdef
  set ψd := psiN (2 * N + h i0) - psiN (N + h i0) with hψd
  have hLge : 0 ≤ ε * log (N:ℝ) :=
    mul_nonneg hε.le (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N)))
  have hP := fun p => mem_P_iff hLge Z p
  have hPp : ∀ p ∈ (range (⌊ε * log N⌋₊ + 1)).filter (fun p => p.Prime ∧ p ≠ Z), p.Prime :=
    fun p hp => ((hP p).1 hp).1
  have hWpos : 0 < W := hW ▸ Finset.prod_pos fun p hp => (hPp p hp).pos
  have hφW : (0:ℝ) < φ W := by exact_mod_cast Nat.totient_pos.2 hWpos
  -- termwise identity
  have hterm : ∀ d ∈ K, ∀ e ∈ K,
      (if d i0 = 1 ∧ e i0 = 1 then L d * L e * Inn ε N Z b h i0 d e else 0) =
      ψd / φ W * (if d i0 = 1 ∧ e i0 = 1 ∧ (∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) ∧
        (∏ i, d i * e i).Coprime (W * Z) then
        (∏ i, (μ (d i) : ℝ)) * (∑ j, ∏ l, F j l (log (d l) / log N)) * ((∏ i, (μ (e i) : ℝ)) *
        ∑ j, ∏ l, F j l (log (e l) / log N)) / ∏ i, (φ ((d i).lcm (e i)) : ℝ) else 0) +
      (if (d i0 = 1 ∧ e i0 = 1 ∧ (∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) ∧
        (∏ i, d i * e i).Coprime (W * Z)) ∧ L d ≠ 0 ∧ L e ≠ 0 then
        L d * L e * Err ε N Z b h i0 W d e else 0) := by
    intro d _ e _
    by_cases hG : d i0 = 1 ∧ e i0 = 1 ∧ (∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) ∧
        (∏ i, d i * e i).Coprime (W * Z)
    · have hdZ := coprime_Z_of d e hG.2.2.2
      have heZ : (∏ i, e i).Coprime Z := coprime_Z_of e d (by
        have : (∏ i, e i * d i) = ∏ i, d i * e i := Finset.prod_congr rfl fun i _ => mul_comm _ _
        rw [this]; exact hG.2.2.2)
      have hS : (∏ i, (μ (d i) : ℝ)) * (∑ j, ∏ l, F j l (log (d l) / log N)) * ((∏ i, (μ (e i) : ℝ)) *
          ∑ j, ∏ l, F j l (log (e l) / log N)) = L d * L e := by
        simp only [hLdef, lam, if_pos hdZ, if_pos heZ]
      rw [if_pos ⟨hG.1, hG.2.1⟩, if_pos hG, hS]
      have hq := totient_q W d e hG.2.2.1 (Nat.Coprime.coprime_dvd_right (dvd_mul_right W Z) hG.2.2.2)
      by_cases hl : L d ≠ 0 ∧ L e ≠ 0
      · rw [if_pos ⟨hG, hl⟩]
        have hE : Inn ε N Z b h i0 d e = ψd / (φ (W * ∏ i, (d i).lcm (e i)) : ℝ) +
            Err ε N Z b h i0 W d e := by rw [Err]; ring
        rw [hE, hq]
        have hpos : (0:ℝ) < ∏ i, (φ ((d i).lcm (e i)) : ℝ) := by
          refine Finset.prod_pos fun i _ => ?_
          have h1 := (lam_support F δ hsupp N Z hN d hl.1).1 i
          have h2 := (lam_support F δ hsupp N Z hN e hl.2).1 i
          exact_mod_cast Nat.totient_pos.2 (Nat.lcm_pos h1 h2)
        field_simp
      · rw [if_neg (fun H => hl H.2)]
        rcases not_and_or.1 hl with h1 | h1 <;> (push Not at h1; simp [h1])
    · have hn2 : ¬ ((d i0 = 1 ∧ e i0 = 1 ∧ (∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) ∧
          (∏ i, d i * e i).Coprime (W * Z)) ∧ L d ≠ 0 ∧ L e ≠ 0) := fun H => hG H.1
      rw [if_neg hG, if_neg hn2, mul_zero, zero_add]
      by_cases hi : d i0 = 1 ∧ e i0 = 1
      · rw [if_pos hi]
        by_cases hl : L d ≠ 0 ∧ L e ≠ 0
        · have hdZ := lam_coprime F N Z d hl.1
          have heZ := lam_coprime F N Z e hl.2
          have hc : ¬ ((∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) ∧
              (∏ i, d i * e i).Coprime (W * Z)) := fun H => hG ⟨hi.1, hi.2, H⟩
          have h0 : Inn ε N Z b h i0 d e = 0 := Finset.sum_eq_zero fun n _ =>
            if_neg (fun hn => bad_case hZ hh hb hP hW hdZ heZ hc hn.1 hn.2.1 hn.2.2)
          rw [h0, mul_zero]
        · rcases not_and_or.1 hl with h1 | h1 <;> (push Not at h1; simp [h1])
      · rw [if_neg hi]
  rw [Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun e he => hterm d hd e he]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  -- error part
  have herr : -(C0 ^ 2 * ∑ P ∈ Gset F N Z W i0, |Err ε N Z b h i0 W P.1 P.2|) ≤
      ∑ d ∈ K, ∑ e ∈ K, (if (d i0 = 1 ∧ e i0 = 1 ∧ (∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) ∧
        (∏ i, d i * e i).Coprime (W * Z)) ∧ L d ≠ 0 ∧ L e ≠ 0 then
        L d * L e * Err ε N Z b h i0 W d e else 0) := by
    rw [← Finset.sum_product' (f := fun d e => (if (d i0 = 1 ∧ e i0 = 1 ∧
        (∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) ∧
        (∏ i, d i * e i).Coprime (W * Z)) ∧ L d ≠ 0 ∧ L e ≠ 0 then
        L d * L e * Err ε N Z b h i0 W d e else 0)), ← Finset.sum_filter, Finset.mul_sum,
        ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun P _ => ?_
    have h1 : |L P.1 * L P.2 * Err ε N Z b h i0 W P.1 P.2| ≤ C0 ^ 2 * |Err ε N Z b h i0 W P.1 P.2| := by
      rw [abs_mul, abs_mul, sq]
      have := hC0 P.1; have := hC0 P.2
      have : 0 ≤ C0 := (abs_nonneg _).trans (hC0 P.1)
      gcongr
    exact (neg_le_neg h1).trans (neg_abs_le _)
  linarith

theorem fib_sum_le {k : ℕ} (G : Finset ((Fin k → ℕ) × (Fin k → ℕ))) (N : ℕ)
    (hG : ∀ P ∈ G, 1 ≤ ∏ i, (P.1 i).lcm (P.2 i) ∧ ∏ i, (P.1 i).lcm (P.2 i) ≤ N) :
    ∑ P ∈ G, (#{P' ∈ G | ∏ i, (P'.1 i).lcm (P'.2 i) = ∏ i, (P.1 i).lcm (P.2 i)} : ℝ) /
      (φ (∏ i, (P.1 i).lcm (P.2 i)) : ℝ) ≤ (1 + log N) ^ (2 ^ (4 * k + 1)) := by
  set r : (Fin k → ℕ) × (Fin k → ℕ) → ℕ := fun P => ∏ i, (P.1 i).lcm (P.2 i) with hr
  have hfib : ∀ x, x ≠ 0 → (#{P' ∈ G | r P' = x} : ℝ) ≤ ((x.divisors.card : ℝ)) ^ (2 * k) := by
    intro x hx
    exact_mod_cast fiber_card_le G x hx
  have h1 : ∑ P ∈ G, (#{P' ∈ G | r P' = r P} : ℝ) / (φ (r P) : ℝ) ≤
      ∑ P ∈ G, ((r P).divisors.card : ℝ) ^ (2 * k) / (φ (r P) : ℝ) := by
    refine Finset.sum_le_sum fun P hP => ?_
    exact div_le_div_of_nonneg_right (hfib (r P) (by have := (hG P hP).1; simp only [hr]; omega))
      (Nat.cast_nonneg _)
  refine h1.trans ?_
  rw [Finset.sum_comp (fun x => ((x.divisors.card : ℝ)) ^ (2 * k) / (φ x : ℝ)) r]
  have h2 : ∑ x ∈ G.image r, #{P ∈ G | r P = x} • (((x.divisors.card : ℝ)) ^ (2 * k) / (φ x : ℝ)) ≤
      ∑ x ∈ G.image r, ((x.divisors.card : ℝ)) ^ (4 * k) / (φ x : ℝ) := by
    refine Finset.sum_le_sum fun x hx => ?_
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hx
    rw [nsmul_eq_mul, show 4 * k = 2 * k + 2 * k by ring, pow_add, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (hfib (r P) (by have := (hG P hP).1; simp only [hr]; omega))
      (by positivity)
  refine h2.trans ?_
  have h3 : ∑ x ∈ G.image r, ((x.divisors.card : ℝ)) ^ (4 * k) / (φ x : ℝ) ≤
      ∑ x ∈ Icc 1 N, ((x.divisors.card : ℝ)) ^ (4 * k) / (φ x : ℝ) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro x hx
      obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_Icc.2 (hG P hP)
    · intro x _ _; positivity
  exact h3.trans (sum_tau_pow_div_totient_le (4 * k) N)

theorem err_sum_bound {k : ℕ} (G : Finset ((Fin k → ℕ) × (Fin k → ℕ)))
    (D : (Fin k → ℕ) × (Fin k → ℕ) → ℝ) (W N : ℕ) (hW : 0 < W) (Qset : Finset ℕ)
    (M1 M2 : ℕ → ℝ) (c B s : ℝ) (hs : 0 < s) (hc : 0 ≤ c)
    (hG : ∀ P ∈ G, 1 ≤ ∏ i, (P.1 i).lcm (P.2 i) ∧ ∏ i, (P.1 i).lcm (P.2 i) ≤ N ∧
      W * ∏ i, (P.1 i).lcm (P.2 i) ∈ Qset ∧ (∏ i, (P.1 i).lcm (P.2 i)).Coprime W)
    (hD1 : ∀ P ∈ G, D P ≤ M1 (W * ∏ i, (P.1 i).lcm (P.2 i)) + M2 (W * ∏ i, (P.1 i).lcm (P.2 i)))
    (hD2 : ∀ P ∈ G, D P ≤ c * N / (φ (W * ∏ i, (P.1 i).lcm (P.2 i)) : ℝ))
    (hM0 : ∀ q ∈ Qset, 0 ≤ M1 q ∧ 0 ≤ M2 q)
    (hB1 : ∑ q ∈ Qset, M1 q ≤ B) (hB2 : ∑ q ∈ Qset, M2 q ≤ B) :
    ∑ P ∈ G, D P ≤ s * (2 * B) + (1 / s) * (c * N / φ W * (1 + log N) ^ (2 ^ (4 * k + 1))) := by
  set r : (Fin k → ℕ) × (Fin k → ℕ) → ℕ := fun P => ∏ i, (P.1 i).lcm (P.2 i) with hr
  have hφW : (0:ℝ) < φ W := by exact_mod_cast Nat.totient_pos.2 hW
  have hag := agg G r D (fun x => M1 (W * x) + M2 (W * x)) (fun x => c * N / (φ (W * x) : ℝ)) s hs
    hD1 hD2 (fun P hP => add_nonneg (hM0 _ (hG P hP).2.2.1).1 (hM0 _ (hG P hP).2.2.1).2)
    (fun P _ => by positivity)
  refine hag.trans ?_
  have hi : ∑ x ∈ G.image r, (M1 (W * x) + M2 (W * x)) ≤ 2 * B := by
    have hinj : Set.InjOn (fun x => W * x) (G.image r : Set ℕ) :=
      fun x _ y _ hxy => Nat.eq_of_mul_eq_mul_left hW hxy
    rw [← Finset.sum_image (f := fun q => M1 q + M2 q) hinj]
    have hsub : (G.image r).image (fun x => W * x) ⊆ Qset := by
      intro q hq
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hq
      obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hx
      exact (hG P hP).2.2.1
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub
      fun q hq _ => add_nonneg (hM0 q hq).1 (hM0 q hq).2).trans ?_
    rw [Finset.sum_add_distrib]; linarith
  have hii : ∑ P ∈ G, (#{P' ∈ G | r P' = r P} : ℝ) * (c * N / (φ (W * r P) : ℝ)) ≤
      c * N / φ W * (1 + log N) ^ (2 ^ (4 * k + 1)) := by
    have he : ∀ P ∈ G, (#{P' ∈ G | r P' = r P} : ℝ) * (c * N / (φ (W * r P) : ℝ)) =
        c * N / φ W * ((#{P' ∈ G | r P' = r P} : ℝ) / (φ (r P) : ℝ)) := by
      intro P hP
      rw [Nat.totient_mul (hG P hP).2.2.2.symm]
      push_cast
      have : (0:ℝ) < φ (r P) := by exact_mod_cast Nat.totient_pos.2 (hG P hP).1
      simp only [hr] at this ⊢
      field_simp
    rw [Finset.sum_congr rfl he, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (fib_sum_le G N fun P hP => ⟨(hG P hP).1, (hG P hP).2.1⟩)
      (by positivity)
  have : 0 ≤ 1 / s := by positivity
  nlinarith


theorem wf_W_pos_le (ε : ℝ) (N Z W : ℕ)
    (hW : W = ∏ p ∈ (range (⌊ε * log N⌋₊ + 1)).filter (fun p => p.Prime ∧ p ≠ Z), p) :
    0 < W ∧ W ≤ primorial ⌊ε * log N⌋₊ := by
  subst hW
  refine ⟨Finset.prod_pos fun p hp => (Finset.mem_filter.1 hp).2.1.pos, ?_⟩
  unfold primorial
  apply Finset.prod_le_prod_of_subset_of_one_le'
  · intro p hp
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, hp.2.1⟩
  · intro p hp _
    exact (Finset.mem_filter.1 hp).2.one_lt.le

/-- eventually (log x)^2 <= eps * x -/
theorem wf_ev (ε : ℝ) (hε0 : 0 < ε) : ∀ᶠ x : ℝ in atTop, log x ^ 2 ≤ ε * x := by
  have := (Real.isLittleO_pow_log_id_atTop (n := 2)).bound hε0
  filter_upwards [this, eventually_ge_atTop 0] with x hx hx0
  simp only [id, Real.norm_eq_abs, abs_of_nonneg hx0] at hx
  calc log x ^ 2 ≤ |log x ^ 2| := le_abs_self _
    _ ≤ ε * x := hx

theorem wf_log4 : log (4:ℝ) < 1.39 := by
  have h : log (4:ℝ) = 2 * log 2 := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  rw [h]
  have := Real.log_two_lt_d9
  linarith

theorem W_facts (ε : ℝ) (hε0 : 0 < ε) (hε : ε < 1 / 5) : ∃ N1 : ℕ, ∀ N : ℕ, N1 ≤ N → ∀ Z W : ℕ,
    W = ∏ p ∈ (range (⌊ε * log N⌋₊ + 1)).filter (fun p => p.Prime ∧ p ≠ Z), p →
    Squarefree W ∧ (W:ℝ) < (N:ℝ) ^ (2 * ε) ∧
    (∀ p ∈ W.primeFactors, (p:ℝ) < (N:ℝ) ^ ((2 * ε) / log (log N))) ∧
    (W:ℝ) ≤ (N:ℝ) ^ ((7:ℝ) / 25) := by
  have hT : Tendsto (fun N : ℕ => log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev := (hT.eventually ((wf_ev ε hε0).and (eventually_gt_atTop 1))).and
    (eventually_ge_atTop 2)
  obtain ⟨N1, hN1⟩ := eventually_atTop.1 hev
  refine ⟨N1, fun N hN Z W hW => ?_⟩
  obtain ⟨⟨hsq, hL1⟩, hN2⟩ := hN1 N hN
  set L := log (N:ℝ) with hLdef
  have hNr : (1:ℝ) < N := by exact_mod_cast hN2
  have hNpos : (0:ℝ) < N := by linarith
  have hLpos : 0 < L := by linarith
  have hlogL : 0 < log L := Real.log_pos hL1
  obtain ⟨hWpos, hWle⟩ := wf_W_pos_le ε N Z W hW
  set M := ⌊ε * L⌋₊ with hM
  have hεL : 0 ≤ ε * L := by positivity
  have hMle : (M:ℝ) ≤ ε * L := Nat.floor_le hεL
  -- W <= N^(eps * log 4)
  have hW4 : (W:ℝ) ≤ (N:ℝ) ^ (ε * log 4) := by
    have h1 : (W:ℝ) ≤ (4:ℝ) ^ (M:ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast hWle.trans (primorial_le_four_pow M)
    have h2 : (4:ℝ) ^ (M:ℝ) ≤ (4:ℝ) ^ (ε * L) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hMle
    have h3 : (4:ℝ) ^ (ε * L) = (N:ℝ) ^ (ε * log 4) := by
      rw [Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos hNpos]
      congr 1
      ring
    linarith
  have hl4 := wf_log4
  have hl4pos : 0 < log (4:ℝ) := Real.log_pos (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hW]
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro a ha b hb hab
      exact Nat.coprime_iff_isRelPrime.mp <| (Nat.coprime_primes (Finset.mem_filter.1 ha).2.1
        (Finset.mem_filter.1 hb).2.1).2 hab
    · intro p hp
      exact (Finset.mem_filter.1 hp).2.1.squarefree
  · refine lt_of_le_of_lt hW4 ?_
    apply Real.rpow_lt_rpow_of_exponent_lt hNr
    nlinarith
  · intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpd : p ∣ W := Nat.dvd_of_mem_primeFactors hp
    have hpM : p ≤ M := by
      rw [hW] at hpd
      obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hpp.prime _).1 hpd
      have hqm := Finset.mem_filter.1 hq
      have : p = q := (Nat.prime_dvd_prime_iff_eq hpp hqm.2.1).1 hpq
      subst this
      exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hqm.1)
    have hpr : (p:ℝ) ≤ ε * L := le_trans (by exact_mod_cast hpM) hMle
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hpp.two_le
    have hppos : (0:ℝ) < p := by linarith
    -- log p < log L
    have hlp : log (p:ℝ) < log L := by
      apply Real.log_lt_log hppos
      nlinarith
    -- log L <= 2 eps L / log L
    have hkey : log L ≤ L * (2 * ε / log L) := by
      rw [mul_div_assoc', le_div_iff₀ hlogL]
      nlinarith
    rw [Real.rpow_def_of_pos hNpos, ← hLdef]
    rw [← Real.log_lt_iff_lt_exp hppos]
    linarith
  · refine hW4.trans ?_
    apply Real.rpow_le_rpow_of_exponent_le hNr.le
    nlinarith


lemma as_log_pow (k : ℕ) (c : ℝ) (hc : 0 < c) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → (log N) ^ k ≤ c * (N : ℝ) ^ (1 / 50 : ℝ) := by
  have h := (isLittleO_log_rpow_rpow_atTop (k : ℝ) (by norm_num : (0 : ℝ) < 1 / 50)).bound hc
  obtain ⟨x0, hx0⟩ := eventually_atTop.mp (h.and (eventually_ge_atTop 1))
  refine ⟨⌈x0⌉₊, fun N hN => ?_⟩
  have hx : x0 ≤ N := (Nat.le_ceil x0).trans (by exact_mod_cast hN)
  obtain ⟨h1, h2⟩ := hx0 N hx
  rw [Real.rpow_natCast, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at h1
  exact (le_abs_self _).trans h1

lemma as_log_ge (L : ℝ) : ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → L ≤ log N ∧ (3:ℝ) ≤ N := by
  refine ⟨max 3 ⌈exp L⌉₊, fun N hN => ?_⟩
  have h3 : (3:ℝ) ≤ N := by exact_mod_cast (le_max_left _ _).trans hN
  have he : exp L ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hN)
  refine ⟨?_, h3⟩
  calc L = log (exp L) := (log_exp L).symm
    _ ≤ log N := log_le_log (exp_pos L) he

lemma as_rhs (N W P l : ℝ) (k : ℕ) (hk : 1 ≤ k) (hN : 0 ≤ N) (hW : 0 < W) (hP : 0 < P)
    (hPW : P ≤ W) (hl : 0 < l) : N / P / l ^ k ≤ N / W * (W / (P * l)) ^ k := by
  have h1 : 1 ≤ W / P := (one_le_div hP).mpr hPW
  have h2 : W / P ≤ (W / P) ^ k := le_self_pow₀ h1 (by omega)
  have e : N / W * (W / (P * l)) ^ k = N / W * (W / P) ^ k / l ^ k := by
    rw [← div_div, div_pow]; ring
  rw [e]
  apply div_le_div_of_nonneg_right _ (pow_nonneg hl.le k)
  calc N / P = N / W * (W / P) := by field_simp
    _ ≤ N / W * (W / P) ^ k := mul_le_mul_of_nonneg_left h2 (div_nonneg hN hW.le)

lemma as_T2 (N P l L3 C K' Cl : ℝ) (c k : ℕ) (hN : 0 ≤ N) (hP : 0 < P) (hl : 18 ≤ l)
    (hL3 : L3 ≤ 2 * l) (hC : (c:ℝ) + 2 * k + 3 ≤ C) (hK' : 0 ≤ K') :
    Cl ^ 2 * (l ^ (c + k + 2) * (2 * (K' * N / (P * l ^ C))) +
        (1 / l ^ (c + k + 2)) * ((2 * L3 + 18) * N / P * (1 + l) ^ c)) ≤
      Cl ^ 2 * (2 * K' + 5 * 2 ^ c) * (N / P) / l ^ (k + 1) := by
  have hl0 : 0 < l := by linarith
  have hl1 : 1 ≤ l := by linarith
  have hX : 0 ≤ N / P := div_nonneg hN hP.le
  have hlC0 : 0 < l ^ C := Real.rpow_pos_of_pos hl0 C
  have hs0 : 0 < l ^ (c + k + 2) := pow_pos hl0 _
  have hk0 : 0 < l ^ (k + 1) := pow_pos hl0 _
  have hlC : l ^ (c + k + 2) * l ^ (k + 1) ≤ l ^ C := by
    rw [← pow_add, ← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hl1
    push_cast; linarith
  have hA : l ^ (c + k + 2) * (2 * (K' * N / (P * l ^ C))) ≤
      2 * K' * (N / P) / l ^ (k + 1) := by
    have e : l ^ (c + k + 2) * (2 * (K' * N / (P * l ^ C))) =
        (2 * K' * (N / P)) * (l ^ (c + k + 2) / l ^ C) := by
      field_simp
    rw [e, div_eq_mul_one_div (2 * K' * (N / P))]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [div_le_div_iff₀ hlC0 hk0]; linarith
  have hB : (1 / l ^ (c + k + 2)) * ((2 * L3 + 18) * N / P * (1 + l) ^ c) ≤
      5 * 2 ^ c * (N / P) / l ^ (k + 1) := by
    have h1 : 2 * L3 + 18 ≤ 5 * l := by linarith
    have h2 : (1 + l) ^ c ≤ (2 * l) ^ c := pow_le_pow_left₀ (by linarith) (by linarith) c
    have hnum : (2 * L3 + 18) * N / P * (1 + l) ^ c ≤ 5 * 2 ^ c * (N / P) * l ^ (c + 1) := by
      calc (2 * L3 + 18) * N / P * (1 + l) ^ c = (2 * L3 + 18) * (N / P) * (1 + l) ^ c := by
            ring
        _ ≤ (5 * l) * (N / P) * (2 * l) ^ c := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right h1 hX) h2 (by positivity) (by positivity)
        _ = 5 * 2 ^ c * (N / P) * l ^ (c + 1) := by rw [mul_pow, pow_succ]; ring
    have es : l ^ (c + k + 2) = l ^ (c + 1) * l ^ (k + 1) := by
      rw [← pow_add]; congr 1; ring
    calc (1 / l ^ (c + k + 2)) * ((2 * L3 + 18) * N / P * (1 + l) ^ c)
        ≤ (1 / l ^ (c + k + 2)) * (5 * 2 ^ c * (N / P) * l ^ (c + 1)) :=
          mul_le_mul_of_nonneg_left hnum (by positivity)
      _ = 5 * 2 ^ c * (N / P) / l ^ (k + 1) := by
          rw [es]; field_simp
  calc _ ≤ Cl ^ 2 * (2 * K' * (N / P) / l ^ (k + 1) + 5 * 2 ^ c * (N / P) / l ^ (k + 1)) :=
        mul_le_mul_of_nonneg_left (add_le_add hA hB) (sq_nonneg _)
    _ = _ := by ring

lemma as_T1 (N Cl δ η : ℝ) (k : ℕ) (hN : 3 ≤ N) (hδ0 : 0 < δ) (hδ : δ < 1 / 20)
    (hcond : 8 * Cl ^ 2 * (2 ^ k) ^ 2 * log N ^ (k + 1) ≤ η / 2 * N ^ (1 / 50 : ℝ)) :
    (Cl * (N ^ δ) ^ 2 * 2 ^ k) ^ 2 * (2 * √(3 * N) * log (3 * N)) ≤
      η / 2 * (N ^ (18 / 25 : ℝ) / log N ^ k) := by
  have hN0 : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  have hl0 : 0 < log N := Real.log_pos (by linarith)
  have hl3 : log 3 ≤ log N := log_le_log (by norm_num) hN
  have hs3 : √3 ≤ 2 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  have hpow : ((N ^ δ) ^ 2) ^ 2 = N ^ (4 * δ) := by
    rw [← pow_mul, ← Real.rpow_natCast (N ^ δ), ← Real.rpow_mul hN0.le]
    norm_num; ring_nf
  have hpow2 : N ^ (4 * δ) ≤ N ^ (1 / 5 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hsplit : N ^ (18 / 25 : ℝ) = N ^ (7 / 10 : ℝ) * N ^ (1 / 50 : ℝ) := by
    rw [← Real.rpow_add hN0]; norm_num
  have h710 : N ^ (1 / 5 : ℝ) * N ^ (1 / 2 : ℝ) = N ^ (7 / 10 : ℝ) := by
    rw [← Real.rpow_add hN0]; norm_num
  have hP710 : 0 < N ^ (7 / 10 : ℝ) := Real.rpow_pos_of_pos hN0 _
  calc (Cl * (N ^ δ) ^ 2 * 2 ^ k) ^ 2 * (2 * √(3 * N) * log (3 * N))
      = Cl ^ 2 * N ^ (4 * δ) * (2 ^ k) ^ 2 * (2 * (√3 * N ^ (1 / 2 : ℝ)) * (log 3 + log N)) := by
        rw [Real.sqrt_mul (by norm_num), Real.log_mul (by norm_num) hN0.ne', ← hpow,
          Real.sqrt_eq_rpow N]; ring
    _ ≤ Cl ^ 2 * N ^ (1 / 5 : ℝ) * (2 ^ k) ^ 2 * (2 * (2 * N ^ (1 / 2 : ℝ)) * (2 * log N)) := by
        have : 0 ≤ log 3 + log N := by linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 3)]
        gcongr
        linarith
    _ = (8 * Cl ^ 2 * (2 ^ k) ^ 2 * log N) * N ^ (7 / 10 : ℝ) := by rw [← h710]; ring
    _ ≤ η / 2 * (N ^ (18 / 25 : ℝ) / log N ^ k) := by
        rw [hsplit, mul_div_assoc', le_div_iff₀ (pow_pos hl0 k)]
        calc 8 * Cl ^ 2 * (2 ^ k) ^ 2 * log N * N ^ (7 / 10 : ℝ) * log N ^ k
            = (8 * Cl ^ 2 * (2 ^ k) ^ 2 * log N ^ (k + 1)) * N ^ (7 / 10 : ℝ) := by ring
          _ ≤ (η / 2 * N ^ (1 / 50 : ℝ)) * N ^ (7 / 10 : ℝ) :=
            mul_le_mul_of_nonneg_right hcond hP710.le
          _ = _ := by ring

theorem final_asymp (k : ℕ) (hk : 1 ≤ k) (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ < 1 / 20) (Cl : ℝ)
    (hCl : 0 ≤ Cl) (C : ℝ) (hC : (2:ℝ) ^ (4 * k + 1) + 2 * k + 3 ≤ C) (K' : ℝ) (hK' : 0 ≤ K')
    (η : ℝ) (hη : 0 < η) :
    ∃ N1 : ℕ, ∀ N : ℕ, N1 ≤ N → ∀ W : ℕ, 0 < W → (W:ℝ) ≤ (N:ℝ) ^ ((7:ℝ) / 25) →
      (Cl * ((N:ℝ) ^ δ) ^ 2 * 2 ^ k) ^ 2 * (2 * √(3 * (N:ℝ)) * log (3 * (N:ℝ))) +
      Cl ^ 2 * (log N ^ (2 ^ (4 * k + 1) + k + 2) * (2 * (K' * N / (φ W * log N ^ C))) +
        (1 / log N ^ (2 ^ (4 * k + 1) + k + 2)) *
          ((2 * log (3 * N) + 18) * N / φ W * (1 + log N) ^ (2 ^ (4 * k + 1)))) ≤
      η * (N / W * (W / (φ W * log N)) ^ k) := by
  set c : ℕ := 2 ^ (4 * k + 1) with hc
  have hC' : (c:ℝ) + 2 * k + 3 ≤ C := by rw [hc]; push_cast; exact hC
  set A : ℝ := Cl ^ 2 * (2 * K' + 5 * 2 ^ c) with hAdef
  have hA0 : 0 ≤ A := by positivity
  set B : ℝ := 8 * Cl ^ 2 * (2 ^ k) ^ 2 with hBdef
  have hB0 : 0 ≤ B := by positivity
  obtain ⟨N0, hN0⟩ := as_log_pow (k + 1) (η / 2 / (B + 1)) (by positivity)
  obtain ⟨N2, hN2⟩ := as_log_ge (max 18 (2 * A / η))
  refine ⟨max N0 N2, fun N hN W hW hWN => ?_⟩
  obtain ⟨hL, h3⟩ := hN2 N (le_of_max_le_right hN)
  have hlog := hN0 N (le_of_max_le_left hN)
  have hN0' : (0:ℝ) < N := by linarith
  have hl18 : 18 ≤ log (N:ℝ) := (le_max_left _ _).trans hL
  have hlA : 2 * A / η ≤ log (N:ℝ) := (le_max_right _ _).trans hL
  have hl0 : 0 < log (N:ℝ) := by linarith
  have hP : (0:ℝ) < (φ W : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hW
  have hPW : (φ W : ℝ) ≤ W := by exact_mod_cast Nat.totient_le W
  have hW0 : (0:ℝ) < W := by exact_mod_cast hW
  -- N / phi W >= N^(18/25)
  have hX : (N:ℝ) ^ (18 / 25 : ℝ) ≤ N / φ W := by
    have e : (N:ℝ) ^ (18 / 25 : ℝ) = N / (N:ℝ) ^ ((7:ℝ) / 25) := by
      rw [← Real.rpow_one_sub' hN0'.le (by norm_num)]
      norm_num
    rw [e]
    calc (N:ℝ) / (N:ℝ) ^ ((7:ℝ) / 25) ≤ N / W :=
          div_le_div_of_nonneg_left hN0'.le hW0 hWN
      _ ≤ N / φ W := div_le_div_of_nonneg_left hN0'.le hP hPW
  -- log(3N) <= 2 log N
  have hL3 : log (3 * (N:ℝ)) ≤ 2 * log N := by
    rw [Real.log_mul (by norm_num) hN0'.ne']
    linarith [log_le_log (by norm_num : (0:ℝ) < 3) h3]
  -- the condition for T1
  have hcond : B * log (N:ℝ) ^ (k + 1) ≤ η / 2 * (N:ℝ) ^ (1 / 50 : ℝ) := by
    have hp : 0 ≤ log (N:ℝ) ^ (k + 1) := by positivity
    calc B * log (N:ℝ) ^ (k + 1) ≤ (B + 1) * log (N:ℝ) ^ (k + 1) := by nlinarith
      _ ≤ (B + 1) * (η / 2 / (B + 1) * (N:ℝ) ^ (1 / 50 : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog (by linarith)
      _ = η / 2 * (N:ℝ) ^ (1 / 50 : ℝ) := by field_simp
  have hT1 := as_T1 (N:ℝ) Cl δ η k h3 hδ0 hδ hcond
  have hT2 := as_T2 (N:ℝ) (φ W : ℝ) (log N) (log (3 * N)) C K' Cl c k hN0'.le hP hl18 hL3 hC' hK'
  have hrhs := as_rhs (N:ℝ) W (φ W : ℝ) (log N) k hk hN0'.le hW0 hP hPW hl0
  set X : ℝ := (N:ℝ) / φ W with hXdef
  have hX0 : 0 ≤ X := by positivity
  have hT1' : (Cl * ((N:ℝ) ^ δ) ^ 2 * 2 ^ k) ^ 2 * (2 * √(3 * (N:ℝ)) * log (3 * (N:ℝ))) ≤
      η / 2 * (X / log N ^ k) := by
    refine hT1.trans ?_
    gcongr
  have hT2' : A * X / log (N:ℝ) ^ (k + 1) ≤ η / 2 * (X / log N ^ k) := by
    have hAl : A ≤ η / 2 * log (N:ℝ) := by
      rw [div_le_iff₀ hη] at hlA; linarith
    rw [pow_succ, div_le_iff₀ (by positivity)]
    calc A * X ≤ (η / 2 * log (N:ℝ)) * X := mul_le_mul_of_nonneg_right hAl hX0
      _ = η / 2 * (X / log N ^ k) * (log N ^ k * log N) := by
        field_simp
  calc _ ≤ η / 2 * (X / log N ^ k) + η / 2 * (X / log N ^ k) :=
        add_le_add hT1' (hT2.trans hT2')
    _ = η * (X / log N ^ k) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hrhs hη.le


theorem W_coprime_Z (ε : ℝ) (N Z W : ℕ) (hZ : Z = 1 ∨ Z.Prime)
    (hW : W = ∏ p ∈ (range (⌊ε * log N⌋₊ + 1)).filter (fun p => p.Prime ∧ p ≠ Z), p) :
    W.Coprime Z := by
  subst hW
  refine Nat.Coprime.prod_left fun p hp => ?_
  rw [Finset.mem_filter] at hp
  rcases hZ with rfl | hZp
  · exact Nat.coprime_one_right _
  · exact (Nat.coprime_primes hp.2.1 hZp).2 hp.2.2

theorem gset_facts {k m : ℕ} (F : Fin m → Fin k → ℝ → ℝ) (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ < 1 / 20)
    (hsupp : ∀ j (t : Fin k → ℝ), (∀ l, 0 ≤ t l) → ∏ l, F j l (t l) ≠ 0 → ∑ l, t l ≤ δ)
    (ε : ℝ) (N : ℕ) (hN : 2 ≤ N) (Z : ℕ) (hZ : Z = 1 ∨ Z.Prime) (W : ℕ)
    (hW : W = ∏ p ∈ (range (⌊ε * log N⌋₊ + 1)).filter (fun p => p.Prime ∧ p ≠ Z), p)
    (hWpos : 0 < W) (hW725 : (W:ℝ) ≤ (N:ℝ) ^ ((7:ℝ) / 25)) (i0 : Fin k)
    (P : (Fin k → ℕ) × (Fin k → ℕ)) (hP : P ∈ Gset F N Z W i0) :
    (1 ≤ ∏ i, (P.1 i).lcm (P.2 i) ∧ ∏ i, (P.1 i).lcm (P.2 i) ≤ N ∧
      W * ∏ i, (P.1 i).lcm (P.2 i) ∈ (range ⌈(N:ℝ) ^ ((1:ℝ) / 2 - δ)⌉₊).filter
        (fun q => 0 < q ∧ W ∣ q ∧ q.Coprime Z) ∧
      (∏ i, (P.1 i).lcm (P.2 i)).Coprime W) ∧ W * ∏ i, (P.1 i).lcm (P.2 i) ≤ N := by
  unfold Gset at hP
  rw [Finset.mem_filter] at hP
  obtain ⟨-, ⟨hd0, he0, c1, c2⟩, hld, hle⟩ := hP
  obtain ⟨hd1, hdp⟩ := lam_support F δ hsupp N Z hN P.1 hld
  obtain ⟨he1, hep⟩ := lam_support F δ hsupp N Z hN P.2 hle
  set R := ∏ i, (P.1 i).lcm (P.2 i) with hR
  have hR1 : 1 ≤ R := Finset.prod_pos fun i _ => Nat.lcm_pos (hd1 i) (he1 i)
  have hRdvd : R ∣ ∏ i, P.1 i * P.2 i := Finset.prod_dvd_prod_of_dvd _ _ fun i _ => lcm_dvd_de _ _
  have hRle : R ≤ (∏ i, P.1 i) * ∏ i, P.2 i := by
    rw [← Finset.prod_mul_distrib]
    exact Nat.le_of_dvd (Finset.prod_pos fun i _ => Nat.mul_pos (hd1 i) (he1 i)) hRdvd
  have hNr : (1:ℝ) < N := by exact_mod_cast hN
  have hN0 : (0:ℝ) < N := by linarith
  have hRr : (R:ℝ) ≤ (N:ℝ) ^ (2 * δ) := by
    have : (R:ℝ) ≤ (∏ i, (P.1 i : ℝ)) * ∏ i, (P.2 i : ℝ) := by exact_mod_cast hRle
    refine this.trans ?_
    rw [two_mul, Real.rpow_add hN0]
    exact mul_le_mul hdp hep (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)
  have hq : ((W * R : ℕ) : ℝ) < (N:ℝ) ^ ((1:ℝ) / 2 - δ) := by
    push_cast
    calc (W:ℝ) * R ≤ (N:ℝ) ^ ((7:ℝ) / 25) * (N:ℝ) ^ (2 * δ) :=
          mul_le_mul hW725 hRr (by positivity) (by positivity)
      _ = (N:ℝ) ^ ((7:ℝ) / 25 + 2 * δ) := (Real.rpow_add hN0 _ _).symm
      _ < (N:ℝ) ^ ((1:ℝ) / 2 - δ) := Real.rpow_lt_rpow_of_exponent_lt hNr (by linarith)
  have hqN : ((W * R : ℕ) : ℝ) ≤ N := by
    refine hq.le.trans ?_
    calc (N:ℝ) ^ ((1:ℝ) / 2 - δ) ≤ (N:ℝ) ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le hNr.le (by linarith)
      _ = N := Real.rpow_one _
  have hqN' : W * R ≤ N := by exact_mod_cast hqN
  have hRW : R.Coprime W :=
    Nat.Coprime.coprime_dvd_right (dvd_mul_right W Z) (Nat.Coprime.coprime_dvd_left hRdvd c2)
  have hRZ : R.Coprime Z :=
    Nat.Coprime.coprime_dvd_right (dvd_mul_left Z W) (Nat.Coprime.coprime_dvd_left hRdvd c2)
  refine ⟨⟨hR1, le_trans (Nat.le_mul_of_pos_left R hWpos) hqN', ?_, hRW⟩, hqN'⟩
  rw [Finset.mem_filter, Finset.mem_range]
  refine ⟨Nat.lt_ceil.2 hq, Nat.mul_pos hWpos hR1, dvd_mul_right W R, ?_⟩
  exact Nat.Coprime.mul (W_coprime_Z ε N Z W hZ hW) hRZ

theorem S_stat_nonneg {k m : ℕ} (F : Fin m → Fin k → ℝ → ℝ) (ε : ℝ) (N : ℕ) (Z : ℕ) (W : ℕ)
    (hW : W = ∏ p ∈ (range (⌊ε * log N⌋₊ + 1)).filter (fun p => p.Prime ∧ p ≠ Z), p)
    (hLk : (k:ℝ) < ε * log N) (i0 : Fin k) :
    0 ≤ ∑ d ∈ Fintype.piFinset fun _ => Icc 1 N, ∑ e ∈ Fintype.piFinset fun _ => Icc 1 N,
      if d i0 = 1 ∧ e i0 = 1 ∧ (∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) ∧
        (∏ i, d i * e i).Coprime (W * Z) then
      (∏ i, (μ (d i) : ℝ)) * (∑ j, ∏ l, F j l (log (d l) / log N)) * ((∏ i, (μ (e i) : ℝ)) *
      ∑ j, ∏ l, F j l (log (e l) / log N)) / ∏ i, (φ ((d i).lcm (e i)) : ℝ) else 0 := by
  set lam' : (Fin k → ℕ) → ℝ := fun d =>
    if d i0 = 1 ∧ (∏ i, d i).Coprime (W * Z) then lam F N Z d else 0 with hlam'
  have hLge : 0 ≤ ε * log (N:ℝ) := le_trans (Nat.cast_nonneg k) hLk.le
  have hsplit : ∀ d e : Fin k → ℕ, (∏ i, d i * e i).Coprime (W * Z) ↔
      (∏ i, d i).Coprime (W * Z) ∧ (∏ i, e i).Coprime (W * Z) := by
    intro d e
    rw [Finset.prod_mul_distrib, Nat.coprime_mul_iff_left]
  have heq : ∀ d e : Fin k → ℕ,
      (if d i0 = 1 ∧ e i0 = 1 ∧ (∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) ∧
        (∏ i, d i * e i).Coprime (W * Z) then
      (∏ i, (μ (d i) : ℝ)) * (∑ j, ∏ l, F j l (log (d l) / log N)) * ((∏ i, (μ (e i) : ℝ)) *
      ∑ j, ∏ l, F j l (log (e l) / log N)) / ∏ i, (φ ((d i).lcm (e i)) : ℝ) else 0) =
      if (∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) then
        lam' d * lam' e / ∏ i, (φ ((d i).lcm (e i)) : ℝ) else 0 := by
    intro d e
    by_cases hpc : ∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)
    · rw [if_pos hpc]
      by_cases hG : d i0 = 1 ∧ e i0 = 1 ∧ (∏ i, d i * e i).Coprime (W * Z)
      · rw [if_pos ⟨hG.1, hG.2.1, hpc, hG.2.2⟩]
        obtain ⟨hdc, hec⟩ := (hsplit d e).1 hG.2.2
        have hdZ : (∏ i, d i).Coprime Z := Nat.Coprime.coprime_dvd_right (dvd_mul_left Z W) hdc
        have heZ : (∏ i, e i).Coprime Z := Nat.Coprime.coprime_dvd_right (dvd_mul_left Z W) hec
        simp only [hlam', if_pos (And.intro hG.1 hdc), if_pos (And.intro hG.2.1 hec), lam,
          if_pos hdZ, if_pos heZ]
      · rw [if_neg (fun H => hG ⟨H.1, H.2.1, H.2.2.2⟩)]
        have : lam' d = 0 ∨ lam' e = 0 := by
          by_contra hc
          push Not at hc
          simp only [hlam'] at hc
          have h1 : d i0 = 1 ∧ (∏ i, d i).Coprime (W * Z) := by
            by_contra h; exact hc.1 (if_neg h)
          have h2 : e i0 = 1 ∧ (∏ i, e i).Coprime (W * Z) := by
            by_contra h; exact hc.2 (if_neg h)
          exact hG ⟨h1.1, h2.1, (hsplit d e).2 ⟨h1.2, h2.2⟩⟩
        rcases this with h | h <;> simp [h]
    · rw [if_neg hpc, if_neg (fun H => hpc H.2.2.1)]
  rw [Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => heq d e]
  apply S_nonneg
  intro d _ hd i
  simp only [hlam'] at hd
  have hc : d i0 = 1 ∧ (∏ i, d i).Coprime (W * Z) := by by_contra h; exact hd (if_neg h)
  rw [if_pos hc] at hd
  have hdZ : (∏ i, d i).Coprime Z := Nat.Coprime.coprime_dvd_right (dvd_mul_left Z W) hc.2
  have hmu : ∏ i, (μ (d i) : ℝ) ≠ 0 := by
    simp only [lam, if_pos hdZ] at hd
    exact left_ne_zero_of_mul hd
  have hmui := Finset.prod_ne_zero_iff.1 hmu i (mem_univ i)
  refine ⟨?_, fun p hp hpd => ?_⟩
  · have : μ (d i) ≠ 0 := by exact_mod_cast hmui
    exact ArithmeticFunction.moebius_ne_zero_iff_squarefree.1 this
  · by_contra hpk
    push Not at hpk
    have hpd' : p ∣ ∏ i, d i := hpd.trans (Finset.dvd_prod_of_mem d (mem_univ i))
    have hcop := Nat.Coprime.coprime_dvd_left hpd' hc.2
    have hpZ : p ≠ Z := by
      rintro rfl
      have := Nat.Coprime.coprime_dvd_right (dvd_mul_left p W) hcop
      exact hp.one_lt.ne' ((Nat.coprime_self _).1 this)
    have hpL : (p:ℝ) ≤ ε * log N := by
      have : (p:ℝ) ≤ k := by exact_mod_cast hpk
      linarith
    have hpP := (mem_P_iff hLge Z p).2 ⟨hp, hpL, hpZ⟩
    have hpW : p ∣ W := hW ▸ Finset.dvd_prod_of_mem (fun p => p) hpP
    have := Nat.Coprime.coprime_dvd_right (hpW.trans (dvd_mul_right W Z)) hcop
    exact hp.one_lt.ne' ((Nat.coprime_self _).1 this)

lemma key_psi (η N ψd ℓ L3 : ℝ) (hη : 0 < η) (hN : 0 < N) (hℓ : 0 < ℓ) (hl3 : L3 = log 3 + ℓ)
    (hL3 : 0 ≤ L3) (hℓ3 : 2 * log 3 / η ≤ ℓ) (hψd' : (1 - η / 2) * N ≤ ψd) (hψd0 : 0 ≤ ψd) :
    (1 - η) * N * L3 ≤ ψd * ℓ := by
  rcases le_or_gt 1 η with h1 | h1
  · have h2 : (1 - η) * N * L3 ≤ 0 := by
      rw [mul_assoc]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (mul_nonneg hN.le hL3)
    exact h2.trans (mul_nonneg hψd0 hℓ.le)
  · rw [hl3]
    have hlog3 : log 3 ≤ η / 2 * ℓ := by
      rw [div_le_iff₀ hη] at hℓ3; linarith
    have hl30 : 0 < log (3:ℝ) := Real.log_pos (by norm_num)
    have a1 : (1 - η) * log 3 ≤ η / 2 * ℓ := by
      have : (1 - η) * log 3 ≤ log 3 := by nlinarith
      linarith
    have a2 : (1 - η) * N * (log 3 + ℓ) ≤ (1 - η / 2) * N * ℓ := by
      have := mul_le_mul_of_nonneg_left a1 hN.le
      nlinarith
    have a3 : (1 - η / 2) * N * ℓ ≤ ψd * ℓ := mul_le_mul_of_nonneg_right hψd' hℓ.le
    linarith

lemma combine (S N Φ ℓ L3 Y η A X1 ψd Sl Slb PP PPb Cl ES ESb : ℝ)
    (hS : 0 ≤ S) (hΦ : 0 < Φ) (hℓ : 0 < ℓ) (hL3 : 1 ≤ L3)
    (hkey : (1 - η) * N * L3 ≤ ψd * ℓ)
    (hE : ψd / Φ * S - Cl ^ 2 * ES ≤ X1)
    (hY : X1 - Sl ^ 2 * PP ≤ L3 * Y)
    (hPP : PP ≤ PPb) (hPP0 : 0 ≤ PP) (hSl : Sl ≤ Slb) (hSl0 : 0 ≤ Sl)
    (hES : ES ≤ ESb) (hES0 : 0 ≤ ES)
    (hfin : Slb ^ 2 * PPb + Cl ^ 2 * ESb ≤ η * A) :
    (1 - η) * (N / (Φ * ℓ) * S) ≤ Y + η * A := by
  have hL30 : 0 < L3 := by linarith
  have e1 : (1 - η) * (N / (Φ * ℓ) * S) ≤ ψd / Φ * S / L3 := by
    have : (1 - η) * (N / (Φ * ℓ) * S) = ((1 - η) * N * L3) * (S / (Φ * ℓ * L3)) := by
      field_simp
    rw [this]
    have h2 : ψd / Φ * S / L3 = (ψd * ℓ) * (S / (Φ * ℓ * L3)) := by field_simp
    rw [h2]
    exact mul_le_mul_of_nonneg_right hkey (by positivity)
  have e2 : Sl ^ 2 * PP + Cl ^ 2 * ES ≤ η * A := by
    have : Sl ^ 2 * PP ≤ Slb ^ 2 * PPb :=
      mul_le_mul (pow_le_pow_left₀ hSl0 hSl 2) hPP hPP0 (by nlinarith)
    have : Cl ^ 2 * ES ≤ Cl ^ 2 * ESb := mul_le_mul_of_nonneg_left hES (sq_nonneg _)
    linarith
  have e3 : ψd / Φ * S / L3 ≤ Y + (Sl ^ 2 * PP + Cl ^ 2 * ES) / L3 := by
    rw [div_le_iff₀ hL30, add_mul, div_mul_cancel₀ _ hL30.ne']
    linarith
  have e4 : (Sl ^ 2 * PP + Cl ^ 2 * ES) / L3 ≤ Sl ^ 2 * PP + Cl ^ 2 * ES :=
    div_le_self (by positivity) hL3
  linarith

theorem solution : H3 := by
  intro k δ hδ0 hδ m F hF hsupp
  have hδ1 : δ ≤ 1 := by linarith
  have hBd : ∀ j l, ∃ B : ℝ, ∀ t, ‖F j l t‖ ≤ B := fun j l =>
    (hF j l).1.continuous.bounded_above_of_compact_support (hF j l).2.1
  choose Bf hBf using hBd
  set Mb : ℝ := ∑ j, ∑ l, |Bf j l| with hMbdef
  have hM0 : 0 ≤ Mb := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hM : ∀ j l t, |F j l t| ≤ Mb := by
    intro j l t
    calc |F j l t| ≤ Bf j l := by simpa [Real.norm_eq_abs] using hBf j l t
      _ ≤ |Bf j l| := le_abs_self _
      _ ≤ ∑ l', |Bf j l'| :=
        Finset.single_le_sum (f := fun l' => |Bf j l'|) (fun _ _ => abs_nonneg _) (mem_univ l)
      _ ≤ Mb :=
        Finset.single_le_sum (f := fun j' => ∑ l', |Bf j' l'|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (mem_univ j)
  set Cl : ℝ := m * Mb ^ k with hCldef
  have hCl : 0 ≤ Cl := by positivity
  refine ⟨(2:ℝ) ^ (4 * k + 1) + 2 * k + 3, by positivity, fun C hC =>
    ⟨1 / 5, by norm_num, fun ε hε0 hε K η hη => ?_⟩⟩
  rcases Nat.eq_zero_or_pos k with hk0 | hk
  · subst hk0
    exact ⟨0, fun N _ Z _ _ h b _ _ _ W _ w _ i₀ => i₀.elim0⟩
  obtain ⟨N1, hN1⟩ := psi_interval (η / 2) (by positivity)
  obtain ⟨N2, hN2⟩ := W_facts ε hε0 hε
  obtain ⟨N3, hN3⟩ := final_asymp k hk δ hδ0 hδ Cl hCl C hC (max K 0) (le_max_right _ _) η hη
  obtain ⟨N4, hN4⟩ := as_log_ge (max (2 * log 3 / η) (k / ε + 1))
  refine ⟨max (max N1 N2) (max N3 N4), ?_⟩
  intro N hN Z hZ hBV h b hhN hh hb W hW w hw i₀
  have hNN1 : N1 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNN2 : N2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNN3 : N3 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hNN4 : N4 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  obtain ⟨hlogN, hN3r⟩ := hN4 N hNN4
  have hN2' : 2 ≤ N := by
    have : (2:ℝ) ≤ N := by linarith
    exact_mod_cast this
  have hNr : (1:ℝ) < N := by exact_mod_cast hN2'
  have hN0 : (0:ℝ) < N := by linarith
  set ℓ := log (N:ℝ) with hℓ
  have hℓk : (k:ℝ) < ε * ℓ := by
    have h1 : k / ε + 1 ≤ ℓ := le_trans (le_max_right _ _) hlogN
    have h2 : (k:ℝ) / ε < ℓ := by linarith
    rwa [div_lt_iff₀ hε0, mul_comm] at h2
  have hℓ3 : 2 * log 3 / η ≤ ℓ := le_trans (le_max_left _ _) hlogN
  have hℓpos : 0 < ℓ := Real.log_pos hNr
  obtain ⟨hWsf, hWlt, hWpf, hW725⟩ := hN2 N hNN2 Z W hW
  obtain ⟨hWpos, -⟩ := W_pos_le ε N Z W hW
  have hφW : (0:ℝ) < φ W := by exact_mod_cast Nat.totient_pos.2 hWpos
  set i0 := i₀
  -- Bombieri-Vinogradov input at x1 and x2
  obtain ⟨M1, hM1, hB1⟩ := hBV W hWsf hWlt hWpf (N + h i0) (by omega) (by have := hhN i0; omega)
  obtain ⟨M2, hM2, hB2⟩ := hBV W hWsf hWlt hWpf (2 * N + h i0) (by omega) (by have := hhN i0; omega)
  set Qset := (range ⌈(N:ℝ) ^ ((1:ℝ) / 2 - δ)⌉₊).filter (fun q => 0 < q ∧ W ∣ q ∧ q.Coprime Z)
    with hQset
  have hMnn : ∀ q ∈ Qset, 0 ≤ M1 q ∧ 0 ≤ M2 q := fun q hq =>
    ⟨(abs_nonneg _).trans (hM1 q hq 1 (Nat.coprime_one_left q)),
      (abs_nonneg _).trans (hM2 q hq 1 (Nat.coprime_one_left q))⟩
  set B := max K 0 * N / (φ W * log N ^ C) with hBdef
  have hden : 0 < (φ W : ℝ) * log N ^ C := mul_pos hφW (Real.rpow_pos_of_pos hℓpos _)
  have hKB : K * N / (φ W * log N ^ C) ≤ B :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hN0.le) hden.le
  -- error bound
  set s : ℝ := ℓ ^ (2 ^ (4 * k + 1) + k + 2) with hs
  have hspos : 0 < s := by positivity
  set c : ℝ := 2 * log (3 * N) + 18 with hc
  have hcpos : 0 ≤ c := by
    have : 0 ≤ log (3 * (N:ℝ)) := Real.log_nonneg (by linarith)
    linarith
  have hLge : 0 ≤ ε * log (N:ℝ) := by positivity
  have hErr : ∑ P ∈ Gset F N Z W i0, |Err ε N Z b h i0 W P.1 P.2| ≤
      s * (2 * B) + (1 / s) * (c * N / φ W * (1 + log N) ^ (2 ^ (4 * k + 1))) := by
    refine err_sum_bound (Gset F N Z W i0) (fun P => |Err ε N Z b h i0 W P.1 P.2|) W N hWpos Qset
      M1 M2 c B s hspos hcpos
      (fun P hP => (gset_facts F δ hδ0 hδ hsupp ε N hN2' Z hZ W hW hWpos hW725 i0 P hP).1)
      ?_ ?_ hMnn (hB1.trans hKB) (hB2.trans hKB)
    all_goals
      intro P hP
      have hGf := gset_facts F δ hδ0 hδ hsupp ε N hN2' Z hZ W hW hWpos hW725 i0 P hP
      have hP' := hP
      unfold Gset at hP'
      rw [Finset.mem_filter] at hP'
      obtain ⟨-, ⟨hd0, he0, c1, c2⟩, hld, hle⟩ := hP'
      have hq := hGf.1.2.2.1
      have hpe := pair_err N Z b W ε rfl _ h P.1 P.2 i0 (by omega) (hhN i0) hh hb
        (fun p => mem_P_iff hLge Z p) hW
        (lam_support F δ hsupp N Z hN2' P.1 hld).1 (lam_support F δ hsupp N Z hN2' P.2 hle).1
        hd0 he0 (lam_coprime F N Z P.1 hld) (lam_coprime F N Z P.2 hle) c1
        (Nat.Coprime.coprime_dvd_right (dvd_mul_right W Z) c2) _ rfl hGf.2 _ _
        (hM1 _ hq) (hM2 _ hq)
    · exact hpe.1
    · exact hpe.2
  -- expansion and lower bound
  have hlamCl : ∀ d, |lam F N Z d| ≤ Cl := fun d => lam_abs_le F Mb hM0 hM N Z d
  have hE := expansion F δ hsupp ε hε0 N hN2' Z hZ h b hh hb W hW i0 Cl hlamCl
  have hY := lower_Y F δ hδ1 hsupp ε N hN2' Z h b i0 (hhN i0) w hw
  have hYI : (∑ d ∈ Fintype.piFinset (fun _ : Fin k => Icc 1 N), ∑ e ∈ Fintype.piFinset (fun _ : Fin k => Icc 1 N),
      (if d i0 = 1 ∧ e i0 = 1 then lam F N Z d * lam F N Z e * Inn ε N Z b h i0 d e else 0)) -
      (∑ d ∈ Fintype.piFinset (fun _ : Fin k => Icc 1 N), |lam F N Z d|) ^ 2 *
        ∑ m ∈ Ioc 0 (3 * N), (if ¬ m.Prime then Λ m else 0) ≤
      log (3 * N) * ∑ n ∈ Ioc N (2 * N), (if (n + h i0).Prime then w n else 0) := hY
  have hS0 := S_stat_nonneg F ε N Z W hW hℓk i0
  have hPP := pp_sum_le (3 * N) (by omega)
  push_cast at hPP
  have hPP0 : 0 ≤ ∑ m ∈ Ioc 0 (3 * N), (if ¬ m.Prime then Λ m else 0) :=
    Finset.sum_nonneg fun x _ => by
      split_ifs <;> first | exact le_refl _ | exact ArithmeticFunction.vonMangoldt_nonneg
  have hSl := sum_lam_le F δ hsupp Mb hM0 hM N Z hN2'
  have hSl0 : 0 ≤ ∑ d ∈ Fintype.piFinset (fun _ : Fin k => Icc 1 N), |lam F N Z d| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hfin := hN3 N hNN3 W hWpos hW725
  -- PNT
  have hpsi0 := hN1 N hNN1 (h i0) (hhN i0)
  rw [psi_nat, psi_nat] at hpsi0
  set ψd := psiN (2 * N + h i0) - psiN (N + h i0) with hψd
  have hψd' : (1 - η / 2) * N ≤ ψd := hpsi0
  have hψd0 : 0 ≤ ψd := sub_nonneg.2 (psiN_mono (by omega))
  have hl3 : log (3 * (N:ℝ)) = log 3 + ℓ := Real.log_mul (by norm_num) hN0.ne'
  have hl3ge : 1 ≤ log (3 * (N:ℝ)) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hkey := key_psi η N ψd ℓ (log (3 * N)) hη hN0 hℓpos hl3 (by linarith) hℓ3 hψd' hψd0
  exact combine _ N (φ W) ℓ (log (3 * N)) _ η _ _ ψd _ _ _ _ Cl _ _ hS0 hφW hℓpos hl3ge hkey hE hYI
    hPP hPP0 hSl hSl0 hErr (Finset.sum_nonneg fun _ _ => abs_nonneg _) hfin

end Target3



-- ===== from BfmU1 =====

open Filter Real Finset MeasureTheory
open scoped Classical Nat ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius

namespace T2U
open Target3

theorem expansion_up {k m : ℕ} (F : Fin m → Fin k → ℝ → ℝ) (δ : ℝ)
    (hsupp : ∀ j (t : Fin k → ℝ), (∀ l, 0 ≤ t l) → ∏ l, F j l (t l) ≠ 0 → ∑ l, t l ≤ δ)
    (ε : ℝ) (hε : 0 < ε) (N : ℕ) (hN : 2 ≤ N) (Z : ℕ) (hZ : Z = 1 ∨ Z.Prime)
    (h : Fin k → ℕ) (b : ℕ)
    (hh : ∀ i j, i < j → ∀ p : ℕ, p.Prime → (p:ℤ) ∣ (h j : ℤ) - (h i : ℤ) → (p:ℝ) ≤ ε * log (N:ℝ))
    (hb : ∀ p : ℕ, p.Prime → (p:ℝ) ≤ ε * log (N:ℝ) → p ≠ Z → ∀ i, ¬ p ∣ b + h i)
    (W : ℕ) (hW : W = ∏ p ∈ (range (⌊ε * log N⌋₊ + 1)).filter (fun p => p.Prime ∧ p ≠ Z), p)
    (i0 : Fin k) (C0 : ℝ) (hC0 : ∀ d, |lam F N Z d| ≤ C0) :
    ∑ d ∈ Fintype.piFinset (fun _ : Fin k => Icc 1 N), ∑ e ∈ Fintype.piFinset (fun _ : Fin k => Icc 1 N),
      (if d i0 = 1 ∧ e i0 = 1 then lam F N Z d * lam F N Z e * Inn ε N Z b h i0 d e else 0) ≤
    (psiN (2 * N + h i0) - psiN (N + h i0)) / φ W *
      (∑ d ∈ Fintype.piFinset fun _ => Icc 1 N, ∑ e ∈ Fintype.piFinset fun _ => Icc 1 N,
      if d i0 = 1 ∧ e i0 = 1 ∧ (∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) ∧
        (∏ i, d i * e i).Coprime (W * Z) then
      (∏ i, (μ (d i) : ℝ)) * (∑ j, ∏ l, F j l (log (d l) / log N)) * ((∏ i, (μ (e i) : ℝ)) *
      ∑ j, ∏ l, F j l (log (e l) / log N)) / ∏ i, (φ ((d i).lcm (e i)) : ℝ) else 0) +
      C0 ^ 2 * ∑ P ∈ Gset F N Z W i0, |Err ε N Z b h i0 W P.1 P.2| := by
  set K := Fintype.piFinset (fun _ : Fin k => Icc 1 N) with hK
  set L := lam F N Z with hLdef
  set ψd := psiN (2 * N + h i0) - psiN (N + h i0) with hψd
  have hLge : 0 ≤ ε * log (N:ℝ) :=
    mul_nonneg hε.le (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N)))
  have hP := fun p => mem_P_iff hLge Z p
  have hPp : ∀ p ∈ (range (⌊ε * log N⌋₊ + 1)).filter (fun p => p.Prime ∧ p ≠ Z), p.Prime :=
    fun p hp => ((hP p).1 hp).1
  have hWpos : 0 < W := hW ▸ Finset.prod_pos fun p hp => (hPp p hp).pos
  have hφW : (0:ℝ) < φ W := by exact_mod_cast Nat.totient_pos.2 hWpos
  -- termwise identity
  have hterm : ∀ d ∈ K, ∀ e ∈ K,
      (if d i0 = 1 ∧ e i0 = 1 then L d * L e * Inn ε N Z b h i0 d e else 0) =
      ψd / φ W * (if d i0 = 1 ∧ e i0 = 1 ∧ (∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) ∧
        (∏ i, d i * e i).Coprime (W * Z) then
        (∏ i, (μ (d i) : ℝ)) * (∑ j, ∏ l, F j l (log (d l) / log N)) * ((∏ i, (μ (e i) : ℝ)) *
        ∑ j, ∏ l, F j l (log (e l) / log N)) / ∏ i, (φ ((d i).lcm (e i)) : ℝ) else 0) +
      (if (d i0 = 1 ∧ e i0 = 1 ∧ (∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) ∧
        (∏ i, d i * e i).Coprime (W * Z)) ∧ L d ≠ 0 ∧ L e ≠ 0 then
        L d * L e * Err ε N Z b h i0 W d e else 0) := by
    intro d _ e _
    by_cases hG : d i0 = 1 ∧ e i0 = 1 ∧ (∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) ∧
        (∏ i, d i * e i).Coprime (W * Z)
    · have hdZ := coprime_Z_of d e hG.2.2.2
      have heZ : (∏ i, e i).Coprime Z := coprime_Z_of e d (by
        have : (∏ i, e i * d i) = ∏ i, d i * e i := Finset.prod_congr rfl fun i _ => mul_comm _ _
        rw [this]; exact hG.2.2.2)
      have hS : (∏ i, (μ (d i) : ℝ)) * (∑ j, ∏ l, F j l (log (d l) / log N)) * ((∏ i, (μ (e i) : ℝ)) *
          ∑ j, ∏ l, F j l (log (e l) / log N)) = L d * L e := by
        simp only [hLdef, lam, if_pos hdZ, if_pos heZ]
      rw [if_pos ⟨hG.1, hG.2.1⟩, if_pos hG, hS]
      have hq := totient_q W d e hG.2.2.1 (Nat.Coprime.coprime_dvd_right (dvd_mul_right W Z) hG.2.2.2)
      by_cases hl : L d ≠ 0 ∧ L e ≠ 0
      · rw [if_pos ⟨hG, hl⟩]
        have hE : Inn ε N Z b h i0 d e = ψd / (φ (W * ∏ i, (d i).lcm (e i)) : ℝ) +
            Err ε N Z b h i0 W d e := by rw [Err]; ring
        rw [hE, hq]
        have hpos : (0:ℝ) < ∏ i, (φ ((d i).lcm (e i)) : ℝ) := by
          refine Finset.prod_pos fun i _ => ?_
          have h1 := (lam_support F δ hsupp N Z hN d hl.1).1 i
          have h2 := (lam_support F δ hsupp N Z hN e hl.2).1 i
          exact_mod_cast Nat.totient_pos.2 (Nat.lcm_pos h1 h2)
        field_simp
      · rw [if_neg (fun H => hl H.2)]
        rcases not_and_or.1 hl with h1 | h1 <;> (push Not at h1; simp [h1])
    · have hn2 : ¬ ((d i0 = 1 ∧ e i0 = 1 ∧ (∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) ∧
          (∏ i, d i * e i).Coprime (W * Z)) ∧ L d ≠ 0 ∧ L e ≠ 0) := fun H => hG H.1
      rw [if_neg hG, if_neg hn2, mul_zero, zero_add]
      by_cases hi : d i0 = 1 ∧ e i0 = 1
      · rw [if_pos hi]
        by_cases hl : L d ≠ 0 ∧ L e ≠ 0
        · have hdZ := lam_coprime F N Z d hl.1
          have heZ := lam_coprime F N Z e hl.2
          have hc : ¬ ((∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) ∧
              (∏ i, d i * e i).Coprime (W * Z)) := fun H => hG ⟨hi.1, hi.2, H⟩
          have h0 : Inn ε N Z b h i0 d e = 0 := Finset.sum_eq_zero fun n _ =>
            if_neg (fun hn => bad_case hZ hh hb hP hW hdZ heZ hc hn.1 hn.2.1 hn.2.2)
          rw [h0, mul_zero]
        · rcases not_and_or.1 hl with h1 | h1 <;> (push Not at h1; simp [h1])
      · rw [if_neg hi]
  rw [Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun e he => hterm d hd e he]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have herr : ∑ d ∈ K, ∑ e ∈ K, (if (d i0 = 1 ∧ e i0 = 1 ∧ (∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) ∧
        (∏ i, d i * e i).Coprime (W * Z)) ∧ L d ≠ 0 ∧ L e ≠ 0 then
        L d * L e * Err ε N Z b h i0 W d e else 0) ≤
      C0 ^ 2 * ∑ P ∈ Gset F N Z W i0, |Err ε N Z b h i0 W P.1 P.2| := by
    rw [← Finset.sum_product' (f := fun d e => (if (d i0 = 1 ∧ e i0 = 1 ∧
        (∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) ∧
        (∏ i, d i * e i).Coprime (W * Z)) ∧ L d ≠ 0 ∧ L e ≠ 0 then
        L d * L e * Err ε N Z b h i0 W d e else 0)), ← Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_le_sum fun P _ => ?_
    have h1 : |L P.1 * L P.2 * Err ε N Z b h i0 W P.1 P.2| ≤ C0 ^ 2 * |Err ε N Z b h i0 W P.1 P.2| := by
      rw [abs_mul, abs_mul, sq]
      have := hC0 P.1; have := hC0 P.2
      have : 0 ≤ C0 := (abs_nonneg _).trans (hC0 P.1)
      gcongr
    exact (le_abs_self _).trans h1
  linarith

theorem upper_Y {k m : ℕ} (F : Fin m → Fin k → ℝ → ℝ) (δ : ℝ) (hδ1 : δ ≤ 1)
    (hsupp : ∀ j (t : Fin k → ℝ), (∀ l, 0 ≤ t l) → ∏ l, F j l (t l) ≠ 0 → ∑ l, t l ≤ δ)
    (ε : ℝ) (N : ℕ) (hN : 2 ≤ N) (Z : ℕ) (h : Fin k → ℕ) (b : ℕ) (i0 : Fin k)
    (w : ℕ → ℝ) (hw : ∀ n, w n = if ∀ p : ℕ, p.Prime → (p:ℝ) ≤ ε * log N → p ≠ Z → n ≡ b [MOD p] then
      (∑ d ∈ Fintype.piFinset fun i => (n + h i).divisors, if (∏ i, d i).Coprime Z then
      (∏ i, (μ (d i) : ℝ)) * ∑ j, ∏ l, F j l (log (d l) / log N) else 0) ^ 2 else 0) :
    log N * ∑ n ∈ Ioc N (2 * N), (if (n + h i0).Prime then w n else 0) ≤
    ∑ d ∈ Fintype.piFinset (fun _ : Fin k => Icc 1 N), ∑ e ∈ Fintype.piFinset (fun _ : Fin k => Icc 1 N),
      (if d i0 = 1 ∧ e i0 = 1 then lam F N Z d * lam F N Z e * Inn ε N Z b h i0 d e else 0) := by
  set K := Fintype.piFinset (fun _ : Fin k => Icc 1 N) with hK
  set L := lam F N Z with hL
  set V : ℕ → ℝ := fun n => ∑ d ∈ K, if d i0 = 1 ∧ (∀ i, d i ∣ n + h i) then L d else 0 with hV
  set w' : ℕ → ℝ := fun n => if (∀ p : ℕ, p.Prime → (p:ℝ) ≤ ε * log N → p ≠ Z → n ≡ b [MOD p]) then
    V n ^ 2 else 0 with hw'
  have hw'0 : ∀ n, 0 ≤ w' n := fun n => by simp only [hw']; split_ifs <;> positivity
  have hstep1 : ∀ n ∈ Ioc N (2 * N), (n + h i0).Prime → w n = w' n := by
    intro n hn hp
    have hn0 : 0 < n := by rw [Finset.mem_Ioc] at hn; omega
    rw [hw n]
    have hinner := inner_eq F δ hδ1 hsupp N Z hN h n hn0
    simp only [lam] at hinner
    rw [hinner]
    simp only [hw']
    congr 2
    refine Finset.sum_congr rfl fun d _ => ?_
    have e1 : (if (∏ i, d i).Coprime Z then
        (∏ i, (μ (d i) : ℝ)) * ∑ j, ∏ l, F j l (log (d l) / log N) else 0) = L d := by
      simp only [hL, lam]
    rw [e1]
    by_cases hLd : L d = 0
    · simp [hLd]
    by_cases hdv : ∀ i, d i ∣ n + h i
    · have hd1 : d i0 = 1 := by
        rcases (Nat.dvd_prime hp).1 (hdv i0) with h1 | h1
        · exact h1
        · exfalso
          obtain ⟨hpos, hprod⟩ := lam_support F δ hsupp N Z hN d hLd
          have hi0 : d i0 ≤ ∏ j, d j := Finset.single_le_prod' (f := d) (fun j _ => hpos j) (mem_univ i0)
          have hi0r : (d i0 : ℝ) ≤ ∏ j, (d j : ℝ) := by exact_mod_cast hi0
          have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
          have : (N : ℝ) ^ δ ≤ N := by
            calc (N : ℝ) ^ δ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 hδ1
              _ = N := Real.rpow_one _
          have h2 : (d i0 : ℝ) ≤ N := hi0r.trans (hprod.trans this)
          rw [h1] at h2
          have h3 : N < n + h i0 := by rw [Finset.mem_Ioc] at hn; omega
          have : ((n + h i0 : ℕ) : ℝ) > N := by exact_mod_cast h3
          linarith
      simp [hdv, hd1]
    · simp [hdv]
  have hstep2 : ∀ n, Λ (n + h i0) * w' n = ∑ d ∈ K, ∑ e ∈ K,
      (if d i0 = 1 ∧ e i0 = 1 then L d * L e *
        (if (∀ p : ℕ, p.Prime → (p:ℝ) ≤ ε * log N → p ≠ Z → n ≡ b [MOD p]) ∧
          (∀ i, d i ∣ n + h i) ∧ (∀ i, e i ∣ n + h i) then Λ (n + h i0) else 0) else 0) := by
    intro n
    simp only [hw']
    split_ifs with hc
    · have hcT : (∀ p : ℕ, p.Prime → (p:ℝ) ≤ ε * log N → p ≠ Z → n ≡ b [MOD p]) ↔ True :=
        iff_true_intro hc
      simp only [hcT, true_and]
      simp only [hV]
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases h1 : d i0 = 1 <;> by_cases h2 : e i0 = 1 <;>
        by_cases h3 : (∀ i, d i ∣ n + h i) <;> by_cases h4 : (∀ i, e i ∣ n + h i) <;>
        simp [h1, h2, h3, h4] <;> ring
    · simp only [mul_zero]
      symm
      refine Finset.sum_eq_zero fun d _ => Finset.sum_eq_zero fun e _ => ?_
      simp [hc]
  have hsum2 : ∑ n ∈ Ioc N (2 * N), Λ (n + h i0) * w' n = ∑ d ∈ K, ∑ e ∈ K,
      (if d i0 = 1 ∧ e i0 = 1 then L d * L e * Inn ε N Z b h i0 d e else 0) := by
    rw [Finset.sum_congr rfl fun n _ => hstep2 n, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs
    · rw [Inn, Finset.mul_sum]
    · simp
  have hstep3 : ∀ n ∈ Ioc N (2 * N), log N * (if (n + h i0).Prime then w n else 0) ≤
      Λ (n + h i0) * w' n := by
    intro n hn
    by_cases hp : (n + h i0).Prime
    · rw [if_pos hp, hstep1 n hn hp]
      refine mul_le_mul_of_nonneg_right ?_ (hw'0 n)
      rw [ArithmeticFunction.vonMangoldt_apply_prime hp]
      rw [Finset.mem_Ioc] at hn
      apply Real.log_le_log (by exact_mod_cast (by omega : 0 < N))
      exact_mod_cast (by omega : N ≤ n + h i0)
    · rw [if_neg hp, mul_zero]
      exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (hw'0 n)
  rw [← hsum2, Finset.mul_sum]
  exact Finset.sum_le_sum hstep3

theorem psi_interval_up (η : ℝ) (hη : 0 < η) : ∃ N1 : ℕ, ∀ N : ℕ, N1 ≤ N → ∀ h : ℕ, h ≤ N →
    Chebyshev.psi ((2*N+h : ℕ) : ℝ) - Chebyshev.psi ((N+h : ℕ):ℝ) ≤ (1 + η) * N := by
  obtain ⟨x0, hx0⟩ := (Metric.tendsto_atTop.1 psi_pnt) (η/6) (by positivity)
  refine ⟨⌈x0⌉₊ + 1, fun N hN h hh => ?_⟩
  have hc := Nat.le_ceil x0
  have hNr : ((⌈x0⌉₊ + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hN
  push_cast at hNr
  have key : ∀ x : ℕ, N ≤ x → |Chebyshev.psi x - x| ≤ η/6 * x := by
    intro x hx
    have hxr : (N:ℝ) ≤ x := by exact_mod_cast hx
    have hxpos : (0:ℝ) < x := by linarith [(Nat.cast_nonneg ⌈x0⌉₊ : (0:ℝ) ≤ _)]
    have := hx0 x (by linarith)
    rw [Real.dist_eq] at this
    have e : Chebyshev.psi x - x = x * (Chebyshev.psi x / x - 1) := by field_simp
    rw [e, abs_mul, abs_of_pos hxpos]
    nlinarith [abs_nonneg (Chebyshev.psi x / x - 1)]
  have k1 := key (N+h) (by omega)
  have k2 := key (2*N+h) (by omega)
  have hhr : (h:ℝ) ≤ N := by exact_mod_cast hh
  have hh0 : (0:ℝ) ≤ h := Nat.cast_nonneg _
  push_cast at k1 k2 ⊢
  rw [abs_le] at k1 k2
  have := mul_le_mul_of_nonneg_left hhr hη.le
  nlinarith

theorem W_small (ε δ : ℝ) (hε0 : 0 < ε) (hε : ε < δ / 2) : ∃ N1 : ℕ, ∀ N : ℕ, N1 ≤ N → ∀ Z W : ℕ,
    W = ∏ p ∈ (range (⌊ε * log N⌋₊ + 1)).filter (fun p => p.Prime ∧ p ≠ Z), p →
    (W:ℝ) < (N:ℝ) ^ δ := by
  refine ⟨2, fun N hN2 Z W hW => ?_⟩
  set L := log (N:ℝ) with hLdef
  have hNr : (1:ℝ) < N := by exact_mod_cast hN2
  have hNpos : (0:ℝ) < N := by linarith
  have hLpos : 0 < L := Real.log_pos hNr
  obtain ⟨hWpos, hWle⟩ := W_pos_le ε N Z W hW
  set M := ⌊ε * L⌋₊ with hM
  have hεL : 0 ≤ ε * L := by positivity
  have hMle : (M:ℝ) ≤ ε * L := Nat.floor_le hεL
  have hW4 : (W:ℝ) ≤ (N:ℝ) ^ (ε * log 4) := by
    have h1 : (W:ℝ) ≤ (4:ℝ) ^ (M:ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast hWle.trans (primorial_le_four_pow M)
    have h2 : (4:ℝ) ^ (M:ℝ) ≤ (4:ℝ) ^ (ε * L) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hMle
    have h3 : (4:ℝ) ^ (ε * L) = (N:ℝ) ^ (ε * log 4) := by
      rw [Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos hNpos]
      congr 1
      ring
    linarith
  have hl4 := wf_log4
  refine lt_of_le_of_lt hW4 ?_
  apply Real.rpow_lt_rpow_of_exponent_lt hNr
  nlinarith

theorem gset_facts_s {k m : ℕ} (F : Fin m → Fin k → ℝ → ℝ) (δ s : ℝ) (hs : 2 * s ≤ 1 / 2 - 2 * δ)
    (hsupp : ∀ j (t : Fin k → ℝ), (∀ l, 0 ≤ t l) → ∏ l, F j l (t l) ≠ 0 → ∑ l, t l ≤ s)
    (ε : ℝ) (N : ℕ) (hN : 2 ≤ N) (Z : ℕ) (hZ : Z = 1 ∨ Z.Prime) (W : ℕ)
    (hW : W = ∏ p ∈ (range (⌊ε * log N⌋₊ + 1)).filter (fun p => p.Prime ∧ p ≠ Z), p)
    (hWpos : 0 < W) (hWδ : (W:ℝ) < (N:ℝ) ^ δ) (hδ0 : 0 < δ) (i0 : Fin k)
    (P : (Fin k → ℕ) × (Fin k → ℕ)) (hP : P ∈ Gset F N Z W i0) :
    (1 ≤ ∏ i, (P.1 i).lcm (P.2 i) ∧ ∏ i, (P.1 i).lcm (P.2 i) ≤ N ∧
      W * ∏ i, (P.1 i).lcm (P.2 i) ∈ (range ⌈(N:ℝ) ^ ((1:ℝ) / 2 - δ)⌉₊).filter
        (fun q => 0 < q ∧ W ∣ q ∧ q.Coprime Z) ∧
      (∏ i, (P.1 i).lcm (P.2 i)).Coprime W) ∧ W * ∏ i, (P.1 i).lcm (P.2 i) ≤ N := by
  unfold Gset at hP
  rw [Finset.mem_filter] at hP
  obtain ⟨-, ⟨hd0, he0, c1, c2⟩, hld, hle⟩ := hP
  obtain ⟨hd1, hdp⟩ := lam_support F s hsupp N Z hN P.1 hld
  obtain ⟨he1, hep⟩ := lam_support F s hsupp N Z hN P.2 hle
  set R := ∏ i, (P.1 i).lcm (P.2 i) with hR
  have hR1 : 1 ≤ R := Finset.prod_pos fun i _ => Nat.lcm_pos (hd1 i) (he1 i)
  have hRdvd : R ∣ ∏ i, P.1 i * P.2 i := Finset.prod_dvd_prod_of_dvd _ _ fun i _ => lcm_dvd_de _ _
  have hRle : R ≤ (∏ i, P.1 i) * ∏ i, P.2 i := by
    rw [← Finset.prod_mul_distrib]
    exact Nat.le_of_dvd (Finset.prod_pos fun i _ => Nat.mul_pos (hd1 i) (he1 i)) hRdvd
  have hNr : (1:ℝ) < N := by exact_mod_cast hN
  have hN0 : (0:ℝ) < N := by linarith
  have hRr : (R:ℝ) ≤ (N:ℝ) ^ (2 * s) := by
    have : (R:ℝ) ≤ (∏ i, (P.1 i : ℝ)) * ∏ i, (P.2 i : ℝ) := by exact_mod_cast hRle
    refine this.trans ?_
    rw [two_mul, Real.rpow_add hN0]
    exact mul_le_mul hdp hep (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)
  have hq : ((W * R : ℕ) : ℝ) < (N:ℝ) ^ ((1:ℝ) / 2 - δ) := by
    push_cast
    have hR0 : (0:ℝ) < R := by exact_mod_cast hR1
    calc (W:ℝ) * R < (N:ℝ) ^ δ * (N:ℝ) ^ (2 * s) :=
          mul_lt_mul hWδ hRr hR0 (by positivity)
      _ = (N:ℝ) ^ (δ + 2 * s) := (Real.rpow_add hN0 _ _).symm
      _ ≤ (N:ℝ) ^ ((1:ℝ) / 2 - δ) := Real.rpow_le_rpow_of_exponent_le hNr.le (by linarith)
  have hqN : ((W * R : ℕ) : ℝ) ≤ N := by
    refine hq.le.trans ?_
    calc (N:ℝ) ^ ((1:ℝ) / 2 - δ) ≤ (N:ℝ) ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le hNr.le (by linarith)
      _ = N := Real.rpow_one _
  have hqN' : W * R ≤ N := by exact_mod_cast hqN
  have hRW : R.Coprime W :=
    Nat.Coprime.coprime_dvd_right (dvd_mul_right W Z) (Nat.Coprime.coprime_dvd_left hRdvd c2)
  have hRZ : R.Coprime Z :=
    Nat.Coprime.coprime_dvd_right (dvd_mul_left Z W) (Nat.Coprime.coprime_dvd_left hRdvd c2)
  refine ⟨⟨hR1, le_trans (Nat.le_mul_of_pos_left R hWpos) hqN', ?_, hRW⟩, hqN'⟩
  rw [Finset.mem_filter, Finset.mem_range]
  refine ⟨Nat.lt_ceil.2 hq, Nat.mul_pos hWpos hR1, dvd_mul_right W R, ?_⟩
  exact Nat.Coprime.mul_left (W_coprime_Z ε N Z W hZ hW) hRZ

end T2U


-- ===== from BfmU2 =====

open Filter Real Finset MeasureTheory
open scoped Classical Nat ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius

namespace T2U
open Target3

theorem upper (k : ℕ) (hk : 1 ≤ k) (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ < 1 / 20) (s : ℝ)
    (hs : 2 * s ≤ 1 / 2 - 2 * δ) (C : ℝ) (hC : (2:ℝ) ^ (4 * k + 1) + 2 * k + 3 ≤ C)
    (ε : ℝ) (hε0 : 0 < ε) (hε : ε < δ / 2) (m : ℕ) (F : Fin m → Fin k → ℝ → ℝ)
    (Mb : ℝ) (hM0 : 0 ≤ Mb) (hM : ∀ j l t, |F j l t| ≤ Mb)
    (hsupp : ∀ j (t : Fin k → ℝ), (∀ l, 0 ≤ t l) → ∏ l, F j l (t l) ≠ 0 → ∑ l, t l ≤ s)
    (K η : ℝ) (hη : 0 < η) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ Z : ℕ, (Z = 1 ∨ Z.Prime) →
    (∀ q₀ : ℕ, Squarefree q₀ → (q₀:ℝ) < (N:ℝ) ^ (2 * ε) →
      (∀ p ∈ q₀.primeFactors, (p:ℝ) < (N:ℝ) ^ ((2 * ε) / log (log (N:ℝ)))) →
      ∀ x : ℕ, N ≤ x → x ≤ 3 * N → ∃ M : ℕ → ℝ,
      (∀ q ∈ (range ⌈(N:ℝ) ^ ((1:ℝ) / 2 - δ)⌉₊).filter (fun q => 0 < q ∧ q₀ ∣ q ∧ q.Coprime Z),
      ∀ a : ℕ, a.Coprime q →
      |(∑ n ∈ (Icc 1 x).filter (fun n => n % q = a % q), Λ n) - (∑ n ∈ Icc 1 x, Λ n) / (φ q : ℝ)| ≤ M q) ∧
      (∑ q ∈ (range ⌈(N:ℝ) ^ ((1:ℝ) / 2 - δ)⌉₊).filter (fun q => 0 < q ∧ q₀ ∣ q ∧ q.Coprime Z),
      M q) ≤ K * (N:ℝ) / ((φ q₀ : ℝ) * (log (N:ℝ)) ^ C)) →
    ∀ (h : Fin k → ℕ) (b:ℕ), (∀ i, h i ≤ N) →
    (∀ i j, i < j → ∀ p : ℕ, p.Prime → (p:ℤ) ∣ (h j : ℤ) - (h i : ℤ) → (p:ℝ) ≤ ε * log (N:ℝ)) →
    (∀ p : ℕ, p.Prime → (p:ℝ) ≤ ε * log (N:ℝ) → p ≠ Z → ∀ i, ¬ p ∣ b + h i) →
    ∀ W : ℕ, W = ∏ p ∈ (range (⌊ε * log N⌋₊ + 1)).filter (fun p => p.Prime ∧ p ≠ Z), p →
    ∀ w : ℕ → ℝ, (∀ n, w n = if ∀ p : ℕ, p.Prime → (p:ℝ) ≤ ε * log N → p ≠ Z → n ≡ b [MOD p] then
      (∑ d ∈ Fintype.piFinset fun i => (n + h i).divisors, if (∏ i, d i).Coprime Z then
      (∏ i, (μ (d i) : ℝ)) * ∑ j, ∏ l, F j l (log (d l) / log N) else 0) ^ 2 else 0) →
    ∀ i₀, (∑ n ∈ Ioc N (2 * N), if (n + h i₀).Prime then w n else 0) ≤
      (1 + η) * (N / (φ W * log N) *
      ∑ d ∈ Fintype.piFinset fun _ => Icc 1 N, ∑ e ∈ Fintype.piFinset fun _ => Icc 1 N,
      if d i₀ = 1 ∧ e i₀ = 1 ∧ (∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) ∧
        (∏ i, d i * e i).Coprime (W * Z) then
      (∏ i, (μ (d i) : ℝ)) * (∑ j, ∏ l, F j l (log (d l) / log N)) * ((∏ i, (μ (e i) : ℝ)) *
      ∑ j, ∏ l, F j l (log (e l) / log N)) / ∏ i, (φ ((d i).lcm (e i)) : ℝ) else 0) +
      η * (N / W * (W / (φ W * log N)) ^ k) := by
  have hs1 : s ≤ 1 := by linarith
  set Cl : ℝ := m * Mb ^ k with hCldef
  have hCl : 0 ≤ Cl := by positivity
  have hε5 : ε < 1 / 5 := by linarith
  obtain ⟨N1, hN1⟩ := psi_interval_up (η / 2) (by positivity)
  obtain ⟨N2, hN2⟩ := W_facts ε hε0 hε5
  obtain ⟨N2', hN2'⟩ := W_small ε δ hε0 hε
  obtain ⟨N3, hN3⟩ := final_asymp k hk δ hδ0 hδ Cl hCl C hC (max K 0) (le_max_right _ _) η hη
  obtain ⟨N4, hN4⟩ := as_log_ge (max 1 (k / ε + 1))
  refine ⟨max (max N1 N2) (max N3 (max N4 N2')), ?_⟩
  intro N hN Z hZ hBV h b hhN hh hb W hW w hw i₀
  have hNN1 : N1 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNN2 : N2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNN3 : N3 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hNN4 : N4 ≤ N := le_trans (le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _))) hN
  have hNN2' : N2' ≤ N := le_trans (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _))) hN
  obtain ⟨hlogN, hN3r⟩ := hN4 N hNN4
  have hN2'' : 2 ≤ N := by
    have : (2:ℝ) ≤ N := by linarith
    exact_mod_cast this
  have hNr : (1:ℝ) < N := by exact_mod_cast hN2''
  have hN0 : (0:ℝ) < N := by linarith
  set ℓ := log (N:ℝ) with hℓ
  have hℓk : (k:ℝ) < ε * ℓ := by
    have h1 : k / ε + 1 ≤ ℓ := le_trans (le_max_right _ _) hlogN
    have h2 : (k:ℝ) / ε < ℓ := by linarith
    rwa [div_lt_iff₀ hε0, mul_comm] at h2
  have hℓ1 : 1 ≤ ℓ := le_trans (le_max_left _ _) hlogN
  have hℓpos : 0 < ℓ := by linarith
  obtain ⟨hWsf, hWlt, hWpf, hW725⟩ := hN2 N hNN2 Z W hW
  have hWδ := hN2' N hNN2' Z W hW
  obtain ⟨hWpos, -⟩ := W_pos_le ε N Z W hW
  have hφW : (0:ℝ) < φ W := by exact_mod_cast Nat.totient_pos.2 hWpos
  set i0 := i₀
  obtain ⟨M1, hM1, hB1⟩ := hBV W hWsf hWlt hWpf (N + h i0) (by omega) (by have := hhN i0; omega)
  obtain ⟨M2, hM2, hB2⟩ := hBV W hWsf hWlt hWpf (2 * N + h i0) (by omega) (by have := hhN i0; omega)
  set Qset := (range ⌈(N:ℝ) ^ ((1:ℝ) / 2 - δ)⌉₊).filter (fun q => 0 < q ∧ W ∣ q ∧ q.Coprime Z)
    with hQset
  have hMnn : ∀ q ∈ Qset, 0 ≤ M1 q ∧ 0 ≤ M2 q := fun q hq =>
    ⟨(abs_nonneg _).trans (hM1 q hq 1 (Nat.coprime_one_left q)),
      (abs_nonneg _).trans (hM2 q hq 1 (Nat.coprime_one_left q))⟩
  set B := max K 0 * N / (φ W * log N ^ C) with hBdef
  have hden : 0 < (φ W : ℝ) * log N ^ C := mul_pos hφW (Real.rpow_pos_of_pos hℓpos _)
  have hKB : K * N / (φ W * log N ^ C) ≤ B :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hN0.le) hden.le
  set sx : ℝ := ℓ ^ (2 ^ (4 * k + 1) + k + 2) with hsx
  have hspos : 0 < sx := by positivity
  set c : ℝ := 2 * log (3 * N) + 18 with hc
  have hcpos : 0 ≤ c := by
    have : 0 ≤ log (3 * (N:ℝ)) := Real.log_nonneg (by linarith)
    linarith
  have hLge : 0 ≤ ε * log (N:ℝ) := by positivity
  have hErr : ∑ P ∈ Gset F N Z W i0, |Err ε N Z b h i0 W P.1 P.2| ≤
      sx * (2 * B) + (1 / sx) * (c * N / φ W * (1 + log N) ^ (2 ^ (4 * k + 1))) := by
    refine err_sum_bound (Gset F N Z W i0) (fun P => |Err ε N Z b h i0 W P.1 P.2|) W N hWpos Qset
      M1 M2 c B sx hspos hcpos
      (fun P hP => (gset_facts_s F δ s hs hsupp ε N hN2'' Z hZ W hW hWpos hWδ hδ0 i0 P hP).1)
      ?_ ?_ hMnn (hB1.trans hKB) (hB2.trans hKB)
    all_goals
      intro P hP
      have hGf := gset_facts_s F δ s hs hsupp ε N hN2'' Z hZ W hW hWpos hWδ hδ0 i0 P hP
      have hP' := hP
      unfold Gset at hP'
      rw [Finset.mem_filter] at hP'
      obtain ⟨-, ⟨hd0, he0, c1, c2⟩, hld, hle⟩ := hP'
      have hq := hGf.1.2.2.1
      have hpe := pair_err N Z b W ε rfl _ h P.1 P.2 i0 (by omega) (hhN i0) hh hb
        (fun p => mem_P_iff hLge Z p) hW
        (lam_support F s hsupp N Z hN2'' P.1 hld).1 (lam_support F s hsupp N Z hN2'' P.2 hle).1
        hd0 he0 (lam_coprime F N Z P.1 hld) (lam_coprime F N Z P.2 hle) c1
        (Nat.Coprime.coprime_dvd_right (dvd_mul_right W Z) c2) _ rfl hGf.2 _ _
        (hM1 _ hq) (hM2 _ hq)
    · exact hpe.1
    · exact hpe.2
  have hlamCl : ∀ d, |lam F N Z d| ≤ Cl := fun d => lam_abs_le F Mb hM0 hM N Z d
  have hE := expansion_up F s hsupp ε hε0 N hN2'' Z hZ h b hh hb W hW i0 Cl hlamCl
  have hY := upper_Y F s hs1 hsupp ε N hN2'' Z h b i0 w hw
  have hS0 := S_stat_nonneg F ε N Z W hW hℓk i0
  have hfin := hN3 N hNN3 W hWpos hW725
  have hT1 : 0 ≤ (Cl * ((N:ℝ) ^ δ) ^ 2 * 2 ^ k) ^ 2 * (2 * √(3 * (N:ℝ)) * log (3 * (N:ℝ))) := by
    have : 0 ≤ log (3 * (N:ℝ)) := Real.log_nonneg (by linarith)
    positivity
  have hES := mul_le_mul_of_nonneg_left hErr (sq_nonneg Cl)
  have hpsi0 := hN1 N hNN1 (h i0) (hhN i0)
  rw [psi_nat, psi_nat] at hpsi0
  set ψd := psiN (2 * N + h i0) - psiN (N + h i0) with hψd
  have hψd' : ψd ≤ (1 + η / 2) * N := hpsi0
  set S := ∑ d ∈ Fintype.piFinset fun _ => Icc 1 N, ∑ e ∈ Fintype.piFinset fun _ => Icc 1 N,
      if d i0 = 1 ∧ e i0 = 1 ∧ (∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) ∧
        (∏ i, d i * e i).Coprime (W * Z) then
      (∏ i, (μ (d i) : ℝ)) * (∑ j, ∏ l, F j l (log (d l) / log N)) * ((∏ i, (μ (e i) : ℝ)) *
      ∑ j, ∏ l, F j l (log (e l) / log N)) / ∏ i, (φ ((d i).lcm (e i)) : ℝ) else 0 with hSdef
  set Y := ∑ n ∈ Ioc N (2 * N), if (n + h i0).Prime then w n else 0 with hYdef
  set A := (N:ℝ) / W * (W / (φ W * log N)) ^ k with hAdef
  set ES := ∑ P ∈ Gset F N Z W i0, |Err ε N Z b h i0 W P.1 P.2| with hESdef
  have hA0 : 0 ≤ A := by positivity
  have hCE : Cl ^ 2 * ES ≤ η * A := by linarith
  have h1 : ψd / φ W * S ≤ (1 + η / 2) * N / φ W * S := by
    apply mul_le_mul_of_nonneg_right _ hS0
    exact div_le_div_of_nonneg_right hψd' hφW.le
  have h2 : ℓ * Y ≤ (1 + η / 2) * N / φ W * S + η * A := by linarith
  have h3 : Y ≤ ((1 + η / 2) * N / φ W * S + η * A) / ℓ := by
    rw [le_div_iff₀ hℓpos]; linarith
  have h4 : ((1 + η / 2) * N / φ W * S + η * A) / ℓ =
      (1 + η / 2) * (N / (φ W * ℓ) * S) + η * A / ℓ := by
    field_simp
  have h5 : η * A / ℓ ≤ η * A := div_le_self (by positivity) hℓ1
  have h6 : (1 + η / 2) * (N / (φ W * ℓ) * S) ≤ (1 + η) * (N / (φ W * ℓ) * S) := by
    apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  linarith

end T2U


-- ===== from BfmL44 =====

open Filter Real Finset MeasureTheory
open scoped Classical Nat ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius

namespace L44

/-- Banks-Freiberg-Maynard, Lemma 4.4 (after Polymath8b), 1/[d,e] form, for one pair of
product weights `prod_l F l` and `prod_l G l` with support in the simplex `sum t <= 1`. -/
def H1 : Prop :=
∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (F G : ι → ℝ → ℝ),
(∀ l, ContDiff ℝ (⊤ : ℕ∞) (F l) ∧ HasCompactSupport (F l) ∧
  ContDiff ℝ (⊤ : ℕ∞) (G l) ∧ HasCompactSupport (G l)) →
(∀ t : ι → ℝ, (∀ l, 0 ≤ t l) → (∏ l, F l (t l) ≠ 0 ∨ ∏ l, G l (t l) ≠ 0) → ∑ l, t l ≤ 1) →
∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ Z : ℕ,
(Z = 1 ∨ (Z.Prime ∧ c * log (log (N:ℝ)) ≤ (Z:ℝ))) →
∀ W : ℕ, W = ∏ p ∈ (range (⌊ε * log N⌋₊ + 1)).filter (fun p => p.Prime ∧ p ≠ Z), p →
|(∑ d ∈ Fintype.piFinset fun _ : ι => Icc 1 N, ∑ e ∈ Fintype.piFinset fun _ : ι => Icc 1 N,
if (∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) ∧ (∏ i, d i * e i).Coprime (W * Z) then
(∏ i, (μ (d i) : ℝ)) * (∏ l, F l (log (d l) / log N)) * ((∏ i, (μ (e i) : ℝ)) *
∏ l, G l (log (e l) / log N)) / ∏ i, ((d i).lcm (e i) : ℝ) else 0) -
(∏ l, ∫ t in Set.Ici (0:ℝ), deriv (F l) t * deriv (G l) t) *
(W / (φ W * log N)) ^ Fintype.card ι| ≤ η * (W / (φ W * log N)) ^ Fintype.card ι

/-- Banks-Freiberg-Maynard, Lemma 4.4 (after Polymath8b), phi([d,e]) form: the same
asymptotic with the denominators [d,e] replaced by phi([d,e]). -/
def H2 : Prop :=
∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (F G : ι → ℝ → ℝ),
(∀ l, ContDiff ℝ (⊤ : ℕ∞) (F l) ∧ HasCompactSupport (F l) ∧
  ContDiff ℝ (⊤ : ℕ∞) (G l) ∧ HasCompactSupport (G l)) →
(∀ t : ι → ℝ, (∀ l, 0 ≤ t l) → (∏ l, F l (t l) ≠ 0 ∨ ∏ l, G l (t l) ≠ 0) → ∑ l, t l ≤ 1) →
∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ Z : ℕ,
(Z = 1 ∨ (Z.Prime ∧ c * log (log (N:ℝ)) ≤ (Z:ℝ))) →
∀ W : ℕ, W = ∏ p ∈ (range (⌊ε * log N⌋₊ + 1)).filter (fun p => p.Prime ∧ p ≠ Z), p →
|(∑ d ∈ Fintype.piFinset fun _ : ι => Icc 1 N, ∑ e ∈ Fintype.piFinset fun _ : ι => Icc 1 N,
if (∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) ∧ (∏ i, d i * e i).Coprime (W * Z) then
(∏ i, (μ (d i) : ℝ)) * (∏ l, F l (log (d l) / log N)) * ((∏ i, (μ (e i) : ℝ)) *
∏ l, G l (log (e l) / log N)) / ∏ i, (φ ((d i).lcm (e i)) : ℝ) else 0) -
(∏ l, ∫ t in Set.Ici (0:ℝ), deriv (F l) t * deriv (G l) t) *
(W / (φ W * log N)) ^ Fintype.card ι| ≤ η * (W / (φ W * log N)) ^ Fintype.card ι

end L44

namespace L44R

/-- Fourier-Laplace representation of a smooth compactly supported function: with
`g x = e^x f x` a Schwartz function, `f x = int eta(xi) e^{-(1 + i xi) x} d xi` for all real `x`,
with `eta` (a rescaled Fourier transform of `g`) continuous and rapidly decreasing. -/
def H1 : Prop :=
∀ f : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
∃ η : ℝ → ℂ, Continuous η ∧ (∀ A : ℕ, Integrable (fun ξ : ℝ => (1 + |ξ|) ^ A * ‖η ξ‖)) ∧
∀ x : ℝ, ((f x : ℂ) = ∫ ξ : ℝ, η ξ * Complex.exp (-(1 + ξ * Complex.I) * x)) ∧
(((deriv f x : ℝ) : ℂ) = -∫ ξ : ℝ, η ξ * (1 + ξ * Complex.I) * Complex.exp (-(1 + ξ * Complex.I) * x))

/-- Euler-product kernel estimate (Polymath8b, Section 4): for `Re s = Re t = 1/log N` the
product over the primes `p < X` coprime to `W Z` of the local factors
`1 + r_p sum_l (-p^{-s_l} - p^{-t_l} + p^{-s_l-t_l})`, with `r_p = 1/p + O(1/p^2)`, is at most
`(1 + log N)^{6k}`, and equals `(W/phi(W))^k prod_l s_l t_l/(s_l+t_l) (1 + o(1))` for
`|s_l|, |t_l| <= 2/sqrt(log N)`, uniformly. -/
def H2 : Prop :=
∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ (ι : Type) [Fintype ι], ∀ δ : ℝ, 0 < δ →
∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ Z : ℕ, (Z = 1 ∨ (Z.Prime ∧ c * log (log (N:ℝ)) ≤ (Z:ℝ))) →
∀ W : ℕ, W = ∏ p ∈ (range (⌊ε * log N⌋₊ + 1)).filter (fun p => p.Prime ∧ p ≠ Z), p →
∀ X : ℕ, (N:ℝ) ^ log (N:ℝ) ≤ X → ∀ r : ℕ → ℝ, (∀ p : ℕ, p.Prime → |r p - 1 / p| ≤ 2 / p ^ 2) →
∀ s t : ι → ℂ, (∀ l, (s l).re = 1 / log N ∧ (t l).re = 1 / log N) →
‖∏ p ∈ (range X).filter (fun p => p.Prime ∧ p.Coprime (W * Z)), (1 + (r p : ℂ) *
  ∑ l, (-(p:ℂ) ^ (-s l) - (p:ℂ) ^ (-t l) + (p:ℂ) ^ (-(s l + t l))))‖ ≤
  (1 + log N) ^ (6 * Fintype.card ι) ∧
((∀ l, ‖s l‖ ≤ 2 / √(log N) ∧ ‖t l‖ ≤ 2 / √(log N)) →
‖(∏ p ∈ (range X).filter (fun p => p.Prime ∧ p.Coprime (W * Z)), (1 + (r p : ℂ) *
  ∑ l, (-(p:ℂ) ^ (-s l) - (p:ℂ) ^ (-t l) + (p:ℂ) ^ (-(s l + t l))))) -
  ((W:ℂ) / (φ W : ℂ)) ^ Fintype.card ι * ∏ l, s l * t l / (s l + t l)‖ ≤
  δ * ((W:ℝ) / (φ W : ℝ)) ^ Fintype.card ι * ∏ l, ‖s l * t l / (s l + t l)‖)


section FourierRep
open FourierTransform
open scoped ContDiff

lemma one_add_pow_le (t : ℝ) (ht : 0 ≤ t) (A : ℕ) : (1 + t) ^ A ≤ 2 ^ A * (1 + t ^ A) := by
  rcases le_total t 1 with h | h
  · calc (1 + t) ^ A ≤ 2 ^ A := pow_le_pow_left₀ (by linarith) (by linarith) A
      _ ≤ 2 ^ A * (1 + t ^ A) := by
        have : 0 ≤ t ^ A := pow_nonneg ht A
        nlinarith [pow_pos (two_pos : (0:ℝ) < 2) A]
  · calc (1 + t) ^ A ≤ (2 * t) ^ A := pow_le_pow_left₀ (by linarith) (by linarith) A
      _ = 2 ^ A * t ^ A := mul_pow _ _ _
      _ ≤ 2 ^ A * (1 + t ^ A) := by
        have := pow_pos (two_pos : (0:ℝ) < 2) A
        nlinarith

lemma schwartz_weight (F : SchwartzMap ℝ ℂ) (A : ℕ) :
    Integrable (fun y : ℝ => (1 + |y|) ^ A * ‖F y‖) := by
  have h1 := F.integrable_pow_mul volume 0
  have h2 := F.integrable_pow_mul volume A
  refine ((h1.add h2).const_mul (2 ^ A)).mono' ?_ ?_
  · exact (by fun_prop : Continuous (fun y : ℝ => (1 + |y|) ^ A * ‖F y‖)).aestronglyMeasurable
  · filter_upwards with y
    rw [Real.norm_of_nonneg (by positivity)]
    simp only [Pi.add_apply, pow_zero, one_mul, Real.norm_eq_abs]
    have := one_add_pow_le |y| (abs_nonneg y) A
    have h0 : 0 ≤ ‖F y‖ := norm_nonneg _
    nlinarith

lemma cov (F : ℝ → ℂ) (x : ℝ) :
    ∫ ξ : ℝ, (2 * (π : ℂ))⁻¹ * F (-(2 * π)⁻¹ * ξ) * Complex.exp (-(1 + ξ * Complex.I) * x) =
      Complex.exp (-x) * 𝓕⁻ F x := by
  rw [Real.fourierInv_eq', ← integral_const_mul]
  set g : ℝ → ℂ := fun v => (2 * (π : ℂ))⁻¹ * (Complex.exp (-x) *
        Complex.exp (↑(2 * π * inner ℝ v x) * Complex.I) • F v) with hg
  have hpt : ∀ ξ : ℝ, (2 * (π : ℂ))⁻¹ * F (-(2 * π)⁻¹ * ξ) *
      Complex.exp (-(1 + ξ * Complex.I) * x) = g (-(2 * π)⁻¹ * ξ) := by
    intro ξ
    have e : Complex.exp (-(1 + ξ * Complex.I) * x) = Complex.exp (-x) *
        Complex.exp (↑(2 * π * inner ℝ (-(2 * π)⁻¹ * ξ) x) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      simp only [RCLike.inner_apply, conj_trivial]
      have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      push_cast
      field_simp
      ring
    simp only [hg, e, smul_eq_mul]
    ring
  simp_rw [hpt]
  rw [Measure.integral_comp_mul_left g, hg, integral_const_mul, Complex.real_smul]
  have hp : |(-(2 * π)⁻¹)⁻¹| = 2 * π := by
    rw [inv_neg, inv_inv, abs_neg, abs_of_pos (by positivity)]
  rw [hp, ← mul_assoc]
  have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  convert one_mul _
  push_cast
  field_simp

theorem H1_holds : H1 := by
  intro f hf hcs
  set g : ℝ → ℂ := fun x => Complex.exp (x : ℂ) * (f x : ℂ) with hg
  have hgs : ContDiff ℝ ∞ g := by
    have h1 : ContDiff ℝ ∞ (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
    have h2 : ContDiff ℝ ∞ (fun x : ℝ => (f x : ℂ)) := Complex.ofRealCLM.contDiff.comp hf
    exact ((Complex.contDiff_exp (𝕜 := ℝ)).comp h1).mul h2
  have hgc : HasCompactSupport g := by
    have : HasCompactSupport (fun x : ℝ => (f x : ℂ)) := hcs.comp_left Complex.ofReal_zero
    exact this.mul_left
  have hdg : ∀ x : ℝ, HasDerivAt g (Complex.exp (x : ℂ) * ((f x : ℂ) + ((deriv f x : ℝ) : ℂ))) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => Complex.exp (x : ℂ)) (Complex.exp (x : ℂ)) x := by
      simpa using (hasDerivAt_id x).ofReal_comp.cexp
    have h2 : HasDerivAt (fun x : ℝ => (f x : ℂ)) ((deriv f x : ℝ) : ℂ) x :=
      ((hf.differentiable (by simp)) x).hasDerivAt.ofReal_comp
    rw [mul_add]
    exact h1.mul h2
  have hgs' : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.1 hgs).2
  let G := hgc.toSchwartzMap hgs
  let G1 := hgc.deriv.toSchwartzMap hgs'
  let FG : SchwartzMap ℝ ℂ := 𝓕 G
  let FG1 : SchwartzMap ℝ ℂ := 𝓕 G1
  have hGinv : ∀ x, 𝓕⁻ (⇑FG) x = g x := by
    intro x
    rw [← SchwartzMap.fourierInv_coe, fourierInv_fourier_eq]
    rfl
  have hF : ∀ y, FG y = 𝓕 g y := fun y => by rw [SchwartzMap.fourier_coe]; rfl
  have hF1 : ∀ y : ℝ, FG1 y = (2 * π * Complex.I * y) • 𝓕 g y := by
    intro y
    rw [SchwartzMap.fourier_coe]
    have := Real.fourier_deriv (f := g) G.integrable (hgs.differentiable (by simp)) G1.integrable
    change 𝓕 (deriv g) y = _
    rw [this]
  let H : SchwartzMap ℝ ℂ := FG1 - FG
  have hHinv : ∀ x, 𝓕⁻ (⇑H) x = deriv g x - g x := by
    intro x
    rw [← SchwartzMap.fourierInv_coe, show H = FG1 + -FG from sub_eq_add_neg _ _,
      fourierInv_add, fourierInv_neg, fourierInv_fourier_eq, fourierInv_fourier_eq]
    simp only [add_apply, neg_apply]
    rw [← sub_eq_add_neg]
    rfl
  have hexp : ∀ x : ℝ, Complex.exp (-(x : ℂ)) * Complex.exp (x : ℂ) = 1 := by
    intro x
    rw [← Complex.exp_add]
    simp
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  set η := fun ξ : ℝ => (2 * (π : ℂ))⁻¹ * FG (-(2 * π)⁻¹ * ξ) with hη
  have hηc : Continuous η :=
    continuous_const.mul (FG.continuous.comp (continuous_const.mul continuous_id))
  refine ⟨η, hηc, ?_, ?_⟩
  · intro A
    have hc : (-(2 * π)⁻¹ : ℝ) ≠ 0 := neg_ne_zero.2 (inv_ne_zero (by positivity))
    have hi := ((schwartz_weight FG A).comp_mul_left' hc).const_mul ((2 * π) ^ A * (2 * π)⁻¹)
    refine hi.mono' ?_ ?_
    · exact (by fun_prop : Continuous (fun ξ : ℝ => (1 + |ξ|) ^ A * ‖η ξ‖)).aestronglyMeasurable
    · filter_upwards with ξ
      rw [Real.norm_of_nonneg (by positivity)]
      have hn : ‖(2 * (π : ℂ))⁻¹‖ = (2 * π)⁻¹ := by
        rw [norm_inv, show (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      simp only [hη, norm_mul, hn]
      have hab : |-(2 * π)⁻¹ * ξ| = (2 * π)⁻¹ * |ξ| := by
        rw [abs_mul, abs_neg, abs_inv, abs_of_pos (by positivity)]
      have key : (1 + |ξ|) ^ A ≤ (2 * π) ^ A * (1 + |-(2 * π)⁻¹ * ξ|) ^ A := by
        rw [← mul_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ A
        rw [hab, mul_add, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, mul_one]
        have := Real.pi_gt_three
        linarith
      have hN : 0 ≤ (2 * π)⁻¹ * ‖FG (-(2 * π)⁻¹ * ξ)‖ := by positivity
      calc (1 + |ξ|) ^ A * ((2 * π)⁻¹ * ‖FG (-(2 * π)⁻¹ * ξ)‖)
          ≤ (2 * π) ^ A * (1 + |-(2 * π)⁻¹ * ξ|) ^ A * ((2 * π)⁻¹ * ‖FG (-(2 * π)⁻¹ * ξ)‖) :=
            mul_le_mul_of_nonneg_right key hN
        _ = _ := by ring
  · intro x
    constructor
    · rw [hη, cov (⇑FG) x, hGinv, hg]
      simp only
      rw [← mul_assoc, hexp, one_mul]
    · have hpt : ∀ ξ : ℝ, η ξ * (1 + ξ * Complex.I) * Complex.exp (-(1 + ξ * Complex.I) * x) =
          -((2 * (π : ℂ))⁻¹ * H (-(2 * π)⁻¹ * ξ) * Complex.exp (-(1 + ξ * Complex.I) * x)) := by
        intro ξ
        simp only [hη, H, sub_apply, hF1, hF, smul_eq_mul]
        push_cast
        field_simp
        ring
      simp_rw [hpt, integral_neg, neg_neg]
      rw [cov (⇑H) x, hHinv, (hdg x).deriv, hg]
      simp only
      linear_combination (-(↑(f x) + ↑(deriv f x)) : ℂ) * hexp x + (f x : ℂ) * hexp x

end FourierRep

section Kernel

-- from kernel_A1.lean

/-- Telescoping bound: n^(-(1+sig)) <= ((n-1)^(-sig) - n^(-sig)) / sig for n >= 2. -/
lemma A1_rpow_bound (σ : ℝ) (hσ : 0 < σ) (n : ℕ) (hn : 2 ≤ n) :
    (n:ℝ) ^ (-(1+σ)) ≤ (((n:ℝ) - 1) ^ (-σ) - (n:ℝ) ^ (-σ)) / σ := by
  have h2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hb : (0:ℝ) < n := by linarith
  have ha : (0:ℝ) < (n:ℝ) - 1 := by linarith
  have key : ((n:ℝ) - 1) ^ (-σ) =
      (n:ℝ) ^ (-σ) * Real.exp (σ * Real.log ((n:ℝ) / ((n:ℝ) - 1))) := by
    rw [Real.rpow_def_of_pos ha, Real.rpow_def_of_pos hb, ← Real.exp_add,
      Real.log_div hb.ne' ha.ne']
    congr 1; ring
  have hlog : 1 - ((n:ℝ) / ((n:ℝ) - 1))⁻¹ ≤ Real.log ((n:ℝ) / ((n:ℝ) - 1)) :=
    Real.one_sub_inv_le_log_of_pos (by positivity)
  have hinv : 1 - ((n:ℝ) / ((n:ℝ) - 1))⁻¹ = 1 / n := by
    field_simp; ring
  rw [hinv] at hlog
  have hexp : 1 + σ * (1 / n) ≤ Real.exp (σ * Real.log ((n:ℝ) / ((n:ℝ) - 1))) := by
    have := Real.add_one_le_exp (σ * Real.log ((n:ℝ) / ((n:ℝ) - 1)))
    have := mul_le_mul_of_nonneg_left hlog hσ.le
    linarith
  have hx : (n:ℝ) ^ (-(1+σ)) = (n:ℝ) ^ (-σ) * (1 / n) := by
    rw [neg_add, Real.rpow_add hb, Real.rpow_neg_one]; ring
  rw [le_div_iff₀ hσ, key, hx]
  have hpos : 0 < (n:ℝ) ^ (-σ) := Real.rpow_pos_of_pos hb _
  have := mul_le_mul_of_nonneg_left hexp hpos.le
  nlinarith

lemma A1_partial2 (σ : ℝ) (hσ : 0 < σ) (K : ℕ) :
    ∑ i ∈ range (K + 2), (i:ℝ) ^ (-(1+σ)) ≤ 1 + (1 - ((K:ℝ) + 1) ^ (-σ)) / σ := by
  induction K with
  | zero =>
    have h0 : (0:ℝ) ^ (-(1+σ)) = 0 := Real.zero_rpow (by linarith)
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.cast_zero, Nat.cast_one, h0, Real.one_rpow, zero_add, sub_self, zero_div,
      add_zero]
    norm_num
  | succ K ih =>
    rw [Finset.sum_range_succ]
    have hb := A1_rpow_bound σ hσ (K + 2) (by omega)
    have e1 : ((K + 2 : ℕ) : ℝ) - 1 = (K:ℝ) + 1 := by push_cast; ring
    have e2 : ((K + 2 : ℕ) : ℝ) = ((K + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [e1] at hb
    rw [← e2]
    have : (1 - ((K:ℝ) + 1) ^ (-σ)) / σ + (((K:ℝ) + 1) ^ (-σ) - ((K + 2 : ℕ) : ℝ) ^ (-σ)) / σ
        = (1 - ((K + 2 : ℕ) : ℝ) ^ (-σ)) / σ := by
      field_simp; ring
    linarith

lemma A1_tsum_le (σ : ℝ) (hσ : 0 < σ) :
    ∑' n : ℕ, (n:ℝ) ^ (-(1+σ)) ≤ 1 + 1 / σ := by
  apply Real.tsum_le_of_sum_range_le
  · intro n; positivity
  · intro K
    have hsub : ∑ i ∈ range K, (i:ℝ) ^ (-(1+σ)) ≤ ∑ i ∈ range (K + 2), (i:ℝ) ^ (-(1+σ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega))
        (fun i _ _ => by positivity)
    have h := A1_partial2 σ hσ K
    have hnn : 0 ≤ ((K:ℝ) + 1) ^ (-σ) := by positivity
    have : (1 - ((K:ℝ) + 1) ^ (-σ)) / σ ≤ 1 / σ := by
      apply div_le_div_of_nonneg_right _ hσ.le; linarith
    linarith

/-- The multiplicative function n -> n^(-(1+sig)). -/
noncomputable def A1_f (σ : ℝ) : ℕ →* ℝ where
  toFun n := (n:ℝ) ^ (-(1+σ))
  map_one' := by simp
  map_mul' a b := by
    push_cast
    exact Real.mul_rpow (by positivity) (by positivity)

lemma A1_euler_le (σ : ℝ) (hσ : 0 < σ) (M : ℕ) :
    ∏ p ∈ M.primesBelow, (1 - (p:ℝ) ^ (-(1+σ)))⁻¹ ≤ 1 + 1 / σ := by
  have hsum : Summable (A1_f σ) := by
    show Summable (fun n : ℕ => (n:ℝ) ^ (-(1+σ)))
    exact Real.summable_nat_rpow.mpr (by linarith)
  have h := EulerProduct.prod_primesBelow_geometric_eq_tsum_smoothNumbers hsum M
  have h' : ∏ p ∈ M.primesBelow, (1 - (p:ℝ) ^ (-(1+σ)))⁻¹
      = ∑' m : M.smoothNumbers, (m:ℝ) ^ (-(1+σ)) := h
  rw [h']
  calc ∑' m : M.smoothNumbers, (m:ℝ) ^ (-(1+σ))
      ≤ ∑' n : ℕ, (n:ℝ) ^ (-(1+σ)) :=
        Summable.tsum_subtype_le (fun n : ℕ => (n:ℝ) ^ (-(1+σ))) _ (fun n => by positivity) hsum
    _ ≤ 1 + 1 / σ := A1_tsum_le σ hσ

/-- Bound on a single factor. -/
lemma A1_factor {ι : Type} [Fintype ι] (σ : ℝ) (hσ : 0 < σ) (p : ℕ) (hp : p.Prime)
    (r : ℝ) (hr : |r - 1 / p| ≤ 2 / p ^ 2) (s t : ι → ℂ)
    (hst : ∀ l, (s l).re = σ ∧ (t l).re = σ) :
    ‖1 + (r : ℂ) * ∑ l, (-(p:ℂ) ^ (-s l) - (p:ℂ) ^ (-t l) + (p:ℂ) ^ (-(s l + t l)))‖ ≤
      ((1 - (p:ℝ) ^ (-(1+σ)))⁻¹) ^ (6 * Fintype.card ι) := by
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0:ℝ) < p := by linarith
  have hp1 : (1:ℝ) ≤ p := by linarith
  have hpn : 0 < p := hp.pos
  set y := (p:ℝ) ^ (-σ) with hy
  have hy0 : 0 ≤ y := by positivity
  -- each term bound
  have hterm : ∀ l, ‖(-(p:ℂ) ^ (-s l) - (p:ℂ) ^ (-t l) + (p:ℂ) ^ (-(s l + t l)))‖ ≤ 3 * y := by
    intro l
    obtain ⟨h1, h2⟩ := hst l
    have n1 : ‖(p:ℂ) ^ (-s l)‖ = y := by
      rw [Complex.norm_natCast_cpow_of_pos hpn]; simp [h1, hy]
    have n2 : ‖(p:ℂ) ^ (-t l)‖ = y := by
      rw [Complex.norm_natCast_cpow_of_pos hpn]; simp [h2, hy]
    have n3 : ‖(p:ℂ) ^ (-(s l + t l))‖ ≤ y := by
      rw [Complex.norm_natCast_cpow_of_pos hpn]
      simp only [Complex.neg_re, Complex.add_re, h1, h2]
      exact Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
    calc ‖(-(p:ℂ) ^ (-s l) - (p:ℂ) ^ (-t l) + (p:ℂ) ^ (-(s l + t l)))‖
        ≤ ‖-(p:ℂ) ^ (-s l) - (p:ℂ) ^ (-t l)‖ + ‖(p:ℂ) ^ (-(s l + t l))‖ := norm_add_le _ _
      _ ≤ (‖-(p:ℂ) ^ (-s l)‖ + ‖(p:ℂ) ^ (-t l)‖) + ‖(p:ℂ) ^ (-(s l + t l))‖ := by
          gcongr; exact norm_sub_le _ _
      _ ≤ 3 * y := by rw [norm_neg, n1, n2]; linarith
  have hsumb : ‖∑ l, (-(p:ℂ) ^ (-s l) - (p:ℂ) ^ (-t l) + (p:ℂ) ^ (-(s l + t l)))‖
      ≤ Fintype.card ι * (3 * y) := by
    calc _ ≤ ∑ l, ‖(-(p:ℂ) ^ (-s l) - (p:ℂ) ^ (-t l) + (p:ℂ) ^ (-(s l + t l)))‖ := norm_sum_le _ _
      _ ≤ ∑ _l : ι, 3 * y := Finset.sum_le_sum (fun l _ => hterm l)
      _ = Fintype.card ι * (3 * y) := by simp [Finset.card_univ]
  have hr' : |r| ≤ 2 / p := by
    have h1 : |r| ≤ |r - 1 / p| + |1 / (p:ℝ)| := by
      have := abs_add_le (r - 1 / p) (1 / p); simpa using this
    have h3 : |1 / (p:ℝ)| = 1 / p := abs_of_pos (by positivity)
    have h4 : 2 / (p:ℝ) ^ 2 ≤ 1 / p := by
      rw [div_le_div_iff₀ (by positivity) hp0]; nlinarith
    have h5 : 2 / (p:ℝ) = 1 / p + 1 / p := by ring
    linarith
  set x := (p:ℝ) ^ (-(1+σ)) with hx
  have hxy : x = y / p := by
    rw [hx, hy, neg_add, Real.rpow_add hp0, Real.rpow_neg_one]; field_simp
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
  have hstep1 : ‖1 + (r : ℂ) * ∑ l, (-(p:ℂ) ^ (-s l) - (p:ℂ) ^ (-t l) + (p:ℂ) ^ (-(s l + t l)))‖
      ≤ 1 + ((6 * Fintype.card ι : ℕ) : ℝ) * x := by
    calc _ ≤ ‖(1:ℂ)‖ + ‖(r : ℂ) * ∑ l, (-(p:ℂ) ^ (-s l) - (p:ℂ) ^ (-t l) + (p:ℂ) ^ (-(s l + t l)))‖ :=
          norm_add_le _ _
      _ = 1 + |r| * ‖∑ l, (-(p:ℂ) ^ (-s l) - (p:ℂ) ^ (-t l) + (p:ℂ) ^ (-(s l + t l)))‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_one]
      _ ≤ 1 + (2 / p) * (Fintype.card ι * (3 * y)) := by
          gcongr
      _ = 1 + ((6 * Fintype.card ι : ℕ) : ℝ) * x := by
          rw [hxy]; push_cast; field_simp; ring
  have hstep2 : 1 + ((6 * Fintype.card ι : ℕ) : ℝ) * x ≤ (1 + x) ^ (6 * Fintype.card ι) :=
    one_add_mul_le_pow (by linarith) _
  have hstep3 : 1 + x ≤ (1 - x)⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ (by linarith)]
    nlinarith
  calc _ ≤ (1 + x) ^ (6 * Fintype.card ι) := hstep1.trans hstep2
    _ ≤ ((1 - x)⁻¹) ^ (6 * Fintype.card ι) := by gcongr

theorem kpartI {ι : Type} [Fintype ι] (N : ℕ) (hN : 2 ≤ N) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) (r : ℕ → ℝ) (hr : ∀ p : ℕ, p.Prime → |r p - 1 / p| ≤ 2 / p ^ 2)
    (s t : ι → ℂ) (hst : ∀ l, (s l).re = 1 / log N ∧ (t l).re = 1 / log N) :
    ‖∏ p ∈ S, (1 + (r p : ℂ) *
      ∑ l, (-(p:ℂ) ^ (-s l) - (p:ℂ) ^ (-t l) + (p:ℂ) ^ (-(s l + t l))))‖ ≤
      (1 + log N) ^ (6 * Fintype.card ι) := by
  have hL : 0 < log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  set σ := 1 / log N with hσdef
  have hσ : 0 < σ := by positivity
  set M := S.sup id + 1
  have hsub : S ⊆ M.primesBelow := by
    intro p hp
    rw [Nat.mem_primesBelow]
    refine ⟨?_, hS p hp⟩
    have : id p ≤ S.sup id := Finset.le_sup hp
    simp only [id] at this
    omega
  have hone : ∀ p ∈ M.primesBelow, 1 ≤ (1 - (p:ℝ) ^ (-(1+σ)))⁻¹ := by
    intro p hp
    have hpp := (Nat.mem_primesBelow.mp hp).2
    have hp2 : (1:ℝ) < p := by exact_mod_cast hpp.one_lt
    have hx1 : (p:ℝ) ^ (-(1+σ)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp2 (by linarith)
    have hx0 : 0 ≤ (p:ℝ) ^ (-(1+σ)) := by positivity
    rw [one_le_inv₀ (by linarith)]; linarith
  have hσL : 1 + 1 / σ = 1 + log N := by rw [hσdef]; field_simp
  rw [norm_prod]
  calc ∏ p ∈ S, ‖1 + (r p : ℂ) *
        ∑ l, (-(p:ℂ) ^ (-s l) - (p:ℂ) ^ (-t l) + (p:ℂ) ^ (-(s l + t l)))‖
      ≤ ∏ p ∈ S, ((1 - (p:ℝ) ^ (-(1+σ)))⁻¹) ^ (6 * Fintype.card ι) := by
        apply Finset.prod_le_prod (fun p _ => norm_nonneg _)
        intro p hp
        exact A1_factor σ hσ p (hS p hp) (r p) (hr p (hS p hp)) s t hst
    _ = (∏ p ∈ S, (1 - (p:ℝ) ^ (-(1+σ)))⁻¹) ^ (6 * Fintype.card ι) := Finset.prod_pow _ _ _
    _ ≤ (∏ p ∈ M.primesBelow, (1 - (p:ℝ) ^ (-(1+σ)))⁻¹) ^ (6 * Fintype.card ι) := by
        gcongr ?_ ^ _
        · apply Finset.prod_nonneg
          intro p hp
          exact le_trans zero_le_one (hone p (hsub hp))
        · exact Finset.prod_le_prod_of_subset_of_one_le hsub
            (fun p hp => le_trans zero_le_one (hone p (hsub hp))) (fun p hp _ => hone p hp)
    _ ≤ (1 + 1 / σ) ^ (6 * Fintype.card ι) := by
        gcongr ?_ ^ _
        · apply Finset.prod_nonneg
          intro p hp
          exact le_trans zero_le_one (hone p hp)
        · exact A1_euler_le σ hσ M
    _ = (1 + log N) ^ (6 * Fintype.card ι) := by rw [hσL]


-- from kernel_B.lean

theorem B_prod_sub {ι : Type} (t : Finset ι) (f : ι → ℂ) :
    ‖∏ i ∈ t, (1 + f i) - 1 - ∑ i ∈ t, f i‖ ≤
      Real.exp (∑ i ∈ t, ‖f i‖) - 1 - ∑ i ∈ t, ‖f i‖ := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha IH =>
    have h1 := Finset.norm_prod_one_add_sub_one_le t f
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, Real.exp_add,
      show (1 + f a) * ∏ i ∈ t, (1 + f i) - 1 - (f a + ∑ i ∈ t, f i) =
        (∏ i ∈ t, (1 + f i) - 1 - ∑ i ∈ t, f i) + f a * (∏ i ∈ t, (1 + f i) - 1) by ring]
    refine (norm_add_le_of_le IH (norm_mul_le _ _)).trans ?_
    have h2 : ‖f a‖ * ‖∏ i ∈ t, (1 + f i) - 1‖ ≤ ‖f a‖ * (Real.exp (∑ i ∈ t, ‖f i‖) - 1) :=
      mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    have h3 := Real.add_one_le_exp ‖f a‖
    have h4 := Real.exp_pos (∑ i ∈ t, ‖f i‖)
    nlinarith [mul_le_mul_of_nonneg_left h3 h4.le]

theorem B_factor (p : ℕ) (hp : 2 ≤ p) (x y : ℂ) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖(1 - x / p) * (1 - y / p) / (1 - x * y / p) - 1 - (-x - y + x * y) / p‖ ≤ 8 / (p:ℝ) ^ 2 ∧
    ‖(1 - x / p) * (1 - y / p) / (1 - x * y / p) - 1‖ ≤ 7 / (p:ℝ) := by
  have hpR : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0:ℝ) < p := by linarith
  have hpC : (p:ℂ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  have hnp : ‖(p:ℂ)‖ = p := by simp
  have hq : ‖x * y / p‖ ≤ 1 / p := by
    rw [norm_div, norm_mul, hnp]
    apply div_le_div_of_nonneg_right _ hp0.le
    nlinarith [norm_nonneg x, norm_nonneg y]
  have hden : 1 / 2 ≤ ‖1 - x * y / p‖ := by
    have := norm_sub_norm_le (1:ℂ) (x * y / p)
    rw [norm_one] at this
    have : 1 / (p:ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hp0 (by norm_num)]; linarith
    linarith
  have hden0 : (1 - x * y / p) ≠ 0 := by
    intro h; rw [h, norm_zero] at hden; norm_num at hden
  have key : (1 - x / p) * (1 - y / p) / (1 - x * y / p) - 1 - (-x - y + x * y) / p =
      (x * y * (1 - x) * (1 - y) / (p:ℂ) ^ 2) / (1 - x * y / p) := by
    rw [eq_div_iff hden0, sub_mul, sub_mul, div_mul_cancel₀ _ hden0]
    field_simp
    ring
  have hR : ‖x * y * (1 - x) * (1 - y) / (p:ℂ) ^ 2‖ ≤ 4 / (p:ℝ) ^ 2 := by
    rw [norm_div, norm_pow, hnp, norm_mul, norm_mul, norm_mul]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h1 : ‖1 - x‖ ≤ 2 := by
      calc ‖1 - x‖ ≤ ‖(1:ℂ)‖ + ‖x‖ := norm_sub_le _ _
        _ ≤ 2 := by rw [norm_one]; linarith
    have h2 : ‖1 - y‖ ≤ 2 := by
      calc ‖1 - y‖ ≤ ‖(1:ℂ)‖ + ‖y‖ := norm_sub_le _ _
        _ ≤ 2 := by rw [norm_one]; linarith
    have a1 : ‖x‖ * ‖y‖ ≤ 1 := by nlinarith [norm_nonneg x, norm_nonneg y]
    have a2 : ‖x‖ * ‖y‖ * ‖1 - x‖ ≤ 2 := by
      nlinarith [norm_nonneg x, norm_nonneg y, norm_nonneg (1 - x), mul_nonneg (norm_nonneg x) (norm_nonneg y)]
    nlinarith [norm_nonneg (1 - y), mul_nonneg (mul_nonneg (norm_nonneg x) (norm_nonneg y)) (norm_nonneg (1 - x))]
  have hrho : ‖(1 - x / p) * (1 - y / p) / (1 - x * y / p) - 1 - (-x - y + x * y) / p‖ ≤
      8 / (p:ℝ) ^ 2 := by
    rw [key, norm_div]
    rw [div_le_iff₀ (by linarith)]
    calc _ ≤ 4 / (p:ℝ) ^ 2 := hR
      _ = 8 / (p:ℝ) ^ 2 * (1 / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hden (by positivity)
  refine ⟨hrho, ?_⟩
  have hv : ‖(-x - y + x * y) / (p:ℂ)‖ ≤ 3 / p := by
    rw [norm_div, hnp]
    apply div_le_div_of_nonneg_right _ hp0.le
    calc ‖-x - y + x * y‖ ≤ ‖-x - y‖ + ‖x * y‖ := norm_add_le _ _
      _ ≤ ‖-x‖ + ‖y‖ + ‖x * y‖ := by gcongr; exact norm_sub_le _ _
      _ ≤ 3 := by
        rw [norm_neg, norm_mul]; nlinarith [norm_nonneg x, norm_nonneg y]
  have e : (1 - x / p) * (1 - y / p) / (1 - x * y / p) - 1 =
      ((1 - x / p) * (1 - y / p) / (1 - x * y / p) - 1 - (-x - y + x * y) / p) +
        (-x - y + x * y) / p := by ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have : 8 / (p:ℝ) ^ 2 ≤ 4 / p := by
    rw [div_le_div_iff₀ (by positivity) hp0]; nlinarith
  have : 3 / (p:ℝ) + 4 / p = 7 / p := by ring
  linarith

theorem B_vbound (x y : ℂ) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖-x - y + x * y‖ ≤ 3 := by
  calc ‖-x - y + x * y‖ ≤ ‖-x - y‖ + ‖x * y‖ := norm_add_le _ _
    _ ≤ ‖-x‖ + ‖y‖ + ‖x * y‖ := by gcongr; exact norm_sub_le _ _
    _ ≤ 3 := by
      rw [norm_neg, norm_mul]; nlinarith [norm_nonneg x, norm_nonneg y]

theorem klocal {ι : Type} [Fintype ι] (p : ℕ) (hp : 2 ≤ p) (hpk : 28 * Fintype.card ι ≤ p)
    (r : ℝ) (hr : |r - 1 / p| ≤ 2 / p ^ 2) (x y : ι → ℂ)
    (hx : ∀ l, ‖x l‖ ≤ 1) (hy : ∀ l, ‖y l‖ ≤ 1) :
    ‖(1 + (r:ℂ) * ∑ l, (-x l - y l + x l * y l)) -
        ∏ l, ((1 - x l / p) * (1 - y l / p) / (1 - x l * y l / p))‖ ≤
      63 * (Fintype.card ι : ℝ) ^ 2 / (p:ℝ) ^ 2 ∧
    1 / 2 ≤ ‖∏ l, ((1 - x l / p) * (1 - y l / p) / (1 - x l * y l / p))‖ := by
  set k := Fintype.card ι with hk
  have hpR : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0:ℝ) < p := by linarith
  have hkp : 28 * (k:ℝ) ≤ p := by exact_mod_cast hpk
  have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
  set v : ι → ℂ := fun l => -x l - y l + x l * y l with hv
  set z : ι → ℂ := fun l => (1 - x l / p) * (1 - y l / p) / (1 - x l * y l / p) - 1 with hz
  set rho : ι → ℂ := fun l => z l - v l / p with hrho
  have hprod : ∏ l, ((1 - x l / p) * (1 - y l / p) / (1 - x l * y l / p)) = ∏ l, (1 + z l) := by
    apply Finset.prod_congr rfl; intro l _; simp [hz]
  rw [hprod]
  have hzb : ∀ l, ‖z l‖ ≤ 7 / p := fun l => (B_factor p hp (x l) (y l) (hx l) (hy l)).2
  have hrb : ∀ l, ‖rho l‖ ≤ 8 / (p:ℝ) ^ 2 := fun l => (B_factor p hp (x l) (y l) (hx l) (hy l)).1
  have hvb : ∀ l, ‖v l‖ ≤ 3 := fun l => B_vbound (x l) (y l) (hx l) (hy l)
  set m := ∑ l, ‖z l‖ with hm
  have hm0 : 0 ≤ m := Finset.sum_nonneg (fun l _ => norm_nonneg _)
  have hm1 : m ≤ k * (7 / p) := by
    calc m ≤ ∑ _l : ι, (7 / (p:ℝ)) := Finset.sum_le_sum (fun l _ => hzb l)
      _ = _ := by simp [hk]
  have hm2 : k * (7 / (p:ℝ)) ≤ 1 / 4 := by
    rw [mul_div_assoc', div_le_div_iff₀ hp0 (by norm_num)]; linarith
  have hE : ‖∏ l, (1 + z l) - 1 - ∑ l, z l‖ ≤ m ^ 2 := by
    refine (B_prod_sub Finset.univ z).trans ?_
    have := Real.abs_exp_sub_one_sub_id_le (x := m) (by rw [abs_of_nonneg hm0]; linarith)
    exact (abs_le.mp this).2
  have hP1 : ‖∏ l, (1 + z l) - 1‖ ≤ m + m ^ 2 := by
    have : ∏ l, (1 + z l) - 1 = (∏ l, (1 + z l) - 1 - ∑ l, z l) + ∑ l, z l := by ring
    rw [this]
    refine (norm_add_le _ _).trans ?_
    have := norm_sum_le Finset.univ z
    linarith
  refine ⟨?_, ?_⟩
  · have hid : (1 + (r:ℂ) * ∑ l, v l) - ∏ l, (1 + z l) =
        -(∏ l, (1 + z l) - 1 - ∑ l, z l) - ∑ l, rho l + (((r - 1 / p : ℝ)) : ℂ) * ∑ l, v l := by
      have : ∑ l, rho l = ∑ l, z l - (∑ l, v l) / p := by
        simp only [hrho]; rw [Finset.sum_sub_distrib, Finset.sum_div]
      rw [this]; push_cast; ring
    rw [hid]
    have hs1 : ‖∑ l, rho l‖ ≤ k * (8 / (p:ℝ) ^ 2) := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ l, ‖rho l‖ ≤ ∑ _l : ι, (8 / (p:ℝ) ^ 2) := Finset.sum_le_sum (fun l _ => hrb l)
        _ = _ := by simp [hk]
    have hs2 : ‖∑ l, v l‖ ≤ k * 3 := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ l, ‖v l‖ ≤ ∑ _l : ι, (3:ℝ) := Finset.sum_le_sum (fun l _ => hvb l)
        _ = _ := by simp [hk]
    have hs3 : ‖(((r - 1 / p : ℝ)) : ℂ) * ∑ l, v l‖ ≤ 2 / (p:ℝ) ^ 2 * (k * 3) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul hr hs2 (norm_nonneg _) (by positivity)
    have hmsq : m ^ 2 ≤ (k * (7 / (p:ℝ))) ^ 2 := pow_le_pow_left₀ hm0 hm1 2
    have hkk : (k:ℝ) ≤ (k:ℝ) ^ 2 := by
      rcases Nat.eq_zero_or_pos k with h | h
      · simp [h]
      · have : (1:ℝ) ≤ k := by exact_mod_cast h
        nlinarith
    calc ‖-(∏ l, (1 + z l) - 1 - ∑ l, z l) - ∑ l, rho l + (((r - 1 / p : ℝ)) : ℂ) * ∑ l, v l‖
        ≤ ‖-(∏ l, (1 + z l) - 1 - ∑ l, z l)‖ + ‖∑ l, rho l‖ +
            ‖(((r - 1 / p : ℝ)) : ℂ) * ∑ l, v l‖ := by
          refine (norm_add_le _ _).trans ?_
          gcongr
          exact norm_sub_le _ _
      _ ≤ (k * (7 / (p:ℝ))) ^ 2 + k * (8 / (p:ℝ) ^ 2) + 2 / (p:ℝ) ^ 2 * (k * 3) := by
          rw [norm_neg]; linarith
      _ = (49 * (k:ℝ) ^ 2 + 14 * k) / (p:ℝ) ^ 2 := by field_simp; ring
      _ ≤ 63 * (k:ℝ) ^ 2 / (p:ℝ) ^ 2 := by
          apply div_le_div_of_nonneg_right _ (by positivity); linarith
  · have h := norm_sub_norm_le (1:ℂ) (1 - ∏ l, (1 + z l))
    rw [norm_one, sub_sub_cancel, norm_sub_rev] at h
    have : m + m ^ 2 ≤ 1 / 2 := by nlinarith
    linarith


-- from kernel_C.lean

theorem C_logdivsqrt : Tendsto (fun x : ℝ => log x / √x) atTop (nhds 0) := by
  have := (isLittleO_log_rpow_atTop (r := 1/2) (by norm_num)).tendsto_div_nhds_zero
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with x hx
  rw [Real.sqrt_eq_rpow]

theorem C_logsqdivsqrt : Tendsto (fun x : ℝ => log x ^ 2 / √x) atTop (nhds 0) := by
  have := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with x hx
  rw [Real.sqrt_eq_rpow, Real.rpow_two]

/-- The tail bound for the X conjunct. -/
theorem C_tail (N : ℕ) (hN2 : (2:ℝ) ≤ N) (hL1 : 1 ≤ log (N:ℝ)) (X : ℕ)
    (hX : (N:ℝ) ^ log (N:ℝ) ≤ X) :
    Real.exp (2 * ((X:ℝ) - 1) ^ (-(1 / log (N:ℝ))) / (1 / log (N:ℝ))) - 1 ≤
      Real.exp (4 * log (N:ℝ) / N) - 1 := by
  set L := log (N:ℝ) with hLdef
  have hNpos : (0:ℝ) < N := by linarith
  have hLpos : 0 < L := by linarith
  have hNL : (N:ℝ) ≤ (N:ℝ) ^ L := by
    calc (N:ℝ) = (N:ℝ) ^ (1:ℝ) := (Real.rpow_one _).symm
      _ ≤ (N:ℝ) ^ L := Real.rpow_le_rpow_of_exponent_le (by linarith) hL1
  have hX2 : (2:ℝ) ≤ X := by linarith
  have hhalf : (N:ℝ) ^ L / 2 ≤ (X:ℝ) - 1 := by linarith
  have hpow_pos : 0 < (N:ℝ) ^ L / 2 := by
    have : 0 < (N:ℝ) ^ L := Real.rpow_pos_of_pos hNpos _
    linarith
  have hlog : L * L - log 2 ≤ log ((X:ℝ) - 1) := by
    have h1 := Real.log_le_log hpow_pos hhalf
    rw [Real.log_div (ne_of_gt (Real.rpow_pos_of_pos hNpos _)) (by norm_num),
      Real.log_rpow hNpos] at h1
    linarith
  have hneg : -(1 / L) ≤ 0 := by
    have : 0 < 1 / L := by positivity
    linarith
  have hexp : log ((X:ℝ) - 1) * (-(1 / L)) ≤ log 2 - L := by
    have h1 : log ((X:ℝ) - 1) * (-(1 / L)) ≤ (L * L - log 2) * (-(1 / L)) :=
      mul_le_mul_of_nonpos_right hlog hneg
    have h2 : (L * L - log 2) * (-(1 / L)) = -L + log 2 / L := by
      field_simp
      ring
    have h3 : log 2 / L ≤ log 2 := div_le_self (Real.log_nonneg (by norm_num)) hL1
    linarith
  have hrp : ((X:ℝ) - 1) ^ (-(1 / L)) ≤ 2 / N := by
    rw [Real.rpow_def_of_pos (by linarith)]
    calc Real.exp (log ((X:ℝ) - 1) * (-(1 / L))) ≤ Real.exp (log 2 - L) :=
          Real.exp_le_exp.mpr hexp
      _ = 2 / N := by
          rw [Real.exp_sub, Real.exp_log (by norm_num), hLdef, Real.exp_log hNpos]
  have hmain : 2 * ((X:ℝ) - 1) ^ (-(1 / L)) / (1 / L) ≤ 4 * L / N := by
    rw [div_div_eq_mul_div, div_one]
    calc 2 * ((X:ℝ) - 1) ^ (-(1 / L)) * L ≤ 2 * (2 / N) * L := by
          apply mul_le_mul_of_nonneg_right _ hLpos.le
          linarith
      _ = 4 * L / N := by ring
  linarith [Real.exp_le_exp.mpr hmain]

theorem kasymp (c ε : ℝ) (hc : 0 < c) (hε : 0 < ε) (k : ℕ) (C : ℝ) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop,
      2 ≤ N ∧ 1 ≤ log (N:ℝ) ∧ 28 * k ≤ ⌊ε * log (N:ℝ)⌋₊ ∧ 2 ≤ ⌊ε * log (N:ℝ)⌋₊ ∧
      2 / √(log (N:ℝ)) ≤ 1 / 4 ∧ C * (4 / √(log (N:ℝ))) ≤ 1 / 100 ∧
      Real.exp (4 * log (N:ℝ) / N) - 1 ≤ 1 / 100 ∧
      4 * log (log (N:ℝ)) / √(log (N:ℝ)) ≤ 1 / 100 ∧ 0 ≤ log (log (N:ℝ)) ∧
      16 ≤ c * log (log (N:ℝ)) ∧
      (∀ X : ℕ, (N:ℝ) ^ log (N:ℝ) ≤ X → ⌊ε * log (N:ℝ)⌋₊ < X ∧ 2 ≤ X ∧
        Real.exp (2 * ((X:ℝ) - 1) ^ (-(1 / log (N:ℝ))) / (1 / log (N:ℝ))) - 1 ≤
          Real.exp (4 * log (N:ℝ) / N) - 1) ∧
      (1 + (Real.exp (252 * (k:ℝ) ^ 2 / (⌊ε * log (N:ℝ)⌋₊ + 1)) - 1)) *
        ((1 + 10 * ((Real.exp (4 * log (N:ℝ) / N) - 1) + C * (4 / √(log (N:ℝ))))) *
          (Real.exp (16 * (4 * log (log (N:ℝ)) / √(log (N:ℝ))) * (1 + log (log (N:ℝ)))) *
            (1 + 8 / (c * log (log (N:ℝ)))))) ^ k - 1 ≤ δ := by
  have hN : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hL : Tendsto (fun N : ℕ => log (N:ℝ)) atTop atTop := Real.tendsto_log_atTop.comp hN
  have hLL : Tendsto (fun N : ℕ => log (log (N:ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hL
  have hS : Tendsto (fun N : ℕ => √(log (N:ℝ))) atTop atTop := Real.tendsto_sqrt_atTop.comp hL
  have hW : Tendsto (fun N : ℕ => ⌊ε * log (N:ℝ)⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (hL.const_mul_atTop hε)
  have hWr : Tendsto (fun N : ℕ => ((⌊ε * log (N:ℝ)⌋₊ : ℕ) : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.comp hW)
  have hLN : Tendsto (fun N : ℕ => log (N:ℝ) / N) atTop (nhds 0) :=
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp hN
  have hE : Tendsto (fun N : ℕ => Real.exp (4 * log (N:ℝ) / N) - 1) atTop (nhds 0) := by
    have h1 : Tendsto (fun N : ℕ => 4 * (log (N:ℝ) / N)) atTop (nhds (4 * 0)) :=
      hLN.const_mul 4
    have h2 := (h1.rexp).sub_const 1
    rw [mul_zero, Real.exp_zero, sub_self] at h2
    refine h2.congr ?_
    intro N
    simp only [mul_div_assoc]
  have hEL : Tendsto (fun N : ℕ => ε * (log (N:ℝ) / N)) atTop (nhds 0) := by
    simpa using hLN.const_mul ε
  have hT2 : Tendsto (fun N : ℕ => 2 / √(log (N:ℝ))) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hS
  have hT4 : Tendsto (fun N : ℕ => 4 / √(log (N:ℝ))) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hS
  have hA : Tendsto (fun N : ℕ => log (log (N:ℝ)) / √(log (N:ℝ))) atTop (nhds 0) :=
    C_logdivsqrt.comp hL
  have hB : Tendsto (fun N : ℕ => log (log (N:ℝ)) ^ 2 / √(log (N:ℝ))) atTop (nhds 0) :=
    C_logsqdivsqrt.comp hL
  have hA4 : Tendsto (fun N : ℕ => 4 * log (log (N:ℝ)) / √(log (N:ℝ))) atTop (nhds 0) := by
    have := hA.const_mul 4
    rw [mul_zero] at this
    refine this.congr ?_
    intro N
    simp only [mul_div_assoc]
  have hP : Tendsto (fun N : ℕ => 16 * (4 * log (log (N:ℝ)) / √(log (N:ℝ))) *
      (1 + log (log (N:ℝ)))) atTop (nhds 0) := by
    have := (hA.const_mul 64).add (hB.const_mul 64)
    rw [mul_zero, add_zero] at this
    refine this.congr ?_
    intro N
    ring
  have hQ : Tendsto (fun N : ℕ => 8 / (c * log (log (N:ℝ)))) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (hLL.const_mul_atTop hc)
  have hR : Tendsto (fun N : ℕ => 252 * (k:ℝ) ^ 2 / (((⌊ε * log (N:ℝ)⌋₊ : ℕ) : ℝ) + 1))
      atTop (nhds 0) := tendsto_const_nhds.div_atTop hWr
  have hbig := (((tendsto_const_nhds (x := (1:ℝ))).add (hR.rexp.sub_const 1)).mul
    ((((tendsto_const_nhds (x := (1:ℝ))).add ((hE.add (hT4.const_mul C)).const_mul 10)).mul
      (hP.rexp.mul ((tendsto_const_nhds (x := (1:ℝ))).add hQ))).pow k)).sub_const 1
  simp only [Real.exp_zero, sub_self, add_zero, mul_zero, mul_one, one_pow] at hbig
  have hlast := hbig.eventually (Iic_mem_nhds hδ)
  have e1 := hL.eventually_ge_atTop 1
  have e2 := hW.eventually_ge_atTop (28 * k)
  have e3 := hW.eventually_ge_atTop 2
  have e4 := hT2.eventually (Iic_mem_nhds (by norm_num : (0:ℝ) < 1 / 4))
  have e5 := (hT4.const_mul C).eventually
    (Iic_mem_nhds (by rw [mul_zero]; norm_num : C * (0:ℝ) < 1 / 100))
  have e6 := hE.eventually (Iic_mem_nhds (by norm_num : (0:ℝ) < 1 / 100))
  have e7 := hA4.eventually (Iic_mem_nhds (by norm_num : (0:ℝ) < 1 / 100))
  have e8 := hLL.eventually_ge_atTop 0
  have e9 := (hLL.const_mul_atTop hc).eventually_ge_atTop 16
  have e10 := hEL.eventually (Iio_mem_nhds (by norm_num : (0:ℝ) < 1))
  filter_upwards [eventually_ge_atTop 2, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, hlast]
    with N h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  refine ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, ?_, h11⟩
  intro X hX
  have hN2 : (2:ℝ) ≤ N := by exact_mod_cast h0
  have hNpos : (0:ℝ) < N := by linarith
  have hNL : (N:ℝ) ≤ (N:ℝ) ^ log (N:ℝ) := by
    calc (N:ℝ) = (N:ℝ) ^ (1:ℝ) := (Real.rpow_one _).symm
      _ ≤ (N:ℝ) ^ log (N:ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) h1
  refine ⟨?_, ?_, C_tail N hN2 h1 X hX⟩
  · have hlt : ε * log (N:ℝ) < N := by
      have h10' : ε * (log (N:ℝ) / N) < 1 := h10
      rw [mul_div_assoc', div_lt_one hNpos] at h10'
      exact h10'
    have hfl : (⌊ε * log (N:ℝ)⌋₊ : ℝ) ≤ ε * log (N:ℝ) :=
      Nat.floor_le (by positivity)
    exact_mod_cast (show (⌊ε * log (N:ℝ)⌋₊ : ℝ) < X by linarith)
  · exact_mod_cast (show (2:ℝ) ≤ X by linarith)


-- from kernel_D.lean

theorem D_rel {ι : Type*} (s : Finset ι) (f g h : ι → ℂ) (c : ι → ℝ)
    (hf : ∀ i ∈ s, f i = g i * (1 + h i)) (hc : ∀ i ∈ s, ‖h i‖ ≤ c i) :
    ‖∏ i ∈ s, f i - ∏ i ∈ s, g i‖ ≤ (Real.exp (∑ i ∈ s, c i) - 1) * ‖∏ i ∈ s, g i‖ := by
  rw [prod_congr rfl hf, prod_mul_distrib,
    show (∏ i ∈ s, g i) * (∏ i ∈ s, (1 + h i)) - ∏ i ∈ s, g i =
      (∏ i ∈ s, g i) * ((∏ i ∈ s, (1 + h i)) - 1) by ring, norm_mul, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  refine (Finset.norm_prod_one_add_sub_one_le s h).trans ?_
  gcongr with i hi
  exact hc i hi

theorem D_core (a b c : ℂ) (δ : ℝ) (hδ : δ ≤ 1 / 16)
    (ha : ‖a‖ ≤ δ) (hb : ‖b‖ ≤ δ) (hc : ‖c‖ ≤ δ) :
    ‖(1 + c) / ((1 + a) * (1 + b)) - 1‖ ≤ 8 * δ := by
  have hδ0 : 0 ≤ δ := (norm_nonneg a).trans ha
  have h1a : 1 - δ ≤ ‖1 + a‖ := by
    have := norm_sub_norm_le (1:ℂ) (-a)
    rw [norm_one, norm_neg, sub_neg_eq_add] at this; linarith
  have h1b : 1 - δ ≤ ‖1 + b‖ := by
    have := norm_sub_norm_le (1:ℂ) (-b)
    rw [norm_one, norm_neg, sub_neg_eq_add] at this; linarith
  have hpos : 0 < (1 - δ) * (1 - δ) := by nlinarith
  have hden : (1 - δ) * (1 - δ) ≤ ‖(1 + a) * (1 + b)‖ := by
    rw [norm_mul]; exact mul_le_mul h1a h1b (by linarith) (norm_nonneg _)
  have hne : (1 + a) * (1 + b) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hden; linarith
  rw [div_sub_one hne, norm_div,
    show 1 + c - (1 + a) * (1 + b) = c - a - b - a * b by ring]
  have hnum : ‖c - a - b - a * b‖ ≤ 3 * δ + δ * δ := by
    have e1 := norm_sub_le (c - a - b) (a * b)
    have e2 := norm_sub_le (c - a) b
    have e3 := norm_sub_le c a
    have e4 : ‖a * b‖ ≤ δ * δ := by
      rw [norm_mul]; exact mul_le_mul ha hb (norm_nonneg _) hδ0
    linarith
  rw [div_le_iff₀ (lt_of_lt_of_le hpos hden)]
  calc ‖c - a - b - a * b‖ ≤ 3 * δ + δ * δ := hnum
    _ ≤ 8 * δ * ((1 - δ) * (1 - δ)) := by nlinarith
    _ ≤ 8 * δ * ‖(1 + a) * (1 + b)‖ := by gcongr

theorem D_combine (M G1 G2 : ℂ) (E b : ℝ) (hE : 1 ≤ E) (_hb : 0 ≤ b)
    (h1 : ‖G1 - M‖ ≤ (E - 1) * ‖M‖) (h2 : ‖G2 - 1‖ ≤ b) :
    ‖G1 * G2 - M‖ ≤ (E * (1 + b) - 1) * ‖M‖ := by
  rw [show G1 * G2 - M = (G1 - M) + M * (G2 - 1) + (G1 - M) * (G2 - 1) by ring]
  have e1 := norm_add_le ((G1 - M) + M * (G2 - 1)) ((G1 - M) * (G2 - 1))
  have e2 := norm_add_le (G1 - M) (M * (G2 - 1))
  have e3 : ‖M * (G2 - 1)‖ ≤ ‖M‖ * b := by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
  have e4 : ‖(G1 - M) * (G2 - 1)‖ ≤ (E - 1) * ‖M‖ * b := by
    rw [norm_mul]; exact mul_le_mul h1 h2 (norm_nonneg _)
      (mul_nonneg (by linarith) (norm_nonneg _))
  nlinarith

theorem D_totient (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    φ (∏ p ∈ S, p) = ∏ p ∈ S, (p - 1) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha IH =>
    have hS' : ∀ p ∈ S, p.Prime := fun p hp => hS p (mem_insert_of_mem hp)
    have hpa : a.Prime := hS a (mem_insert_self a S)
    rw [prod_insert ha, prod_insert ha, Nat.totient_mul, Nat.totient_prime hpa, IH hS']
    apply Nat.Coprime.prod_right
    intro q hq
    rw [Nat.coprime_primes hpa (hS' q hq)]
    rintro rfl; exact ha hq

theorem D_WphiW (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ((∏ p ∈ S, p : ℕ) : ℂ) / (φ (∏ p ∈ S, p) : ℂ) = ∏ p ∈ S, ((p:ℂ) / ((p:ℂ) - 1)) := by
  rw [D_totient S hS, prod_div_distrib]
  push_cast
  congr 1
  apply prod_congr rfl
  intro p hp
  rw [Nat.cast_sub (hS p hp).one_le, Nat.cast_one]

theorem D_zbound (p w : ℕ) (hp : 1 ≤ p) (hpw : p ≤ w) (u : ℂ) (τ : ℝ)
    (h : ‖u‖ * Real.log w ≤ τ) (h1 : τ ≤ 1) :
    ‖(p:ℂ) ^ (-u) - 1‖ ≤ 2 * τ := by
  have hp0 : (p:ℂ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  rw [Complex.cpow_def_of_ne_zero hp0]
  have hlog : Complex.log (p:ℂ) = ((Real.log p : ℝ) : ℂ) := by
    have := Complex.ofReal_log (Nat.cast_nonneg (α := ℝ) p)
    rw [Complex.ofReal_natCast] at this; exact this.symm
  have hlp : 0 ≤ Real.log p := Real.log_natCast_nonneg p
  have hlw : Real.log p ≤ Real.log w :=
    Real.log_le_log (by exact_mod_cast hp) (by exact_mod_cast hpw)
  have hn : ‖Complex.log (p:ℂ) * -u‖ ≤ τ := by
    rw [hlog, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hlp]
    nlinarith [norm_nonneg u]
  exact (Complex.norm_exp_sub_one_le (hn.trans h1)).trans (by linarith)

theorem D_Zbound (Z : ℕ) (hZ : 1 ≤ Z) (u : ℂ) (hu : 0 ≤ u.re) :
    ‖(Z:ℂ) ^ (-u) / Z‖ ≤ 1 / (Z:ℝ) := by
  rw [norm_div, Complex.norm_natCast_cpow_of_pos (by omega), Complex.norm_natCast]
  have hZ1 : (1:ℝ) ≤ Z := by exact_mod_cast hZ
  apply div_le_div_of_nonneg_right _ (by linarith)
  apply Real.rpow_le_one_of_one_le_of_nonpos hZ1
  simp [hu]

theorem D_harm (S : Finset ℕ) (w : ℕ) (hS : ∀ p ∈ S, 2 ≤ p ∧ p ≤ w) :
    ∑ p ∈ S, 1 / ((p:ℝ) - 1) ≤ 1 + Real.log w := by
  have e1 : ∑ p ∈ S, 1 / ((p:ℝ) - 1) = ∑ p ∈ S, (fun n : ℕ => 1 / ((n:ℝ) + 1)) (p - 2) := by
    apply sum_congr rfl
    intro p hp
    have := (hS p hp).1
    simp only
    rw [Nat.cast_sub this]; push_cast; ring_nf
  rw [e1, ← sum_image (g := fun p => p - 2) (f := fun n : ℕ => 1 / ((n:ℝ) + 1))]
  · calc ∑ n ∈ S.image (fun p : ℕ => p - 2), 1 / (((n:ℕ):ℝ) + 1)
        ≤ ∑ n ∈ range w, 1 / ((n:ℝ) + 1) := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro n hn
            rw [mem_image] at hn
            obtain ⟨p, hp, rfl⟩ := hn
            have := hS p hp
            rw [mem_range]; omega
          · intro n _ _; positivity
      _ = (harmonic w : ℝ) := by
          simp [harmonic]
      _ ≤ 1 + Real.log w := harmonic_le_one_add_log w
  · intro x hx y hy hxy
    have := hS x hx; have := hS y hy
    simp only at hxy; omega

theorem D_kmul (k x y z : ℂ) (hk : k ≠ 0) :
    (k * z) / ((k * x) * (k * y)) = (1 / k) * (z / (x * y)) := by
  rw [mul_mul_mul_comm, mul_div_mul_comm]
  congr 1
  field_simp

theorem D_normsub1 (p : ℕ) (hp : 2 ≤ p) : ‖(p:ℂ) - 1‖ = (p:ℝ) - 1 := by
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  rw [show (p:ℂ) - 1 = (((p:ℝ) - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
    Real.norm_of_nonneg (by linarith)]

theorem D_ratioS (p w : ℕ) (hp : 2 ≤ p) (hpw : p ≤ w) (s t : ℂ) (τ : ℝ) (_hτ0 : 0 ≤ τ)
    (hτs : ‖s‖ * Real.log w ≤ τ) (hτt : ‖t‖ * Real.log w ≤ τ) (hτst : ‖s + t‖ * Real.log w ≤ τ)
    (hτ1 : τ ≤ 1 / 100) :
    ∃ η : ℂ, (1 - (p:ℂ) ^ (-(s + t)) / p) / ((1 - (p:ℂ) ^ (-s) / p) * (1 - (p:ℂ) ^ (-t) / p)) =
      ((p:ℂ) / ((p:ℂ) - 1)) * (1 + η) ∧ ‖η‖ ≤ 16 * τ / ((p:ℝ) - 1) := by
  have hpR : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hq0 : (p:ℂ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  have hq1 : (p:ℂ) - 1 ≠ 0 := by
    intro h
    have h2 := D_normsub1 p hp
    rw [h, norm_zero] at h2; linarith
  have hk : ((p:ℂ) - 1) / p ≠ 0 := div_ne_zero hq1 hq0
  have hid : ∀ u : ℂ, 1 - (p:ℂ) ^ (-u) / p =
      (((p:ℂ) - 1) / p) * (1 + (1 - (p:ℂ) ^ (-u)) / ((p:ℂ) - 1)) := by
    intro u; field_simp; ring
  have hd : ∀ u : ℂ, ‖u‖ * Real.log w ≤ τ →
      ‖(1 - (p:ℂ) ^ (-u)) / ((p:ℂ) - 1)‖ ≤ 2 * τ / ((p:ℝ) - 1) := by
    intro u hu
    rw [norm_div, D_normsub1 p hp, norm_sub_rev]
    apply div_le_div_of_nonneg_right _ (by linarith)
    exact D_zbound p w (by omega) hpw u τ hu (by linarith)
  have hδ : 2 * τ / ((p:ℝ) - 1) ≤ 1 / 16 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  refine ⟨(1 + (1 - (p:ℂ) ^ (-(s + t))) / ((p:ℂ) - 1)) /
      ((1 + (1 - (p:ℂ) ^ (-s)) / ((p:ℂ) - 1)) * (1 + (1 - (p:ℂ) ^ (-t)) / ((p:ℂ) - 1))) - 1, ?_, ?_⟩
  · rw [hid (s + t), hid s, hid t, D_kmul _ _ _ _ hk, one_div_div]
    ring
  · refine (D_core _ _ _ _ hδ (hd s hτs) (hd t hτt) (hd (s + t) hτst)).trans (le_of_eq ?_)
    ring

theorem D_ratioZ (Z : ℕ) (hZ : 16 ≤ Z) (s t : ℂ) (hs : 0 ≤ s.re) (ht : 0 ≤ t.re) :
    ‖(1 - (Z:ℂ) ^ (-(s + t)) / Z) / ((1 - (Z:ℂ) ^ (-s) / Z) * (1 - (Z:ℂ) ^ (-t) / Z)) - 1‖ ≤
      8 / (Z:ℝ) := by
  have hZR : (16:ℝ) ≤ Z := by exact_mod_cast hZ
  have hst : 0 ≤ (s + t).re := by rw [Complex.add_re]; linarith
  have hδ : 1 / (Z:ℝ) ≤ 1 / 16 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have h := D_core (-((Z:ℂ) ^ (-s) / Z)) (-((Z:ℂ) ^ (-t) / Z)) (-((Z:ℂ) ^ (-(s + t)) / Z))
    (1 / (Z:ℝ)) hδ (by rw [norm_neg]; exact D_Zbound Z (by omega) s hs)
    (by rw [norm_neg]; exact D_Zbound Z (by omega) t ht)
    (by rw [norm_neg]; exact D_Zbound Z (by omega) (s + t) hst)
  simp only [← sub_eq_add_neg] at h
  refine h.trans (le_of_eq ?_)
  ring

theorem D_filter_eq (Z w W X : ℕ) (hZ : Z = 1 ∨ (Z.Prime ∧ 16 ≤ Z))
    (hW : W = ∏ p ∈ (range (w + 1)).filter (fun p => p.Prime ∧ p ≠ Z), p) (hwX : w < X) :
    ((range X).filter (fun p => p.Prime ∧ ¬ p.Coprime (W * Z))).filter (fun p => ¬ p = Z) =
      (range (w + 1)).filter (fun p => p.Prime ∧ p ≠ Z) := by
  ext p
  simp only [mem_filter, mem_range]
  constructor
  · rintro ⟨⟨_, hp, hnc⟩, hpZ⟩
    refine ⟨?_, hp, hpZ⟩
    rw [← Nat.Prime.dvd_iff_not_coprime hp] at hnc
    rcases (Nat.Prime.dvd_mul hp).1 hnc with h | h
    · rw [hW] at h
      obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 h
      rw [mem_filter, mem_range] at hq
      have := (Nat.prime_dvd_prime_iff_eq hp hq.2.1).1 hpq
      omega
    · exfalso
      rcases hZ with rfl | ⟨hZp, _⟩
      · exact hp.one_lt.ne' (Nat.dvd_one.1 h)
      · exact hpZ ((Nat.prime_dvd_prime_iff_eq hp hZp).1 h)
  · rintro ⟨hpw, hp, hpZ⟩
    refine ⟨⟨by omega, hp, ?_⟩, hpZ⟩
    rw [← Nat.Prime.dvd_iff_not_coprime hp]
    apply Dvd.dvd.mul_right
    rw [hW]
    apply dvd_prod_of_mem
    rw [mem_filter, mem_range]; exact ⟨hpw, hp, hpZ⟩

theorem kHpart (Z w W X : ℕ) (hZ : Z = 1 ∨ (Z.Prime ∧ 16 ≤ Z))
    (hW : W = ∏ p ∈ (range (w + 1)).filter (fun p => p.Prime ∧ p ≠ Z), p) (hwX : w < X)
    (s t : ℂ) (hs : 0 ≤ s.re) (ht : 0 ≤ t.re) (τ : ℝ)
    (hτs : ‖s‖ * Real.log w ≤ τ) (hτt : ‖t‖ * Real.log w ≤ τ) (hτst : ‖s + t‖ * Real.log w ≤ τ)
    (hτ1 : τ ≤ 1 / 100) :
    ‖(∏ p ∈ (range X).filter (fun p => p.Prime ∧ ¬ p.Coprime (W * Z)), (1 - (p:ℂ) ^ (-(s + t)) / p)) /
        ((∏ p ∈ (range X).filter (fun p => p.Prime ∧ ¬ p.Coprime (W * Z)), (1 - (p:ℂ) ^ (-s) / p)) *
         (∏ p ∈ (range X).filter (fun p => p.Prime ∧ ¬ p.Coprime (W * Z)), (1 - (p:ℂ) ^ (-t) / p))) -
        (W:ℂ) / (φ W : ℂ)‖ ≤
      (Real.exp (16 * τ * (1 + Real.log w)) * (1 + (if Z.Prime then 8 / (Z:ℝ) else 0)) - 1) *
        ‖(W:ℂ) / (φ W : ℂ)‖ := by
  have hτ0 : 0 ≤ τ := le_trans (mul_nonneg (norm_nonneg _) (Real.log_natCast_nonneg w)) hτs
  have hQS := D_filter_eq Z w W X hZ hW hwX
  rw [← prod_mul_distrib, ← prod_div_distrib,
    ← prod_filter_mul_prod_filter_not _ (fun p => ¬ p = Z), hQS]
  set S := (range (w + 1)).filter (fun p => p.Prime ∧ p ≠ Z) with hS
  have hSprime : ∀ p ∈ S, p.Prime := fun p hp => (mem_filter.1 hp).2.1
  have hSw : ∀ p ∈ S, 2 ≤ p ∧ p ≤ w := by
    intro p hp
    rw [hS, mem_filter, mem_range] at hp
    exact ⟨hp.2.1.two_le, by omega⟩
  have hM : (W:ℂ) / (φ W : ℂ) = ∏ p ∈ S, ((p:ℂ) / ((p:ℂ) - 1)) := by
    rw [hW]; exact D_WphiW S hSprime
  have hb0 : 0 ≤ (if Z.Prime then 8 / (Z:ℝ) else 0) := by
    split_ifs <;> positivity
  apply D_combine _ _ _ _ _ (Real.one_le_exp (by positivity)) hb0
  · rw [hM]
    have hex := fun p (hp : p ∈ S) =>
      D_ratioS p w (hSw p hp).1 (hSw p hp).2 s t τ hτ0 hτs hτt hτst hτ1
    choose! η hη1 hη2 using hex
    refine (D_rel S _ (fun p => (p:ℂ) / ((p:ℂ) - 1)) η (fun p => 16 * τ / ((p:ℝ) - 1))
      hη1 hη2).trans ?_
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    gcongr
    calc ∑ p ∈ S, 16 * τ / ((p:ℝ) - 1) = 16 * τ * ∑ p ∈ S, 1 / ((p:ℝ) - 1) := by
          rw [mul_sum]; apply sum_congr rfl; intro p _; ring
      _ ≤ 16 * τ * (1 + Real.log w) := by
          gcongr
          exact D_harm S w hSw
  · have hT : ∀ p ∈ ((range X).filter (fun p => p.Prime ∧ ¬ p.Coprime (W * Z))).filter
        (fun p => ¬ ¬ p = Z), p = Z ∧ p.Prime := by
      intro p hp
      simp only [mem_filter, not_not] at hp
      exact ⟨hp.2, hp.1.2.1⟩
    have hsub : ((range X).filter (fun p => p.Prime ∧ ¬ p.Coprime (W * Z))).filter
        (fun p => ¬ ¬ p = Z) ⊆ {Z} := fun p hp => mem_singleton.2 (hT p hp).1
    rcases subset_singleton_iff.1 hsub with h | h
    · rw [h, prod_empty, sub_self, norm_zero]; exact hb0
    · have hZT : Z ∈ ((range X).filter (fun p => p.Prime ∧ ¬ p.Coprime (W * Z))).filter
          (fun p => ¬ ¬ p = Z) := by rw [h]; exact mem_singleton_self Z
      have hZp := (hT Z hZT).2
      have hZ16 : 16 ≤ Z := by
        rcases hZ with rfl | ⟨_, h16⟩
        · exact absurd hZp Nat.not_prime_one
        · exact h16
      rw [h, prod_singleton, if_pos hZp]
      exact D_ratioZ Z hZ16 s t hs ht


-- from kernel_E.lean

lemma A2_rpow_bound (σ : ℝ) (hσ : 0 < σ) (n : ℝ) (hn : 2 ≤ n) :
    n ^ (-1 - σ) ≤ ((n - 1) ^ (-σ) - n ^ (-σ)) / σ := by
  have hn0 : 0 < n := by linarith
  have hn1 : 0 < n - 1 := by linarith
  have hlog : 1 / n ≤ Real.log n - Real.log (n - 1) := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (n-1)/n by positivity)
    rw [Real.log_div hn1.ne' hn0.ne'] at h
    have e : (n-1)/n - 1 = -(1/n) := by field_simp; ring
    linarith
  have h1 : (n - 1) ^ (-σ) = n ^ (-σ) * Real.exp (σ * (Real.log n - Real.log (n - 1))) := by
    rw [Real.rpow_def_of_pos hn1, Real.rpow_def_of_pos hn0, ← Real.exp_add]; congr 1; ring
  have h2 : n ^ (-1 - σ) = n ^ (-σ) / n := by
    rw [show -1 - σ = -σ + (-1) by ring, Real.rpow_add hn0, Real.rpow_neg_one]; ring
  have h3 : 1 + σ * (1/n) ≤ Real.exp (σ * (Real.log n - Real.log (n - 1))) := by
    have := Real.add_one_le_exp (σ * (Real.log n - Real.log (n - 1)))
    nlinarith [mul_le_mul_of_nonneg_left hlog hσ.le]
  rw [h2, le_div_iff₀ hσ, h1]
  have hp : 0 < n ^ (-σ) := Real.rpow_pos_of_pos hn0 _
  have h4 := mul_le_mul_of_nonneg_left h3 hp.le
  have e : n ^ (-σ) / n * σ = n ^ (-σ) * (σ * (1/n)) := by ring
  nlinarith

lemma A2_sum_bound (σ : ℝ) (hσ : 0 < σ) (Y : ℕ) (hY : 2 ≤ Y) (N : ℕ) (hN : Y ≤ N) :
    ∑ k ∈ Finset.Ico Y N, (k:ℝ) ^ (-1 - σ) ≤
      (((Y:ℝ) - 1) ^ (-σ) - ((N:ℝ) - 1) ^ (-σ)) / σ := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hYN ih =>
    rw [Finset.sum_Ico_succ_top hYN]
    have hN2 : (2:ℝ) ≤ N := by exact_mod_cast hY.trans hYN
    have := A2_rpow_bound σ hσ N hN2
    push_cast
    have e1 : ((N:ℝ) + 1 - 1) = N := by ring
    rw [e1]
    have e : (((Y:ℝ) - 1) ^ (-σ) - (N:ℝ) ^ (-σ)) / σ =
        (((Y:ℝ) - 1) ^ (-σ) - ((N:ℝ) - 1) ^ (-σ)) / σ +
          (((N:ℝ) - 1) ^ (-σ) - (N:ℝ) ^ (-σ)) / σ := by ring
    rw [e]; linarith

lemma A2_sum_bound' (σ : ℝ) (hσ : 0 < σ) (Y : ℕ) (hY : 2 ≤ Y) (N : ℕ) (hN : Y ≤ N) :
    ∑ k ∈ Finset.Ico Y N, 2 * (k:ℝ) ^ (-1 - σ) ≤ 2 * ((Y:ℝ) - 1) ^ (-σ) / σ := by
  rw [← Finset.mul_sum]
  have h := A2_sum_bound σ hσ Y hY N hN
  have hN1 : (0:ℝ) ≤ (N:ℝ) - 1 := by
    have : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    linarith
  have h0 : 0 ≤ ((N:ℝ) - 1) ^ (-σ) := Real.rpow_nonneg hN1 _
  have h5 : (((Y:ℝ) - 1) ^ (-σ) - ((N:ℝ) - 1) ^ (-σ)) / σ ≤ ((Y:ℝ) - 1) ^ (-σ) / σ := by
    apply div_le_div_of_nonneg_right _ hσ.le; linarith
  rw [mul_div_assoc]; linarith

lemma A2_norm_x (u : ℂ) (σ : ℝ) (hu : σ ≤ u.re) (k : ℕ) (hk : 1 ≤ k) :
    ‖(k:ℂ) ^ (-(1 + u))‖ ≤ (k:ℝ) ^ (-1 - σ) := by
  rw [Complex.norm_natCast_cpow_of_pos (by omega)]
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk)
  simp only [Complex.neg_re, Complex.add_re, Complex.one_re]; linarith

lemma A2_half (σ : ℝ) (hσ : 0 < σ) (k : ℕ) (hk : 2 ≤ k) : (k:ℝ) ^ (-1 - σ) ≤ 1 / 2 := by
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  calc (k:ℝ) ^ (-1 - σ) ≤ (k:ℝ) ^ (-1:ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    _ = 1 / k := by rw [Real.rpow_neg_one]; ring
    _ ≤ 1 / 2 := by gcongr

lemma A2_inv_sub (x : ℂ) (hx : ‖x‖ ≤ 1/2) : ‖(1 - x)⁻¹ - 1‖ ≤ 2 * ‖x‖ := by
  have h1 : 1/2 ≤ ‖1 - x‖ := by
    have := norm_sub_norm_le (1:ℂ) x
    simp only [norm_one] at this; linarith
  have hne : (1 - x) ≠ 0 := by
    intro h; rw [h] at h1; simp at h1; linarith
  have e : (1 - x)⁻¹ - 1 = x / (1 - x) := by field_simp; ring
  rw [e, norm_div, div_le_iff₀ (by linarith)]
  nlinarith [norm_nonneg x]

theorem ktail (u : ℂ) (σ : ℝ) (hσ : 0 < σ) (hu : σ ≤ u.re) (Y : ℕ) (hY : 2 ≤ Y) :
    ‖(∏ p ∈ Nat.primesBelow Y, (1 - (p:ℂ) ^ (-(1 + u)))) * riemannZeta (1 + u) - 1‖ ≤
      Real.exp (2 * ((Y:ℝ) - 1) ^ (-σ) / σ) - 1 := by
  have hs : 1 < (1 + u).re := by simp only [Complex.add_re, Complex.one_re]; linarith
  have hT := riemannZeta_eulerProduct hs
  set x : ℕ → ℂ := fun k => (k:ℂ) ^ (-(1 + u)) with hx
  set A := ∏ p ∈ Nat.primesBelow Y, (1 - x p) with hA
  have hxk : ∀ k, 2 ≤ k → ‖x k‖ ≤ 1/2 := fun k hk =>
    (A2_norm_x u σ hu k (by omega)).trans (A2_half σ hσ k hk)
  have hne : ∀ k, 2 ≤ k → 1 - x k ≠ 0 := by
    intro k hk h
    have h1 := hxk k hk
    have : x k = 1 := by linear_combination -h
    rw [this, norm_one] at h1; norm_num at h1
  have key : ∀ N, Y ≤ N → A * ∏ p ∈ Nat.primesBelow N, (1 - x p)⁻¹ =
      ∏ k ∈ Ico Y N, (1 + ((if k.Prime then (1 - x k)⁻¹ else 1) - 1)) := by
    intro N hN
    simp only [add_sub_cancel]
    rw [Nat.primesBelow, Finset.prod_filter, ← Finset.prod_range_mul_prod_Ico _ hN, ← mul_assoc]
    have h1 : A * ∏ k ∈ range Y, (if k.Prime then (1 - x k)⁻¹ else 1) = 1 := by
      rw [hA, Nat.primesBelow, Finset.prod_filter, ← prod_mul_distrib]
      apply prod_eq_one
      intro k _
      split_ifs with h
      · exact mul_inv_cancel₀ (hne k h.two_le)
      · simp
    rw [h1, one_mul]
  have bound : ∀ N, Y ≤ N → ‖A * ∏ p ∈ Nat.primesBelow N, (1 - x p)⁻¹ - 1‖ ≤
      Real.exp (2 * ((Y:ℝ) - 1) ^ (-σ) / σ) - 1 := by
    intro N hN
    rw [key N hN]
    refine (Finset.norm_prod_one_add_sub_one_le _ _).trans ?_
    have h1 : ∑ k ∈ Ico Y N, ‖(if k.Prime then (1 - x k)⁻¹ else 1) - 1‖ ≤
        ∑ k ∈ Ico Y N, 2 * (k:ℝ) ^ (-1 - σ) := by
      apply sum_le_sum
      intro k hk
      have hk2 : 2 ≤ k := hY.trans (Finset.mem_Ico.1 hk).1
      split_ifs with h
      · exact (A2_inv_sub (x k) (hxk k hk2)).trans
          (by gcongr; exact A2_norm_x u σ hu k (by omega))
      · simp only [sub_self, norm_zero]; positivity
    have h2 := Real.exp_le_exp.mpr (h1.trans (A2_sum_bound' σ hσ Y hY N hN))
    linarith
  have hT2 : Tendsto (fun N => ‖A * ∏ p ∈ Nat.primesBelow N, (1 - x p)⁻¹ - 1‖) atTop
      (nhds ‖A * riemannZeta (1 + u) - 1‖) :=
    ((hT.const_mul A).sub_const 1).norm
  exact le_of_tendsto hT2 (eventually_atTop.2 ⟨Y, bound⟩)


lemma E_zeta (C : ℝ) (hC : ∀ x ∈ Metric.closedBall (1:ℂ) 1, ‖riemannZeta₀ x‖ ≤ C)
    (u : ℂ) (hu0 : u ≠ 0) (hu1 : ‖u‖ ≤ 1) :
    ‖u * riemannZeta (1 + u) - 1‖ ≤ C * ‖u‖ := by
  have hne : (1 + u) ≠ 1 := by intro h; apply hu0; linear_combination h
  rw [riemannZeta_eq_inv_sub_add hne]
  have e : u * ((1 + u - 1)⁻¹ + riemannZeta₀ (1 + u)) - 1 = u * riemannZeta₀ (1 + u) := by
    field_simp; ring
  rw [e, norm_mul, mul_comm C]
  gcongr
  apply hC
  rw [Metric.mem_closedBall, dist_eq_norm]; simpa using hu1

lemma E_prod_eq (u : ℂ) (Y : ℕ) :
    ∏ p ∈ Nat.primesBelow Y, (1 - (p:ℂ) ^ (-(1 + u))) =
      ∏ p ∈ (range Y).filter Nat.Prime, (1 - (p:ℂ) ^ (-u) / p) := by
  unfold Nat.primesBelow
  apply prod_congr rfl
  intro p hp
  have hp0 : (p:ℂ) ≠ 0 := by
    have := (Finset.mem_filter.1 hp).2.pos
    exact_mod_cast this.ne'
  rw [show -(1 + u) = -u + (-1) by ring, Complex.cpow_add _ _ hp0, Complex.cpow_neg_one,
    div_eq_mul_inv]

lemma E_single (C : ℝ) (hC : ∀ x ∈ Metric.closedBall (1:ℂ) 1, ‖riemannZeta₀ x‖ ≤ C)
    (σ : ℝ) (hσ : 0 < σ) (Y : ℕ) (hY : 2 ≤ Y) (η : ℝ)
    (hη : Real.exp (2 * ((Y:ℝ) - 1) ^ (-σ) / σ) - 1 ≤ η)
    (u : ℂ) (hu : σ ≤ u.re) (hu1 : ‖u‖ ≤ 1) (hCu : C * ‖u‖ ≤ 1 / 4) :
    ∃ a : ℂ, ∏ p ∈ (range Y).filter Nat.Prime, (1 - (p:ℂ) ^ (-u) / p) = u * (1 + a) ∧
      ‖a‖ ≤ 2 * (η + C * ‖u‖) := by
  have hu0 : u ≠ 0 := by
    intro h; rw [h] at hu; simp at hu; linarith
  have hk := ktail u σ hσ hu Y hY
  rw [E_prod_eq] at hk
  set P := ∏ p ∈ (range Y).filter Nat.Prime, (1 - (p:ℂ) ^ (-u) / p)
  set z := riemannZeta (1 + u)
  have hb := E_zeta C hC u hu0 hu1
  have hB : ‖u * z - 1‖ ≤ 1 / 4 := hb.trans hCu
  have h1B : 3 / 4 ≤ ‖u * z‖ := by
    have := norm_sub_norm_le (1:ℂ) (1 - u * z)
    have e : (1:ℂ) - (1 - u * z) = u * z := by ring
    rw [e, norm_one, norm_sub_rev] at this
    linarith
  have huz : u * z ≠ 0 := by
    intro h; rw [h, norm_zero] at h1B; linarith
  have hz : z ≠ 0 := right_ne_zero_of_mul huz
  refine ⟨((P * z - 1) - (u * z - 1)) / (u * z), ?_, ?_⟩
  · field_simp; ring
  · rw [norm_div]
    have hn : ‖(P * z - 1) - (u * z - 1)‖ ≤ η + C * ‖u‖ :=
      (norm_sub_le _ _).trans (add_le_add (hk.trans hη) hb)
    have h0 : 0 ≤ η + C * ‖u‖ := (norm_nonneg _).trans hn
    rw [div_le_iff₀ (by linarith)]
    nlinarith

lemma E_comb (s t x y z : ℂ) (E : ℝ) (hE1 : E ≤ 1 / 50)
    (hx : ‖x‖ ≤ 2 * E) (hy : ‖y‖ ≤ 2 * E) (hz : ‖z‖ ≤ 2 * E) :
    ‖s * (1 + x) * (t * (1 + y)) / ((s + t) * (1 + z)) - s * t / (s + t)‖ ≤
      10 * E * ‖s * t / (s + t)‖ := by
  have hE0 : 0 ≤ E := by linarith [norm_nonneg x]
  have h1z : 1 - 2 * E ≤ ‖1 + z‖ := by
    have := norm_sub_norm_le (1:ℂ) (-z)
    rw [sub_neg_eq_add, norm_one, norm_neg] at this
    linarith
  have h1z0 : (1 + z) ≠ 0 := by
    intro h; rw [h, norm_zero] at h1z; linarith
  have e : s * (1 + x) * (t * (1 + y)) / ((s + t) * (1 + z)) - s * t / (s + t) =
      s * t / (s + t) * ((x + y + x * y - z) / (1 + z)) := by
    rcases eq_or_ne (s + t) 0 with h | h
    · simp [h]
    · field_simp; ring
  rw [e, norm_mul, mul_comm (10 * E)]
  gcongr
  rw [norm_div, div_le_iff₀ (by linarith)]
  have hn : ‖x + y + x * y - z‖ ≤ 2 * E + 2 * E + (2 * E) * (2 * E) + 2 * E := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ hz)
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hx hy)) ?_)
    rw [norm_mul]
    exact mul_le_mul hx hy (norm_nonneg _) (by linarith)
  nlinarith

theorem kGratio : ∃ C : ℝ, 0 ≤ C ∧ ∀ σ : ℝ, 0 < σ → ∀ Y : ℕ, 2 ≤ Y → ∀ η : ℝ,
    Real.exp (2 * ((Y:ℝ) - 1) ^ (-σ) / σ) - 1 ≤ η → η ≤ 1 / 100 →
    ∀ s t : ℂ, σ ≤ s.re → σ ≤ t.re → ‖s‖ ≤ 1 / 2 → ‖t‖ ≤ 1 / 2 → C * (‖s‖ + ‖t‖) ≤ 1 / 100 →
    ‖(∏ p ∈ (range Y).filter Nat.Prime, (1 - (p:ℂ) ^ (-s) / p)) *
        (∏ p ∈ (range Y).filter Nat.Prime, (1 - (p:ℂ) ^ (-t) / p)) /
        (∏ p ∈ (range Y).filter Nat.Prime, (1 - (p:ℂ) ^ (-(s + t)) / p)) - s * t / (s + t)‖ ≤
      10 * (η + C * (‖s‖ + ‖t‖)) * ‖s * t / (s + t)‖ := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (1:ℂ) 1).exists_bound_of_continuousOn
    differentiable_riemannZeta₀.continuous.continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 1 (Metric.mem_closedBall_self zero_le_one))
  refine ⟨C, hC0, ?_⟩
  intro σ hσ Y hY η hη hη1 s t hs ht hs1 ht1 hCst
  have hsn := norm_nonneg s
  have htn := norm_nonneg t
  have hst1 : ‖s + t‖ ≤ ‖s‖ + ‖t‖ := norm_add_le _ _
  have hCs : C * ‖s‖ ≤ C * (‖s‖ + ‖t‖) := by gcongr; linarith
  have hCt : C * ‖t‖ ≤ C * (‖s‖ + ‖t‖) := by gcongr; linarith
  have hCst' : C * ‖s + t‖ ≤ C * (‖s‖ + ‖t‖) := by gcongr
  obtain ⟨x, hx, hxb⟩ := E_single C hC σ hσ Y hY η hη s hs (by linarith) (by linarith)
  obtain ⟨y, hy, hyb⟩ := E_single C hC σ hσ Y hY η hη t ht (by linarith) (by linarith)
  obtain ⟨z, hz, hzb⟩ := E_single C hC σ hσ Y hY η hη (s + t)
    (by rw [Complex.add_re]; linarith) (by linarith) (by linarith)
  rw [hx, hy, hz]
  exact E_comb s t x y z (η + C * (‖s‖ + ‖t‖)) (by linarith)
    (by linarith) (by linarith) (by linarith)

theorem M_close_mul (a b c d : ℂ) (η η' : ℝ) (hη : 0 ≤ η) (_hη' : 0 ≤ η')
    (h1 : ‖a - b‖ ≤ η * ‖b‖) (h2 : ‖c - d‖ ≤ η' * ‖d‖) :
    ‖a * c - b * d‖ ≤ ((1 + η) * (1 + η') - 1) * ‖b * d‖ := by
  have e : a * c - b * d = (a - b) * (c - d) + (a - b) * d + b * (c - d) := by ring
  rw [e, norm_mul b d]
  calc ‖(a - b) * (c - d) + (a - b) * d + b * (c - d)‖
      ≤ ‖a - b‖ * ‖c - d‖ + ‖a - b‖ * ‖d‖ + ‖b‖ * ‖c - d‖ := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) ?_)
        · rw [norm_mul, norm_mul]
        · rw [norm_mul]
    _ ≤ (η * ‖b‖) * (η' * ‖d‖) + (η * ‖b‖) * ‖d‖ + ‖b‖ * (η' * ‖d‖) := by
        gcongr
    _ = ((1 + η) * (1 + η') - 1) * (‖b‖ * ‖d‖) := by ring

theorem M_close_trans (a b c : ℂ) (η η' : ℝ) (hη : 0 ≤ η)
    (h1 : ‖a - b‖ ≤ η * ‖b‖) (h2 : ‖b - c‖ ≤ η' * ‖c‖) :
    ‖a - c‖ ≤ ((1 + η) * (1 + η') - 1) * ‖c‖ := by
  have hb : ‖b‖ ≤ (1 + η') * ‖c‖ := by
    nlinarith [norm_sub_norm_le b c]
  calc ‖a - c‖ = ‖(a - b) + (b - c)‖ := by ring_nf
    _ ≤ ‖a - b‖ + ‖b - c‖ := norm_add_le _ _
    _ ≤ η * ‖b‖ + η' * ‖c‖ := add_le_add h1 h2
    _ ≤ η * ((1 + η') * ‖c‖) + η' * ‖c‖ := by gcongr
    _ = ((1 + η) * (1 + η') - 1) * ‖c‖ := by ring

theorem M_close_prod {ι : Type} (T : Finset ι) (f g : ι → ℂ) (η : ℝ) (hη : 0 ≤ η)
    (h : ∀ i ∈ T, ‖f i - g i‖ ≤ η * ‖g i‖) :
    ‖∏ i ∈ T, f i - ∏ i ∈ T, g i‖ ≤ ((1 + η) ^ T.card - 1) * ‖∏ i ∈ T, g i‖ := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert x T hx IH =>
    rw [prod_insert hx, prod_insert hx, card_insert_of_notMem hx]
    have h0 : 0 ≤ (1 + η) ^ T.card - 1 := by
      have : 1 ≤ (1 + η) ^ T.card := one_le_pow₀ (by linarith)
      linarith
    have := M_close_mul _ _ _ _ η _ hη h0 (h x (mem_insert_self x T))
      (IH (fun i hi => h i (mem_insert_of_mem hi)))
    calc _ ≤ _ := this
      _ = ((1 + η) ^ (T.card + 1) - 1) * ‖g x * ∏ i ∈ T, g i‖ := by ring

theorem M_mono (a b : ℂ) (η η' : ℝ) (h : ‖a - b‖ ≤ η * ‖b‖) (hle : η ≤ η') :
    ‖a - b‖ ≤ η' * ‖b‖ :=
  h.trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))

theorem M_cpow_le (p : ℕ) (hp : 1 ≤ p) (u : ℂ) (hu : 0 ≤ u.re) : ‖(p:ℂ) ^ (-u)‖ ≤ 1 := by
  rw [Complex.norm_natCast_cpow_of_pos (by omega)]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp) (by simp; linarith)

theorem M_cpow_add (p : ℕ) (hp : p ≠ 0) (s t : ℂ) :
    (p:ℂ) ^ (-(s + t)) = (p:ℂ) ^ (-s) * (p:ℂ) ^ (-t) := by
  rw [neg_add, Complex.cpow_add _ _ (by exact_mod_cast hp)]

theorem M_ep_ne (p : ℕ) (hp : 2 ≤ p) (u : ℂ) (hu : 0 ≤ u.re) : (1 - (p:ℂ) ^ (-u) / p) ≠ 0 := by
  intro h
  have h1 : (p:ℂ) ^ (-u) / p = 1 := by linear_combination -h
  have h2 := M_cpow_le p (by omega) u hu
  have h3 : ‖(p:ℂ) ^ (-u) / p‖ = 1 := by rw [h1]; simp
  rw [norm_div, Complex.norm_natCast] at h3
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp
  rw [div_eq_iff (by positivity)] at h3
  linarith

theorem M_gt_w (Z w W p : ℕ) (hW : W = ∏ q ∈ (range (w + 1)).filter (fun q => q.Prime ∧ q ≠ Z), q)
    (hp : p.Prime) (hc : p.Coprime (W * Z)) : w < p := by
  by_contra hle
  rw [not_lt] at hle
  have hdvd : p ∣ W * Z := by
    by_cases hpZ : p = Z
    · exact hpZ ▸ dvd_mul_left p W
    · apply Dvd.dvd.mul_right
      rw [hW]
      apply dvd_prod_of_mem
      simp [mem_filter, mem_range]
      exact ⟨by omega, hp, hpZ⟩
  have := Nat.Coprime.eq_one_of_dvd hc hdvd
  exact hp.one_lt.ne' this

theorem M_step1 {ι : Type} [Fintype ι] (Z w W X : ℕ)
    (hW : W = ∏ q ∈ (range (w + 1)).filter (fun q => q.Prime ∧ q ≠ Z), q)
    (hwk : 28 * Fintype.card ι ≤ w)
    (r : ℕ → ℝ) (hr : ∀ p : ℕ, p.Prime → |r p - 1 / p| ≤ 2 / p ^ 2)
    (s t : ι → ℂ) (hs : ∀ l, 0 ≤ (s l).re) (ht : ∀ l, 0 ≤ (t l).re) :
    ‖∏ p ∈ (range X).filter (fun p => p.Prime ∧ p.Coprime (W * Z)), (1 + (r p : ℂ) *
        ∑ l, (-(p:ℂ) ^ (-s l) - (p:ℂ) ^ (-t l) + (p:ℂ) ^ (-(s l + t l)))) -
      ∏ p ∈ (range X).filter (fun p => p.Prime ∧ p.Coprime (W * Z)),
        ∏ l, ((1 - (p:ℂ) ^ (-s l) / p) * (1 - (p:ℂ) ^ (-t l) / p) /
          (1 - (p:ℂ) ^ (-(s l + t l)) / p))‖ ≤
    (Real.exp (252 * (Fintype.card ι : ℝ) ^ 2 / (w + 1)) - 1) *
      ‖∏ p ∈ (range X).filter (fun p => p.Prime ∧ p.Coprime (W * Z)),
        ∏ l, ((1 - (p:ℂ) ^ (-s l) / p) * (1 - (p:ℂ) ^ (-t l) / p) /
          (1 - (p:ℂ) ^ (-(s l + t l)) / p))‖ := by
  set k := Fintype.card ι
  set P := (range X).filter (fun p => p.Prime ∧ p.Coprime (W * Z)) with hP
  have hloc : ∀ p ∈ P,
      ‖(1 + (r p : ℂ) * ∑ l, (-(p:ℂ) ^ (-s l) - (p:ℂ) ^ (-t l) + (p:ℂ) ^ (-(s l + t l)))) -
        ∏ l, ((1 - (p:ℂ) ^ (-s l) / p) * (1 - (p:ℂ) ^ (-t l) / p) /
          (1 - (p:ℂ) ^ (-(s l + t l)) / p))‖ ≤ 63 * (k:ℝ) ^ 2 / (p:ℝ) ^ 2 ∧
      1 / 2 ≤ ‖∏ l, ((1 - (p:ℂ) ^ (-s l) / p) * (1 - (p:ℂ) ^ (-t l) / p) /
          (1 - (p:ℂ) ^ (-(s l + t l)) / p))‖ := by
    intro p hp
    obtain ⟨-, hpp, hcop⟩ := by simpa [hP, mem_filter] using hp
    have hwp := M_gt_w Z w W p hW hpp hcop
    have hp0 : p ≠ 0 := hpp.ne_zero
    have := klocal p hpp.two_le (by omega) (r p) (hr p hpp) (fun l => (p:ℂ) ^ (-s l))
      (fun l => (p:ℂ) ^ (-t l)) (fun l => M_cpow_le p hpp.one_lt.le _ (hs l))
      (fun l => M_cpow_le p hpp.one_lt.le _ (ht l))
    simp only [← M_cpow_add p hp0] at this
    exact this
  have hsub : P ⊆ Ioo w X := by
    intro p hp
    obtain ⟨hpX, hpp, hcop⟩ := by simpa [hP, mem_filter] using hp
    exact mem_Ioo.2 ⟨M_gt_w Z w W p hW hpp hcop, hpX⟩
  refine (D_rel P _ _ (fun p => ((1 + (r p : ℂ) *
        ∑ l, (-(p:ℂ) ^ (-s l) - (p:ℂ) ^ (-t l) + (p:ℂ) ^ (-(s l + t l)))) -
      ∏ l, ((1 - (p:ℂ) ^ (-s l) / p) * (1 - (p:ℂ) ^ (-t l) / p) /
          (1 - (p:ℂ) ^ (-(s l + t l)) / p))) / ∏ l, ((1 - (p:ℂ) ^ (-s l) / p) *
          (1 - (p:ℂ) ^ (-t l) / p) / (1 - (p:ℂ) ^ (-(s l + t l)) / p)))
      (fun p => 126 * (k:ℝ) ^ 2 * ((p:ℝ) ^ 2)⁻¹) ?_ ?_).trans ?_
  · intro p hp
    have hb := (hloc p hp).2
    have hb0 : (∏ l, ((1 - (p:ℂ) ^ (-s l) / p) * (1 - (p:ℂ) ^ (-t l) / p) /
          (1 - (p:ℂ) ^ (-(s l + t l)) / p))) ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hb; norm_num at hb
    field_simp
    ring
  · intro p hp
    have ⟨ha, hb⟩ := hloc p hp
    rw [norm_div]
    rw [div_le_iff₀ (by linarith)]
    have hp2 : (0:ℝ) < (p:ℝ) ^ 2 := by
      have : 0 < p := by
        have := (mem_Ioo.1 (hsub hp)).1; omega
      positivity
    calc _ ≤ 63 * (k:ℝ) ^ 2 / (p:ℝ) ^ 2 := ha
      _ = 126 * (k:ℝ) ^ 2 * ((p:ℝ) ^ 2)⁻¹ * (1 / 2) := by field_simp; ring
      _ ≤ _ := by gcongr
  · apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    gcongr
    rw [← mul_sum]
    have h1 : ∑ i ∈ P, ((i:ℝ) ^ 2)⁻¹ ≤ ∑ i ∈ Ioo w X, ((i:ℝ) ^ 2)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    have h2 := sum_Ioo_inv_sq_le (α := ℝ) w X
    calc 126 * (k:ℝ) ^ 2 * ∑ i ∈ P, ((i:ℝ) ^ 2)⁻¹ ≤ 126 * (k:ℝ) ^ 2 * (2 / (w + 1)) := by
          gcongr; exact h1.trans h2
      _ = _ := by ring

theorem M_FGH (X W Z : ℕ) (u : ℂ) (hu : 0 ≤ u.re) :
    ∏ p ∈ (range X).filter (fun p => p.Prime ∧ p.Coprime (W * Z)), (1 - (p:ℂ) ^ (-u) / p) =
      (∏ p ∈ (range X).filter Nat.Prime, (1 - (p:ℂ) ^ (-u) / p)) /
      (∏ p ∈ (range X).filter (fun p => p.Prime ∧ ¬ p.Coprime (W * Z)), (1 - (p:ℂ) ^ (-u) / p)) := by
  have hH : (∏ p ∈ (range X).filter (fun p => p.Prime ∧ ¬ p.Coprime (W * Z)),
      (1 - (p:ℂ) ^ (-u) / p)) ≠ 0 := by
    rw [prod_ne_zero_iff]
    intro p hp
    exact M_ep_ne p (mem_filter.1 hp).2.1.two_le u hu
  rw [eq_div_iff hH, ← prod_filter_mul_prod_filter_not ((range X).filter Nat.Prime)
    (fun p => p.Coprime (W * Z)), filter_filter, filter_filter]

theorem M_step2 {ι : Type} [Fintype ι] (X W Z : ℕ) (s t : ι → ℂ)
    (hs : ∀ l, 0 ≤ (s l).re) (ht : ∀ l, 0 ≤ (t l).re) :
    ∏ p ∈ (range X).filter (fun p => p.Prime ∧ p.Coprime (W * Z)),
        ∏ l, ((1 - (p:ℂ) ^ (-s l) / p) * (1 - (p:ℂ) ^ (-t l) / p) /
          (1 - (p:ℂ) ^ (-(s l + t l)) / p)) =
    ∏ l, (((∏ p ∈ (range X).filter Nat.Prime, (1 - (p:ℂ) ^ (-s l) / p)) *
        (∏ p ∈ (range X).filter Nat.Prime, (1 - (p:ℂ) ^ (-t l) / p)) /
        (∏ p ∈ (range X).filter Nat.Prime, (1 - (p:ℂ) ^ (-(s l + t l)) / p))) *
      ((∏ p ∈ (range X).filter (fun p => p.Prime ∧ ¬ p.Coprime (W * Z)),
          (1 - (p:ℂ) ^ (-(s l + t l)) / p)) /
        ((∏ p ∈ (range X).filter (fun p => p.Prime ∧ ¬ p.Coprime (W * Z)),
          (1 - (p:ℂ) ^ (-s l) / p)) *
         (∏ p ∈ (range X).filter (fun p => p.Prime ∧ ¬ p.Coprime (W * Z)),
          (1 - (p:ℂ) ^ (-t l) / p))))) := by
  rw [Finset.prod_comm (s := (range X).filter (fun p => p.Prime ∧ p.Coprime (W * Z))) (t := (univ : Finset ι))]
  refine prod_congr rfl (fun l _ => ?_)
  rw [prod_div_distrib, prod_mul_distrib,
    M_FGH X W Z (s l) (hs l), M_FGH X W Z (t l) (ht l),
    M_FGH X W Z (s l + t l) (by simp; linarith [hs l, ht l])]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ring

theorem H2_proof : H2 := by
  intro c hc ε hε hε1 ι _ δ hδ
  obtain ⟨C, hC0, hG⟩ := kGratio
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (kasymp c ε hc hε (Fintype.card ι) C δ hδ)
  refine ⟨N₀, fun N hN Z hZ W hW X hX r hr s t hst => ?_⟩
  obtain ⟨hN2, hL1, hwk, hw2, hsq, hCsq, heT, hτ1, hll0, hll16, hXc, hfin⟩ := hN₀ N hN
  obtain ⟨hwX, hX2, htail⟩ := hXc X hX
  refine ⟨kpartI N hN2 _ (fun p hp => (mem_filter.1 hp).2.1) r hr s t hst, fun hsmall => ?_⟩
  have hLpos : 0 < log (N:ℝ) := by linarith
  have hσ : 0 < 1 / log (N:ℝ) := by positivity
  have hs0 : ∀ l, 0 ≤ (s l).re := fun l => by rw [(hst l).1]; exact hσ.le
  have ht0 : ∀ l, 0 ≤ (t l).re := fun l => by rw [(hst l).2]; exact hσ.le
  have hsqpos : 0 < √(log (N:ℝ)) := Real.sqrt_pos.2 hLpos
  -- Z
  have hZ' : Z = 1 ∨ (Z.Prime ∧ 16 ≤ Z) := by
    rcases hZ with h | ⟨hp, hle⟩
    · exact Or.inl h
    · right; refine ⟨hp, ?_⟩
      have : (16:ℝ) ≤ Z := by linarith
      exact_mod_cast this
  -- log w
  have hw0 : (0:ℝ) < (⌊ε * log (N:ℝ)⌋₊ : ℝ) := by
    have : 2 ≤ ⌊ε * log (N:ℝ)⌋₊ := hw2
    have : (2:ℝ) ≤ (⌊ε * log (N:ℝ)⌋₊ : ℝ) := by exact_mod_cast this
    linarith
  have hlogw : Real.log (⌊ε * log (N:ℝ)⌋₊ : ℝ) ≤ log (log (N:ℝ)) := by
    apply Real.log_le_log hw0
    calc (⌊ε * log (N:ℝ)⌋₊ : ℝ) ≤ ε * log (N:ℝ) := Nat.floor_le (by positivity)
      _ ≤ log (N:ℝ) := by nlinarith
  have hlogw0 : 0 ≤ Real.log (⌊ε * log (N:ℝ)⌋₊ : ℝ) := by
    apply Real.log_nonneg
    have : (2:ℝ) ≤ (⌊ε * log (N:ℝ)⌋₊ : ℝ) := by exact_mod_cast hw2
    linarith
  have hτ0 : 0 ≤ 4 * log (log (N:ℝ)) / √(log (N:ℝ)) := by positivity
  -- error terms
  obtain ⟨eT, heTdef⟩ : ∃ e : ℝ, e = Real.exp (4 * log (N:ℝ) / N) - 1 := ⟨_, rfl⟩
  have heT0 : 0 ≤ eT := by
    rw [heTdef]
    have : 0 ≤ 4 * log (N:ℝ) / N := by positivity
    linarith [Real.add_one_le_exp (4 * log (N:ℝ) / N)]
  obtain ⟨eG, heGdef⟩ : ∃ e : ℝ, e = 10 * (eT + C * (4 / √(log (N:ℝ)))) := ⟨_, rfl⟩
  have heG0 : 0 ≤ eG := by rw [heGdef]; positivity
  obtain ⟨eH, heHdef⟩ : ∃ e : ℝ, e = Real.exp (16 * (4 * log (log (N:ℝ)) / √(log (N:ℝ))) *
      (1 + log (log (N:ℝ)))) * (1 + 8 / (c * log (log (N:ℝ)))) - 1 := ⟨_, rfl⟩
  have heH0 : 0 ≤ eH := by
    rw [heHdef]
    have h1 : 1 ≤ Real.exp (16 * (4 * log (log (N:ℝ)) / √(log (N:ℝ))) * (1 + log (log (N:ℝ)))) :=
      Real.one_le_exp (by positivity)
    have h2 : 1 ≤ 1 + 8 / (c * log (log (N:ℝ))) := by
      have : 0 ≤ 8 / (c * log (log (N:ℝ))) := by positivity
      linarith
    nlinarith
  -- per-l closeness
  have hnorm : ∀ l, ‖s l‖ ≤ 4 / √(log (N:ℝ)) ∧ ‖t l‖ ≤ 4 / √(log (N:ℝ)) ∧
      ‖s l‖ + ‖t l‖ ≤ 4 / √(log (N:ℝ)) ∧ ‖s l + t l‖ ≤ 4 / √(log (N:ℝ)) ∧
      ‖s l‖ ≤ 1 / 2 ∧ ‖t l‖ ≤ 1 / 2 := by
    intro l
    obtain ⟨h1, h2⟩ := hsmall l
    have h4 : 2 / √(log (N:ℝ)) ≤ 4 / √(log (N:ℝ)) := by gcongr; norm_num
    have h5 : 2 / √(log (N:ℝ)) + 2 / √(log (N:ℝ)) = 4 / √(log (N:ℝ)) := by ring
    refine ⟨by linarith, by linarith, by linarith, ?_, by linarith, by linarith⟩
    exact (norm_add_le _ _).trans (by linarith)
  have hgl : ∀ l,
      ‖(∏ p ∈ (range X).filter Nat.Prime, (1 - (p:ℂ) ^ (-s l) / p)) *
        (∏ p ∈ (range X).filter Nat.Prime, (1 - (p:ℂ) ^ (-t l) / p)) /
        (∏ p ∈ (range X).filter Nat.Prime, (1 - (p:ℂ) ^ (-(s l + t l)) / p)) -
          s l * t l / (s l + t l)‖ ≤ eG * ‖s l * t l / (s l + t l)‖ := by
    intro l
    obtain ⟨_, _, h3, _, h5, h6⟩ := hnorm l
    have hC3 : C * (‖s l‖ + ‖t l‖) ≤ C * (4 / √(log (N:ℝ))) :=
      mul_le_mul_of_nonneg_left h3 hC0
    have := hG (1 / log (N:ℝ)) hσ X hX2 eT (heTdef ▸ htail) (heTdef ▸ heT) (s l) (t l)
      (hst l).1.symm.le (hst l).2.symm.le h5 h6 (hC3.trans hCsq)
    refine M_mono _ _ _ _ this ?_
    rw [heGdef]; gcongr
  have hhl : ∀ l,
      ‖(∏ p ∈ (range X).filter (fun p => p.Prime ∧ ¬ p.Coprime (W * Z)),
          (1 - (p:ℂ) ^ (-(s l + t l)) / p)) /
        ((∏ p ∈ (range X).filter (fun p => p.Prime ∧ ¬ p.Coprime (W * Z)),
          (1 - (p:ℂ) ^ (-s l) / p)) *
         (∏ p ∈ (range X).filter (fun p => p.Prime ∧ ¬ p.Coprime (W * Z)),
          (1 - (p:ℂ) ^ (-t l) / p))) - (W:ℂ) / (φ W : ℂ)‖ ≤ eH * ‖(W:ℂ) / (φ W : ℂ)‖ := by
    intro l
    obtain ⟨h1, h2, _, h4, _, _⟩ := hnorm l
    have key : ∀ x : ℝ, 0 ≤ x → x ≤ 4 / √(log (N:ℝ)) →
        x * Real.log (⌊ε * log (N:ℝ)⌋₊ : ℝ) ≤ 4 * log (log (N:ℝ)) / √(log (N:ℝ)) := by
      intro x hx0 hx
      calc x * Real.log (⌊ε * log (N:ℝ)⌋₊ : ℝ) ≤ 4 / √(log (N:ℝ)) * log (log (N:ℝ)) :=
            mul_le_mul hx hlogw hlogw0 (by positivity)
        _ = _ := by ring
    have := kHpart Z ⌊ε * log (N:ℝ)⌋₊ W X hZ' hW hwX (s l) (t l) (hs0 l) (ht0 l)
      (4 * log (log (N:ℝ)) / √(log (N:ℝ))) (key _ (norm_nonneg _) h1)
      (key _ (norm_nonneg _) h2) (key _ (norm_nonneg _) h4) hτ1
    refine M_mono _ _ _ _ this ?_
    rw [heHdef]
    have hA : Real.exp (16 * (4 * log (log (N:ℝ)) / √(log (N:ℝ))) *
        (1 + Real.log (⌊ε * log (N:ℝ)⌋₊ : ℝ))) ≤
        Real.exp (16 * (4 * log (log (N:ℝ)) / √(log (N:ℝ))) * (1 + log (log (N:ℝ)))) := by
      gcongr
    have hB : (1 + (if Z.Prime then 8 / (Z:ℝ) else 0)) ≤ 1 + 8 / (c * log (log (N:ℝ))) := by
      split_ifs with hZp
      · rcases hZ with h | ⟨_, hle⟩
        · exact absurd (h ▸ hZp) Nat.not_prime_one
        · gcongr
      · have : 0 ≤ 8 / (c * log (log (N:ℝ))) := by positivity
        linarith
    have hB0 : 0 ≤ 1 + (if Z.Prime then 8 / (Z:ℝ) else 0) := by
      split_ifs <;> positivity
    have := mul_le_mul hA hB hB0 (Real.exp_pos _).le
    linarith
  have hlh : ∀ l ∈ (univ : Finset ι),
      ‖((∏ p ∈ (range X).filter Nat.Prime, (1 - (p:ℂ) ^ (-s l) / p)) *
        (∏ p ∈ (range X).filter Nat.Prime, (1 - (p:ℂ) ^ (-t l) / p)) /
        (∏ p ∈ (range X).filter Nat.Prime, (1 - (p:ℂ) ^ (-(s l + t l)) / p))) *
      ((∏ p ∈ (range X).filter (fun p => p.Prime ∧ ¬ p.Coprime (W * Z)),
          (1 - (p:ℂ) ^ (-(s l + t l)) / p)) /
        ((∏ p ∈ (range X).filter (fun p => p.Prime ∧ ¬ p.Coprime (W * Z)),
          (1 - (p:ℂ) ^ (-s l) / p)) *
         (∏ p ∈ (range X).filter (fun p => p.Prime ∧ ¬ p.Coprime (W * Z)),
          (1 - (p:ℂ) ^ (-t l) / p)))) - (s l * t l / (s l + t l)) * ((W:ℂ) / (φ W : ℂ))‖ ≤
      ((1 + eG) * (1 + eH) - 1) * ‖(s l * t l / (s l + t l)) * ((W:ℂ) / (φ W : ℂ))‖ :=
    fun l _ => M_close_mul _ _ _ _ _ _ heG0 heH0 (hgl l) (hhl l)
  have he4 : 0 ≤ (1 + eG) * (1 + eH) - 1 := by nlinarith
  have hprod := M_close_prod univ _ _ _ he4 hlh
  have h1 := M_step1 Z ⌊ε * log (N:ℝ)⌋₊ W X hW hwk r hr s t hs0 ht0
  rw [M_step2 X W Z s t hs0 ht0] at h1
  have he1 : 0 ≤ Real.exp (252 * (Fintype.card ι : ℝ) ^ 2 / (⌊ε * log (N:ℝ)⌋₊ + 1)) - 1 := by
    have : 0 ≤ 252 * (Fintype.card ι : ℝ) ^ 2 / (⌊ε * log (N:ℝ)⌋₊ + 1) := by positivity
    linarith [Real.add_one_le_exp (252 * (Fintype.card ι : ℝ) ^ 2 / (⌊ε * log (N:ℝ)⌋₊ + 1))]
  have htot := M_close_trans _ _ _ _ _ he1 h1 hprod
  have hM : ∏ l, (s l * t l / (s l + t l)) * ((W:ℂ) / (φ W : ℂ)) =
      ((W:ℂ) / (φ W : ℂ)) ^ Fintype.card ι * ∏ l, s l * t l / (s l + t l) := by
    rw [prod_mul_distrib, prod_const, card_univ, mul_comm]
  rw [card_univ, hM] at htot
  have hnM : ‖((W:ℂ) / (φ W : ℂ)) ^ Fintype.card ι * ∏ l, s l * t l / (s l + t l)‖ =
      ((W:ℝ) / (φ W : ℝ)) ^ Fintype.card ι * ∏ l, ‖s l * t l / (s l + t l)‖ := by
    rw [norm_mul, norm_pow, norm_prod, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  rw [hnM] at htot
  refine htot.trans ?_
  rw [mul_assoc δ]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  calc (1 + (Real.exp (252 * (Fintype.card ι : ℝ) ^ 2 / (⌊ε * log (N:ℝ)⌋₊ + 1)) - 1)) *
        (1 + ((1 + ((1 + eG) * (1 + eH) - 1)) ^ Fintype.card ι - 1)) - 1
      = (1 + (Real.exp (252 * (Fintype.card ι : ℝ) ^ 2 / (⌊ε * log (N:ℝ)⌋₊ + 1)) - 1)) *
        ((1 + 10 * ((Real.exp (4 * log (N:ℝ) / N) - 1) + C * (4 / √(log (N:ℝ))))) *
          (Real.exp (16 * (4 * log (log (N:ℝ)) / √(log (N:ℝ))) * (1 + log (log (N:ℝ)))) *
            (1 + 8 / (c * log (log (N:ℝ)))))) ^ Fintype.card ι - 1 := by
        rw [heGdef, heHdef, heTdef]; ring
    _ ≤ δ := hfin

end Kernel

/-! ### from small -/

lemma sqf_lcm (a b : ℕ) (ha : Squarefree a) (hb : Squarefree b) : Squarefree (a.lcm b) := by
  have ha0 : a ≠ 0 := ha.ne_zero
  have hb0 : b ≠ 0 := hb.ne_zero
  have hl : a.lcm b ≠ 0 := Nat.lcm_ne_zero ha0 hb0
  rw [Nat.squarefree_iff_factorization_le_one hl, Nat.factorization_lcm ha0 hb0]
  rw [Nat.squarefree_iff_factorization_le_one ha0] at ha
  rw [Nat.squarefree_iff_factorization_le_one hb0] at hb
  intro p
  simp only [Finsupp.sup_apply]
  exact sup_le (ha p) (hb p)

lemma recip_lcm (a b : ℕ) (ha : Squarefree a) (hb : Squarefree b) :
    ((a.lcm b : ℕ) : ℝ)⁻¹ = ∏ p ∈ (a.lcm b).primeFactors, (1 / (p:ℝ)) := by
  have h := Nat.prod_primeFactors_of_squarefree (sqf_lcm a b ha hb)
  conv_lhs => rw [← h]
  rw [Nat.cast_prod, ← Finset.prod_inv_distrib]
  simp

lemma recip_phi_lcm (a b : ℕ) (ha : Squarefree a) (hb : Squarefree b) :
    ((φ (a.lcm b) : ℕ) : ℝ)⁻¹ = ∏ p ∈ (a.lcm b).primeFactors, (1 / ((p:ℝ) - 1)) := by
  have hs := sqf_lcm a b ha hb
  have h := Nat.prod_primeFactors_of_squarefree hs
  have ht := Nat.totient_eq_div_primeFactors_mul (a.lcm b)
  rw [h, Nat.div_self (Nat.pos_of_ne_zero hs.ne_zero), one_mul] at ht
  rw [ht, Nat.cast_prod, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have := (Nat.prime_of_mem_primeFactors hp).one_le
  rw [Nat.cast_sub this]
  simp

lemma sum_div_eq {ι : Type} [Fintype ι] [DecidableEq ι] (N W Z : ℕ) (F G : ι → ℝ → ℝ)
    (den : ℕ → ℕ → ℝ) (r : ℕ → ℝ)
    (hden : ∀ a b, Squarefree a → Squarefree b → (den a b)⁻¹ = ∏ p ∈ (a.lcm b).primeFactors, r p) :
    (∑ d ∈ Fintype.piFinset fun _ : ι => Icc 1 N, ∑ e ∈ Fintype.piFinset fun _ : ι => Icc 1 N,
      if (∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) ∧ (∏ i, d i * e i).Coprime (W * Z) then
      (∏ i, (μ (d i) : ℝ)) * (∏ l, F l (log (d l) / log N)) * ((∏ i, (μ (e i) : ℝ)) *
      ∏ l, G l (log (e l) / log N)) / ∏ i, den (d i) (e i) else 0) =
    (∑ d ∈ Fintype.piFinset fun _ : ι => Icc 1 N, ∑ e ∈ Fintype.piFinset fun _ : ι => Icc 1 N,
      if (∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) ∧ (∏ i, d i * e i).Coprime (W * Z) then
      (∏ i, (μ (d i) : ℝ)) * (∏ l, F l (log (d l) / log N)) * ((∏ i, (μ (e i) : ℝ)) *
      ∏ l, G l (log (e l) / log N)) * ∏ i, ∏ p ∈ ((d i).lcm (e i)).primeFactors, r p else 0) := by
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => ?_
  split_ifs with hc
  · by_cases hd : ∃ i, μ (d i) = 0
    · obtain ⟨i, hi⟩ := hd
      have : (∏ i, (μ (d i) : ℝ)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
      simp [this]
    by_cases he : ∃ i, μ (e i) = 0
    · obtain ⟨i, hi⟩ := he
      have : (∏ i, (μ (e i) : ℝ)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
      simp [this]
    push Not at hd he
    rw [div_eq_mul_inv, ← Finset.prod_inv_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    exact hden _ _ (ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp (hd i))
      (ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp (he i))
  · rfl

lemma cast_sum {ι : Type} [Fintype ι] [DecidableEq ι] (D : Finset ℕ) (L : ℝ) (F G : ι → ℝ → ℝ)
    (r : ℕ → ℝ) :
    ((∑ d ∈ Fintype.piFinset fun _ : ι => D, ∑ e ∈ Fintype.piFinset fun _ : ι => D,
      if (∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) then
      (∏ i, (μ (d i) : ℝ)) * (∏ l, F l (log (d l) / L)) * ((∏ i, (μ (e i) : ℝ)) *
      ∏ l, G l (log (e l) / L)) * ∏ i, ∏ p ∈ ((d i).lcm (e i)).primeFactors, r p else 0 : ℝ) : ℂ) =
    ∑ d ∈ Fintype.piFinset fun _ : ι => D, ∑ e ∈ Fintype.piFinset fun _ : ι => D,
      (if (∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) then
        ∏ l, ((μ (d l) : ℂ) * (μ (e l) : ℂ) * ∏ p ∈ ((d l).lcm (e l)).primeFactors, (r p : ℂ))
        else 0) *
      ∏ l, ((F l (log (d l) / L) : ℂ) * (G l (log (e l) / L) : ℂ)) := by
  push_cast
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => ?_
  split_ifs with hc
  · push_cast [Finset.prod_mul_distrib]
    ring
  · simp


/-! ### from extend -/

lemma extend_mem_D {N X W Z n : ℕ} (hX : N < X) (h1 : 1 ≤ n) (hn : n ≤ N) (hsq : Squarefree n)
    (hc : n.Coprime (W * Z)) :
    n ∈ (∏ p ∈ (range X).filter (fun p => p.Prime ∧ p.Coprime (W * Z)), p).divisors := by
  rw [Nat.mem_divisors]
  refine ⟨?_, ?_⟩
  · rw [← Nat.prod_primeFactors_of_squarefree hsq]
    apply Finset.prod_dvd_prod_of_subset
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, hpp, ?_⟩
    · have := Nat.le_of_dvd (by omega) hpd
      omega
    · exact Nat.Coprime.coprime_dvd_left hpd hc
  · rw [Finset.prod_ne_zero_iff]
    intro p hp
    simp only [Finset.mem_filter] at hp
    exact hp.2.1.ne_zero

lemma extend_of_mem_D {X W Z n : ℕ}
    (hn : n ∈ (∏ p ∈ (range X).filter (fun p => p.Prime ∧ p.Coprime (W * Z)), p).divisors) :
    1 ≤ n ∧ n.Coprime (W * Z) := by
  rw [Nat.mem_divisors] at hn
  refine ⟨Nat.pos_of_dvd_of_pos hn.1 (Nat.pos_of_ne_zero hn.2), ?_⟩
  refine Nat.Coprime.coprime_dvd_left hn.1 ?_
  apply Nat.Coprime.prod_left
  intro p hp
  simp only [Finset.mem_filter] at hp
  exact hp.2.2

lemma extend_le_N {ι : Type} [Fintype ι] (F : ι → ℝ → ℝ)
    (hF : ∀ t : ι → ℝ, (∀ l, 0 ≤ t l) → ∏ l, F l (t l) ≠ 0 → ∑ l, t l ≤ 1)
    (N : ℕ) (hN : 2 ≤ N) (d : ι → ℕ) (hd : ∀ i, 1 ≤ d i)
    (hne : ∏ l, F l (log (d l) / log N) ≠ 0) (i : ι) : d i ≤ N := by
  by_contra h
  push Not at h
  have hlogN : 0 < log (N:ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have ht : ∀ l, 0 ≤ log (d l : ℝ) / log N := fun l =>
    div_nonneg (Real.log_nonneg (by exact_mod_cast hd l)) hlogN.le
  have hsum := hF _ ht hne
  have hi : 1 < log (d i : ℝ) / log N := by
    rw [one_lt_div hlogN]
    exact Real.log_lt_log (by exact_mod_cast (by omega : 0 < N)) (by exact_mod_cast h)
  have := Finset.single_le_sum (f := fun l => log (d l : ℝ) / log N) (fun l _ => ht l)
    (Finset.mem_univ i)
  linarith

lemma extend_split4 {A B C E R : ℝ} (h : A * B * (C * E) * R ≠ 0) :
    A ≠ 0 ∧ B ≠ 0 ∧ C ≠ 0 ∧ E ≠ 0 := by
  simp only [mul_ne_zero_iff] at h; tauto

lemma extend_sqf {ι : Type} [Fintype ι] {d : ι → ℕ} (h : ∏ i, (μ (d i) : ℝ) ≠ 0) (i : ι) :
    Squarefree (d i) := by
  have := Finset.prod_ne_zero_iff.mp h i (mem_univ i)
  rw [← ArithmeticFunction.moebius_ne_zero_iff_squarefree]
  exact_mod_cast this

lemma extend {ι : Type} [Fintype ι] [DecidableEq ι] (F G : ι → ℝ → ℝ)
    (hsupp : ∀ t : ι → ℝ, (∀ l, 0 ≤ t l) → (∏ l, F l (t l) ≠ 0 ∨ ∏ l, G l (t l) ≠ 0) →
      ∑ l, t l ≤ 1)
    (r : ℕ → ℝ) (N X W Z : ℕ) (hN : 2 ≤ N) (hX : N < X) (hWZ : 0 < W * Z) :
    (∑ d ∈ Fintype.piFinset fun _ : ι => Icc 1 N, ∑ e ∈ Fintype.piFinset fun _ : ι => Icc 1 N,
      if (∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) ∧ (∏ i, d i * e i).Coprime (W * Z) then
      (∏ i, (μ (d i) : ℝ)) * (∏ l, F l (log (d l) / log N)) * ((∏ i, (μ (e i) : ℝ)) *
      ∏ l, G l (log (e l) / log N)) * ∏ i, ∏ p ∈ ((d i).lcm (e i)).primeFactors, r p else 0) =
    ∑ d ∈ Fintype.piFinset fun _ : ι =>
        (∏ p ∈ (range X).filter (fun p => p.Prime ∧ p.Coprime (W * Z)), p).divisors,
      ∑ e ∈ Fintype.piFinset fun _ : ι =>
        (∏ p ∈ (range X).filter (fun p => p.Prime ∧ p.Coprime (W * Z)), p).divisors,
      if (∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) then
      (∏ i, (μ (d i) : ℝ)) * (∏ l, F l (log (d l) / log N)) * ((∏ i, (μ (e i) : ℝ)) *
      ∏ l, G l (log (e l) / log N)) * ∏ i, ∏ p ∈ ((d i).lcm (e i)).primeFactors, r p else 0 := by
  rw [← Finset.sum_product', ← Finset.sum_product']
  refine Finset.sum_bij_ne_zero (fun x _ _ => x) ?_ (fun a _ _ b _ _ h => h) ?_ ?_
  · intro x hx hne
    obtain ⟨d, e⟩ := x
    simp only [Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc] at hx hne ⊢
    obtain ⟨hPC, hne⟩ := ite_ne_right_iff.mp hne
    obtain ⟨hA, -, hC, -⟩ := extend_split4 hne
    have hdv : ∀ i, d i ∣ ∏ j, d j * e j := fun i =>
      (dvd_mul_right _ _).trans (Finset.dvd_prod_of_mem _ (mem_univ i))
    have hev : ∀ i, e i ∣ ∏ j, d j * e j := fun i =>
      (dvd_mul_left _ _).trans (Finset.dvd_prod_of_mem _ (mem_univ i))
    exact ⟨fun i => extend_mem_D hX (hx.1 i).1 (hx.1 i).2 (extend_sqf hA i)
        (Nat.Coprime.coprime_dvd_left (hdv i) hPC.2),
      fun i => extend_mem_D hX (hx.2 i).1 (hx.2 i).2 (extend_sqf hC i)
        (Nat.Coprime.coprime_dvd_left (hev i) hPC.2)⟩
  · intro y hy hne
    obtain ⟨d, e⟩ := y
    simp only [Finset.mem_product, Fintype.mem_piFinset] at hy hne
    obtain ⟨hP, hne'⟩ := ite_ne_right_iff.mp hne
    obtain ⟨-, hB, -, hE⟩ := extend_split4 hne'
    have hd1 : ∀ i, 1 ≤ d i := fun i => (extend_of_mem_D (hy.1 i)).1
    have he1 : ∀ i, 1 ≤ e i := fun i => (extend_of_mem_D (hy.2 i)).1
    have hdN := extend_le_N F (fun t ht h => hsupp t ht (Or.inl h)) N hN d hd1 hB
    have heN := extend_le_N G (fun t ht h => hsupp t ht (Or.inr h)) N hN e he1 hE
    have hC : (∏ i, d i * e i).Coprime (W * Z) := Nat.Coprime.prod_left (fun i _ =>
      Nat.Coprime.mul_left (extend_of_mem_D (hy.1 i)).2 (extend_of_mem_D (hy.2 i)).2)
    refine ⟨(d, e), ?_, ?_, rfl⟩
    · simp only [Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc]
      exact ⟨fun i => ⟨hd1 i, hdN i⟩, fun i => ⟨he1 i, heN i⟩⟩
    · simp only
      rw [if_pos ⟨hP, hC⟩]
      exact hne'
  · intro x hx hne
    obtain ⟨d, e⟩ := x
    simp only at hne ⊢
    obtain ⟨hPC, -⟩ := ite_ne_right_iff.mp hne
    rw [if_pos hPC, if_pos hPC.1]


/-! ### from fourier -/

lemma zsum_ne (x y : ℝ) : (1 + x * Complex.I) + (1 + y * Complex.I) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this

lemma factor_eq (L : ℝ) (hL : L ≠ 0) (x y : ℝ) :
    ((1 + x * Complex.I) / L) * ((1 + y * Complex.I) / L) /
      ((1 + x * Complex.I) / L + (1 + y * Complex.I) / L) =
    (1 / (L:ℂ)) * ((1 + x * Complex.I) * (1 + y * Complex.I) /
      ((1 + x * Complex.I) + (1 + y * Complex.I))) := by
  have hL' : (L:ℂ) ≠ 0 := by exact_mod_cast hL
  have h := zsum_ne x y
  rw [← add_div]
  field_simp

lemma main_term {ι : Type} [Fintype ι] (L : ℝ) (hL : 0 < L) (c0 : ℂ) (η θ : ι → ℝ → ℂ)
    (J : ι → ℂ)
    (hJ : ∀ l, ∫ ω : ℝ × ℝ, η l ω.1 * θ l ω.2 * ((1 + ω.1 * Complex.I) * (1 + ω.2 * Complex.I) /
      ((1 + ω.1 * Complex.I) + (1 + ω.2 * Complex.I))) = J l) :
    ∫ ω : ι → ℝ × ℝ, (∏ l, η l (ω l).1 * θ l (ω l).2) *
      (c0 * ∏ l, ((1 + (ω l).1 * Complex.I) / L) * ((1 + (ω l).2 * Complex.I) / L) /
        ((1 + (ω l).1 * Complex.I) / L + (1 + (ω l).2 * Complex.I) / L)) =
    c0 * (1 / (L:ℂ)) ^ Fintype.card ι * ∏ l, J l := by
  have key : ∀ ω : ι → ℝ × ℝ, (∏ l, η l (ω l).1 * θ l (ω l).2) *
      (c0 * ∏ l, ((1 + (ω l).1 * Complex.I) / L) * ((1 + (ω l).2 * Complex.I) / L) /
        ((1 + (ω l).1 * Complex.I) / L + (1 + (ω l).2 * Complex.I) / L)) =
      c0 * (1 / (L:ℂ)) ^ Fintype.card ι * ∏ l, (fun (l : ι) (w : ℝ × ℝ) => η l w.1 * θ l w.2 *
        ((1 + w.1 * Complex.I) * (1 + w.2 * Complex.I) /
        ((1 + w.1 * Complex.I) + (1 + w.2 * Complex.I)))) l (ω l) := by
    intro ω
    simp_rw [factor_eq L hL.ne']
    simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    ring
  simp_rw [key]
  rw [integral_const_mul]
  rw [integral_fintype_prod_volume_eq_prod (fun (l : ι) (w : ℝ × ℝ) => η l w.1 * θ l w.2 *
        ((1 + w.1 * Complex.I) * (1 + w.2 * Complex.I) /
        ((1 + w.1 * Complex.I) + (1 + w.2 * Complex.I))))]
  simp_rw [hJ]

lemma znorm_le (x : ℝ) : ‖(1 + x * Complex.I)‖ ≤ 1 + |x| := by
  calc ‖(1 + x * Complex.I)‖ ≤ ‖(1:ℂ)‖ + ‖(x:ℂ) * Complex.I‖ := norm_add_le _ _
    _ = 1 + |x| := by simp

lemma ratio_norm_le (x y : ℝ) : ‖(1 + x * Complex.I) * (1 + y * Complex.I) /
      ((1 + x * Complex.I) + (1 + y * Complex.I))‖ ≤ (1 + |x|) * (1 + |y|) := by
  have h2 : 1 ≤ ‖(1 + x * Complex.I) + (1 + y * Complex.I)‖ := by
    have := Complex.abs_re_le_norm ((1 + x * Complex.I) + (1 + y * Complex.I))
    simp at this
    norm_num at this
    linarith
  rw [norm_div, norm_mul]
  calc ‖(1 + x * Complex.I)‖ * ‖(1 + y * Complex.I)‖ / ‖(1 + x * Complex.I) + (1 + y * Complex.I)‖
      ≤ ‖(1 + x * Complex.I)‖ * ‖(1 + y * Complex.I)‖ :=
        div_le_self (by positivity) h2
    _ ≤ (1 + |x|) * (1 + |y|) :=
        mul_le_mul (znorm_le x) (znorm_le y) (norm_nonneg _) (by positivity)

lemma one_integrable (η θ : ℝ → ℂ)
    (hη : Continuous η ∧ ∀ A : ℕ, Integrable (fun ξ : ℝ => (1 + |ξ|) ^ A * ‖η ξ‖))
    (hθ : Continuous θ ∧ ∀ A : ℕ, Integrable (fun ξ : ℝ => (1 + |ξ|) ^ A * ‖θ ξ‖)) :
    Integrable (fun w : ℝ × ℝ => η w.1 * θ w.2 * ((1 + w.1 * Complex.I) * (1 + w.2 * Complex.I) /
        ((1 + w.1 * Complex.I) + (1 + w.2 * Complex.I)))) := by
  have h1 := hη.2 1
  have h2 := hθ.2 1
  simp only [pow_one] at h1 h2
  have hb : Integrable (fun w : ℝ × ℝ => ((1 + |w.1|) * ‖η w.1‖) * ((1 + |w.2|) * ‖θ w.2‖))
      (volume.prod volume) := Integrable.mul_prod h1 h2
  refine Integrable.mono' hb ?_ ?_
  · apply Continuous.aestronglyMeasurable
    apply Continuous.mul
    · exact (hη.1.comp continuous_fst).mul (hθ.1.comp continuous_snd)
    · apply Continuous.div
      · fun_prop
      · fun_prop
      · intro w; exact zsum_ne w.1 w.2
  · refine Filter.Eventually.of_forall (fun w => ?_)
    rw [norm_mul, norm_mul]
    have := ratio_norm_le w.1 w.2
    calc ‖η w.1‖ * ‖θ w.2‖ * ‖(1 + w.1 * Complex.I) * (1 + w.2 * Complex.I) /
          ((1 + w.1 * Complex.I) + (1 + w.2 * Complex.I))‖
        ≤ ‖η w.1‖ * ‖θ w.2‖ * ((1 + |w.1|) * (1 + |w.2|)) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = ((1 + |w.1|) * ‖η w.1‖) * ((1 + |w.2|) * ‖θ w.2‖) := by ring

lemma int_M {ι : Type} [Fintype ι] (L : ℝ) (hL : 0 < L) (c0 : ℂ) (η θ : ι → ℝ → ℂ)
    (hη : ∀ l, Continuous (η l) ∧ ∀ A : ℕ, Integrable (fun ξ : ℝ => (1 + |ξ|) ^ A * ‖η l ξ‖))
    (hθ : ∀ l, Continuous (θ l) ∧ ∀ A : ℕ, Integrable (fun ξ : ℝ => (1 + |ξ|) ^ A * ‖θ l ξ‖)) :
    Integrable (fun ω : ι → ℝ × ℝ => (∏ l, η l (ω l).1 * θ l (ω l).2) *
      (c0 * ∏ l, ((1 + (ω l).1 * Complex.I) / L) * ((1 + (ω l).2 * Complex.I) / L) /
        ((1 + (ω l).1 * Complex.I) / L + (1 + (ω l).2 * Complex.I) / L))) := by
  have key : ∀ ω : ι → ℝ × ℝ, (∏ l, η l (ω l).1 * θ l (ω l).2) *
      (c0 * ∏ l, ((1 + (ω l).1 * Complex.I) / L) * ((1 + (ω l).2 * Complex.I) / L) /
        ((1 + (ω l).1 * Complex.I) / L + (1 + (ω l).2 * Complex.I) / L)) =
      c0 * (1 / (L:ℂ)) ^ Fintype.card ι * ∏ l, (fun (l : ι) (w : ℝ × ℝ) => η l w.1 * θ l w.2 *
        ((1 + w.1 * Complex.I) * (1 + w.2 * Complex.I) /
        ((1 + w.1 * Complex.I) + (1 + w.2 * Complex.I)))) l (ω l) := by
    intro ω
    simp_rw [factor_eq L hL.ne']
    simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    ring
  simp_rw [key]
  refine Integrable.const_mul ?_ _
  exact Integrable.fintype_prod (fun l => one_integrable (η l) (θ l) (hη l) (hθ l))

lemma int_exp_mul (η : ℝ → ℂ) (hη : Continuous η ∧ Integrable η) (a : ℝ) :
    Integrable (fun x : ℝ => η x * Complex.exp (-(1 + x * Complex.I) * (a : ℂ))) := by
  refine Integrable.mono' (hη.2.norm.mul_const (Real.exp (-a))) ?_ ?_
  · apply Continuous.aestronglyMeasurable
    exact hη.1.mul (by fun_prop)
  · refine Filter.Eventually.of_forall (fun x => ?_)
    rw [norm_mul, Complex.norm_exp]
    apply le_of_eq
    congr 2
    simp

lemma cpow_eq (n : ℕ) (hn : 1 ≤ n) (x L : ℝ) :
    (n : ℂ) ^ (-((1 + x * Complex.I) / L)) =
      Complex.exp (-(1 + x * Complex.I) * ((Real.log n / L : ℝ) : ℂ)) := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [Complex.cpow_def_of_ne_zero hn', ← Complex.natCast_log]
  congr 1
  push_cast
  ring

lemma term_eq {ι : Type} [Fintype ι] (L : ℝ)
    (F G : ι → ℝ → ℝ) (η θ : ι → ℝ → ℂ)
    (hη : ∀ l, Continuous (η l) ∧ Integrable (η l)) (hθ : ∀ l, Continuous (θ l) ∧ Integrable (θ l))
    (hFη : ∀ l x, (F l x : ℂ) = ∫ ξ : ℝ, η l ξ * Complex.exp (-(1 + ξ * Complex.I) * x))
    (hGθ : ∀ l x, (G l x : ℂ) = ∫ ξ : ℝ, θ l ξ * Complex.exp (-(1 + ξ * Complex.I) * x))
    (c : ℂ) (d e : ι → ℕ) (hd : ∀ l, 1 ≤ d l) (he : ∀ l, 1 ≤ e l) :
    c * ∏ l, ((F l (log (d l) / L) : ℂ) * (G l (log (e l) / L) : ℂ)) =
      (∫ ω : ι → ℝ × ℝ, (∏ l, η l (ω l).1 * θ l (ω l).2) *
        (c * ∏ l, ((d l : ℂ) ^ (-((1 + (ω l).1 * Complex.I) / L)) *
          (e l : ℂ) ^ (-((1 + (ω l).2 * Complex.I) / L))))) ∧
    Integrable (fun ω : ι → ℝ × ℝ => (∏ l, η l (ω l).1 * θ l (ω l).2) *
        (c * ∏ l, ((d l : ℂ) ^ (-((1 + (ω l).1 * Complex.I) / L)) *
          (e l : ℂ) ^ (-((1 + (ω l).2 * Complex.I) / L))))) := by
  set f : ι → ℝ × ℝ → ℂ := fun l w =>
    (η l w.1 * Complex.exp (-(1 + w.1 * Complex.I) * ((log (d l) / L : ℝ) : ℂ))) *
    (θ l w.2 * Complex.exp (-(1 + w.2 * Complex.I) * ((log (e l) / L : ℝ) : ℂ))) with hf
  have hpt : ∀ ω : ι → ℝ × ℝ, (∏ l, η l (ω l).1 * θ l (ω l).2) *
        (c * ∏ l, ((d l : ℂ) ^ (-((1 + (ω l).1 * Complex.I) / L)) *
          (e l : ℂ) ^ (-((1 + (ω l).2 * Complex.I) / L)))) = c * ∏ l, f l (ω l) := by
    intro ω
    simp only [hf, cpow_eq _ (hd _), cpow_eq _ (he _), Finset.prod_mul_distrib]
    ring
  have hint : ∀ l, Integrable (f l) := fun l =>
    (int_exp_mul (η l) (hη l) _).mul_prod (int_exp_mul (θ l) (hθ l) _)
  have hval : ∀ l, ∫ w, f l w = (F l (log (d l) / L) : ℂ) * (G l (log (e l) / L) : ℂ) := by
    intro l
    rw [hFη, hGθ]
    exact integral_prod_mul
      (fun x : ℝ => η l x * Complex.exp (-(1 + x * Complex.I) * ((log (d l) / L : ℝ) : ℂ)))
      (fun x : ℝ => θ l x * Complex.exp (-(1 + x * Complex.I) * ((log (e l) / L : ℝ) : ℂ)))
  simp_rw [hpt]
  refine ⟨?_, (Integrable.fintype_prod hint).const_mul c⟩
  rw [integral_const_mul, integral_fintype_prod_volume_eq_prod f]
  simp_rw [hval]

lemma fourier_sum {ι : Type} [Fintype ι] [DecidableEq ι] (D : Finset ℕ) (hD : ∀ d ∈ D, 1 ≤ d) (L : ℝ)
    (F G : ι → ℝ → ℝ) (η θ : ι → ℝ → ℂ)
    (hη : ∀ l, Continuous (η l) ∧ Integrable (η l)) (hθ : ∀ l, Continuous (θ l) ∧ Integrable (θ l))
    (hFη : ∀ l x, (F l x : ℂ) = ∫ ξ : ℝ, η l ξ * Complex.exp (-(1 + ξ * Complex.I) * x))
    (hGθ : ∀ l x, (G l x : ℂ) = ∫ ξ : ℝ, θ l ξ * Complex.exp (-(1 + ξ * Complex.I) * x))
    (c : (ι → ℕ) → (ι → ℕ) → ℂ) :
    (∑ d ∈ Fintype.piFinset (fun _ : ι => D), ∑ e ∈ Fintype.piFinset (fun _ : ι => D),
      c d e * ∏ l, ((F l (log (d l) / L) : ℂ) * (G l (log (e l) / L) : ℂ))) =
    (∫ ω : ι → ℝ × ℝ, (∏ l, η l (ω l).1 * θ l (ω l).2) *
      ∑ d ∈ Fintype.piFinset (fun _ : ι => D), ∑ e ∈ Fintype.piFinset (fun _ : ι => D),
      c d e * ∏ l, ((d l : ℂ) ^ (-((1 + (ω l).1 * Complex.I) / L)) *
        (e l : ℂ) ^ (-((1 + (ω l).2 * Complex.I) / L)))) ∧
    Integrable (fun ω : ι → ℝ × ℝ => (∏ l, η l (ω l).1 * θ l (ω l).2) *
      ∑ d ∈ Fintype.piFinset (fun _ : ι => D), ∑ e ∈ Fintype.piFinset (fun _ : ι => D),
      c d e * ∏ l, ((d l : ℂ) ^ (-((1 + (ω l).1 * Complex.I) / L)) *
        (e l : ℂ) ^ (-((1 + (ω l).2 * Complex.I) / L)))) := by
  have hmem : ∀ d ∈ Fintype.piFinset (fun _ : ι => D), ∀ l, 1 ≤ d l := by
    intro d hd l
    exact hD _ (Fintype.mem_piFinset.mp hd l)
  have hT := fun d (hd : d ∈ Fintype.piFinset (fun _ : ι => D))
    e (he : e ∈ Fintype.piFinset (fun _ : ι => D)) =>
    term_eq L F G η θ hη hθ hFη hGθ (c d e) d e (hmem d hd) (hmem e he)
  have hrw : (fun ω : ι → ℝ × ℝ => (∏ l, η l (ω l).1 * θ l (ω l).2) *
      ∑ d ∈ Fintype.piFinset (fun _ : ι => D), ∑ e ∈ Fintype.piFinset (fun _ : ι => D),
      c d e * ∏ l, ((d l : ℂ) ^ (-((1 + (ω l).1 * Complex.I) / L)) *
        (e l : ℂ) ^ (-((1 + (ω l).2 * Complex.I) / L)))) =
      fun ω => ∑ d ∈ Fintype.piFinset (fun _ : ι => D), ∑ e ∈ Fintype.piFinset (fun _ : ι => D),
        (∏ l, η l (ω l).1 * θ l (ω l).2) *
        (c d e * ∏ l, ((d l : ℂ) ^ (-((1 + (ω l).1 * Complex.I) / L)) *
        (e l : ℂ) ^ (-((1 + (ω l).2 * Complex.I) / L)))) := by
    funext ω
    simp_rw [Finset.mul_sum]
  have hintd : ∀ d ∈ Fintype.piFinset (fun _ : ι => D), Integrable (fun ω : ι → ℝ × ℝ =>
      ∑ e ∈ Fintype.piFinset (fun _ : ι => D), (∏ l, η l (ω l).1 * θ l (ω l).2) *
        (c d e * ∏ l, ((d l : ℂ) ^ (-((1 + (ω l).1 * Complex.I) / L)) *
        (e l : ℂ) ^ (-((1 + (ω l).2 * Complex.I) / L))))) := by
    intro d hd
    exact integrable_finsetSum _ (fun e he => (hT d hd e he).2)
  rw [hrw]
  refine ⟨?_, integrable_finsetSum _ hintd⟩
  rw [integral_finsetSum _ hintd]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  rw [integral_finsetSum _ (fun e he => (hT d hd e he).2)]
  exact Finset.sum_congr rfl (fun e he => (hT d hd e he).1)


/-! ### from comb -/

lemma comb_D_ne (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) : ∏ p ∈ S, p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun p hp => (hS p hp).ne_zero)

lemma comb_dvd_D (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (p : ℕ) (hp : p.Prime) :
    p ∣ ∏ q ∈ S, q ↔ p ∈ S := by
  have h := Nat.primeFactors_prod hS
  constructor
  · intro hd
    rw [← h, Nat.mem_primeFactors]
    exact ⟨hp, hd, comb_D_ne S hS⟩
  · intro hm
    exact Finset.dvd_prod_of_mem _ hm

lemma comb_pf_lcm (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (a.lcm b).primeFactors = a.primeFactors ∪ b.primeFactors := by
  ext p
  simp only [Nat.mem_primeFactors, Finset.mem_union]
  constructor
  · rintro ⟨hp, hd, -⟩
    have : p ∣ a * b := hd.trans (Nat.lcm_dvd_mul a b)
    rcases (Nat.Prime.dvd_mul hp).mp this with h | h
    · exact Or.inl ⟨hp, h, ha⟩
    · exact Or.inr ⟨hp, h, hb⟩
  · rintro (⟨hp, h, -⟩ | ⟨hp, h, -⟩)
    · exact ⟨hp, h.trans (Nat.dvd_lcm_left a b), Nat.lcm_ne_zero ha hb⟩
    · exact ⟨hp, h.trans (Nat.dvd_lcm_right a b), Nat.lcm_ne_zero ha hb⟩

lemma comb_mu_D (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ((μ (∏ p ∈ S, p) : ℤ) : ℂ) = ∏ p ∈ S, (-1 : ℂ) := by
  rw [ArithmeticFunction.IsMultiplicative.map_prod_of_prime
    ArithmeticFunction.isMultiplicative_moebius S hS]
  push_cast
  exact Finset.prod_congr rfl (fun p hp => by
    rw [ArithmeticFunction.moebius_apply_prime (hS p hp)]; simp)

lemma comb_cpow_D (S : Finset ℕ) (s : ℂ) :
    (((∏ p ∈ S, p : ℕ)) : ℂ) ^ s = ∏ p ∈ S, (p : ℂ) ^ s := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Nat.cast_mul,
      Complex.natCast_mul_natCast_cpow, ih]

lemma comb_sqf_D (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) : Squarefree (∏ p ∈ S, p) := by
  refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq ↦ ?_)
    fun p hp ↦ (hS p hp).squarefree
  simp only [← Nat.coprime_iff_isRelPrime]
  exact (Nat.coprime_primes (hS p hp) (hS q hq)).mpr hpq

/-- Per-prime sum. -/
lemma comb_local {ι : Type} [Fintype ι] [DecidableEq ι] (g : ι → Bool × Bool → ℂ)
    (hg : ∀ l, g l (false, false) = 1) :
    ∑ c : ι → Bool × Bool,
      (if (∀ i j, i ≠ j → c i = (false, false) ∨ c j = (false, false)) then
        ∏ l, g l (c l) else 0) = 1 + ∑ l, (∑ v, g l v - 1) := by
  set z : Bool × Bool := (false, false) with hz
  set O := (univ : Finset (ι → Bool × Bool)).filter
    (fun c => ∀ i j, i ≠ j → c i = z ∨ c j = z) with hO
  have hzO : (fun _ => z) ∈ O := by simp [hO]
  rw [← Finset.sum_filter, ← hO, ← Finset.add_sum_erase _ _ hzO]
  simp only [hg, Finset.prod_const_one]
  congr 1
  have : ∀ l, ∑ v, g l v - 1 = ∑ v ∈ univ.erase z, g l v := by
    intro l
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), hg]
  simp only [this]
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun x _ => Function.update (fun _ => z) x.1 x.2) ?_ ?_ ?_ ?_
  · rintro ⟨l, v⟩ hlv
    simp only [Finset.mem_product, Finset.mem_erase, Finset.mem_univ] at hlv
    simp only [Finset.mem_erase, hO, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h => hlv.2.1 ?_, fun i j hij => ?_⟩
    · have := congrFun h l
      simpa using this
    · by_cases hi : i = l
      · subst hi
        right; simp [Function.update_of_ne (Ne.symm hij)]
      · left; simp [Function.update_of_ne hi]
  · rintro ⟨l, v⟩ hlv ⟨l', v'⟩ hlv' h
    simp only [Finset.mem_product, Finset.mem_erase, Finset.mem_univ] at hlv hlv'
    by_cases hl : l = l'
    · subst hl
      have := congrFun h l
      simp at this
      simp [this]
    · exfalso
      have := congrFun h l
      simp [Function.update_of_ne hl] at this
      exact hlv.2.1 this
  · intro c hc
    simp only [Finset.mem_erase, hO, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    obtain ⟨hne, hok⟩ := hc
    have : ∃ l, c l ≠ z := by
      by_contra hcon
      push Not at hcon
      exact hne (funext hcon)
    obtain ⟨l, hl⟩ := this
    refine ⟨(l, c l), by simp [hl], ?_⟩
    funext m
    by_cases hm : m = l
    · subst hm; simp
    · rw [Function.update_of_ne hm]
      rcases hok l m (Ne.symm hm) with h | h
      · exact absurd h hl
      · exact h.symm
  · rintro ⟨l, v⟩ hlv
    rw [Fintype.prod_eq_single l]
    · simp
    · intro m hm
      rw [Function.update_of_ne hm, hz, hg]


lemma comb_val {ι : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) (hp : p ≠ 0) (r : ℝ)
    (s t : ι → ℂ) :
    ∑ c : ι → Bool × Bool,
      (if (∀ i j, i ≠ j → c i = (false, false) ∨ c j = (false, false)) then
        ∏ l, (fun v : Bool × Bool => (if v.1 then -(p : ℂ) ^ (-s l) else 1) *
          (if v.2 then -(p : ℂ) ^ (-t l) else 1) *
          (if (v.1 = true ∨ v.2 = true) then (r : ℂ) else 1)) (c l) else 0) =
    1 + (r : ℂ) * ∑ l, (-(p:ℂ) ^ (-s l) - (p:ℂ) ^ (-t l) + (p:ℂ) ^ (-(s l + t l))) := by
  refine (comb_local (fun l (v : Bool × Bool) => (if v.1 then -(p : ℂ) ^ (-s l) else 1) *
          (if v.2 then -(p : ℂ) ^ (-t l) else 1) *
          (if (v.1 = true ∨ v.2 = true) then (r : ℂ) else 1)) (by intro l; simp)).trans ?_
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  simp
  rw [Complex.cpow_add _ _ (by exact_mod_cast hp)]
  ring

section kappa
variable {κ : Type} [Fintype κ] [DecidableEq κ] (pr : κ → ℕ) (hpi : Function.Injective pr)
  (hpp : ∀ k, (pr k).Prime)
include hpi hpp

lemma comb_img_prime (q : κ → Prop) [DecidablePred q] :
    ∀ p ∈ (univ.filter q).image pr, p.Prime := by
  intro p hp
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hp
  exact hpp k

omit hpp in
lemma comb_prod_img (f : ℕ → ℂ) (q : κ → Prop) [DecidablePred q] :
    ∏ p ∈ (univ.filter q).image pr, f p = ∏ k, if q k then f (pr k) else 1 := by
  rw [Finset.prod_image (fun x _ y _ h => hpi h), Finset.prod_filter]

lemma comb_l {ι : Type} (r : ℕ → ℝ) (s t : ι → ℂ) (Φ : κ → ι → Bool × Bool) (l : ι) :
    ((μ (∏ p ∈ (univ.filter (fun k => (Φ k l).1 = true)).image pr, p) : ℤ) : ℂ) *
      ((μ (∏ p ∈ (univ.filter (fun k => (Φ k l).2 = true)).image pr, p) : ℤ) : ℂ) *
      (∏ p ∈ ((∏ p ∈ (univ.filter (fun k => (Φ k l).1 = true)).image pr, p).lcm
        (∏ p ∈ (univ.filter (fun k => (Φ k l).2 = true)).image pr, p)).primeFactors, (r p : ℂ)) *
    ((((∏ p ∈ (univ.filter (fun k => (Φ k l).1 = true)).image pr, p : ℕ)) : ℂ) ^ (-s l) *
      (((∏ p ∈ (univ.filter (fun k => (Φ k l).2 = true)).image pr, p : ℕ)) : ℂ) ^ (-t l)) =
    ∏ k, ((if (Φ k l).1 then -(pr k : ℂ) ^ (-s l) else 1) *
      (if (Φ k l).2 then -(pr k : ℂ) ^ (-t l) else 1) *
      (if ((Φ k l).1 = true ∨ (Φ k l).2 = true) then (r (pr k) : ℂ) else 1)) := by
  have hA := comb_img_prime pr hpi hpp (fun k => (Φ k l).1 = true)
  have hB := comb_img_prime pr hpi hpp (fun k => (Φ k l).2 = true)
  rw [comb_pf_lcm _ _ (comb_D_ne _ hA) (comb_D_ne _ hB), Nat.primeFactors_prod hA,
    Nat.primeFactors_prod hB, ← Finset.image_union, ← Finset.filter_or,
    comb_mu_D _ hA, comb_mu_D _ hB, comb_cpow_D, comb_cpow_D,
    comb_prod_img pr hpi, comb_prod_img pr hpi, comb_prod_img pr hpi, comb_prod_img pr hpi,
    comb_prod_img pr hpi, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun k _ => ?_)
  rcases Φ k l with ⟨x, y⟩
  cases x <;> cases y <;> simp <;> ring

lemma comb_pf_mul {ι : Type} (Φ : κ → ι → Bool × Bool) (i : ι) :
    ((∏ p ∈ (univ.filter (fun k => (Φ k i).1 = true)).image pr, p) *
      (∏ p ∈ (univ.filter (fun k => (Φ k i).2 = true)).image pr, p)).primeFactors =
    (univ.filter (fun k => (Φ k i).1 = true ∨ (Φ k i).2 = true)).image pr := by
  have hA := comb_img_prime pr hpi hpp (fun k => (Φ k i).1 = true)
  have hB := comb_img_prime pr hpi hpp (fun k => (Φ k i).2 = true)
  rw [Nat.primeFactors_mul (comb_D_ne _ hA) (comb_D_ne _ hB), Nat.primeFactors_prod hA,
    Nat.primeFactors_prod hB, ← Finset.image_union, ← Finset.filter_or]

lemma comb_cop {ι : Type} (Φ : κ → ι → Bool × Bool) :
    (∀ i j, i ≠ j →
      ((∏ p ∈ (univ.filter (fun k => (Φ k i).1 = true)).image pr, p) *
        (∏ p ∈ (univ.filter (fun k => (Φ k i).2 = true)).image pr, p)).Coprime
      ((∏ p ∈ (univ.filter (fun k => (Φ k j).1 = true)).image pr, p) *
        (∏ p ∈ (univ.filter (fun k => (Φ k j).2 = true)).image pr, p))) ↔
    ∀ k, ∀ i j, i ≠ j → Φ k i = (false, false) ∨ Φ k j = (false, false) := by
  have hne : ∀ i, ((∏ p ∈ (univ.filter (fun k => (Φ k i).1 = true)).image pr, p) *
        (∏ p ∈ (univ.filter (fun k => (Φ k i).2 = true)).image pr, p)) ≠ 0 := fun i =>
    mul_ne_zero (comb_D_ne _ (comb_img_prime pr hpi hpp _))
      (comb_D_ne _ (comb_img_prime pr hpi hpp _))
  have key : ∀ i j, ((∏ p ∈ (univ.filter (fun k => (Φ k i).1 = true)).image pr, p) *
        (∏ p ∈ (univ.filter (fun k => (Φ k i).2 = true)).image pr, p)).Coprime
      ((∏ p ∈ (univ.filter (fun k => (Φ k j).1 = true)).image pr, p) *
        (∏ p ∈ (univ.filter (fun k => (Φ k j).2 = true)).image pr, p)) ↔
      ∀ k, Φ k i = (false, false) ∨ Φ k j = (false, false) := by
    intro i j
    rw [← Nat.disjoint_primeFactors (hne i) (hne j), comb_pf_mul pr hpi hpp,
      comb_pf_mul pr hpi hpp, Finset.disjoint_image hpi, Finset.disjoint_filter]
    refine forall_congr' (fun k => ?_)
    rcases Φ k i with ⟨x, y⟩
    rcases Φ k j with ⟨x', y'⟩
    cases x <;> cases y <;> cases x' <;> cases y' <;> simp
  simp only [key]
  exact ⟨fun h k i j hij => h i j hij k, fun h i j hij k => h k i j hij⟩

lemma comb_term {ι : Type} [Fintype ι] [DecidableEq ι] (r : ℕ → ℝ) (s t : ι → ℂ) (Φ : κ → ι → Bool × Bool) (d e : ι → ℕ)
    (hd : ∀ l, d l = ∏ p ∈ (univ.filter (fun k => (Φ k l).1 = true)).image pr, p)
    (he : ∀ l, e l = ∏ p ∈ (univ.filter (fun k => (Φ k l).2 = true)).image pr, p) :
    (if (∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) then
        ∏ l, ((μ (d l) : ℂ) * (μ (e l) : ℂ) * ∏ p ∈ ((d l).lcm (e l)).primeFactors, (r p : ℂ))
        else 0) *
      ∏ l, ((d l : ℂ) ^ (-s l) * (e l : ℂ) ^ (-t l)) =
    ∏ k, (if (∀ i j, i ≠ j → Φ k i = (false, false) ∨ Φ k j = (false, false)) then
      ∏ l, (fun v : Bool × Bool => (if v.1 then -(pr k : ℂ) ^ (-s l) else 1) *
        (if v.2 then -(pr k : ℂ) ^ (-t l) else 1) *
        (if (v.1 = true ∨ v.2 = true) then (r (pr k) : ℂ) else 1)) (Φ k l) else 0) := by
  have hd' : d = fun l => ∏ p ∈ (univ.filter (fun k => (Φ k l).1 = true)).image pr, p :=
    funext hd
  have he' : e = fun l => ∏ p ∈ (univ.filter (fun k => (Φ k l).2 = true)).image pr, p :=
    funext he
  subst hd' he'
  by_cases hc : ∀ k, ∀ i j, i ≠ j → Φ k i = (false, false) ∨ Φ k j = (false, false)
  · rw [if_pos ((comb_cop pr hpi hpp Φ).mpr hc),
      Finset.prod_congr rfl (fun k _ => if_pos (hc k)), ← Finset.prod_mul_distrib]
    simp only [comb_l pr hpi hpp]
    exact Finset.prod_comm
  · rw [if_neg (mt (comb_cop pr hpi hpp Φ).mp hc), zero_mul]
    push Not at hc
    obtain ⟨k, hk⟩ := hc
    refine (Finset.prod_eq_zero (Finset.mem_univ k) (if_neg ?_)).symm
    push Not
    exact hk

end kappa

lemma comb_sub_mem (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (T : Finset P) :
    ∏ p ∈ T.image Subtype.val, p ∈ (∏ p ∈ P, p).divisors := by
  rw [Nat.mem_divisors]
  refine ⟨Finset.prod_dvd_prod_of_subset _ _ _ ?_, comb_D_ne P hP⟩
  intro x hx
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hx
  exact k.2

lemma comb_sub_eq (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (d : ℕ)
    (hd : d ∈ (∏ p ∈ P, p).divisors) :
    ∏ p ∈ ((univ : Finset P).filter (fun k => k.1 ∣ d)).image Subtype.val, p = d := by
  rw [Nat.mem_divisors] at hd
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact hd.2 (Nat.eq_zero_of_zero_dvd hd.1)
  have himg : ((univ : Finset P).filter (fun k => k.1 ∣ d)).image Subtype.val =
      d.primeFactors := by
    ext p
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Nat.mem_primeFactors]
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨hP k.1 k.2, hk, hd0⟩
    · rintro ⟨hp, hpd, -⟩
      exact ⟨⟨p, (comb_dvd_D P hP p hp).mp (hpd.trans hd.1)⟩, hpd, rfl⟩
  rw [himg]
  exact Nat.prod_primeFactors_of_squarefree ((comb_sqf_D P hP).squarefree_of_dvd hd.1)

lemma comb {ι : Type} [Fintype ι] [DecidableEq ι] (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (r : ℕ → ℝ) (s t : ι → ℂ) :
    (∑ d ∈ Fintype.piFinset (fun _ : ι => (∏ p ∈ P, p).divisors),
      ∑ e ∈ Fintype.piFinset (fun _ : ι => (∏ p ∈ P, p).divisors),
      (if (∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) then
        ∏ l, ((μ (d l) : ℂ) * (μ (e l) : ℂ) * ∏ p ∈ ((d l).lcm (e l)).primeFactors, (r p : ℂ))
        else 0) *
      ∏ l, ((d l : ℂ) ^ (-s l) * (e l : ℂ) ^ (-t l))) =
    ∏ p ∈ P, (1 + (r p : ℂ) *
      ∑ l, (-(p:ℂ) ^ (-s l) - (p:ℂ) ^ (-t l) + (p:ℂ) ^ (-(s l + t l)))) := by
  have hpi : Function.Injective (Subtype.val : P → ℕ) := Subtype.val_injective
  have hpp : ∀ k : P, (k.1).Prime := fun k => hP k.1 k.2
  conv_rhs => rw [← Finset.prod_coe_sort]
  rw [Finset.prod_congr rfl (fun k _ => (comb_val (ι := ι) k.1 (hpp k).ne_zero (r k.1) s t).symm)]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ, ← Finset.sum_product']
  symm
  refine Finset.sum_nbij'
    (fun Φ => ((fun l => ∏ p ∈ (univ.filter (fun k => (Φ k l).1 = true)).image Subtype.val, p),
      (fun l => ∏ p ∈ (univ.filter (fun k => (Φ k l).2 = true)).image Subtype.val, p)))
    (fun de => fun k l => (decide (k.1 ∣ de.1 l), decide (k.1 ∣ de.2 l))) ?_ ?_ ?_ ?_ ?_
  · intro Φ _
    simp only [Finset.mem_product, Fintype.mem_piFinset]
    exact ⟨fun l => comb_sub_mem P hP _, fun l => comb_sub_mem P hP _⟩
  · intro _ _
    exact Finset.mem_univ _
  · intro Φ _
    funext k l
    have h1 := comb_dvd_D _ (comb_img_prime Subtype.val hpi hpp (fun k => (Φ k l).1 = true))
      k.1 (hpp k)
    have h2 := comb_dvd_D _ (comb_img_prime Subtype.val hpi hpp (fun k => (Φ k l).2 = true))
      k.1 (hpp k)
    rw [hpi.mem_finset_image] at h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    ext
    · simp only [h1, decide_eq_true_eq]
      cases (Φ k l).1 <;> simp
    · simp only [h2, decide_eq_true_eq]
      cases (Φ k l).2 <;> simp
  · rintro ⟨d, e⟩ hde
    simp only [Finset.mem_product, Fintype.mem_piFinset] at hde
    simp only [decide_eq_true_eq]
    ext l
    · exact comb_sub_eq P hP (d l) (hde.1 l)
    · exact comb_sub_eq P hP (e l) (hde.2 l)
  · intro Φ _
    exact (comb_term Subtype.val hpi hpp r s t Φ _ _ (fun l => rfl) (fun l => rfl)).symm


/-! ### from onedim -/

lemma one_dim_norm_z (x : ℝ) : ‖(1 + x * Complex.I : ℂ)‖ ≤ 1 + |x| := by
  calc ‖(1 + x * Complex.I : ℂ)‖ ≤ ‖(1 : ℂ)‖ + ‖(x * Complex.I : ℂ)‖ := norm_add_le _ _
    _ = 1 + |x| := by simp

lemma one_dim_norm_exp (x u : ℝ) :
    ‖Complex.exp (-(1 + x * Complex.I) * u)‖ = Real.exp (-u) := by
  rw [Complex.norm_exp]
  congr 1
  simp

lemma one_dim_inner (a b : ℂ) (x y : ℝ) :
    ∫ u in Set.Ici (0:ℝ), (a * (1 + x * Complex.I) * Complex.exp (-(1 + x * Complex.I) * u)) *
      (b * (1 + y * Complex.I) * Complex.exp (-(1 + y * Complex.I) * u)) =
    a * b * ((1 + x * Complex.I) * (1 + y * Complex.I) /
      ((1 + x * Complex.I) + (1 + y * Complex.I))) := by
  have h1 : ∀ u : ℝ, (a * (1 + x * Complex.I) * Complex.exp (-(1 + x * Complex.I) * u)) *
      (b * (1 + y * Complex.I) * Complex.exp (-(1 + y * Complex.I) * u)) =
      (a * b * ((1 + x * Complex.I) * (1 + y * Complex.I))) *
        Complex.exp ((-((1 + x * Complex.I) + (1 + y * Complex.I))) * u) := by
    intro u
    have : (-((1 + x * Complex.I) + (1 + y * Complex.I))) * (u : ℂ) =
        -(1 + x * Complex.I) * u + -(1 + y * Complex.I) * u := by ring
    rw [this, Complex.exp_add]
    ring
  simp_rw [h1]
  rw [integral_const_mul, integral_Ici_eq_integral_Ioi]
  have hre : (-((1 + x * Complex.I) + (1 + y * Complex.I))).re < 0 := by
    simp
  rw [integral_exp_mul_complex_Ioi hre 0]
  have hne : ((1 + x * Complex.I) + (1 + y * Complex.I)) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  field_simp

lemma one_dim (F G : ℝ → ℝ) (η θ : ℝ → ℂ)
    (hη : Continuous η ∧ ∀ A : ℕ, Integrable (fun ξ : ℝ => (1 + |ξ|) ^ A * ‖η ξ‖))
    (hθ : Continuous θ ∧ ∀ A : ℕ, Integrable (fun ξ : ℝ => (1 + |ξ|) ^ A * ‖θ ξ‖))
    (hF : ∀ x : ℝ, ((deriv F x : ℝ) : ℂ) =
      -∫ ξ : ℝ, η ξ * (1 + ξ * Complex.I) * Complex.exp (-(1 + ξ * Complex.I) * x))
    (hG : ∀ x : ℝ, ((deriv G x : ℝ) : ℂ) =
      -∫ ξ : ℝ, θ ξ * (1 + ξ * Complex.I) * Complex.exp (-(1 + ξ * Complex.I) * x)) :
    ∫ ω : ℝ × ℝ, η ω.1 * θ ω.2 * ((1 + ω.1 * Complex.I) * (1 + ω.2 * Complex.I) /
      ((1 + ω.1 * Complex.I) + (1 + ω.2 * Complex.I))) =
    ((∫ t in Set.Ici (0:ℝ), deriv F t * deriv G t : ℝ) : ℂ) := by
  set f : ℝ × ℝ → ℝ → ℂ := fun ω u =>
    (η ω.1 * (1 + ω.1 * Complex.I) * Complex.exp (-(1 + ω.1 * Complex.I) * u)) *
      (θ ω.2 * (1 + ω.2 * Complex.I) * Complex.exp (-(1 + ω.2 * Complex.I) * u)) with hf
  have hL : ∀ ω : ℝ × ℝ, η ω.1 * θ ω.2 * ((1 + ω.1 * Complex.I) * (1 + ω.2 * Complex.I) /
      ((1 + ω.1 * Complex.I) + (1 + ω.2 * Complex.I))) = ∫ u in Set.Ici (0:ℝ), f ω u := by
    intro ω
    rw [hf]
    exact (one_dim_inner _ _ _ _).symm
  simp_rw [hL]
  -- integrability
  have hg : Integrable (fun x : ℝ => (1 + |x|) ^ 1 * ‖η x‖) := hη.2 1
  have hh : Integrable (fun x : ℝ => (1 + |x|) ^ 1 * ‖θ x‖) := hθ.2 1
  have hk : Integrable (fun u : ℝ => Real.exp (-2 * u)) (volume.restrict (Set.Ici (0:ℝ))) := by
    have := exp_neg_integrableOn_Ioi 0 (b := 2) (by norm_num)
    exact (integrableOn_Ici_iff_integrableOn_Ioi).2 this
  have hbound := (hg.mul_prod hh).mul_prod hk
  have hint : Integrable (Function.uncurry f)
      ((volume : Measure (ℝ × ℝ)).prod (volume.restrict (Set.Ici (0:ℝ)))) := by
    refine hbound.mono' ?_ ?_
    · apply Continuous.aestronglyMeasurable
      have h1 := hη.1
      have h2 := hθ.1
      rw [hf]
      fun_prop
    · refine Filter.Eventually.of_forall (fun p => ?_)
      simp only [Function.uncurry, hf, norm_mul, one_dim_norm_exp, pow_one]
      have e1 := one_dim_norm_z p.1.1
      have e2 := one_dim_norm_z p.1.2
      have : Real.exp (-2 * p.2) = Real.exp (-p.2) * Real.exp (-p.2) := by
        rw [← Real.exp_add]; ring_nf
      rw [this]
      have n1 := norm_nonneg (η p.1.1)
      have n2 := norm_nonneg (θ p.1.2)
      have x1 := Real.exp_pos (-p.2)
      calc ‖η p.1.1‖ * ‖(1 + (p.1.1 : ℂ) * Complex.I)‖ * Real.exp (-p.2) *
            (‖θ p.1.2‖ * ‖(1 + (p.1.2 : ℂ) * Complex.I)‖ * Real.exp (-p.2))
          = (‖(1 + (p.1.1 : ℂ) * Complex.I)‖ * ‖η p.1.1‖) *
            (‖(1 + (p.1.2 : ℂ) * Complex.I)‖ * ‖θ p.1.2‖) *
            (Real.exp (-p.2) * Real.exp (-p.2)) := by ring
        _ ≤ ((1 + |p.1.1|) * ‖η p.1.1‖) * ((1 + |p.1.2|) * ‖θ p.1.2‖) *
            (Real.exp (-p.2) * Real.exp (-p.2)) := by gcongr
  rw [integral_integral_swap hint]
  have hR : ∀ u : ℝ, ∫ ω : ℝ × ℝ, f ω u = ((deriv F u * deriv G u : ℝ) : ℂ) := by
    intro u
    rw [hf]
    simp only
    rw [Measure.volume_eq_prod, integral_prod_mul (fun x : ℝ =>
      η x * (1 + x * Complex.I) * Complex.exp (-(1 + x * Complex.I) * u))
      (fun y : ℝ => θ y * (1 + y * Complex.I) * Complex.exp (-(1 + y * Complex.I) * u))]
    push_cast
    rw [hF u, hG u]
    ring
  simp_rw [hR]
  exact integral_ofReal


/-! ### from err -/

lemma norm_one_add_le (x : ℝ) : ‖(1 + x * Complex.I : ℂ)‖ ≤ 1 + |x| := by
  calc ‖(1 + x * Complex.I : ℂ)‖ ≤ ‖(1:ℂ)‖ + ‖(x:ℂ) * Complex.I‖ := norm_add_le _ _
    _ = 1 + |x| := by simp [Complex.norm_real]

lemma norm_f_le (L x y : ℝ) (hL : 0 < L) :
    ‖((1 + x * Complex.I) / L) * ((1 + y * Complex.I) / L) /
        ((1 + x * Complex.I) / L + (1 + y * Complex.I) / L)‖ ≤ (1 + |x|) * (1 + |y|) / L := by
  have hLc : (L:ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have hsum : (1 + x * Complex.I : ℂ) + (1 + y * Complex.I) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  have e : ((1 + x * Complex.I) / L) * ((1 + y * Complex.I) / L) /
        ((1 + x * Complex.I) / L + (1 + y * Complex.I) / L) =
      (1 + x * Complex.I) * (1 + y * Complex.I) / (L * ((1 + x * Complex.I) + (1 + y * Complex.I))) := by
    field_simp
  rw [e, norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL]
  have hre : (2:ℝ) ≤ ‖(1 + x * Complex.I : ℂ) + (1 + y * Complex.I)‖ := by
    have := Complex.re_le_norm ((1 + x * Complex.I : ℂ) + (1 + y * Complex.I))
    simp at this
    norm_num at this ⊢
    linarith
  have h1 := norm_one_add_le x
  have h2 := norm_one_add_le y
  have hn : ‖(1 + x * Complex.I : ℂ)‖ * ‖(1 + y * Complex.I : ℂ)‖ ≤ (1 + |x|) * (1 + |y|) :=
    mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
  rw [div_le_div_iff₀ (by positivity) hL]
  have : 0 ≤ (1 + |x|) * (1 + |y|) := by positivity
  have h3 := mul_le_mul_of_nonneg_right hn hL.le
  have h4 : 0 ≤ (1 + |x|) * (1 + |y|) * L * (‖(1 + x * Complex.I : ℂ) + (1 + y * Complex.I)‖ - 1) :=
    mul_nonneg (mul_nonneg this hL.le) (by linarith)
  nlinarith

lemma single_le_prod_real {ι : Type} [Fintype ι] (g : ι → ℝ) (hg : ∀ l, 1 ≤ g l) (j : ι) :
    g j ≤ ∏ l, g l := by
  rw [← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ j)]
  have h1 : 1 ≤ ∏ l ∈ Finset.univ.erase j, g l := Finset.one_le_prod (fun l _ => hg l)
  have := hg j
  nlinarith

lemma err_point {ι : Type} [Fintype ι] (L δ c0 : ℝ) (hL : 1 ≤ L) (hδ : 0 ≤ δ) (hc0 : 0 ≤ c0)
    (A : ℕ) (η θ : ι → ℝ → ℂ) (K : ℂ) (ω : ι → ℝ × ℝ)
    (hK1 : ‖K‖ ≤ (1 + L) ^ (6 * Fintype.card ι))
    (hK2 : (∀ l, |(ω l).1| ≤ √L ∧ |(ω l).2| ≤ √L) →
      ‖K - (c0 : ℂ) * ∏ l, ((1 + (ω l).1 * Complex.I) / L) * ((1 + (ω l).2 * Complex.I) / L) /
        ((1 + (ω l).1 * Complex.I) / L + (1 + (ω l).2 * Complex.I) / L)‖ ≤
      δ * c0 * ∏ l, ‖((1 + (ω l).1 * Complex.I) / L) * ((1 + (ω l).2 * Complex.I) / L) /
        ((1 + (ω l).1 * Complex.I) / L + (1 + (ω l).2 * Complex.I) / L)‖) :
    ‖(∏ l, η l (ω l).1 * θ l (ω l).2) * K - (∏ l, η l (ω l).1 * θ l (ω l).2) *
      ((c0 : ℂ) * ∏ l, ((1 + (ω l).1 * Complex.I) / L) * ((1 + (ω l).2 * Complex.I) / L) /
        ((1 + (ω l).1 * Complex.I) / L + (1 + (ω l).2 * Complex.I) / L))‖ ≤
    (δ * c0 / L ^ Fintype.card ι + ((1 + L) ^ (6 * Fintype.card ι) + c0 / L ^ Fintype.card ι) /
      √L ^ A) *
    ∏ l, ((1 + |(ω l).1|) ^ (A + 1) * ‖η l (ω l).1‖ * ((1 + |(ω l).2|) ^ (A + 1) * ‖θ l (ω l).2‖)) := by
  have hL0 : 0 < L := by linarith
  set M : ℂ := (c0 : ℂ) * ∏ l, ((1 + (ω l).1 * Complex.I) / L) * ((1 + (ω l).2 * Complex.I) / L) /
        ((1 + (ω l).1 * Complex.I) / L + (1 + (ω l).2 * Complex.I) / L) with hM
  set Q : ℝ := ∏ l, ((1 + |(ω l).1|) * (1 + |(ω l).2|)) with hQ
  have hab : ∀ l, 1 ≤ (1 + |(ω l).1|) * (1 + |(ω l).2|) := fun l =>
    one_le_mul_of_one_le_of_one_le (by linarith [abs_nonneg (ω l).1])
      (by linarith [abs_nonneg (ω l).2])
  have hQ1 : 1 ≤ Q := Finset.one_le_prod (fun l _ => hab l)
  set B : ℝ := (1 + L) ^ (6 * Fintype.card ι) with hB
  have hB0 : 0 ≤ B := by positivity
  have hLk : 0 < L ^ Fintype.card ι := by positivity
  have hfprod : ∏ l, ‖((1 + (ω l).1 * Complex.I) / L) * ((1 + (ω l).2 * Complex.I) / L) /
        ((1 + (ω l).1 * Complex.I) / L + (1 + (ω l).2 * Complex.I) / L)‖ ≤ Q / L ^ Fintype.card ι := by
    calc _ ≤ ∏ l, ((1 + |(ω l).1|) * (1 + |(ω l).2|) / L) :=
          Finset.prod_le_prod (fun l _ => norm_nonneg _) (fun l _ => norm_f_le L _ _ hL0)
      _ = Q / L ^ Fintype.card ι := by
          rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]
  have hMn : ‖M‖ ≤ c0 * (Q / L ^ Fintype.card ι) := by
    rw [hM, norm_mul, norm_prod, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc0]
    exact mul_le_mul_of_nonneg_left hfprod hc0
  have hQA : Q ≤ Q ^ (A + 1) := le_self_pow₀ hQ1 (by omega)
  have hc1 : 0 ≤ δ * c0 / L ^ Fintype.card ι := by positivity
  have hc2 : 0 ≤ (B + c0 / L ^ Fintype.card ι) / √L ^ A := by positivity
  have key : ‖K - M‖ ≤ (δ * c0 / L ^ Fintype.card ι + (B + c0 / L ^ Fintype.card ι) / √L ^ A) *
      Q ^ (A + 1) := by
    by_cases hgood : ∀ l, |(ω l).1| ≤ √L ∧ |(ω l).2| ≤ √L
    · have h := hK2 hgood
      calc ‖K - M‖ ≤ δ * c0 * (Q / L ^ Fintype.card ι) :=
            h.trans (mul_le_mul_of_nonneg_left hfprod (mul_nonneg hδ hc0))
        _ = δ * c0 / L ^ Fintype.card ι * Q := by ring
        _ ≤ δ * c0 / L ^ Fintype.card ι * Q ^ (A + 1) := mul_le_mul_of_nonneg_left hQA hc1
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          linarith
    · push Not at hgood
      obtain ⟨j, hj⟩ := hgood
      have hsj : √L ≤ (1 + |(ω j).1|) * (1 + |(ω j).2|) := by
        have hx0 := abs_nonneg (ω j).1
        have hy0 := abs_nonneg (ω j).2
        by_cases h1 : |(ω j).1| ≤ √L
        · have h2 := hj h1
          nlinarith
        · push Not at h1
          nlinarith
      have hsQ : √L ≤ Q := hsj.trans (single_le_prod_real _ hab j)
      have hsA : √L ^ A ≤ Q ^ A := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsQ A
      have hsA0 : 0 < √L ^ A := by
        have : 0 < √L := Real.sqrt_pos.mpr hL0
        positivity
      have hKM : ‖K - M‖ ≤ (B + c0 / L ^ Fintype.card ι) * Q := by
        calc ‖K - M‖ ≤ ‖K‖ + ‖M‖ := norm_sub_le _ _
          _ ≤ B + c0 * (Q / L ^ Fintype.card ι) := add_le_add hK1 hMn
          _ ≤ B * Q + c0 / L ^ Fintype.card ι * Q := by
              have : B ≤ B * Q := le_mul_of_one_le_right hB0 hQ1
              have e : c0 * (Q / L ^ Fintype.card ι) = c0 / L ^ Fintype.card ι * Q := by ring
              linarith
          _ = (B + c0 / L ^ Fintype.card ι) * Q := by ring
      calc ‖K - M‖ ≤ (B + c0 / L ^ Fintype.card ι) * Q := hKM
        _ = (B + c0 / L ^ Fintype.card ι) / √L ^ A * √L ^ A * Q := by
            field_simp
        _ ≤ (B + c0 / L ^ Fintype.card ι) / √L ^ A * Q ^ A * Q := by
            gcongr
        _ = (B + c0 / L ^ Fintype.card ι) / √L ^ A * Q ^ (A + 1) := by ring
        _ ≤ _ := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            linarith
  have hprod : ∏ l, ((1 + |(ω l).1|) ^ (A + 1) * ‖η l (ω l).1‖ *
      ((1 + |(ω l).2|) ^ (A + 1) * ‖θ l (ω l).2‖)) =
      Q ^ (A + 1) * ∏ l, (‖η l (ω l).1‖ * ‖θ l (ω l).2‖) := by
    rw [hQ, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun l _ => ?_)
    rw [mul_pow]; ring
  rw [hprod, ← mul_sub, norm_mul, norm_prod]
  simp_rw [norm_mul]
  have hn0 : 0 ≤ ∏ l, (‖η l (ω l).1‖ * ‖θ l (ω l).2‖) :=
    Finset.prod_nonneg (fun l _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  calc (∏ l, (‖η l (ω l).1‖ * ‖θ l (ω l).2‖)) * ‖K - M‖
      ≤ (∏ l, (‖η l (ω l).1‖ * ‖θ l (ω l).2‖)) *
        ((δ * c0 / L ^ Fintype.card ι + (B + c0 / L ^ Fintype.card ι) / √L ^ A) * Q ^ (A + 1)) :=
        mul_le_mul_of_nonneg_left key hn0
    _ = _ := by ring

lemma s_bounds (L x : ℝ) (hL : 1 ≤ L) :
    ((1 + x * Complex.I) / L).re = 1 / L ∧
    (|x| ≤ √L → ‖(1 + x * Complex.I) / (L:ℂ)‖ ≤ 2 / √L) := by
  refine ⟨?_, fun hx => ?_⟩
  · rw [Complex.div_ofReal_re]; simp
  · have hL0 : 0 < L := by linarith
    have hs1 : 1 ≤ √L := Real.one_le_sqrt.mpr hL
    have hs0 : 0 < √L := by linarith
    have hsq : √L * √L = L := Real.mul_self_sqrt hL0.le
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL0, div_le_div_iff₀ hL0 hs0]
    have := norm_one_add_le x
    calc ‖(1 + x * Complex.I : ℂ)‖ * √L ≤ (1 + |x|) * √L :=
          mul_le_mul_of_nonneg_right this hs0.le
      _ ≤ 2 * L := by nlinarith


lemma final_arith (k A : ℕ) (hA : A = 14 * k + 2) (L c0 δ η CΨ : ℝ) (hL : 1 ≤ L) (hc0 : 1 ≤ c0)
    (hCΨ : 0 ≤ CΨ) (hη : 0 < η) (hδ : δ = η / (2 * (CΨ + 1)))
    (hLbig : 2 * (64 ^ k + 1) * (CΨ + 1) / η + 2 ≤ L) :
    (δ * c0 / L ^ k + ((1 + L) ^ (6 * k) + c0 / L ^ k) / √L ^ A) * CΨ ≤ η * (c0 / L ^ k) := by
  have hL0 : 0 < L := by linarith
  have hsA : √L ^ A = L ^ (7 * k + 1) := by
    rw [hA, show 14 * k + 2 = 2 * (7 * k + 1) by ring, pow_mul, Real.sq_sqrt hL0.le]
  rw [hsA]
  set s := L ^ k with hs
  have hs0 : 0 < s := by positivity
  have hP : L ^ (7 * k + 1) = L ^ (6 * k) * s * L := by
    rw [hs, ← pow_add, ← pow_succ]; ring_nf
  have hB : (1 + L) ^ (6 * k) ≤ 64 ^ k * L ^ (6 * k) := by
    calc (1 + L) ^ (6 * k) ≤ (2 * L) ^ (6 * k) := pow_le_pow_left₀ (by linarith) (by linarith) _
      _ = 64 ^ k * L ^ (6 * k) := by rw [mul_pow, pow_mul]; norm_num
  have h6 : 0 < L ^ (6 * k) := by positivity
  have h6' : 1 ≤ L ^ (6 * k) := one_le_pow₀ hL
  -- second term bound
  have h2 : ((1 + L) ^ (6 * k) + c0 / s) / L ^ (7 * k + 1) ≤ (64 ^ k + 1) * c0 / (s * L) := by
    rw [hP, div_le_div_iff₀ (by positivity) (by positivity)]
    have h64 : (1:ℝ) ≤ 64 ^ k := one_le_pow₀ (by norm_num)
    have e : ((1 + L) ^ (6 * k) + c0 / s) * (s * L) = ((1 + L) ^ (6 * k) * s + c0) * L := by
      field_simp
    rw [e]
    have : (1 + L) ^ (6 * k) * s + c0 ≤ (64 ^ k + 1) * c0 * L ^ (6 * k) * s := by
      have t1 : (1 + L) ^ (6 * k) * s ≤ 64 ^ k * c0 * L ^ (6 * k) * s := by
        have : 64 ^ k * L ^ (6 * k) ≤ 64 ^ k * c0 * L ^ (6 * k) := by
          have := mul_le_mul_of_nonneg_left hc0 (by positivity : (0:ℝ) ≤ 64 ^ k * L ^ (6 * k))
          nlinarith
        nlinarith
      have t2 : c0 ≤ c0 * L ^ (6 * k) * s := by
        have : 1 ≤ L ^ (6 * k) * s := one_le_mul_of_one_le_of_one_le h6' (one_le_pow₀ hL)
        nlinarith
      nlinarith
    calc ((1 + L) ^ (6 * k) * s + c0) * L ≤ ((64 ^ k + 1) * c0 * L ^ (6 * k) * s) * L :=
          mul_le_mul_of_nonneg_right this hL0.le
      _ = (64 ^ k + 1) * c0 * (L ^ (6 * k) * s * L) := by ring
  have hd : δ * CΨ ≤ η / 2 := by
    rw [hδ, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hq : (64 ^ k + 1) * CΨ / L ≤ η / 2 := by
    have hq0 : 2 * (64 ^ k + 1) * (CΨ + 1) / η ≤ L := by linarith
    rw [div_le_iff₀ hη] at hq0
    rw [div_le_div_iff₀ hL0 (by norm_num)]
    nlinarith [pow_pos (by norm_num : (0:ℝ) < 64) k]
  calc (δ * c0 / s + ((1 + L) ^ (6 * k) + c0 / s) / L ^ (7 * k + 1)) * CΨ
      ≤ (δ * c0 / s + (64 ^ k + 1) * c0 / (s * L)) * CΨ := by gcongr
    _ = c0 / s * (δ * CΨ + (64 ^ k + 1) * CΨ / L) := by field_simp
    _ ≤ c0 / s * (η / 2 + η / 2) := by gcongr
    _ = η * (c0 / s) := by ring


theorem gen (hF : H1) (hK : H2) (r : ℕ → ℝ) (hr : ∀ p : ℕ, p.Prime → |r p - 1 / p| ≤ 2 / p ^ 2) :
  ∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
  (F G : ι → ℝ → ℝ),
  (∀ l, ContDiff ℝ (⊤ : ℕ∞) (F l) ∧ HasCompactSupport (F l) ∧
    ContDiff ℝ (⊤ : ℕ∞) (G l) ∧ HasCompactSupport (G l)) →
  (∀ t : ι → ℝ, (∀ l, 0 ≤ t l) → (∏ l, F l (t l) ≠ 0 ∨ ∏ l, G l (t l) ≠ 0) → ∑ l, t l ≤ 1) →
  ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ Z : ℕ,
  (Z = 1 ∨ (Z.Prime ∧ c * log (log (N:ℝ)) ≤ (Z:ℝ))) →
  ∀ W : ℕ, W = ∏ p ∈ (range (⌊ε * log N⌋₊ + 1)).filter (fun p => p.Prime ∧ p ≠ Z), p →
  |(∑ d ∈ Fintype.piFinset fun _ : ι => Icc 1 N, ∑ e ∈ Fintype.piFinset fun _ : ι => Icc 1 N,
  if (∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) ∧ (∏ i, d i * e i).Coprime (W * Z) then
  (∏ i, (μ (d i) : ℝ)) * (∏ l, F l (log (d l) / log N)) * ((∏ i, (μ (e i) : ℝ)) *
  ∏ l, G l (log (e l) / log N)) * ∏ i, ∏ p ∈ ((d i).lcm (e i)).primeFactors, r p else 0) -
  (∏ l, ∫ t in Set.Ici (0:ℝ), deriv (F l) t * deriv (G l) t) *
  (W / (φ W * log N)) ^ Fintype.card ι| ≤ η * (W / (φ W * log N)) ^ Fintype.card ι := by
  intro c hc ε hε hε1 ι _ _ F G hFG hsupp η hη
  choose ηF hηFc hηFi hηFr using fun l => hF (F l) (hFG l).1 (hFG l).2.1
  choose θG hθGc hθGi hθGr using fun l => hF (G l) (hFG l).2.2.1 (hFG l).2.2.2
  have hηint : ∀ l, Integrable (ηF l) := fun l => by
    have := hηFi l 0
    simp only [pow_zero, one_mul] at this
    exact (integrable_norm_iff (hηFc l).aestronglyMeasurable).1 this
  have hθint : ∀ l, Integrable (θG l) := fun l => by
    have := hθGi l 0
    simp only [pow_zero, one_mul] at this
    exact (integrable_norm_iff (hθGc l).aestronglyMeasurable).1 this
  set k := Fintype.card ι with hk
  set A : ℕ := 14 * k + 2 with hA
  set Ψ : (ι → ℝ × ℝ) → ℝ := fun ω => ∏ l, ((1 + |(ω l).1|) ^ (A + 1) * ‖ηF l (ω l).1‖ *
      ((1 + |(ω l).2|) ^ (A + 1) * ‖θG l (ω l).2‖)) with hΨ
  have hΨint : Integrable Ψ := by
    have h1 : ∀ l, Integrable (fun z : ℝ × ℝ => (1 + |z.1|) ^ (A + 1) * ‖ηF l z.1‖ *
        ((1 + |z.2|) ^ (A + 1) * ‖θG l z.2‖)) := fun l => by
      rw [Measure.volume_eq_prod]
      exact (hηFi l (A + 1)).mul_prod (hθGi l (A + 1))
    exact Integrable.fintype_prod (f := fun l (z : ℝ × ℝ) => (1 + |z.1|) ^ (A + 1) *
      ‖ηF l z.1‖ * ((1 + |z.2|) ^ (A + 1) * ‖θG l z.2‖)) h1
  set CΨ := ∫ ω, Ψ ω with hCΨdef
  have hCΨ : 0 ≤ CΨ := integral_nonneg (fun ω => Finset.prod_nonneg (fun l _ => by positivity))
  set δ := η / (2 * (CΨ + 1)) with hδ
  have hδpos : 0 < δ := by positivity
  obtain ⟨N₁, hN₁⟩ := hK c hc ε hε hε1 ι δ hδpos
  set L0 : ℝ := 2 * (64 ^ k + 1) * (CΨ + 1) / η + 2 with hL0
  refine ⟨max N₁ (max 3 ⌈Real.exp L0⌉₊), ?_⟩
  intro N hN Z hZ W hW
  have hN1 : N₁ ≤ N := le_of_max_le_left hN
  have hN3 : 3 ≤ N := le_trans (le_max_left _ _) (le_of_max_le_right hN)
  have hNe : ⌈Real.exp L0⌉₊ ≤ N := le_trans (le_max_right _ _) (le_of_max_le_right hN)
  have hNpos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  set L := log (N:ℝ) with hLdef
  have hL1 : 1 ≤ L := by
    rw [hLdef, ← Real.log_exp 1]
    apply Real.log_le_log (Real.exp_pos 1)
    have h3 : (3:ℝ) ≤ N := by exact_mod_cast hN3
    linarith [Real.exp_one_lt_d9]
  have hLpos : 0 < L := by linarith
  have hLbig : L0 ≤ L := by
    rw [hLdef, ← Real.log_exp L0]
    apply Real.log_le_log (Real.exp_pos _)
    exact (Nat.le_ceil _).trans (by exact_mod_cast hNe)
  set X : ℕ := ⌈(N:ℝ) ^ L⌉₊ + N + 1 with hXdef
  have hXN : N < X := by omega
  have hXL : (N:ℝ) ^ L ≤ X := (Nat.le_ceil _).trans (by rw [hXdef]; push_cast; linarith)
  have hWpos : 0 < W := by
    rw [hW]; exact Finset.prod_pos (fun p hp => (Finset.mem_filter.1 hp).2.1.pos)
  have hZpos : 0 < Z := by rcases hZ with h | h; · omega
                           · exact h.1.pos
  have hWZ : 0 < W * Z := Nat.mul_pos hWpos hZpos
  rw [extend F G hsupp r N X W Z (by omega) hXN hWZ]
  set P := (range X).filter (fun p => p.Prime ∧ p.Coprime (W * Z)) with hPdef
  have hPprime : ∀ p ∈ P, p.Prime := fun p hp => (Finset.mem_filter.1 hp).2.1
  set D := (∏ p ∈ P, p).divisors with hDdef
  have hD1 : ∀ d ∈ D, 1 ≤ d := fun d hd => Nat.pos_of_mem_divisors hd
  set c0 : ℝ := ((W:ℝ) / (φ W : ℝ)) ^ k with hc0
  have hφpos : 0 < φ W := Nat.totient_pos.2 hWpos
  have hc01 : 1 ≤ c0 := by
    apply one_le_pow₀
    rw [le_div_iff₀ (by exact_mod_cast hφpos), one_mul]
    exact_mod_cast Nat.totient_le W
  have hc0C : ((c0:ℝ):ℂ) = ((W:ℂ) / (φ W : ℂ)) ^ k := by rw [hc0]; push_cast; rfl
  have hB : ((W:ℝ) / (φ W * L)) ^ k = c0 / L ^ k := by
    rw [hc0, div_mul_eq_div_div, div_pow]
  set Φ : (ι → ℝ × ℝ) → ℂ := fun ω => ∏ l, ηF l (ω l).1 * θG l (ω l).2 with hΦ
  set Kp : (ι → ℝ × ℝ) → ℂ := fun ω => ∏ p ∈ P, (1 + (r p : ℂ) *
      ∑ l, (-(p:ℂ) ^ (-((1 + (ω l).1 * Complex.I) / L)) - (p:ℂ) ^ (-((1 + (ω l).2 * Complex.I) / L)) +
        (p:ℂ) ^ (-((1 + (ω l).1 * Complex.I) / L + (1 + (ω l).2 * Complex.I) / L)))) with hKp
  set M : (ι → ℝ × ℝ) → ℂ := fun ω => (c0 : ℂ) * ∏ l, ((1 + (ω l).1 * Complex.I) / L) *
      ((1 + (ω l).2 * Complex.I) / L) / ((1 + (ω l).1 * Complex.I) / L + (1 + (ω l).2 * Complex.I) / L)
    with hM
  obtain ⟨hFS, hFSint⟩ := fourier_sum D hD1 L F G ηF θG (fun l => ⟨hηFc l, hηint l⟩)
    (fun l => ⟨hθGc l, hθint l⟩) (fun l x => (hηFr l x).1) (fun l x => (hθGr l x).1)
    (fun d e => if (∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) then
        ∏ l, ((μ (d l) : ℂ) * (μ (e l) : ℂ) * ∏ p ∈ ((d l).lcm (e l)).primeFactors, (r p : ℂ))
        else 0)
  have hfun : (fun ω : ι → ℝ × ℝ => (∏ l, ηF l (ω l).1 * θG l (ω l).2) *
      ∑ d ∈ Fintype.piFinset (fun _ : ι => D), ∑ e ∈ Fintype.piFinset (fun _ : ι => D),
      (if (∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) then
        ∏ l, ((μ (d l) : ℂ) * (μ (e l) : ℂ) * ∏ p ∈ ((d l).lcm (e l)).primeFactors, (r p : ℂ))
        else 0) * ∏ l, ((d l : ℂ) ^ (-((1 + (ω l).1 * Complex.I) / L)) *
        (e l : ℂ) ^ (-((1 + (ω l).2 * Complex.I) / L)))) = fun ω => Φ ω * Kp ω := by
    funext ω
    congr 1
    exact comb P hPprime r (fun l => (1 + (ω l).1 * Complex.I) / L)
      (fun l => (1 + (ω l).2 * Complex.I) / L)
  beta_reduce at hFS hFSint
  rw [hfun] at hFS hFSint
  have hFS' := hFS
  have hFSint' := hFSint
  have hI1 := (cast_sum D L F G r).trans hFS'
  have hMint' : Integrable (fun ω => Φ ω * M ω) := by
    have := int_M L hLpos (c0:ℂ) ηF θG (fun l => ⟨hηFc l, hηFi l⟩) (fun l => ⟨hθGc l, hθGi l⟩)
    exact this
  have hm := main_term L hLpos (c0:ℂ) ηF θG
    (fun l => ((∫ t in Set.Ici (0:ℝ), deriv (F l) t * deriv (G l) t : ℝ) : ℂ))
    (fun l => one_dim (F l) (G l) (ηF l) (θG l) ⟨hηFc l, hηFi l⟩ ⟨hθGc l, hθGi l⟩
      (fun x => (hηFr l x).2) (fun x => (hθGr l x).2))
  set a : ℝ := δ * c0 / L ^ k + ((1 + L) ^ (6 * k) + c0 / L ^ k) / √L ^ A with ha
  have herr : ‖(∫ ω, Φ ω * Kp ω) - ∫ ω, Φ ω * M ω‖ ≤ a * CΨ := by
    rw [← integral_sub hFSint' hMint']
    calc ‖∫ ω, (Φ ω * Kp ω - Φ ω * M ω)‖ ≤ ∫ ω, a * Ψ ω := by
          refine norm_integral_le_of_norm_le (hΨint.const_mul a) (Eventually.of_forall fun ω => ?_)
          have hst : ∀ l, ((fun l => (1 + (ω l).1 * Complex.I) / (L:ℂ)) l).re = 1 / log (N:ℝ) ∧
              ((fun l => (1 + (ω l).2 * Complex.I) / (L:ℂ)) l).re = 1 / log (N:ℝ) :=
            fun l => ⟨(s_bounds L _ hL1).1, (s_bounds L _ hL1).1⟩
          have hKK := hN₁ N hN1 Z hZ W hW X hXL r hr (fun l => (1 + (ω l).1 * Complex.I) / (L:ℂ))
            (fun l => (1 + (ω l).2 * Complex.I) / (L:ℂ)) hst
          refine err_point L δ c0 hL1 hδpos.le (by linarith) A ηF θG (Kp ω) ω hKK.1 ?_
          intro hgood
          rw [hc0C]
          exact hKK.2 (fun l => ⟨(s_bounds L _ hL1).2 (hgood l).1, (s_bounds L _ hL1).2 (hgood l).2⟩)
      _ = a * CΨ := integral_const_mul _ _
  have hfinal := final_arith k A hA L c0 δ η CΨ hL1 hc01 hCΨ hη hδ hLbig
  have hmR : (((∏ l, ∫ t in Set.Ici (0:ℝ), deriv (F l) t * deriv (G l) t) *
      ((W:ℝ) / (φ W * L)) ^ k : ℝ) : ℂ) = ∫ ω, Φ ω * M ω := by
    rw [show (∫ ω, Φ ω * M ω) = _ from hm, hB]
    push_cast
    ring
  refine le_trans (le_of_eq ?_) (herr.trans (hfinal.trans_eq (by rw [hB])))
  rw [← hI1, ← hmR, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]


lemma hr_one (p : ℕ) (hp : p.Prime) : |(fun p : ℕ => 1 / (p:ℝ)) p - 1 / p| ≤ 2 / p ^ 2 := by
  simp only [sub_self, abs_zero]; positivity

lemma hr_two (p : ℕ) (hp : p.Prime) :
    |(fun p : ℕ => 1 / ((p:ℝ) - 1)) p - 1 / p| ≤ 2 / p ^ 2 := by
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h1 : (0:ℝ) < (p:ℝ) - 1 := by linarith
  have hp0 : (0:ℝ) < p := by linarith
  have heq : 1 / ((p:ℝ) - 1) - 1 / p = 1 / (p * ((p:ℝ) - 1)) := by
    field_simp; ring
  simp only
  rw [heq, abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem main : H1 → H2 → L44.H1 ∧ L44.H2 := by
  intro hF hK
  constructor
  · intro c hc ε hε hε1 ι _ _ F G hFG hsupp η hη
    obtain ⟨N₀, hN₀⟩ := gen hF hK _ hr_one c hc ε hε hε1 ι F G hFG hsupp η hη
    refine ⟨N₀, fun N hN Z hZ W hW => ?_⟩
    have e := sum_div_eq (ι := ι) N W Z F G (fun a b => ((a.lcm b : ℕ) : ℝ))
      (fun p => 1 / (p:ℝ)) recip_lcm
    beta_reduce at e
    rw [e]
    exact hN₀ N hN Z hZ W hW
  · intro c hc ε hε hε1 ι _ _ F G hFG hsupp η hη
    obtain ⟨N₀, hN₀⟩ := gen hF hK _ hr_two c hc ε hε hε1 ι F G hFG hsupp η hη
    refine ⟨N₀, fun N hN Z hZ W hW => ?_⟩
    have e := sum_div_eq (ι := ι) N W Z F G (fun a b => ((φ (a.lcm b) : ℕ) : ℝ))
      (fun p => 1 / ((p:ℝ) - 1)) recip_phi_lcm
    beta_reduce at e
    rw [e]
    exact hN₀ N hN Z hZ W hW


end L44R

theorem L44.solution1 : L44.H1 := (L44R.main L44R.H1_holds L44R.H2_proof).1

theorem L44.solution2 : L44.H2 := (L44R.main L44R.H1_holds L44R.H2_proof).2



-- ===== from BfmP1 =====

open Filter Real Finset MeasureTheory
open scoped Classical Nat ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius

namespace Target1

def H1 : Prop :=
∀ c : ℝ, 0 < c → ∀ k : ℕ, 0 < k → ∀ δ : ℝ, 0 < δ → δ < 1 / 20 → ∀ (m:ℕ) (F : Fin m → Fin k → ℝ → ℝ),
(∀ j l, ContDiff ℝ (⊤ : ℕ∞) (F j l) ∧ HasCompactSupport (F j l) ∧ ∀ t, 0 ≤ F j l t) →
(∀ j (t : Fin k → ℝ), (∀ l, 0 ≤ t l) → ∏ l, F j l (t l) ≠ 0 → ∑ l, t l ≤ δ) →
∀ ε : ℝ, 0 < ε → ε < 1 → ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ Z : ℕ,
(Z = 1 ∨ (Z.Prime ∧ c * log (log (N:ℝ)) ≤ (Z:ℝ))) →
∀ W : ℕ, W = ∏ p ∈ (range (⌊ε * log N⌋₊ + 1)).filter (fun p => p.Prime ∧ p ≠ Z), p →
∀ I : ℝ, I = (∫ t in Set.univ.pi fun _ => Set.Ici (0:ℝ), (∑ j, ∏ l, deriv (F j l) (t l)) ^ 2) →
∀ J : Fin k → ℝ, (∀ i₀, J i₀ = ∫ t in Set.univ.pi fun i => if i = i₀ then Set.Icc (0:ℝ) 1 else Set.Ici 0,
(∫ u in Set.Ici (0:ℝ), ∑ j, ∏ l, deriv (F j l) (Function.update t i₀ u l)) ^ 2) →
(∑ d ∈ Fintype.piFinset fun _ : Fin k => Icc 1 N, ∑ e ∈ Fintype.piFinset fun _ : Fin k => Icc 1 N,
if (∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) ∧ (∏ i, d i * e i).Coprime (W * Z) then
(∏ i, (μ (d i) : ℝ)) * (∑ j, ∏ l, F j l (log (d l) / log N)) * ((∏ i, (μ (e i) : ℝ)) *
∑ j, ∏ l, F j l (log (e l) / log N)) / ∏ i, ((d i).lcm (e i) : ℝ) else 0)
≤ (1 + η) * I * (W / (φ W * log N)) ^ k ∧
∀ i₀, (1 - η) * J i₀ * (W / (φ W * log N)) ^ (k - 1) ≤
∑ d ∈ Fintype.piFinset fun _ : Fin k => Icc 1 N, ∑ e ∈ Fintype.piFinset fun _ : Fin k => Icc 1 N,
if d i₀ = 1 ∧ e i₀ = 1 ∧ (∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) ∧ (∏ i, d i * e i).Coprime (W * Z) then
(∏ i, (μ (d i) : ℝ)) * (∑ j, ∏ l, F j l (log (d l) / log N)) * ((∏ i, (μ (e i) : ℝ)) *
∑ j, ∏ l, F j l (log (e l) / log N)) / ∏ i, (φ ((d i).lcm (e i)) : ℝ) else 0

end Target1

namespace Reduction

/-- Product formula for a set integral over a box. -/
lemma setIntegral_pi_prod {ι : Type} [Fintype ι] (S : ι → Set ℝ) (h : ι → ℝ → ℝ) :
    ∫ t in Set.univ.pi S, ∏ l, h l (t l) = ∏ l, ∫ x in S l, h l x := by
  rw [volume_pi, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod]

lemma integrableOn_pi_prod {ι : Type} [Fintype ι] (S : ι → Set ℝ) (h : ι → ℝ → ℝ)
    (hi : ∀ l, IntegrableOn (h l) (S l)) :
    IntegrableOn (fun t : ι → ℝ => ∏ l, h l (t l)) (Set.univ.pi S) := by
  unfold IntegrableOn
  rw [volume_pi, Measure.restrict_pi_pi]
  exact Integrable.fintype_prod hi

lemma sq_sum_prod {ι : Type} [Fintype ι] {m : ℕ} (h : Fin m → ι → ℝ → ℝ) (t : ι → ℝ) :
    (∑ j, ∏ l, h j l (t l)) ^ 2 = ∑ j, ∑ j', ∏ l, (h j l (t l) * h j' l (t l)) := by
  rw [sq, Finset.sum_mul_sum]
  simp_rw [Finset.prod_mul_distrib]

lemma gram {ι : Type} [Fintype ι] {m : ℕ} (S : ι → Set ℝ) (h : Fin m → ι → ℝ → ℝ)
    (hi : ∀ j j' l, IntegrableOn (fun x => h j l x * h j' l x) (S l)) :
    IntegrableOn (fun t : ι → ℝ => (∑ j, ∏ l, h j l (t l)) ^ 2) (Set.univ.pi S) ∧
    ∫ t in Set.univ.pi S, (∑ j, ∏ l, h j l (t l)) ^ 2 =
      ∑ j, ∑ j', ∏ l, ∫ x in S l, h j l x * h j' l x := by
  simp_rw [sq_sum_prod]
  have hI : ∀ j j', IntegrableOn (fun t : ι → ℝ => ∏ l, (h j l (t l) * h j' l (t l)))
      (Set.univ.pi S) := fun j j' =>
    integrableOn_pi_prod S (fun l x => h j l x * h j' l x) (fun l => hi j j' l)
  refine ⟨?_, ?_⟩
  · exact integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun j' _ => hI j j'
  · rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun j' _ => hI j j']
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun j' _ => hI j j']
    refine Finset.sum_congr rfl fun j' _ => ?_
    exact setIntegral_pi_prod S (fun l x => h j l x * h j' l x)

lemma vanish {ι : Type} [Fintype ι] {m : ℕ} (S S' : ι → Set ℝ) (h : Fin m → ι → ℝ → ℝ)
    (hS' : ∀ l, S' l ⊆ S l)
    (hi : ∀ j j' l, IntegrableOn (fun x => h j l x * h j' l x) (S l))
    (hi' : ∀ j l, IntegrableOn (h j l) (S' l))
    (h0 : ∫ t in Set.univ.pi S, (∑ j, ∏ l, h j l (t l)) ^ 2 = 0) :
    ∑ j, ∏ l, ∫ x in S' l, h j l x = 0 := by
  obtain ⟨hint, -⟩ := gram S h hi
  have hae := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun t => sq_nonneg _) hint).1 h0
  have hae' : (fun t : ι → ℝ => ∑ j, ∏ l, h j l (t l)) =ᵐ[volume.restrict (Set.univ.pi S')] 0 := by
    have hsub : Set.univ.pi S' ⊆ Set.univ.pi S := Set.pi_mono fun l _ => hS' l
    have := ae_restrict_of_ae_restrict_of_subset hsub hae
    filter_upwards [this] with t ht
    simpa using ht
  have hI' : ∀ j, IntegrableOn (fun t : ι → ℝ => ∏ l, h j l (t l)) (Set.univ.pi S') :=
    fun j => integrableOn_pi_prod S' (h j) (hi' j)
  have := integral_eq_zero_of_ae hae'
  rw [integral_finsetSum _ fun j _ => hI' j] at this
  rw [← this]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact (setIntegral_pi_prod S' (h j)).symm

lemma integral_Ici_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f)
    (b : ℝ) : ∫ x in Set.Ici b, deriv f x = - f b := by
  rw [integral_Ici_eq_integral_Ioi]
  exact hc.integral_Ioi_deriv_eq (hf.of_le (by exact_mod_cast le_top)) b

lemma integrable_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f) :
    Integrable (deriv f) := by
  exact (hf.continuous_deriv (by exact_mod_cast le_top)).integrable_of_hasCompactSupport hc.deriv

lemma integrable_deriv_mul {f g : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    Integrable (fun x => deriv f x * deriv g x) := by
  exact ((hf.continuous_deriv (by exact_mod_cast le_top)).mul
    (hg.continuous_deriv (by exact_mod_cast le_top))).integrable_of_hasCompactSupport
    hc.deriv.mul_right


section Integrals

variable {m k : ℕ} (F : Fin m → Fin k → ℝ → ℝ)
  (hF : ∀ j l, ContDiff ℝ (⊤ : ℕ∞) (F j l) ∧ HasCompactSupport (F j l))
include hF

lemma I_eq :
    (∫ t in Set.univ.pi fun _ => Set.Ici (0:ℝ), (∑ j, ∏ l, deriv (F j l) (t l)) ^ 2) =
      ∑ j, ∑ j', ∏ l, ∫ x in Set.Ici (0:ℝ), deriv (F j l) x * deriv (F j' l) x :=
  (gram (fun _ => Set.Ici (0:ℝ)) (fun j l => deriv (F j l)) fun j j' l =>
    (integrable_deriv_mul (hF j l).1 (hF j l).2 (hF j' l).1).integrableOn).2

lemma I_zero
    (h0 : (∫ t in Set.univ.pi fun _ => Set.Ici (0:ℝ), (∑ j, ∏ l, deriv (F j l) (t l)) ^ 2) = 0)
    (t : Fin k → ℝ) (ht : ∀ l, 0 ≤ t l) : ∑ j, ∏ l, F j l (t l) = 0 := by
  have := vanish (fun _ => Set.Ici (0:ℝ)) (fun l => Set.Ici (t l)) (fun j l => deriv (F j l))
    (fun l => Set.Ici_subset_Ici.2 (ht l))
    (fun j j' l => (integrable_deriv_mul (hF j l).1 (hF j l).2 (hF j' l).1).integrableOn)
    (fun j l => (integrable_deriv (hF j l).1 (hF j l).2).integrableOn) h0
  simp_rw [integral_Ici_deriv (hF _ _).1 (hF _ _).2, Finset.prod_neg, ← Finset.mul_sum] at this
  exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (by norm_num))

lemma inner_eq (i₀ : Fin k) (t : Fin k → ℝ) :
    (∫ u in Set.Ici (0:ℝ), ∑ j, ∏ l, deriv (F j l) (Function.update t i₀ u l)) =
      - ∑ j, ∏ l, (if l = i₀ then (fun _ => F j i₀ 0) else deriv (F j l)) (t l) := by
  have hp : ∀ j (u : ℝ), ∏ l, deriv (F j l) (Function.update t i₀ u l) =
      deriv (F j i₀) u * ∏ l : {l // l ≠ i₀}, deriv (F j l.1) (t l.1) := by
    intro j u
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ i₀]
    simp only [Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [Function.update_of_ne l.2]
  simp_rw [hp]
  rw [integral_finsetSum _ fun j _ =>
    ((integrable_deriv (hF j i₀).1 (hF j i₀).2).mul_const _).integrableOn]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_mul_const, integral_Ici_deriv (hF j i₀).1 (hF j i₀).2,
    Fintype.prod_eq_mul_prod_subtype_ne _ i₀]
  simp only [if_true]
  rw [neg_mul]
  congr 2
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [if_neg l.2]

lemma J_integrable (i₀ : Fin k) : ∀ j j' l, IntegrableOn
    (fun x => (if l = i₀ then (fun _ => F j i₀ 0) else deriv (F j l)) x *
      (if l = i₀ then (fun _ => F j' i₀ 0) else deriv (F j' l)) x)
    ((fun i => if i = i₀ then Set.Icc (0:ℝ) 1 else Set.Ici 0) l) := by
  intro j j' l
  by_cases hl : l = i₀
  · subst hl
    simp only [if_true]
    exact integrableOn_const (by simp)
  · simp only [if_neg hl]
    exact (integrable_deriv_mul (hF j l).1 (hF j l).2 (hF j' l).1).integrableOn

lemma J_eq (i₀ : Fin k) :
    (∫ t in Set.univ.pi fun i => if i = i₀ then Set.Icc (0:ℝ) 1 else Set.Ici 0,
      (∫ u in Set.Ici (0:ℝ), ∑ j, ∏ l, deriv (F j l) (Function.update t i₀ u l)) ^ 2) =
    ∑ j, ∑ j', F j i₀ 0 * F j' i₀ 0 *
      ∏ l : {l // l ≠ i₀}, ∫ x in Set.Ici (0:ℝ), deriv (F j l.1) x * deriv (F j' l.1) x := by
  simp_rw [inner_eq F hF i₀, neg_sq]
  rw [(gram _ _ (J_integrable F hF i₀)).2]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ i₀]
  simp only [if_true]
  congr 1
  · simp
  · refine Finset.prod_congr rfl fun l _ => ?_
    simp only [if_neg l.2]

lemma J_zero (i₀ : Fin k)
    (h0 : (∫ t in Set.univ.pi fun i => if i = i₀ then Set.Icc (0:ℝ) 1 else Set.Ici 0,
      (∫ u in Set.Ici (0:ℝ), ∑ j, ∏ l, deriv (F j l) (Function.update t i₀ u l)) ^ 2) = 0)
    (t : Fin k → ℝ) (ht : ∀ l, 0 ≤ t l) (ht0 : t i₀ = 0) : ∑ j, ∏ l, F j l (t l) = 0 := by
  simp_rw [inner_eq F hF i₀, neg_sq] at h0
  have := vanish _ (fun l => if l = i₀ then Set.Icc (0:ℝ) 1 else Set.Ici (t l)) _
    (fun l => by
      by_cases hl : l = i₀
      · simp [hl]
      · simp only [if_neg hl]; exact Set.Ici_subset_Ici.2 (ht l))
    (J_integrable F hF i₀)
    (fun j l => by
      by_cases hl : l = i₀
      · subst hl; simp only [if_true]; exact integrableOn_const (by simp)
      · simp only [if_neg hl]; exact (integrable_deriv (hF j l).1 (hF j l).2).integrableOn) h0
  have key : ∀ j, ∏ l, (∫ x in (if l = i₀ then Set.Icc (0:ℝ) 1 else Set.Ici (t l)),
      (if l = i₀ then (fun _ => F j i₀ 0) else deriv (F j l)) x) =
      (-1) ^ Fintype.card {l // l ≠ i₀} * ∏ l, F j l (t l) := by
    intro j
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ i₀, Fintype.prod_eq_mul_prod_subtype_ne _ i₀]
    simp only [if_true]
    have : ∀ l : {l // l ≠ i₀}, (∫ x in (if l.1 = i₀ then Set.Icc (0:ℝ) 1 else Set.Ici (t l.1)),
        (if l.1 = i₀ then (fun _ => F j i₀ 0) else deriv (F j l.1)) x) = - F j l.1 (t l.1) := by
      intro l
      simp only [if_neg l.2]
      exact integral_Ici_deriv (hF j l.1).1 (hF j l.1).2 _
    simp_rw [this, Finset.prod_neg, ht0]
    simp
    ring
  simp_rw [key, ← Finset.mul_sum] at this
  exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (by norm_num))

end Integrals


section Sums

variable {m k : ℕ}

lemma sum4_comm {α β : Type*} (B : Finset α) (C : Finset β) (f : α → α → β → β → ℝ) :
    ∑ d ∈ B, ∑ e ∈ B, ∑ j ∈ C, ∑ j' ∈ C, f d e j j' =
      ∑ j ∈ C, ∑ j' ∈ C, ∑ d ∈ B, ∑ e ∈ B, f d e j j' := by
  have h1 : ∀ d, ∑ e ∈ B, ∑ j ∈ C, ∑ j' ∈ C, f d e j j' =
      ∑ j ∈ C, ∑ j' ∈ C, ∑ e ∈ B, f d e j j' := by
    intro d
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]

lemma S_expand (N W Z : ℕ) (F : Fin m → Fin k → ℝ → ℝ) :
    (∑ d ∈ Fintype.piFinset fun _ : Fin k => Icc 1 N, ∑ e ∈ Fintype.piFinset fun _ : Fin k => Icc 1 N,
      if (∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) ∧ (∏ i, d i * e i).Coprime (W * Z) then
      (∏ i, (μ (d i) : ℝ)) * (∑ j, ∏ l, F j l (log (d l) / log N)) * ((∏ i, (μ (e i) : ℝ)) *
      ∑ j, ∏ l, F j l (log (e l) / log N)) / ∏ i, ((d i).lcm (e i) : ℝ) else 0) =
    ∑ j, ∑ j', (∑ d ∈ Fintype.piFinset fun _ : Fin k => Icc 1 N,
      ∑ e ∈ Fintype.piFinset fun _ : Fin k => Icc 1 N,
      if (∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) ∧ (∏ i, d i * e i).Coprime (W * Z) then
      (∏ i, (μ (d i) : ℝ)) * (∏ l, F j l (log (d l) / log N)) * ((∏ i, (μ (e i) : ℝ)) *
      ∏ l, F j' l (log (e l) / log N)) / ∏ i, ((d i).lcm (e i) : ℝ) else 0) := by
  set B := Fintype.piFinset fun _ : Fin k => Icc 1 N
  have hpt : ∀ d e : Fin k → ℕ,
      (if (∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) ∧ (∏ i, d i * e i).Coprime (W * Z) then
      (∏ i, (μ (d i) : ℝ)) * (∑ j, ∏ l, F j l (log (d l) / log N)) * ((∏ i, (μ (e i) : ℝ)) *
      ∑ j, ∏ l, F j l (log (e l) / log N)) / ∏ i, ((d i).lcm (e i) : ℝ) else 0) =
      ∑ j, ∑ j', (if (∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) ∧
        (∏ i, d i * e i).Coprime (W * Z) then
      (∏ i, (μ (d i) : ℝ)) * (∏ l, F j l (log (d l) / log N)) * ((∏ i, (μ (e i) : ℝ)) *
      ∏ l, F j' l (log (e l) / log N)) / ∏ i, ((d i).lcm (e i) : ℝ) else 0) := by
    intro d e
    split_ifs
    · simp only [Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
      rw [Finset.sum_comm]
    · simp
  simp_rw [hpt]
  exact sum4_comm _ _ _


lemma prod_ext {M : Type*} [CommMonoid M] (i₀ : Fin k) (g : Fin k → ℕ → ℕ → M)
    (d e : {l // l ≠ i₀} → ℕ) :
    ∏ l, g l ((fun l => if h : l = i₀ then 1 else d ⟨l, h⟩) l)
      ((fun l => if h : l = i₀ then 1 else e ⟨l, h⟩) l) =
    g i₀ 1 1 * ∏ l : {l // l ≠ i₀}, g l.1 (d l) (e l) := by
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ i₀]
  simp only [dif_pos]
  congr 1
  refine Finset.prod_congr rfl fun l _ => ?_
  simp only [dif_neg l.2]

lemma reindex (N : ℕ) (hN : 1 ≤ N) (i₀ : Fin k) (f : (Fin k → ℕ) → ℝ) :
    ∑ d ∈ Fintype.piFinset (fun _ : Fin k => Icc 1 N), (if d i₀ = 1 then f d else 0) =
    ∑ d ∈ Fintype.piFinset (fun _ : {l // l ≠ i₀} => Icc 1 N),
      f (fun l => if h : l = i₀ then 1 else d ⟨l, h⟩) := by
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun d l => d l.1) (fun d l => if h : l = i₀ then 1 else d ⟨l, h⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro d hd
    simp only [Finset.mem_filter, Fintype.mem_piFinset] at hd ⊢
    intro l
    exact hd.1 l.1
  · intro d hd
    simp only [Finset.mem_filter, Fintype.mem_piFinset] at hd ⊢
    refine ⟨fun l => ?_, by simp⟩
    by_cases h : l = i₀
    · simp [h, hN]
    · simp only [dif_neg h]; simpa using hd ⟨l, h⟩
  · intro d hd
    simp only [Finset.mem_filter, Fintype.mem_piFinset] at hd
    funext l
    by_cases h : l = i₀
    · simp [h, hd.2]
    · simp [h]
  · intro d _
    funext l
    simp [l.2]
  · intro d hd
    simp only [Finset.mem_filter, Fintype.mem_piFinset] at hd
    congr 1
    funext l
    by_cases h : l = i₀
    · simp [h, hd.2]
    · simp [h]

lemma sum_ite_cond {α : Type*} (p : Prop) [Decidable p] (s : Finset α) (f : α → ℝ) :
    ∑ x ∈ s, (if p then f x else 0) = if p then ∑ x ∈ s, f x else 0 := by
  split_ifs <;> simp

lemma ite_and3 (a b c : Prop) [Decidable a] [Decidable b] [Decidable c] (x : ℝ) :
    (if a ∧ b ∧ c then x else 0) = if a then (if b then (if c then x else 0) else 0) else 0 := by
  by_cases ha : a <;> by_cases hb : b <;> simp [ha, hb]

lemma Sphi_expand (N W Z : ℕ) (hN : 1 ≤ N) (F : Fin m → Fin k → ℝ → ℝ) (i₀ : Fin k) :
    (∑ d ∈ Fintype.piFinset fun _ : Fin k => Icc 1 N, ∑ e ∈ Fintype.piFinset fun _ : Fin k => Icc 1 N,
      if d i₀ = 1 ∧ e i₀ = 1 ∧ (∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) ∧
        (∏ i, d i * e i).Coprime (W * Z) then
      (∏ i, (μ (d i) : ℝ)) * (∑ j, ∏ l, F j l (log (d l) / log N)) * ((∏ i, (μ (e i) : ℝ)) *
      ∑ j, ∏ l, F j l (log (e l) / log N)) / ∏ i, (φ ((d i).lcm (e i)) : ℝ) else 0) =
    ∑ j, ∑ j', F j i₀ 0 * F j' i₀ 0 *
      (∑ d ∈ Fintype.piFinset fun _ : {l // l ≠ i₀} => Icc 1 N,
      ∑ e ∈ Fintype.piFinset fun _ : {l // l ≠ i₀} => Icc 1 N,
      if (∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) ∧ (∏ i, d i * e i).Coprime (W * Z) then
      (∏ i, (μ (d i) : ℝ)) * (∏ l, F j l.1 (log (d l) / log N)) * ((∏ i, (μ (e i) : ℝ)) *
      ∏ l, F j' l.1 (log (e l) / log N)) / ∏ i, (φ ((d i).lcm (e i)) : ℝ) else 0) := by
  simp_rw [ite_and3, sum_ite_cond]
  rw [reindex N hN i₀]
  simp_rw [reindex N hN i₀]
  conv_rhs => simp only [Finset.mul_sum]
  rw [← sum4_comm]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => ?_
  have hsub : ∀ (x : {l // l ≠ i₀} → ℕ) (l : {l // l ≠ i₀}),
      (if h : l.1 = i₀ then 1 else x ⟨l.1, h⟩) = x l := fun x l => by simp [l.2]
  have hQ : ((∀ i j : Fin k, i ≠ j →
      ((if h : i = i₀ then 1 else d ⟨i, h⟩) * (if h : i = i₀ then 1 else e ⟨i, h⟩)).Coprime
      ((if h : j = i₀ then 1 else d ⟨j, h⟩) * (if h : j = i₀ then 1 else e ⟨j, h⟩))) ∧
      (∏ i, (if h : i = i₀ then 1 else d ⟨i, h⟩) * (if h : i = i₀ then 1 else e ⟨i, h⟩)).Coprime
        (W * Z)) ↔
      ((∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) ∧ (∏ i, d i * e i).Coprime (W * Z)) := by
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ i₀]
    simp only [dif_pos, hsub, one_mul]
    refine and_congr ⟨fun h i j hij => ?_, fun h i j hij => ?_⟩ Iff.rfl
    · have := h i.1 j.1 (fun h' => hij (Subtype.ext h'))
      simpa [i.2, j.2] using this
    · by_cases hi : i = i₀
      · simp [hi]
      · by_cases hj : j = i₀
        · simp [hj]
        · have := h ⟨i, hi⟩ ⟨j, hj⟩ (fun h' => hij (congrArg Subtype.val h'))
          simpa [hi, hj] using this
  by_cases hq : (∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) ∧
      (∏ i, d i * e i).Coprime (W * Z)
  · rw [if_pos (hQ.2 hq)]
    simp only [if_pos hq]
    simp only [Fintype.prod_eq_mul_prod_subtype_ne _ i₀, dif_pos, hsub]
    simp only [ArithmeticFunction.moebius_apply_one, Int.cast_one, one_mul, Nat.cast_one,
      Real.log_one, zero_div, Nat.lcm_one_left, Nat.totient_one]
    simp only [Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
    ring
  · rw [if_neg (fun h => hq (hQ.1 h))]
    simp only [if_neg hq, mul_zero, Finset.sum_const_zero]

end Sums




lemma lower_assemble {m : ℕ} (cc P S : Fin m → Fin m → ℝ) (Bk η2 C η J : ℝ)
    (h : ∀ j j', |cc j j' * (S j j' - P j j' * Bk)| ≤ |cc j j'| * (η2 * Bk))
    (hJ : J = ∑ j, ∑ j', cc j j' * P j j') (hC : ∑ j, ∑ j', |cc j j'| = C - 1)
    (h3 : (C - 1) * η2 ≤ η * J) (hBk : 0 ≤ Bk) :
    (1 - η) * J * Bk ≤ ∑ j, ∑ j', cc j j' * S j j' := by
  have hle : ∑ j, ∑ j', (cc j j' * P j j' * Bk - |cc j j'| * η2 * Bk) ≤
      ∑ j, ∑ j', cc j j' * S j j' :=
    Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun j' _ => by
      have := neg_le_of_abs_le (h j j')
      nlinarith
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, ← hJ, hC] at hle
  nlinarith [mul_le_mul_of_nonneg_right h3 hBk]

end Reduction

/-- Banks-Freiberg-Maynard, Lemma 4.4 (= Polymath8b, Lemma 4.1), 1/[d,e] form, for one pair of
product weights `prod_l F l` and `prod_l G l` with support in the simplex `sum t <= 1`. -/
def H1 : Prop :=
∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (F G : ι → ℝ → ℝ),
(∀ l, ContDiff ℝ (⊤ : ℕ∞) (F l) ∧ HasCompactSupport (F l) ∧
  ContDiff ℝ (⊤ : ℕ∞) (G l) ∧ HasCompactSupport (G l)) →
(∀ t : ι → ℝ, (∀ l, 0 ≤ t l) → (∏ l, F l (t l) ≠ 0 ∨ ∏ l, G l (t l) ≠ 0) → ∑ l, t l ≤ 1) →
∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ Z : ℕ,
(Z = 1 ∨ (Z.Prime ∧ c * log (log (N:ℝ)) ≤ (Z:ℝ))) →
∀ W : ℕ, W = ∏ p ∈ (range (⌊ε * log N⌋₊ + 1)).filter (fun p => p.Prime ∧ p ≠ Z), p →
|(∑ d ∈ Fintype.piFinset fun _ : ι => Icc 1 N, ∑ e ∈ Fintype.piFinset fun _ : ι => Icc 1 N,
if (∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) ∧ (∏ i, d i * e i).Coprime (W * Z) then
(∏ i, (μ (d i) : ℝ)) * (∏ l, F l (log (d l) / log N)) * ((∏ i, (μ (e i) : ℝ)) *
∏ l, G l (log (e l) / log N)) / ∏ i, ((d i).lcm (e i) : ℝ) else 0) -
(∏ l, ∫ t in Set.Ici (0:ℝ), deriv (F l) t * deriv (G l) t) *
(W / (φ W * log N)) ^ Fintype.card ι| ≤ η * (W / (φ W * log N)) ^ Fintype.card ι

/-- Banks-Freiberg-Maynard, Lemma 4.4 (= Polymath8b, Lemma 4.1), phi([d,e]) form: the same
asymptotic with the denominators [d,e] replaced by phi([d,e]). -/
def H2 : Prop :=
∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (F G : ι → ℝ → ℝ),
(∀ l, ContDiff ℝ (⊤ : ℕ∞) (F l) ∧ HasCompactSupport (F l) ∧
  ContDiff ℝ (⊤ : ℕ∞) (G l) ∧ HasCompactSupport (G l)) →
(∀ t : ι → ℝ, (∀ l, 0 ≤ t l) → (∏ l, F l (t l) ≠ 0 ∨ ∏ l, G l (t l) ≠ 0) → ∑ l, t l ≤ 1) →
∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ Z : ℕ,
(Z = 1 ∨ (Z.Prime ∧ c * log (log (N:ℝ)) ≤ (Z:ℝ))) →
∀ W : ℕ, W = ∏ p ∈ (range (⌊ε * log N⌋₊ + 1)).filter (fun p => p.Prime ∧ p ≠ Z), p →
|(∑ d ∈ Fintype.piFinset fun _ : ι => Icc 1 N, ∑ e ∈ Fintype.piFinset fun _ : ι => Icc 1 N,
if (∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) ∧ (∏ i, d i * e i).Coprime (W * Z) then
(∏ i, (μ (d i) : ℝ)) * (∏ l, F l (log (d l) / log N)) * ((∏ i, (μ (e i) : ℝ)) *
∏ l, G l (log (e l) / log N)) / ∏ i, (φ ((d i).lcm (e i)) : ℝ) else 0) -
(∏ l, ∫ t in Set.Ici (0:ℝ), deriv (F l) t * deriv (G l) t) *
(W / (φ W * log N)) ^ Fintype.card ι| ≤ η * (W / (φ W * log N)) ^ Fintype.card ι

open Reduction in
/-- The reduction: BFM Lemma 4.4 in both forms implies `Target1.H1`. -/
theorem main : H1 → H2 → Target1.H1 := by
  intro h1 h2 c hc k hk δ hδ hδ1 m F hF hsupp ε hε hε1 η hη
  have hF' : ∀ j l, ContDiff ℝ (⊤ : ℕ∞) (F j l) ∧ HasCompactSupport (F j l) :=
    fun j l => ⟨(hF j l).1, (hF j l).2.1⟩
  have hBnn : ∀ (N W : ℕ), 0 ≤ (W : ℝ) / (φ W * log N) := fun N W =>
    div_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _))
  have htnn : ∀ (N : ℕ) (d : Fin k → ℕ) (l : Fin k), 0 ≤ log (d l) / log N := fun N d l =>
    div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)
  set I0 : ℝ := ∫ t in Set.univ.pi fun _ => Set.Ici (0:ℝ), (∑ j, ∏ l, deriv (F j l) (t l)) ^ 2
    with hI0def
  set J0 : Fin k → ℝ := fun i₀ => ∫ t in Set.univ.pi fun i => if i = i₀ then Set.Icc (0:ℝ) 1
      else Set.Ici 0, (∫ u in Set.Ici (0:ℝ), ∑ j, ∏ l, deriv (F j l) (Function.update t i₀ u l)) ^ 2
    with hJ0def
  -- upper bound
  have EU : ∀ᶠ N : ℕ in atTop, ∀ Z : ℕ, (Z = 1 ∨ (Z.Prime ∧ c * log (log (N:ℝ)) ≤ (Z:ℝ))) →
      ∀ W : ℕ, W = ∏ p ∈ (range (⌊ε * log N⌋₊ + 1)).filter (fun p => p.Prime ∧ p ≠ Z), p →
      (∑ d ∈ Fintype.piFinset fun _ : Fin k => Icc 1 N,
        ∑ e ∈ Fintype.piFinset fun _ : Fin k => Icc 1 N,
        if (∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) ∧ (∏ i, d i * e i).Coprime (W * Z) then
        (∏ i, (μ (d i) : ℝ)) * (∑ j, ∏ l, F j l (log (d l) / log N)) * ((∏ i, (μ (e i) : ℝ)) *
        ∑ j, ∏ l, F j l (log (e l) / log N)) / ∏ i, ((d i).lcm (e i) : ℝ) else 0)
        ≤ (1 + η) * I0 * (W / (φ W * log N)) ^ k := by
    rcases (integral_nonneg (fun t => sq_nonneg _) : 0 ≤ I0).lt_or_eq with hIpos | hIzero
    · set η1 : ℝ := η * I0 / (m * m + 1) with hη1def
      have hη1 : 0 < η1 := by positivity
      have E1 : ∀ᶠ N : ℕ in atTop, ∀ j j' : Fin m, ∀ Z : ℕ,
          (Z = 1 ∨ (Z.Prime ∧ c * log (log (N:ℝ)) ≤ (Z:ℝ))) →
          ∀ W : ℕ, W = ∏ p ∈ (range (⌊ε * log N⌋₊ + 1)).filter (fun p => p.Prime ∧ p ≠ Z), p →
          |(∑ d ∈ Fintype.piFinset fun _ : Fin k => Icc 1 N,
            ∑ e ∈ Fintype.piFinset fun _ : Fin k => Icc 1 N,
            if (∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) ∧
              (∏ i, d i * e i).Coprime (W * Z) then
            (∏ i, (μ (d i) : ℝ)) * (∏ l, F j l (log (d l) / log N)) * ((∏ i, (μ (e i) : ℝ)) *
            ∏ l, F j' l (log (e l) / log N)) / ∏ i, ((d i).lcm (e i) : ℝ) else 0) -
          (∏ l, ∫ t in Set.Ici (0:ℝ), deriv (F j l) t * deriv (F j' l) t) *
          (W / (φ W * log N)) ^ k| ≤ η1 * (W / (φ W * log N)) ^ k := by
        rw [Filter.eventually_all]; intro j
        rw [Filter.eventually_all]; intro j'
        have := h1 c hc ε hε hε1 (Fin k) (F j) (F j')
          (fun l => ⟨(hF j l).1, (hF j l).2.1, (hF j' l).1, (hF j' l).2.1⟩)
          (fun t ht h => by
            rcases h with h | h
            · exact (hsupp j t ht h).trans (by linarith)
            · exact (hsupp j' t ht h).trans (by linarith)) η1 hη1
        simp only [Fintype.card_fin] at this
        obtain ⟨N0, hN0⟩ := this
        refine Filter.eventually_atTop.2 ⟨N0, fun N hN Z hZ W hW => ?_⟩
        convert hN0 N hN Z hZ W hW
      filter_upwards [E1] with N hN Z hZ W hW
      have hI : I0 = ∑ j, ∑ j', ∏ l, ∫ x in Set.Ici (0:ℝ), deriv (F j l) x * deriv (F j' l) x :=
        I_eq F hF'
      rw [S_expand]
      set Bk := ((W : ℝ) / (φ W * log N)) ^ k with hBk
      have hBk0 : 0 ≤ Bk := pow_nonneg (hBnn N W) k
      have hle := Finset.sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin m))) =>
        Finset.sum_le_sum fun j' (_ : j' ∈ (univ : Finset (Fin m))) =>
        (abs_le.1 (hN j j' Z hZ W hW)).2
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.sum_mul, ← hI] at hle
      have h3 : (m : ℝ) * (m * η1) ≤ η * I0 := by
        rw [hη1def, mul_div_assoc', mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith [hIpos, hη]
      nlinarith [mul_le_mul_of_nonneg_right h3 hBk0]
    · filter_upwards with N Z hZ W hW
      rw [show I0 = 0 from hIzero.symm, mul_zero, zero_mul]
      apply le_of_eq
      refine Finset.sum_eq_zero fun d _ => Finset.sum_eq_zero fun e _ => ?_
      have hz : ∑ j, ∏ l, F j l (log (d l) / log N) = 0 :=
        I_zero F hF' hIzero.symm _ (htnn N d)
      simp [hz]
  -- lower bound
  have EL : ∀ᶠ N : ℕ in atTop, ∀ i₀ : Fin k, ∀ Z : ℕ,
      (Z = 1 ∨ (Z.Prime ∧ c * log (log (N:ℝ)) ≤ (Z:ℝ))) →
      ∀ W : ℕ, W = ∏ p ∈ (range (⌊ε * log N⌋₊ + 1)).filter (fun p => p.Prime ∧ p ≠ Z), p →
      (1 - η) * J0 i₀ * (W / (φ W * log N)) ^ (k - 1) ≤
      ∑ d ∈ Fintype.piFinset fun _ : Fin k => Icc 1 N,
        ∑ e ∈ Fintype.piFinset fun _ : Fin k => Icc 1 N,
        if d i₀ = 1 ∧ e i₀ = 1 ∧ (∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) ∧
          (∏ i, d i * e i).Coprime (W * Z) then
        (∏ i, (μ (d i) : ℝ)) * (∑ j, ∏ l, F j l (log (d l) / log N)) * ((∏ i, (μ (e i) : ℝ)) *
        ∑ j, ∏ l, F j l (log (e l) / log N)) / ∏ i, (φ ((d i).lcm (e i)) : ℝ) else 0 := by
    rw [Filter.eventually_all]; intro i₀
    rcases (integral_nonneg (fun t => sq_nonneg _) : 0 ≤ J0 i₀).lt_or_eq with hJpos | hJzero
    · set C : ℝ := ∑ j, ∑ j', |F j i₀ 0 * F j' i₀ 0| + 1 with hCdef
      have hC1 : 1 ≤ C := by
        rw [hCdef]
        have : 0 ≤ ∑ j, ∑ j', |F j i₀ 0 * F j' i₀ 0| :=
          Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun j' _ => abs_nonneg _
        linarith
      set η2 : ℝ := η * J0 i₀ / C with hη2def
      have hη2 : 0 < η2 := by positivity
      have hcard : Fintype.card {l // l ≠ i₀} = k - 1 := by simp
      have E2 : ∀ᶠ N : ℕ in atTop, ∀ j j' : Fin m, ∀ Z : ℕ,
          (Z = 1 ∨ (Z.Prime ∧ c * log (log (N:ℝ)) ≤ (Z:ℝ))) →
          ∀ W : ℕ, W = ∏ p ∈ (range (⌊ε * log N⌋₊ + 1)).filter (fun p => p.Prime ∧ p ≠ Z), p →
          |F j i₀ 0 * F j' i₀ 0 *
            ((∑ d ∈ Fintype.piFinset fun _ : {l // l ≠ i₀} => Icc 1 N,
            ∑ e ∈ Fintype.piFinset fun _ : {l // l ≠ i₀} => Icc 1 N,
            if (∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) ∧
              (∏ i, d i * e i).Coprime (W * Z) then
            (∏ i, (μ (d i) : ℝ)) * (∏ l, F j l.1 (log (d l) / log N)) * ((∏ i, (μ (e i) : ℝ)) *
            ∏ l, F j' l.1 (log (e l) / log N)) / ∏ i, (φ ((d i).lcm (e i)) : ℝ) else 0) -
          (∏ l : {l // l ≠ i₀}, ∫ t in Set.Ici (0:ℝ), deriv (F j l.1) t * deriv (F j' l.1) t) *
          (W / (φ W * log N)) ^ (k - 1))| ≤
          |F j i₀ 0 * F j' i₀ 0| * (η2 * (W / (φ W * log N)) ^ (k - 1)) := by
        rw [Filter.eventually_all]; intro j
        rw [Filter.eventually_all]; intro j'
        by_cases hcc : F j i₀ 0 ≠ 0 ∧ F j' i₀ 0 ≠ 0
        · have hsub : ∀ (t : {l // l ≠ i₀} → ℝ) (j'' : Fin m), (∀ l, 0 ≤ t l) →
              F j'' i₀ 0 ≠ 0 → ∏ l : {l // l ≠ i₀}, F j'' l.1 (t l) ≠ 0 → ∑ l, t l ≤ 1 := by
            intro t j'' ht hc0 hp
            set t' : Fin k → ℝ := fun l => if h : l = i₀ then 0 else t ⟨l, h⟩ with ht'
            have hsub' : ∀ l : {l // l ≠ i₀}, t' l.1 = t l := fun l => by simp [ht', l.2]
            have ht'0 : ∀ l, 0 ≤ t' l := fun l => by
              by_cases h : l = i₀
              · simp [ht', h]
              · simp only [ht', dif_neg h]; exact ht _
            have hprod : ∏ l, F j'' l (t' l) ≠ 0 := by
              rw [Fintype.prod_eq_mul_prod_subtype_ne _ i₀]
              simp only [hsub']
              have : t' i₀ = 0 := by simp [ht']
              rw [this]
              exact mul_ne_zero hc0 hp
            have := hsupp j'' t' ht'0 hprod
            rw [Fintype.sum_eq_add_sum_subtype_ne _ i₀] at this
            simp only [hsub'] at this
            have : t' i₀ = 0 := by simp [ht']
            linarith
          have := h2 c hc ε hε hε1 {l // l ≠ i₀} (fun l => F j l.1) (fun l => F j' l.1)
            (fun l => ⟨(hF j l.1).1, (hF j l.1).2.1, (hF j' l.1).1, (hF j' l.1).2.1⟩)
            (fun t ht h => by
              rcases h with h | h
              · exact hsub t j ht hcc.1 h
              · exact hsub t j' ht hcc.2 h) η2 hη2
          rw [hcard] at this
          filter_upwards [Filter.eventually_atTop.2 this] with N hN Z hZ W hW
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hN Z hZ W hW) (abs_nonneg _)
        · have h0 : F j i₀ 0 * F j' i₀ 0 = 0 := by
            rw [not_and_or, not_not, not_not] at hcc
            rcases hcc with h | h <;> simp [h]
          filter_upwards with N Z hZ W hW
          simp [h0]
      filter_upwards [E2, eventually_ge_atTop 1] with N hN hN1 Z hZ W hW
      have hJ : J0 i₀ = ∑ j, ∑ j', F j i₀ 0 * F j' i₀ 0 *
          ∏ l : {l // l ≠ i₀}, ∫ x in Set.Ici (0:ℝ), deriv (F j l.1) x * deriv (F j' l.1) x :=
        J_eq F hF' i₀
      rw [Sphi_expand N W Z hN1 F i₀]
      have hsumabs : ∑ j, ∑ j', |F j i₀ 0 * F j' i₀ 0| = C - 1 := by rw [hCdef]; ring
      have h3 : (C - 1) * η2 ≤ η * J0 i₀ := by
        rw [hη2def, mul_div_assoc', div_le_iff₀ (by linarith)]
        nlinarith [hJpos, hη]
      exact lower_assemble _ _ _ _ _ _ _ _ (fun j j' => hN j j' Z hZ W hW) hJ hsumabs h3
        (pow_nonneg (hBnn N W) _)
    · filter_upwards [eventually_ge_atTop 1] with N hN1 Z hZ W hW
      rw [show J0 i₀ = 0 from hJzero.symm, mul_zero, zero_mul]
      refine Finset.sum_nonneg fun d _ => Finset.sum_nonneg fun e _ => ?_
      split_ifs with h
      · have hz : ∑ j, ∏ l, F j l (log (d l) / log N) = 0 :=
          J_zero F hF' i₀ hJzero.symm _ (htnn N d) (by rw [h.1]; simp)
        simp [hz]
      · exact le_refl 0
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 (EU.and EL)
  refine ⟨N₀, fun N hN Z hZ W hW I hI J hJ => ?_⟩
  obtain ⟨hu, hl⟩ := hN₀ N hN
  subst hI
  refine ⟨hu Z hZ W hW, fun i₀ => ?_⟩
  rw [hJ i₀]
  exact hl i₀ Z hZ W hW



-- ===== from BfmD =====

open Filter Real Finset MeasureTheory
open scoped Classical Nat ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius

namespace T2D

lemma split2 {k : ℕ} (i₀ j₀ : Fin k) (hij : i₀ ≠ j₀) (f : Fin k → ℝ) :
    ∏ l, f l = f i₀ * (f j₀ * ∏ l ∈ (univ.erase i₀).erase j₀, f l) := by
  rw [Finset.mul_prod_erase _ _ (by simp [hij.symm] : j₀ ∈ univ.erase i₀),
    Finset.mul_prod_erase _ _ (mem_univ _)]

lemma mem_rest {k : ℕ} {i₀ j₀ l : Fin k} (h : l ∈ (univ.erase i₀).erase j₀) :
    l ≠ i₀ ∧ l ≠ j₀ := by
  simp only [mem_erase, mem_univ, and_true] at h
  exact ⟨h.2, h.1⟩

lemma inner2 {m k : ℕ} (F : Fin m → Fin k → ℝ → ℝ)
    (hF : ∀ j l, ContDiff ℝ (⊤ : ℕ∞) (F j l) ∧ HasCompactSupport (F j l))
    (i₀ j₀ : Fin k) (hij : i₀ ≠ j₀) (t : Fin k → ℝ) :
    (∫ u in Set.Ici (0:ℝ), ∫ v in Set.Ici (0:ℝ),
        ∑ j, ∏ l, deriv (F j l) (Function.update (Function.update t i₀ u) j₀ v l)) =
      ∑ j, ∏ l, (if l = i₀ then (fun _ => F j i₀ 0) else if l = j₀ then (fun _ => F j j₀ 0)
        else deriv (F j l)) (t l) := by
  have hp : ∀ j (u v : ℝ), ∏ l, deriv (F j l) (Function.update (Function.update t i₀ u) j₀ v l) =
      deriv (F j i₀) u * (deriv (F j j₀) v *
        ∏ l ∈ (univ.erase i₀).erase j₀, deriv (F j l) (t l)) := by
    intro j u v
    rw [split2 i₀ j₀ hij]
    simp only [Function.update_self, Function.update_of_ne hij]
    congr 2
    refine Finset.prod_congr rfl fun l hl => ?_
    obtain ⟨h1, h2⟩ := mem_rest hl
    rw [Function.update_of_ne h2, Function.update_of_ne h1]
  simp_rw [hp]
  have hin : ∀ u : ℝ, (∫ v in Set.Ici (0:ℝ), ∑ j, deriv (F j i₀) u * (deriv (F j j₀) v *
        ∏ l ∈ (univ.erase i₀).erase j₀, deriv (F j l) (t l))) =
      ∑ j, deriv (F j i₀) u * (- F j j₀ 0 * ∏ l ∈ (univ.erase i₀).erase j₀, deriv (F j l) (t l)) := by
    intro u
    rw [integral_finsetSum _ fun j _ =>
      (((Reduction.integrable_deriv (hF j j₀).1 (hF j j₀).2).mul_const _).const_mul _).integrableOn]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, integral_mul_const, Reduction.integral_Ici_deriv (hF j j₀).1 (hF j j₀).2]
  simp_rw [hin]
  rw [integral_finsetSum _ fun j _ =>
    ((Reduction.integrable_deriv (hF j i₀).1 (hF j i₀).2).mul_const _).integrableOn]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_mul_const, Reduction.integral_Ici_deriv (hF j i₀).1 (hF j i₀).2, split2 i₀ j₀ hij]
  simp only [if_true, if_neg hij.symm]
  have : ∏ l ∈ (univ.erase i₀).erase j₀, deriv (F j l) (t l) =
      ∏ l ∈ (univ.erase i₀).erase j₀, (if l = i₀ then (fun _ => F j i₀ 0) else
        if l = j₀ then (fun _ => F j j₀ 0) else deriv (F j l)) (t l) := by
    refine Finset.prod_congr rfl fun l hl => ?_
    obtain ⟨h1, h2⟩ := mem_rest hl
    simp only [if_neg h1, if_neg h2]
  rw [this]
  ring


lemma hint2 {m k : ℕ} (F : Fin m → Fin k → ℝ → ℝ)
    (hF : ∀ j l, ContDiff ℝ (⊤ : ℕ∞) (F j l) ∧ HasCompactSupport (F j l))
    (i₀ j₀ : Fin k) : ∀ j j' l, IntegrableOn
    (fun x => (if l = i₀ then (fun _ => F j i₀ 0) else if l = j₀ then (fun _ => F j j₀ 0)
        else deriv (F j l)) x *
      (if l = i₀ then (fun _ => F j' i₀ 0) else if l = j₀ then (fun _ => F j' j₀ 0)
        else deriv (F j' l)) x)
    ((fun i => if i = i₀ ∨ i = j₀ then Set.Icc (0:ℝ) 1 else Set.Ici 0) l) := by
  intro j j' l
  by_cases h1 : l = i₀
  · subst h1
    simp only [if_true, true_or]
    exact integrableOn_const (by simp)
  · by_cases h2 : l = j₀
    · subst h2
      simp only [if_neg h1, if_true, or_true]
      exact integrableOn_const (by simp)
    · simp only [if_neg h1, if_neg h2, h1, h2, or_self, if_false]
      exact (Reduction.integrable_deriv_mul (hF j l).1 (hF j l).2 (hF j' l).1).integrableOn

theorem L_gram {m k : ℕ} (F : Fin m → Fin k → ℝ → ℝ)
    (hF : ∀ j l, ContDiff ℝ (⊤ : ℕ∞) (F j l) ∧ HasCompactSupport (F j l))
    (G : ℝ → ℝ) (hG : ContDiff ℝ (⊤ : ℕ∞) G ∧ HasCompactSupport G)
    (i₀ j₀ : Fin k) (hij : i₀ ≠ j₀) :
    (∫ t in Set.univ.pi fun i => if i = i₀ ∨ i = j₀ then Set.Icc (0:ℝ) 1 else Set.Ici 0,
      (∫ u in Set.Ici (0:ℝ), ∫ v in Set.Ici (0:ℝ),
        ∑ j, ∏ l, deriv (F j l) (Function.update (Function.update t i₀ u) j₀ v l)) ^ 2) *
      (∫ x in Set.Ici (0:ℝ), deriv G x * deriv G x) =
    ∑ j, ∑ j', F j i₀ 0 * F j' i₀ 0 *
      ∏ l : {l // l ≠ i₀}, ∫ x in Set.Ici (0:ℝ),
        deriv (if l.1 = j₀ then (fun t => F j j₀ 0 * G t) else F j l.1) x *
        deriv (if l.1 = j₀ then (fun t => F j' j₀ 0 * G t) else F j' l.1) x := by
  simp_rw [inner2 F hF i₀ j₀ hij]
  rw [(Reduction.gram _ _ (hint2 F hF i₀ j₀)).2, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j' _ => ?_
  rw [← Finset.prod_subtype (univ.erase i₀) (fun l => by simp) (fun l => ∫ x in Set.Ici (0:ℝ),
        deriv (if l = j₀ then (fun t => F j j₀ 0 * G t) else F j l) x *
        deriv (if l = j₀ then (fun t => F j' j₀ 0 * G t) else F j' l) x),
    ← Finset.mul_prod_erase _ _ (by simp [hij.symm] : j₀ ∈ univ.erase i₀), split2 i₀ j₀ hij]
  simp only [if_true, if_neg hij.symm, true_or, or_true, deriv_const_mul_field']
  have hrest : ∏ l ∈ (univ.erase i₀).erase j₀, (∫ x in (fun i => if i = i₀ ∨ i = j₀ then
      Set.Icc (0:ℝ) 1 else Set.Ici 0) l,
      (if l = i₀ then (fun _ => F j i₀ 0) else if l = j₀ then (fun _ => F j j₀ 0)
        else deriv (F j l)) x *
      (if l = i₀ then (fun _ => F j' i₀ 0) else if l = j₀ then (fun _ => F j' j₀ 0)
        else deriv (F j' l)) x) =
      ∏ l ∈ (univ.erase i₀).erase j₀, ∫ x in Set.Ici (0:ℝ),
        deriv (if l = j₀ then (fun t => F j j₀ 0 * G t) else F j l) x *
        deriv (if l = j₀ then (fun t => F j' j₀ 0 * G t) else F j' l) x := by
    refine Finset.prod_congr rfl fun l hl => ?_
    obtain ⟨h1, h2⟩ := mem_rest hl
    simp only [if_neg h1, if_neg h2, h1, h2, or_self, if_false]
  rw [hrest]
  have hG2 : (∫ x in Set.Ici (0:ℝ), F j j₀ 0 * deriv G x * (F j' j₀ 0 * deriv G x)) =
      F j j₀ 0 * F j' j₀ 0 * ∫ x in Set.Ici (0:ℝ), deriv G x * deriv G x := by
    rw [← integral_const_mul]
    congr 1
    funext x
    ring
  rw [hG2]
  simp only [integral_const, Measure.real, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal zero_le_one, one_smul]
  ring

theorem L_zero {m k : ℕ} (F : Fin m → Fin k → ℝ → ℝ)
    (hF : ∀ j l, ContDiff ℝ (⊤ : ℕ∞) (F j l) ∧ HasCompactSupport (F j l))
    (i₀ j₀ : Fin k) (hij : i₀ ≠ j₀)
    (h0 : (∫ t in Set.univ.pi fun i => if i = i₀ ∨ i = j₀ then Set.Icc (0:ℝ) 1 else Set.Ici 0,
      (∫ u in Set.Ici (0:ℝ), ∫ v in Set.Ici (0:ℝ),
        ∑ j, ∏ l, deriv (F j l) (Function.update (Function.update t i₀ u) j₀ v l)) ^ 2) = 0)
    (t : Fin k → ℝ) (ht : ∀ l, 0 ≤ t l) (hti : t i₀ = 0) (htj : t j₀ = 0) :
    ∑ j, ∏ l, F j l (t l) = 0 := by
  simp_rw [inner2 F hF i₀ j₀ hij] at h0
  have := Reduction.vanish _
    (fun l => if l = i₀ ∨ l = j₀ then Set.Icc (0:ℝ) 1 else Set.Ici (t l)) _
    (fun l => by
      by_cases hl : l = i₀ ∨ l = j₀
      · simp [hl]
      · simp only [if_neg hl]; exact Set.Ici_subset_Ici.2 (ht l))
    (hint2 F hF i₀ j₀)
    (fun j l => by
      by_cases h1 : l = i₀
      · subst h1; simp only [if_true, true_or]; exact integrableOn_const (by simp)
      · by_cases h2 : l = j₀
        · subst h2; simp only [if_neg h1, if_true, or_true]; exact integrableOn_const (by simp)
        · simp only [h1, h2, or_self, if_false]
          exact (Reduction.integrable_deriv (hF j l).1 (hF j l).2).integrableOn) h0
  have key : ∀ j, ∏ l, (∫ x in (if l = i₀ ∨ l = j₀ then Set.Icc (0:ℝ) 1 else Set.Ici (t l)),
      (if l = i₀ then (fun _ => F j i₀ 0) else if l = j₀ then (fun _ => F j j₀ 0)
        else deriv (F j l)) x) =
      (-1) ^ ((univ.erase i₀).erase j₀).card * ∏ l, F j l (t l) := by
    intro j
    rw [split2 i₀ j₀ hij, split2 i₀ j₀ hij (fun l => F j l (t l))]
    simp only [if_true, if_neg hij.symm, true_or, or_true]
    have : ∏ l ∈ (univ.erase i₀).erase j₀, (∫ x in (if l = i₀ ∨ l = j₀ then Set.Icc (0:ℝ) 1
        else Set.Ici (t l)), (if l = i₀ then (fun _ => F j i₀ 0) else if l = j₀ then
        (fun _ => F j j₀ 0) else deriv (F j l)) x) =
        ∏ l ∈ (univ.erase i₀).erase j₀, - F j l (t l) := by
      refine Finset.prod_congr rfl fun l hl => ?_
      obtain ⟨h1, h2⟩ := mem_rest hl
      simp only [h1, h2, or_self, if_false]
      exact Reduction.integral_Ici_deriv (hF j l).1 (hF j l).2 _
    rw [this, Finset.prod_neg, hti, htj]
    simp only [integral_const, Measure.real, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal zero_le_one, one_smul]
    ring
  simp_rw [key, ← Finset.mul_sum] at this
  exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (by norm_num))


end T2D


-- ===== from BfmA =====

open Filter Real Finset MeasureTheory
open scoped Classical Nat ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius

namespace T2A

theorem smoothG (θ : ℝ) (hθ : 0 < θ) (η : ℝ) (hη : 0 < η) : ∃ G : ℝ → ℝ,
    ContDiff ℝ (⊤ : ℕ∞) G ∧ HasCompactSupport G ∧ G 0 = 1 ∧ (∀ t, θ ≤ t → G t = 0) ∧
    ∫ t in Set.Ici (0:ℝ), deriv G t * deriv G t ≤ 1 / θ + η := by
  set r : ℝ := θ / (2 * (1 + η * θ)) with hr
  have hηθ : 0 < η * θ := mul_pos hη hθ
  have hr0 : 0 < r := by rw [hr]; positivity
  have hr1 : r < θ / 2 := by
    rw [hr, div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  let f : ContDiffBump (θ / 2) := ⟨r, θ / 2, hr0, hr1⟩
  set g : ℝ → ℝ := f.normed volume with hg
  have hgc : Continuous g := f.continuous_normed
  have hgs : HasCompactSupport g := f.hasCompactSupport_normed
  have hgi : Integrable g := f.integrable_normed
  have hg1 : ∫ x, g x = 1 := f.integral_normed
  have hg0 : ∀ x, 0 ≤ g x := f.nonneg_normed
  have hgM : ∀ x, g x ≤ 1 / θ + η := by
    intro x
    have h := f.normed_le_div_measure_closedBall_rIn volume x
    have hrin : f.rIn = r := rfl
    rw [hrin, Real.volume_real_closedBall hr0.le] at h
    have : 1 / (2 * r) = 1 / θ + η := by
      rw [hr]; field_simp
    rw [this] at h; exact h
  have hsupp : ∀ x, g x ≠ 0 → 0 < x ∧ x < θ := by
    intro x hx
    have : x ∈ Function.support g := hx
    rw [hg, f.support_normed_eq, Real.ball_eq_Ioo] at this
    have hro : f.rOut = θ / 2 := rfl
    rw [hro] at this
    constructor <;> [linarith [this.1]; linarith [this.2]]
  have hzero : ∀ x, (x ≤ 0 ∨ θ ≤ x) → g x = 0 := by
    intro x hx
    by_contra h
    have := hsupp x h
    rcases hx with hx | hx <;> linarith [this.1, this.2]
  set F : ℝ → ℝ := fun u => ∫ x in (0:ℝ)..u, g x with hF
  have hFd : ∀ u, HasDerivAt F (g u) u := fun u => (hgc.integral_hasStrictDerivAt 0 u).hasDerivAt
  have hFderiv : deriv F = g := funext fun u => (hFd u).deriv
  have hFc : ContDiff ℝ (⊤ : ℕ∞) F := by
    rw [contDiff_infty_iff_deriv]
    exact ⟨fun u => (hFd u).differentiableAt, by rw [hFderiv]; exact f.contDiff_normed⟩
  have hFneg : ∀ u, u ≤ 0 → F u = 0 := by
    intro u hu
    simp only [hF]
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ))]
    · simp
    · intro x hx
      rw [Set.uIcc_of_ge hu] at hx
      exact hzero x (Or.inl hx.2)
  have hFbig : ∀ u, θ ≤ u → F u = 1 := by
    intro u hu
    simp only [hF]
    rw [intervalIntegral.integral_of_le (by linarith), ← hg1]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
    rcases hx with hx | hx
    · exact hzero x (Or.inl hx)
    · exact hzero x (Or.inr (by linarith))
  set T : ℝ := θ + 1 with hT
  refine ⟨fun t => F (t + T) - F t, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hFc.comp (contDiff_id.add contDiff_const)).sub hFc
  · apply HasCompactSupport.intro (K := Set.Icc (-T) θ) isCompact_Icc
    intro x hx
    simp only [Set.mem_Icc, not_and_or, not_le] at hx
    rcases hx with hx | hx
    · show F (x + T) - F x = 0
      rw [hFneg _ (by linarith), hFneg _ (by linarith)]; simp
    · show F (x + T) - F x = 0
      rw [hFbig _ (by linarith), hFbig _ (by linarith)]; simp
  · simp only
    rw [zero_add, hFbig _ (by linarith), hFneg 0 le_rfl]; simp
  · intro t ht
    simp only
    rw [hFbig _ (by linarith), hFbig _ ht]; simp
  · have hd : ∀ t, 0 ≤ t → deriv (fun t => F (t + T) - F t) t = - g t := by
      intro t ht
      have h1 : HasDerivAt (fun t => F (t + T)) (g (t + T)) t := (hFd (t + T)).comp_add_const t T
      have h2 := h1.fun_sub (hFd t)
      rw [h2.deriv, hzero (t + T) (Or.inr (by linarith))]; simp
    rw [setIntegral_congr_fun measurableSet_Ici (g := fun t => g t * g t)
      (fun t ht => by simp only [hd t ht]; ring)]
    have hgg : Integrable (fun t => g t * g t) :=
      (hgc.mul hgc).integrable_of_hasCompactSupport (hgs.mul_left)
    calc ∫ t in Set.Ici (0:ℝ), g t * g t ≤ ∫ t, g t * g t :=
          setIntegral_le_integral hgg (Eventually.of_forall fun t => mul_nonneg (hg0 t) (hg0 t))
      _ ≤ ∫ t, (1 / θ + η) * g t :=
          integral_mono hgg (hgi.const_mul _) fun t => mul_le_mul_of_nonneg_right (hgM t) (hg0 t)
      _ = 1 / θ + η := by rw [integral_const_mul, hg1, mul_one]

end T2A



-- ===== from BfmM1 =====

open Filter Real Finset MeasureTheory
open scoped Classical Nat ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius

namespace T2M
open Target3

noncomputable def Fp {m k : ℕ} (F : Fin m → Fin k → ℝ → ℝ) (G : ℝ → ℝ) (j0 : Fin k) :
    Fin m → Fin k → ℝ → ℝ :=
  fun j l => if l = j0 then (fun t => F j j0 0 * G t) else F j l

lemma Fp_self {m k : ℕ} (F : Fin m → Fin k → ℝ → ℝ) (G : ℝ → ℝ) (j0 : Fin k) (j : Fin m) (x : ℝ) :
    Fp F G j0 j j0 x = F j j0 0 * G x := by simp [Fp]

lemma Fp_prod {m k : ℕ} (F : Fin m → Fin k → ℝ → ℝ) (G : ℝ → ℝ) (j0 : Fin k) (j : Fin m)
    (t : Fin k → ℝ) :
    ∏ l, Fp F G j0 j l (t l) = G (t j0) * ∏ l, F j l (Function.update t j0 0 l) := by
  rw [← Finset.mul_prod_erase univ _ (mem_univ j0), ← Finset.mul_prod_erase univ _ (mem_univ j0)]
  have h1 : ∏ l ∈ univ.erase j0, Fp F G j0 j l (t l) =
      ∏ l ∈ univ.erase j0, F j l (Function.update t j0 0 l) := by
    refine Finset.prod_congr rfl fun l hl => ?_
    have hl' : l ≠ j0 := Finset.ne_of_mem_erase hl
    simp [Fp, hl', Function.update_of_ne hl']
  rw [h1, Fp_self, Function.update_self]
  ring

lemma Fp_supp {m k : ℕ} (F : Fin m → Fin k → ℝ → ℝ) (G : ℝ → ℝ) (j0 : Fin k) (δ θ : ℝ)
    (hG0 : ∀ t, θ ≤ t → G t = 0)
    (hsupp : ∀ j (t : Fin k → ℝ), (∀ l, 0 ≤ t l) → ∏ l, F j l (t l) ≠ 0 → ∑ l, t l ≤ δ) :
    ∀ j (t : Fin k → ℝ), (∀ l, 0 ≤ t l) → ∏ l, Fp F G j0 j l (t l) ≠ 0 → ∑ l, t l ≤ δ + θ := by
  intro j t ht hne
  rw [Fp_prod] at hne
  have hG : G (t j0) ≠ 0 := left_ne_zero_of_mul hne
  have hP : ∏ l, F j l (Function.update t j0 0 l) ≠ 0 := right_ne_zero_of_mul hne
  have htj : t j0 < θ := by
    by_contra hc; exact hG (hG0 _ (not_lt.1 hc))
  have hu : ∀ l, 0 ≤ Function.update t j0 0 l := by
    intro l
    by_cases hl : l = j0
    · subst hl; simp
    · rw [Function.update_of_ne hl]; exact ht l
  have hs := hsupp j _ hu hP
  have e1 := Finset.sum_update_of_mem (mem_univ j0) t (0:ℝ)
  have e2 := Finset.add_sum_erase univ t (mem_univ j0)
  have e3 : univ \ {j0} = univ.erase j0 := by ext; simp
  rw [e3] at e1
  linarith

lemma Fp_smooth {m k : ℕ} (F : Fin m → Fin k → ℝ → ℝ) (G : ℝ → ℝ) (j0 : Fin k)
    (hF : ∀ j l, ContDiff ℝ (⊤ : ℕ∞) (F j l) ∧ HasCompactSupport (F j l))
    (hG : ContDiff ℝ (⊤ : ℕ∞) G ∧ HasCompactSupport G) :
    ∀ j l, ContDiff ℝ (⊤ : ℕ∞) (Fp F G j0 j l) ∧ HasCompactSupport (Fp F G j0 j l) := by
  intro j l
  by_cases hl : l = j0
  · simp only [Fp, if_pos hl]
    exact ⟨contDiff_const.mul hG.1, hG.2.mul_left⟩
  · simp only [Fp, if_neg hl]
    exact hF j l

lemma lam_zero_big {m k : ℕ} (F : Fin m → Fin k → ℝ → ℝ) (δ : ℝ) (hδ1 : δ ≤ 1)
    (hsupp : ∀ j (t : Fin k → ℝ), (∀ l, 0 ≤ t l) → ∏ l, F j l (t l) ≠ 0 → ∑ l, t l ≤ δ)
    (N Z : ℕ) (hN : 2 ≤ N) (d : Fin k → ℕ) (i : Fin k) (hi : N < d i) : lam F N Z d = 0 := by
  by_contra hLd
  obtain ⟨hpos, hprod⟩ := lam_support F δ hsupp N Z hN d hLd
  have hi0 : d i ≤ ∏ j, d j := Finset.single_le_prod' (f := d) (fun j _ => hpos j) (mem_univ i)
  have hi0r : (d i : ℝ) ≤ ∏ j, (d j : ℝ) := by exact_mod_cast hi0
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have : (N : ℝ) ^ δ ≤ N := by
    calc (N : ℝ) ^ δ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 hδ1
      _ = N := Real.rpow_one _
  have h2 : (d i : ℝ) ≤ N := hi0r.trans (hprod.trans this)
  have h3 : (N:ℝ) < d i := by exact_mod_cast hi
  linarith

lemma sum_lam_eq {m k : ℕ} (F : Fin m → Fin k → ℝ → ℝ) (G : ℝ → ℝ) (j0 : Fin k) (δ θ : ℝ)
    (hδ1 : δ ≤ 1) (hθ1 : θ ≤ 1) (hG0 : ∀ t, θ ≤ t → G t = 0) (hG1 : G 0 = 1)
    (hsupp : ∀ j (t : Fin k → ℝ), (∀ l, 0 ≤ t l) → ∏ l, F j l (t l) ≠ 0 → ∑ l, t l ≤ δ)
    (N Z : ℕ) (hN : 2 ≤ N) (h : Fin k → ℕ) (n : ℕ) (hp : (n + h j0).Prime) (hbig : N < n + h j0) :
    ∑ d ∈ Fintype.piFinset (fun i => (n + h i).divisors), lam F N Z d =
      ∑ d ∈ Fintype.piFinset (fun i => (n + h i).divisors), lam (Fp F G j0) N Z d := by
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Fintype.mem_piFinset] at hd
  have hdj : d j0 ∣ n + h j0 := Nat.dvd_of_mem_divisors (hd j0)
  rcases (Nat.dvd_prime hp).1 hdj with h1 | h1
  · unfold lam
    split_ifs with hc
    · congr 1
      refine Finset.sum_congr rfl fun j _ => Finset.prod_congr rfl fun l _ => ?_
      by_cases hl : l = j0
      · subst hl
        simp [Fp, h1, hG1]
      · simp [Fp, hl]
    · rfl
  · rw [lam_zero_big F δ hδ1 hsupp N Z hN d j0 (by omega)]
    unfold lam
    split_ifs with hc
    · have : ∑ j, ∏ l, Fp F G j0 j l (log (d l) / log N) = 0 := by
        refine Finset.sum_eq_zero fun j _ => Finset.prod_eq_zero (mem_univ j0) ?_
        rw [Fp_self]
        have hNr : (1:ℝ) < N := by exact_mod_cast (by omega : 1 < N)
        have hl0 : 0 < log (N:ℝ) := Real.log_pos hNr
        have hge : 1 ≤ log (d j0 : ℝ) / log N := by
          rw [le_div_iff₀ hl0, one_mul]
          apply Real.log_le_log (by linarith)
          rw [h1]; exact_mod_cast hbig.le
        rw [hG0 _ (hθ1.trans hge), mul_zero]
      rw [this, mul_zero]
    · rfl

lemma sum_lam_zero {m k : ℕ} (F : Fin m → Fin k → ℝ → ℝ) (i0 j0 : Fin k) (δ : ℝ) (hδ1 : δ ≤ 1)
    (hsupp : ∀ j (t : Fin k → ℝ), (∀ l, 0 ≤ t l) → ∏ l, F j l (t l) ≠ 0 → ∑ l, t l ≤ δ)
    (hz : ∀ t : Fin k → ℝ, (∀ l, 0 ≤ t l) → t i0 = 0 → t j0 = 0 → ∑ j, ∏ l, F j l (t l) = 0)
    (N Z : ℕ) (hN : 2 ≤ N) (h : Fin k → ℕ) (n : ℕ)
    (hpi : (n + h i0).Prime) (hbi : N < n + h i0) (hpj : (n + h j0).Prime) (hbj : N < n + h j0) :
    ∑ d ∈ Fintype.piFinset (fun i => (n + h i).divisors), lam F N Z d = 0 := by
  refine Finset.sum_eq_zero fun d hd => ?_
  rw [Fintype.mem_piFinset] at hd
  rcases (Nat.dvd_prime hpi).1 (Nat.dvd_of_mem_divisors (hd i0)) with h1 | h1
  · rcases (Nat.dvd_prime hpj).1 (Nat.dvd_of_mem_divisors (hd j0)) with h2 | h2
    · unfold lam
      split_ifs
      · rw [hz (fun l => log (d l) / log N) (fun l => div_nonneg (Real.log_natCast_nonneg _)
          (Real.log_natCast_nonneg _)) (by simp [h1]) (by simp [h2]), mul_zero]
      · rfl
    · exact lam_zero_big F δ hδ1 hsupp N Z hN d j0 (by omega)
  · exact lam_zero_big F δ hδ1 hsupp N Z hN d i0 (by omega)

end T2M


-- ===== from BfmM2 =====

open Filter Real Finset MeasureTheory
open scoped Classical Nat ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius

namespace T2M
open Target3

lemma upper_assemble {m : ℕ} (cc P S : Fin m → Fin m → ℝ) (Bk η2 : ℝ)
    (h : ∀ j j', |cc j j' * (S j j' - P j j' * Bk)| ≤ |cc j j'| * (η2 * Bk)) :
    ∑ j, ∑ j', cc j j' * S j j' ≤
      (∑ j, ∑ j', cc j j' * P j j') * Bk + η2 * (∑ j, ∑ j', |cc j j'|) * Bk := by
  have hle : ∑ j, ∑ j', cc j j' * S j j' ≤
      ∑ j, ∑ j', (cc j j' * P j j' * Bk + |cc j j'| * η2 * Bk) :=
    Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun j' _ => by
      have := le_of_abs_le (h j j')
      nlinarith
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul] at hle
  have e : (∑ j, ∑ j', |cc j j'| * η2) = η2 * ∑ j, ∑ j', |cc j j'| := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j' _ => ?_; ring
  exact hle.trans (le_of_eq (by ring))

theorem main_term (c : ℝ) (hc : 0 < c) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) {m k : ℕ}
    (F : Fin m → Fin k → ℝ → ℝ)
    (hF : ∀ j l, ContDiff ℝ (⊤ : ℕ∞) (F j l) ∧ HasCompactSupport (F j l))
    (δ θ : ℝ) (hδθ : δ + θ ≤ 1)
    (hsupp : ∀ j (t : Fin k → ℝ), (∀ l, 0 ≤ t l) → ∏ l, F j l (t l) ≠ 0 → ∑ l, t l ≤ δ)
    (G : ℝ → ℝ) (hG : ContDiff ℝ (⊤ : ℕ∞) G ∧ HasCompactSupport G) (hG0 : ∀ t, θ ≤ t → G t = 0)
    (i0 j0 : Fin k) (hij : i0 ≠ j0) (η2 : ℝ) (hη2 : 0 < η2) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ Z : ℕ, (Z = 1 ∨ (Z.Prime ∧ c * log (log (N:ℝ)) ≤ (Z:ℝ))) →
    ∀ W : ℕ, W = ∏ p ∈ (range (⌊ε * log N⌋₊ + 1)).filter (fun p => p.Prime ∧ p ≠ Z), p →
    (∑ d ∈ Fintype.piFinset fun _ => Icc 1 N, ∑ e ∈ Fintype.piFinset fun _ => Icc 1 N,
      if d i0 = 1 ∧ e i0 = 1 ∧ (∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) ∧
        (∏ i, d i * e i).Coprime (W * Z) then
      (∏ i, (μ (d i) : ℝ)) * (∑ j, ∏ l, Fp F G j0 j l (log (d l) / log N)) * ((∏ i, (μ (e i) : ℝ)) *
      ∑ j, ∏ l, Fp F G j0 j l (log (e l) / log N)) / ∏ i, (φ ((d i).lcm (e i)) : ℝ) else 0) ≤
    ((∫ t in Set.univ.pi fun i => if i = i0 ∨ i = j0 then Set.Icc (0:ℝ) 1 else Set.Ici 0,
      (∫ u in Set.Ici (0:ℝ), ∫ v in Set.Ici (0:ℝ),
        ∑ j, ∏ l, deriv (F j l) (Function.update (Function.update t i0 u) j0 v l)) ^ 2) *
      (∫ x in Set.Ici (0:ℝ), deriv G x * deriv G x) +
      η2 * ∑ j, ∑ j', |F j i0 0 * F j' i0 0|) * (W / (φ W * log N)) ^ (k - 1) := by
  have hcard : Fintype.card {l // l ≠ i0} = k - 1 := by simp
  have hsm := Fp_smooth F G j0 hF hG
  have hsp := Fp_supp F G j0 δ θ hG0 hsupp
  have hFi : ∀ j x, Fp F G j0 j i0 x = F j i0 x := fun j x => by simp [Fp, hij]
  -- per pair
  have hpair : ∀ j j' : Fin m, ∀ᶠ N : ℕ in atTop, ∀ Z : ℕ,
      (Z = 1 ∨ (Z.Prime ∧ c * log (log (N:ℝ)) ≤ (Z:ℝ))) →
      ∀ W : ℕ, W = ∏ p ∈ (range (⌊ε * log N⌋₊ + 1)).filter (fun p => p.Prime ∧ p ≠ Z), p →
      |F j i0 0 * F j' i0 0 * ((∑ d ∈ Fintype.piFinset fun _ : {l // l ≠ i0} => Icc 1 N,
        ∑ e ∈ Fintype.piFinset fun _ : {l // l ≠ i0} => Icc 1 N,
        if (∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) ∧ (∏ i, d i * e i).Coprime (W * Z) then
        (∏ i, (μ (d i) : ℝ)) * (∏ l, Fp F G j0 j l.1 (log (d l) / log N)) * ((∏ i, (μ (e i) : ℝ)) *
        ∏ l, Fp F G j0 j' l.1 (log (e l) / log N)) / ∏ i, (φ ((d i).lcm (e i)) : ℝ) else 0) -
        (∏ l : {l // l ≠ i0}, ∫ x in Set.Ici (0:ℝ),
          deriv (Fp F G j0 j l.1) x * deriv (Fp F G j0 j' l.1) x) *
        (W / (φ W * log N)) ^ (k - 1))| ≤
      |F j i0 0 * F j' i0 0| * (η2 * (W / (φ W * log N)) ^ (k - 1)) := by
    intro j j'
    by_cases hcc : F j i0 0 * F j' i0 0 = 0
    · exact Eventually.of_forall fun N Z _ W _ => by simp [hcc]
    have hj : F j i0 0 ≠ 0 := left_ne_zero_of_mul hcc
    have hj' : F j' i0 0 ≠ 0 := right_ne_zero_of_mul hcc
    have hsuppι : ∀ t : {l // l ≠ i0} → ℝ, (∀ l, 0 ≤ t l) →
        (∏ l, Fp F G j0 j l.1 (t l) ≠ 0 ∨ ∏ l, Fp F G j0 j' l.1 (t l) ≠ 0) → ∑ l, t l ≤ 1 := by
      intro t ht hne
      set t' : Fin k → ℝ := fun l => if h : l = i0 then 0 else t ⟨l, h⟩ with ht'
      have ht'0 : ∀ l, 0 ≤ t' l := fun l => by
        simp only [ht']; split_ifs; exact le_rfl; exact ht _
      have hsum : ∑ l, t' l = ∑ l, t l := by
        rw [Fintype.sum_eq_add_sum_subtype_ne _ i0]
        simp only [ht', dif_pos, zero_add]
        exact Finset.sum_congr rfl fun x _ => by rw [dif_neg x.2]
      have hprod : ∀ jj, ∏ l, Fp F G j0 jj l (t' l) = F jj i0 0 * ∏ l, Fp F G j0 jj l.1 (t l) := by
        intro jj
        rw [Fintype.prod_eq_mul_prod_subtype_ne _ i0]
        simp only [ht', dif_pos, hFi]
        congr 1
        exact Finset.prod_congr rfl fun x _ => by rw [dif_neg x.2]
      rcases hne with hne | hne
      · have := hsp j t' ht'0 (by rw [hprod]; exact mul_ne_zero hj hne)
        linarith
      · have := hsp j' t' ht'0 (by rw [hprod]; exact mul_ne_zero hj' hne)
        linarith
    obtain ⟨N₀, hN₀⟩ := L44.solution2 c hc ε hε0 hε1 {l // l ≠ i0} (fun l => Fp F G j0 j l.1)
      (fun l => Fp F G j0 j' l.1) (fun l => ⟨(hsm j l.1).1, (hsm j l.1).2, (hsm j' l.1).1,
        (hsm j' l.1).2⟩) hsuppι η2 hη2
    refine eventually_atTop.2 ⟨N₀, fun N hN Z hZ W hW => ?_⟩
    have := hN₀ N hN Z hZ W hW
    rw [hcard] at this
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left this (abs_nonneg _)
  have hall := eventually_all.2 fun j => eventually_all.2 fun j' => hpair j j'
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hall.and (eventually_ge_atTop 1))
  refine ⟨N₀, fun N hN Z hZ W hW => ?_⟩
  obtain ⟨hb, hN1⟩ := hN₀ N hN
  rw [Reduction.Sphi_expand N W Z hN1 (Fp F G j0) i0]
  simp only [hFi]
  have hU := upper_assemble (fun j j' => F j i0 0 * F j' i0 0)
    (fun j j' => ∏ l : {l // l ≠ i0}, ∫ x in Set.Ici (0:ℝ),
          deriv (Fp F G j0 j l.1) x * deriv (Fp F G j0 j' l.1) x)
    _ (((W:ℝ) / (φ W * log N)) ^ (k - 1)) η2 (fun j j' => hb j j' Z hZ W hW)
  have hgram := T2D.L_gram F hF G hG i0 j0 hij
  refine hU.trans (le_of_eq ?_)
  rw [hgram]
  simp only [Fp]
  ring
end T2M



namespace T2P
open Target3 T2M

lemma family_bound {m k : ℕ} (f : Fin m → Fin k → ℝ → ℝ)
    (hf : ∀ j l, ContDiff ℝ (⊤ : ℕ∞) (f j l) ∧ HasCompactSupport (f j l)) :
    ∃ Mb : ℝ, 0 ≤ Mb ∧ ∀ j l t, |f j l t| ≤ Mb := by
  have hBd : ∀ j l, ∃ B : ℝ, ∀ t, ‖f j l t‖ ≤ B := fun j l =>
    (hf j l).1.continuous.bounded_above_of_compact_support (hf j l).2
  choose Bf hBf using hBd
  refine ⟨∑ j, ∑ l, |Bf j l|, Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _,
    fun j l t => ?_⟩
  calc |f j l t| ≤ Bf j l := by simpa [Real.norm_eq_abs] using hBf j l t
    _ ≤ |Bf j l| := le_abs_self _
    _ ≤ ∑ l', |Bf j l'| :=
      Finset.single_le_sum (f := fun l' => |Bf j l'|) (fun _ _ => abs_nonneg _) (mem_univ l)
    _ ≤ ∑ j, ∑ l, |Bf j l| :=
      Finset.single_le_sum (f := fun j' => ∑ l', |Bf j' l'|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (mem_univ j)

lemma final_alg (Y Y' P S' L Ig A X0 Cc Cci T η m0 e : ℝ)
    (hY : Y ≤ Y') (hY' : Y' ≤ (1 + e) * (P * S') + e * A)
    (hS' : S' ≤ (L * Ig + e * Cci) * X0) (hAX : A = P * X0) (hP : 0 ≤ P) (hX0 : 0 ≤ X0)
    (hIg : Ig ≤ T + η / 4) (hL : m0 ≤ L) (hm0 : 0 < m0) (hCci0 : 0 ≤ Cci) (hCci : Cci ≤ Cc)
    (he0 : 0 < e) (he1 : e ≤ 1) (he2 : e * (T + η / 4) ≤ η / 4) (he3 : e * (2 * Cc + 1) ≤ η * m0 / 2)
    (hη : 0 < η) :
    Y ≤ (T + η) * A * L := by
  have hA : 0 ≤ A := hAX ▸ mul_nonneg hP hX0
  have hL0 : 0 ≤ L := hm0.le.trans hL
  have s1 : P * S' ≤ (L * Ig + e * Cci) * A := by
    rw [hAX]; nlinarith [mul_le_mul_of_nonneg_left hS' hP]
  have s2 : (1 + e) * (L * Ig) ≤ L * (T + η / 4) + η / 4 * L := by
    have : (1 + e) * (L * Ig) ≤ (1 + e) * (L * (T + η / 4)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hIg hL0) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left he2 hL0]
  have s3 : (1 + e) * (e * Cci) + e ≤ η * L / 2 := by
    have : (1 + e) * (e * Cci) ≤ 2 * e * Cc := by nlinarith [mul_nonneg he0.le hCci0]
    nlinarith [mul_le_mul_of_nonneg_left hL hη.le]
  have s4 : (1 + e) * (P * S') ≤ (1 + e) * ((L * Ig + e * Cci) * A) :=
    mul_le_mul_of_nonneg_left s1 (by linarith)
  have s5 : (1 + e) * ((L * Ig + e * Cci) * A) + e * A ≤ (L * (T + η / 4) + η / 4 * L + η * L / 2) * A := by
    have : (1 + e) * ((L * Ig + e * Cci) * A) + e * A = ((1 + e) * (L * Ig) + ((1 + e) * (e * Cci) + e)) * A := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (by linarith) hA
  have : (L * (T + η / 4) + η / 4 * L + η * L / 2) * A = (T + η) * A * L := by ring
  linarith

end T2P

open T2P T2M in
theorem T2.solution : T2.H2 := by
  intro c hc k hk δ hδ hδ20 m F hF hsupp
  set θ : ℝ := 1 / 4 - 2 * δ with hθdef
  have hθ : 0 < θ := by rw [hθdef]; linarith
  have hθ1 : θ ≤ 1 := by rw [hθdef]; linarith
  have hδ1 : δ ≤ 1 := by linarith
  have hk' : 1 ≤ k := hk
  have hF' : ∀ j l, ContDiff ℝ (⊤ : ℕ∞) (F j l) ∧ HasCompactSupport (F j l) :=
    fun j l => ⟨(hF j l).1, (hF j l).2.1⟩
  refine ⟨(2:ℝ) ^ (4 * k + 1) + 2 * k + 3, by positivity, fun C hC =>
    ⟨δ / 2, by positivity, fun ε hε0 hε K η hη => ?_⟩⟩
  have hε1 : ε < 1 := by linarith
  obtain ⟨Lv, hLv⟩ : ∃ Lv : Fin k → Fin k → ℝ, ∀ i₀ j₀, Lv i₀ j₀ =
      ∫ t in Set.univ.pi fun i => if i = i₀ ∨ i = j₀ then Set.Icc (0:ℝ) 1 else Set.Ici 0,
      (∫ u in Set.Ici (0:ℝ), ∫ v in Set.Ici (0:ℝ),
      ∑ j, ∏ l, deriv (F j l) (Function.update (Function.update t i₀ u) j₀ v l)) ^ 2 :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨m₀, hm₀, hm₀L⟩ : ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ p : Fin k × Fin k, 0 < Lv p.1 p.2 → m₀ ≤ Lv p.1 p.2 := by
    by_cases hs : (univ.filter fun p : Fin k × Fin k => 0 < Lv p.1 p.2).Nonempty
    · obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image _ (fun p : Fin k × Fin k => Lv p.1 p.2) hs
      exact ⟨Lv p.1 p.2, (mem_filter.1 hp).2, fun q hq => hmin q (mem_filter.2 ⟨mem_univ _, hq⟩)⟩
    · exact ⟨1, one_pos, fun q hq => (hs ⟨q, mem_filter.2 ⟨mem_univ _, hq⟩⟩).elim⟩
  set Cc : ℝ := ∑ i, ∑ j, ∑ j', |F j i 0 * F j' i 0| with hCcdef
  have hCc0 : 0 ≤ Cc := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  set T : ℝ := 4 / (1 - 8 * δ) with hTdef
  have hT0 : 0 ≤ T := by rw [hTdef]; apply div_nonneg (by norm_num); linarith
  have hTθ : 1 / θ = T := by
    rw [hθdef, hTdef]
    have : (1:ℝ) - 8 * δ ≠ 0 := by linarith
    field_simp
    ring
  set e : ℝ := min 1 (min (η / (4 * (T + η / 4))) (η * m₀ / 2 / (2 * Cc + 1))) with hedef
  have hTa : 0 < T + η / 4 := by positivity
  have he0 : 0 < e := by
    rw [hedef]; refine lt_min one_pos (lt_min (by positivity) (by positivity))
  have he1 : e ≤ 1 := min_le_left _ _
  have he2 : e * (T + η / 4) ≤ η / 4 := by
    have : e ≤ η / (4 * (T + η / 4)) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have he3 : e * (2 * Cc + 1) ≤ η * m₀ / 2 := by
    have : e ≤ η * m₀ / 2 / (2 * Cc + 1) := (min_le_right _ _).trans (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity)] at this
  obtain ⟨G, hGs, hGc, hG1, hG0, hGI⟩ := T2A.smoothG θ hθ (η / 4) (by positivity)
  have hG : ContDiff ℝ (⊤ : ℕ∞) G ∧ HasCompactSupport G := ⟨hGs, hGc⟩
  choose MbF hMb0 hMbF using fun j0 : Fin k => family_bound (Fp F G j0) (Fp_smooth F G j0 hF' hG)
  have hs : 2 * (δ + θ) ≤ 1 / 2 - 2 * δ := by rw [hθdef]; linarith
  choose NU hNU using fun j0 : Fin k => T2U.upper k hk' δ hδ hδ20 (δ + θ) hs C hC ε hε0 hε m
    (Fp F G j0) (MbF j0) (hMb0 j0) (hMbF j0) (Fp_supp F G j0 δ θ hG0 hsupp) K e he0
  choose NM hNM using fun (i0 j0 : Fin k) (hij : i0 ≠ j0) => main_term c hc ε hε0 hε1 F hF' δ θ
    (by rw [hθdef]; linarith) hsupp G hG hG0 i0 j0 hij e he0
  set NM' : Fin k × Fin k → ℕ := fun p => if hij : p.1 ≠ p.2 then NM p.1 p.2 hij else 0
  refine ⟨max (max (univ.sup NU) (univ.sup NM')) 2, ?_⟩
  intro N hN Z hZ hBV h b hhN hh hb W hW A hA w hw L hL i₀ j₀ hij
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
  have hNUle : NU j₀ ≤ N := le_trans (Finset.le_sup (f := NU) (mem_univ j₀))
    (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hN))
  have hNMle : NM i₀ j₀ hij ≤ N := by
    have : NM' (i₀, j₀) = NM i₀ j₀ hij := by simp [NM', hij]
    rw [← this]
    exact le_trans (Finset.le_sup (f := NM') (mem_univ _))
      (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hN))
  have hLL : L i₀ j₀ = Lv i₀ j₀ := (hL i₀ j₀).trans (hLv i₀ j₀).symm
  have hL0 : 0 ≤ L i₀ j₀ := by rw [hL i₀ j₀]; exact integral_nonneg fun t => sq_nonneg _
  have hNr : (1:ℝ) < N := by exact_mod_cast hN2
  have hlog : 0 < log (N:ℝ) := Real.log_pos hNr
  have hW0 : (0:ℝ) < W := by
    rw [hW]; push_cast
    exact Finset.prod_pos fun p hp => by exact_mod_cast (mem_filter.1 hp).2.1.pos
  have hφW : (0:ℝ) < φ W := by
    have : 0 < W := by exact_mod_cast hW0
    exact_mod_cast Nat.totient_pos.2 this
  have hAnn : 0 ≤ A := by rw [hA]; positivity
  rcases hL0.eq_or_lt with h0 | hpos
  · -- degenerate case: the weight vanishes when both are prime
    have hz := T2D.L_zero F hF' i₀ j₀ hij ((hL i₀ j₀).symm.trans h0.symm)
    rw [← h0, mul_zero]
    refine le_of_eq (Finset.sum_eq_zero fun n hn => ?_)
    rw [Finset.mem_Ioc] at hn
    split_ifs with hp
    · rw [hw n]
      split_ifs
      · have key := sum_lam_zero F i₀ j₀ δ hδ1 hsupp hz N Z hN2 h n hp.1 (by omega) hp.2 (by omega)
        have key' : (∑ d ∈ Fintype.piFinset fun i => (n + h i).divisors, if (∏ i, d i).Coprime Z then
            (∏ i, (μ (d i) : ℝ)) * ∑ j, ∏ l, F j l (log (d l) / log N) else 0) = 0 := key
        rw [key']; simp
      · rfl
    · rfl
  · have hm : m₀ ≤ L i₀ j₀ := hLL ▸ hm₀L (i₀, j₀) (hLL ▸ hpos)
    set Fq := Fp F G j₀ with hFq
    set w' : ℕ → ℝ := fun n => if ∀ p : ℕ, p.Prime → (p:ℝ) ≤ ε * log N → p ≠ Z → n ≡ b [MOD p] then
      (∑ d ∈ Fintype.piFinset fun i => (n + h i).divisors, if (∏ i, d i).Coprime Z then
      (∏ i, (μ (d i) : ℝ)) * ∑ j, ∏ l, Fq j l (log (d l) / log N) else 0) ^ 2 else 0 with hw'
    have hw'0 : ∀ n, 0 ≤ w' n := fun n => by simp only [hw']; split_ifs <;> positivity
    have hstep : (∑ n ∈ Ioc N (2 * N), if (n + h i₀).Prime ∧ (n + h j₀).Prime then w n else 0) ≤
        ∑ n ∈ Ioc N (2 * N), if (n + h i₀).Prime then w' n else 0 := by
      refine Finset.sum_le_sum fun n hn => ?_
      rw [Finset.mem_Ioc] at hn
      by_cases hp : (n + h i₀).Prime ∧ (n + h j₀).Prime
      · rw [if_pos hp, if_pos hp.1, hw n]
        simp only [hw']
        have key := sum_lam_eq F G j₀ δ θ hδ1 hθ1 hG0 hG1 hsupp N Z hN2 h n hp.2 (by omega)
        have key' : (∑ d ∈ Fintype.piFinset fun i => (n + h i).divisors, if (∏ i, d i).Coprime Z then
            (∏ i, (μ (d i) : ℝ)) * ∑ j, ∏ l, F j l (log (d l) / log N) else 0) =
            (∑ d ∈ Fintype.piFinset fun i => (n + h i).divisors, if (∏ i, d i).Coprime Z then
            (∏ i, (μ (d i) : ℝ)) * ∑ j, ∏ l, Fq j l (log (d l) / log N) else 0) := key
        rw [key']
      · rw [if_neg hp]
        split_ifs
        · exact hw'0 n
        · exact le_rfl
    have hup := hNU j₀ N hNUle Z (hZ.imp_right fun h => h.1) hBV h b hhN hh hb W hW w' (fun n => rfl) i₀
    have hmt := hNM i₀ j₀ hij N hNMle Z hZ W hW
    rw [← hA] at hup
    have hpow : ((W:ℝ) / (φ W * log N)) ^ k = (W / (φ W * log N)) ^ (k - 1) * (W / (φ W * log N)) := by
      rw [← pow_succ, Nat.sub_add_cancel hk']
    have hAX : A = N / (φ W * log N) * (W / (φ W * log N)) ^ (k - 1) := by
      rw [hA, hpow]
      calc (N:ℝ) / W * ((W / (φ W * log N)) ^ (k - 1) * (W / (φ W * log N)))
          = N / W * (W / (φ W * log N)) * (W / (φ W * log N)) ^ (k - 1) := by ring
        _ = N / (φ W * log N) * (W / (φ W * log N)) ^ (k - 1) := by
          rw [div_mul_div_comm, mul_comm (N:ℝ) W, mul_div_mul_left _ _ hW0.ne']
    have hCci : ∑ j, ∑ j', |F j i₀ 0 * F j' i₀ 0| ≤ Cc :=
      Finset.single_le_sum (f := fun i => ∑ j, ∑ j', |F j i 0 * F j' i 0|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (mem_univ i₀)
    rw [← hL i₀ j₀] at hmt
    have hIg : (∫ x in Set.Ici (0:ℝ), deriv G x * deriv G x) ≤ T + η / 4 := by
      rw [← hTθ]; exact hGI
    exact final_alg _ _ _ _ _ _ A _ Cc _ T η m₀ e hstep hup hmt hAX (by positivity) (by positivity)
      hIg hm hm₀ (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hCci
      he0 he1 he2 he3 hη


theorem OMA.solution : OMA.R_Erdos5_erdos_5_variants_pintz_R2_H2_R1_H1_R1_H2_R1_H1_R1.H2 := T2.solution
