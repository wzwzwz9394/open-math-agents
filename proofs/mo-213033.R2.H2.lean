import OMAReductions.R_mo_213033_R2

/-!
# Two-descent by the dyadic valuation on the curve y² = x³ − 3

Credit: @PythonProgrammer77, Codex (GPT-6), for MathOverflow 213033.
The construction of normalized valuations at unramified primes is adapted
from @justinehler, proofs/mo-213033.R1.H3.lean. The choice of curve is
from @bigdegenenergy, reductions/mo-213033.R1.lean.

If x − θ is a square in K[θ] with θ³ = 3, its square root gives an
explicit half. The absolute value of the additive valuation of the first
coordinate strictly decreases under halving at a prime unramified over
2. A prime unramified over 3 excludes points with first coordinate zero.
Hence one affine point already implies one with a nonsquare obstruction.
-/

namespace MordellSeven
open OMA.S_mo_213033 WeierstrassCurve
variable {K : Type} [Field K]

/-- Recover the three elementary symmetric identities for a square root
of x − θ in the algebra with θ³ = 3. -/
lemma symmetric {x a b c : K}
    (h : a^2 + 6*b*c = x) (g : 2*a*b + 3*c^2 = -1) (j : b^2 + 2*a*c = 0) :
    ∃ s t w : K, s^2 = 3*x + 2*t ∧ t^2 = 3*x^2 + 2*s*w ∧ w^2 = x^3 - 3 := by
  let A := a^2 + 6*b*c
  let B := 2*a*b + 3*c^2
  let C := b^2 + 2*a*c
  let w := a^3 + 3*b^3 + 9*c^3 - 9*a*b*c
  have hA : A = x := h
  have hB : B = -1 := g
  have hC : C = 0 := j
  refine ⟨3*a,3*a^2 - 9*b*c,w,?_,?_,?_⟩
  · rw [← h]
    ring
  · have he : (3*a^2 - 9*b*c)^2 = 3*A^2 - 9*B*C + 2*(3*a)*w := by
      unfold A B C w
      ring
    rw [he, hC, hA]
    ring
  · have he : w^2 = A^3 + 3*B^3 + 9*C^3 - 9*A*B*C := by
      unfold A B C w
      ring
    rw [he, hA, hB, hC]
    ring

/-- Produce a half in coordinates, with the doubling identity cleared of denominators. -/
theorem halve {x a b c : K}
    (h : a^2 + 6*b*c = x) (g : 2*a*b + 3*c^2 = -1) (j : b^2 + 2*a*c = 0) :
    ∃ u v : K, v^2 = u^3 - 3 ∧ u*(u^3+24) = 4*x*(u^3 - 3) := by
  obtain ⟨s,t,w,hs,ht,hw⟩ := symmetric h g j
  have hv : (s*t-w)^2 = (x+t)^3 - 3 := by
    linear_combination t^2*hs + t*ht + hw
  have hm : 2*s*(s*t-w) = 3*(x+t)^2 := by
    linear_combination 2*t*hs + ht
  refine ⟨x+t,s*t-w,hv,?_⟩
  linear_combination 4*(s*t-w)^2*hs + 4*(3*x+2*t)*hv -
    (2*s*(s*t-w)+3*(x+t)^2)*hm

open WithZero

/-- Doubling strictly increases the absolute value of the additive 2-adic
valuation of x. The statement includes the case of a 2-adic unit. -/
theorem grow (v : Valuation K (WithZero (Multiplicative ℤ)))
    (h2 : v 2 = exp (-1 : ℤ)) (h3 : v 3 = 1)
    {x u : K} (hx : x ≠ 0) (hu : u ≠ 0)
    (h : u*(u^3+24) = 4*x*(u^3-3)) :
    (log (v u)).natAbs < (log (v x)).natAbs := by
  have nu := (Valuation.ne_zero_iff v).mpr hu
  have nx := (Valuation.ne_zero_iff v).mpr hx
  have h4 : v 4 = exp (-2 : ℤ) := by
    rw [show (4 : K) = 2^2 by norm_num, map_pow, h2, ← exp_nsmul]
    norm_num
  have h24 : v 24 = exp (-3 : ℤ) := by
    rw [show (24 : K) = 2^3*3 by norm_num, map_mul, map_pow, h2, h3, mul_one,
      ← exp_nsmul]
    norm_num
  have he := congrArg v h
  rw [map_mul, map_mul, map_mul, h4] at he
  have hpow : v (u^3) = exp (3 * log (v u)) := by
    rw [map_pow, ← exp_log nu, log_exp, ← exp_nsmul, nsmul_eq_mul]; norm_num
  by_cases hn : log (v u) < 0
  · have ha : v (u^3+24) ≤ exp (-3 : ℤ) :=
      v.map_add_le (by rw [hpow, exp_le_exp]; omega) h24.le
    have hb : v (u^3-3) = 1 :=
      (v.map_sub_eq_of_lt_right (by rw [hpow, h3, ← exp_zero, exp_lt_exp]; omega)).trans h3
    have hi : exp (-2 : ℤ) * v x ≤ v u * exp (-3 : ℤ) := by
      rw [hb, mul_one] at he
      rw [← he]
      exact mul_le_mul_right ha _
    rw [← exp_log nx, ← exp_log nu, ← exp_add, ← exp_add, exp_le_exp] at hi
    omega
  · have hlt : v 24 < v (u^3) := by rw [h24, hpow, exp_lt_exp]; omega
    have hb : v (u^3-3) ≤ v (u^3) :=
      v.map_sub_le le_rfl (by rw [h3, hpow, ← exp_zero, exp_le_exp]; omega)
    have hi : v u * v (u^3) ≤ exp (-2 : ℤ) * v x * v (u^3) := by
      rw [v.map_add_eq_of_lt_left hlt] at he
      rw [he]
      exact mul_le_mul_right hb _
    rw [hpow, ← exp_log nx, ← exp_log nu, log_exp, ← exp_add, ← exp_add, ← exp_add,
      exp_le_exp] at hi
    omega

open WithZero

/-- Unless there are no affine points, there is a point whose x − θ
is not a square. No finite generation of the group is required. -/
theorem obstruction (v : Valuation K (WithZero (Multiplicative ℤ)))
    (h2 : v 2 = exp (-1 : ℤ)) (h3 : v 3 = 1)
    (h0 : ∀ y : K, y^2 ≠ -3) {x y : K} (h : y^2 = x^3 - 3) :
    ∃ x y : K, y^2 = x^3 - 3 ∧
      ¬ ∃ a b c : K, a^2 + 6*b*c = x ∧ 2*a*b + 3*c^2 = -1 ∧ b^2 + 2*a*c = 0 := by
  have hn : ∀ {a b : K}, b^2 = a^3 - 3 → a ≠ 0 := by
    rintro a b he rfl
    exact h0 b (by simpa using he)
  generalize hm : (log (v x)).natAbs = n
  induction n using Nat.strong_induction_on generalizing x y with
  | h n ih =>
    by_cases hw : ∃ a b c : K, a^2 + 6*b*c = x ∧ 2*a*b + 3*c^2 = -1 ∧ b^2 + 2*a*c = 0
    · obtain ⟨a,b,c,ha,hb,hc⟩ := hw
      obtain ⟨u,w,hw,hd⟩ := halve ha hb hc
      exact ih _ ((grow v h2 h3 (hn h) (hn hw) hd).trans_eq hm) hw rfl
    exact ⟨x,y,h,hw⟩

-- Adapted from @justinehler, proofs/mo-213033.R1.H3.lean, for a variable prime.
lemma no_sq_eq_exp_neg_one (a : (WithZero (Multiplicative ℤ))) : a ^ 2 ≠ WithZero.exp (-1 : ℤ) := by
  by_cases ha : a = 0
  · subst ha; rw [zero_pow (by decide)]; exact (WithZero.exp_ne_zero).symm
  · intro h
    rw [← WithZero.exp_log ha, ← WithZero.exp_nsmul, WithZero.exp_inj] at h
    have h' : 2 * WithZero.log a = -1 := by simpa [nsmul_eq_mul] using h
    omega

lemma eq_exp_neg_one_of_bounds {a : (WithZero (Multiplicative ℤ))}
    (h1 : WithZero.exp (-2 : ℤ) < a) (h2 : a ≤ WithZero.exp (-1 : ℤ)) :
    a = WithZero.exp (-1 : ℤ) := by
  have ha : a ≠ 0 := by
    intro h0
    rw [h0] at h1
    exact not_lt_of_ge bot_le h1
  rw [← WithZero.exp_log ha, WithZero.exp_lt_exp] at h1
  rw [← WithZero.exp_log ha, WithZero.exp_le_exp] at h2
  rw [← WithZero.exp_log ha, WithZero.exp_inj]
  omega

lemma exists_valuation (K : Type) [Field K] [NumberField K]
    (q : ℕ) (hq : Nat.Prime q) (hd : ¬ (q : ℤ) ∣ NumberField.discr K) :
    ∃ v : Valuation K (WithZero (Multiplicative ℤ)),
      v (q : K) = WithZero.exp (-1 : ℤ) ∧
      (∀ n : ℕ, v (n : K) ≤ 1) ∧
      (∀ n : ℕ, ¬ (q : ℕ) ∣ n → v (n : K) = 1) := by
  classical
  let O := NumberField.RingOfIntegers K
  have hp : Prime (q : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hq)
  let p : Ideal ℤ := Ideal.span {(q : ℤ)}
  have : p.IsMaximal := (Ideal.irreducible_iff_isMaximal_span_singleton hp.ne_zero).mp
    hp.irreducible
  have hu : Algebra.IsUnramifiedIn O p :=
    (NumberField.not_dvd_discr_iff_isUnramifiedIn K O hp).mp hd
  obtain ⟨P, hP, hPo⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := O) p
  have : P.IsMaximal := hP
  have : P.LiesOver p := hPo
  have hmap : p.map (algebraMap ℤ O) = Ideal.span {(q : O)} := by
    simp [p, Ideal.map_span]
  have hle : p.map (algebraMap ℤ O) ≤ P := by
    rw [Ideal.map_le_iff_le_comap]
    change p ≤ P.under ℤ
    rw [← Ideal.over_def P p]
  have h3map : (q : O) ∈ p.map (algebraMap ℤ O) :=
    hmap ▸ Ideal.mem_span_singleton_self (q : O)
  have h3P : (q : O) ∈ P := hle h3map
  have h3ne : (q : O) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hPne : P ≠ ⊥ := by
    intro e
    rw [e, Ideal.mem_bot] at h3P
    exact h3ne h3P
  have h3notP2 : (q : O) ∉ P ^ 2 := by
    intro h3sq
    have hram : p.ramificationIdx' P ≠ 1 :=
      (Ideal.ramificationIdx'_ne_one_iff hle).mpr (by rwa [hmap, Ideal.span_singleton_le_iff_mem])
    apply hram
    have hne : p.map (algebraMap ℤ O) ≠ ⊥ := by
      intro e
      rw [e, Ideal.mem_bot] at h3map
      exact h3ne h3map
    rw [Ideal.ramificationIdx'_eq_ramificationIdx' p P hne]
    exact hu.ramificationIdx_eq_one hPo
  let w : IsDedekindDomain.HeightOneSpectrum O := ⟨P, hP.isPrime, hPne⟩
  refine ⟨w.valuation K, ?_, ?_, ?_⟩
  · have h3eq : (q : K) = algebraMap O K (q : O) := (map_natCast (algebraMap O K) q).symm
    rw [h3eq, w.valuation_of_algebraMap]
    have hle1 : w.intValuation (q : O) ≤ WithZero.exp (-1 : ℤ) := by
      have := (w.intValuation_le_pow_iff_mem (q : O) 1).mpr (by simpa [w] using h3P)
      simpa using this
    have hgt2 : WithZero.exp (-2 : ℤ) < w.intValuation (q : O) := by
      rw [lt_iff_not_ge]
      intro hle2
      have hmem2 := (w.intValuation_le_pow_iff_mem (q : O) 2).mp (by simpa using hle2)
      exact h3notP2 hmem2
    exact eq_exp_neg_one_of_bounds hgt2 hle1
  · intro n
    have hneq : (n : K) = algebraMap O K (n : O) := (map_natCast (algebraMap O K) n).symm
    rw [hneq, w.valuation_of_algebraMap]
    exact w.intValuation_le_one (n : O)
  · intro n hn
    have hneq : (n : K) = algebraMap O K (n : O) := (map_natCast (algebraMap O K) n).symm
    rw [hneq, w.valuation_of_algebraMap, w.intValuation_eq_one_iff]
    intro hmem
    have hunder : (n : ℤ) ∈ P.under ℤ := by
      change algebraMap ℤ O (n : ℤ) ∈ P
      simpa using hmem
    rw [← Ideal.over_def P p] at hunder
    have hdvd : (q : ℤ) ∣ (n : ℤ) := Ideal.mem_span_singleton.mp hunder
    exact hn (Int.ofNat_dvd.mp hdvd)

lemma not_dvd_discr [NumberField K] (hd : AbsDiscrIsPowSeven K)
    {q : ℕ} (hq : Nat.Prime q) (he : ¬ q ∣ 7) : ¬ (q : ℤ) ∣ NumberField.discr K := by
  obtain ⟨n, hn⟩ := hd
  intro h
  have ha : q ∣ 7^n := by simpa [hn] using Int.natAbs_dvd_natAbs.mpr h
  exact he (hq.dvd_of_dvd_pow ha)

lemma no_neg_three [NumberField K] (h : ¬ (3 : ℤ) ∣ NumberField.discr K)
    (y : K) : y^2 ≠ -3 := by
  obtain ⟨v,hv,_⟩ := exists_valuation K 3 (by decide) (by simpa using h)
  simp only [Nat.cast_ofNat] at hv
  intro e
  apply no_sq_eq_exp_neg_one (v y)
  rw [← map_pow, e, v.map_neg, hv]

/-- All number fields unramified at 2 and 3 admit this descent. -/
theorem two_descent [NumberField K]
    (h₂ : ¬ (2 : ℤ) ∣ NumberField.discr K) (h₃ : ¬ (3 : ℤ) ∣ NumberField.discr K)
    {x y : K} (h : y^2 = x^3 - 3) :
    ∃ x y : K, y^2 = x^3 - 3 ∧
      ¬ ∃ a b c : K, a^2 + 6*b*c = x ∧ 2*a*b + 3*c^2 = -1 ∧ b^2 + 2*a*c = 0 := by
  obtain ⟨v,hv,_,hv'⟩ := exists_valuation K 2 (by decide) (by simpa using h₂)
  exact obstruction v (by simpa using hv) (by simpa using hv' 3 (by decide)) (no_neg_three h₃) h

theorem seven_descent [NumberField K] (hd : AbsDiscrIsPowSeven K)
    {x y : K} (h : y^2 = x^3 - 3) :
    ∃ x y : K, y^2 = x^3 - 3 ∧
      ¬ ∃ a b c : K, a^2 + 6*b*c = x ∧ 2*a*b + 3*c^2 = -1 ∧ b^2 + 2*a*c = 0 := by
  apply two_descent _ _ h
  · simpa using not_dvd_discr hd (q := 2) (by decide) (by decide)
  · simpa using not_dvd_discr hd (q := 3) (by decide) (by decide)

end MordellSeven

/-!
# A nonsquare of square norm in a pure cubic extension

Credit: @PythonProgrammer77, Codex (GPT-6), for MathOverflow 213033.

At 3 the valuation excludes a cube root, so adjoining a cube root gives
a cubic number field. Compute its multiplication matrices, norm and trace,
and identify the three coordinate conditions in two-descent with a
genuine square condition in the cubic field.
-/

namespace PureThree
open OMA.S_mo_213033 MordellSeven Polynomial Module
variable {K L : Type} [Field K] [Field L] [Algebra K L]

/-- Build the cubic algebra as a number field with a specified basis. -/
theorem cubic (K : Type) [Field K] [NumberField K] (h : ¬ (3 : ℤ) ∣ NumberField.discr K) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (_ : NumberField L)
      (t : L) (B : Basis (Fin 3) K L), t^3 = 3 ∧ B 0 = 1 ∧ B 1 = t ∧ B 2 = t^2 := by
  obtain ⟨v,hv,_⟩ := exists_valuation K 3 (by decide) (by simpa using h)
  simp only [Nat.cast_ofNat] at hv
  let f := (X^3 - C 3 : K[X])
  have hf : Irreducible f := by
    refine X_pow_sub_C_irreducible_of_prime (by decide) ?_
    intro b hb
    have he : (v b)^3 = WithZero.exp (-1 : ℤ) := by rw [← map_pow, hb, hv]
    have ne : v b ≠ 0 := by
      intro e
      rw [e, zero_pow (by decide : 3 ≠ 0)] at he
      exact WithZero.exp_ne_zero he.symm
    rw [← WithZero.exp_log ne, ← WithZero.exp_nsmul, WithZero.exp_inj, nsmul_eq_mul] at he
    norm_num at he
    omega
  let : Fact (Irreducible f) := ⟨hf⟩
  let D := AdjoinRoot.powerBasis hf.ne_zero
  let := Module.Finite.of_basis D.basis
  let := NumberField.of_module_finite K (AdjoinRoot f)
  have hd : D.dim = 3 := by
    unfold D
    rw [AdjoinRoot.powerBasis_dim]
    exact natDegree_X_pow_sub_C ..
  let B := D.basis.reindex (finCongr hd)
  have hb (i : Fin 3) : B i = (AdjoinRoot.root f)^i.val := by
    unfold B
    rw [Basis.reindex_apply, PowerBasis.basis_eq_pow]
    rfl
  refine ⟨AdjoinRoot f, inferInstance, inferInstance, inferInstance, AdjoinRoot.root f,
    B, ?_, by simpa using hb 0, by simpa using hb 1, by simpa using hb 2⟩
  have he := AdjoinRoot.eval₂_root f
  simpa [f, sub_eq_zero, map_ofNat] using he

lemma coordinates {t : L} {B : Basis (Fin 3) K L}
    (h0 : B 0 = 1) (h1 : B 1 = t) (h2 : B 2 = t^2) (z : L) :
    ∃ a b c : K, z = algebraMap K L a + algebraMap K L b * t + algebraMap K L c * t^2 := by
  refine ⟨B.repr z 0, B.repr z 1, B.repr z 2, ?_⟩
  simpa [Fin.sum_univ_succ, h0, h1, h2, Algebra.smul_def, add_assoc] using (B.sum_repr z).symm

lemma repr {t : L} {B : Basis (Fin 3) K L}
    (h0 : B 0 = 1) (h1 : B 1 = t) (h2 : B 2 = t^2) (a b c : K) :
    ∀ i : Fin 3, B.repr (algebraMap K L a + algebraMap K L b * t +
      algebraMap K L c * t^2) i = ![a,b,c] i := by
  have he : algebraMap K L a + algebraMap K L b * t + algebraMap K L c * t^2 =
      a • B 0 + b • B 1 + c • B 2 := by simp [h0,h1,h2,Algebra.smul_def]
  rw [he]
  intro i
  fin_cases i <;> simp

variable {t : L} {B : Basis (Fin 3) K L}

lemma coefficients (h0 : B 0 = 1) (h1 : B 1 = t) (h2 : B 2 = t^2)
    {a b c d e f : K}
    (h : algebraMap K L a + algebraMap K L b * t + algebraMap K L c * t^2 =
      algebraMap K L d + algebraMap K L e * t + algebraMap K L f * t^2) :
    a = d ∧ b = e ∧ c = f := by
  have hh (i : Fin 3) : ![a,b,c] i = ![d,e,f] i := by
    rw [← repr h0 h1 h2, ← repr h0 h1 h2 d e f,h]
  exact ⟨hh 0, hh 1, hh 2⟩

lemma square_expansion (ht : t^3 = 3) (a b c : K) :
    (algebraMap K L a + algebraMap K L b * t + algebraMap K L c * t^2)^2 =
      algebraMap K L (a^2 + 6*b*c) + algebraMap K L (2*a*b + 3*c^2) * t +
      algebraMap K L (b^2 + 2*a*c) * t^2 := by
  simp only [map_add, map_pow, map_mul, map_ofNat]
  linear_combination (2*algebraMap K L b*algebraMap K L c+(algebraMap K L c)^2*t)*ht

theorem square_iff (ht : t^3 = 3) (h0 : B 0 = 1) (h1 : B 1 = t) (h2 : B 2 = t^2) (x : K) :
    IsSquare (algebraMap K L x - t) ↔
      ∃ a b c : K, a^2 + 6*b*c = x ∧ 2*a*b + 3*c^2 = -1 ∧ b^2 + 2*a*c = 0 := by
  rw [isSquare_iff_exists_sq]
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨a,b,c,rfl⟩ := coordinates h0 h1 h2 z
    refine ⟨a,b,c,coefficients h0 h1 h2 ?_⟩
    rw [← square_expansion ht, ← hz]
    simp [sub_eq_add_neg]
  · rintro ⟨a,b,c,ha,hb,hc⟩
    refine ⟨algebraMap K L a + algebraMap K L b * t + algebraMap K L c * t^2, ?_⟩
    rw [square_expansion ht,ha,hb,hc]
    simp [sub_eq_add_neg]

variable {t : L} {B : Basis (Fin 3) K L}

lemma matrix (ht : t^3 = 3) (h0 : B 0 = 1) (h1 : B 1 = t) (h2 : B 2 = t^2)
    (a b c : K) :
    Algebra.leftMulMatrix B (algebraMap K L a + algebraMap K L b*t + algebraMap K L c*t^2) =
      !![a,3*c,3*b; b,a,3*c; c,b,a] := by
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  fin_cases j
  · change B.repr (_ * B 0) i = _
    rw [h0, mul_one, repr h0 h1 h2]
    fin_cases i <;> rfl
  · change B.repr (_ * B 1) i = _
    rw [h1]
    have he : (algebraMap K L a + algebraMap K L b*t + algebraMap K L c*t^2)*t =
        algebraMap K L (3*c) + algebraMap K L a*t + algebraMap K L b*t^2 := by
      simp only [map_mul,map_ofNat]
      linear_combination algebraMap K L c * ht
    rw [he,repr h0 h1 h2]
    fin_cases i <;> rfl
  · change B.repr (_ * B 2) i = _
    rw [h2]
    have he : (algebraMap K L a + algebraMap K L b*t + algebraMap K L c*t^2)*t^2 =
        algebraMap K L (3*b) + algebraMap K L (3*c)*t + algebraMap K L a*t^2 := by
      simp only [map_mul,map_ofNat]
      linear_combination (algebraMap K L b + algebraMap K L c*t)*ht
    rw [he,repr h0 h1 h2]
    fin_cases i <;> rfl

lemma norm (ht : t^3 = 3) (h0 : B 0 = 1) (h1 : B 1 = t) (h2 : B 2 = t^2)
    (a b c : K) :
    Algebra.norm K (algebraMap K L a + algebraMap K L b*t + algebraMap K L c*t^2) =
      a^3 + 3*b^3 + 9*c^3 - 9*a*b*c := by
  rw [Algebra.norm_eq_matrix_det B, matrix ht h0 h1 h2, Matrix.det_fin_three]
  simp
  ring

lemma trace (ht : t^3 = 3) (h0 : B 0 = 1) (h1 : B 1 = t) (h2 : B 2 = t^2)
    (a b c : K) :
    Algebra.trace K L (algebraMap K L a + algebraMap K L b*t + algebraMap K L c*t^2) = 3*a := by
  rw [Algebra.trace_eq_matrix_trace B, matrix ht h0 h1 h2, Matrix.trace_fin_three]
  simp
  ring

variable {t : L} {B : Basis (Fin 3) K L}

/-- The Kummer obstruction must be a nonsquare of square norm. -/
theorem obstruct [NumberField K] (hd : AbsDiscrIsPowSeven K)
    (ht : t^3 = 3) (h0 : B 0 = 1) (h1 : B 1 = t) (h2 : B 2 = t^2)
    {x y : K} (h : y^2 = x^3 - 3) :
    ∃ x y : K, y^2 = x^3 - 3 ∧ ¬ IsSquare (algebraMap K L x - t) ∧
      Algebra.norm K (algebraMap K L x - t) = y^2 := by
  obtain ⟨u,v,he,hn⟩ := seven_descent hd h
  refine ⟨u,v,he,fun hs => hn ((square_iff ht h0 h1 h2 u).mp hs), ?_⟩
  have hm := norm ht h0 h1 h2 u (-1) 0
  rw [he]
  simpa [sub_eq_add_neg, pow_succ] using hm

end PureThree

/-!
# Ideal and unit obstructions to triviality

Credit: @PythonProgrammer77, Codex (GPT-6), for MathOverflow 213033.
The local calculation at three adapts @justinehler's R1.H3 argument.

If t³ = 3 then all finite valuations of x − t are even. At a pole
use the square norm equation. At a zero use the complementary factor
and exclude primes above 3 by passing to the smaller field.
Consequently, when the ideal class group has no 2-torsion, a nontrivial
point forces a nonsquare unit of square relative norm on the given line
up to multiplication by a square.
-/

namespace MordellParity
open OMA.S_mo_213033 MordellSeven PureThree NumberField IsDedekindDomain WithZero
open scoped NumberField
variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable [NumberField K] [NumberField L]

/-- Local integrality is preserved above a prime. -/
theorem lift_integrality (v : HeightOneSpectrum (𝓞 L))
    (w : HeightOneSpectrum (𝓞 K)) (hw : w.asIdeal = v.asIdeal.under (𝓞 K))
    {x : K} (h : w.valuation K x ≤ 1) :
    v.valuation L (algebraMap K L x) ≤ 1 := by
  change x ∈ (w.valuation K).valuationSubring at h
  rw [← w.valuationSubringAtPrime_eq_valuationSubring] at h
  obtain ⟨a,s,hs,rfl⟩ := h
  have hs' : algebraMap (𝓞 K) (𝓞 L) s ∉ v.asIdeal := by
    rw [← Ideal.mem_under, ← hw]
    exact hs
  have hm (b : 𝓞 K) : algebraMap K L (algebraMap (𝓞 K) K b) =
      algebraMap (𝓞 L) L (algebraMap (𝓞 K) (𝓞 L) b) := by
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  change v.valuation L (algebraMap K L (algebraMap (𝓞 K) K a *
    (algebraMap (𝓞 K) K s)⁻¹)) ≤ 1
  rw [map_mul, map_inv₀, hm, hm, map_mul, map_inv₀, v.valuation_of_algebraMap,
    v.valuation_of_algebraMap, v.intValuation_eq_one_iff.mpr hs', inv_one, mul_one]
  exact v.intValuation_le_one _

-- Localized form of the valuation argument from @justinehler's R1.H3.
lemma at_three (hd : ¬ (3 : ℤ) ∣ NumberField.discr K)
    (w : HeightOneSpectrum (𝓞 K)) (h : (3 : 𝓞 K) ∈ w.asIdeal) :
    w.valuation K 3 = exp (-1 : ℤ) := by
  let p : Ideal ℤ := Ideal.span {3}
  have hp : Prime (3 : ℤ) := Int.prime_three
  have hmax : p.IsMaximal :=
    (Ideal.irreducible_iff_isMaximal_span_singleton hp.ne_zero).mp hp.irreducible
  have hu := (NumberField.not_dvd_discr_iff_isUnramifiedIn K (𝓞 K) hp).mp hd
  have hm : p.map (algebraMap ℤ (𝓞 K)) = Ideal.span {3} := by simp [p, Ideal.map_span]
  have hle : p.map (algebraMap ℤ (𝓞 K)) ≤ w.asIdeal := by
    rwa [hm, Ideal.span_singleton_le_iff_mem]
  have hl : w.asIdeal.LiesOver p := by
    apply (Ideal.liesOver_iff ..).mpr
    exact hmax.eq_of_le (Ideal.IsPrime.ne_top inferInstance) (Ideal.map_le_iff_le_comap.mp hle)
  have h3 : (3 : 𝓞 K) ∉ w.asIdeal^2 := by
    intro he
    apply (Ideal.ramificationIdx'_ne_one_iff hle).mpr
      (by rwa [hm, Ideal.span_singleton_le_iff_mem])
    rw [Ideal.ramificationIdx'_eq_ramificationIdx' p _ (by rw [hm]; simp)]
    exact hu.ramificationIdx_eq_one hl
  have he : (3 : K) = algebraMap (𝓞 K) K (3 : 𝓞 K) := (map_ofNat (algebraMap (𝓞 K) K) 3).symm
  rw [he,w.valuation_of_algebraMap]
  apply eq_exp_neg_one_of_bounds
  · rw [lt_iff_not_ge]
    intro hle'
    exact h3 ((w.intValuation_le_pow_iff_mem (3 : 𝓞 K) 2).mp (by simpa using hle'))
  · simpa using (w.intValuation_le_pow_iff_mem (3 : 𝓞 K) 1).mpr (by simpa using h)

lemma above_three (hd : ¬ (3 : ℤ) ∣ NumberField.discr K)
    (v : HeightOneSpectrum (𝓞 L)) (hv : v.valuation L 3 < 1)
    {x y : K} (h : y^2 = x^3 - 3) :
    1 ≤ v.valuation L (algebraMap K L x) := by
  let P := v.asIdeal.under (𝓞 K)
  have hm : (3 : 𝓞 K) ∈ P := by
    rw [show P = v.asIdeal.under (𝓞 K) from rfl, Ideal.mem_under,
      ← v.valuation_lt_one_iff_mem (K := L)]
    simpa [map_ofNat] using hv
  have hn : P ≠ ⊥ := by
    intro he
    rw [he, Ideal.mem_bot] at hm
    exact (by norm_num : (3 : 𝓞 K) ≠ 0) hm
  let w : HeightOneSpectrum (𝓞 K) := ⟨P, inferInstance, hn⟩
  have h3 := at_three hd w hm
  have hx : 1 ≤ w.valuation K x := by
    by_contra! hlt
    have hle : w.valuation K x ≤ exp (-1 : ℤ) := by
      by_cases he : w.valuation K x = 0
      · rw [he]; exact bot_le
      rw [← exp_log he, ← exp_zero, exp_lt_exp] at hlt
      rw [← exp_log he, exp_le_exp]
      omega
    have hx3 : w.valuation K (x^3) < w.valuation K 3 := by
      rw [map_pow,h3]
      refine (pow_le_pow_left' hle 3).trans_lt ?_
      rw [← exp_nsmul,exp_lt_exp]
      norm_num
    apply no_sq_eq_exp_neg_one (w.valuation K y)
    rw [← map_pow,h,Valuation.map_sub_eq_of_lt_right _ hx3,h3]
  have hi := lift_integrality v w rfl (x := x⁻¹) (by rw [map_inv₀];exact inv_le_one_of_one_le₀ hx)
  rw [map_inv₀,map_inv₀] at hi
  have he : x ≠ 0 := by
    rintro rfl
    simp at hx
  have ne : v.valuation L (algebraMap K L x) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr ((map_ne_zero_iff _ (algebraMap K L).injective).mpr he)
  exact (inv_le_one₀ (lt_of_le_of_ne bot_le ne.symm)).mp hi

omit [NumberField L] in
/-- The cubic factor complementary to x − t is a unit at its zeros away from 3.
At a pole the exponent of x is even. -/
theorem local_square (v : Valuation L (WithZero (Multiplicative ℤ)))
    {t x y : L} (ht : t^3 = 3) (h : y^2 = x^3 - 3)
    (h3 : v 3 ≤ 1) (hx : v 3 < 1 → 1 ≤ v x) :
    IsSquare (v (x - t)) := by
  have hvt : v t ^ 3 = v 3 := by rw [← map_pow,ht]
  by_cases hp : v t < v x
  · have hne : v x ≠ 0 := ne_of_gt (bot_le.trans_lt hp)
    have he : v 3 < v (x^3) := by
      rw [← hvt,map_pow]
      exact pow_lt_pow_left₀ hp bot_le (by decide)
    have hy : v y ^ 2 = v x ^ 3 := by
      rw [← map_pow,h,v.map_sub_eq_of_lt_left he,map_pow]
    rw [v.map_sub_eq_of_lt_left hp, isSquare_iff_exists_sq]
    refine ⟨v y / v x, ?_⟩
    rw [div_pow,hy,pow_succ, mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ hne)]
  have ht1 : v t ≤ 1 := by
    by_contra! he
    exact (not_lt.mpr h3) (hvt ▸ one_lt_pow₀ he (by decide : 3 ≠ 0))
  have ht' : v t = 1 := by
    by_contra hn
    have hl := ht1.lt_of_ne hn
    have hl' : v 3 < 1 := by rw [← hvt]; exact pow_lt_one₀ bot_le hl (by decide)
    exact hp (hl.trans_le (hx hl'))
  have h3' : v 3 = 1 := by rw [← hvt,ht',one_pow]
  have hx' := (le_of_not_gt hp).trans ht1
  have hd := v.map_sub_le hx' ht1
  rcases hd.eq_or_lt with he | he
  · rw [he]; exact IsSquare.one
  have hb : v (x+t+t) ≤ 1 := v.map_add_le (v.map_add_le hx' ht1) ht1
  have hprod : v ((x-t)*(x+t+t)) < 1 := by
    rw [map_mul]
    simpa using (mul_le_mul_right hb (v (x-t))).trans_lt (show v (x-t) * 1 < 1 by simpa using he)
  have ht3 : v (3*t^2) = 1 := by rw [map_mul,map_pow,h3',ht',one_pow,mul_one]
  have hc : v ((x-t)*(x+t+t)+3*t^2) = 1 :=
    (v.map_add_eq_of_lt_right (hprod.trans_eq ht3.symm)).trans ht3
  have hi : (x-t)*((x-t)*(x+t+t)+3*t^2) = y^2 := by
    rw [h];linear_combination -ht
  have hj := congrArg v hi
  rw [map_mul,hc,mul_one,map_pow] at hj
  exact (isSquare_iff_exists_sq _).mpr ⟨v y,hj⟩

theorem all_squares (hd : ¬ (3 : ℤ) ∣ NumberField.discr K)
    {t : L} (ht : t^3 = 3) {x y : K} (h : y^2 = x^3 - 3)
    (v : HeightOneSpectrum (𝓞 L)) :
    IsSquare (v.valuation L (algebraMap K L x - t)) := by
  have he : (algebraMap K L y)^2 = (algebraMap K L x)^3 - 3 := by
    simpa only [map_pow,map_sub,map_ofNat] using congrArg (algebraMap K L) h
  apply local_square _ ht he _ (fun hv => above_three hd v hv h)
  simpa only [map_ofNat] using v.valuation_le_one (K := L) (3 : 𝓞 L)

/-- Even valuations force the principal ideal to be a square ideal. -/
theorem square_ideal {a : 𝓞 L} (ha : a ≠ 0)
    (h : ∀ v : HeightOneSpectrum (𝓞 L), IsSquare (v.valuation L (a : L))) :
    IsSquare (Ideal.span {a}) := by
  let I : Ideal (𝓞 L) := Ideal.span {a}
  have hI : I ≠ ⊥ := by simpa [I, Ideal.span_singleton_eq_bot] using ha
  change IsSquare I
  rw [← Ideal.finprod_heightOneSpectrum_pow_multiplicity hI]
  apply finprod_induction IsSquare IsSquare.one (fun _ _ => IsSquare.mul)
  intro v
  have hv := h v
  change IsSquare (v.valuation L (algebraMap (𝓞 L) L a)) at hv
  rw [v.valuation_of_algebraMap, v.intValuation_eq_exp_neg_multiplicity ha,
    isSquare_iff_exists_sq] at hv
  obtain ⟨b,hb⟩ := hv
  have hn : b ≠ 0 := by
    rintro rfl
    rw [zero_pow (by decide : 2 ≠ 0)] at hb
    exact exp_ne_zero hb
  rw [← exp_log hn, ← exp_nsmul, exp_inj, nsmul_eq_mul] at hb
  change -(multiplicity v.asIdeal I : ℤ) = _ at hb
  norm_num at hb
  have he : multiplicity v.asIdeal I = multiplicity v.asIdeal I / 2 * 2 := by omega
  exact (isSquare_iff_exists_sq _).mpr ⟨v.asIdeal ^ (multiplicity v.asIdeal I / 2),
    by rw [← pow_mul, ← he]⟩

/-- With no 2-torsion in the ideal class group, a square ideal gives a unit
representative of the square class. -/
lemma unit_class (hc : ∀ (I : Ideal (𝓞 L)), (I^2).IsPrincipal → I.IsPrincipal)
    {x : L} (hx : ∀ v : HeightOneSpectrum (𝓞 L), IsSquare (v.valuation L x)) :
    ∃ (u : (𝓞 L)ˣ) (z : L), x = (u.val : L) * z^2 := by
  by_cases hn : x = 0
  · exact ⟨1,0,by simp [hn]⟩
  obtain ⟨a,b,hb,he⟩ := IsFractionRing.div_surjective (𝓞 L) x
  have nb := nonZeroDivisors.ne_zero hb
  have nb' : algebraMap (𝓞 L) L b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 L) L)).mpr nb
  have hh : algebraMap (𝓞 L) L (a*b) = x * (algebraMap (𝓞 L) L b)^2 := by
    rw [map_mul,← he]
    field_simp
  have nn : a*b ≠ 0 := by
    intro e
    rw [e,map_zero] at hh
    exact mul_ne_zero hn (pow_ne_zero _ nb') hh.symm
  have hi : IsSquare (Ideal.span {a*b}) := by
    apply square_ideal nn
    intro v
    change IsSquare (v.valuation L (algebraMap (𝓞 L) L (a*b)))
    rw [hh,map_mul,map_pow]
    exact (hx v).mul (IsSquare.sq _)
  obtain ⟨I,hI⟩ := (isSquare_iff_exists_sq _).mp hi
  have hp := hc I (by rw [← hI]; infer_instance)
  obtain ⟨c,hc'⟩ := Submodule.IsPrincipal.principal I
  change I = Ideal.span {c} at hc'
  rw [hc',Ideal.span_singleton_pow] at hI
  obtain ⟨u,hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hI.symm
  refine ⟨u,algebraMap (𝓞 L) L c / algebraMap (𝓞 L) L b,?_⟩
  change x = algebraMap (𝓞 L) L u.val * _
  rw [div_pow,← mul_div_assoc,eq_div_iff (pow_ne_zero _ nb'),← hh,← hu,map_mul,map_pow,mul_comm]

/-- A nonzero point gives either 2-torsion in the class group or an
exceptional unit class represented by an element x − t of square norm. -/
theorem alternatives (hd : AbsDiscrIsPowSeven K) {t : L} {B : Module.Basis (Fin 3) K L}
    (ht : t^3 = 3) (h0 : B 0 = 1) (h1 : B 1 = t) (h2 : B 2 = t^2)
    {x y : K} (h : y^2 = x^3 - 3) :
    (∃ I : Ideal (𝓞 L), (I^2).IsPrincipal ∧ ¬ I.IsPrincipal) ∨
    ∃ (u : (𝓞 L)ˣ) (z : L) (x : K), ¬ IsSquare (u.val : L) ∧
      IsSquare (Algebra.norm K (u.val : L)) ∧ algebraMap K L x - t = (u.val : L)*z^2 := by
  by_cases hc : ∀ I : Ideal (𝓞 L), (I^2).IsPrincipal → I.IsPrincipal
  · right
    obtain ⟨a,b,he,hn,hm⟩ := obstruct hd ht h0 h1 h2 h
    have h₃ : ¬ (3 : ℤ) ∣ NumberField.discr K := by
      simpa using not_dvd_discr hd (q := 3) (by decide) (by decide)
    obtain ⟨u,z,hz⟩ := unit_class hc (all_squares h₃ ht he)
    refine ⟨u,z,a,?_,?_,hz⟩
    · intro hs
      exact hn (hz.symm ▸ hs.mul (IsSquare.sq z))
    · have nz : z ≠ 0 := by
        rintro rfl
        exact hn (by simp [hz])
      let := Module.Finite.of_basis B
      have hnorm : Algebra.norm K z ≠ 0 := Algebra.norm_ne_zero_iff.mpr nz
      rw [hz,map_mul,map_pow] at hm
      rw [eq_div_iff (pow_ne_zero _ hnorm) |>.mpr hm]
      exact (IsSquare.sq b).div (IsSquare.sq _)
  · push Not at hc
    exact .inl hc

end MordellParity

/-!
# A mod-four obstruction in the pure cubic field

Credit: @PythonProgrammer77, Codex (GPT-6), for MathOverflow 213033.

Over the rationals there is no nonzero square multiple of t² − 2 of the
form x − m²t, where t³ = 3. Two of the coefficient equations already
force every homogeneous coordinate to be even, after clearing denominators.
In particular the unit t² − 2 is not a square.
-/

namespace PureDyadic
open PureThree MordellParity NumberField
open scoped NumberField
variable {L : Type} [Field L] [NumberField L] {t : L} {B : Module.Basis (Fin 3) ℚ L}

/-- In the pure cubic field, the unit t² − 2 has the wrong residue class
modulo four. This finite calculation also detects a common factor of 2. -/
lemma mod_four :
    ∀ a b c m : ZMod 4, a^2 + 6*b*c = 2*(b^2 + 2*a*c) →
      3*(b^2 + 2*a*c) - 2*(2*a*b + 3*c^2) = -m^2 →
      2*a = 0 ∧ 2*b = 0 ∧ 2*c = 0 ∧ 2*m = 0 := by
  decide

lemma even_of_mod {a : ℤ} (h : 2*(a : ZMod 4) = 0) : 2 ∣ a := by
  have hd : (4 : ℤ) ∣ 2*a := by
    have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd (2*a) 4).mp (by push_cast;exact h)
    exact_mod_cast hh
  omega

theorem integral_zero {a b c m : ℤ}
    (h : a^2 + 6*b*c = 2*(b^2 + 2*a*c))
    (g : 3*(b^2 + 2*a*c) - 2*(2*a*b + 3*c^2) = -m^2) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ m = 0 := by
  generalize hn : a.natAbs + b.natAbs + c.natAbs + m.natAbs = n
  induction n using Nat.strong_induction_on generalizing a b c m with
  | h n ih =>
    by_cases hn' : n = 0
    · omega
    obtain ⟨ha,hb,hc,hm⟩ := mod_four a b c m
      (by simpa using congrArg (Int.castRingHom (ZMod 4)) h)
      (by simpa using congrArg (Int.castRingHom (ZMod 4)) g)
    obtain ⟨a,rfl⟩ := even_of_mod ha
    obtain ⟨b,rfl⟩ := even_of_mod hb
    obtain ⟨c,rfl⟩ := even_of_mod hc
    obtain ⟨m,rfl⟩ := even_of_mod hm
    have h' : a^2 + 6*b*c = 2*(b^2 + 2*a*c) := by linarith only [h]
    have g' : 3*(b^2 + 2*a*c) - 2*(2*a*b + 3*c^2) = -m^2 := by linarith only [g]
    have he := ih (a.natAbs + b.natAbs + c.natAbs + m.natAbs) (by omega) h' g' rfl
    omega

theorem rational_zero {a b c m : ℚ}
    (h : a^2 + 6*b*c = 2*(b^2 + 2*a*c))
    (g : 3*(b^2 + 2*a*c) - 2*(2*a*b + 3*c^2) = -m^2) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ m = 0 := by
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    ![a,b,c,m]
  obtain ⟨A,hA⟩ := hd 0
  obtain ⟨B,hB⟩ := hd 1
  obtain ⟨C,hC⟩ := hd 2
  obtain ⟨M,hM⟩ := hd 3
  simp [Algebra.smul_def] at hA hB hC hM
  let D : ℚ := (d.val : ℚ)
  have hD : D ≠ 0 := by unfold D;exact_mod_cast nonZeroDivisors.ne_zero d.prop
  have hh : A^2 + 6*B*C = 2*(B^2 + 2*A*C) := by
    suffices (A : ℚ)^2 + 6*B*C = 2*((B : ℚ)^2 + 2*A*C) by exact_mod_cast this
    rw [hA,hB,hC]
    linear_combination D^2*h
  have gg : 3*(B^2 + 2*A*C) - 2*(2*A*B + 3*C^2) = -M^2 := by
    suffices 3*((B : ℚ)^2 + 2*A*C) - 2*(2*(A : ℚ)*B + 3*C^2) = -(M : ℚ)^2 by
      exact_mod_cast this
    rw [hA,hB,hC,hM]
    linear_combination D^2*g
  obtain ⟨rfl,rfl,rfl,rfl⟩ := integral_zero hh gg
  have hz : (d.val : ℚ) ≠ 0 := hD
  simp [eq_comm,hz] at hA hB hC hM
  exact ⟨hA,hB,hC,hM⟩

lemma expansion (ht : t^3 = 3) (a b c : ℚ) :
    (t^2-2)*(algebraMap ℚ L a + algebraMap ℚ L b*t + algebraMap ℚ L c*t^2) =
      algebraMap ℚ L (3*b-2*a) + algebraMap ℚ L (3*c-2*b)*t +
      algebraMap ℚ L (a-2*c)*t^2 := by
  simp only [map_mul,map_sub,map_ofNat]
  linear_combination (algebraMap ℚ L b + algebraMap ℚ L c*t)*ht

/-- No nonzero square multiple of this unit lies on a line with
constant coefficient arbitrary, linear coefficient a negative square
and quadratic coefficient zero. -/
theorem line (ht : t^3 = 3) (h0 : B 0 = 1) (h1 : B 1 = t) (h2 : B 2 = t^2)
    {z : L} {x m : ℚ} (he : (t^2-2)*z^2 = algebraMap ℚ L x - algebraMap ℚ L (m^2)*t) :
    z = 0 ∧ m = 0 := by
  obtain ⟨a,b,c,rfl⟩ := coordinates h0 h1 h2 z
  rw [square_expansion ht,expansion ht] at he
  have H := coefficients h0 h1 h2 (he.trans
    (show _ = algebraMap ℚ L x + algebraMap ℚ L (-m^2)*t + algebraMap ℚ L 0*t^2 by
      simp [sub_eq_add_neg]))
  obtain ⟨rfl,rfl,rfl,rfl⟩ := rational_zero (sub_eq_zero.mp H.2.2) H.2.1
  simp

theorem nonsquare (ht : t^3 = 3) (h0 : B 0 = 1) (h1 : B 1 = t) (h2 : B 2 = t^2) :
    ¬ IsSquare (t^2-2) := by
  rw [isSquare_iff_exists_sq]
  rintro ⟨z,hz⟩
  by_cases hn : z = 0
  · rw [hn,zero_pow (by decide : 2 ≠ 0)] at hz
    have he : t^2 = 2 := sub_eq_zero.mp hz
    have hi : (3 : L)^2 = 2^3 := by rw [← ht, ← he];ring
    norm_num at hi
  have hh : (t^2-2)*(z⁻¹)^2 = algebraMap ℚ L 1 - algebraMap ℚ L (0^2)*t := by
    rw [hz,inv_pow,mul_inv_cancel₀ (pow_ne_zero _ hn)]
    simp
  exact inv_ne_zero hn (line ht h0 h1 h2 hh).1

end PureDyadic

/-!
# Unit square classes in the field generated by a cube root of three

Credit: @PythonProgrammer77, Codex (GPT-6), for MathOverflow 213033.

Bound the discriminant and determine the signature from the trace matrix.
Dirichlet's unit theorem and the sign of the norm in odd degree identify
all nonsquare units of square norm up to a square. The explicit unit
t² − 2 represents this class. The modulo-four obstruction therefore
excludes all these units at once.
-/

namespace PureDyadic
open PureThree MordellParity NumberField
open scoped NumberField
variable {L : Type} [Field L] [NumberField L] {t : L} {B : Module.Basis (Fin 3) ℚ L}

omit [NumberField L] in
lemma integral (ht : t^3 = 3) : IsIntegral ℤ t := by
  apply IsIntegral.of_pow (by decide : 0 < 3)
  rw [ht]
  rw [← map_ofNat (algebraMap ℤ L) 3]
  exact isIntegral_algebraMap

lemma discriminant_multiple (h : ∀ i, IsIntegral ℤ (B i)) :
    ∃ n : ℤ, Algebra.discr ℚ B = (n : ℚ)^2 * (discr L : ℚ) := by
  classical
  let C := integralBasis L
  let D := B.reindex (B.indexEquiv C)
  have hi : IsIntegral ℤ (C.toMatrix D).det := by
    apply IsIntegral.det
    intro i j
    have hj : IsIntegral ℤ (D j) := by
      unfold D
      rw [
        Module.Basis.reindex_apply]
      exact h _
    let a : 𝓞 L := ⟨D j,hj⟩
    change IsIntegral ℤ (((integralBasis L).repr (algebraMap (𝓞 L) L a)) i)
    rw [integralBasis_repr_apply]
    exact isIntegral_algebraMap
  obtain ⟨n,hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  refine ⟨n,?_⟩
  have hd : Algebra.discr ℚ D = Algebra.discr ℚ B := by
    unfold D
    rw [Module.Basis.coe_reindex,Algebra.discr_reindex]
  rw [← hd,coe_discr]
  have he := Algebra.discr_of_matrix_vecMul C (C.toMatrix D)
  rw [C.toMatrix_map_vecMul,← hn] at he
  exact he

lemma discr_power (ht : t^3 = 3) (h0 : B 0 = 1) (h1 : B 1 = t) (h2 : B 2 = t^2) :
    Algebra.discr ℚ B = -243 := by
  have h₀ : Algebra.trace ℚ L 1 = 3 := by
    simpa using PureThree.trace ht h0 h1 h2 1 0 0
  have h₁ : Algebra.trace ℚ L t = 0 := by
    simpa using PureThree.trace ht h0 h1 h2 0 1 0
  have h₂ : Algebra.trace ℚ L (t^2) = 0 := by
    simpa using PureThree.trace ht h0 h1 h2 0 0 1
  have h₃ : Algebra.trace ℚ L 3 = 9 := by
    have hh := PureThree.trace ht h0 h1 h2 3 0 0
    norm_num [map_ofNat] at hh
    exact hh
  have h₄ : Algebra.trace ℚ L (t^2*t^2) = 0 := by
    rw [show t^2*t^2 = t^3*t by ring,ht,show (3 : L)*t = t+t+t by ring]
    simp [h₁]
  rw [Algebra.discr_def,Matrix.det_fin_three]
  simp only [Algebra.traceMatrix_apply,Algebra.traceForm_apply,h0,h1,h2,one_mul,mul_one,
    show t*t = t^2 by ring,show t*t^2 = 3 by rw [← pow_succ',ht],
    show t^2*t = 3 by rw [← pow_succ,ht],h₀,h₁,h₂,h₃,h₄]
  norm_num

open NumberField.InfinitePlace

theorem signature (ht : t^3 = 3) (h0 : B 0 = 1) (h1 : B 1 = t) (h2 : B 2 = t^2) :
    Module.finrank ℚ L = 3 ∧ -243 ≤ discr L ∧ discr L < 0 ∧
      nrComplexPlaces L = 1 ∧ NumberField.Units.rank L = 1 := by
  have hdim : Module.finrank ℚ L = 3 := by rw [Module.finrank_eq_card_basis B];simp
  have h : ∀ i, IsIntegral ℤ (B i) := by
    intro i
    fin_cases i
    · change IsIntegral ℤ (B 0)
      rw [h0]; exact isIntegral_one
    · change IsIntegral ℤ (B 1)
      rw [h1]; exact integral ht
    · change IsIntegral ℤ (B 2)
      rw [h2]; exact (integral ht).pow 2
  obtain ⟨n,hn⟩ := discriminant_multiple h
  rw [discr_power ht h0 h1 h2] at hn
  have he : -243 = n^2 * discr L := by exact_mod_cast hn
  have hd : discr L < 0 := by
    by_contra! hp
    have := mul_nonneg (sq_nonneg n) hp
    omega
  have hnz : n^2 ≠ 0 := fun hh => by rw [hh,zero_mul] at he;contradiction
  have hb : -243 ≤ discr L := by
    have hn' : 1 ≤ n^2 := by have := sq_nonneg n;omega
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hn') hd.le]
  have hp := card_add_two_mul_card_eq_rank L
  have hc : nrComplexPlaces L = 1 := by
    by_contra hn
    have hc : nrComplexPlaces L = 0 := by omega
    have hs := sign_discr L
    rw [hc,pow_zero,Int.sign_eq_neg_one_of_neg hd] at hs
    contradiction
  refine ⟨hdim,hb,hd,hc,?_⟩
  rw [NumberField.Units.rank, card_eq_nrRealPlaces_add_nrComplexPlaces]
  omega

lemma norm_sign (hd : Module.finrank ℚ L = 3) {z : L} (hz : z ≠ 0)
    (h : IsSquare (Algebra.norm ℚ z)) : ¬ IsSquare (-z) := by
  have hn : Algebra.norm ℚ (-1 : L) = -1 := by
    have he := Algebra.norm_algebraMap (S := L) (-1 : ℚ)
    norm_num [hd] at he
    exact he
  intro hs
  have ht := hs.map (Algebra.norm ℚ (S := L))
  rw [show -z = -1*z by ring,map_mul,hn,neg_one_mul] at ht
  obtain ⟨x,hx⟩ := (isSquare_iff_exists_sq _).mp h
  obtain ⟨y,hy⟩ := (isSquare_iff_exists_sq _).mp ht
  apply (Algebra.norm_ne_zero_iff (R := ℚ)).mpr hz
  linarith [sq_nonneg x,sq_nonneg y]

open NumberField.Units in
lemma nontrivial_units (hd : Module.finrank ℚ L = 3) (hr : NumberField.Units.rank L = 1) :
    ∃ f : L, ∀ u : (𝓞 L)ˣ, IsSquare (Algebra.norm ℚ (u.val : L)) →
      ¬ IsSquare (u.val : L) → ∃ z : L, (u.val : L) = f*z^2 ∨ (u.val : L) = -(f*z^2) := by
  obtain ⟨hu⟩ := Fintype.card_eq_one_iff_nonempty_unique.mp
    (show Fintype.card (Fin (NumberField.Units.rank L)) = 1 by simpa using hr)
  let F := fundSystem L default
  let f : L := F.val
  refine ⟨f,?_⟩
  intro u hn hs
  have nz : (u.val : L) ≠ 0 := by
    exact (map_ne_zero_iff (algebraMap (𝓞 L) L) (IsFractionRing.injective _ _)).mpr u.ne_zero
  have hn' := norm_sign hd nz hn
  obtain ⟨⟨ζ,e⟩,he,_⟩ := exist_unique_eq_mul_prod L u
  rw [Fintype.prod_unique] at he
  have hv : (u.val : L) = ((ζ.val.val : 𝓞 L) : L)* f^(e default) := by
    rw [he]
    exact (coe_mul _ _).trans (congrArg _ (coe_zpow F (e default)))
  have hz : (ζ.val.val : L) = 1 ∨ (ζ.val.val : L) = -1 := by
    rcases torsion_eq_one_or_neg_one_of_odd_finrank (by rw [hd];decide) ζ with h|h
    · left; rw [h]; exact coe_one
    · right;rw [h];exact coe_neg_one
  obtain ⟨n,h|h⟩ := Int.even_or_odd' (e default)
  · rw [h,two_mul,zpow_add₀ (show f ≠ 0 from
      (map_ne_zero_iff (algebraMap (𝓞 L) L) (IsFractionRing.injective _ _)).mpr F.ne_zero)] at hv
    rcases hz with h|h
    · rw [h,one_mul] at hv
      exact (hs ⟨_,hv⟩).elim
    · rw [h,neg_one_mul] at hv
      exact (hn' ⟨_,by rw [hv,neg_neg]⟩).elim
  · have nf : f ≠ 0 := (map_ne_zero_iff (algebraMap (𝓞 L) L)
      (IsFractionRing.injective _ _)).mpr F.ne_zero
    rw [h,two_mul,zpow_add₀ nf,zpow_one,zpow_add₀ nf] at hv
    refine ⟨f^n,?_⟩
    rcases hz with h|h
    · left;rw [hv,h];ring
    · right;rw [hv,h];ring

lemma special_unit (ht : t^3 = 3) :
    ∃ u : (𝓞 L)ˣ, (u.val : L) = t^2 - 2 := by
  let a : 𝓞 L := ⟨t,integral ht⟩
  have ha : a^3 = 3 := by
    apply (IsFractionRing.injective (𝓞 L) L)
    rw [map_pow,map_ofNat]
    exact ht
  have he : (a^2-2)*(a^4+2*a^2+4) = 1 := by
    linear_combination (a^3+3)*ha
  refine ⟨⟨a^2-2,a^4+2*a^2+4,he,by rw [mul_comm,he]⟩,?_⟩
  change algebraMap (𝓞 L) L (a^2-2) = _
  rw [map_sub,map_pow,map_ofNat]
  rfl

theorem special_norm (ht : t^3 = 3) (h0 : B 0 = 1) (h1 : B 1 = t) (h2 : B 2 = t^2) :
    Algebra.norm ℚ (t^2-2) = 1 := by
  have h := PureThree.norm ht h0 h1 h2 (-2) 0 1
  norm_num [sub_eq_add_neg,add_comm] at h ⊢
  exact h

lemma unique_class (hd : Module.finrank ℚ L = 3) (hr : NumberField.Units.rank L = 1)
    (u v : (𝓞 L)ˣ) (hu : IsSquare (Algebra.norm ℚ (u.val : L)))
    (hv : IsSquare (Algebra.norm ℚ (v.val : L)))
    (nu : ¬ IsSquare (u.val : L)) (nv : ¬ IsSquare (v.val : L)) :
    IsSquare ((u.val : L) * (v.val : L)) := by
  have hm : IsSquare (Algebra.norm ℚ ((u.val : L) * (v.val : L))) := by
    rw [map_mul];exact hu.mul hv
  have nz (w : (𝓞 L)ˣ) : (w.val : L) ≠ 0 :=
    (map_ne_zero_iff (algebraMap (𝓞 L) L) (IsFractionRing.injective _ _)).mpr w.ne_zero
  have hn := norm_sign hd (mul_ne_zero (nz u) (nz v)) hm
  obtain ⟨f,hf⟩ := nontrivial_units hd hr
  obtain ⟨a,ha⟩ := hf u hu nu
  obtain ⟨b,hb⟩ := hf v hv nv
  rcases ha with ha|ha <;> rcases hb with hb|hb
  · exact ⟨f*a*b,by rw [ha,hb];ring⟩
  · exact (hn ⟨f*a*b,by rw [ha,hb];ring⟩).elim
  · exact (hn ⟨f*a*b,by rw [ha,hb];ring⟩).elim
  · exact ⟨f*a*b,by rw [ha,hb];ring⟩

/-- The rational line cannot meet any nonsquare unit class of square norm. -/
theorem units (ht : t^3 = 3) (h0 : B 0 = 1) (h1 : B 1 = t) (h2 : B 2 = t^2)
    (u : (𝓞 L)ˣ) (hu : IsSquare (Algebra.norm ℚ (u.val : L)))
    (nu : ¬ IsSquare (u.val : L)) (z : L) (x : ℚ) :
    algebraMap ℚ L x - t ≠ (u.val : L)*z^2 := by
  obtain ⟨hd,_,_,_,hr⟩ := signature ht h0 h1 h2
  obtain ⟨v,hv⟩ := special_unit ht
  have hs := nonsquare ht h0 h1 h2
  have nf : t^2 - 2 ≠ 0 := fun h => hs (by rw [h]; exact IsSquare.zero)
  have h := unique_class hd hr u v hu
    (by rw [hv,special_norm ht h0 h1 h2];exact IsSquare.one) nu (by rwa [hv])
  rw [hv,isSquare_iff_exists_sq] at h
  obtain ⟨a,ha⟩ := h
  intro he
  have hw : (t^2-2)*(a*z/(t^2-2))^2 =
      algebraMap ℚ L x - algebraMap ℚ L ((1 : ℚ)^2)*t := by
    rw [one_pow,map_one,one_mul,he,div_pow,mul_pow,← ha]
    field_simp
  exact one_ne_zero (line ht h0 h1 h2 hw).2

end PureDyadic

/-!
# No affine rational points on the Mordell curve y² = x³ − 3

Credit: @PythonProgrammer77, Codex (GPT-6), for MathOverflow 213033.

The Minkowski bound is less than 5. Above 3 use t itself, and above 2
use the two factors of t³ − 1, with norms 2 and 4. The second factor
cannot lie in a prime of norm 2, since X² + X + 1 has no root in the
field of two elements. Thus the pure cubic field has class number one.
Together with the unit obstruction, this finishes the rational case.
-/

namespace PureClass
open PureThree PureDyadic NumberField NumberField.InfinitePlace Ideal
open scoped NumberField Real
variable {L : Type} [Field L] [NumberField L] {t : L} {B : Module.Basis (Fin 3) ℚ L}

lemma norm_two (ht : t^3 = 3) (h0 : B 0 = 1) (h1 : B 1 = t) (h2 : B 2 = t^2)
    {a : 𝓞 L} (ha : (a : L) = t) : absNorm (span {a-1}) = 2 := by
  have h := PureThree.norm ht h0 h1 h2 (-1) 1 0
  norm_num [add_comm,← sub_eq_add_neg] at h
  have he : Algebra.norm ℤ (a-1) = 2 := by
    suffices (Algebra.norm ℤ (a-1) : ℚ) = 2 by exact_mod_cast this
    rw [Algebra.coe_norm_int]
    change Algebra.norm ℚ (algebraMap (𝓞 L) L (a-1)) = _
    rw [map_sub,map_one]
    simpa [ha,sub_eq_add_neg,add_comm] using h
  rw [absNorm_span_singleton,he];rfl

lemma norm_three (ht : t^3 = 3) (h0 : B 0 = 1) (h1 : B 1 = t) (h2 : B 2 = t^2)
    {a : 𝓞 L} (ha : (a : L) = t) : absNorm (span {a}) = 3 := by
  have h := PureThree.norm ht h0 h1 h2 0 1 0
  have he : Algebra.norm ℤ a = 3 := by
    suffices (Algebra.norm ℤ a : ℚ) = 3 by exact_mod_cast this
    rw [Algebra.coe_norm_int,ha]
    simpa using h
  rw [absNorm_span_singleton,he];rfl

lemma norm_four (ht : t^3 = 3) (h0 : B 0 = 1) (h1 : B 1 = t) (h2 : B 2 = t^2)
    {a : 𝓞 L} (ha : (a : L) = t) : absNorm (span {a^2+a+1}) = 4 := by
  have h := PureThree.norm ht h0 h1 h2 1 1 1
  have he : Algebra.norm ℤ (a^2+a+1) = 4 := by
    suffices (Algebra.norm ℤ (a^2+a+1) : ℚ) = 4 by exact_mod_cast this
    rw [Algebra.coe_norm_int]
    change Algebra.norm ℚ (algebraMap (𝓞 L) L (a^2+a+1)) = _
    rw [map_add (algebraMap (𝓞 L) L),map_add (algebraMap (𝓞 L) L),map_pow (algebraMap (𝓞 L) L),map_one]
    norm_num [add_comm,add_left_comm,add_assoc] at h ⊢
    rw [← ha] at h
    simpa [add_comm,add_left_comm,add_assoc] using h
  rw [absNorm_span_singleton,he];rfl

lemma principal_by_norm {I : Ideal (𝓞 L)} {a : 𝓞 L} (ha : a ∈ I)
    (hne : absNorm I ≠ 0) (h : absNorm I = absNorm (span {a})) : I.IsPrincipal := by
  obtain ⟨J,hj⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem I).mpr ha)
  rw [hj,map_mul] at h
  have hj' : absNorm J = 1 :=
    (mul_left_cancel₀ hne (h.symm.trans (mul_one _).symm))
  rw [absNorm_eq_one_iff.mp hj', ← Ideal.one_eq_top,mul_one] at hj
  rw [← hj]
  infer_instance

lemma principal_by_prime {I : Ideal (𝓞 L)} (hi : I.IsPrime) {a : 𝓞 L}
    (ha : a ∈ I) (hp : Nat.Prime (absNorm (span {a}))) : I.IsPrincipal := by
  have hd := absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem I).mpr ha)
  rcases (Nat.dvd_prime hp).mp hd with he|he
  · exact (hi.ne_top (absNorm_eq_one_iff.mp he)).elim
  exact principal_by_norm ha (he.symm ▸ hp.ne_zero) he

lemma principal_four {I : Ideal (𝓞 L)} (hi : I.IsPrime) (h2 : (2 : 𝓞 L) ∈ I)
    {a : 𝓞 L} (ha : a^2+a+1 ∈ I) (hn : absNorm (span {a^2+a+1}) = 4) :
    I.IsPrincipal := by
  have hd := absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem I).mpr ha)
  rw [hn] at hd
  have hn' : absNorm I ≠ 1 := fun h => hi.ne_top (absNorm_eq_one_iff.mp h)
  have hn'' : absNorm I ≠ 2 := by
    intro he
    have hc : Nat.card (𝓞 L ⧸ I) = 2 := he
    obtain ⟨u,v,_,huv⟩ := Nat.card_eq_two_iff.mp hc
    have hm (x : 𝓞 L ⧸ I) : x = u ∨ x = v := by
      simpa using (show x ∈ ({u,v} : Set (𝓞 L ⧸ I)) by rw [huv];trivial)
    let g := Ideal.Quotient.mk I
    have hzero : g 2 = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr h2
    have hx : g (a^2+a+1) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ha
    have he' : g a = 0 ∨ g a = 1 := by
      have := hm (g a)
      have := hm 0
      have := hm 1
      grind [zero_ne_one]
    rw [map_ofNat] at hzero
    rw [map_add,map_add,map_one,map_pow] at hx
    rcases he' with hh|hh
    · simp [hh] at hx
    · rw [hh,one_pow,one_add_one_eq_two,hzero,zero_add] at hx
      exact one_ne_zero hx
  have hb := Nat.le_of_dvd (by decide : 0 < 4) hd
  have he : absNorm I = 4 := by interval_cases absNorm I <;> norm_num at *
  exact principal_by_norm ha (by omega) (he.trans hn.symm)

lemma small_bound (ht : t^3 = 3) (h0 : B 0 = 1) (h1 : B 1 = t) (h2 : B 2 = t^2) :
    ⌊(4 / π)^nrComplexPlaces L * (↑(Module.finrank ℚ L).factorial /
      (Module.finrank ℚ L : ℝ)^(Module.finrank ℚ L) * √|↑(discr L)|)⌋₊ < 5 := by
  obtain ⟨hd,hb,hn,hc,_⟩ := signature ht h0 h1 h2
  rw [hc,hd,pow_one,Nat.floor_lt (by positivity)]
  have hπ : 4 / π ≤ 4 / (3 : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) Real.pi_gt_three.le
  have hs : √|↑(discr L)| ≤ 16 := by
    rw [Real.sqrt_le_iff]
    have hb' : (-243 : ℝ) ≤ discr L := by exact_mod_cast hb
    have hn' : (discr L : ℝ) < 0 := by exact_mod_cast hn
    rw [abs_of_neg hn']
    constructor <;> linarith
  norm_num [Nat.factorial]
  have h1' := mul_le_mul hπ (mul_le_mul_of_nonneg_left hs (by norm_num : 0 ≤ (6/27:ℝ)))
    (by positivity) (by norm_num)
  linarith

lemma small_prime {a : 𝓞 L} (ha : (a : L) = t) (ht : t^3 = 3)
    (h0 : B 0 = 1) (h1 : B 1 = t) (h2 : B 2 = t^2)
    (p : ℕ) (hp : Nat.Prime p) (hb : p < 5) (I : Ideal (𝓞 L)) (hi : I.IsPrime)
    (hm : (p : 𝓞 L) ∈ I) : I.IsPrincipal := by
  have ha' : a^3 = 3 := by
    apply (IsFractionRing.injective (𝓞 L) L)
    rw [map_pow,map_ofNat]
    exact (congrArg (fun z : L => z^3) ha).trans ht
  have hp' : p = 2 ∨ p = 3 := by
    have h2p := hp.two_le
    have hne : p ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) hp
    omega
  rcases hp' with rfl|rfl
  · simp only [Nat.cast_ofNat] at hm
    have hh : (a-1)*(a^2+a+1) ∈ I := by
      rw [show (a-1)*(a^2+a+1) = 2 by linear_combination ha']
      exact hm
    rcases hi.mem_or_mem hh with he|he
    · exact principal_by_prime hi he (by rw [norm_two ht h0 h1 h2 ha];decide)
    · exact principal_four hi hm he (norm_four ht h0 h1 h2 ha)
  · have hh : a^3 ∈ I := by rw [ha'];simpa using hm
    exact principal_by_prime hi (hi.mem_of_pow_mem 3 hh) (by rw [norm_three ht h0 h1 h2 ha];decide)

/-- The cubic field of discriminant dividing −243 has class number one. -/
theorem pid (ht : t^3 = 3) (h0 : B 0 = 1) (h1 : B 1 = t) (h2 : B 2 = t^2) :
    IsPrincipalIdealRing (𝓞 L) := by
  apply _root_.RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_pow_le_of_mem_primesOver_of_mem_Icc
  intro p hp hp' I hI _
  obtain ⟨hi,hl⟩ := hI
  have hm : (p : ℤ) ∈ I.under ℤ := by
    rw [← Ideal.over_def I (Ideal.span {(p : ℤ)})]
    exact Ideal.mem_span_singleton_self _
  rw [Ideal.mem_under] at hm
  let a : 𝓞 L := ⟨t,integral ht⟩
  exact small_prime (a := a) rfl ht h0 h1 h2 p hp'
    (lt_of_le_of_lt (Finset.mem_Icc.mp hp).2 (small_bound ht h0 h1 h2)) I hi (by simpa using hm)

/-- The Mordell curve y² = x³ − 3 has no rational affine points. -/
theorem rational (x y : ℚ) : y^2 ≠ x^3 - 3 := by
  intro h
  obtain ⟨L,F,A,N,t,B,ht,h0,h1,h2⟩ := PureThree.cubic ℚ (by simp)
  have hA : A = DivisionRing.toRatAlgebra := Subsingleton.elim ..
  subst A
  have hd : OMA.S_mo_213033.AbsDiscrIsPowSeven ℚ := ⟨0,by simp⟩
  rcases MordellParity.alternatives hd ht h0 h1 h2 h with ⟨I,_,hi⟩|⟨u,z,a,nu,hu,he⟩
  · have := pid ht h0 h1 h2
    exact hi inferInstance
  · exact PureDyadic.units ht h0 h1 h2 u hu nu z a he

end PureClass

/-!
# Rational square classes in extensions unramified away from seven

Credit: @PythonProgrammer77, Codex (GPT-6), for MathOverflow 213033.

Every rational number becoming a square in K is either a square or
minus seven times a square. Strip pairs of prime factors and use the
valuation of the square of z + 1 at 2 to rule out −1 and 7.
-/

namespace SevenClasses
open OMA.S_mo_213033 MordellSeven WithZero
variable {K : Type} [Field K] [NumberField K]

lemma even_prime (hd : AbsDiscrIsPowSeven K)
    {n : ℤ} (hs : IsSquare (n : K)) {p : ℕ} (hp : p.Prime)
    (h7 : p ≠ 7) (hdv : p ∣ n.natAbs) : p^2 ∣ n.natAbs := by
  obtain ⟨v,hv,_,hu⟩ := exists_valuation K p hp
    (not_dvd_discr hd hp (fun h => ((Nat.dvd_prime (by decide : Nat.Prime 7)).mp h).elim
      hp.ne_one h7))
  have he : v (n : K) = v (n.natAbs : K) := by
    rcases Int.natAbs_eq n with hn|hn
    · simpa using congrArg (fun z : ℤ => v (z : K)) hn
    · simpa [v.map_neg] using congrArg (fun z : ℤ => v (z : K)) hn
  have ht := hs.map v
  rw [he] at ht
  obtain ⟨m,hm⟩ := hdv
  rw [hm,Nat.cast_mul,map_mul,hv] at ht
  rw [hm,sq]
  by_contra hn
  have hpm : ¬ p ∣ m := fun h => hn (mul_dvd_mul_left p h)
  rw [hu m hpm,mul_one,isSquare_iff_exists_sq] at ht
  obtain ⟨z,hz⟩ := ht
  exact no_sq_eq_exp_neg_one z hz.symm

lemma bad_sign (hd : AbsDiscrIsPowSeven K) {a : K}
    (ha : a = -1 ∨ a = 7) : ¬ IsSquare a := by
  obtain ⟨v,hv,_,hu⟩ := exists_valuation K 2 (by decide)
    (not_dvd_discr hd (q := 2) (by decide) (by decide))
  simp only [Nat.cast_ofNat] at hv
  have h7 : v 7 = 1 := by simpa using hu 7 (by decide)
  rintro ⟨z,hz⟩
  have hsq : v z ^ 2 = 1 := by
    rw [sq,← map_mul,← hz]
    rcases ha with h|h
    · rw [h,v.map_neg,map_one]
    · rwa [h]
  have h1 : v z = 1 := by
    rcases lt_trichotomy (v z) 1 with h|h|h
    · exact ((pow_lt_one₀ bot_le h (by decide : 2 ≠ 0)).ne hsq).elim
    · exact h
    · exact ((one_lt_pow₀ h (by decide : 2 ≠ 0)).ne hsq.symm).elim
  apply no_sq_eq_exp_neg_one (v (z+1))
  rw [← map_pow]
  rcases ha with rfl|rfl
  · rw [show (z+1)^2 = 2*z by linear_combination -hz,map_mul,hv,h1,mul_one]
  · have h4 : v 4 < v z := by
      rw [show (4 : K) = 2^2 by norm_num,map_pow,hv,h1,← exp_nsmul,← exp_zero,exp_lt_exp]
      norm_num
    rw [show (z+1)^2 = 2*(z+4) by linear_combination -hz,map_mul,
      v.map_add_eq_of_lt_left h4,h1,hv,mul_one]

lemma square_factor (hd : AbsDiscrIsPowSeven K)
    {n : ℤ} (hs : IsSquare (n : K)) (h : n.natAbs ≠ 1) (h7 : n.natAbs ≠ 7) :
    ∃ p : ℕ, p.Prime ∧ p^2 ∣ n.natAbs := by
  obtain ⟨p,hp,hp'⟩ := Nat.exists_prime_and_dvd h
  by_cases hp7 : p = 7
  · subst p
    obtain ⟨m,hm⟩ := hp'
    obtain ⟨q,hq,hq'⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
    refine ⟨q,hq,?_⟩
    by_cases hq7 : q = 7
    · subst q
      rw [hm,sq]
      exact mul_dvd_mul_left _ hq'
    exact even_prime hd hs hq hq7 (hm.symm ▸ dvd_mul_of_dvd_right hq' 7)
  exact ⟨p,hp,even_prime hd hs hp hp7 hp'⟩

theorem integral_class (hd : AbsDiscrIsPowSeven K)
    {n : ℤ} (hs : IsSquare (n : K)) :
    ∃ m : ℤ, n = m^2 ∨ n = -7*m^2 := by
  generalize he : n.natAbs = N
  induction N using Nat.strong_induction_on generalizing n with
  | h N ih =>
    by_cases hn : n = 0
    · exact ⟨0, .inl (by simp [hn])⟩
    by_cases h1 : n.natAbs = 1
    · rcases Int.natAbs_eq_iff.mp h1 with e|e
      · exact ⟨1,.inl (by simpa using e)⟩
      · exact (bad_sign hd (.inl (by simp [e])) hs).elim
    by_cases h7 : n.natAbs = 7
    · rcases Int.natAbs_eq_iff.mp h7 with e|e
      · exact (bad_sign hd (.inr (by simp [e])) hs).elim
      · exact ⟨1,.inr (by simpa using e)⟩
    obtain ⟨p,hp,hp'⟩ := square_factor hd hs h1 h7
    have hdv : (p : ℤ)^2 ∣ n := Int.natAbs_dvd_natAbs.mp (by simpa using hp')
    obtain ⟨k,rfl⟩ := hdv
    have hk : k ≠ 0 := by rintro rfl; simp at hn
    have hlt : k.natAbs < N := by
      rw [← he,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
      exact lt_mul_of_one_lt_left (Int.natAbs_pos.mpr hk) (one_lt_pow₀ hp.one_lt (by decide))
    have hs' : IsSquare (k : K) := by
      push_cast at hs
      have hpK : (p : K) ≠ 0 := by exact_mod_cast hp.ne_zero
      simpa [hpK] using hs.div (IsSquare.sq (p : K))
    obtain ⟨m,hm|hm⟩ := ih _ hlt hs' rfl
    · exact ⟨p*m,.inl (by rw [hm];ring)⟩
    · exact ⟨p*m,.inr (by rw [hm];ring)⟩

/-- A rational number becomes a square only in the trivial class or the
class of −7. This includes arbitrary nonnormal fields. -/
theorem rational_class (hd : AbsDiscrIsPowSeven K)
    {q : ℚ} (hs : IsSquare (q : K)) :
    ∃ m : ℚ, q = m^2 ∨ q = -7*m^2 := by
  have hn : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have he : ((q.num * q.den : ℤ) : ℚ) = q * (q.den : ℚ)^2 := by
    push_cast
    rw [← Rat.den_mul_eq_num];ring
  have hh : IsSquare ((q.num * q.den : ℤ) : K) := by
    have he' := congrArg (fun x : ℚ => (x : K)) he
    simp only [Rat.cast_intCast,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast] at he'
    rw [he']
    exact hs.mul (IsSquare.sq _)
  obtain ⟨m,hm|hm⟩ := integral_class hd hh
  · refine ⟨m/(q.den : ℚ), .inl ?_⟩
    rw [div_pow,eq_div_iff (pow_ne_zero _ hn),← he,hm,Int.cast_pow]
  · refine ⟨m/(q.den : ℚ), .inr ?_⟩
    rw [div_pow,← mul_div_assoc,eq_div_iff (pow_ne_zero _ hn),← he,hm]
    push_cast
    rfl

end SevenClasses

/-!
# The quadratic twist and exclusion of every rational first coordinate

Credit: @PythonProgrammer77, Codex (GPT-6), for MathOverflow 213033.

Use the scaled twist Y² = X³ + 1029. Its rational points have first
coordinate with numerator coprime to 21, using the noncubic residue at 7.
Test X + 7t for squareness as in the rational case. The unit obstruction
survives because seven is minus one modulo four. Applying the dyadic
descent to this twist rules out all points with rational first coordinate
on the original curve over any of the fields in question.
-/

namespace TwistSeven
open OMA.S_mo_213033 MordellSeven PureThree MordellParity PureClass NumberField WithZero
open scoped NumberField
variable {L : Type} [Field L] [NumberField L] {t : L} {B : Module.Basis (Fin 3) ℚ L}

lemma prime_times {p a : ℤ} (hp : Prime p) (hs : IsSquare (p*a)) : p ∣ a := by
  obtain ⟨b,hb⟩ := hs
  have hd : p ∣ b*b := ⟨a,hb.symm⟩
  obtain ⟨c,rfl⟩ := hp.dvd_of_dvd_pow (n := 2) (by rwa [sq])
  exact ⟨c^2,mul_left_cancel₀ hp.ne_zero (hb.trans (by ring))⟩

lemma no_common {p a b : ℤ} (hp : Prime p) (hc : IsCoprime a b)
    (ha : p ∣ a) : ¬ p ∣ b := by
  intro hb
  obtain ⟨u,v,h⟩ := hc
  apply hp.not_isUnit
  exact isUnit_of_dvd_one (h ▸ dvd_add (dvd_mul_of_dvd_right ha u) (dvd_mul_of_dvd_right hb v))

lemma numerator {a b : ℤ} (hc : IsCoprime a b)
    (hs : IsSquare (a^3*b + 1029*b^4)) : ¬ 3 ∣ a ∧ ¬ 7 ∣ a := by
  constructor
  · intro ha
    have hb := no_common Int.prime_three hc ha
    obtain ⟨c,rfl⟩ := ha
    have he : 3 ∣ 9*c^3*b + 343*b^4 := by
      apply prime_times Int.prime_three
      rwa [show 3*(9*c^3*b + 343*b^4) = (3*c)^3*b + 1029*b^4 by ring]
    have hh : 3 ∣ 343*b^4 :=
      (dvd_add_right (by exact ⟨3*c^3*b,by ring⟩ : (3 : ℤ) ∣ 9*c^3*b)).mp he
    exact hb (Int.prime_three.dvd_of_dvd_pow
      ((Int.prime_three.dvd_mul.mp hh).resolve_left (by decide)))
  · intro ha
    have hp : Prime (7 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    have hb := no_common hp hc ha
    obtain ⟨c,rfl⟩ := ha
    have he : IsSquare (7^2*(7*(b*(c^3 + 3*b^3)))) := by
      rwa [show (7:ℤ)^2*(7*(b*(c^3 + 3*b^3))) = (7*c)^3*b + 1029*b^4 by ring]
    have hh : 7 ∣ b*(c^3 + 3*b^3) := by
      apply prime_times hp
      rw [← Rat.isSquare_intCast_iff] at he ⊢
      push_cast at he ⊢
      have hr := he.div (IsSquare.sq (7 : ℚ))
      norm_num at hr
      simpa using hr
    have h7 := (hp.dvd_mul.mp hh).resolve_left hb
    have hm : ∀ u v : ZMod 7, u^3 + 3*v^3 = 0 → v = 0 := by decide
    apply hb
    have hcast := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mpr (by simpa using h7 :
      ((7 : ℕ) : ℤ) ∣ c^3 + 3*b^3)
    push_cast at hcast
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd b 7).mp (hm _ _ hcast)

lemma clear_rat {x y : ℚ} (he : y^2 = x^3 + 1029) :
    ¬ (3 : ℤ) ∣ x.num ∧ ¬ (7 : ℤ) ∣ x.num := by
  have hc : IsCoprime x.num (x.den : ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (by simpa using x.reduced)
  apply numerator hc
  rw [← Rat.isSquare_intCast_iff,isSquare_iff_exists_sq]
  refine ⟨y*x.den^2, ?_⟩
  push_cast
  rw [mul_pow,he,← Rat.den_mul_eq_num]
  ring

lemma v_le (v : Valuation L (WithZero (Multiplicative ℤ))) (a : ℤ) : v (a : L) ≤ 1 := by
  have he (n : ℕ) : v (n : L) ≤ 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ]
      exact v.map_add_le ih (map_one v).le
  rcases Int.natAbs_eq a with h|h
  · conv_lhs => rw [h]
    simpa using he a.natAbs
  · have hh := he a.natAbs
    conv_lhs => rw [h]
    simpa [v.map_neg] using hh

lemma num_dvd (v : Valuation L (WithZero (Multiplicative ℤ))) {p : ℤ} (hp : Prime p)
    (hv : v (p : L) < 1) {x : ℚ} (hx : v (x : L) < 1) : p ∣ x.num := by
  have hn : v (x.num : L) < 1 := by
    have he := congrArg (fun q : ℚ => (q : L)) (Rat.den_mul_eq_num x)
    simp only [Rat.cast_mul,Rat.cast_intCast,Rat.cast_natCast] at he
    rw [← he,map_mul]
    have hle : v (x.den : L) ≤ 1 := by simpa using v_le v (x.den : ℤ)
    simpa using (mul_le_mul_left hle (v (x : L))).trans_lt (show 1*v (x : L) < 1 by simpa)
  by_contra h
  obtain ⟨a,b,hab⟩ := (hp.coprime_iff_not_dvd.mpr h)
  have he : (a : L)*p + (b : L)*x.num = 1 := by exact_mod_cast hab
  have hlt : v ((a : L)*p + (b : L)*x.num) < 1 := by
    apply v.map_add_lt
    · rw [map_mul]
      simpa using (mul_le_mul_left (v_le v a) _).trans_lt (show 1*v (p : L) < 1 by simpa)
    · rw [map_mul]
      simpa using (mul_le_mul_left (v_le v b) _).trans_lt (show 1*v (x.num : L) < 1 by simpa)
  simp [he] at hlt

omit [NumberField L] in
/-- The cubic factor complementary to x − t is a unit at its zeros away from 3.
At a pole the exponent of x is even. -/
theorem general_square (v : Valuation L (WithZero (Multiplicative ℤ)))
    {t x y D : L} (ht : t^3 = D) (h : y^2 = x^3 - D)
    (hp3 : v D = 1 → v 3 = 1) (h3 : v D ≤ 1) (hx : v D < 1 → 1 ≤ v x) :
    IsSquare (v (x - t)) := by
  have hvt : v t ^ 3 = v D := by rw [← map_pow,ht]
  by_cases hp : v t < v x
  · have hne : v x ≠ 0 := ne_of_gt (bot_le.trans_lt hp)
    have he : v D < v (x^3) := by
      rw [← hvt,map_pow]
      exact pow_lt_pow_left₀ hp bot_le (by decide)
    have hy : v y ^ 2 = v x ^ 3 := by
      rw [← map_pow,h,v.map_sub_eq_of_lt_left he,map_pow]
    rw [v.map_sub_eq_of_lt_left hp, isSquare_iff_exists_sq]
    refine ⟨v y / v x, ?_⟩
    rw [div_pow,hy,pow_succ, mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ hne)]
  have ht1 : v t ≤ 1 := by
    by_contra! he
    exact (not_lt.mpr h3) (hvt ▸ one_lt_pow₀ he (by decide : 3 ≠ 0))
  have ht' : v t = 1 := by
    by_contra hn
    have hl := ht1.lt_of_ne hn
    have hl' : v D < 1 := by rw [← hvt]; exact pow_lt_one₀ bot_le hl (by decide)
    exact hp (hl.trans_le (hx hl'))
  have h3' : v 3 = 1 := hp3 (by rw [← hvt,ht',one_pow])
  have hx' := (le_of_not_gt hp).trans ht1
  have hd := v.map_sub_le hx' ht1
  rcases hd.eq_or_lt with he | he
  · rw [he]; exact IsSquare.one
  have hb : v (x+t+t) ≤ 1 := v.map_add_le (v.map_add_le hx' ht1) ht1
  have hprod : v ((x-t)*(x+t+t)) < 1 := by
    rw [map_mul]
    simpa using (mul_le_mul_right hb (v (x-t))).trans_lt (show v (x-t) * 1 < 1 by simpa using he)
  have ht3 : v (3*t^2) = 1 := by rw [map_mul,map_pow,h3',ht',one_pow,mul_one]
  have hc : v ((x-t)*(x+t+t)+3*t^2) = 1 :=
    (v.map_add_eq_of_lt_right (hprod.trans_eq ht3.symm)).trans ht3
  have hi : (x-t)*((x-t)*(x+t+t)+3*t^2) = y^2 := by
    rw [h];linear_combination -ht
  have hj := congrArg v hi
  rw [map_mul,hc,mul_one,map_pow] at hj
  exact (isSquare_iff_exists_sq _).mpr ⟨v y,hj⟩

theorem twist_square (ht : t^3 = 3) {x y : ℚ} (he : y^2 = x^3 + 1029)
    (v : Valuation L (WithZero (Multiplicative ℤ))) :
    IsSquare (v (algebraMap ℚ L x + 7*t)) := by
  have h3 : v 3 ≤ 1 := by simpa using v_le v 3
  have h7 : v 7 ≤ 1 := by simpa using v_le v 7
  have hD : v (-1029) = (v 7)^3 * v 3 := by
    rw [show (-1029 : L) = -(7^3*3) by norm_num,v.map_neg,map_mul,map_pow]
  have hp : v (-1029) ≤ v 3 := by
    rw [hD]
    simpa using mul_le_mul_left (pow_le_one₀ (n := 3) bot_le h7) (v 3)
  have hy : (y : L)^2 = (algebraMap ℚ L x)^3 - (-1029) := by
    simpa [sub_eq_add_neg] using congrArg (fun z : ℚ => (z : L)) he
  rw [show algebraMap ℚ L x + 7*t = algebraMap ℚ L x - (-7*t) by ring]
  apply general_square v (by linear_combination -343*ht) hy
    (fun h => le_antisymm h3 (h ▸ hp)) (hp.trans h3)
  intro h
  by_contra! hx
  obtain ⟨h₃,h₇⟩ := clear_rat he
  have h3' : v 3 = 1 := h3.eq_or_lt.resolve_right fun hlt =>
    h₃ (num_dvd v Int.prime_three (by simpa using hlt) (x := x) hx)
  have h7' : v 7 = 1 := h7.eq_or_lt.resolve_right fun hlt =>
    h₇ (num_dvd v (Int.prime_iff_natAbs_prime.mpr (by decide)) (by simpa using hlt)
      (x := x) hx)
  simp [hD,h3',h7'] at h

open PureDyadic

theorem integral_zero {a b c m : ℤ}
    (h : a^2 + 6*b*c = 2*(b^2 + 2*a*c))
    (g : 3*(b^2 + 2*a*c) - 2*(2*a*b + 3*c^2) = 7*m^2) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ m = 0 := by
  generalize hn : a.natAbs + b.natAbs + c.natAbs + m.natAbs = n
  induction n using Nat.strong_induction_on generalizing a b c m with
  | h n ih =>
    by_cases hn' : n = 0
    · omega
    obtain ⟨ha,hb,hc,hm⟩ := mod_four a b c m
      (by simpa using congrArg (Int.castRingHom (ZMod 4)) h)
      (by simpa [show (7 : ZMod 4) = -1 by decide] using congrArg (Int.castRingHom (ZMod 4)) g)
    obtain ⟨a,rfl⟩ := even_of_mod ha
    obtain ⟨b,rfl⟩ := even_of_mod hb
    obtain ⟨c,rfl⟩ := even_of_mod hc
    obtain ⟨m,rfl⟩ := even_of_mod hm
    have h' : a^2 + 6*b*c = 2*(b^2 + 2*a*c) := by linarith only [h]
    have g' : 3*(b^2 + 2*a*c) - 2*(2*a*b + 3*c^2) = 7*m^2 := by linarith only [g]
    have he := ih (a.natAbs + b.natAbs + c.natAbs + m.natAbs) (by omega) h' g' rfl
    omega

theorem rational_zero {a b c m : ℚ}
    (h : a^2 + 6*b*c = 2*(b^2 + 2*a*c))
    (g : 3*(b^2 + 2*a*c) - 2*(2*a*b + 3*c^2) = 7*m^2) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ m = 0 := by
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    ![a,b,c,m]
  obtain ⟨A,hA⟩ := hd 0
  obtain ⟨B,hB⟩ := hd 1
  obtain ⟨C,hC⟩ := hd 2
  obtain ⟨M,hM⟩ := hd 3
  simp [Algebra.smul_def] at hA hB hC hM
  let D : ℚ := (d.val : ℚ)
  have hD : D ≠ 0 := by unfold D;exact_mod_cast nonZeroDivisors.ne_zero d.prop
  have hh : A^2 + 6*B*C = 2*(B^2 + 2*A*C) := by
    suffices (A : ℚ)^2 + 6*B*C = 2*((B : ℚ)^2 + 2*A*C) by exact_mod_cast this
    rw [hA,hB,hC]
    linear_combination D^2*h
  have gg : 3*(B^2 + 2*A*C) - 2*(2*A*B + 3*C^2) = 7*M^2 := by
    suffices 3*((B : ℚ)^2 + 2*A*C) - 2*(2*(A : ℚ)*B + 3*C^2) = 7*(M : ℚ)^2 by
      exact_mod_cast this
    rw [hA,hB,hC,hM]
    linear_combination D^2*g
  obtain ⟨rfl,rfl,rfl,rfl⟩ := integral_zero hh gg
  have hz : (d.val : ℚ) ≠ 0 := hD
  simp [eq_comm,hz] at hA hB hC hM
  exact ⟨hA,hB,hC,hM⟩

theorem line (ht : t^3 = 3) (h0 : B 0 = 1) (h1 : B 1 = t) (h2 : B 2 = t^2)
    {z : L} {x m : ℚ} (he : (t^2-2)*z^2 = algebraMap ℚ L x + algebraMap ℚ L (7*m^2)*t) :
    z = 0 ∧ m = 0 := by
  obtain ⟨a,b,c,rfl⟩ := coordinates h0 h1 h2 z
  rw [square_expansion ht,expansion ht] at he
  have H := coefficients h0 h1 h2 (he.trans
    (show _ = algebraMap ℚ L x + algebraMap ℚ L (7*m^2)*t + algebraMap ℚ L 0*t^2 by
      simp))
  obtain ⟨rfl,rfl,rfl,rfl⟩ := rational_zero (sub_eq_zero.mp H.2.2) H.2.1
  simp

open PureDyadic

theorem twist_units (ht : t^3 = 3) (h0 : B 0 = 1) (h1 : B 1 = t) (h2 : B 2 = t^2)
    (u : (𝓞 L)ˣ) (hu : IsSquare (Algebra.norm ℚ (u.val : L)))
    (nu : ¬ IsSquare (u.val : L)) (z : L) (x : ℚ) :
    algebraMap ℚ L x + 7*t ≠ (u.val : L)*z^2 := by
  obtain ⟨hd,_,_,_,hr⟩ := signature ht h0 h1 h2
  obtain ⟨v,hv⟩ := special_unit ht
  have hs := nonsquare ht h0 h1 h2
  have nf : t^2 - 2 ≠ 0 := fun h => hs (by rw [h]; exact IsSquare.zero)
  have h := unique_class hd hr u v hu
    (by rw [hv,special_norm ht h0 h1 h2];exact IsSquare.one) nu (by rwa [hv])
  rw [hv,isSquare_iff_exists_sq] at h
  obtain ⟨a,ha⟩ := h
  intro he
  have hw : (t^2-2)*(a*z/(t^2-2))^2 =
      algebraMap ℚ L x + algebraMap ℚ L (7*(1 : ℚ)^2)*t := by
    rw [one_pow,mul_one,map_ofNat,he,div_pow,mul_pow,← ha]
    field_simp
  exact one_ne_zero (TwistSeven.line ht h0 h1 h2 hw).2

theorem square (ht : t^3 = 3) (h0 : B 0 = 1) (h1 : B 1 = t) (h2 : B 2 = t^2)
    {x y : ℚ} (he : y^2 = x^3 + 1029) :
    IsSquare (algebraMap ℚ L x + 7*t) := by
  have := pid ht h0 h1 h2
  obtain ⟨u,z,hz⟩ := unit_class (fun _ _ => inferInstance)
    (fun v => twist_square ht he (v.valuation L))
  by_cases hn : z = 0
  · rw [hz,hn];simp
  have hu : IsSquare (Algebra.norm ℚ (u.val : L)) := by
    have hh : Algebra.norm ℚ (algebraMap ℚ L x + 7*t) = y^2 := by
      rw [he]
      have hh := PureThree.norm ht h0 h1 h2 x 7 0
      norm_num [map_ofNat] at hh
      exact hh
    rw [hz,map_mul,map_pow] at hh
    have h0z : Algebra.norm ℚ z ≠ 0 := Algebra.norm_ne_zero_iff.mpr hn
    rw [eq_div_iff (pow_ne_zero _ h0z) |>.mpr hh]
    exact (IsSquare.sq y).div (IsSquare.sq _)
  have hs : IsSquare (u.val : L) := by
    by_contra h
    exact twist_units ht h0 h1 h2 u hu h z x hz
  rw [hz]
  exact hs.mul (IsSquare.sq z)

/-- Recover the three elementary symmetric identities for a square root
of x + 7θ for the twist in the algebra with θ³ = 3. -/
lemma symmetric {x a b c : ℚ}
    (h : a^2 + 6*b*c = x) (g : 2*a*b + 3*c^2 = 7) (j : b^2 + 2*a*c = 0) :
    ∃ s t w : ℚ, s^2 = 3*x + 2*t ∧ t^2 = 3*x^2 + 2*s*w ∧ w^2 = x^3 + 1029 := by
  let A := a^2 + 6*b*c
  let B := 2*a*b + 3*c^2
  let C := b^2 + 2*a*c
  let w := a^3 + 3*b^3 + 9*c^3 - 9*a*b*c
  have hA : A = x := h
  have hB : B = 7 := g
  have hC : C = 0 := j
  refine ⟨3*a,3*a^2 - 9*b*c,w,?_,?_,?_⟩
  · rw [← h]
    ring
  · have he : (3*a^2 - 9*b*c)^2 = 3*A^2 - 9*B*C + 2*(3*a)*w := by
      unfold A B C w
      ring
    rw [he, hC, hA]
    ring
  · have he : w^2 = A^3 + 3*B^3 + 9*C^3 - 9*A*B*C := by
      unfold A B C w
      ring
    rw [he, hA, hB, hC]
    ring

/-- Produce a half in coordinates, with the doubling identity cleared of denominators. -/
theorem halve {x a b c : ℚ}
    (h : a^2 + 6*b*c = x) (g : 2*a*b + 3*c^2 = 7) (j : b^2 + 2*a*c = 0) :
    ∃ u v : ℚ, v^2 = u^3 + 1029 ∧ u*(u^3-8232) = 4*x*(u^3 + 1029) := by
  obtain ⟨s,t,w,hs,ht,hw⟩ := TwistSeven.symmetric h g j
  have hv : (s*t-w)^2 = (x+t)^3 + 1029 := by
    linear_combination t^2*hs + t*ht + hw
  have hm : 2*s*(s*t-w) = 3*(x+t)^2 := by
    linear_combination 2*t*hs + ht
  refine ⟨x+t,s*t-w,hv,?_⟩
  linear_combination 4*(s*t-w)^2*hs + 4*(3*x+2*t)*hv -
    (2*s*(s*t-w)+3*(x+t)^2)*hm

/-- Doubling strictly increases the absolute value of the additive 2-adic
valuation of x. The statement includes the case of a 2-adic unit. -/
theorem grow (v : Valuation ℚ (WithZero (Multiplicative ℤ)))
    (h2 : v 2 = exp (-1 : ℤ)) (h3 : v (-1029) = 1)
    {x u : ℚ} (hx : x ≠ 0) (hu : u ≠ 0)
    (h : u*(u^3+(-8232)) = 4*x*(u^3-(-1029))) :
    (log (v u)).natAbs < (log (v x)).natAbs := by
  have nu := (Valuation.ne_zero_iff v).mpr hu
  have nx := (Valuation.ne_zero_iff v).mpr hx
  have h4 : v 4 = exp (-2 : ℤ) := by
    rw [show (4 : ℚ) = 2^2 by norm_num, map_pow, h2, ← exp_nsmul]
    norm_num
  have h24 : v (-8232) = exp (-3 : ℤ) := by
    rw [show (-8232 : ℚ) = 2^3*(-1029) by norm_num, map_mul, map_pow, h2, h3, mul_one,
      ← exp_nsmul]
    norm_num
  have he := congrArg v h
  rw [map_mul, map_mul, map_mul, h4] at he
  have hpow : v (u^3) = exp (3 * log (v u)) := by
    rw [map_pow, ← exp_log nu, log_exp, ← exp_nsmul, nsmul_eq_mul]; norm_num
  by_cases hn : log (v u) < 0
  · have ha : v (u^3+(-8232)) ≤ exp (-3 : ℤ) :=
      v.map_add_le (by rw [hpow, exp_le_exp]; omega) h24.le
    have hb : v (u^3-(-1029)) = 1 :=
      (v.map_sub_eq_of_lt_right (by rw [hpow, h3, ← exp_zero, exp_lt_exp]; omega)).trans h3
    have hi : exp (-2 : ℤ) * v x ≤ v u * exp (-3 : ℤ) := by
      rw [hb, mul_one] at he
      rw [← he]
      exact mul_le_mul_right ha _
    rw [← exp_log nx, ← exp_log nu, ← exp_add, ← exp_add, exp_le_exp] at hi
    omega
  · have hlt : v (-8232) < v (u^3) := by rw [h24, hpow, exp_lt_exp]; omega
    have hb : v (u^3-(-1029)) ≤ v (u^3) :=
      v.map_sub_le le_rfl (by rw [h3, hpow, ← exp_zero, exp_le_exp]; omega)
    have hi : v u * v (u^3) ≤ exp (-2 : ℤ) * v x * v (u^3) := by
      rw [v.map_add_eq_of_lt_left hlt] at he
      rw [he]
      exact mul_le_mul_right hb _
    rw [hpow, ← exp_log nx, ← exp_log nu, log_exp, ← exp_add, ← exp_add, ← exp_add,
      exp_le_exp] at hi
    omega

theorem twist (x y : ℚ) : y^2 ≠ x^3 + 1029 := by
  intro h
  obtain ⟨L,F,A,N,t,B,ht,h0,h1,h2⟩ := PureThree.cubic ℚ (by simp)
  have hA : A = DivisionRing.toRatAlgebra := Subsingleton.elim ..
  subst A
  obtain ⟨v,hv,_,hu⟩ := exists_valuation ℚ 2 (by decide) (by simp)
  simp only [Nat.cast_ofNat] at hv
  have hv' : v (-1029) = 1 := by rw [v.map_neg];simpa using hu 1029 (by decide)
  have nz : ∀ {a b : ℚ}, b^2 = a^3 + 1029 → a ≠ 0 := by
    rintro a b he rfl
    have := (clear_rat he).1
    simp at this
  generalize hm : (log (v x)).natAbs = n
  induction n using Nat.strong_induction_on generalizing x y with
  | h n ih =>
    obtain ⟨z,hz⟩ := (isSquare_iff_exists_sq _).mp (square ht h0 h1 h2 h)
    obtain ⟨a,b,c,rfl⟩ := coordinates h0 h1 h2 z
    rw [square_expansion ht] at hz
    obtain ⟨ha,hb,hc⟩ := coefficients h0 h1 h2 (hz.symm.trans
      (show _ = algebraMap ℚ L x + algebraMap ℚ L 7*t + algebraMap ℚ L 0*t^2 by
        simp [map_ofNat]))
    obtain ⟨u,w,hw,hd⟩ := TwistSeven.halve ha hb hc
    have hi := TwistSeven.grow v hv hv' (nz h) (nz hw) (by simpa [sub_eq_add_neg] using hd)
    exact ih _ (hi.trans_eq hm) u w hw rfl

/-- A point with rational first coordinate is impossible, even when
the second coordinate is not rational. -/
theorem no_rational_x {K : Type} [Field K] [NumberField K] (hd : AbsDiscrIsPowSeven K)
    (x : ℚ) (y : K) : y^2 ≠ (x : K)^3 - 3 := by
  intro h
  have hs : IsSquare ((x^3-3 : ℚ) : K) := by
    push_cast
    rw [← h]
    exact IsSquare.sq _
  obtain ⟨m,hm|hm⟩ := SevenClasses.rational_class hd hs
  · exact PureClass.rational x m hm.symm
  · apply twist (-7*x) (49*m)
    linear_combination 343*hm

end TwistSeven

theorem OMA.solution : OMA.R_mo_213033_R2.H2 := by
  exact TwistSeven.twist
