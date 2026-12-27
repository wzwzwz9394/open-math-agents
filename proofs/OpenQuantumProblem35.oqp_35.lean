import FormalConjectures.OpenQuantumProblems.«35»

/-!
# Absolutely maximally entangled states by coefficient signs

Here is a classification by a finite arithmetic test on n,d ≥ 2.
It includes a simple infinite positive family. If n ≤ q+1 for
**every maximal prime-power factor q of d**, return yes immediately.
This follows by extended Reed–Solomon evaluation and direct products.
The last section proves this shortcut, including the conversion to
states using arbitrary balanced cuts.

Otherwise use the following test. Form the quartic integer polynomial
P = energy n d on r = 2dⁿ real coordinates. It is the sum of the
squared normalization defect and the squared absolute entries of
D times each balanced Gram matrix minus the identity, D = d^⌊n/2⌋.
Set Q(Y) = P(2Y−1), and write aᵤ for the integer coefficient of Yᵘ.
For N = deg Q + H ∑ᵤ |aᵤ| ∑ᵢ uᵢ² + 1 compute the numbers

    ∑ᵤ aᵤ ∏ᵢ binom(vᵢ,uᵢ)/binom(N,uᵢ),   v ∈ {0,...,N}ʳ.

Return yes iff **at least one is nonpositive**. These are the exact
tensor Bernstein coefficients at degree N in each variable.

To obtain H choose an odd exponent e exceeding the degrees of P and
all its partials as in power. Index a matrix by all monomials u through
degree (r+1)e. Its rows are the coefficients of u(Y−P) if all exponents
of u are below e, and of Tu+(u/Xᵢᵉ)∂ᵢP otherwise, for the first index
with exponent at least e. Take the lowest nonzero coefficient in T of
its determinant. H is 2 plus the sum of the absolute integer coefficients
of that polynomial in Y. This critical-value separation argument is
reused from our proof on OpenQuantumProblem13.mutuallyUnbiasedBases.

The determinant is nonzero by specializing T = Y. At stationary points of
P+s∑Xᵢ^(e+1), setting T = (e+1)s and Y = P annihilates the determinant.
Passing to zero perturbation gives the critical-value gap 1/H. On the
other hand the absolute discrepancy of each coefficient from Q(v/N)
is at most (∑ᵤ |aᵤ| ∑ᵢ uᵢ²)/N. Thus a nonpositive coefficient forces
a zero of P. Conversely a zero gives a convex average of the coefficients
equal to zero, ruling out strict positivity throughout.

This is a uniform symbolic decision rule. The determinant and the
(N+1)ʳ rational coefficients can be prohibitively large. Lean's polynomial
library is noncomputable. There is no claim of a simple list of parameters
or of a new numerical decision for any of the sporadic benchmark pairs.
-/

noncomputable section
namespace AMECert
open Polynomial Finset Filter Topology

def height (P : ℤ[X]) : ℕ := ∑ i ∈ P.support, (P.coeff i).natAbs

def strip {R : Type} [CommRing R] (P : R[X]) (f : R →+* ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ P.support, f (P.coeff i) * x ^ (i - P.natTrailingDegree)

lemma strip_zero {R : Type} [CommRing R] {P : R[X]} (hP : P ≠ 0) (f : R →+* ℝ) :
    strip P f 0 = f P.trailingCoeff := by
  unfold strip
  rw [sum_eq_single_of_mem P.natTrailingDegree (natTrailingDegree_mem_support_of_nonzero hP)]
  · simp [trailingCoeff]
  · intro i hi hne
    have h := natTrailingDegree_le_of_mem_supp i hi
    rw [zero_pow (by omega : i - P.natTrailingDegree ≠ 0), mul_zero]

lemma strip_root {R : Type} [CommRing R] {P : R[X]} {f : R →+* ℝ} {x : ℝ}
    (hx : x ≠ 0) (he : P.eval₂ f x = 0) : strip P f x = 0 := by
  apply mul_left_cancel₀ (pow_ne_zero P.natTrailingDegree hx)
  rw [mul_zero, ← he, eval₂_eq_sum, sum_def, strip, mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le (natTrailingDegree_le_of_mem_supp i hi)]

lemma natAbs_real (z : ℤ) : (z.natAbs : ℝ) = |(z : ℝ)| := by
  simp

lemma height_bound {P : ℤ[X]} (hP : P ≠ 0) {x : ℝ}
    (hx : 0 < x) (hu : x ≤ 1) (he : P.eval₂ (Int.castRingHom ℝ) x = 0) :
    1 ≤ (height P : ℝ) * x := by
  let t := P.natTrailingDegree
  let f (i : ℕ) := (P.coeff i : ℝ) * x ^ (i - t)
  have ht : t ∈ P.support := natTrailingDegree_mem_support_of_nonzero hP
  have hsum : ∑ i ∈ P.support, f i = 0 := strip_root hx.ne' he
  have hmain : 1 ≤ |f t| := by
    simp only [f, Nat.sub_self, pow_zero, mul_one]
    exact_mod_cast Int.one_le_abs (mem_support_iff.mp ht)
  have htail : ∑ i ∈ P.support.erase t, f i = -f t :=
    eq_neg_of_add_eq_zero_left (by rw [sum_erase_add _ _ ht, hsum])
  calc
    1 ≤ |f t| := hmain
    _ = |∑ i ∈ P.support.erase t, f i| := by rw [htail, abs_neg]
    _ ≤ ∑ i ∈ P.support.erase t, |f i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ P.support.erase t, ((P.coeff i).natAbs : ℝ) * x := by
      apply sum_le_sum
      intro i hi
      obtain ⟨hne, hi⟩ := mem_erase.mp hi
      have h : t ≤ i := natTrailingDegree_le_of_mem_supp _ hi
      rw [natAbs_real, show |f i| = _ from abs_mul _ _, abs_of_nonneg (by positivity : 0 ≤ x^(i-t))]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      simpa using pow_le_pow_of_le_one hx.le hu (show 1 ≤ i-t by omega)
    _ ≤ ∑ i ∈ P.support, ((P.coeff i).natAbs : ℝ) * x :=
      sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (by intros; positivity)
    _ = _ := by rw [← sum_mul, height, Nat.cast_sum]

def specialize (x : ℝ) : ℤ[X] →+* ℝ := eval₂RingHom (Int.castRingHom ℝ) x

def evaluate (t x : ℝ) : ℤ[X][X] →+* ℝ := eval₂RingHom (specialize x) t

lemma continuous_specialize (P : ℤ[X]) : Continuous fun x => specialize x P := by
  change Continuous fun x => P.eval₂ (Int.castRingHom ℝ) x
  simp only [eval₂_eq_sum, sum_def]
  fun_prop

lemma limiting_root {α : Type} {l : Filter α} [l.NeBot] {P : ℤ[X][X]} (hP : P ≠ 0)
    {y t : α → ℝ} {x : ℝ} (hy : Tendsto y l (𝓝 x)) (ht : Tendsto t l (𝓝 0))
    (h : ∀ᶠ a in l, t a ≠ 0 ∧ evaluate (t a) (y a) P = 0) :
    specialize x P.trailingCoeff = 0 := by
  have hc : Tendsto (fun a => strip P (specialize (y a)) (t a)) l
      (𝓝 (strip P (specialize x) 0)) := by
    apply tendsto_finsetSum
    intro i _
    exact ((continuous_specialize (P.coeff i)).continuousAt.tendsto.comp hy).mul (ht.pow _)
  rw [strip_zero hP] at hc
  apply tendsto_nhds_unique hc
  apply tendsto_const_nhds.congr'
  filter_upwards [h] with a ha
  exact (strip_root ha.1 (f := specialize (y a)) (P := P) ha.2).symm

end AMECert
end

/- A square Macaulay matrix for the perturbed gradient equations. -/

noncomputable section
namespace AMECert
open MvPolynomial Finset Matrix

variable {σ : Type} [Fintype σ] [LinearOrder σ]
abbrev Poly (σ : Type) := MvPolynomial σ ℤ

def power (P : Poly σ) : ℕ :=
  2 * (P.totalDegree + univ.sup (fun i => (pderiv i P).totalDegree)) + 1

def bound (P : Poly σ) : ℕ := (Fintype.card σ + 1) * power P

def basis (P : Poly σ) : Finset (σ →₀ ℕ) :=
  ((Fintype.piFinset (fun _ : σ => range (bound P + 1))).image
    Finsupp.equivFunOnFinite.symm).filter fun u => (u.sum fun _ a => a) ≤ bound P

lemma in_basis (P : Poly σ) (u : σ →₀ ℕ) :
    u ∈ basis P ↔ (u.sum fun _ a => a) ≤ bound P := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_, h⟩⟩
  refine mem_image.mpr ⟨Finsupp.equivFunOnFinite u, Fintype.mem_piFinset.mpr ?_,
    Finsupp.equivFunOnFinite.symm_apply_apply _⟩
  intro i
  apply mem_range.mpr
  change u i < bound P + 1
  rw [Finsupp.sum_fintype _ _ (by intros; rfl)] at h
  exact Nat.lt_succ_of_le ((single_le_sum (f := u) (by intros; omega) (mem_univ i)).trans h)

def high (P : Poly σ) (u : σ →₀ ℕ) : Finset σ :=
  univ.filter fun i => power P ≤ u i

def pivot (P : Poly σ) (u : σ →₀ ℕ) : Option σ :=
  if h : (high P u).Nonempty then some ((high P u).min' h) else none

lemma pivot_some {P : Poly σ} {u : σ →₀ ℕ} {i : σ} (hi : pivot P u = some i) :
    Finsupp.single i (power P) ≤ u := by
  unfold pivot at hi
  split at hi
  · rename_i h
    cases hi
    exact Finsupp.single_le_iff.mpr (mem_filter.mp ((high P u).min'_mem h)).2
  · contradiction

lemma pivot_none {P : Poly σ} {u : σ →₀ ℕ} (hi : pivot P u = none) :
    (u.sum fun _ a => a) ≤ Fintype.card σ * power P := by
  rw [Finsupp.sum_fintype _ _ (by intros; rfl)]
  calc
    _ ≤ ∑ _i : σ, power P := by
      apply sum_le_sum
      intro i _
      by_contra! h
      have hn : (high P u).Nonempty := ⟨i, mem_filter.mpr ⟨mem_univ i, h.le⟩⟩
      simp [pivot, hn] at hi
    _ = _ := by simp

def row (P : Poly σ) (u : σ →₀ ℕ) : Poly σ :=
  match pivot P u with
  | none => monomial u 1 * P
  | some i => -(monomial (u - Finsupp.single i (power P)) 1 * pderiv i P)

lemma row_bound (P : Poly σ) (u : σ →₀ ℕ) (hu : u ∈ basis P) :
    (row P u).totalDegree ≤ bound P := by
  unfold row
  split
  · rename_i hi
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_monomial _ one_ne_zero, bound, add_mul, one_mul]
    exact Nat.add_le_add (pivot_none hi) (by unfold power; omega)
  · rename_i i hi
    rw [totalDegree_neg]
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_monomial _ one_ne_zero]
    have hv : (pderiv i P).totalDegree ≤ power P := by
      have := le_sup (s := univ) (f := fun j => (pderiv j P).totalDegree) (mem_univ i)
      unfold power
      omega
    have h := (in_basis P u).mp hu
    rw [← tsub_add_cancel_of_le (pivot_some hi),
      Finsupp.sum_add_index' (by intros; rfl) (by intros; rfl),
      Finsupp.sum_single_index (by rfl)] at h
    exact (Nat.add_le_add_left hv _).trans h

abbrev Index (P : Poly σ) := ↥(basis P)

def array (P : Poly σ) : Matrix (Index P) (Index P) ℤ :=
  Matrix.of fun u v => (row P u).coeff v.val

def diagVar (P : Poly σ) (u : σ →₀ ℕ) : Polynomial (Polynomial ℤ) :=
  match pivot P u with
  | none => Polynomial.C Polynomial.X
  | some _ => Polynomial.X

def pencil (P : Poly σ) : Matrix (Index P) (Index P) (Polynomial (Polynomial ℤ)) :=
  Matrix.of fun u v =>
    (if u = v then diagVar P u else 0) - Polynomial.C (Polynomial.C (array P u v))

def eliminant (P : Poly σ) := (pencil P).det

lemma eliminant_ne (P : Poly σ) : eliminant P ≠ 0 := by
  intro h
  let sub := Polynomial.evalRingHom (Polynomial.X : Polynomial ℤ)
  have he : sub.mapMatrix (pencil P) = (array P).charmatrix := by
    ext u v : 2
    by_cases huv : u = v
    · subst v
      simp [sub, pencil, diagVar, Matrix.charmatrix, Matrix.scalar_apply]
      split <;> simp
    · simp [sub, pencil, huv, Matrix.charmatrix, Matrix.scalar_apply]
  apply (array P).charpoly_monic.ne_zero
  change (array P).charmatrix.det = 0
  rw [← he, ← sub.map_det, show (pencil P).det = 0 from h, map_zero]

def mon (x : σ → ℝ) (u : σ →₀ ℕ) : ℝ := aeval x (monomial u (1 : ℤ))

lemma array_eval (P : Poly σ) (x : σ → ℝ) (u : Index P) :
    ∑ v : Index P, (array P u v : ℝ) * mon x v = aeval x (row P u) := by
  unfold array
  simp only [Matrix.of_apply]
  refine (sum_finset_coe (fun v => (((row P u).coeff v : ℤ) : ℝ) * mon x v) (basis P)).trans ?_
  have hs : (row P u).support ⊆ basis P := fun v hv =>
    (in_basis P v).mpr ((le_totalDegree hv).trans (row_bound P u u.property))
  rw [← sum_subset hs, aeval_def, eval₂_eq']
  · simp [mon, aeval_monomial, Finsupp.prod_pow]
  · intro v _ hv
    rw [notMem_support_iff.mp hv]
    simp

lemma critical_row (P : Poly σ) (x : σ → ℝ) (t : ℝ)
    (h : ∀ i, aeval x (pderiv i P) + t * x i ^ power P = 0) (u : σ →₀ ℕ) :
    evaluate t (aeval x P) (diagVar P u) * mon x u = aeval x (row P u) := by
  unfold row diagVar
  cases he : pivot P u with
  | none => simp [evaluate, specialize, mon, mul_comm]
  | some i =>
    have hm : mon x u = mon x (u - Finsupp.single i (power P)) * (x i ^ power P) := by
      unfold mon
      conv_lhs => rw [← tsub_add_cancel_of_le (pivot_some he), monomial_add_single]
      rw [map_mul, map_pow, aeval_X]
    have ht : evaluate t (aeval x P) Polynomial.X = t := Polynomial.eval₂_X _ _
    rw [ht, hm, map_neg, map_mul, eq_neg_of_add_eq_zero_left (h i)]
    unfold mon
    ring

lemma critical_root (P : Poly σ) (x : σ → ℝ) (t : ℝ)
    (h : ∀ i, aeval x (pderiv i P) + t * x i ^ power P = 0) :
    evaluate t (aeval x P) (eliminant P) = 0 := by
  let f := evaluate t (aeval x P)
  change f (pencil P).det = 0
  rw [f.map_det, ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨fun u => mon x u, ?_, ?_⟩
  · have h0 : (0 : σ →₀ ℕ) ∈ basis P := (in_basis P 0).mpr (by simp)
    intro hz
    have := congrFun hz (⟨0, h0⟩ : Index P)
    simp [mon] at this
  · funext u
    have hc (a : ℤ) : f (Polynomial.C (Polynomial.C a)) = (a : ℝ) := by
      simp [f, evaluate, specialize]
    simp only [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply,
      pencil, Matrix.of_apply, map_sub, hc, apply_ite f, map_zero, sub_mul, ite_mul,
      zero_mul, sum_sub_distrib, sum_ite_eq, mem_univ, if_true, Pi.zero_apply]
    rw [array_eval]
    exact sub_eq_zero.mpr (critical_row P x t h u)

end AMECert
end

/- Perturb the objective on a compact cube, then pass to the lowest coefficient. -/

noncomputable section
namespace AMECert
open MvPolynomial Finset Filter Topology

variable {σ : Type} [Fintype σ] [LinearOrder σ]

omit [Fintype σ] [LinearOrder σ] in
lemma poly_cont (P : Poly σ) : Continuous fun x : σ → ℝ => aeval x P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [aeval_C]; exact continuous_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, aeval_X]; exact hp.mul (continuous_apply i)

omit [Fintype σ] in
lemma poly_diff (P : Poly σ) (x : σ → ℝ) (i : σ) :
    HasDerivAt (fun u => aeval (Function.update x i u) P)
      (aeval x (pderiv i P)) (x i) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [pderiv_C, map_zero, aeval_C]
    exact hasDerivAt_const _ _
  | add p q hp hq => simpa using hp.fun_add hq
  | mul_X p j hp =>
    have hj : HasDerivAt (fun u => aeval (Function.update x i u) (X j : Poly σ))
        (aeval x (pderiv i (X j : Poly σ))) (x i) := by
      by_cases he : j = i
      · subst j
        simpa using hasDerivAt_id' (x i)
      · simp only [aeval_X, Function.update_of_ne he, pderiv_X_of_ne he, map_zero]
        exact hasDerivAt_const _ _
    simpa only [map_mul, map_add, pderiv_mul, Function.update_eq_self] using hp.fun_mul hj

def penalty (P : Poly σ) : Poly σ := ∑ i : σ, X i ^ (power P + 1)

omit [LinearOrder σ] in
lemma penalty_nonneg (P : Poly σ) (x : σ → ℝ) : 0 ≤ aeval x (penalty P) := by
  simp only [penalty, map_sum, map_pow, aeval_X]
  exact sum_nonneg fun i _ => Even.pow_nonneg (by exact ⟨power P / 2 + 1, by unfold power; omega⟩) _

lemma penalty_partial (P : Poly σ) (x : σ → ℝ) (i : σ) :
    aeval x (pderiv i (penalty P)) = ((power P + 1 : ℕ) : ℝ) * x i ^ power P := by
  rw [penalty, map_sum, sum_eq_single_of_mem i (mem_univ i)]
  · simp
  · intro j _ hji
    rw [pderiv_pow, pderiv_X_of_ne hji, mul_zero]

def objective (P : Poly σ) (s : ℝ) (x : σ → ℝ) : ℝ :=
  aeval x P + s * aeval x (penalty P)

def cube (σ : Type) : Set (σ → ℝ) := Set.Icc (fun _ => -2) (fun _ => 2)

omit [LinearOrder σ] in
lemma minimizer (P : Poly σ) (s : ℝ) :
    ∃ x ∈ cube σ, IsMinOn (objective P s) (cube σ) x := by
  have hn : (cube σ).Nonempty := ⟨0, (fun _ => by norm_num), (fun _ => by norm_num)⟩
  apply isCompact_Icc.exists_isMinOn hn
  exact ((poly_cont P).add (continuous_const.mul (poly_cont (penalty P)))).continuousOn

lemma stationary (P : Poly σ) {s : ℝ} {x : σ → ℝ}
    (hx : ∀ i, |x i| < 2) (hm : IsMinOn (objective P s) (cube σ) x) (i : σ) :
    aeval x (pderiv i P) + s * (power P + 1 : ℕ) * x i ^ power P = 0 := by
  have hd := (poly_diff P x i).fun_add ((poly_diff (penalty P) x i).const_mul s)
  rw [penalty_partial, ← mul_assoc] at hd
  apply IsLocalMin.hasDerivAt_eq_zero _ hd
  change ∀ᶠ u in 𝓝 (x i), objective P s (Function.update x i (x i)) ≤
    objective P s (Function.update x i u)
  rw [Function.update_eq_self]
  obtain ⟨hl, hu⟩ := abs_lt.mp (hx i)
  filter_upwards [Icc_mem_nhds hl hu] with u h
  apply isMinOn_iff.mp hm
  have hb (j : σ) : Function.update x i u j ∈ Set.Icc (-2) 2 := by
    by_cases he : j = i
    · subst j; simpa using h
    rw [Function.update_of_ne he]
    exact ⟨(abs_lt.mp (hx j)).1.le, (abs_lt.mp (hx j)).2.le⟩
  exact ⟨fun j => (hb j).1, fun j => (hb j).2⟩

def factor (P : Poly σ) : ℕ := height (eliminant P).trailingCoeff + 2

lemma factor_ge (P : Poly σ) : 2 ≤ (factor P : ℝ) := by unfold factor; norm_cast; omega

lemma small_value (P : Poly σ)
    (hn : ∀ x : σ → ℝ, 0 ≤ aeval x P)
    (hi : ∀ x : σ → ℝ, aeval x P < 1 → ∀ i, |x i| < 2)
    {z : σ → ℝ} (hz : z ∈ cube σ) (hs : (factor P : ℝ) * aeval z P < 1) :
    ∃ x : σ → ℝ, aeval x P = 0 := by
  choose b hb hmin using minimizer P
  let m := aeval (b 0) P
  have hle (x) (hx : x ∈ cube σ) : m ≤ aeval x P := by
    simpa [objective, m] using isMinOn_iff.mp (hmin 0) x hx
  have h0 : 0 ≤ m := hn _
  have hl : m < 1 := by
    nlinarith [hle z hz, factor_ge P, hn z]
  have hid : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hu : Tendsto (fun s : ℝ => m + s * aeval (b 0) (penalty P)) (𝓝[>] 0) (𝓝 m) := by
    simpa using (tendsto_const_nhds (x := m)).add (hid.mul_const (aeval (b 0) (penalty P)))
  have hp : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  have hy : Tendsto (fun s : ℝ => aeval (b s) P) (𝓝[>] 0) (𝓝 m) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    · exact Eventually.of_forall fun s => hle _ (hb s)
    filter_upwards [hp] with s hs'
    exact (le_add_of_nonneg_right (mul_nonneg hs'.le (penalty_nonneg P (b s)))).trans
      (isMinOn_iff.mp (hmin s) _ (hb 0))
  have ht : Tendsto (fun s : ℝ => s * (power P + 1 : ℕ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using hid.mul_const ((power P + 1 : ℕ) : ℝ)
  have hr : specialize m (eliminant P).trailingCoeff = 0 := by
    apply limiting_root (eliminant_ne P) hy ht
    filter_upwards [hp, hy.eventually_lt_const hl] with s hs' hsmall
    exact ⟨by positivity, critical_root P (b s) _ (stationary P (hi _ hsmall) (hmin s))⟩
  refine ⟨b 0, ?_⟩
  change m = 0
  by_contra hne
  have hh := height_bound (Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr (eliminant_ne P))
    (lt_of_le_of_ne h0 (Ne.symm hne)) hl.le hr
  have hmg := mul_le_mul_of_nonneg_left (hle z hz) (by positivity : 0 ≤ (factor P : ℝ))
  unfold factor at hs hmg
  push_cast at hs hmg
  nlinarith

end AMECert
end

/- Product error for scalar factors of absolute value at most one. -/

noncomputable section
namespace AMECert
open MvPolynomial Finset

variable {σ : Type} [Fintype σ] [LinearOrder σ]

lemma product_err {a b x y ε δ : ℝ} (ha : |a| ≤ 1) (hy : |y| ≤ 1)
    (hab : |a-b| ≤ ε) (hxy : |x-y| ≤ δ) : |a*x-b*y| ≤ ε + δ := by
  calc
    _ = |(a-b)*y + a*(x-y)| := by ring_nf
    _ ≤ |(a-b)*y| + |a*(x-y)| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul, abs_mul]
      gcongr
      · exact (mul_le_of_le_one_right (abs_nonneg _) hy).trans hab
      · exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans hxy

end AMECert
end

/- One-variable Bernstein coefficients of monomials. -/

noncomputable section
namespace AMECert
open Finset

def beta (N t v : ℕ) : ℚ := (v.choose t : ℚ) / (N.choose t : ℚ)
def prob (N : ℕ) (x : ℝ) (v : ℕ) : ℝ := x^v * (1-x)^(N-v) * N.choose v

variable {N t v : ℕ}

lemma beta_nonneg (N t v : ℕ) : 0 ≤ (beta N t v : ℝ) := by
  unfold beta
  positivity

lemma beta_le (hv : v ≤ N) (ht : t ≤ N) : (beta N t v : ℝ) ≤ 1 := by
  have := Nat.choose_pos ht
  unfold beta
  push_cast
  exact (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.choose_le_choose t hv)

lemma beta_prod (ht : t ≤ N) (x : ℝ) (i : ℕ) :
    prob N x (t+i) * beta N t (t+i) = x^t * prob (N-t) x i := by
  have hc : (N.choose (t+i):ℝ) * (t+i).choose t =
      (N.choose t:ℝ) * (N-t).choose i := by
    exact_mod_cast (by simpa using
      (Nat.choose_mul (n:=N) (Nat.le_add_right t i)) :
      N.choose (t+i)*(t+i).choose t = N.choose t * (N-t).choose i)
  have := Nat.choose_pos ht
  unfold prob beta
  push_cast
  rw [pow_add,← Nat.sub_sub]
  field_simp
  linarith [congrArg (fun z : ℝ => x^t * x^i * (1-x)^(N-t-i) * z) hc]

lemma beta_sum (ht : t ≤ N) (x : ℝ) :
    ∑ i : Fin (N+1), prob N x i.val * beta N t i.val = x ^ t := by
  rw [Fin.sum_univ_eq_sum_range (fun i => prob N x i * beta N t i)]
  let f (i : ℕ) := prob N x i * beta N t i
  change ∑ i ∈ range (N+1), f i = _
  have hsplit : ∑ i ∈ range (N+1), f i =
      (∑ i ∈ range t, f i) + ∑ i ∈ range (N-t+1), f (t+i) := by
    simpa only [show t+(N-t+1) = N+1 by omega] using sum_range_add f t (N-t+1)
  have hz : ∑ i ∈ range t, f i = 0 := by
    apply sum_eq_zero
    intro i hi
    simp [f,beta,Nat.choose_eq_zero_of_lt (mem_range.mp hi)]
  rw [hsplit,hz,zero_add]
  unfold f
  simp_rw [beta_prod ht,← mul_sum]
  unfold prob
  rw [← add_pow]
  simp

lemma beta_step (ht : t < N) (v : ℕ) :
    ((N:ℝ)-t) * beta N (t+1) v = ((v:ℝ)-t) * beta N t v := by
  by_cases h : t ≤ v
  · have h1 : (v.choose (t+1):ℝ) * (t+1:ℝ) = (v.choose t:ℝ) * (v-t:ℝ) := by
      have e := congrArg (fun n : ℕ => (n:ℝ)) (Nat.choose_succ_right_eq v t)
      simpa [Nat.cast_sub h] using e
    have h2 : (N.choose (t+1):ℝ) * (t+1:ℝ) = (N.choose t:ℝ) * (N-t:ℝ) := by
      have e := congrArg (fun n : ℕ => (n:ℝ)) (Nat.choose_succ_right_eq N t)
      simpa [Nat.cast_sub ht.le] using e
    have hp := Nat.choose_pos ht.le
    have hp' := Nat.choose_pos (show t+1 ≤ N by omega)
    unfold beta
    push_cast
    field_simp
    linarith [congrArg (fun a : ℝ => (N.choose (t+1):ℝ)*a) h1,
      congrArg (fun a : ℝ => (v.choose (t+1):ℝ)*a) h2]
  · simp [beta,Nat.choose_eq_zero_of_lt (show v < t+1 by omega),
      Nat.choose_eq_zero_of_lt (show v < t by omega)]

lemma beta_error (hN : 0 < N) (hv : v ≤ N) (ht : t ≤ N) :
    |(v/(N:ℝ))^t - beta N t v| ≤ (t:ℝ)^2 / N := by
  have hN' : 0 < (N:ℝ) := by positivity
  have hu : |v/(N:ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (by positivity),div_le_one hN']
    exact_mod_cast hv
  induction t with
  | zero => simp [beta]
  | succ t ih =>
    have hb := beta_step (show t < N by omega) v
    have hd : |(v/(N:ℝ)) * beta N t v - beta N (t+1) v| ≤ t/(N:ℝ) := by
      have hdiff : ((v/(N:ℝ))*beta N t v - beta N (t+1) v) * N =
          (t:ℝ) * ((beta N t v:ℝ) - beta N (t+1) v) := by
        rw [sub_mul, mul_right_comm, div_mul_cancel₀ _ hN'.ne']
        linarith
      rw [le_div_iff₀ hN']
      calc
        _ = |((v/(N:ℝ))*beta N t v - beta N (t+1) v) * N| := by
          rw [abs_mul,abs_of_pos hN']
        _ ≤ _ := by
          rw [hdiff,abs_mul,abs_of_nonneg (Nat.cast_nonneg t)]
          apply mul_le_of_le_one_right (by positivity)
          rw [abs_le]
          constructor <;> linarith [beta_nonneg N t v,beta_nonneg N (t+1) v,
            beta_le hv ht,beta_le hv (show t ≤ N by omega)]
    have h1 := abs_add_le
      ((v/(N:ℝ))*((v/(N:ℝ))^t - beta N t v))
      ((v/(N:ℝ))*beta N t v - beta N (t+1) v)
    rw [abs_mul] at h1
    rw [pow_succ']
    have hh := (mul_le_of_le_one_left (abs_nonneg _) hu).trans (ih (by omega))
    have h2 : (t:ℝ)^2/N+t/(N:ℝ) ≤ ((t+1:ℕ):ℝ)^2/N := by
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ hN'.le
      push_cast; nlinarith
    rw [show (t.succ:ℝ) = ((t+1:ℕ):ℝ) by rfl]
    apply le_trans _ h2
    rw [← show (v/(N:ℝ))*((v/(N:ℝ))^t - beta N t v) +
      ((v/(N:ℝ))*beta N t v - beta N (t+1) v) =
      v/(N:ℝ)*(v/(N:ℝ))^t - beta N (t+1) v by ring]
    exact h1.trans (add_le_add hh hd)

end AMECert
end

/- Tensor Bernstein expansion and a uniform coefficient estimate. -/

noncomputable section
namespace AMECert
open MvPolynomial Finset

variable {σ : Type} [Fintype σ] [LinearOrder σ] {N : ℕ}

def coefficient (Q : Poly σ) (N : ℕ) (v : σ → Fin (N+1)) : ℚ :=
  ∑ u ∈ Q.support, ((Q.coeff u:ℤ):ℚ) * ∏ i, beta N (u i) (v i).val

def density (N : ℕ) (x : σ → ℝ) (v : σ → Fin (N+1)) : ℝ :=
  ∏ i, prob N (x i) (v i).val

lemma density_sum (N : ℕ) (x : σ → ℝ) : ∑ v, density N x v = 1 := by
  have h (i : σ) : ∑ a : Fin (N+1), prob N (x i) a.val = 1 := by
    simpa [beta] using beta_sum (Nat.zero_le N) (x i)
  unfold density
  rw [← Fintype.prod_sum (fun i (a : Fin (N+1)) => prob N (x i) a.val)]
  simp [h]

omit [LinearOrder σ] in
lemma density_nn {x : σ → ℝ} (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1) (v : σ → Fin (N+1)) :
    0 ≤ density N x v := by
  apply prod_nonneg
  intro i _
  have h0 := (hx i).1
  have h1 := sub_nonneg.mpr (hx i).2
  unfold prob; positivity

omit [LinearOrder σ] in
lemma exponent_le {Q : Poly σ} (hN : Q.totalDegree ≤ N) {u : σ →₀ ℕ} (hu : u ∈ Q.support)
    (i : σ) : u i ≤ N := by
  have h := (le_totalDegree hu).trans hN
  rw [Finsupp.sum_fintype _ _ (by intros; rfl)] at h
  exact (single_le_sum (f:=u) (by intros; omega) (mem_univ i)).trans h

lemma expand_coeff {Q : Poly σ} (hN : Q.totalDegree ≤ N) (x : σ → ℝ) :
    ∑ v, density N x v * (coefficient Q N v:ℝ) = aeval x Q := by
  rw [aeval_def,eval₂_eq']
  simp only [coefficient,Rat.cast_sum,Rat.cast_mul,Rat.cast_intCast,Rat.cast_prod,
    algebraMap_int_eq,Int.coe_castRingHom,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro u hu
  have h := Fintype.prod_sum
    (fun i (a : Fin (N+1)) => prob N (x i) a.val * (beta N (u i) a.val:ℝ))
  have he (i) := beta_sum (exponent_le hN hu i) (x i)
  simp_rw [he,prod_mul_distrib] at h
  rw [h,mul_sum]
  apply sum_congr rfl
  intro v _
  unfold density
  ring

lemma nonpositive_coeff {Q : Poly σ} (hN : Q.totalDegree ≤ N)
    {x : σ → ℝ} (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1) (hz : aeval x Q = 0) :
    ∃ v, coefficient Q N v ≤ 0 := by
  by_contra! h
  have hw : ∃ v, 0 < density N x v := by
    by_contra! h'
    have hu := sum_nonpos (s:=univ) (fun i _ => h' i)
    rw [density_sum] at hu
    norm_num at hu
  obtain ⟨v,hv⟩ := hw
  have hh : ∀ i, 0 < (coefficient Q N i:ℝ) := fun i => by exact_mod_cast h i
  have he := sum_pos' (s:=univ)
    (fun i _ => mul_nonneg (density_nn hx i) (hh i).le) ⟨v,mem_univ _,mul_pos hv (hh v)⟩
  rw [expand_coeff hN,hz] at he
  exact lt_irrefl _ he

def ratioPoint (v : σ → Fin (N+1)) (i : σ) : ℝ := (v i).val / (N:ℝ)

omit [Fintype σ] [LinearOrder σ] in
lemma ratio_mem (hN : 0 < N) (v : σ → Fin (N+1)) (i : σ) :
    ratioPoint v i ∈ Set.Icc (0:ℝ) 1 := by
  unfold ratioPoint
  exact ⟨by positivity,(div_le_one (by positivity)).mpr
    (by exact_mod_cast (show (v i).val ≤ N from Nat.le_of_lt_succ (v i).isLt))⟩

omit [Fintype σ] in
lemma beta_product_error (hp : 0 < N) (v : σ → Fin (N+1)) (u : σ →₀ ℕ)
    (hu : ∀ i, u i ≤ N) (s : Finset σ) :
    |(∏ i ∈ s, ratioPoint v i ^ u i) -
      ∏ i ∈ s, (beta N (u i) (v i).val:ℝ)| ≤ (∑ i ∈ s, (u i:ℝ)^2) / N := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi,sum_insert hi,add_div]
    apply product_err _ _ (beta_error hp (Nat.le_of_lt_succ (v i).isLt) (hu i)) ih
    · rw [abs_pow,abs_of_nonneg (by positivity : 0 ≤ (v i).val/(N:ℝ))]
      exact pow_le_one₀ (ratio_mem hp v i).1 (ratio_mem hp v i).2
    · rw [Finset.abs_prod]
      apply prod_le_one (fun _ _ => abs_nonneg _)
      intro j _
      rw [abs_of_nonneg (beta_nonneg _ _ _)]
      exact beta_le (Nat.le_of_lt_succ (v j).isLt) (hu j)

def cost (Q : Poly σ) : ℕ :=
  ∑ u ∈ Q.support, (Q.coeff u).natAbs * ∑ i, (u i)^2

lemma coefficient_error {Q : Poly σ} (hp : 0 < N) (hN : Q.totalDegree ≤ N)
    (v : σ → Fin (N+1)) :
    |aeval (ratioPoint v) Q - coefficient Q N v| ≤ (cost Q:ℝ) / N := by
  rw [aeval_def,eval₂_eq',coefficient,cost]
  push_cast
  rw [← sum_sub_distrib,sum_div]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro u hu
  simp only [algebraMap_int_eq,Int.coe_castRingHom,← mul_sub,abs_mul]
  have he := beta_product_error hp v u (exponent_le hN hu) univ
  simpa only [mul_div_assoc,natAbs_real] using mul_le_mul_of_nonneg_left he
    (abs_nonneg ((Q.coeff u:ℤ):ℝ))

end AMECert
end

/- An explicit finite sign criterion for a zero. -/

noncomputable section
namespace AMECert
open MvPolynomial Finset

variable {σ : Type} [Fintype σ] [LinearOrder σ]

def shift (P : Poly σ) : Poly σ := bind₁ (fun i => 2*X i - 1) P
def level (P : Poly σ) := (shift P).totalDegree + factor P * cost (shift P) + 1

def count (P : Poly σ) : ℕ :=
  (univ.filter fun v => coefficient (shift P) (level P) v ≤ 0).card

omit [Fintype σ] [LinearOrder σ] in
lemma shift_eval (P : Poly σ) (x : σ → ℝ) :
    aeval x (shift P) = aeval (fun i => 2*x i-1) P := by
  simp [shift,aeval_bind₁]

lemma level_deg (P : Poly σ) : (shift P).totalDegree ≤ level P := by unfold level; omega

theorem sign_criterion (P : Poly σ)
    (hn : ∀ x : σ → ℝ, 0 ≤ aeval x P)
    (hi : ∀ x : σ → ℝ, aeval x P < 1 → ∀ i, |x i| < 2)
    (hu : ∀ x : σ → ℝ, aeval x P = 0 → ∀ i, |x i| ≤ 1) :
    0 < count P ↔ ∃ x : σ → ℝ, aeval x P = 0 := by
  simp only [count,card_pos,Finset.Nonempty,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨v,hv⟩
    let y := ratioPoint v
    have hp : 0 < level P := Nat.succ_pos _
    have hy := ratio_mem hp v
    have hb : (fun i => 2*y i-1) ∈ cube σ := by
      constructor <;> intro i <;> dsimp [y] <;> linarith [(hy i).1,(hy i).2]
    apply small_value P hn hi hb
    rw [← shift_eval]
    have hv' : (coefficient (shift P) (level P) v:ℝ) ≤ 0 := by exact_mod_cast hv
    have hh : aeval y (shift P) ≤ (cost (shift P):ℝ) / level P := by
      have := (abs_le.mp (coefficient_error hp (level_deg P) v)).2
      unfold y; linarith
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hh (by positivity))
    rw [← mul_div_assoc,div_lt_one (by positivity)]
    exact_mod_cast (show factor P * cost (shift P) < level P by unfold level; omega)
  · rintro ⟨x,hx⟩
    let y (i) := (x i+1)/2
    have hy (i) : y i ∈ Set.Icc (0:ℝ) 1 := by
      unfold y
      constructor <;> linarith [abs_le.mp (hu _ hx i)]
    apply nonpositive_coeff (level_deg P) hy
    rw [shift_eval,show (fun i => 2*y i-1) = x by funext i; unfold y; ring]
    exact hx

end AMECert
end

/- Quartic system on the real and imaginary parts of an amplitude array. -/

noncomputable section
namespace AMECert
open MvPolynomial Finset

abbrev Word (n d : ℕ) := Fin n → Fin d
abbrev Vars (n d : ℕ) := Lex (Word n d) ×ₗ Bool
abbrev Cut (n d : ℕ) := Equiv.Perm (Fin n) × Word (n/2) d × Word (n/2) d

variable {n d : ℕ}

def coord (a : Word n d) (b : Bool) : Vars n d := toLex (toLex a,b)

def address (p : Equiv.Perm (Fin n)) (a : Word (n/2) d) (b : Word (n-n/2) d) :
    Word n d := fun i =>
  if h : (p i).val < n/2 then a ⟨(p i).val,h⟩ else b ⟨(p i).val-n/2,by omega⟩

def left (c : Cut n d) (z : Word (n-n/2) d) (b : Bool) := coord (address c.1 c.2.1 z) b
def right (c : Cut n d) (z : Word (n-n/2) d) (b : Bool) := coord (address c.1 c.2.2 z) b

def dotRe (c : Cut n d) : Poly (Vars n d) :=
  ∑ z : Word (n-n/2) d, (X (left c z false) * X (right c z false) +
    X (left c z true) * X (right c z true))

def dotIm (c : Cut n d) : Poly (Vars n d) :=
  ∑ z : Word (n-n/2) d, (X (left c z true) * X (right c z false) -
    X (left c z false) * X (right c z true))

def aux (c : Cut n d) : Poly (Vars n d) :=
  ((d^(n/2) : ℕ) * dotRe c - (if c.2.1 = c.2.2 then 1 else 0))^2 +
  ((d^(n/2) : ℕ) * dotIm c)^2

def energy (n d : ℕ) : Poly (Vars n d) :=
  ((∑ a : Word n d, (X (coord a false)^2 + X (coord a true)^2)) - 1)^2 +
    ∑ c : Cut n d, aux c

def psi (x : Vars n d → ℝ) : OpenQuantumProblem35.StateVector n d :=
  OpenQuantumProblem35.mkStateVector fun a => ⟨x (coord a false),x (coord a true)⟩

def gram (x : Vars n d → ℝ) (c : Cut n d) : ℂ :=
  OpenQuantumProblem35.reducedDensityFirst (n/2) (Nat.div_le_self n 2)
    (OpenQuantumProblem35.permuteState c.1 (psi x)) c.2.1 c.2.2

lemma dotRe_eval (x : Vars n d → ℝ) (c : Cut n d) :
    aeval x (dotRe c) = (gram x c).re := by
  change aeval x (dotRe c) = (∑ z : Word (n-n/2) d,
    psi x (address c.1 c.2.1 z) * star (psi x (address c.1 c.2.2 z))).re
  simp [dotRe,Complex.re_sum,psi,left,right]

lemma dotIm_eval (x : Vars n d → ℝ) (c : Cut n d) :
    aeval x (dotIm c) = (gram x c).im := by
  change aeval x (dotIm c) = (∑ z : Word (n-n/2) d,
    psi x (address c.1 c.2.1 z) * star (psi x (address c.1 c.2.2 z))).im
  simp [dotIm,Complex.im_sum,psi,left,right,sub_eq_add_neg,add_comm]

lemma aux_eval (x : Vars n d → ℝ) (c : Cut n d) :
    aeval x (aux c) = ‖(d^(n/2) : ℕ) * gram x c -
      (if c.2.1 = c.2.2 then 1 else 0)‖^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  unfold aux
  generalize d^(n/2) = D
  by_cases h : c.2.1 = c.2.2 <;>
    simp [h,dotRe_eval,dotIm_eval,pow_two]

lemma energy_eval (x : Vars n d → ℝ) :
    aeval x (energy n d) = (‖psi x‖^2-1)^2 + ∑ c, aeval x (aux c) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Complex.sq_norm,Complex.normSq_apply]
  simp [energy,psi,pow_two]

lemma aux_nn (x : Vars n d → ℝ) (c : Cut n d) : 0 ≤ aeval x (aux c) := by
  rw [aux_eval]; positivity

lemma norm_bound (x : Vars n d → ℝ) : (‖psi x‖^2-1)^2 ≤ aeval x (energy n d) := by
  rw [energy_eval]
  exact le_add_of_nonneg_right (sum_nonneg fun c _ => aux_nn x c)

lemma energy_nn (x : Vars n d → ℝ) : 0 ≤ aeval x (energy n d) :=
  (sq_nonneg _).trans (norm_bound x)

lemma coordinate_sq (x : Vars n d → ℝ) (i) : x i ^ 2 ≤ ‖psi x‖^2 := by
  obtain ⟨a,b⟩ := i
  rw [EuclideanSpace.norm_sq_eq]
  apply le_trans _ (single_le_sum (f:=fun u => ‖psi x u‖^2)
    (fun _ _ => sq_nonneg _) (mem_univ (ofLex a)))
  rw [Complex.sq_norm,Complex.normSq_apply]
  change x (coord (ofLex a) b)^2 ≤ x (coord (ofLex a) false) * x (coord (ofLex a) false) +
    x (coord (ofLex a) true) * x (coord (ofLex a) true)
  cases b <;> nlinarith [sq_nonneg (x (coord (ofLex a) false)),sq_nonneg (x (coord (ofLex a) true))]

lemma interior (x : Vars n d → ℝ) (hx : aeval x (energy n d) < 1) (i) : |x i| < 2 := by
  have h : ‖psi x‖^2 < 2 := by nlinarith [norm_bound x]
  rw [abs_lt]
  constructor <;> nlinarith [coordinate_sq x i]

lemma unit_cube (x : Vars n d → ℝ) (hx : aeval x (energy n d) = 0) (i) : |x i| ≤ 1 := by
  have h : ‖psi x‖^2 = 1 := by nlinarith [norm_bound x,sq_nonneg (‖psi x‖^2-1)]
  rw [abs_le]
  constructor <;> nlinarith [coordinate_sq x i]

lemma aux_zero (hd : 2 ≤ d) (x : Vars n d → ℝ) (c : Cut n d) :
    aeval x (aux c) = 0 ↔
      gram x c = OpenQuantumProblem35.maximallyMixed (n/2) d c.2.1 c.2.2 := by
  have hp : 0 < d := by omega
  have hD : ((d^(n/2):ℕ):ℂ) ≠ 0 := by exact_mod_cast (pow_pos hp (n/2)).ne'
  rw [aux_eval,OpenQuantumProblem35.maximallyMixed_apply,OpenQuantumProblem35.card_config]
  simp only [sq_eq_zero_iff,norm_eq_zero,sub_eq_zero]
  by_cases h : c.2.1 = c.2.2
  · rw [if_pos h,if_pos h]
    exact ⟨fun h => mul_left_cancel₀ hD (h.trans (mul_inv_cancel₀ hD).symm),
      fun h => by rw [h,mul_inv_cancel₀ hD]⟩
  · rw [if_neg h,if_neg h,mul_eq_zero,or_iff_right hD]

lemma energy_zero (hd : 2 ≤ d) (x : Vars n d → ℝ) :
    aeval x (energy n d) = 0 ↔ OpenQuantumProblem35.IsAME (psi x) := by
  rw [energy_eval,add_eq_zero_iff_of_nonneg (sq_nonneg _) (sum_nonneg fun c _ => aux_nn x c),
    sq_eq_zero_iff,sub_eq_zero,sum_eq_zero_iff_of_nonneg (fun c _ => aux_nn x c),
    OpenQuantumProblem35.IsAME,OpenQuantumProblem35.isNormalized_iff_norm_sq_eq_one]
  apply and_congr_right
  intro _
  constructor
  · intro h p
    apply Matrix.ext
    intro i j
    exact (aux_zero hd x (p,i,j)).mp (h _ (mem_univ _))
  · intro h c _
    exact (aux_zero hd x c).mpr (congrFun (congrFun (h c.1) c.2.1) c.2.2)

lemma psi_surj (ψ : OpenQuantumProblem35.StateVector n d) : ∃ x, psi x = ψ := by
  let x (i : Vars n d) := if (ofLex i).2 then (ψ (ofLex (ofLex i).1)).im
    else (ψ (ofLex (ofLex i).1)).re
  refine ⟨x,?_⟩
  ext a; rfl

theorem finite_test (n : ℕ) {d : ℕ} (hd : 2 ≤ d) :
    0 < count (energy n d) ↔ OpenQuantumProblem35.ExistsAME n d := by
  rw [sign_criterion _ energy_nn interior unit_cube]
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨psi x,(energy_zero hd x).mp hx⟩
  · rintro ⟨ψ,hψ⟩
    obtain ⟨x,rfl⟩ := psi_surj ψ
    exact ⟨x,(energy_zero hd x).mpr hψ⟩

end AMECert
end

/- A shortcut using evaluation codes. Any code with the projection property
below directly constructs a successful state. -/

noncomputable section
namespace AMECert
open Finset

variable {n d : ℕ}

abbrev Code (n d : ℕ) := Word (n/2) d → Word n d

def Strong (C : Code n d) :=
  ∀ {k : ℕ}, n/2 ≤ k → ∀ a : Fin k → Fin n, Function.Injective a →
    Function.Injective (fun u => C u ∘ a)

lemma strong_inj {C : Code n d} (hC : Strong C) : Function.Injective C :=
  hC (Nat.div_le_self n 2) id Function.injective_id

def book (C : Code n d) := univ.image C

def superpose (C : Code n d) : OpenQuantumProblem35.StateVector n d :=
  OpenQuantumProblem35.mkStateVector fun x =>
    if x ∈ book C then OpenQuantumProblem35.uniformCoeff (d^(n/2)) else 0

lemma superpose_normalized {C : Code n d} (hd : 2 ≤ d) (hC : Strong C) :
    OpenQuantumProblem35.IsNormalized (superpose C) := by
  rw [OpenQuantumProblem35.isNormalized_iff_norm_sq_eq_one,EuclideanSpace.norm_sq_eq]
  have hc : (book C).card = d^(n/2) := by
    rw [book,card_image_of_injective _ (strong_inj hC),card_univ]
    exact OpenQuantumProblem35.card_config _ _
  have hp : 0 < d := by omega
  have hD : ((d^(n/2) : ℕ):ℝ) ≠ 0 := by positivity
  have he (x : Word n d) : ‖superpose C x‖^2 =
      if x ∈ book C then ((d^(n/2) : ℕ):ℝ)⁻¹ else 0 := by
    by_cases h : x ∈ book C <;> simp [superpose,h,OpenQuantumProblem35.uniformCoeff_norm_sq]
  simp_rw [he]
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have hh : univ.filter (fun x => x ∈ book C) = book C := by ext; simp
  rw [hh,hc,mul_inv_cancel₀ hD]

def front (p : Equiv.Perm (Fin n)) (u : Word n d) : Word (n/2) d :=
  u ∘ p.symm ∘ OpenQuantumProblem35.leftIndex (Nat.div_le_self n 2)

def back (p : Equiv.Perm (Fin n)) (u : Word n d) : Word (n-n/2) d :=
  u ∘ p.symm ∘ OpenQuantumProblem35.rightIndex (Nat.div_le_self n 2)

lemma front_inj {C : Code n d} (hC : Strong C) (p : Equiv.Perm (Fin n)) :
    Function.Injective (front p ∘ C) := by
  apply hC le_rfl (p.symm ∘ OpenQuantumProblem35.leftIndex (Nat.div_le_self n 2))
  apply p.symm.injective.comp
  intro i j h
  exact Fin.ext (congrArg (@Fin.val n) h)

lemma back_inj {C : Code n d} (hC : Strong C) (p : Equiv.Perm (Fin n)) :
    Function.Injective (back p ∘ C) := by
  apply hC (by omega : n/2 ≤ n-n/2)
    (p.symm ∘ OpenQuantumProblem35.rightIndex (Nat.div_le_self n 2))
  apply p.symm.injective.comp
  intro i j h
  apply Fin.ext
  have h' : n/2+i.val = n/2+j.val := congrArg Fin.val h
  omega

lemma address_parts (p : Equiv.Perm (Fin n)) (u : Word n d) (a : Word (n/2) d)
    (b : Word (n-n/2) d) :
    u = address p a b ↔ front p u = a ∧ back p u = b := by
  constructor
  · rintro rfl
    constructor
    · funext i
      simp [front,address,OpenQuantumProblem35.leftIndex,i.isLt]
    · funext i
      simp [back,address,OpenQuantumProblem35.rightIndex]
  · rintro ⟨h1,h2⟩
    funext i
    unfold address
    split
    · rename_i h
      have he := congrFun h1 ⟨(p i).val,h⟩
      change u (p.symm (p i)) = _ at he
      simpa using he
    · rename_i h
      let j : Fin (n-n/2) := ⟨(p i).val-n/2,by omega⟩
      have he := congrFun h2 j
      have hj : OpenQuantumProblem35.rightIndex (Nat.div_le_self n 2) j = p i := by
        ext; simp [OpenQuantumProblem35.rightIndex,j]; omega
      simpa only [back,Function.comp_apply,hj,Equiv.symm_apply_apply] using he

lemma code_ame {C : Code n d} (hd : 2 ≤ d) (hC : Strong C) :
    OpenQuantumProblem35.IsAME (superpose C) := by
  refine ⟨superpose_normalized hd hC,?_⟩
  intro p
  let e := Equiv.ofBijective (front p ∘ C)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨front_inj hC p,rfl⟩)
  let finish := (back p ∘ C) ∘ e.symm
  have hf : Function.Injective finish := (back_inj hC p).comp e.symm.injective
  apply OpenQuantumProblem35.hasMaximallyMixedFirstReduction_of_completion
    (Nat.div_le_self n 2) _ finish (OpenQuantumProblem35.uniformCoeff (d^(n/2))) _ hf
  · rw [OpenQuantumProblem35.card_config,OpenQuantumProblem35.uniformCoeff_mul_star]
  · intro a b
    have hmem : address p a b ∈ book C ↔ b = finish a := by
      constructor
      · intro h
        obtain ⟨u,_,hu⟩ := mem_image.mp h
        obtain ⟨hl,hr⟩ := (address_parts p _ a b).mp hu
        have he : e u = a := hl
        rw [← he]
        unfold finish
        rw [Function.comp_apply,e.symm_apply_apply]
        exact hr.symm
      · intro h
        exact mem_image.mpr ⟨e.symm a,mem_univ _,
          (address_parts p _ a b).mpr ⟨e.apply_symm_apply a,h.symm⟩⟩
    change (if address p a b ∈ book C then OpenQuantumProblem35.uniformCoeff (d^(n/2)) else 0) = _
    rw [if_congr hmem rfl rfl]

end AMECert
end

/- Extended Reed–Solomon evaluation over any finite field, including
the point at infinity given by the last coefficient. -/

noncomputable section
namespace AMECert
open Polynomial Finset

variable {K : Type} [Field K] {n m d : ℕ}

def message (e : Fin d ≃ K) (a : Word m d) : K[X] :=
  ∑ i : Fin m, C (e (a i)) * X ^ i.val

lemma message_coeff (e : Fin d ≃ K) (a : Word m d) (i : Fin m) :
    (message e a).coeff i.val = e (a i) := by
  rw [message,finsetSum_coeff,sum_eq_single_of_mem i (mem_univ _)]
  · simp
  · intro j _ hji
    rw [coeff_C_mul_X_pow,if_neg (fun h => hji (Fin.ext h.symm))]

lemma message_high (e : Fin d ≃ K) (a : Word m d) (k : ℕ) (hk : m ≤ k) :
    (message e a).coeff k = 0 := by
  rw [message,finsetSum_coeff]
  apply sum_eq_zero
  intro i _
  rw [coeff_C_mul_X_pow,if_neg (by omega)]

def project (m : ℕ) (f : K[X]) : Option K → K
  | none => f.coeff (m-1)
  | some x => f.eval x

lemma project_inj (e : Fin d ≃ K) {a b : Word m d} {s : Finset (Option K)}
    (hs : m ≤ s.card)
    (he : ∀ x ∈ s, project m (message e a) x = project m (message e b) x) : a = b := by
  classical
  have hd : (message e a - message e b).degree < (eraseNone s).card := by
    rw [degree_lt_iff_coeff_zero]
    intro j hj
    rw [coeff_sub]
    have hc : (eraseNone s).card = (s.erase none).card := by
      rw [← map_some_eraseNone,card_map]
    by_cases hj' : m ≤ j
    · rw [message_high _ _ _ hj',message_high _ _ _ hj',sub_zero]
    have hn : none ∈ s := by
      by_contra h
      rw [erase_eq_of_notMem h] at hc
      omega
    rw [card_erase_of_mem hn] at hc
    rw [show j = m-1 by omega]
    exact sub_eq_zero.mpr (he none hn)
  have hpoly := eq_of_degree_sub_lt_of_eval_finset_eq (eraseNone s) hd
    (fun x hx => he (some x) (mem_eraseNone.mp hx))
  funext i
  apply e.injective
  rw [← message_coeff e a i,← message_coeff e b i,hpoly]

def rs (e : Fin d ≃ K) (u : Fin n ↪ Option K) : Code n d :=
  fun a i => e.symm (project (n/2) (message e a) (u i))

lemma rs_strong (e : Fin d ≃ K) (u : Fin n ↪ Option K) : Strong (rs e u) := by
  classical
  intro k hk f hf a b hab
  apply project_inj e (s:=univ.image (u ∘ f))
  · simpa [card_image_of_injective _ (u.injective.comp hf)] using hk
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact e.symm.injective (congrFun hab i)

def Constructible (n d : ℕ) := ∃ C : Code n d, Strong C

theorem prime_power_code {p k : ℕ} (hp : p.Prime) (hk : 0 < k) (hn : n ≤ p^k + 1) :
    Constructible n (p^k) := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  let := Fintype.ofFinite (GaloisField p k)
  have hcard : Fintype.card (GaloisField p k) = p^k := by
    rw [← Nat.card_eq_fintype_card,GaloisField.card p k hk.ne']
  let e : Fin (p^k) ≃ GaloisField p k := Fintype.equivOfCardEq (by simp [hcard])
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin n) ≤ Fintype.card (Option (GaloisField p k)) by
      simpa only [Fintype.card_option,Fintype.card_fin,hcard] using hn)
  exact ⟨rs e u,rs_strong e u⟩

end AMECert
end

/- Product dimensions and the full arithmetic criterion. -/

noncomputable section
namespace AMECert
open Finset

variable {n d q : ℕ}

lemma code_mul (ha : Constructible n d) (hb : Constructible n q) : Constructible n (d*q) := by
  obtain ⟨A,hA⟩ := ha
  obtain ⟨B,hB⟩ := hb
  let e : Fin (d*q) ≃ Fin d × Fin q := Fintype.equivOfCardEq (by simp)
  let fst (u : Word (n/2) (d*q)) (i) := (e (u i)).1
  let snd (u : Word (n/2) (d*q)) (i) := (e (u i)).2
  let C : Code n (d*q) := fun u i => e.symm (A (fst u) i,B (snd u) i)
  refine ⟨C,?_⟩
  intro k hk f hf u v he
  have hh (i : Fin k) : (A (fst u) (f i), B (snd u) (f i)) =
      (A (fst v) (f i), B (snd v) (f i)) :=
    e.symm.injective (congrFun he i)
  have h1 : fst u = fst v := hA hk f hf (funext fun i => (Prod.mk.inj (hh i)).1)
  have h2 : snd u = snd v := hB hk f hf (funext fun i => (Prod.mk.inj (hh i)).2)
  exact funext fun i => e.injective (Prod.ext (congrFun h1 i) (congrFun h2 i))

lemma code_prod (s : Finset ℕ) (a : ℕ → ℕ) (ha : ∀ p ∈ s, Constructible n (a p)) :
    Constructible n (∏ p ∈ s, a p) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty]
    exact ⟨fun _ _ => 0, fun _ _ _ _ _ _ => Subsingleton.elim _ _⟩
  | @insert p s hp ih =>
    rw [prod_insert hp]
    exact code_mul (ha p (mem_insert_self _ _)) (ih fun r hr => ha r (mem_insert_of_mem hr))

def quick (n d : ℕ) : Prop := ∀ p ∈ d.primeFactors, n ≤ p ^ d.factorization p + 1

theorem quick_ame (hd : 2 ≤ d) (h : quick n d) : OpenQuantumProblem35.ExistsAME n d := by
  have h0 : d ≠ 0 := by omega
  have hc : Constructible n d := by
    have he := Nat.prod_primeFactors_pow_factorization h0
    apply he.symm ▸ (show Constructible n (∏ p ∈ d.primeFactors, p ^ d.factorization p) from ?_)
    apply code_prod
    intro p hp
    obtain ⟨hprime,hdiv,_⟩ := Nat.mem_primeFactors.mp hp
    exact prime_power_code hprime (hprime.factorization_pos_of_dvd h0 hdiv) (h p hp)
  obtain ⟨C,hC⟩ := hc
  exact ⟨superpose C,code_ame hd hC⟩

def passes (n d : ℕ) : Prop := quick n d ∨ 0 < count (energy n d)

theorem passes_iff (n : ℕ) {d : ℕ} (hd : 2 ≤ d) :
    passes n d ↔ OpenQuantumProblem35.ExistsAME n d :=
  ⟨fun h => h.elim (quick_ame hd) (finite_test n hd).mp,fun h => Or.inr ((finite_test n hd).mpr h)⟩

end AMECert
end

noncomputable def OMA.answer : Set (ℕ × ℕ) :=
  {p | 2 ≤ p.1 ∧ 2 ≤ p.2 ∧ AMECert.passes p.1 p.2}

theorem OMA.solution : OpenQuantumProblem35.oqp_35.answer = OMA.answer →
    type_of% @OpenQuantumProblem35.oqp_35 := by
  intro h
  rw [h]
  ext ⟨n,d⟩
  simp only [OMA.answer,Set.mem_ofPred_eq]
  exact and_congr_right fun _ => and_congr_right fun hd => (AMECert.passes_iff n hd).symm
