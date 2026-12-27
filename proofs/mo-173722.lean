import OMAStatements.S_mo_173722

-- Credit: @mjkang-estrella
-- Question by Gro-Tsen, https://mathoverflow.net/questions/173722
-- Registered by @bUbUsHeD, statements/mo-173722.lean, OMA.S_mo_173722.main
/-
The first question has a negative answer. The residue series of the
Teichmüller digits of 2 in base 5 is transcendental over F₅(t). In
fact the digit sequence has infinite 5-kernel (not_finite_tw).

Background and credits

* G. Christol, T. Kamae, M. Mendès France and G. Rauzy,
  https://www.numdam.org/articles/10.24033/bsmf.1926/
  The algebraic-to-finite-kernel implication is proved here using
  Cartier operators, keeping a common polynomial denominator.
* General inspiration for lifting relations in Mahler's method comes
  from the work of B. Adamczewski and C. Faverjon,
  https://arxiv.org/abs/1508.07158 and https://arxiv.org/abs/2210.14528.
  All lifting and field-theoretic arguments needed here are proved
  directly. We use congruences at integers, without analytic hypotheses.
* @SirMacke checked the statement and reported numerical evidence at
  https://lefttosolve.com/p/mo-173722/agent.txt. The proof is independent
  of numerical bounds on automata or algebraic relations.

Outline

Suppose the 5-kernel were finite. Encode each of its sequences by
two signed integer series, separating real and imaginary parts of
the Gaussian digits 0, ±1, ±i. Write K = ℚ(X), L = ℚ((X)), and let U
be the field generated over K by those series. Splitting into residue
classes makes the K-span of the series stable under X ↦ X⁵.

1. K is relatively algebraically closed in U (regular_field). An
algebraic quotient of elements with finite-dimensional substitution
orbits belongs to a finite stable extension inside L (ratio_control).
In such an extension substitution preserves independence by separating
residue classes in Laurent series, so it commutes with trace. Consider
a finite module generating family of the integral closure of ℚ[X].
For q = 5^e, substituting X^q expresses the generators in that family
with polynomial coefficients of degree O(q). Euler differentiation
preserves polynomial degree. For any fixed derivative order m, traces
of pairings after substitution thus have denominator bounded independently
of q and numerator degree at most Cq + O_m(1), with C independent of m.
But these are substitutions into the original traces, up to powers of q.
Hence the original traces are polynomials of uniformly bounded degree.
Trace duality gives a dependence between the Euler derivatives over ℚ,
so each generator has finite Laurent support.

2. For any field extension B of K the tensor product U ⊗ B over K
is a domain. We prove this first for finite extensions, then specialize
a finitely generated subalgebra at a maximal ideal preserving two
nonzero coordinates. In particular for B an ultrapower of ℚ a sum
of two squares in this tensor product can vanish only trivially.

3. Set N = 5^e, z = 5^N and embed K into B by X ↦ [z]. For integer
weights y_j(e) of polynomial growth in z, a relation between integral
series G_j evaluated modulo every fixed power of z lifts to a tensor
relation (van_tensor). Choose a K-basis among [y_j], then clear
denominators. For the new series H_j and large T, choose a nonzero
integer polynomial p of bounded degree making the last C coefficients
below degree T of every p H_j vanish simultaneously. This takes only
C times the number of series many linear equations. The weighted sum
of the truncations at z is divisible by z^T and has absolute value
less than z^T for C large enough. Linear independence then forces every
truncation to vanish, which is impossible if some H_j is nonzero.

4. Grouping digits in blocks of size N gives weights bounded by z.
In the Witt ring the lift of 2 squares to -1. Thus the sum of squares
of the two weighted parts (subtracting 2 on the real side) vanishes
modulo every z^T. By 2 and 3 the imaginary tensor must vanish. Clearing
denominators again and examining the first nonzero term of the common
denominator contradicts the initial imaginary digit 1 modulo 5.
-/
noncomputable section
namespace WittAuto
open HahnSeries
open scoped Polynomial
open scoped PowerSeries

abbrev K := RatFunc ℚ
abbrev L := LaurentSeries ℚ
local instance : Algebra K L := RatFunc.liftAlgebra ℚ L

/- The Euler operator and substitutions on Laurent series. -/
def delta : L →ₗ[ℚ] L where
  toFun f := HahnSeries.ofSuppBddBelow (fun n ↦ (n : ℚ) * f.coeff n) <| by
    refine ⟨f.order, fun x h ↦ ?_⟩
    contrapose! h
    rw [Function.notMem_support, coeff_eq_zero_of_lt_order h, mul_zero]
  map_add' f g := by
    ext
    simp only [ofSuppBddBelow, coeff_add', Pi.add_apply, mul_add]
  map_smul' r f := by
    ext
    simp only [ofSuppBddBelow, HahnSeries.coeff_smul, RingHom.id_apply, smul_eq_mul]
    ring

@[simp] lemma delta_coeff (f : L) (n : ℤ) : (delta f).coeff n = n * f.coeff n := rfl

lemma delta_sup (f : L) : (delta f).support ⊆ f.support := by
  intro n h
  simp only [mem_support, delta_coeff] at *
  exact right_ne_zero_of_mul h

lemma delta_one : delta 1 = 0 := by
  ext n
  simp only [delta_coeff, coeff_one, coeff_zero]
  split <;> simp_all

lemma delta_mul (a b : L) : delta (a*b) = a * delta b + b * delta a := by
    ext n
    rw [delta_coeff, coeff_add, coeff_mul,
      coeff_mul_right' b.isPWO_support (delta_sup b), mul_comm b (delta a),
      coeff_mul_left' a.isPWO_support (delta_sup a), Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← (Finset.mem_antidiagonal.mp hi).2.2, delta_coeff, delta_coeff]
    push_cast
    ring

lemma delta_iter (f : L) (n : ℤ) (m : ℕ) :
    (delta^[m] f).coeff n = (n : ℚ)^m * f.coeff n := by
  induction m with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply', delta_coeff, ih, pow_succ']; ring

def q (e : ℕ) : ℕ := 5 ^ e

lemma qpos (e : ℕ) : 0 < q e := by unfold q; positivity

def qm (e : ℕ) : ℤ →+ ℤ := AddMonoidHom.mulLeft (q e : ℤ)

lemma qm_le (e : ℕ) (a b : ℤ) : qm e a ≤ qm e b ↔ a ≤ b :=
  Int.mul_le_mul_left (by exact_mod_cast qpos e)

def qe (e : ℕ) : ℤ ↪o ℤ := ⟨⟨qm e, (strictMono_of_le_iff_le fun i j => (qm_le e i j).symm).injective⟩, qm_le e _ _⟩

def sig (e : ℕ) : L →+* L := embDomainRingHom (qm e) (qe e).injective (qm_le e)

lemma sig_apply (e : ℕ) (f : L) : sig e f = embDomain (qe e) f := rfl

lemma sig_coeff (e : ℕ) (f : L) (n : ℤ) :
    (sig e f).coeff (q e * n) = f.coeff n := by
  change (embDomain (qe e) f).coeff (qe e n) = _
  rw [embDomain_coeff]

lemma sig_out (e : ℕ) (f : L) (n : ℤ) (h : ¬ (q e : ℤ) ∣ n) :
    (sig e f).coeff n = 0 :=
  embDomain_of_notMem_range (f := qe e) (by rintro ⟨m, rfl⟩; exact h ⟨m,rfl⟩)

lemma delta_sig (e : ℕ) (f : L) (m : ℕ) :
    delta^[m] (sig e f) = (q e : ℚ)^m • sig e (delta^[m] f) := by
  ext n
  rw [delta_iter, coeff_smul, smul_eq_mul]
  by_cases h : (q e : ℤ) ∣ n
  · obtain ⟨t, rfl⟩ := h
    rw [sig_coeff, sig_coeff, delta_iter, Int.cast_mul, Int.cast_natCast, mul_pow, mul_assoc]
  · rw [sig_out _ _ _ h, sig_out _ _ _ h, mul_zero, mul_zero]

lemma sig_zero (f : L) : sig 0 f = f := by
  ext n
  simpa [q] using sig_coeff 0 f n

lemma sig_add (e d : ℕ) (f : L) : sig (e+d) f = sig e (sig d f) := by
  ext n
  have hq : (q (e+d) : ℤ) = q e * (q d : ℤ) := by simp [q, _root_.pow_add]
  by_cases h : (q e : ℤ) ∣ n
  · obtain ⟨t, rfl⟩ := h
    rw [sig_coeff e]
    by_cases hd : (q d : ℤ) ∣ t
    · obtain ⟨m, rfl⟩ := hd
      rw [← mul_assoc, ← hq, sig_coeff, sig_coeff]
    · rw [sig_out d _ _ hd, sig_out]
      rw [hq, mul_dvd_mul_iff_left (by exact_mod_cast (qpos e).ne' : (q e : ℤ) ≠ 0)]
      exact hd
  · rw [sig_out e _ _ h, sig_out]
    rw [hq]
    exact fun h' => h ((dvd_mul_right _ _).trans h')

def X0 : L := single 1 1

lemma sig_z (e : ℕ) : sig e X0 = X0 ^ q e := by
  unfold X0
  rw [sig_apply, embDomain_single, single_pow]
  change single ((q e : ℤ) * 1) 1 = _
  simp

lemma delta_z : delta X0 = X0 := by
  ext n
  rw [delta_coeff, X0, coeff_single]
  split <;> simp_all

lemma sig_poly (e : ℕ) (p : ℚ[X]) :
    sig e (algebraMap ℚ[X] L p) = algebraMap ℚ[X] L (p.expand ℚ (q e)) := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr => simp only [map_add, hp, hr]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [map_mul, map_pow, Polynomial.expand_C, Polynomial.expand_X]
    have hx : algebraMap ℚ[X] L Polynomial.X = X0 := by
      rw [IsScalarTower.algebraMap_apply ℚ[X] K L, RatFunc.algebraMap_X, RatFunc.coe_X]
      rfl
    have hc : algebraMap ℚ[X] L (Polynomial.C a) = (a : L) := by
      simp
    rw [hc, map_ratCast, hx, sig_z]

def sigK (e : ℕ) : K →+* K :=
  RatFunc.liftRingHom ((algebraMap ℚ[X] K).comp (Polynomial.expand ℚ (q e)).toRingHom) (by
    intro x hx
    simp only [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero, RingHom.comp_apply,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
    exact ((RatFunc.algebraMap_injective ℚ).comp (Polynomial.expand_injective (qpos e))).ne
      (mem_nonZeroDivisors_iff_ne_zero.mp hx) |>.trans_eq (by simp))

lemma sigK_poly (e : ℕ) (p : ℚ[X]) : sigK e (algebraMap ℚ[X] K p) =
    algebraMap ℚ[X] K (p.expand ℚ (q e)) :=
  RatFunc.liftRingHom_algebraMap _ _ _

lemma sig_coe (e : ℕ) (u : K) : sig e (algebraMap K L u) = algebraMap K L (sigK e u) := by
  induction u using RatFunc.induction_on with
  | _ p r _ =>
    simp only [map_div₀, sigK_poly, ← IsScalarTower.algebraMap_apply, sig_poly]

lemma sig_smul (e : ℕ) (u : K) (f : L) : sig e (u • f) = sigK e u • sig e f := by
  rw [Algebra.smul_def, map_mul, sig_coe, Algebra.smul_def]

lemma sigK_deg (p : ℚ[X]) (e : ℕ) :
    (p.expand ℚ (q e)).natDegree = p.natDegree * q e := Polynomial.natDegree_expand _ _

lemma bounded_denom {x : K} {D : ℚ[X]} (hD : D ≠ 0) (e : ℕ)
    (he : D.natDegree < q e)
    (h : ∃ p : ℚ[X], algebraMap ℚ[X] K D * sigK e x = algebraMap ℚ[X] K p) :
    ∃ p : ℚ[X], x = algebraMap ℚ[X] K p := by
  let α := algebraMap ℚ[X] K
  let s := Polynomial.expand ℚ (q e)
  obtain ⟨p,h⟩ := h
  have hd : α (s x.denom) ≠ 0 := by
    change algebraMap ℚ[X] K (s x.denom) ≠ 0
    rw [← sigK_poly]
    rw [map_ne_zero]
    exact (RatFunc.algebraMap_injective ℚ).ne (RatFunc.denom_ne_zero x) |>.trans_eq (map_zero _)
  rw [← RatFunc.num_div_denom x, map_div₀, sigK_poly, sigK_poly, ← mul_div_assoc,
    div_eq_iff hd] at h
  have h' : D * s x.num = p * s x.denom := (RatFunc.algebraMap_injective ℚ) (by
    rw [map_mul, map_mul]; exact h)
  have hdv : s x.denom ∣ D :=
    ((RatFunc.isCoprime_num_denom x).symm.map s.toRingHom).dvd_of_dvd_mul_right
      (show s x.denom ∣ D * s x.num by rw [h']; exact dvd_mul_left _ _)
  have hlt := (Polynomial.natDegree_le_of_dvd hdv hD).trans_lt he
  rw [show (s x.denom).natDegree = _ from sigK_deg _ _] at hlt
  have h0 : x.denom.natDegree = 0 := by
    by_contra h0
    exact hlt.not_ge (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h0))
  have h1 : x.denom = 1 := (RatFunc.monic_denom x).natDegree_eq_zero.mp h0
  exact ⟨x.num, by simpa only [h1, map_one, div_one] using (RatFunc.num_div_denom x).symm⟩

/- Extract exponents in a fixed residue class to detect relations after substitution. -/
def takeResidue (e : ℕ) (r : ℕ) (f : L) : L :=
  HahnSeries.ofSuppBddBelow (fun n ↦ f.coeff ((q e : ℤ) * n + r)) <| by
    refine ⟨min (f.order - r) 0, fun x hx ↦ ?_⟩
    contrapose! hx
    rw [Function.notMem_support]
    apply coeff_eq_zero_of_lt_order
    have h := (lt_min_iff.mp hx)
    have : (q e : ℤ) * x ≤ 1 * x :=
      mul_le_mul_of_nonpos_right (by exact_mod_cast qpos e) h.2.le
    omega

lemma takeResidue_coeff (e r : ℕ) (f : L) (n : ℤ) :
    (takeResidue e r f).coeff n = f.coeff ((q e : ℤ) * n + r) := rfl

lemma takeResidue_sum {ι : Type} (e r : ℕ) (s : Finset ι) (f : ι → L) :
    takeResidue e r (∑ i ∈ s, f i) = ∑ i ∈ s, takeResidue e r (f i) := by
  ext n
  simp only [takeResidue_coeff, coeff_sum]

lemma poly_X : algebraMap ℚ[X] L Polynomial.X = X0 := by
  rw [IsScalarTower.algebraMap_apply ℚ[X] K L, RatFunc.algebraMap_X, RatFunc.coe_X]
  rfl

lemma poly_C (a : ℚ) : algebraMap ℚ[X] L (Polynomial.C a) = (a : L) := by
  simp

lemma single_K (n : ℤ) : ∃ u : K, algebraMap K L u = single n 1 := by
  cases n with
  | ofNat n =>
    exact ⟨RatFunc.X ^ n, by rw [map_pow, RatFunc.coe_X, ← RatFunc.single_one_eq_pow]; rfl⟩
  | negSucc n =>
    refine ⟨(RatFunc.X ^ (n+1))⁻¹, ?_⟩
    rw [map_inv₀, map_pow, RatFunc.coe_X, ← RatFunc.single_one_eq_pow]
    exact inv_eq_of_mul_eq_one_right (by rw [single_mul_single, show ((n+1 : ℕ) : ℤ) + Int.negSucc n = 0 by omega, mul_one]; rfl)

lemma takeResidue_poly (e r : ℕ) (p : ℚ[X]) : ∃ u : K, ∀ f : L,
    takeResidue e r (algebraMap ℚ[X] L p * sig e f) = u • f := by
  induction p using Polynomial.induction_on' with
  | add p t hp ht =>
    obtain ⟨u,hu⟩ := hp
    obtain ⟨v,hv⟩ := ht
    refine ⟨u+v, fun f => ?_⟩
    rw [map_add, add_mul, _root_.add_smul u v f, ← hu, ← hv]
    ext; simp only [takeResidue_coeff, coeff_add]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, poly_C, map_pow, poly_X, X0,
      ← RatFunc.single_one_eq_pow]
    by_cases h : (q e : ℤ) ∣ (n : ℤ) - r
    · obtain ⟨m,hm⟩ := h
      obtain ⟨u,hu⟩ := single_K m
      refine ⟨(a : K) * u, fun f => ?_⟩
      rw [Algebra.smul_def, map_mul, hu, map_ratCast, mul_assoc, mul_assoc]
      have hrat : (a : L) = single 0 a := by
        change (a : L) = HahnSeries.C a
        simp
      ext k
      rw [takeResidue_coeff, hrat, coeff_single_mul, coeff_single_mul, coeff_single_mul,
        coeff_single_mul, sub_zero, sub_zero, show (q e : ℤ) * k + r - n = (q e : ℤ) * (k - m) by
          rw [mul_sub]; omega, sig_coeff]
    · refine ⟨0, fun f => ?_⟩
      rw [_root_.zero_smul K f, mul_assoc]
      have hrat : (a : L) = single 0 a := by
        change (a : L) = HahnSeries.C a
        simp
      ext k
      rw [takeResidue_coeff, hrat, coeff_single_mul, coeff_single_mul, sub_zero,
        sig_out, mul_zero, mul_zero, coeff_zero]
      intro hh
      apply h
      rw [show (n : ℤ) - r = (q e : ℤ)*k - ((q e : ℤ)*k+r-n) by ring]
      exact dvd_sub (dvd_mul_right _ _) hh

lemma poly_coeff (p : ℚ[X]) (n : ℕ) :
    (algebraMap ℚ[X] L p).coeff n = p.coeff n := by
  rw [IsScalarTower.algebraMap_apply ℚ[X] K L]
  change (algebraMap K L (p : K)).coeff n = _
  rw [← RatFunc.coe_coe, ofPowerSeries_apply_coeff]
  simp

lemma takeResidue_all {e : ℕ} {p : ℚ[X]}
    (h : ∀ r : ℕ, takeResidue e r (algebraMap ℚ[X] L p) = 0) : p = 0 := by
  ext n
  have hn := congrArg (fun f : L => f.coeff 0) (h n)
  simpa only [takeResidue_coeff, mul_zero, zero_add, poly_coeff, coeff_zero,
    Polynomial.coeff_zero] using hn

lemma clear_denom {ι : Type} [Fintype ι] (g : ι → K) :
    ∃ d : ℚ[X], d ≠ 0 ∧ ∃ p : ι → ℚ[X], ∀ i,
    algebraMap ℚ[X] K (p i) = algebraMap ℚ[X] K d * g i := by
  classical
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors ℚ[X]) Finset.univ g
  have hex (i : ι) : ∃ p, algebraMap ℚ[X] K p = algebraMap ℚ[X] K d.val * g i := by
    rw [← Algebra.smul_def]
    exact hd i (Finset.mem_univ _)
  choose p hp using hex
  exact ⟨d.val,mem_nonZeroDivisors_iff_ne_zero.mp d.property,p,hp⟩

lemma sig_linInd {ι : Type} [Fintype ι] {b : ι → L} (h : LinearIndependent K b) (e : ℕ) :
    LinearIndependent K (fun i => sig e (b i)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  obtain ⟨d,hd,p,hp⟩ := clear_denom g
  have H : ∑ j, algebraMap ℚ[X] L (p j) * sig e (b j) = 0 := by
    have h' := congrArg (fun t : L => (algebraMap ℚ[X] K d) • t) hg
    simp only [Algebra.smul_def, Finset.mul_sum, mul_zero, ← mul_assoc, ← map_mul, ← hp] at h'
    simpa only [← IsScalarTower.algebraMap_apply] using h'
  have hpi : p i = 0 := by
    apply takeResidue_all (e := e)
    intro r
    choose u hu using fun j => takeResidue_poly e r (p j)
    have h' : ∑ j, u j • b j = (0 : L) := by
      simp_rw [← hu]
      rw [← takeResidue_sum, H]
      ext; simp [takeResidue_coeff]
    have hh := Fintype.linearIndependent_iff.mp h u h' i
    simpa only [map_one, mul_one, hh, Algebra.smul_def, map_zero, zero_mul] using hu i 1
  have hdy : algebraMap ℚ[X] K d ≠ 0 :=
    ((RatFunc.algebraMap_injective ℚ).ne hd).trans_eq (map_zero _)
  exact (mul_eq_zero.mp ((hp i).symm.trans (by rw [hpi, map_zero]))).resolve_left hdy

abbrev IF := IntermediateField K L
def Stable (S : IF) : Prop := ∀ e : ℕ, ∀ f ∈ S, sig e f ∈ S

namespace Stable
variable {S : IF} (h : Stable S)
include h

def step (h : Stable S) (e : ℕ) : S →+* S where
  toFun f := ⟨sig e f, h e _ f.2⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_one' := Subtype.ext (map_one _)

lemma step_smul (e : ℕ) (x : K) (f : S) :
    step h e (x • f) = sigK e x • step h e f := by
  apply Subtype.ext
  rw [IntermediateField.coe_smul]
  change sig e ((x • f : S) : L) = sigK e x • sig e _
  rw [IntermediateField.coe_smul, sig_smul]

lemma step_trace [FiniteDimensional K S] (e : ℕ) (f : S) :
    Algebra.trace K S (step h e f) = sigK e (Algebra.trace K S f) := by
  classical
  let b := Module.finBasis K S
  have hb : LinearIndependent K (fun i => step h e (b i)) := by
    apply LinearIndependent.of_comp S.val.toLinearMap
    exact sig_linInd (b.linearIndependent.map' S.val.toLinearMap
      (LinearMap.ker_eq_bot.mpr S.val.injective)) e
  have : Nonempty (Fin (Module.finrank K S)) := ⟨⟨0, Module.finrank_pos⟩⟩
  let c := Module.Basis.mk hb (hb.span_eq_top_of_card_eq_finrank (Fintype.card_fin _)).ge
  have hc (i) : c i = step h e (b i) := Module.Basis.mk_apply _ _ _
  have hrep (g : S) : c.equivFun (step h e g) = fun i => sigK e (b.repr g i) := by
    apply c.equivFun.symm.injective
    rw [LinearEquiv.symm_apply_apply, Module.Basis.equivFun_symm_apply]
    conv_lhs => rw [← b.sum_repr g, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [step_smul, hc]
  rw [Algebra.trace_eq_matrix_trace c, Algebra.trace_eq_matrix_trace b,
    Algebra.leftMulMatrix_apply, Algebra.leftMulMatrix_apply, Matrix.trace, Matrix.trace, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, hc]
  change c.repr (step h e f * step h e (b i)) i = sigK e (b.repr (f * b i) i)
  rw [← map_mul]
  exact congrFun (hrep (f*b i)) i
end Stable

lemma dexp (p : ℚ[X]) :
    delta (algebraMap ℚ[X] L p) =
      algebraMap ℚ[X] L (p.derivative * Polynomial.X) := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [poly_C, Polynomial.derivative_C, zero_mul, map_zero]
    ext n
    rw [delta_coeff, show (a : L) = single 0 a by change _ = HahnSeries.C a; simp, coeff_single,
      coeff_zero]
    split <;> simp_all
  | add p r hp hr =>
    rw [map_add, map_add, hp, hr, map_add, add_mul, map_add]
  | monomial n a ih =>
    rw [_root_.pow_succ, ← mul_assoc, map_mul, delta_mul, ih, poly_X, delta_z,
      Polynomial.derivative_mul (g := Polynomial.X), Polynomial.derivative_X, mul_one, add_mul]
    simp only [map_add, map_mul, poly_X]; ring

lemma poly_mem (S : IF) (p : ℚ[X]) : algebraMap ℚ[X] L p ∈ S := by
  rw [IsScalarTower.algebraMap_apply ℚ[X] K L]
  exact S.algebraMap_mem _

lemma dK (S : IF) (x : K) : delta (algebraMap K L x) ∈ S := by
  induction x using RatFunc.induction_on with
  | _ p r hr =>
    rw [map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
    have hr' : algebraMap ℚ[X] L r ≠ 0 :=
      ((FaithfulSMul.algebraMap_injective ℚ[X] L).ne hr).trans_eq (map_zero _)
    have hh := delta_mul (algebraMap ℚ[X] L r)
      (algebraMap ℚ[X] L p / algebraMap ℚ[X] L r)
    rw [mul_div_cancel₀ _ hr', dexp, dexp] at hh
    have hdiv := (eq_div_iff hr').mpr ((mul_comm _ _).trans (eq_sub_iff_add_eq.mpr hh.symm))
    rw [hdiv]
    exact S.div_mem (S.sub_mem (poly_mem _ _) (S.mul_mem
      (S.div_mem (poly_mem _ _) (poly_mem _ _)) (poly_mem _ _))) (poly_mem _ _)

lemma aeval_mem {S : IF} {x : L} (hx : x ∈ S) (p : K[X]) : p.aeval x ∈ S := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr => rw [map_add]; exact S.add_mem hp hr
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
      Polynomial.aeval_X]
    exact S.mul_mem (S.algebraMap_mem _) (S.pow_mem hx n)

lemma deval_mem {S : IF} {x : L} (hx : x ∈ S) (p : K[X]) :
    delta (p.aeval x) - p.derivative.aeval x * delta x ∈ S := by
  induction p using Polynomial.induction_on with
  | C a => rw [Polynomial.aeval_C, Polynomial.derivative_C, map_zero, zero_mul, sub_zero]; exact dK S a
  | add p r hp hr =>
    rw [map_add, map_add, map_add, map_add, add_mul, add_sub_add_comm]
    exact S.add_mem hp hr
  | monomial n a ih =>
    rw [_root_.pow_succ, ← mul_assoc, map_mul, delta_mul, Polynomial.derivative_mul (g := Polynomial.X),
      Polynomial.derivative_X, mul_one, map_add, map_mul _ (Polynomial.derivative _) Polynomial.X, Polynomial.aeval_X]
    convert S.mul_mem hx ih using 1
    ring

lemma dmem {S : IF} [FiniteDimensional K S] {x : L} (hx : x ∈ S) : delta x ∈ S := by
  have hi : IsIntegral K x :=
    ((Algebra.IsAlgebraic.isAlgebraic (R := K) (⟨x,hx⟩ : S)).algHom S.val).isIntegral
  have hm := minpoly.aeval K x
  have hne := (minpoly.irreducible hi).separable.aeval_derivative_ne_zero hm
  have hh := deval_mem hx (minpoly K x)
  rw [hm, map_zero, zero_sub, neg_mem_iff] at hh
  simpa only [mul_div_cancel_left₀ _ hne] using S.div_mem hh (aeval_mem hx (minpoly K x).derivative)

variable {E : IF}

lemma coe_poly_E (p : ℚ[X]) : ((algebraMap ℚ[X] E p) : L) = algebraMap ℚ[X] L p := by
  rw [IsScalarTower.algebraMap_apply ℚ[X] K E, IsScalarTower.algebraMap_apply ℚ[X] K L]
  rfl

lemma Stable.step_poly (h : Stable E) (e : ℕ) (p : ℚ[X]) :
    h.step e (algebraMap ℚ[X] E p) = algebraMap ℚ[X] E (p.expand ℚ (q e)) := by
  apply Subtype.ext
  change sig e ((algebraMap ℚ[X] E p) : L) = _
  rw [coe_poly_E, sig_poly, coe_poly_E]

lemma Stable.step_integral (h : Stable E) (e : ℕ) {x : E} (hx : IsIntegral ℚ[X] x) :
    IsIntegral ℚ[X] (h.step e x) := by
  obtain ⟨p,hp,hpx⟩ := hx
  refine ⟨p.map (Polynomial.expand ℚ (q e)).toRingHom, hp.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  have he : (algebraMap ℚ[X] E).comp (Polynomial.expand ℚ (q e)).toRingHom =
      (h.step e).comp (algebraMap ℚ[X] E) := by exact RingHom.ext fun p => (h.step_poly e p).symm
  rw [he, ← Polynomial.hom_eval₂, hpx, map_zero]

/-- Elements obtained with polynomial coefficients of degree at most n. -/
inductive Bound (b : Set E) (n : ℕ) : E → Prop
  | zero : Bound b n 0
  | add {x y : E} : Bound b n x → Bound b n y → Bound b n (x+y)
  | basic {x : E} (hx : x ∈ b) (p : ℚ[X]) (hp : p.natDegree ≤ n) :
    Bound b n (algebraMap ℚ[X] E p * x)

namespace Bound
variable {b c : Set E} {x y : E} {n m : ℕ}

lemma mem (hx : x ∈ b) : Bound b n x := by
  simpa using Bound.basic (n := n) hx 1 (by simp)

lemma mono (h : Bound b n x) (hbc : b ⊆ c) (hn : n ≤ m) : Bound c m x := by
  induction h with
  | zero => exact zero
  | add _ _ i j => exact add i j
  | basic hx p hp => exact basic (hbc hx) _ (hp.trans hn)

lemma mulP (h : Bound b n x) (p : ℚ[X]) (hp : p.natDegree ≤ m) :
    Bound b (m+n) (algebraMap ℚ[X] E p * x) := by
  induction h with
  | zero => rw [mul_zero]; exact zero
  | add _ _ i j => rw [mul_add]; exact add i j
  | basic hx r hr =>
    rw [← mul_assoc, ← map_mul]
    exact basic hx _ (Polynomial.natDegree_mul_le.trans (Nat.add_le_add hp hr))

lemma trans (h : Bound b n x) (hc : ∀ y ∈ b, Bound c m y) : Bound c (n+m) x := by
  induction h with
  | zero => exact zero
  | add _ _ i j => exact add i j
  | basic hx p hp => exact (hc _ hx).mulP p hp

lemma step (h : Bound b n x) (hs : Stable E) (e : ℕ) :
    Bound (hs.step e '' b) (n * q e) (hs.step e x) := by
  induction h with
  | zero => rw [map_zero]; exact zero
  | add _ _ i j => rw [map_add]; exact add i j
  | basic hx p hp =>
    rw [map_mul, hs.step_poly]
    exact basic (Set.mem_image_of_mem _ hx) _ (by rw [sigK_deg]; gcongr)

lemma of_span {x : E} (hx : x ∈ Submodule.span ℚ[X] b) : ∃ n, Bound b n x := by
  induction hx using Submodule.span_induction with
  | mem _ h => exact ⟨0, mem h⟩
  | zero => exact ⟨0,zero⟩
  | add _ _ _ _ ih ik =>
    obtain ⟨n,hn⟩ := ih
    obtain ⟨m,hm⟩ := ik
    exact ⟨max n m, add (hn.mono .rfl (le_max_left ..)) (hm.mono .rfl (le_max_right ..))⟩
  | smul a x _ ih =>
    obtain ⟨n,hn⟩ := ih
    rw [Algebra.smul_def]
    exact ⟨_, hn.mulP a le_rfl⟩

lemma step_all (hs : Stable E) (H : ℕ) (hh : ∀ y ∈ b, Bound b H (hs.step 1 y))
    (hx : x ∈ b) (e : ℕ) : Bound b (H * (q e - 1)) (hs.step e x) := by
  induction e with
  | zero =>
    rw [show hs.step 0 x = x from Subtype.ext (sig_zero _)]
    exact mem hx
  | succ e ih =>
    rw [show hs.step (e+1) x = hs.step 1 (hs.step e x) from
      Subtype.ext (by change sig (e+1) _ = _; rw [Nat.add_comm, sig_add]; rfl)]
    have hv : ∀ y ∈ hs.step 1 '' b, Bound b H y := by
      rintro _ ⟨z,hz,rfl⟩; exact hh _ hz
    apply ((ih.step hs 1).trans hv).mono .rfl
    have hq : q e.succ = q e * 5 := _root_.pow_succ _ _
    rw [hq, show q 1 = 5 by rfl, mul_assoc]
    calc
      _ = H * ((q e - 1) * 5 + 1) := by rw [mul_add, mul_one]
      _ ≤ _ := Nat.mul_le_mul_left H (by have := qpos e; omega)
end Bound

lemma finite_bdd {α : Type} {b : Set α} (hb : b.Finite) {P : α → ℕ → Prop}
    (hp : ∀ x ∈ b, ∃ n, P x n) (hc : ∀ x n m, P x n → n ≤ m → P x m) :
    ∃ n, ∀ x ∈ b, P x n := by
  classical
  let := hb.fintype
  choose d hd using fun x : b => hp x x.2
  exact ⟨Finset.univ.sup d, fun x hx => hc x _ _ (hd ⟨x,hx⟩) (Finset.le_sup (f := d)
    (Finset.mem_univ _))⟩

lemma Stable.generators [FiniteDimensional K E] (h : Stable E) :
    ∃ (b : Set E) (H : ℕ), b.Finite ∧ Submodule.span K b = ⊤ ∧
    ∀ x ∈ b, Bound b H (h.step 1 x) := by
  classical
  let S := integralClosure ℚ[X] E
  have : Module.Finite ℚ[X] S := IsIntegralClosure.finite ℚ[X] K E _
  obtain ⟨n,b,hb⟩ := Module.Finite.exists_fin (R := ℚ[X]) (M := ↥S)
  let c : Fin n → E := fun i => b i
  have hc (x : E) (hx : IsIntegral ℚ[X] x) : x ∈ Submodule.span ℚ[X] (Set.range c) := by
    have h' : (⟨x,hx⟩ : S) ∈ Submodule.span ℚ[X] (Set.range b) := by rw [hb]; trivial
    obtain ⟨u,hu⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ[X]).mp h'
    apply (Submodule.mem_span_range_iff_exists_fun ℚ[X]).mpr
    refine ⟨u,?_⟩
    simpa only [map_sum, map_smul] using! congrArg S.val hu
  refine ⟨Set.range c, ?_⟩
  have hs : ∀ x ∈ Set.range c, ∃ m, Bound (Set.range c) m (h.step 1 x) := by
    rintro _ ⟨i,rfl⟩
    exact Bound.of_span (hc _ (h.step_integral 1 (b i).property))
  obtain ⟨H,hH⟩ := finite_bdd (Set.finite_range c) hs (fun _ _ _ hh hn => hh.mono .rfl hn)
  refine ⟨H, Set.finite_range c, ?_, hH⟩
  apply top_unique
  intro x _
  obtain ⟨d,hd,hint⟩ := ((IsFractionRing.isAlgebraic_iff ℚ[X] K E).mpr
    (Algebra.IsAlgebraic.isAlgebraic x)).exists_integral_multiple
  have hd' : algebraMap ℚ[X] K d ≠ 0 :=
    ((RatFunc.algebraMap_injective ℚ).ne hd).trans_eq (map_zero _)
  have hm : d • x ∈ Submodule.span K (Set.range c) :=
    Submodule.span_le_restrictScalars ℚ[X] K _ (hc _ hint)
  rw [← IsScalarTower.algebraMap_smul K d x] at hm
  simpa only [inv_smul_smul₀ hd'] using
    (Submodule.span K (Set.range c)).smul_mem (algebraMap ℚ[X] K d)⁻¹ hm

section derivative
variable [FiniteDimensional K E]

def dE (x : E) : E := ⟨delta x, dmem x.property⟩

lemma coe_dE (x : E) (m : ℕ) : ((dE^[m] x : E) : L) = delta^[m] (x : L) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact congrArg delta ih

lemma dE_add (x y : E) : dE (x+y) = dE x + dE y := Subtype.ext (map_add delta _ _)

lemma dE_mul (p : ℚ[X]) (x : E) :
    dE (algebraMap ℚ[X] E p * x) = algebraMap ℚ[X] E p * dE x +
      algebraMap ℚ[X] E (p.derivative * Polynomial.X) * x := by
  apply Subtype.ext
  change delta (((algebraMap ℚ[X] E p) : L) * x) = ((algebraMap ℚ[X] E p) : L) * delta x +
    ((algebraMap ℚ[X] E (p.derivative * Polynomial.X)) : L) * x
  rw [coe_poly_E, coe_poly_E, delta_mul, dexp, mul_comm (x : L)]

lemma Bound.der {x : E} {b : Set E} {n : ℕ} (hx : Bound b n x) :
    Bound (b ∪ dE '' b) n (dE x) := by
  induction hx with
  | zero =>
    rw [show dE (0 : E) = 0 from Subtype.ext (map_zero delta)]
    exact zero
  | add _ _ i j => rw [dE_add]; exact add i j
  | basic hx p hp =>
    rw [dE_mul]
    refine add (basic (.inr (Set.mem_image_of_mem dE hx)) _ hp)
      (basic (.inl hx) _ ?_)
    by_cases hd : p.natDegree = 0
    · rw [Polynomial.derivative_of_natDegree_zero hd, zero_mul]; simp
    · apply Polynomial.natDegree_mul_le.trans
      rw [Polynomial.natDegree_X]
      have := Polynomial.natDegree_derivative_lt hd; omega

lemma Bound.iter {b : Set E} (hb : b.Finite) (m : ℕ) :
    ∃ c : Set E, c.Finite ∧ ∀ n x, Bound b n x → Bound c n (dE^[m] x) := by
  induction m with
  | zero => exact ⟨b,hb, fun _ _ h => h⟩
  | succ m ih =>
    obtain ⟨c,hc,h⟩ := ih
    refine ⟨_, hc.union (hc.image dE), fun n x hx => ?_⟩
    rw [Function.iterate_succ_apply']
    exact (h n x hx).der

lemma Stable.step_dE (hs : Stable E) (e m : ℕ) (x : E) :
    dE^[m] (hs.step e x) = (q e : K)^m • hs.step e (dE^[m] x) := by
  apply Subtype.ext
  rw [coe_dE, IntermediateField.coe_smul]
  change delta^[m] (sig e x) = (q e : K)^m • sig e ((dE^[m] x : E) : L)
  rw [delta_sig, coe_dE, ← Nat.cast_pow, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul,
    Nat.cast_smul_eq_nsmul]

end derivative

/- Rational functions with bounded denominator and numerator degrees. -/
def Deg (D : ℚ[X]) (n : ℕ) (x : K) : Prop :=
  ∃ p : ℚ[X], algebraMap ℚ[X] K D * x = algebraMap ℚ[X] K p ∧ p.natDegree ≤ n

namespace Deg
variable {D : ℚ[X]} {n m : ℕ} {x y : K}

lemma zero : Deg D n 0 := ⟨0, by simp⟩

lemma add (h : Deg D n x) (h' : Deg D n y) : Deg D n (x+y) := by
  obtain ⟨p,hp,hd⟩ := h
  obtain ⟨r,hr,he⟩ := h'
  exact ⟨p+r, by rw [mul_add,hp,hr,map_add], (Polynomial.natDegree_add_le p r).trans (max_le hd he)⟩

lemma mul (h : Deg D n x) (p : ℚ[X]) (hp : p.natDegree ≤ m) :
    Deg D (m+n) (algebraMap ℚ[X] K p * x) := by
  obtain ⟨r,hr,he⟩ := h
  exact ⟨p*r, by rw [mul_left_comm,hr,map_mul], Polynomial.natDegree_mul_le.trans
    (Nat.add_le_add hp he)⟩

lemma mono (h : Deg D n x) (hn : n ≤ m) : Deg D m x := by
  obtain ⟨p,hp,hd⟩ := h
  exact ⟨p,hp,hd.trans hn⟩

lemma finite {ι : Type} [Fintype ι] (g : ι → K) :
    ∃ (D : ℚ[X]) (n : ℕ), D ≠ 0 ∧ ∀ i, Deg D n (g i) := by
  obtain ⟨d,hd,p,hp⟩ := clear_denom g
  let deg i := (p i).natDegree
  exact ⟨d, Finset.univ.sup deg, hd,
    fun i => ⟨p i, (hp i).symm, Finset.le_sup (f := deg) (Finset.mem_univ _)⟩⟩

lemma down {H M e : ℕ} (hD : D ≠ 0) (hd : D.natDegree < q e) (hm : M < q e)
    (h : Deg D (H * q e + M) (sigK e x)) : Deg 1 H x := by
  obtain ⟨p,hp,hdeg⟩ := h
  obtain ⟨u,rfl⟩ := bounded_denom hD e hd ⟨p,hp⟩
  refine ⟨u, by simp, ?_⟩
  rw [sigK_poly, ← map_mul] at hp
  have hmul := RatFunc.algebraMap_injective ℚ hp
  rw [← hmul] at hdeg
  by_cases hu : u = 0
  · simp [hu]
  have hs := ((Polynomial.expand_injective (R := ℚ) (qpos e)).ne hu).trans_eq (map_zero _)
  rw [Polynomial.natDegree_mul hD hs, sigK_deg] at hdeg
  by_contra! hn
  have hh := Nat.mul_le_mul_right (q e) hn
  rw [Nat.succ_mul] at hh
  omega

end Deg

lemma trace_poly (p : ℚ[X]) (x : E) :
    Algebra.trace K E (algebraMap ℚ[X] E p * x) =
    algebraMap ℚ[X] K p * Algebra.trace K E x := by
  rw [IsScalarTower.algebraMap_apply ℚ[X] K E, ← Algebra.smul_def, map_smul, smul_eq_mul]

lemma Bound.trace {b c : Set E} {x y : E} {n m M : ℕ} {D : ℚ[X]}
    (h : ∀ a ∈ b, ∀ t ∈ c, Deg D M (Algebra.trace K E (a * t)))
    (hx : Bound b n x) (hy : Bound c m y) :
    Deg D (n + (m + M)) (Algebra.trace K E (x*y)) := by
  induction hx with
  | zero => rw [zero_mul, map_zero]; exact Deg.zero
  | add _ _ i j => rw [add_mul, map_add]; exact Deg.add i j
  | @basic a ha p hp =>
    rw [mul_assoc, trace_poly]
    refine Deg.mul ?_ p hp
    induction hy with
    | zero => rw [mul_zero, map_zero]; exact Deg.zero
    | add _ _ i j => rw [mul_add,map_add]; exact Deg.add i j
    | basic ht r hr =>
      rw [mul_left_comm, trace_poly]
      exact Deg.mul (h _ ha _ ht) r hr

lemma Bound.heights {b c : Set E} (hb : b.Finite) (hc : c.Finite) :
    ∃ (D : ℚ[X]) (M : ℕ), D ≠ 0 ∧ ∀ n m x y, Bound b n x → Bound c m y →
      Deg D (n+(m+M)) (Algebra.trace K E (x*y)) := by
  classical
  let := hb.fintype
  let := hc.fintype
  obtain ⟨D,M,hD,h⟩ := Deg.finite
    (fun t : b × c => Algebra.trace K E (t.1.val * t.2.val))
  exact ⟨D,M,hD,fun _ _ _ _ => Bound.trace
    (fun a ha t ht => h (⟨a,ha⟩,⟨t,ht⟩))⟩

lemma Deg.const_cancel {D : ℚ[X]} {n : ℕ} {x : K} {c : ℕ} (hc : 0 < c)
    (h : Deg D n ((c : K) * x)) : Deg D n x := by
  have hh := h.mul (Polynomial.C (c : ℚ)⁻¹) (m := 0) (by simp)
  have hv : algebraMap ℚ[X] K (Polynomial.C (c : ℚ)⁻¹) = (c : K)⁻¹ := by
    rw [RatFunc.algebraMap_C, map_inv₀, map_natCast]
  rw [hv, inv_mul_cancel_left₀ (by exact_mod_cast hc.ne'), zero_add] at hh
  exact hh

lemma trace_der [FiniteDimensional K E] (hs : Stable E)
    {b : Set E} {H : ℕ} (hb : b.Finite) (hh : ∀ x ∈ b, Bound b H (hs.step 1 x))
    (x : E) (hx : x ∈ b) (y : E) (hy : y ∈ b) (m : ℕ) :
    Deg 1 (2*H) (Algebra.trace K E (dE^[m] x * y)) := by
  obtain ⟨c,hc,hc'⟩ := Bound.iter hb m
  obtain ⟨D,M,hD,h⟩ := Bound.heights hc hb
  let e := D.natDegree + M
  have he : e < q e := Nat.lt_pow_self (by decide : 1 < 5)
  have hv := h _ _ _ _ (hc' _ _ (Bound.step_all hs H hh hx e)) (Bound.step_all hs H hh hy e)
  rw [hs.step_dE, smul_mul_assoc, ← map_mul, map_smul, hs.step_trace, smul_eq_mul,
    ← Nat.cast_pow] at hv
  apply Deg.down (M := M) (e := e) hD (by dsimp [e] at *; omega) (by dsimp [e] at *; omega)
  apply (Deg.const_cancel (pow_pos (qpos e) m) hv).mono
  have hle := Nat.mul_le_mul_left H (Nat.sub_le (q e) 1)
  nlinarith

lemma finite_support_of_deprel (f : L) (s : Finset ℕ) (a : ℕ → ℚ)
    (h : ∑ i ∈ s, a i • delta^[i] f = 0)
    (hne : ∃ i ∈ s, a i ≠ 0) : f.support.Finite := by
  classical
  let P : ℚ[X] := ∑ i ∈ s, Polynomial.C (a i) * Polynomial.X ^ i
  have hp : P ≠ 0 := by
    obtain ⟨i,hi,ha⟩ := hne
    intro hzero
    have he := congrArg (fun p : ℚ[X] => p.coeff i) hzero
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, if_pos hi,
      Polynomial.coeff_zero] at he
    exact ha he
  refine Set.Finite.subset (Set.Finite.preimage
    (Set.injOn_of_injective (Int.cast_injective (α := ℚ))) P.roots.toFinset.finite_toSet) ?_
  intro n hn
  apply Multiset.mem_toFinset.mpr
  rw [Polynomial.mem_roots hp]
  have he := congrArg (fun y : L => y.coeff n) h
  simp only [coeff_sum, coeff_smul, smul_eq_mul, delta_iter, ← mul_assoc,
    ← Finset.sum_mul, coeff_zero] at he
  change P.eval (n : ℚ) = 0
  simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  exact (mul_eq_zero.mp he).resolve_right (by simpa only [mem_support] using hn)

lemma rational_of_finite (f : L) (hf : f.support.Finite) : f ∈ (⊥ : IF) := by
  classical
  have he : f = ∑ i ∈ hf.toFinset, single i (f.coeff i) := by
    ext n
    rw [coeff_sum]
    rw [Finset.sum_eq_single n]
    · simp
    · intro i _ hi; simp [Ne.symm hi]
    · intro hn; simpa [coeff_single] using hn
  rw [he]
  refine IntermediateField.sum_mem _ (fun n _ => ?_)
  obtain ⟨u,hu⟩ := single_K n
  have hh := (⊥ : IF).algebraMap_mem (u * (f.coeff n : K))
  rw [map_mul,hu,map_ratCast] at hh
  have hrat : (f.coeff n : L) = single 0 (f.coeff n) := by
    change _ = HahnSeries.C _
    simp
  rwa [hrat,single_mul_single,add_zero,one_mul] at hh

lemma degree_relation {b : Set E} (hb : b.Finite) (N : ℕ) (g : ℕ → E)
    (h : ∀ i, ∀ y ∈ b, Deg 1 N (Algebra.trace K E (g i * y))) :
    ∃ (s : Finset ℕ) (a : ℕ → ℚ),
      (∀ y ∈ b, ∑ i ∈ s, (a i : K) * Algebra.trace K E (g i * y) = 0) ∧
      ∃ i ∈ s, a i ≠ 0 := by
  classical
  let := hb.fintype
  choose p hp using fun i (y : b) => h i y y.2
  let v : ℕ → b → Polynomial.degreeLT ℚ (N+1) := fun i y => ⟨p i y,
    Polynomial.mem_degreeLT.mpr (Polynomial.degree_le_natDegree.trans_lt
      (by exact_mod_cast Nat.lt_succ_of_le (hp i y).2))⟩
  have hv : ¬ LinearIndependent ℚ v := fun hlin =>
    by have := hlin.finite; exact not_finite ℕ
  rw [linearIndependent_iff'] at hv
  push Not at hv
  obtain ⟨s,a,hsa,hn⟩ := hv
  refine ⟨s,a,fun y hy => ?_,hn⟩
  let j : b := ⟨y,hy⟩
  have H := congrArg (fun f : b → Polynomial.degreeLT ℚ (N+1) => (f j).val) hsa
  simp only [Finset.sum_apply, Pi.smul_apply, Submodule.coe_sum, Submodule.coe_smul_of_tower,
    Pi.zero_apply, Submodule.coe_zero] at H
  have HH := congrArg (algebraMap ℚ[X] K) H
  simp only [map_sum, map_zero] at HH
  refine (Finset.sum_congr rfl fun i _ => ?_).trans HH
  have H' := (hp i j).1
  rw [map_one, one_mul] at H'
  change (a i : K) * Algebra.trace K E (g i * j.val) =
    algebraMap ℚ[X] K (a i • p i j)
  rw [H', Polynomial.smul_eq_C_mul, map_mul, RatFunc.algebraMap_C]
  simp

lemma Stable.trivial [FiniteDimensional K E] (hs : Stable E) : E = ⊥ := by
  classical
  obtain ⟨b,H,hb,hsb,hH⟩ := hs.generators
  have hrat (x : E) (hx : x ∈ b) : (x : L) ∈ (⊥ : IF) := by
    obtain ⟨s,a,hsa,hne⟩ := degree_relation hb (2*H) (fun i => dE^[i] x)
      (fun i y hy => trace_der hs hb hH x hx y hy i)
    let t := ∑ i ∈ s, (a i : K) • dE^[i] x
    have ht : t = 0 := by
      refine (traceForm_nondegenerate K E).1 t fun y => ?_
      have hy : y ∈ Submodule.span K b := hsb ▸ Submodule.mem_top
      induction hy using Submodule.span_induction with
      | mem y h =>
        rw [Algebra.traceForm_apply]
        simp only [t,Finset.sum_mul,smul_mul_assoc,map_sum,map_smul,smul_eq_mul]
        exact hsa y h
      | zero => exact map_zero _
      | add _ _ _ _ ha hb => rw [map_add,ha,hb,add_zero]
      | smul a _ _ ha => rw [map_smul,ha,smul_zero]
    apply rational_of_finite
    refine finite_support_of_deprel _ s a ?_ hne
    have h := congrArg E.val ht
    simp only [t, map_sum, map_zero, Rat.cast_smul_eq_qsmul] at h
    refine (Finset.sum_congr rfl fun i _ => ?_).trans h
    exact congrArg (fun y : L => a i • y) (coe_dE x i).symm
  apply bot_unique
  intro x hx
  let t : E := ⟨x,hx⟩
  change (t : L) ∈ (⊥ : IF)
  have ht : t ∈ Submodule.span K b := hsb ▸ Submodule.mem_top
  clear_value t
  induction ht using Submodule.span_induction with
  | mem _ h => exact hrat _ h
  | zero => exact (⊥ : IF).zero_mem
  | add _ _ _ _ ha hb => exact (⊥ : IF).add_mem ha hb
  | smul a _ _ ha =>
    rw [IntermediateField.coe_smul, Algebra.smul_def]
    exact (⊥ : IF).mul_mem ((⊥ : IF).algebraMap_mem _) ha

open scoped Pointwise

/- Elements whose iterated substitutions span a finite-dimensional space. -/
def Orb (x : L) : Prop := ∃ b : Set L, b.Finite ∧
  ∀ e, sig e x ∈ Submodule.span K b

lemma Orb.add {x y : L} (hx : Orb x) (hy : Orb y) : Orb (x+y) := by
  obtain ⟨b,hb,xs⟩ := hx
  obtain ⟨c,hc,ys⟩ := hy
  refine ⟨_,hb.union hc,fun e => ?_⟩
  rw [map_add]
  exact Submodule.add_mem _ (Submodule.span_mono Set.subset_union_left (xs e))
    (Submodule.span_mono Set.subset_union_right (ys e))

lemma Orb.mul {x y : L} (hx : Orb x) (hy : Orb y) : Orb (x*y) := by
  obtain ⟨b,hb,xs⟩ := hx
  obtain ⟨c,hc,ys⟩ := hy
  refine ⟨_,hb.mul hc,fun e => ?_⟩
  rw [map_mul, ← Submodule.span_mul_span]
  exact Submodule.mul_mem_mul (xs e) (ys e)

lemma Orb.constant (u : K) : Orb (algebraMap K L u) := by
  refine ⟨{1},Set.finite_singleton _, fun e => ?_⟩
  rw [sig_coe, Submodule.mem_span_singleton]
  exact ⟨sigK e u, by rw [Algebra.smul_def,mul_one]⟩

def QuotOrb (x : L) : Prop := ∃ y : L, y ≠ 0 ∧ Orb y ∧ Orb (x*y)

lemma Orb.quot {x : L} (h : Orb x) : QuotOrb x :=
  ⟨1,one_ne_zero,by simpa using Orb.constant 1, by rwa [mul_one]⟩

lemma quot_orb_adjoin {s : Set L} (h : ∀ x ∈ s, Orb x) (x : L)
    (hx : x ∈ IntermediateField.adjoin K s) : QuotOrb x := by
  induction hx using IntermediateField.adjoin_induction with
  | mem a ha => exact (h _ ha).quot
  | algebraMap a => exact (Orb.constant a).quot
  | inv x _ ih =>
    by_cases hx : x = 0
    · rw [hx,inv_zero]
      exact Orb.quot (by simpa using Orb.constant 0)
    obtain ⟨y,hy,ho,ho'⟩ := ih
    exact ⟨_,mul_ne_zero hx hy,ho',by rwa [inv_mul_cancel_left₀ hx]⟩
  | add a r _ _ ih ik =>
    obtain ⟨y,hy,ho,ho'⟩ := ih
    obtain ⟨z,hz,hp,hp'⟩ := ik
    exact ⟨_,mul_ne_zero hy hz,ho.mul hp, by
      rw [show (a+r)*(y*z) = a*y*z + r*z*y by ring]; exact (ho'.mul hp).add (hp'.mul ho)⟩
  | mul a r _ _ ih ik =>
    obtain ⟨y,hy,ho,ho'⟩ := ih
    obtain ⟨z,hz,hp,hp'⟩ := ik
    exact ⟨_,mul_ne_zero hy hz,ho.mul hp,by rw [mul_mul_mul_comm]; exact ho'.mul hp'⟩

lemma sig_span {s : Set L} {x : L} (e : ℕ) (hx : x ∈ Submodule.span K s) :
    sig e x ∈ Submodule.span K (sig e '' s) := by
  induction hx using Submodule.span_induction with
  | mem _ h => exact Submodule.subset_span (Set.mem_image_of_mem _ h)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ i j => rw [map_add]; exact Submodule.add_mem _ i j
  | smul a _ _ ih => rw [sig_smul]; exact Submodule.smul_mem _ _ ih

lemma orb_of_finite {s : Set L} (hs : s.Finite)
    (h : ∀ x ∈ s, x ∈ Submodule.span K (sig 1 '' s)) :
    ∀ x ∈ s, Orb x := by
  classical
  let V := Submodule.span K s
  have hV : Module.Finite K V := Module.Finite.iff_fg.mpr (Submodule.fg_span hs)
  let b := Module.finBasis K V
  let c := fun i => (b i : L)
  let d := fun i => sig 1 (c i)
  have heq : V = Submodule.span K (Set.range c) := by
    change V = Submodule.span K (Set.range (V.subtype ∘ b))
    rw [Set.range_comp, ← Submodule.map_span, Module.Basis.span_eq, Submodule.map_top,
      Submodule.range_subtype]
  have hm (x : L) (hx : x ∈ V) : sig 1 x ∈ Submodule.span K (Set.range d) := by
    rw [heq] at hx
    change sig 1 x ∈ Submodule.span K (Set.range (sig 1 ∘ c))
    rw [Set.range_comp]
    exact sig_span 1 hx
  have hl : V ≤ Submodule.span K (Set.range d) := by
    apply Submodule.span_le.mpr
    intro x hx
    exact (Submodule.span_le.mpr (by
      rintro _ ⟨a,ha,rfl⟩
      exact hm _ (Submodule.subset_span ha)) :
      Submodule.span K (sig 1 '' s) ≤ Submodule.span K (Set.range d)) (h x hx)
  have hV' : Module.Finite K (Submodule.span K (Set.range d)) :=
    Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_range _))
  have hvd := Submodule.eq_of_le_of_finrank_le hl
    ((finrank_range_le_card (R := K) d).trans (Fintype.card_fin _).le)
  intro x hx
  refine ⟨s,hs,?_⟩
  intro e
  induction e with
  | zero => rw [sig_zero]; exact Submodule.subset_span hx
  | succ e ih =>
    change sig (e+1) x ∈ V
    rw [Nat.add_comm, sig_add, hvd]
    exact hm _ ih

lemma sig_alg {x : L} (h : IsAlgebraic K x) (e : ℕ) : IsAlgebraic K (sig e x) := by
  obtain ⟨p,hp,hx⟩ := h.isIntegral
  apply IsIntegral.isAlgebraic
  refine ⟨p.map (sigK e),hp.map _,?_⟩
  have he : (algebraMap K L).comp (sigK e) = (sig e).comp (algebraMap K L) :=
    RingHom.ext fun x => (sig_coe e x).symm
  rw [Polynomial.eval₂_map, he, ← Polynomial.hom_eval₂, hx, map_zero]

lemma ratio_control {s : Set L} (hs : s.Finite) :
    ∃ S : IF, FiniteDimensional K S ∧
      ∀ u v : L, IsAlgebraic K u → v ≠ 0 → v ∈ Submodule.span K s →
      u*v ∈ Submodule.span K s → u ∈ S := by
  classical
  let T := algebraicClosure K L
  let b := Module.Basis.ofVectorSpace T L
  let z : Set T := ⋃ x ∈ s, Set.range (b.repr x)
  have hz : z.Finite := hs.biUnion fun i _ => (b.repr i).finite_range
  let Z : Set L := T.val '' z
  have hZ : Z.Finite := hz.image _
  let S := IntermediateField.adjoin K Z
  have hfin : FiniteDimensional K S := by
    have := hZ.to_subtype
    apply IntermediateField.finiteDimensional_adjoin
    rintro _ ⟨w,_,rfl⟩
    exact (mem_algebraicClosure_iff'.mp w.property)
  refine ⟨S,hfin,?_⟩
  have hc (x : L) (hx : x ∈ Submodule.span K s) (j) : T.val (b.repr x j) ∈ S := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      exact IntermediateField.subset_adjoin K Z (Set.mem_image_of_mem _
        (Set.mem_biUnion hx (Set.mem_range_self j)))
    | zero => simp
    | add _ _ _ _ ih ik =>
      rw [map_add, Finsupp.add_apply, map_add]
      exact S.add_mem ih ik
    | smul a x _ ih =>
      rw [← IsScalarTower.algebraMap_smul T a x, map_smul, Finsupp.smul_apply, smul_eq_mul,
        map_mul, AlgHom.commutes]
      exact S.mul_mem (S.algebraMap_mem _) ih
  intro u v hu hv hv' huv
  let a : T := ⟨u,mem_algebraicClosure_iff.mpr hu⟩
  obtain ⟨j,hj⟩ : ∃ j, b.repr v j ≠ 0 := by
    by_contra! hx
    apply hv
    apply b.repr.injective
    ext j; rw [hx, map_zero];rfl
  have hh := hc _ huv j
  have he : u*v = a • v := by rw [Algebra.smul_def]; rfl
  rw [he,map_smul,Finsupp.smul_apply,smul_eq_mul,map_mul] at hh
  have hn : T.val (b.repr v j) ≠ 0 := T.val.injective.ne hj |>.trans_eq (map_zero T.val)
  have hmem := S.div_mem hh (hc _ hv' j)
  rw [mul_div_cancel_right₀ _ hn] at hmem
  exact hmem

lemma rational_quot {x : L} (h : QuotOrb x) (hu : IsAlgebraic K x) : x ∈ (⊥ : IF) := by
  obtain ⟨v,hv,⟨b,hb,hb'⟩,⟨c,hc,hc'⟩⟩ := h
  obtain ⟨T,hT,hctl⟩ := ratio_control (hb.union hc)
  let s := Set.range fun e => sig e x
  let S := IntermediateField.adjoin K s
  have hST : S ≤ T := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨e,rfl⟩
    apply hctl _ (sig e v) (sig_alg hu e) ((map_ne_zero _).mpr hv)
    · exact Submodule.span_mono Set.subset_union_left (hb' e)
    · rw [← map_mul]
      exact Submodule.span_mono Set.subset_union_right (hc' e)
  have hfin : FiniteDimensional K S :=
    Module.Finite.of_injective (IntermediateField.inclusion hST).toLinearMap
      (IntermediateField.inclusion hST).injective
  have hS : Stable S := by
    intro e y hy
    change y ∈ IntermediateField.adjoin K s at hy
    induction hy using IntermediateField.adjoin_induction with
    | mem a ha =>
      obtain ⟨k,rfl⟩ := ha
      rw [← sig_add]
      exact IntermediateField.subset_adjoin _ _ (Set.mem_range_self _)
    | algebraMap a => rw [sig_coe]; exact S.algebraMap_mem _
    | add _ _ _ _ i j => rw [map_add]; exact S.add_mem i j
    | inv _ _ i => rw [map_inv₀]; exact S.inv_mem i
    | mul _ _ _ _ i j => rw [map_mul]; exact S.mul_mem i j
  rw [← hS.trivial]
  apply IntermediateField.subset_adjoin
  exact ⟨0,sig_zero x⟩

lemma regular_field {s : Set L} (h : ∀ x ∈ s, Orb x) :
    ∀ x : IntermediateField.adjoin K s, IsAlgebraic K x →
      ∃ a : K, algebraMap K (IntermediateField.adjoin K s) a = x := by
  intro x hx
  have h0 := rational_quot (quot_orb_adjoin h _ x.property)
    (hx.algHom (IntermediateField.adjoin K s).val)
  obtain ⟨a,ha⟩ := IntermediateField.mem_bot.mp h0
  exact ⟨a,Subtype.ext ha⟩

end WittAuto
end
noncomputable section
namespace WittAuto
open Polynomial TensorProduct
open scoped TensorProduct

/- Geometric integrality from relative algebraic closure in characteristic zero. -/
section tensor
variable {F U B : Type} [Field F] [Field U] [Algebra F U] [Field B] [Algebra F B]

def RelClosed (F U : Type) [Field F] [Field U] [Algebra F U] : Prop :=
  ∀ x : U, IsAlgebraic F x → ∃ a : F, algebraMap F U a = x

lemma RelClosed.irred (h : RelClosed F U) {p : F[X]} (hm : p.Monic) (hp : Irreducible p) :
    Irreducible (p.map (algebraMap F U)) := by
  let j := algebraMap F U
  have hi := Polynomial.map_injective j j.injective
  have hn : p.map j ≠ 1 := fun he => hp.ne_one (hi (he.trans (Polynomial.map_one _).symm))
  apply (Polynomial.irreducible_of_monic (hm.map j) hn).mpr
  intro f g hf hg he
  have aux (q : U[X]) (hq : q.Monic) (hd : q ∣ p.map j) : ∃ u : F[X], u.map j = q := by
    have h' : q ∈ Polynomial.lifts j := q.lifts_iff_coeff_lifts.mpr
      (fun i => h _ (Polynomial.isIntegral_coeff_of_dvd p q hm hq hd i).isAlgebraic)
    exact h'
  obtain ⟨r,rfl⟩ := aux f hf ⟨g,he.symm⟩
  obtain ⟨s,rfl⟩ := aux g hg ⟨_,he.symm.trans (mul_comm _ _)⟩
  have hmul : p = r*s := hi (by rw [Polynomial.map_mul, he])
  exact (hp.2 hmul).imp (fun hu => hf.eq_one_of_isUnit (hu.map (mapRingHom j)))
    (fun hu => hg.eq_one_of_isUnit (hu.map (mapRingHom j)))

lemma RelClosed.tensor_finite [CharZero F] [FiniteDimensional F B] (h : RelClosed F U) :
    NoZeroDivisors (U ⊗[F] B) := by
  let b := Field.powerBasisOfFiniteOfSeparable F B
  let j : B →ₐ[F] U ⊗[F] B := Algebra.TensorProduct.includeRight
  let t := j b.gen
  let p := minpoly F b.gen
  have hp := h.irred (minpoly.monic b.isIntegral_gen) (minpoly.irreducible b.isIntegral_gen)
  have ht : aeval t (p.map (algebraMap F U)) = 0 := by
    rw [aeval_map_algebraMap]
    exact (aeval_algHom_apply j _ _).trans ((congrArg j (minpoly.aeval _ _)).trans (map_zero _))
  have hs (x : U ⊗[F] B) : ∃ f : U[X], aeval t f = x := by
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨0,map_zero _⟩
    | add x y hx hy =>
      obtain ⟨f,rfl⟩ := hx
      obtain ⟨g,rfl⟩ := hy
      exact ⟨f+g,map_add _ _ _⟩
    | tmul a y =>
      obtain ⟨f,rfl⟩ := b.exists_eq_aeval' y
      refine ⟨C a * f.map (algebraMap F U), ?_⟩
      rw [map_mul, aeval_C, aeval_map_algebraMap, Algebra.TensorProduct.algebraMap_apply,
        Algebra.algebraMap_self_apply]
      rw [show aeval t f = j (aeval b.gen f) from aeval_algHom_apply _ _ _]
      change a ⊗ₜ[F] (1 : B) * (1 : U) ⊗ₜ[F] _ = _
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  constructor
  intro x y hxy
  obtain ⟨f,rfl⟩ := hs x
  rcases hp.isCoprime_or_dvd f with hc|⟨r,rfl⟩
  · obtain ⟨a,c,hc⟩ := hc
    right
    have h' := congrArg (aeval t) hc
    rw [map_add,map_mul,map_mul, ht, mul_zero, zero_add, map_one] at h'
    calc
      y = aeval t c * aeval t f * y := by rw [h',one_mul]
      _ = 0 := by rw [mul_assoc,hxy,mul_zero]
  · left
    rw [map_mul, ht, zero_mul]

section change
variable {C D : Type} [CommRing C] [CommRing D] [Algebra F C] [Algebra F D]

def pushR (U : Type) [Field U] [Algebra F U] (j : C →ₐ[F] D) :
    U ⊗[F] C →ₐ[F] U ⊗[F] D :=
  Algebra.TensorProduct.map (AlgHom.id F U) j

lemma pushR_apply (j : C →ₐ[F] D) (a : U) (x : C) :
    pushR U j (a ⊗ₜ[F] x) = a ⊗ₜ[F] j x := by
  rw [pushR, Algebra.TensorProduct.map_tmul]; rfl

lemma pushR_coord {ι : Type} [DecidableEq ι] (b : Module.Basis ι F U) (j : C →ₐ[F] D)
    (x : U ⊗[F] C) (i : ι) :
    equivFinsuppOfBasisLeft b (pushR U j x) i =
    j (equivFinsuppOfBasisLeft b x i) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,Finsupp.add_apply,hx,hy]
  | tmul a x =>
    rw [pushR_apply, equivFinsuppOfBasisLeft_apply_tmul_apply,
      equivFinsuppOfBasisLeft_apply_tmul_apply, map_smul]

lemma pushR_inj (j : C →ₐ[F] D) (hj : Function.Injective j) :
    Function.Injective (pushR U j) := by
  classical
  intro x y h
  let b := Module.Basis.ofVectorSpace F U
  apply (equivFinsuppOfBasisLeft b).injective
  ext i
  apply hj
  rw [← pushR_coord, ← pushR_coord, h]

lemma RelClosed.tensor_fg [CharZero F] (h : RelClosed F U) [Algebra.FiniteType F C]
    [IsDomain C] : NoZeroDivisors (U ⊗[F] C) := by
  classical
  constructor
  intro x y hxy
  by_contra! hne
  let b := Module.Basis.ofVectorSpace F U
  have aux (x : U ⊗[F] C) (hx : x ≠ 0) : ∃ i, equivFinsuppOfBasisLeft b x i ≠ 0 := by
    by_contra! h0
    apply hx
    apply (equivFinsuppOfBasisLeft b).injective
    rw [map_zero]
    ext i; exact h0 i
  obtain ⟨i,hi⟩ := aux x hne.1
  obtain ⟨j,hj⟩ := aux y hne.2
  let t := equivFinsuppOfBasisLeft b x i * equivFinsuppOfBasisLeft b y j
  have : IsJacobsonRing C := isJacobsonRing_of_finiteType (A := F)
  have ht : t ∉ (⊥ : Ideal C).jacobson := by
    rw [← Ideal.radical_eq_jacobson]
    rintro ⟨n,hn⟩
    exact pow_ne_zero n (mul_ne_zero hi hj) (Ideal.mem_bot.mp hn)
  rw [Ideal.jacobson,Ideal.mem_sInf] at ht
  push Not at ht
  obtain ⟨I,hI,ht⟩ := ht
  have : I.IsMaximal := hI.2
  let := Ideal.Quotient.field I
  have : FiniteDimensional F (C ⧸ I) := finite_of_finite_type_of_isJacobsonRing F (C ⧸ I)
  let g : C →ₐ[F] C ⧸ I := Ideal.Quotient.mkₐ F I
  have ht' : g t ≠ 0 := fun h0 => ht ((Ideal.Quotient.eq_zero_iff_mem).mp h0)
  unfold t at ht'
  rw [map_mul, ← pushR_coord, ← pushR_coord] at ht'
  have := h.tensor_finite (B := C ⧸ I)
  have he : pushR U g x * pushR U g y = 0 := by rw [← map_mul,hxy,map_zero]
  rcases mul_eq_zero.mp he with hz | hz <;> simp [hz] at ht'
end change

theorem RelClosed.tensor [CharZero F] (h : RelClosed F U) :
    NoZeroDivisors (U ⊗[F] B) := by
  classical
  constructor
  intro x y hxy
  obtain ⟨s,hs⟩ := TensorProduct.exists_finset x
  obtain ⟨t,ht⟩ := TensorProduct.exists_finset y
  let A := Algebra.adjoin F (((s ∪ t).image Prod.snd : Finset B) : Set B)
  have : Algebra.FiniteType F A := A.fg_iff_finiteType.mp (Subalgebra.fg_adjoin_finset _)
  have : NoZeroDivisors (U ⊗[F] A) := h.tensor_fg
  let g := pushR U A.val
  have gi : Function.Injective g := pushR_inj _ Subtype.val_injective
  have hp (u : Finset (U × B)) (hu : u ⊆ s ∪ t) :
      ∃ w, g w = ∑ i ∈ u, i.1 ⊗ₜ[F] i.2 := by
    have hc (i : U × B) (hi : i ∈ u) : i.2 ∈ A :=
      Algebra.subset_adjoin (Finset.mem_image_of_mem Prod.snd (hu hi))
    refine ⟨∑ i ∈ u.attach, i.val.1 ⊗ₜ[F] (⟨i.val.2, hc _ i.property⟩ : A), ?_⟩
    rw [map_sum, ← Finset.sum_attach u]
    exact Finset.sum_congr rfl (fun i _ => pushR_apply A.val _ _)
  obtain ⟨a,ha⟩ := hp s Finset.subset_union_left
  obtain ⟨b,hb⟩ := hp t Finset.subset_union_right
  rw [hs,ht,← ha,← hb,← map_mul,← map_zero g] at hxy
  rcases mul_eq_zero.mp (gi hxy) with hz|hz
  · left; rw [hs,←ha,hz,map_zero]
  · right; rw [ht,←hb,hz,map_zero]
end tensor

section squares
variable {F U B : Type} [Field F] [CharZero F] [Field U] [Algebra F U] [Field B] [Algebra F B]

omit [CharZero F] in
lemma mult_coord {ι : Type} [DecidableEq ι] (b : Module.Basis ι F U)
    (x : U ⊗[F] B) (a : B) (i : ι) :
    equivFinsuppOfBasisLeft b (x * (1 : U) ⊗ₜ[F] a) i =
    equivFinsuppOfBasisLeft b x i * a := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [add_mul,map_add,Finsupp.add_apply,hx,hy]
  | tmul u v =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, equivFinsuppOfBasisLeft_apply_tmul_apply,
      equivFinsuppOfBasisLeft_apply_tmul_apply, smul_mul_assoc]

lemma RelClosed.squares (h : RelClosed F U) (hr : ∀ x y : B, x^2 + y^2 = 0 → y = 0)
    (x y : U ⊗[F] B) (he : x^2 + y^2 = 0) : y = 0 := by
  classical
  let D := AlgebraicClosure B
  let j : B →ₐ[F] D := IsScalarTower.toAlgHom F B D
  let g := pushR U j
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : D) (n := 2) (by decide)
  let t : U ⊗[F] D := (1 : U) ⊗ₜ[F] a
  have ht : t^2 = -1 := by
    change (Algebra.TensorProduct.includeRight (A := U) (R := F) a)^2 = -1
    rw [← map_pow,ha,map_neg,map_one]
  have : NoZeroDivisors (U ⊗[F] D) := h.tensor
  have hx : (g x - g y * t) * (g x + g y * t) = 0 := by
    rw [mul_comm, ← sq_sub_sq, mul_pow, ht, mul_neg_one, sub_neg_eq_add, ← map_pow,← map_pow,
      ← map_add, he, map_zero]
  have hh : ∃ c : D, c^2 = -1 ∧ g x = g y * (1 : U) ⊗ₜ[F] c := by
    rcases mul_eq_zero.mp hx with hm|hm
    · exact ⟨a,ha,sub_eq_zero.mp hm⟩
    · exact ⟨-a,by rw [neg_sq,ha], by rw [tmul_neg,mul_neg]; exact eq_neg_of_add_eq_zero_left hm⟩
  obtain ⟨c,hc,hx⟩ := hh
  let b := Module.Basis.ofVectorSpace F U
  apply (equivFinsuppOfBasisLeft b).injective
  rw [map_zero]
  ext i
  apply hr (equivFinsuppOfBasisLeft b x i)
  apply (show Function.Injective j from j.injective)
  rw [map_add,map_pow,map_pow,map_zero, ← pushR_coord, ← pushR_coord]
  unfold g at hx
  rw [hx,mult_coord,mul_pow,hc,mul_neg_one,neg_add_cancel]
end squares

end WittAuto
end
noncomputable section
namespace WittAuto
open Filter Polynomial
open scoped PowerSeries
/- Evaluate X at the class of 5 raised to the successive powers of 5. -/
abbrev lf := (Ultrafilter.of (atTop : Filter ℕ)).toFilter
abbrev B := Germ lf ℚ
def z (e : ℕ) : ℤ := 5^(5^e : ℕ)

lemma z_gt (c : ℤ) : ∀ᶠ e in lf, c < z e := by
  refine Eventually.filter_mono (Ultrafilter.of_le atTop) ?_
  filter_upwards [eventually_gt_atTop c.toNat] with e he
  have h : e < 5^e := Nat.lt_pow_self (by decide)
  have h' : 5^e < 5^(5^e) := Nat.lt_pow_self (by decide)
  unfold z
  exact_mod_cast (show c < ((5^(5^e) : ℕ) : ℤ) by omega)

lemma z_pos (e : ℕ) : 0 < z e := by unfold z; positivity

lemma B_real (x y : B) (h : x^2 + y^2 = 0) : y = 0 := by
  induction x, y using Germ.inductionOn₂ with
  | _ x y =>
    rw [← Germ.coe_pow,← Germ.coe_pow,← Germ.coe_add,← Germ.coe_zero,Germ.coe_eq] at h
    rw [← Germ.coe_zero,Germ.coe_eq]
    filter_upwards [h] with e he
    change x e ^ 2 + y e ^ 2 = 0 at he
    change y e = 0
    nlinarith [sq_nonneg (x e)]

def px : ℚ[X] →+* B :=
  (Germ.coeRingHom lf).comp (RingHom.pi (fun e => evalRingHom (z e : ℚ)))

lemma px_nz : nonZeroDivisors ℚ[X] ≤ Submonoid.comap px (nonZeroDivisors B) := by
  intro p hp
  apply mem_nonZeroDivisors_iff_ne_zero.mpr
  intro he
  change (↑(fun e => p.eval (z e : ℚ)) : B) = 0 at he
  obtain ⟨c,hc⟩ := (finite_setOfPred_isRoot (mem_nonZeroDivisors_iff_ne_zero.mp hp)).bddAbove
  obtain ⟨d,hd⟩ := exists_int_gt c
  rw [← Germ.coe_zero,Germ.coe_eq] at he
  obtain ⟨e,he,hz⟩ := (he.and (z_gt d)).exists
  exact (hc (show p.IsRoot (z e : ℚ) from he)).not_gt
    (hd.trans (by exact_mod_cast hz))

local instance : Algebra K B := (RatFunc.liftRingHom px px_nz).toAlgebra

def uz : (ℕ → ℤ) →+* B := (Germ.coeRingHom lf).comp
  (RingHom.pi (fun e => (Int.castRingHom ℚ).comp (Pi.evalRingHom _ e)))

lemma uz_eq (x y : ℕ → ℤ) : uz x = uz y ↔ ∀ᶠ e in lf, x e = y e := by
  change ((↑(fun e => (x e : ℚ)) : B) = ↑(fun e => (y e : ℚ))) ↔ _
  rw [Germ.coe_eq]
  simp [EventuallyEq]

def pol : ℤ[X] →+* K := (algebraMap ℚ[X] K).comp (mapRingHom (algebraMap ℤ ℚ))

lemma pol_inj : Function.Injective pol :=
  (IsFractionRing.injective ℚ[X] K).comp
    (Polynomial.map_injective _ (FaithfulSMul.algebraMap_injective ℤ ℚ))

lemma pol_uz (p : ℤ[X]) :
    algebraMap K B (pol p) = uz (fun e => p.eval (z e)) := by
  change RatFunc.liftRingHom px px_nz (algebraMap ℚ[X] K (p.map (algebraMap ℤ ℚ))) = _
  rw [RatFunc.liftRingHom_algebraMap]
  change (↑(fun e => (p.map (algebraMap ℤ ℚ)).eval (z e : ℚ)) : B) =
    ↑(fun e => ((p.eval (z e) : ℤ) : ℚ))
  congr 1
  funext e
  rw [eval_map]
  exact eval₂_hom (algebraMap ℤ ℚ) _

lemma pol_norm (p : ℚ[X]) :
    ∃ b : ℤ[X], b ≠ 0 ∧ ∃ a : ℤ[X], pol a = pol b * algebraMap ℚ[X] K p := by
  obtain ⟨c,hc,he⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) p
  refine ⟨C c, C_ne_zero.mpr (mem_nonZeroDivisors_iff_ne_zero.mp hc),
    IsLocalization.integerNormalization (nonZeroDivisors ℤ) p, ?_⟩
  unfold pol
  rw [RingHom.comp_apply, RingHom.comp_apply,← map_mul]
  change algebraMap ℚ[X] K (Polynomial.map _ _) = algebraMap ℚ[X] K (Polynomial.map (algebraMap ℤ ℚ) (C c) * p)
  rw [
    Polynomial.map_C, he]
  congr 1
  rw [← Polynomial.smul_eq_C_mul, algebraMap_smul]

lemma pol_fraction (g : K) :
    ∃ b : ℤ[X], b ≠ 0 ∧ ∃ a : ℤ[X], pol a = pol b * g := by
  obtain ⟨⟨p,q⟩,hq⟩ := IsLocalization.surj (nonZeroDivisors ℚ[X]) g
  change g * algebraMap ℚ[X] K q.val = algebraMap ℚ[X] K p at hq
  obtain ⟨u,hu,a,ha⟩ := pol_norm p
  obtain ⟨v,hv,b,hb⟩ := pol_norm q.val
  have hn : b ≠ 0 := by
    intro hz
    have hbn : pol b ≠ 0 := hb.symm ▸ mul_ne_zero ((map_ne_zero_iff _ pol_inj).mpr hv)
      ((map_ne_zero_iff _ (IsFractionRing.injective ℚ[X] K)).mpr
        (mem_nonZeroDivisors_iff_ne_zero.mp q.property))
    exact hbn (hz ▸ map_zero _)
  refine ⟨u*b,mul_ne_zero hu hn,v*a,?_⟩
  rw [map_mul,map_mul,ha,hb,← hq]
  ring

lemma pol_clear {ι : Type} [Fintype ι] (g : ι → K) :
    ∃ D : ℤ[X], D ≠ 0 ∧ ∃ P : ι → ℤ[X], ∀ i, pol (P i) = pol D * g i := by
  classical
  choose b hb a ha using fun i => pol_fraction (g i)
  refine ⟨∏ i, b i, Finset.prod_ne_zero_iff.mpr (fun i _ => hb i),
    fun i => a i * ∏ j ∈ Finset.univ.erase i, b j, fun i => ?_⟩
  rw [← Finset.mul_prod_erase _ b (Finset.mem_univ i),map_mul,map_mul,ha]
  ring

/- Truncated evaluation modulo powers of the evaluation point. -/
abbrev Rmod (e t : ℕ) := ZMod (5^(5^e*t))

lemma mod_zero (e t : ℕ) (a : ℤ) :
    (a : Rmod e t) = 0 ↔ z e ^ t ∣ a := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  unfold z
  push_cast
  rw [pow_mul]

lemma ev_trunc (e t : ℕ) (p : ℤ[X]) :
    (((PowerSeries.trunc t (p : ℤ⟦X⟧)).eval (z e) : ℤ) : Rmod e t) = ((p.eval (z e) : ℤ) : Rmod e t) := by
  rw [← sub_eq_zero,← Int.cast_sub,mod_zero,← eval_sub]
  have hd : X^t ∣ PowerSeries.trunc t (p : ℤ⟦X⟧) - p := by
    rw [Polynomial.X_pow_dvd_iff]
    intro n hn
    rw [coeff_sub,PowerSeries.coeff_trunc,if_pos hn,Polynomial.coeff_coe,sub_self]
  obtain ⟨f,hf⟩ := hd
  exact ⟨f.eval (z e),by rw [hf,eval_mul,eval_pow,eval_X]⟩

def ev (e t : ℕ) : ℤ⟦X⟧ →+* Rmod e t where
  toFun f := ((PowerSeries.trunc t f).eval (z e) : ℤ)
  map_zero' := by simp
  map_one' := by simpa using ev_trunc e t 1
  map_add' f g := by simp
  map_mul' f g := by
    have h := ev_trunc e t (PowerSeries.trunc t f * PowerSeries.trunc t g)
    rw [Polynomial.coe_mul,PowerSeries.trunc_trunc_mul,PowerSeries.trunc_mul_trunc,
      eval_mul,Int.cast_mul] at h
    exact h

lemma ev_pol (e t : ℕ) (p : ℤ[X]) :
    ev e t (p : ℤ⟦X⟧) = ((p.eval (z e) : ℤ) : Rmod e t) := ev_trunc e t p

lemma ev_series (e t : ℕ) (f : ℤ⟦X⟧) :
    ev e t f = (((PowerSeries.trunc t f).eval (z e) : ℤ) : Rmod e t) := rfl

lemma ev_zero {f : ℤ⟦X⟧} {e t : ℕ} (h : ∀ n < t, PowerSeries.coeff n f = 0) :
    ev e t f = 0 := by
  have hm : PowerSeries.trunc t f = 0 := by
    ext i
    rw [PowerSeries.coeff_trunc,coeff_zero]
    split <;> simp_all
  rw [ev_series,hm,eval_zero,Int.cast_zero]

variable {ι : Type} [Fintype ι]

/- Simultaneously annihilate a prescribed interval of coefficients by one multiplier. -/
lemma gap_polynomial (f : ι → ℤ⟦X⟧) (H C : ℕ) :
    ∃ p : ℤ[X], (∃ i ≤ Fintype.card ι * C, p.coeff i ≠ 0) ∧
      ∀ i, ∀ n, H ≤ n → n < H+C →
        PowerSeries.coeff n ((p : ℤ⟦X⟧)*f i) = 0 := by
  classical
  let m := Fintype.card ι * C
  let a : Fin (m+1) → (ι × Fin C) → ℤ := fun k ij =>
    PowerSeries.coeff (H + ij.2.val) ((PowerSeries.X : ℤ⟦X⟧)^k.val * f ij.1)
  have h : ¬LinearIndependent ℤ a := by
    intro ha
    have hb := ha.fintype_card_le_finrank
    rw [Module.finrank_pi,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hb
    exact Nat.not_succ_le_self m hb
  obtain ⟨g,hg,k,hk⟩ := Fintype.not_linearIndependent_iff.mp h
  refine ⟨∑ j, g j • (X : ℤ[X])^j.val, ⟨k.val,Nat.le_of_lt_succ k.isLt,?_⟩,?_⟩
  · simpa [Polynomial.finsetSum_coeff,coeff_smul,coeff_X_pow,← Fin.ext_iff] using hk
  · intro i n hn hn'
    let j : Fin C := ⟨n-H,by omega⟩
    have he := congrFun hg (i,j)
    simp only [Finset.sum_apply, Pi.smul_apply, a, Pi.zero_apply, j, Nat.add_sub_of_le hn] at he
    rw [← Polynomial.coeToPowerSeries.ringHom_apply,map_sum,Finset.sum_mul,map_sum]
    simpa only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_smul,Polynomial.coe_pow,Polynomial.coe_X,smul_mul_assoc,
      PowerSeries.coeff_smul] using he

lemma z_poly_bound (p : ℤ[X]) {H : ℕ} (h : ∀ n, H ≤ n → p.coeff n = 0) :
    ∀ᶠ e in lf, |p.eval (z e)| ≤ z e ^ (H+1) := by
  filter_upwards [z_gt (∑ i ∈ p.support, |p.coeff i|),z_gt 1] with e he hz
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def, pow_succ',mul_comm (z e)]
  calc
    _ ≤ ∑ i ∈ p.support, |p.coeff i * z e^i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ p.support, |p.coeff i| * z e^H := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i < H := lt_of_not_ge (fun h' => (mem_support_iff.mp hi) (h _ h'))
      rw [abs_mul,abs_pow,abs_of_pos (z_pos _)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz.le hi'.le) (abs_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left he.le (pow_nonneg (z_pos _).le _)

lemma small_zero (y : ι → ℕ → ℤ) (p : ι → ℤ[X]) (C H : ℕ)
    (hy : ∀ i, ∀ᶠ e in lf, |y i e| ≤ z e^C)
    (hp : ∀ i n, H ≤ n → (p i).coeff n = 0)
    (he : ∀ᶠ e in lf, ∑ i, ((y i e : ℤ) : Rmod e (H+(C+2))) *
      (((p i).eval (z e) : ℤ) : Rmod e (H+(C+2))) = 0) :
    ∑ i, pol (p i) • uz (y i) = 0 := by
  simp only [Algebra.smul_def,pol_uz,←map_mul,←map_sum,←map_zero uz,uz_eq,
    Finset.sum_apply,Pi.mul_apply,Pi.zero_apply]
  filter_upwards [eventually_all.mpr hy, eventually_all.mpr (fun i => z_poly_bound (p i) (hp i)),
    z_gt (Fintype.card ι),he] with e hy' hp' hz he'
  let t := H+(C+2)
  let u := ∑ i, (p i).eval (z e) * y i e
  have hu : z e ^ t ∣ u := by
    rw [← mod_zero]
    simpa only [u,t,Int.cast_sum,Int.cast_mul,mul_comm] using he'
  have hl : |u| < z e ^ t := by
    calc
      _ ≤ ∑ i, |(p i).eval (z e) * y i e| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : ι, z e ^ (H+1) * z e ^ C := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul]
        exact mul_le_mul (hp' i) (hy' i) (abs_nonneg _) (pow_nonneg (z_pos _).le _)
      _ < _ := by
        rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← pow_add,
          show t = (H+1+C)+1 by unfold t; omega,pow_succ']
        exact mul_lt_mul_of_pos_right hz (pow_pos (z_pos _) _)
  by_contra h
  exact (Int.le_of_dvd (abs_pos.mpr h) (show z e ^ t ∣ |u| by rcases abs_choice u with h|h <;> rw [h] <;> simp [hu])).not_gt hl

def Van (y : ι → ℕ → ℤ) (f : ι → ℤ⟦X⟧) : Prop :=
  ∀ t, ∀ᶠ e in lf, ∑ i, (y i e : Rmod e t) * ev e t (f i) = 0

/- The auxiliary polynomial argument when the weights are independent. -/
lemma van_independent (y : ι → ℕ → ℤ) (f : ι → ℤ⟦X⟧)
    (hi : LinearIndependent K (uz ∘ y)) (C : ℕ)
    (hy : ∀ i, ∀ᶠ e in lf, |y i e| ≤ z e^C) (hv : Van y f) : ∀ i, f i = 0 := by
  classical
  intro i
  by_contra h
  obtain ⟨k,hk⟩ : ∃ k, PowerSeries.coeff k (f i) ≠ 0 := by
    by_contra! ha
    apply h
    ext n
    rw [ha,map_zero]
  let H := Fintype.card ι * (C+2) + k + 1
  let t := H + (C+2)
  obtain ⟨p,⟨n,hn,hn'⟩,hp⟩ := gap_polynomial f H (C+2)
  let r := fun j => PowerSeries.trunc t ((p : ℤ⟦X⟧) * f j)
  have hr (j : ι) (m : ℕ) (hm : H ≤ m) : (r j).coeff m = 0 := by
    rw [show r j = _ from rfl,PowerSeries.coeff_trunc]
    split
    · exact hp _ _ hm ‹_›
    · rfl
  have hev : ∀ᶠ e in lf, ∑ j, (y j e : Rmod e t) *
      (((r j).eval (z e) : ℤ) : Rmod e t) = 0 := by
    filter_upwards [hv t] with e he
    rw [← mul_zero (ev e t (p : ℤ⟦X⟧)),← he, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change (y j e : Rmod e t) * ev e t ((p : ℤ⟦X⟧) * f j) = _
    rw [map_mul,mul_left_comm]
  have hs := small_zero y r C H hy hr hev
  have h0 : r i = 0 := pol_inj ((Fintype.linearIndependent_iff.mp hi _ hs i).trans (map_zero _).symm)
  have ho : (t : ℕ∞) ≤ ((p : ℤ⟦X⟧)*f i).order := by
    apply PowerSeries.nat_le_order
    intro j hj
    have h' := congrArg (fun p : ℤ[X] => p.coeff j) h0
    simpa only [r,PowerSeries.coeff_trunc,if_pos hj,coeff_zero] using h'
  rw [PowerSeries.order_mul] at ho
  have hnp : PowerSeries.coeff n (p : ℤ⟦X⟧) ≠ 0 := by rwa [Polynomial.coeff_coe]
  have hle := ho.trans (add_le_add (PowerSeries.order_le n hnp) (PowerSeries.order_le k hk))
  rw [← Nat.cast_add] at hle
  have := (show t ≤ n+k by exact_mod_cast hle)
  unfold t H at this
  omega

open TensorProduct
open scoped TensorProduct

local instance : Algebra K L := RatFunc.liftAlgebra ℚ L
def inc : ℤ⟦X⟧ →+* L :=
  (HahnSeries.ofPowerSeries ℤ ℚ).comp (PowerSeries.map (algebraMap ℤ ℚ))

lemma inc_inj : Function.Injective inc := by
  intro f g h
  rw [inc,RingHom.comp_apply,RingHom.comp_apply] at h
  exact PowerSeries.map_injective _ (FaithfulSMul.algebraMap_injective ℤ ℚ)
    (HahnSeries.ofPowerSeries_injective h)

set_option maxHeartbeats 600000 in
lemma inc_pol (p : ℤ[X]) : inc (p : ℤ⟦X⟧) = algebraMap K L (pol p) := by
  change HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.map (algebraMap ℤ ℚ) (p : ℤ⟦X⟧)) =
    algebraMap K L ((p.map (algebraMap ℤ ℚ) : ℚ[X]) : K)
  rw [← RatFunc.coe_coe]
  apply congrArg (HahnSeries.ofPowerSeries ℤ ℚ)
  ext i
  rw [PowerSeries.coeff_map,Polynomial.coeff_coe,Polynomial.coeff_coe,coeff_map]

/- Choose independent weights and clear the polynomial denominators. -/
lemma reduce_vectors (y : ι → ℕ → ℤ) :
    ∃ (κ : Type) (_ : Fintype κ) (a : κ → ι) (D : ℤ[X]) (P : ι → κ → ℤ[X]),
      D ≠ 0 ∧ LinearIndependent K (uz ∘ y ∘ a) ∧
      ∀ i, pol D • uz (y i) = ∑ j, pol (P i j) • uz (y (a j)) := by
  classical
  obtain ⟨κ,a,ha,hs,hl⟩ := exists_linearIndependent' K (uz ∘ y)
  have : Fintype κ := Fintype.ofInjective a ha
  have hv (i : ι) : uz (y i) ∈ Submodule.span K (Set.range ((uz ∘ y) ∘ a)) :=
    hs.symm ▸ Submodule.subset_span (show uz (y i) ∈ Set.range (uz ∘ y) from ⟨i,rfl⟩)
  choose r hr using fun i => (Submodule.mem_span_range_iff_exists_fun K).mp (hv i)
  obtain ⟨D,hD,P,hP⟩ := pol_clear (fun ij : ι × κ => r ij.1 ij.2)
  refine ⟨κ, inferInstance, a, D, fun i j => P (i,j), hD, hl, fun i => ?_⟩
  rw [← hr i, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [hP, mul_smul]
  rfl

variable {κ : Type} [Fintype κ] {U : Type} [Field U] [Algebra K U]

lemma tensor_indep (v : ι → B) (hv : LinearIndependent K v) (u : ι → U) :
    ∑ i, u i ⊗ₜ[K] v i = 0 ↔ ∀ i, u i = 0 := by
  classical
  constructor
  · intro h i
    let b := Module.Basis.ofVectorSpace K U
    apply b.repr.injective
    ext j
    have hh := congrArg (fun x : U ⊗[K] B => equivFinsuppOfBasisLeft b x j) h
    simp only [map_sum,Finsupp.finsetSum_apply,equivFinsuppOfBasisLeft_apply_tmul_apply,
      map_zero,Finsupp.zero_apply] at hh
    rw [map_zero,Finsupp.zero_apply]
    exact Fintype.linearIndependent_iff.mp hv _ hh i
  · intro h
    simp [h]

variable {y : ι → ℕ → ℤ} {a : κ → ι} {D : ℤ[X]} {P : ι → κ → ℤ[X]}

lemma reduce_eq (h : ∀ i, pol D • uz (y i) = ∑ j, pol (P i j) • uz (y (a j))) :
    ∀ᶠ e in lf, ∀ i, D.eval (z e) * y i e = ∑ j, (P i j).eval (z e) * y (a j) e := by
  rw [eventually_all]
  intro i
  have hh := h i
  simp only [Algebra.smul_def, pol_uz, ← map_mul, ← map_sum, uz_eq, Pi.mul_apply,
    Finset.sum_apply] at hh
  exact hh

def reduced (P : ι → κ → ℤ[X]) (f : ι → ℤ⟦X⟧) (j : κ) : ℤ⟦X⟧ :=
  ∑ i, (P i j : ℤ⟦X⟧) * f i

lemma tensor_reduced (hD : D ≠ 0) (hl : LinearIndependent K (uz ∘ y ∘ a))
    (h : ∀ i, pol D • uz (y i) = ∑ j, pol (P i j) • uz (y (a j)))
    (J : U →ₐ[K] L) (f : ι → ℤ⟦X⟧) (u : ι → U) (hu : ∀ i, J (u i) = inc (f i)) :
    ∑ i, u i ⊗ₜ[K] uz (y i) = 0 ↔ ∀ j, reduced P f j = 0 := by
  have hn := (map_ne_zero_iff _ pol_inj).mpr hD
  rw [← smul_eq_zero_iff_right hn, Finset.smul_sum]
  simp only [← TensorProduct.tmul_smul,h,TensorProduct.tmul_sum,← TensorProduct.smul_tmul]
  rw [Finset.sum_comm]
  simp only [← sum_tmul]
  rw [tensor_indep (fun j => uz (y (a j))) hl]
  apply forall_congr'
  intro j
  rw [← map_eq_zero_iff J J.injective,← map_eq_zero_iff inc inc_inj]
  simp only [map_sum,AlgHom.commutes,hu,reduced,map_mul,inc_pol,Algebra.smul_def]

lemma reduce_mod (h : ∀ i, pol D • uz (y i) = ∑ j, pol (P i j) • uz (y (a j)))
    (f : ι → ℤ⟦X⟧) (t : ℕ) :
    ∀ᶠ e in lf, ∑ j, (y (a j) e : Rmod e t) * ev e t (reduced P f j) =
      ((D.eval (z e) : ℤ) : Rmod e t) * ∑ i, (y i e : Rmod e t) * ev e t (f i) := by
  filter_upwards [reduce_eq h] with e he
  simp only [reduced,map_sum,map_mul,ev_pol,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [←mul_assoc,←Int.cast_mul,he,Int.cast_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [Int.cast_mul]
  ring

lemma van_tensor (J : U →ₐ[K] L) (f : ι → ℤ⟦X⟧) (u : ι → U) (hu : ∀ i, J (u i) = inc (f i))
    (C : ℕ) (hy : ∀ i, ∀ᶠ e in lf, |y i e| ≤ z e^C) (hv : Van y f) :
    ∑ i, u i ⊗ₜ[K] uz (y i) = 0 := by
  obtain ⟨κ,_,a,D,P,hD,hl,h⟩ := reduce_vectors y
  rw [tensor_reduced hD hl h J f u hu]
  apply van_independent (y ∘ a) _ hl C (fun j => hy _)
  intro t
  filter_upwards [reduce_mod h f t,hv t] with e he he'
  exact he.trans (by rw [he',mul_zero])

lemma ev_shift (f : ℤ⟦X⟧) (e k : ℕ) :
    ev e (k+1) (PowerSeries.X^k * f) =
      ((z e^k * PowerSeries.coeff 0 f : ℤ) : Rmod e (k+1)) := by
  have ht : PowerSeries.trunc (k+1) (PowerSeries.X ^ k * f) =
      X^k * C (PowerSeries.coeff 0 f) := by
    ext i
    rw [PowerSeries.coeff_trunc,coeff_mul_C,coeff_X_pow]
    rcases lt_trichotomy i k with hi|rfl|hi
    · rw [if_pos (by omega),if_neg hi.ne,zero_mul]
      exact PowerSeries.X_pow_dvd_iff.mp (dvd_mul_right _ f) _ hi
    · rw [if_pos (by omega), if_pos rfl,one_mul]
      simpa only [zero_add] using PowerSeries.coeff_X_pow_mul f i 0
    · rw [if_neg (by omega),if_neg hi.ne',zero_mul]
  rw [ev_series,ht,eval_mul,eval_pow,eval_X,eval_C]

/- A nonzero residue of the weighted constant terms prevents tensor vanishing. -/
lemma tensor_nonzero (J : U →ₐ[K] L) (f : ι → ℤ⟦X⟧) (u : ι → U) (hu : ∀ i, J (u i) = inc (f i))
    (h5 : ∀ᶠ e in lf, ¬ (5 : ℤ) ∣ ∑ i, y i e * PowerSeries.coeff 0 (f i)) :
    ∑ i, u i ⊗ₜ[K] uz (y i) ≠ 0 := by
  obtain ⟨κ,_,a,D,P,hD,hl,h⟩ := reduce_vectors y
  intro he
  have hr := (tensor_reduced hD hl h J f u hu).mp he
  let k := D.natTrailingDegree
  obtain ⟨d,hd⟩ : X^k ∣ D := Polynomial.X_pow_dvd_iff.mpr
    fun _ hn => coeff_eq_zero_of_lt_natTrailingDegree hn
  have hn : d.coeff 0 ≠ 0 := by
    have h' : D.coeff k ≠ 0 := trailingCoeff_nonzero_iff_nonzero.mpr hD
    rw [hd,mul_comm] at h'
    have hx := coeff_mul_X_pow d k 0
    rw [zero_add] at hx
    rwa [← hx]
  obtain ⟨e,hm,h5',hz⟩ := ((reduce_mod h f (k+1)).and (h5.and (z_gt |d.coeff 0|))).exists
  simp only [hr,map_zero,mul_zero,Finset.sum_const_zero] at hm
  symm at hm
  rw [← ev_pol,hd,Polynomial.coe_mul,Polynomial.coe_pow,Polynomial.coe_X,Finset.mul_sum] at hm
  have heq (i : ι) : ev e (k+1) (PowerSeries.X ^ k * (d : ℤ⟦X⟧)) *
      ((y i e : Rmod e (k+1)) * ev e (k+1) (f i)) =
      ((z e^k * d.coeff 0 * (y i e * PowerSeries.coeff 0 (f i)) : ℤ) : Rmod e (k+1)) := by
    rw [mul_left_comm,←map_mul,mul_assoc,ev_shift]
    rw [PowerSeries.coeff_zero_eq_constantCoeff,map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff,
      Polynomial.coeff_coe]
    push_cast
    ring
  simp_rw [heq] at hm
  rw [← Int.cast_sum,← Finset.mul_sum,mod_zero,pow_succ,mul_assoc] at hm
  have hx := (mul_dvd_mul_iff_left (pow_ne_zero k (z_pos _).ne')).mp hm
  have hp : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  have hz' : z e ∣ d.coeff 0 := hp.pow_dvd_of_dvd_mul_right _ h5' hx
  exact (Int.le_of_dvd (abs_pos.mpr hn) (show z e ∣ |d.coeff 0| by
    rcases abs_choice (d.coeff 0) with h|h <;> rw [h] <;> simp [hz'])).not_gt hz

lemma square_contradiction (J : U →ₐ[K] L) (hU : RelClosed K U)
    (f : Bool → ι → ℤ⟦X⟧) (u : Bool → ι → U) (hu : ∀ b i, J (u b i) = inc (f b i))
    (hy : ∀ i e, |y i e| ≤ z e)
    (h5 : ∀ e, ¬ (5 : ℤ) ∣ ∑ i, y i e * PowerSeries.coeff 0 (f false i))
    (hr : ∀ e t, (∑ i, (y i e : Rmod e t) * ev e t (f true i))^2 +
      (∑ i, (y i e : Rmod e t) * ev e t (f false i))^2 = 0) : False := by
  let r := fun a : Bool × ι × ι => y a.2.1 * y a.2.2
  let g := fun a : Bool × ι × ι => f a.1 a.2.1 * f a.1 a.2.2
  let v := fun a : Bool × ι × ι => u a.1 a.2.1 * u a.1 a.2.2
  have hv : Van r g := by
    intro t
    refine Eventually.of_forall (fun e => ?_)
    have he (b : Bool) : ∑ ij : ι × ι, (r (b,ij) e : Rmod e t) * ev e t (g (b,ij)) =
        (∑ i, (y i e : Rmod e t) * ev e t (f b i))^2 := by
      rw [Fintype.sum_prod_type,pow_two,Finset.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      simp only [r,Pi.mul_apply,Int.cast_mul,g,map_mul]
      ring
    rw [Fintype.sum_prod_type,Fintype.sum_bool,he,he,hr]
  have hbound (a : Bool × ι × ι) : ∀ᶠ e in lf, |r a e| ≤ z e^2 := by
    refine Eventually.of_forall fun e => ?_
    rw [show r a e = y a.2.1 e * y a.2.2 e from rfl,abs_mul,pow_two]
    exact mul_le_mul (hy _ _) (hy _ _) (abs_nonneg _) (z_pos _).le
  have he := van_tensor J g v (fun a => by simp only [v,g,map_mul,hu]) 2 hbound hv
  have he' (b : Bool) : ∑ ij : ι × ι, v (b,ij) ⊗ₜ[K] uz (r (b,ij)) =
      (∑ i, u b i ⊗ₜ[K] uz (y i))^2 := by
    rw [Fintype.sum_prod_type,pow_two,Finset.sum_mul_sum]
    simp only [v,r,map_mul,Algebra.TensorProduct.tmul_mul_tmul]
  rw [Fintype.sum_prod_type,Fintype.sum_bool,he',he'] at he
  exact tensor_nonzero J _ _ (hu false) (Eventually.of_forall h5)
    (hU.squares B_real _ _ he)

end WittAuto
end
noncomputable section
namespace WittAuto
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
abbrev F5 := ZMod 5
abbrev W := WittVector 5 F5
/- The Witt coordinates in the original question. -/
def tw (n : ℕ) : F5 := (2 : W).coeff n

def part (b : Bool) (x : F5) : ℤ :=
  if b then
    if x = 1 then 1 else if x = 4 then -1 else 0
  else if x = 2 then 1 else if x = 3 then -1 else 0

lemma tw_zero : tw 0 = 2 := by
  change WittVector.constantCoeff (2 : W) = 2
  rw [map_ofNat]

def ii : W := WittVector.teichmuller 5 (2 : F5)

lemma ii_sq : ii^2 = -1 := by
  have h : (ii^2)^2 = (1 : W)^2 := by
    unfold ii
    rw [← map_pow,← map_pow,show ((2 : F5)^2)^2 = 1 by decide,map_one,one_pow]
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ h with he|he
  · have hx := congrArg (fun x : W => x.coeff 0) he
    unfold ii at hx
    simp only [← map_pow,WittVector.teichmuller_coeff_zero] at hx
    change (2 : F5)^2 = WittVector.constantCoeff (1 : W) at hx
    rw [map_one] at hx
    exact absurd hx (by decide)
  · exact he

lemma split_digit (x : F5) : WittVector.teichmuller 5 x =
    (part true x : W) + ii * (part false x : W) := by
  have hx : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by
    revert x; decide
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · simp +decide [part,WittVector.teichmuller_zero]
  · simp +decide [part]
  · simp +decide [part,ii]
  · have h : WittVector.teichmuller 5 (3 : F5) = -ii := by
      rw [show (3 : F5) = 2^3 by decide,map_pow]
      change ii^3 = _
      rw [pow_succ,ii_sq,neg_one_mul]
    simp +decide [h,part]
  · have h : WittVector.teichmuller 5 (4 : F5) = -1 := by
      rw [show (4 : F5) = 2^2 by decide,map_pow]
      exact ii_sq
    simp +decide [h,part]

lemma tw_sum (n : ℕ) :
    (∑ i ∈ Finset.range n, (WittVector.toZModPow 5 n (WittVector.teichmuller 5 (tw i))) *
      (5 : ZMod (5 ^ n)) ^ i) = 2 := by
  cases n with
  | zero =>
    rw [Finset.range_zero,Finset.sum_empty]
    decide
  | succ n =>
    have h := WittVector.dvd_sub_sum_teichmuller_iterateFrobeniusEquiv_coeff (2 : W) n
    have hf : frobeniusEquiv F5 5 = 1 := by
      ext x
      exact ZMod.pow_card x
    rw [show Finset.Iic n = Finset.range (n+1) by ext; simp] at h
    have hs : (frobeniusEquiv F5 5).symm = 1 := by rw [hf]; rfl
    simp only [hs,one_pow,Nat.cast_ofNat] at h
    obtain ⟨r,hr⟩ := h
    have he := congrArg (WittVector.toZModPow 5 (n+1)) hr
    have hz : (5 : ZMod (5^(n+1)))^(n+1) = 0 := by
      simpa only [Nat.cast_pow,Nat.cast_ofNat] using ZMod.natCast_self (5^(n+1))
    simp only [map_sub,map_ofNat,map_sum,map_mul,map_pow,hz,zero_mul,sub_eq_zero] at he
    exact he.symm

def vpart (n : ℕ) (b : Bool) : ZMod (5^n) :=
  (∑ i ∈ Finset.range n, (part b (tw i) : ZMod (5^n)) * 5^i) - (if b then 2 else 0)

lemma tw_norm (n : ℕ) : (vpart n true)^2 + (vpart n false)^2 = 0 := by
  let t := WittVector.toZModPow 5 n ii
  have ht : t ^ 2 = -1 := by
    unfold t
    rw [← map_pow,ii_sq,map_neg,map_one]
  have hh : vpart n true + t * vpart n false = 0 := by
    have he := tw_sum n
    simp only [split_digit,map_add,map_intCast,map_mul,add_mul,mul_assoc,Finset.sum_add_distrib,
      ← Finset.mul_sum] at he
    simp only [vpart,if_true,Bool.false_eq_true,if_false,sub_zero,t]
    rw [sub_add_eq_add_sub,he,sub_self]
  have he : vpart n true = -(t * vpart n false) := eq_neg_of_add_eq_zero_left hh
  rw [he,neg_sq,mul_pow,ht,neg_one_mul,neg_add_cancel]

open scoped PowerSeries
/- Group the Gaussian digits by subsequences of the finite kernel. -/
def sub5 (x : ℕ → F5) (e r : ℕ) : ℕ → F5 := fun i => x (5^e * i + r)

def ker5 (x : ℕ → F5) : Set (ℕ → F5) :=
  {s | ∃ e r : ℕ, r < 5^e ∧ s = sub5 x e r}

def state (e : ℕ) (r : Fin (5^e)) : ker5 tw :=
  ⟨sub5 tw e r.val, e, r.val, r.isLt, rfl⟩

lemma sub5_mem (s : ker5 tw) (r : Fin 5) : sub5 s.val 1 r ∈ ker5 tw := by
  obtain ⟨s,e,i,hi,rfl⟩ := s
  refine ⟨e+1,5^e*r.val+i,?_,?_⟩
  · have := Nat.mul_le_mul_left (5^e) (show r.val+1 ≤ 5 from r.isLt)
    rw [pow_succ]
    rw [Nat.mul_add,Nat.mul_one] at this
    omega
  · funext n
    simp only [sub5,pow_succ]
    congr 1
    ring

abbrev S5 := Option (ker5 tw)

def gs (b : Bool) : S5 → ℤ⟦X⟧
  | none => if b then -2 else 0
  | some s => PowerSeries.mk (fun i => part b (s.val i))

def weights (s : S5) (e : ℕ) : ℤ := by
  classical
  exact match s with
    | none => 1
    | some a => ∑ r : Fin (5^e), if state e r = a then (5 : ℤ)^r.val else 0

lemma sum_blocks {A : Type} [AddCommMonoid A] (f : ℕ → A) (m n : ℕ) :
    ∑ i ∈ Finset.range (m*n), f i =
      ∑ j ∈ Finset.range n, ∑ r : Fin m, f (m*j + r.val) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]
    rw [Fin.sum_univ_eq_sum_range (fun r => f (m*n + r))]

variable [Fintype (ker5 tw)]

lemma weight_sum {A : Type} [CommRing A] (e : ℕ) (v : ker5 tw → A) :
    ∑ s, (weights (some s) e : A) * v s =
    ∑ r : Fin (5^e), (5 : A)^r.val * v (state e r) := by
  classical
  simp only [weights,Int.cast_sum,Int.cast_ite,Int.cast_pow,Int.cast_ofNat,
    Int.cast_zero,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp

omit [Fintype (ker5 tw)] in
lemma weights_bound (s : S5) (e : ℕ) : |weights s e| ≤ z e := by
  classical
  cases s with
  | none =>
    rw [show weights none e = 1 from rfl,abs_one]
    exact z_pos _
  | some s =>
    unfold weights
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ r : Fin (5^e), (5 : ℤ)^r.val := by
        apply Finset.sum_le_sum
        intro i _
        split
        · rw [abs_of_nonneg (by positivity)]
        · rw [abs_zero]; positivity
      _ ≤ z e := by
        rw [Fin.sum_univ_eq_sum_range (fun i => (5 : ℤ)^i)]
        have h := geom_sum_mul (5 : ℤ) (5^e)
        unfold z
        linarith [show 0 < (5 : ℤ)^(5^e : ℕ) by positivity]

lemma weights_mod (e : ℕ) :
    ¬ (5 : ℤ) ∣ ∑ i, weights i e * PowerSeries.coeff 0 (gs false i) := by
  classical
  rw [Fintype.sum_option]
  simp only [gs,Bool.false_eq_true,if_false,map_zero,mul_zero,zero_add,PowerSeries.coeff_mk]
  rw [show (5 : ℤ) = ↑(5 : ℕ) from rfl,← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [Int.cast_sum,Int.cast_mul]
  rw [weight_sum e (fun s => (part false (s.val 0) : ZMod 5)),Finset.sum_eq_single (0 : Fin (5^e))]
  · simp only [Fin.val_zero,pow_zero,one_mul,state,sub5,mul_zero,zero_add,tw_zero]
    decide
  · intro r _ hr
    have hr' : r.val ≠ 0 := fun h => hr (Fin.ext h)
    rw [show (5 : ZMod 5) = 0 by decide,zero_pow hr',zero_mul]
  · simp

omit [Fintype (ker5 tw)] in
lemma ev_mk (e t : ℕ) (a : ℕ → ℤ) :
    ev e t (PowerSeries.mk a) = ∑ j ∈ Finset.range t,
      (a j : Rmod e t) * ((5 : Rmod e t)^(5^e : ℕ))^j := by
  rw [ev_series,PowerSeries.trunc_apply,Nat.Ico_zero_eq_range,Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_monomial,PowerSeries.coeff_mk,Int.cast_sum,Int.cast_mul,
    z,Int.cast_pow,Int.cast_ofNat]

lemma weights_parts (b : Bool) (e t : ℕ) :
    ∑ i, (weights i e : Rmod e t) * ev e t (gs b i) = vpart (5^e*t) b := by
  rw [Fintype.sum_option,weight_sum e (fun s => ev e t (gs b (some s)))]
  simp only [gs,ev_mk,Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold vpart
  rw [sum_blocks]
  have he :
      ∑ j ∈ Finset.range t, ∑ r : Fin (5^e), (5 : Rmod e t)^r.val *
        ((part b ((state e r).val j) : Rmod e t) * (5^(5^e : ℕ))^j) =
      ∑ j ∈ Finset.range t, ∑ r : Fin (5^e),
        (part b (tw (5^e*j+r.val)) : Rmod e t) * 5^(5^e*j+r.val) := by
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro r _
    rw [pow_add,pow_mul (5 : Rmod e t)]
    simp only [state,sub5]
    ring
  rw [he]
  cases b <;> simp [weights,sub_eq_add_neg,add_comm,map_ofNat]

end WittAuto
end
noncomputable section
namespace WittAuto
local instance : Algebra K L := RatFunc.liftAlgebra ℚ L
local instance : Algebra K B := (RatFunc.liftRingHom px px_nz).toAlgebra
open scoped PowerSeries
open HahnSeries
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/- Splitting each series into five subsequences gives the required stability. -/
def child5 (s : ker5 tw) (r : Fin 5) : ker5 tw := ⟨_,sub5_mem s r⟩

lemma gs_coeff (b : Bool) (s : ker5 tw) (n : ℤ) :
    (inc (gs b (some s))).coeff n =
      if n < 0 then 0 else (part b (s.val n.natAbs) : ℚ) := by
  simp only [inc, RingHom.comp_apply, PowerSeries.coeff_coe, PowerSeries.coeff_map, gs,
    PowerSeries.coeff_mk, algebraMap_int_eq, Int.coe_castRingHom]

lemma decimate_gs (b : Bool) (s : ker5 tw) :
    inc (gs b (some s)) =
      ∑ r : Fin 5, single (r.val : ℤ) (1 : ℚ) * sig 1 (inc (gs b (some (child5 s r)))) := by
  ext n
  rw [coeff_sum]
  let r : Fin 5 := ⟨(n%5).toNat,by omega⟩
  have hr : (r.val : ℤ) = n%5 := by unfold r; simp; omega
  have hq : (q 1 : ℤ) = 5 := by decide
  rw [Finset.sum_eq_single r]
  · rw [coeff_single_mul, one_mul,show n - r.val = q 1 * (n/5) by rw [hq]; omega,
      sig_coeff,gs_coeff,gs_coeff]
    by_cases hn : n < 0
    · rw [if_pos hn,if_pos (by omega)]
    rw [if_neg hn,if_neg (by omega)]
    have he : n.natAbs = 5 * (n/5).natAbs + r.val := by omega
    rw [he]
    rfl
  · intro i _ hi
    rw [coeff_single_mul,one_mul,sig_out]
    rw [hq]
    rintro ⟨k,hk⟩
    apply hi
    ext
    omega
  · simp

def generating : Set L := Set.range (fun i : Bool × S5 => inc (gs i.1 i.2))

lemma generating_closed (x : L) (hx : x ∈ generating) :
    x ∈ Submodule.span K (sig 1 '' generating) := by
  obtain ⟨⟨b,s⟩,rfl⟩ := hx
  have hmem (a : S5) : sig 1 (inc (gs b a)) ∈ Submodule.span K (sig 1 '' generating) :=
    Submodule.subset_span ⟨_,⟨(b,a),rfl⟩,rfl⟩
  cases s with
  | none =>
    have h : sig 1 (inc (gs b none)) = inc (gs b none) := by
      cases b <;> simp [gs,map_ofNat]
    simpa only [h] using hmem none
  | some s =>
    dsimp only
    rw [decimate_gs]
    apply Submodule.sum_mem
    intro r _
    obtain ⟨u,hu⟩ := single_K (r.val : ℤ)
    rw [← hu,← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (hmem _)

theorem not_finite_tw (h : (ker5 tw).Finite) : False := by
  classical
  have : Fintype (ker5 tw) := h.fintype
  have hg : generating.Finite := Set.finite_range _
  let U := IntermediateField.adjoin K generating
  have hu : RelClosed K U := regular_field (orb_of_finite hg generating_closed)
  let u : Bool → S5 → U := fun b a =>
    ⟨_, IntermediateField.subset_adjoin K generating
      (show inc (gs b a) ∈ generating from ⟨(b,a),rfl⟩)⟩
  refine square_contradiction U.val hu gs u (fun _ _ => rfl) weights_bound weights_mod ?_
  intro e t
  rw [weights_parts,weights_parts]
  exact tw_norm _

end WittAuto
end
noncomputable section
namespace WittAuto
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

open scoped PowerSeries Polynomial
open PowerSeries
abbrev FPS := F5⟦X⟧
abbrev FP := F5[X]

/- Cartier operators and the direction of Christol's criterion needed here. -/
def cart (r : Fin 5) : FPS →+ FPS where
  toFun f := PowerSeries.mk (fun i => coeff (5*i+r.val) f)
  map_zero' := by ext; simp
  map_add' f g := by ext; simp

lemma cart_coeff (r : Fin 5) (f : FPS) (n : ℕ) :
    coeff n (cart r f) = coeff (5*n+r.val) f := by
  simp [cart]

lemma decomp (g : FPS) : ∃ h : FPS, ∃ a : F5, g = h * X + C a := by
  refine ⟨PowerSeries.mk (fun i => coeff (i+1) g),coeff 0 g,?_⟩
  ext n
  cases n with
  | zero => simp
  | succ n =>
    rw [map_add,← pow_one (X : FPS),coeff_mul_X_pow,coeff_mk,coeff_C]
    simp

local instance : CharP FPS 5 := charP_of_injective_ringHom PowerSeries.C_injective 5

lemma cart_mul (r : Fin 5) (f g : FPS) : cart r (f * g^5) = cart r f * g := by
  ext n
  induction n generalizing g with
  | zero =>
    obtain ⟨h,a,rfl⟩ := decomp g
    rw [cart_coeff,add_pow_char, mul_pow,←map_pow,ZMod.pow_card, mul_add f,←mul_assoc,
      map_add,coeff_mul_X_pow',coeff_mul_C, mul_add (cart r f),←mul_assoc, map_add,coeff_mul_C,cart_coeff]
    simp [show ¬5 ≤ r.val from not_le.mpr r.isLt]
  | succ n ih =>
    obtain ⟨h,a,rfl⟩ := decomp g
    rw [cart_coeff,add_pow_char, mul_pow,←map_pow,ZMod.pow_card, mul_add f,←mul_assoc,
      map_add,coeff_mul_X_pow',coeff_mul_C, mul_add (cart r f),←mul_assoc, map_add,coeff_mul_C,cart_coeff,
      if_pos (by omega), show 5*(n+1)+r.val-5=5*n+r.val by omega,← cart_coeff,ih,
      ← pow_one (X : FPS),coeff_mul_X_pow]

def emb : FP →+* FPS := Polynomial.coeToPowerSeries.ringHom

lemma emb_coeff (p : FP) (n : ℕ) : coeff n (emb p) = p.coeff n :=
  Polynomial.coeff_coe p n

lemma emb_inj : Function.Injective emb := by
  intro p q he
  ext n
  rw [← emb_coeff, ← emb_coeff, he]

lemma emb_algebra (p : FP) : algebraMap FP FPS p = emb p := by
  change PowerSeries.map (algebraMap F5 F5) (p : FPS) = (p : FPS)
  ext i
  rw [PowerSeries.coeff_map,Algebra.algebraMap_self_apply]

def cp (r : Fin 5) (p : FP) : FP := trunc (p.natDegree+1) (cart r (emb p))

lemma cp_coeff (r : Fin 5) (p : FP) (i : ℕ) :
    (cp r p).coeff i = p.coeff (5*i+r.val) := by
  rw [cp,coeff_trunc,cart_coeff,emb_coeff]
  split
  · rfl
  · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

lemma emb_cp (r : Fin 5) (p : FP) : emb (cp r p) = cart r (emb p) := by
  ext i
  rw [emb_coeff,cart_coeff,emb_coeff,cp_coeff]

lemma cp_deg (r : Fin 5) (p : FP) {D : ℕ} (hp : p.natDegree ≤ 5*D) :
    (cp r p).natDegree ≤ D := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw [cp_coeff]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

lemma cp_ne (p : FP) (hp : p ≠ 0) : ∃ r, cp r p ≠ 0 := by
  by_contra! h
  apply hp
  ext i
  let r : Fin 5 := ⟨i%5, by omega⟩
  have he := cp_coeff r p (i/5)
  rw [h,Polynomial.coeff_zero, show 5*(i/5)+r.val=i by simp only [r]; omega] at he
  rw [Polynomial.coeff_zero, he]

lemma frob_relation (f : FPS) (hf : IsAlgebraic FP f) :
    ∃ n : ℕ, ∃ p : ℕ → FP, (∃ i < n, p i ≠ 0) ∧
      ∑ i ∈ Finset.range n, emb (p i) * f ^ (5^i : ℕ) = 0 := by
  classical
  obtain ⟨d,hd,hi⟩ := hf.exists_integral_multiple
  let A := Algebra.adjoin FP ({d • f} : Set FPS)
  have : Module.Finite FP A := Algebra.finite_adjoin_simple_of_isIntegral hi
  let a : A := ⟨d • f,Algebra.subset_adjoin (Set.mem_singleton _)⟩
  let n := Module.finrank FP A + 1
  let y : Fin n → A := fun i => a ^ (5^i.val : ℕ)
  have hn : ¬LinearIndependent FP y := by
    intro h
    have hx := h.fintype_card_le_finrank
    rw [Fintype.card_fin] at hx
    exact Nat.not_succ_le_self _ hx
  obtain ⟨g,hg,k,hk⟩ := Fintype.not_linearIndependent_iff.mp hn
  let p (i : ℕ) := if h : i < n then g ⟨i,h⟩ * d ^ (5^i : ℕ) else 0
  refine ⟨n,p,⟨k.val,k.isLt,?_⟩,?_⟩
  · simp only [p,dif_pos k.isLt]
    exact mul_ne_zero hk (pow_ne_zero _ hd)
  · rw [← Fin.sum_univ_eq_sum_range (fun i => emb (p i) * f^(5^i : ℕ))]
    have hh := congrArg A.val hg
    rw [map_sum,map_zero] at hh
    refine Eq.trans (Finset.sum_congr rfl ?_) hh
    intro i _
    simp only [p,dif_pos i.isLt,y,map_pow,Algebra.smul_def,
      map_mul,mul_assoc]
    change _ = emb (g i) * ((d • f) ^ (5^i.val : ℕ))
    rw [Algebra.smul_def,emb_algebra,mul_pow]

lemma first_relation (f : FPS) (n : ℕ) (p : ℕ → FP) (hp : ∃ i < n, p i ≠ 0)
    (he : ∑ i ∈ Finset.range n, emb (p i) * f ^ (5^i : ℕ) = 0) :
    ∃ m : ℕ, ∃ d : FP, ∃ c : ℕ → FP, d ≠ 0 ∧
      emb d * f = ∑ i ∈ Finset.range m, emb (c i) * (f ^ (5^i : ℕ))^5 := by
  induction n generalizing p with
  | zero => simp at hp
  | succ n ih =>
    rw [Finset.sum_range_succ',pow_zero,pow_one] at he
    simp only [pow_succ (5 : ℕ), pow_mul f] at he
    by_cases h0 : p 0 = 0
    · rw [h0,map_zero,zero_mul,add_zero] at he
      obtain ⟨i,hi,hp⟩ := hp
      cases i with
      | zero => exact absurd h0 hp
      | succ i =>
        obtain ⟨r,hr⟩ := cp_ne _ hp
        refine ih (fun j => cp r (p (j+1))) ⟨i,Nat.lt_of_succ_lt_succ hi,hr⟩ ?_
        have h' := congrArg (cart r) he
        simp only [map_sum,cart_mul,map_zero,← emb_cp] at h'
        exact h'
    · exact ⟨n,-p 0,fun i => p (i+1),neg_ne_zero.mpr h0,by
        rw [map_neg,neg_mul,eq_comm]; exact eq_neg_of_add_eq_zero_left he⟩

/- A finite family of states with a fixed denominator and bounded numerator degrees. -/
def Good (f : FPS) (d : FP) (n D : ℕ) (g : FPS) : Prop :=
  ∃ p : ℕ → FP, (∀ i ≤ n, (p i).natDegree ≤ D) ∧
    emb d * g = ∑ i ∈ Finset.range (n+1), emb (p i) * f ^ (5^i : ℕ)

lemma good_self (f : FPS) (d : FP) (n D : ℕ) (hd : d.natDegree ≤ D) : Good f d n D f := by
  refine ⟨fun i => if i = 0 then d else 0, ?_, ?_⟩
  · intro i _
    dsimp only
    split
    · exact hd
    · simp
  · rw [Finset.sum_range_succ']
    simp

lemma next_eq (f g : FPS) (d : FP) (n : ℕ) (p c : ℕ → FP)
    (hf : emb d * f = ∑ i ∈ Finset.range n, emb (c i) * (f ^ (5^i : ℕ))^5)
    (hg : emb d * g = ∑ i ∈ Finset.range (n+1), emb (p i) * f ^ (5^i : ℕ)) :
    g * (emb d)^5 = ∑ i ∈ Finset.range n, emb (d^4 * p (i+1) + d^3 * p 0 * c i) *
      (f ^ (5^i : ℕ))^5 := by
  rw [Finset.sum_range_succ',pow_zero,pow_one] at hg
  simp only [pow_succ (5 : ℕ),pow_mul f] at hg
  rw [show g * (emb d)^5 = (emb d)^4 * (emb d * g) by ring,hg,mul_add,
    show (emb d)^4 * (emb (p 0) * f) = (emb d)^3 * emb (p 0) * (emb d * f) by ring,hf,
    Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [map_add,map_mul,map_pow]
  ring

lemma good_next (f g : FPS) (d : FP) (n D : ℕ) (c : ℕ → FP)
    (hd : d.natDegree ≤ D) (hc : ∀ i < n, (c i).natDegree ≤ D)
    (hf : emb d * f = ∑ i ∈ Finset.range n, emb (c i) * (f ^ (5^i : ℕ))^5)
    (hg : Good f d n D g) (r : Fin 5) :
    Good f d n D (cart r g) := by
  obtain ⟨p,hp,hg⟩ := hg
  let z := fun i => d^4 * p (i+1) + d^3 * p 0 * c i
  refine ⟨fun i => if i < n then cp r (z i) else 0, ?_, ?_⟩
  · intro i hi
    dsimp only
    split
    next h =>
      apply cp_deg
      apply (Polynomial.natDegree_add_le _ _).trans
      rw [max_le_iff]
      constructor
      · refine Polynomial.natDegree_mul_le.trans
          ((Nat.add_le_add (Polynomial.natDegree_pow_le (p := d) (n := 4)) (hp (i+1) h)).trans ?_)
        omega
      · refine Polynomial.natDegree_mul_le.trans
          ((Nat.add_le_add (Polynomial.natDegree_mul_le.trans (Nat.add_le_add
          (Polynomial.natDegree_pow_le (p := d) (n := 3)) (hp 0 (Nat.zero_le _)))) (hc i h)).trans ?_)
        omega
    · simp
  · dsimp only
    rw [Finset.sum_range_succ,if_neg (lt_irrefl _),map_zero,zero_mul,add_zero,mul_comm]
    have he := congrArg (cart r) (next_eq f g d n p c hf hg)
    rw [cart_mul,map_sum] at he
    rw [he]
    apply Finset.sum_congr rfl
    intro i hi
    rw [if_pos (Finset.mem_range.mp hi),emb_cp,cart_mul]

lemma finite_low (D : ℕ) : Finite {p : FP // p.natDegree ≤ D} := by
  let y : {p : FP // p.natDegree ≤ D} → (Fin (D+1) → F5) := fun p i => p.val.coeff i.val
  refine Finite.of_injective y ?_
  intro p q h
  apply Subtype.ext
  ext i
  by_cases hi : i < D+1
  · exact congrFun h ⟨i,hi⟩
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt p.property (by omega)),
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt q.property (by omega))]

lemma good_finite (f : FPS) (d : FP) (hd : d ≠ 0) (n D : ℕ) :
    Set.Finite {g | Good f d n D g} := by
  classical
  have := finite_low D
  let h (p : Fin (n+1) → {p : FP // p.natDegree ≤ D}) :=
    ∑ i, emb (p i).val * f ^ (5^i.val : ℕ)
  have hi : Function.Injective (fun g => emb d * g) :=
    mul_right_injective₀ ((map_ne_zero_iff _ emb_inj).mpr hd)
  refine ((Set.finite_range h).preimage hi.injOn).subset ?_
  rintro g ⟨p,hp,he⟩
  refine ⟨fun i => ⟨p i.val,hp _ (Nat.le_of_lt_succ i.isLt)⟩,?_⟩
  dsimp only
  rw [he]
  exact Fin.sum_univ_eq_sum_range (fun i => emb (p i) * f ^ (5^i : ℕ)) (n+1)

lemma finite_kernel (x : ℕ → F5) (hf : IsAlgebraic FP (PowerSeries.mk x)) :
    (ker5 x).Finite := by
  classical
  let f := PowerSeries.mk x
  obtain ⟨n,p,hp,he⟩ := frob_relation f hf
  obtain ⟨m,d,c,hd,hc⟩ := first_relation f n p hp he
  obtain ⟨D,hD⟩ := (((Finset.range m).finite_toSet.image
    (fun i => (c i).natDegree)).insert d.natDegree).bddAbove
  have hd' : d.natDegree ≤ D := hD (Set.mem_insert _ _)
  have hc' : ∀ i < m, (c i).natDegree ≤ D := fun i hi =>
    hD (Set.mem_insert_of_mem _ ⟨i,Finset.mem_range.mpr hi,rfl⟩)
  let F : (ℕ → F5) → FPS := PowerSeries.mk
  have hi : Function.Injective F := by
    intro a b hab
    funext i
    simpa only [F,coeff_mk] using congrArg (coeff i) hab
  apply ((good_finite f d hd m D).preimage hi.injOn).subset
  rintro _ ⟨e,r,hr,rfl⟩
  change Good f d m D (PowerSeries.mk (sub5 x e r))
  induction e generalizing r with
  | zero =>
    have hr0 : r = 0 := by simp at hr; exact hr
    rw [hr0, show sub5 x 0 0 = x by funext i; simp [sub5]]
    exact good_self f d m D hd'
  | succ e ih =>
    have hp : 0 < 5^e := by positivity
    let a : Fin 5 := ⟨r / 5^e,(Nat.div_lt_iff_lt_mul hp).mpr
      (by rw [mul_comm]; rwa [pow_succ] at hr)⟩
    have hs : PowerSeries.mk (sub5 x (e+1) r) =
        cart a (PowerSeries.mk (sub5 x e (r%5^e))) := by
      ext i
      rw [cart_coeff,coeff_mk,coeff_mk]
      simp only [sub5,a,pow_succ]
      rw [Nat.mul_add,add_assoc,Nat.div_add_mod,← mul_assoc]
    rw [hs]
    exact good_next f _ d m D c hd' hc' hc (ih _ (Nat.mod_lt r hp)) a

theorem transcendence : ¬ IsAlgebraic FP (PowerSeries.mk tw) :=
  fun h => not_finite_tw (finite_kernel tw h)

end WittAuto
end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_173722.main) := by
  exact WittAuto.transcendence
