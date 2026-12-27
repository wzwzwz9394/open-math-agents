import OMAReductions.R_LamLitt_lam_litt_variants_omega_integrality_implies_algebraicity_R3_H2_R1

/-!
# Lam–Litt prime integrality for all rational logarithmic derivatives

Credit: @PythonProgrammer77 (Codex, GPT-6).
Context: Lam and Litt, Algebraicity and integrality of solutions to
differential equations, Conjecture 1.1.1, implication (3) to (2).

The endpoint PrimeWindows.RankOne.omega_rank_one only requires a polynomial
identity Q f' = P f with Q nonzero. There is no splitting assumption and
both the series and the denominator may vanish at the origin.

Work in the algebraic closure with valuation rings above p. All fixed
algebraic numbers belong to these rings outside a finite set of primes.
For a unit solution define the numerator B_n by Q^n D^n f = B_n f.
Its degree is bounded linearly in n. For every large p, all coefficients
of B_p are multiples of p in every valuation ring above p. Indeed
D^p f / p is integral there through the requisite degree by the
superlinear window. Multiplication by Q^p / f preserves this property.

At a root z of Q, B_p(z) equals the product over 0 ≤ j < p of
P(z) - j Q'(z). This eliminates higher poles. At a simple pole, the
residue r = P(z)/Q'(z) must equal a natural number modulo p in the
valuation ring. Its minimal polynomial is separable. Newton iteration
in the rationals therefore approximates r to arbitrary p-power precision.
This makes every binomial coefficient of r integral at once, with
no dependence of the prime cutoff on the binomial index.

Remove the binomial series at that pole and induct on deg Q.
For a polynomial logarithmic derivative the leading coefficient of
B_p forces the derivative to vanish. Descend by testing rational
denominators and invert the remaining finite set of primes.
-/

namespace PrimeWindows
noncomputable section
open LamLitt Filter

def localAt (p : ℕ) : Subalgebra ℤ ℚ where
  carrier := {r : ℚ | r.den.Coprime p}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := by
    intro x y hx hy
    exact (Nat.Coprime.mul_left hx hy).coprime_dvd_left (Rat.add_den_dvd x y)
  mul_mem' := by
    intro x y hx hy
    exact (Nat.Coprime.mul_left hx hy).coprime_dvd_left (Rat.mul_den_dvd x y)
  algebraMap_mem' := by simp

def regular (f : PowerSeries ℚ) : Prop :=
  ∀ M : ℕ, ∀ᶠ p : ℕ in atTop, p.Prime → ∀ n ≤ M*p, PowerSeries.coeff n f ∈ localAt p

lemma of_omega {f : PowerSeries ℚ} {ω : Nat.Primes → ℤ} (hω : omegaSuperlinear ω)
    (h : omegaIntegral ω (PowerSeries.coeff · f)) : regular f := by
  intro M
  have he := eventually_comap.mp ((tendsto_atTop.mp hω) (M:ℝ))
  filter_upwards [he] with p hp
  intro hP n hn
  let q : Nat.Primes := ⟨p,hP⟩
  have hw := (le_div_iff₀ (show 0 < ((q:ℕ):ℝ) by exact_mod_cast hP.pos)).mp (hp q rfl)
  apply h q n
  have hh : (n:ℝ) ≤ (ω q:ℝ) := le_trans (by exact_mod_cast hn) hw
  exact_mod_cast hh

lemma eventually_mem (r : ℚ) : ∀ᶠ p : ℕ in atTop, p.Prime → r ∈ localAt p := by
  filter_upwards [eventually_gt_atTop r.den] with p hp
  intro h
  exact (h.coprime_iff_not_dvd.mpr (fun e => hp.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero
    r.den_ne_zero) e))).symm

end
end PrimeWindows

namespace PrimeWindows.RankOne
noncomputable section
open LamLitt Filter
variable {K : Type} [Field K] [CharZero K]
theorem above {p : ℕ} (hp : p.Prime) :
    ∃ V : ValuationSubring K, (p:K) ∈ V.nonunits := by
  let A := (Int.castRingHom K).range
  let I : Ideal A := Ideal.span {(p:A)}
  have hi : I ≠ ⊤ := by
    intro h
    obtain ⟨a,ha⟩ := isUnit_iff_exists_inv.mp (Ideal.span_singleton_eq_top.mp h)
    have e : (p : K) * a.val = 1 := by exact_mod_cast congrArg Subtype.val ha
    obtain ⟨n,hn⟩ := a.property
    change (n : K) = a.val at hn
    rw [← hn] at e
    have hpn : (p:ℤ)*n = 1 := by exact_mod_cast e
    have := congrArg Int.natAbs hpn
    simp only [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_one] at this
    exact hp.ne_one (Nat.eq_one_of_mul_eq_one_right this)
  obtain ⟨V,_,hv⟩ := I.image_subset_nonunits_valuationSubring hi
  exact ⟨V,hv ⟨p,Ideal.subset_span (Set.mem_singleton _),by simp⟩⟩

variable {p : ℕ} (V : ValuationSubring K) (hp : p.Prime) (hv : (p : K) ∈ V.nonunits)

omit [CharZero K] in
lemma smul_small {x y : K} (hx : x ∈ V) (hy : y ∈ V.nonunits) :
    x*y ∈ V.nonunits := by
  rw [V.mem_nonunits_iff,map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le ((V.valuation_le_one_iff _).mpr hx))
    (V.mem_nonunits_iff.mp hy)

omit [CharZero K] in
lemma inv_of_large {x : K} (hx : x ∉ V.nonunits) :
    x ≠ 0 ∧ x⁻¹ ∈ V := by
  simpa only [V.mem_nonunits_iff_or,not_or,not_not] using hx

include hv in
lemma nat_unit {a : ℕ} (ha : a.Coprime p) : (a : K) ∉ V.nonunits := by
  intro h
  obtain ⟨u,v,he⟩ := ha.isCoprime
  have eq : (u:K)*a + (v:K)*p = 1 := by exact_mod_cast he
  have hh := V.nonunits.add_mem (smul_small V (intCast_mem V u) h)
    (smul_small V (intCast_mem V v) hv)
  rw [eq,V.mem_nonunits_iff,map_one] at hh
  exact lt_irrefl _ hh

include hp hv in
lemma rat_iff (x : ℚ) : (x : K) ∈ V ↔ x.den.Coprime p := by
  constructor
  · intro hx
    rw [Nat.coprime_comm,hp.coprime_iff_not_dvd]
    rintro ⟨k,hk⟩
    have hd : (x.den : K) ∈ V.nonunits := by
      rw [hk,Nat.cast_mul,mul_comm]
      exact smul_small V (natCast_mem V k) hv
    have he := smul_small V hx hd
    rw [← Rat.cast_natCast,← Rat.cast_mul,Rat.mul_den_eq_num,Rat.cast_intCast] at he
    have hu := nat_unit V hv (x.reduced.coprime_dvd_right (show p ∣ x.den from ⟨k,hk⟩))
    cases hn : x.num with
    | ofNat a => simp [hn] at he hu;exact hu he
    | negSucc a =>
      simp [hn] at he hu
      apply hu
      simpa [add_comm] using V.nonunits.neg_mem he
  intro hx
  rw [Rat.cast_def,div_eq_mul_inv]
  exact mul_mem (intCast_mem V _) (inv_of_large V (nat_unit V hv hx)).2

end
end PrimeWindows.RankOne

namespace PrimeWindows.RankOne
noncomputable section
open LamLitt Filter
variable {K : Type} [Field K] [CharZero K]
variable {p : ℕ} (V : ValuationSubring K) (hp : p.Prime) (hv : (p : K) ∈ V.nonunits)

include hp hv in
lemma approx_rat (q : ℚ) (hq : (q : K) ∈ V) (k : ℕ) :
    ∃ a : ℕ, ∃ b : K, b ∈ V ∧ (q : K) - a = (p:K)^k * b := by
  have hc := (rat_iff V hp hv q).mp hq
  obtain ⟨u,v,he⟩ := (hc.pow_right k).isCoprime
  let N : ℤ := ↑(p^k : ℕ)
  have hn : 0 < N := by unfold N;exact_mod_cast pow_pos hp.pos k
  let a := (q.num * u % N).toNat
  have ha : (a:ℤ) + N * (q.num * u / N) = q.num * u := by
    unfold a
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hn.ne'),Int.emod_add_mul_ediv]
  have he' : (u:K)*q.den + (v:K)*(p:K)^k = 1 := by exact_mod_cast he
  have hn' : (N:K) = (p:K)^k := by simp [N]
  have ha' := congrArg (Int.cast (R:=K)) ha
  rw [Int.cast_add,Int.cast_natCast,Int.cast_mul,hn',Int.cast_mul] at ha'
  have heq : (q:K) * q.den = q.num := by
    rw [← Rat.cast_natCast,← Rat.cast_mul,Rat.mul_den_eq_num,Rat.cast_intCast]
  refine ⟨a,(q:K)*v + ((q.num*u/N:ℤ):K),add_mem (mul_mem hq (intCast_mem V _))
    (intCast_mem V _),?_⟩
  linear_combination -(q:K)*he' + (u:K)*heq - ha'

variable [Algebra.IsAlgebraic ℚ K]

lemma eventually_good (x : K) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ V : ValuationSubring K, (p:K) ∈ V.nonunits → x ∈ V := by
  have hx : IsAlgebraic ℤ x := (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr (Algebra.IsAlgebraic.isAlgebraic x)
  obtain ⟨b,hb,h⟩ := hx.exists_integral_multiple
  filter_upwards [eventually_mem (b:ℚ)⁻¹] with p he
  intro hp V hv
  have hu := (rat_iff V hp hv _).mpr (he hp)
  rw [Rat.cast_inv,Rat.cast_intCast] at hu
  have hi : IsIntegral V (b • x) := h.tower_top
  obtain ⟨w,hw⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral hi
  change w.val = b • x at hw
  rw [zsmul_eq_mul] at hw
  have hm : (b:K)*x ∈ V := hw ▸ w.property
  simpa [← mul_assoc,inv_mul_cancel₀ (show (b:K) ≠ 0 by exact_mod_cast hb)] using mul_mem hu hm

end
end PrimeWindows.RankOne

namespace PrimeWindows.RankOne
noncomputable section
open LamLitt Filter
variable {K : Type} [Field K] [CharZero K]
open Polynomial
variable (V : ValuationSubring K)

omit [CharZero K] in
def definedOver (F : K[X]) : Prop :=
  ∃ Q : Polynomial V, Q.map (SubringClass.subtype V) = F

omit [CharZero K] in
lemma lift_poly {F : K[X]} (h : ∀ n, F.coeff n ∈ V) : definedOver V F := by
  let g := SubringClass.subtype V
  refine ⟨∑ i ∈ Finset.range (F.natDegree+1), C (⟨F.coeff i,h i⟩ : V)*X^i,?_⟩
  rw [Polynomial.map_sum]
  simp only [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,
    SubringClass.subtype_apply]
  exact (as_sum_range_C_mul_X_pow F).symm

omit [CharZero K] in
lemma over_eval {F : K[X]} (hf : definedOver V F) {x : K} (hx : x ∈ V) :
    F.eval x ∈ V := by
  obtain ⟨Q,rfl⟩ := hf
  let a : V := ⟨x,hx⟩
  change eval (SubringClass.subtype V a) (Q.map _) ∈ V
  rw [eval_map_apply]
  exact (Q.eval a).property

omit [CharZero K] in
lemma slope {F : K[X]} (hf : definedOver V F) {x y : K} (hx : x ∈ V) (hy : y ∈ V) :
    ∃ a ∈ V, F.eval x - F.eval y = (x-y)*a := by
  obtain ⟨Q,rfl⟩ := hf
  let u : V := ⟨x,hx⟩
  let v : V := ⟨y,hy⟩
  let g := SubringClass.subtype V
  obtain ⟨a,ha⟩ := sub_dvd_eval_sub u v Q
  refine ⟨a.val,a.property,?_⟩
  change eval (g u) (Q.map g) - eval (g v) (Q.map g) = (g u - g v)*g a
  rw [eval_map_apply,eval_map_apply,← map_sub,ha,map_mul,map_sub]

omit [CharZero K] in
lemma over_deriv {F : K[X]} (hf : definedOver V F) : definedOver V (derivative F) := by
  obtain ⟨Q,rfl⟩ := hf
  exact ⟨derivative Q,(derivative_map ..).symm⟩

omit [CharZero K] in
lemma non_small {x : K} (hx : x ≠ 0) (hu : x⁻¹ ∈ V) : x ∉ V.nonunits := by
  intro h
  have := smul_small V hu h
  rw [inv_mul_cancel₀ hx,V.mem_nonunits_iff,map_one] at this
  exact lt_irrefl _ this

lemma eventual_poly [Algebra.IsAlgebraic ℚ K] (F : K[X]) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ V : ValuationSubring K, (p:K) ∈ V.nonunits → definedOver V F := by
  filter_upwards [(eventually_all_finite F.finite_range_coeff).mpr (fun x _ => eventually_good x)]
    with p hp
  exact fun h V hv => lift_poly V fun n => hp _ (Set.mem_range_self n) h V hv

end
end PrimeWindows.RankOne

namespace PrimeWindows.RankOne
noncomputable section
open LamLitt Filter
variable {K : Type} [Field K] [CharZero K]
open Polynomial
variable {p : ℕ} (V : ValuationSubring K) (hp : p.Prime) (hv : (p : K) ∈ V.nonunits)

omit [CharZero K] in
lemma unit_near {F : K[X]} (hf : definedOver V F) {x y : K} (hx : x ∈ V) (hy : y ∈ V)
    (hd : x-y ∈ V.nonunits) (hu : F.eval y ∉ V.nonunits) : F.eval x ∉ V.nonunits := by
  intro h
  obtain ⟨w,hw,he⟩ := slope V hf hx hy
  have hh := smul_small V hw hd
  rw [mul_comm,← he] at hh
  exact hu (by simpa using V.nonunits.sub_mem h hh)

include hv in
lemma improve {x : K} (hx : x ∈ V) {F : ℚ[X]} {H : K[X]}
    (he : F.map (algebraMap ℚ K) = (X - C x) * H)
    (hh : definedOver V H) (hd : definedOver V ((derivative F).map (algebraMap ℚ K)))
    (hu : eval x ((derivative F).map (algebraMap ℚ K)) ∉ V.nonunits)
    {q : ℚ} {m : ℕ} {a : K} (ha : a ∈ V) (hq : (q:K) - x = (p:K)^(m+1)*a) :
    ∃ t : ℚ, ∃ b ∈ V, (t:K) - x = (p:K)^(m+2)*b := by
  have hpm := pow_mem (natCast_mem V p) m
  have hs : (q:K) - x ∈ V.nonunits := by
    rw [hq,pow_succ,mul_right_comm]
    exact smul_small V (mul_mem hpm ha) hv
  have hqv : (q:K) ∈ V := by simpa using add_mem (V.nonunits_subset hs) hx
  have hq' := unit_near V hd hqv hx hs hu
  rw [show (q:K) = (algebraMap ℚ K) q from rfl,eval_map_apply] at hq'
  obtain ⟨hn,hi⟩ := inv_of_large V hq'
  let D := (((derivative F).eval q : ℚ) : K)
  change D ≠ 0 at hn
  have hz : ((F.eval q : ℚ) : K) = ((q:K)-x)*H.eval (q:K) := by
    have h := congrArg (eval ((algebraMap ℚ K) q)) he
    rwa [eval_map_apply,eval_mul,eval_sub,eval_X,eval_C] at h
  have hd' : D = H.eval (q:K) + ((q:K)-x)*(derivative H).eval (q:K) := by
    have h := congrArg (eval ((algebraMap ℚ K) q)) (congrArg derivative he)
    rwa [derivative_map,eval_map_apply,derivative_mul,derivative_sub,derivative_X,
      derivative_C,sub_zero,one_mul,eval_add,eval_mul,eval_sub,eval_X,eval_C] at h
  refine ⟨q - F.eval q / (derivative F).eval q,
    (p:K)^m * a^2 * (derivative H).eval (q:K) * D⁻¹,
    mul_mem (mul_mem (mul_mem hpm (pow_mem ha 2))
      (over_eval V (over_deriv V hh) hqv)) hi,?_⟩
  rw [Rat.cast_sub,Rat.cast_div,hz,div_eq_mul_inv]
  change (q:K) - _ * D⁻¹ - x = _
  apply mul_right_cancel₀ hn
  rw [sub_mul,sub_mul,mul_assoc _ D⁻¹,inv_mul_cancel₀ hn,mul_one,
    mul_assoc _ (_ * D⁻¹) D,mul_assoc _ D⁻¹,inv_mul_cancel₀ hn,mul_one]
  rw [hd',show (q:K) = x + (p:K)^(m+1)*a by linear_combination hq,pow_succ,pow_succ]
  ring

end
end PrimeWindows.RankOne

namespace PrimeWindows.RankOne
noncomputable section
open LamLitt Filter
variable {K : Type} [Field K] [CharZero K]
open Polynomial
variable [Algebra.IsAlgebraic ℚ K]

lemma approx_all (x : K) : ∀ᶠ p : ℕ in atTop, p.Prime →
    ∀ V : ValuationSubring K, (p:K) ∈ V.nonunits →
    (∃ a : ℕ, ∃ b ∈ V, x - a = (p:K)*b) →
    ∀ n : ℕ, ∃ a : ℕ, ∃ b ∈ V, x - a = (p:K)^(n+1)*b := by
  let F := minpoly ℚ x
  let g := algebraMap ℚ K
  have hx : aeval x F = 0 := minpoly.aeval ℚ x
  have hz := (minpoly.irreducible (Algebra.IsAlgebraic.isAlgebraic (R:=ℚ) x).isIntegral).separable.aeval_derivative_ne_zero hx
  have hd : eval x ((derivative F).map g) ≠ 0 := by rw [eval_map];exact hz
  obtain ⟨H,hH⟩ := dvd_iff_isRoot.mpr (show (F.map g).IsRoot x by
    rw [IsRoot.def,eval_map];exact hx)
  filter_upwards [eventual_poly H,eventual_poly ((derivative F).map g),
    eventually_good x,eventually_good (eval x ((derivative F).map g))⁻¹] with p hH' hF hu hi
  intro hp V hv h
  have hm := hu hp V hv
  have hq (m : ℕ) : ∃ q : ℚ, ∃ b ∈ V, (q:K) - x = (p:K)^(m+1)*b := by
    induction m with
    | zero =>
      obtain ⟨a,b,hb,e⟩ := h
      refine ⟨a,-b,neg_mem hb,?_⟩
      rw [Rat.cast_natCast,zero_add,pow_one,mul_neg,← e,neg_sub]
    | succ m ih =>
      obtain ⟨q,b,hb,e⟩ := ih
      exact improve V hv hm hH (hH' hp V hv) (hF hp V hv)
        (non_small V hd (hi hp V hv)) hb e
  intro n
  obtain ⟨q,b,hb,e⟩ := hq n
  have hqv : (q:K) ∈ V := by
    rw [show (q:K) = (p:K)^(n+1)*b+x by linear_combination e]
    exact add_mem (mul_mem (pow_mem (natCast_mem V _) _) hb) hm
  obtain ⟨a,c,hc,ec⟩ := approx_rat V hp hv q hqv (n+1)
  refine ⟨a,c-b,sub_mem hc hb,?_⟩
  linear_combination ec - e

end
end PrimeWindows.RankOne

namespace PrimeWindows.RankOne
noncomputable section
open LamLitt Filter
variable {K : Type} [Field K] [CharZero K]
open Polynomial Finset
variable {p : ℕ} (V : ValuationSubring K) (hp : p.Prime) (hv : (p : K) ∈ V.nonunits)

include hp hv in
lemma separated {a b : ℕ} (ha : a < p) (hb : b < p) (he : a ≠ b) :
    (a : K) - b ∉ V.nonunits := by
  have h (i j : ℕ) (hi : i < j) (hj : j < p) : (j:K)-i ∉ V.nonunits := by
    rw [← Nat.cast_sub hi.le]
    apply nat_unit V hv
    rw [Nat.coprime_comm,hp.coprime_iff_not_dvd]
    exact fun hd => (show j-i < p by omega).not_ge (Nat.le_of_dvd (by omega) hd)
  rcases he.lt_or_gt with hh|hh
  · intro hh'
    exact h a b hh hb (by simpa using V.nonunits.neg_mem hh')
  exact h b a hh ha

omit [CharZero K] in
lemma inv_prod (s : Finset ℕ) (f : ℕ → K) (h : ∀ i ∈ s, f i ∉ V.nonunits) :
    (∏ i ∈ s, f i) ≠ 0 ∧ (∏ i ∈ s, f i)⁻¹ ∈ V := by
  refine ⟨prod_ne_zero_iff.mpr fun i hi => (inv_of_large V (h i hi)).1,?_⟩
  rw [← prod_inv_distrib]
  exact prod_mem fun i hi => (inv_of_large V (h i hi)).2

include hp hv in
lemma one_root (x : K) (h : (∏ i ∈ range p, (x - (i:K))) / (p:K) ∈ V) :
    ∃ a : ℕ, ∃ b ∈ V, x - a = (p:K)*b := by
  let f : ℕ → K := fun i => x-i
  have hp' : (p:K) ≠ 0 := by exact_mod_cast hp.ne_zero
  have sm : ∏ i ∈ range p, f i ∈ V.nonunits := by
    have hz := smul_small V h hv
    rwa [div_mul_cancel₀ _ hp'] at hz
  have hm : ∃ a ∈ range p, f a ∈ V.nonunits := by
    by_contra! h'
    exact non_small V (inv_prod V _ f h').1 (inv_prod V _ f h').2 sm
  obtain ⟨a,ha,hs⟩ := hm
  have he (b) (hb : b ∈ (range p).erase a) : f b ∉ V.nonunits := by
    obtain ⟨hne,ht⟩ := mem_erase.mp hb
    intro hz
    exact separated V hp hv (mem_range.mp ht) (mem_range.mp ha) hne
      (by simpa [f] using V.nonunits.sub_mem hs hz)
  obtain ⟨hn,hi⟩ := inv_prod V _ _ he
  let w := ∏ i ∈ (range p).erase a, f i
  change (∏ i ∈ range p, f i) / (p:K) ∈ V at h
  rw [← prod_erase_mul _ _ ha] at h
  refine ⟨a,w⁻¹ * (w*f a / (p:K)),mul_mem hi h,?_⟩
  exact (show f a = p*(w⁻¹ * (w*f a / (p:K))) by
    have : w ≠ 0 := hn
    field_simp)

end
end PrimeWindows.RankOne

namespace PrimeWindows.RankOne
noncomputable section
open LamLitt Filter
variable {K : Type} [Field K] [CharZero K]
open Polynomial Finset

def bin (x : K) (n : ℕ) : K :=
  (∏ i ∈ range n, (x - (i:K))) / (n.factorial : K)

lemma bin_at_all [Algebra.IsAlgebraic ℚ K] (x : K) :
    ∀ᶠ p : ℕ in atTop, p.Prime →
    ∀ V : ValuationSubring K, (p:K) ∈ V.nonunits →
    (∏ i ∈ range p, (x - (i:K))) / (p:K) ∈ V →
    ∀ n, bin x n ∈ V := by
  filter_upwards [approx_all x,eventually_good x] with p ha hx
  intro hp V hv hf n
  obtain ⟨a,b,hb,e⟩ := ha hp V hv (one_root V hp hv x hf) n
  have hF : definedOver V (descPochhammer K n) :=
    ⟨descPochhammer V n,descPochhammer_map _ _⟩
  obtain ⟨c,hc,he⟩ := slope V hF (hx hp V hv) (natCast_mem V a)
  rw [descPochhammer_eval_eq_prod_range,descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,e] at he
  let r := n.factorial.factorization p
  have hr : r ≤ n+1 := (Nat.factorization_factorial_le_div_pred hp n).trans
    ((Nat.div_le_self ..).trans (Nat.le_succ _))
  let d := n.factorial / p^r
  have hd : p^r*d = n.factorial := Nat.mul_div_cancel' (Nat.ordProj_dvd _ _)
  have hu := nat_unit V hv (Nat.coprime_ordCompl hp (Nat.factorial_ne_zero n)).symm
  obtain ⟨hd',hi⟩ := inv_of_large V hu
  let t := (p:K)^(n+1-r)*b*c
  have ht : t ∈ V := mul_mem (mul_mem (pow_mem (natCast_mem V _) _) hb) hc
  have eq : bin x n = (a.choose n:K) + t * (d:K)⁻¹ := by
    rw [bin,div_eq_iff (by exact_mod_cast Nat.factorial_ne_zero n)]
    have hw : (n.factorial:K) = (p:K)^r*d := by exact_mod_cast hd.symm
    rw [add_mul,mul_assoc t,hw,← mul_assoc (d:K)⁻¹,mul_right_comm (d:K)⁻¹,
      inv_mul_cancel₀ hd',one_mul,← hw]
    have hmul : t * (p:K)^r = (p:K)^(n+1)*b*c := by
      unfold t
      rw [mul_right_comm,mul_right_comm ((p:K)^(n+1-r)),← pow_add,Nat.sub_add_cancel hr]
    rw [hmul]
    linear_combination he
  rw [eq]
  exact add_mem (natCast_mem V _) (mul_mem ht hi)

end
end PrimeWindows.RankOne

namespace PrimeWindows.RankOne
noncomputable section
open LamLitt Filter
variable {K : Type} [Field K] [CharZero K]
open PowerSeries
omit [CharZero K] in
def onRange (V : ValuationSubring K) (s : PowerSeries K) (M : ℕ) :=
  ∀ k ≤ M, coeff k s ∈ V

omit [CharZero K] in
def smallDen (s : PowerSeries K) :=
  ∀ m : ℕ, ∀ᶠ p : ℕ in atTop, p.Prime →
    ∀ V : ValuationSubring K, (p:K) ∈ V.nonunits → onRange V s (m*p)

omit [CharZero K] in
def allDen (s : PowerSeries K) :=
  ∀ᶠ p : ℕ in atTop, p.Prime →
    ∀ V : ValuationSubring K, (p:K) ∈ V.nonunits → ∀ n, coeff n s ∈ V

variable {V : ValuationSubring K} {f g : PowerSeries K} {M : ℕ}

omit [CharZero K] in
lemma onRange.mul (hf : onRange V f M) (hg : onRange V g M) : onRange V (f*g) M := by
  intro n hn
  rw [coeff_mul]
  refine sum_mem fun i hi => ?_
  have : i.1+i.2 = n := by simpa using hi
  exact mul_mem (hf _ (by omega)) (hg _ (by omega))

omit [CharZero K] in
lemma onRange.inv (hf : onRange V f M) (h : (constantCoeff f)⁻¹ ∈ V) :
    onRange V f⁻¹ M := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [coeff_inv]
    split
    · exact h
    apply mul_mem (neg_mem h)
    apply sum_mem
    intro i hi
    have : i.1+i.2 = n := by simpa using hi
    split
    · exact mul_mem (hf _ (by omega)) (ih _ ‹_› (by omega))
    exact zero_mem _

omit [CharZero K] in
lemma allDen.mul (hf : allDen f) (hg : allDen g) : allDen (f*g) := by
  filter_upwards [hf,hg] with p h k
  intro hp V hv n
  exact onRange.mul (M:=n) (f:=f) (g:=g) (fun i _ => h hp V hv i)
    (fun i _ => k hp V hv i) n le_rfl

variable [Algebra.IsAlgebraic ℚ K]

lemma cancel_factor (hf : smallDen f) (hg : allDen g) : smallDen (f*g⁻¹) := by
  intro m
  filter_upwards [hf m,hg,eventually_good (constantCoeff g)⁻¹] with p h k l
  intro hp V hv
  exact (h hp V hv).mul (onRange.inv (fun i _ => k hp V hv i) (l hp V hv))

omit [CharZero K] [Algebra.IsAlgebraic ℚ K] in
lemma onRange.pow (hf : onRange V f M) (n : ℕ) : onRange V (f^n) M := by
  induction n with
  | zero =>
    intro j _
    rw [pow_zero,coeff_one]
    split
    · exact one_mem _
    exact zero_mem _
  | succ n ih => rw [pow_succ];exact ih.mul hf

end
end PrimeWindows.RankOne

namespace PrimeWindows.RankOne
noncomputable section
open LamLitt Filter
variable {K : Type} [Field K] [CharZero K]
open Polynomial

def numD (P Q : K[X]) : ℕ → K[X]
  | 0 => 1
  | n+1 => Q * derivative (numD P Q n) + numD P Q n * (P - C (n:K) * derivative Q)

omit [CharZero K] in
lemma eval_numD (P Q : K[X]) {z : K} (hz : Q.eval z = 0) (n : ℕ) :
    (numD P Q n).eval z = ∏ i ∈ Finset.range n, (P.eval z - i * (derivative Q).eval z) := by
  induction n with
  | zero => simp [numD]
  | succ n ih => rw [numD,eval_add,eval_mul,hz,zero_mul,zero_add,eval_mul,
      eval_sub,eval_mul,eval_C,ih,Finset.prod_range_succ]

omit [CharZero K] in
lemma numD_degree (P Q : K[X]) (n : ℕ) :
    (numD P Q n).natDegree ≤ (P.natDegree + Q.natDegree) * n := by
  induction n with
  | zero => simp [numD]
  | succ n ih =>
    rw [numD,mul_add,mul_one]
    apply le_trans (natDegree_add_le ..)
    have := natDegree_derivative_le (numD P Q n)
    have := natDegree_derivative_le Q
    refine max_le (natDegree_mul_le.trans ?_) (natDegree_mul_le.trans ?_)
    · omega
    have he := natDegree_sub_le P (C (n:K)*derivative Q)
    have hb := natDegree_mul_le (p:=C (n:K)) (q:=derivative Q)
    rw [natDegree_C] at hb
    omega

omit [CharZero K] in
lemma numD_eq {f : PowerSeries K} (P Q : K[X]) (he : PowerSeries.derivative K f * ↑Q = f * ↑P)
    (n : ℕ) : ((PowerSeries.derivative K)^[n] f) * (Q : PowerSeries K)^n = f * ↑(numD P Q n) := by
  induction n with
  | zero => simp [numD]
  | succ n ih =>
    let D := PowerSeries.derivative K
    have hq : D ((Q:PowerSeries K)^n) * (Q:PowerSeries K) =
        (n:PowerSeries K)*(Q:PowerSeries K)^n * (derivative Q : PowerSeries K) := by
      rw [Derivation.leibniz_pow,smul_eq_mul,nsmul_eq_mul]
      unfold D
      rw [PowerSeries.derivative_coe]
      cases n with
      | zero => simp
      | succ n => rw [Nat.succ_sub_one,pow_succ (Q:PowerSeries K) n];ring
    have h := congrArg D ih
    rw [Derivation.leibniz,Derivation.leibniz,smul_eq_mul,smul_eq_mul,
      smul_eq_mul,smul_eq_mul] at h
    unfold D at h hq
    rw [PowerSeries.derivative_coe] at h
    rw [Function.iterate_succ_apply',numD,pow_succ,coe_add,coe_mul,coe_mul,
      coe_sub,coe_mul,coe_C,map_natCast]
    linear_combination (Q:PowerSeries K)*h - ((PowerSeries.derivative K)^[n] f)*hq
      + (numD P Q n:PowerSeries K)*he - (n:PowerSeries K)*(derivative Q:PowerSeries K)*ih

end
end PrimeWindows.RankOne

namespace PrimeWindows.RankOne
noncomputable section
open LamLitt Filter
variable {K : Type} [Field K] [CharZero K]
open PowerSeries

omit [CharZero K] in
lemma series_over {V : ValuationSubring K} {F : Polynomial K} (hf : definedOver V F)
    (n : ℕ) : onRange V (F : PowerSeries K) n := by
  obtain ⟨Q,rfl⟩ := hf
  intro k _
  rw [Polynomial.coeff_coe,Polynomial.coeff_map]
  exact (Q.coeff k).property

lemma deriv_scaled {p : ℕ} (hp : p.Prime) {V : ValuationSubring K} {f : PowerSeries K}
    {m : ℕ} (h : onRange V f (m+p)) :
    onRange V (C (p:K)⁻¹ * (derivative K)^[p] f) m := by
  intro k hk
  rw [coeff_C_mul,coeff_iterate_derivative]
  obtain ⟨j,e⟩ := dvd_trans (hp.dvd_factorial.mpr le_rfl) (Nat.factorial_dvd_ascFactorial (k+1) p)
  rw [e,Nat.cast_mul,mul_assoc,← mul_assoc,inv_mul_cancel₀ (by exact_mod_cast hp.ne_zero),one_mul]
  exact mul_mem (natCast_mem V j) (h _ (by omega))

variable [Algebra.IsAlgebraic ℚ K]

lemma numD_integral {f : PowerSeries K} (h : smallDen f) (h0 : constantCoeff f ≠ 0)
    (P Q : Polynomial K) (he : derivative K f * ↑Q = f * ↑P) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ V : ValuationSubring K, (p:K) ∈ V.nonunits →
      ∀ k, (numD P Q p).coeff k / (p:K) ∈ V := by
  let d := P.natDegree + Q.natDegree
  filter_upwards [h (d+1),eventual_poly Q,eventually_good (constantCoeff f)⁻¹] with p hf hQ hi
  intro hp V hv k
  by_cases hk : k ≤ d*p
  · have ht := hf hp V hv
    rw [add_mul,one_mul] at ht
    have hr := ((deriv_scaled hp ht).mul ((series_over (hQ hp V hv) _).pow p)).mul
      (onRange.inv (f:=f) (fun j hj => ht j (by omega)) (hi hp V hv))
    rw [mul_assoc _ _ ((Q:PowerSeries K)^p),numD_eq P Q he,
      mul_assoc,mul_right_comm f, PowerSeries.mul_inv_cancel _ h0,one_mul] at hr
    have hcoeff := hr k hk
    rwa [coeff_C_mul,Polynomial.coeff_coe,mul_comm,← div_eq_mul_inv] at hcoeff
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((numD_degree P Q p).trans_lt (not_le.mp hk)),zero_div]
  exact zero_mem _

lemma at_root {f : PowerSeries K} (h : smallDen f) (h0 : constantCoeff f ≠ 0)
    (P Q : Polynomial K) (he : derivative K f * ↑Q = f * ↑P) (z : K) (hz : Q.eval z = 0) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ V : ValuationSubring K, (p:K) ∈ V.nonunits →
      (∏ i ∈ Finset.range p, (P.eval z - i * (Polynomial.derivative Q).eval z)) / (p:K) ∈ V := by
  filter_upwards [numD_integral h h0 P Q he,eventually_good z] with p hn hx
  intro hp V hv
  rw [← eval_numD P Q hz,Polynomial.eval_eq_sum_range,Finset.sum_div]
  refine sum_mem fun i _ => ?_
  rw [mul_div_right_comm]
  exact mul_mem (hn hp V hv _) (pow_mem (hx hp V hv) _)

end
end PrimeWindows.RankOne

namespace PrimeWindows.RankOne
noncomputable section
open LamLitt Filter
variable {K : Type} [Field K] [CharZero K]
open Polynomial

lemma no_units {a : K} (ha : a ≠ 0)
    (h : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ V : ValuationSubring K, (p:K) ∈ V.nonunits →
      a^p / (p:K) ∈ V) [Algebra.IsAlgebraic ℚ K] : False := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.and (eventually_good a⁻¹))
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes N
  obtain ⟨V,hv⟩ := above (K:=K) hprime
  have hx := (hN p hp).1 hprime V hv
  have hy := (hN p hp).2 hprime V hv
  have hz := mul_mem hx (pow_mem hy p)
  rw [div_eq_mul_inv,mul_right_comm,← mul_pow,mul_inv_cancel₀ ha,one_pow,one_mul] at hz
  exact non_small V (by exact_mod_cast hprime.ne_zero) hz hv

variable [Algebra.IsAlgebraic ℚ K]
    {f : PowerSeries K} (h : smallDen f) (h0 : PowerSeries.constantCoeff f ≠ 0)
    {P Q : K[X]} (he : PowerSeries.derivative K f * ↑Q = f * ↑P)
    {z : K} (hz : Q.eval z = 0)

include h h0 he hz in
lemma multiple_pole (hd : (derivative Q).eval z = 0) : P.eval z = 0 := by
  by_contra hn
  apply no_units hn
  filter_upwards [at_root h h0 P Q he z hz] with p ht
  intro hp V hv
  simpa [hd] using ht hp V hv

include h h0 he hz in
lemma simple_pole (hd : (derivative Q).eval z ≠ 0) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ V : ValuationSubring K, (p:K) ∈ V.nonunits →
      ∀ n, bin (P.eval z / (derivative Q).eval z) n ∈ V := by
  let D := (derivative Q).eval z
  let a := P.eval z / D
  filter_upwards [at_root h h0 P Q he z hz,eventually_good D⁻¹,bin_at_all a] with p ht hi hb
  intro hp V hv
  apply hb hp V hv
  have hm := mul_mem (ht hp V hv) (pow_mem (hi hp V hv) p)
  have hg (i : ℕ) : a - i = (P.eval z - i * D) * D⁻¹ := by
    have : D ≠ 0 := hd
    unfold a
    field_simp
  simp only [hg,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_range,mul_div_right_comm]
  exact hm

end
end PrimeWindows.RankOne

namespace PrimeWindows.RankOne
noncomputable section
open LamLitt Filter
variable {K : Type} [Field K] [CharZero K]
open Polynomial

omit [CharZero K] in
lemma leading_numD {P Q : K[X]} (hp : P ≠ 0) (hq : Q.natDegree = 0) (n : ℕ) :
    (numD P Q n).leadingCoeff = P.leadingCoeff^n := by
  have hh : derivative Q = 0 := derivative_of_natDegree_zero hq
  induction n with
  | zero => simp [numD]
  | succ n ih =>
    rw [numD,hh,mul_zero,sub_zero,pow_succ]
    by_cases hn : (numD P Q n).natDegree = 0
    · rw [derivative_of_natDegree_zero hn,mul_zero,zero_add,leadingCoeff_mul,ih]
    have hne : numD P Q n ≠ 0 := fun h => hn (by rw [h,natDegree_zero])
    have ht : (Q * derivative (numD P Q n)).natDegree < (numD P Q n * P).natDegree := by
      rw [natDegree_mul hne hp]
      exact natDegree_mul_le.trans_lt (by rw [hq,zero_add];exact
        (natDegree_derivative_lt hn).trans_le (Nat.le_add_right _ _))
    have hdeg : (Q * derivative (numD P Q n)).degree < (numD P Q n * P).degree := by
      rw [degree_eq_natDegree (mul_ne_zero hne hp)]
      exact degree_le_natDegree.trans_lt (by exact_mod_cast ht)
    rw [leadingCoeff_add_of_degree_lt hdeg,leadingCoeff_mul,ih]

variable [Algebra.IsAlgebraic ℚ K]

lemma polynomial_log {f : PowerSeries K} (h : smallDen f)
    (h0 : PowerSeries.constantCoeff f ≠ 0) {P Q : K[X]}
    (he : PowerSeries.derivative K f * ↑Q = f * ↑P) (hq : Q.natDegree = 0) : P = 0 := by
  by_contra hp
  apply no_units (leadingCoeff_ne_zero.mpr hp)
  filter_upwards [numD_integral h h0 P Q he] with p ht
  intro hP V hv
  rw [← leading_numD hp hq]
  exact ht hP V hv _

end
end PrimeWindows.RankOne

namespace PrimeWindows.RankOne
noncomputable section
open LamLitt Filter
variable {K : Type} [Field K] [CharZero K]
open PowerSeries

omit [CharZero K] in
def factorSeries (a z : K) : PowerSeries K := mk fun n => bin a n * (-(z⁻¹))^n

omit [CharZero K] in
lemma factor_zero (a z : K) : constantCoeff (factorSeries a z) = 1 := by
  simp [factorSeries,bin]

lemma bin_step (a : K) (n : ℕ) :
    bin a (n+1) * ((n:K)+1) = bin a n * (a-n) := by
  rw [bin,bin,Finset.prod_range_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  have h : (n:K)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have h' : (n.factorial:K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp

lemma factor_eq (a z : K) (hz : z ≠ 0) :
    derivative K (factorSeries a z) * (X - C z) = factorSeries a z * C a := by
  ext n
  let f := factorSeries a z
  have h : coeff n (derivative K f * X) = coeff n f * (n:K) := by
    cases n with
    | zero => simp
    | succ k =>
      rw [← pow_one (X:PowerSeries K),coeff_mul_X_pow,coeff_derivative,Nat.cast_succ]
  rw [mul_sub,map_sub,h,coeff_mul_C,coeff_mul_C,coeff_derivative]
  simp only [f,factorSeries,coeff_mk,pow_succ]
  rw [mul_right_comm (bin a (n+1)),bin_step]
  field_simp
  ring

lemma factor_all [Algebra.IsAlgebraic ℚ K] (a z : K) (h :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ V : ValuationSubring K, (p:K) ∈ V.nonunits →
      ∀ n, bin a n ∈ V) : allDen (factorSeries a z) := by
  filter_upwards [h,eventually_good (-(z⁻¹))] with p ht hi
  intro hp V hv n
  rw [factorSeries,coeff_mk]
  exact mul_mem (ht hp V hv _) (pow_mem (hi hp V hv) _)

end
end PrimeWindows.RankOne

namespace PrimeWindows.RankOne
noncomputable section
open LamLitt Filter
variable {K : Type} [Field K] [CharZero K]
open PowerSeries

lemma remove_factor (f : PowerSeries K) (z a : K) (hz : z ≠ 0) (R L : Polynomial K)
    (he : derivative K f * ((X - C z) * (L:PowerSeries K)) = f * ((X - C z) * (R:PowerSeries K) + C a * (L:PowerSeries K))) :
    derivative K (f * (factorSeries a z)⁻¹) * (L:PowerSeries K) =
      f * (factorSeries a z)⁻¹ * (R:PowerSeries K) := by
  let g := factorSeries a z
  let w := f * g⁻¹
  have hg : constantCoeff g ≠ 0 := by rw [show g = factorSeries a z from rfl,factor_zero];exact one_ne_zero
  have hw : f = w*g := by unfold w; rw [mul_assoc,PowerSeries.inv_mul_cancel _ hg,mul_one]
  have hn : g ≠ 0 := by intro h; apply hg;rw [h,map_zero]
  have hx : (X - C z : PowerSeries K) ≠ 0 := by
    intro h
    apply hz
    have h' := congrArg constantCoeff h
    simpa using h'
  rw [hw,Derivation.leibniz,smul_eq_mul,smul_eq_mul] at he
  have hd : derivative K g * (X - C z) = g * C a := factor_eq a z hz
  change derivative K w * (L:PowerSeries K) = w * (R:PowerSeries K)
  apply mul_left_cancel₀ (mul_ne_zero hn hx)
  linear_combination he - w * (L:PowerSeries K) * hd

lemma reassemble (f : PowerSeries K) (a z : K)
    (hf : allDen (factorSeries a z)) (h : allDen (f * (factorSeries a z)⁻¹)) : allDen f := by
  have h0 : constantCoeff (factorSeries a z) ≠ 0 := by rw [factor_zero];exact one_ne_zero
  have hr := h.mul hf
  rwa [mul_assoc,PowerSeries.inv_mul_cancel _ h0,mul_one] at hr

lemma constant_all [Algebra.IsAlgebraic ℚ K] {f : PowerSeries K} (h : derivative K f = 0) :
    allDen f := by
  have he : f = C (constantCoeff f) := by
    apply PowerSeries.derivative.ext
    · rw [h,derivative_C]
    rw [constantCoeff_C]
  filter_upwards [eventually_good (constantCoeff f)] with p hp
  intro hP V hv n
  rw [he,coeff_C]
  split
  · exact hp hP V hv
  exact zero_mem _

end
end PrimeWindows.RankOne

namespace PrimeWindows.RankOne
noncomputable section
open LamLitt Filter
variable {K : Type} [Field K] [CharZero K]
open Polynomial

theorem rank_one [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K]
    (f : PowerSeries K) (P Q : K[X]) (h : smallDen f)
    (h0 : PowerSeries.constantCoeff f ≠ 0) (hq : Q.coeff 0 ≠ 0)
    (he : PowerSeries.derivative K f * ↑Q = f * ↑P) : allDen f := by
  have hQ : Q ≠ 0 := by intro e; apply hq;rw [e,coeff_zero]
  by_cases hd : Q.natDegree = 0
  · have hp := polynomial_log h h0 he hd
    rw [hp,Polynomial.coe_zero,mul_zero] at he
    exact constant_all ((mul_eq_zero.mp he).resolve_right (mt Polynomial.coe_eq_zero_iff.mp hQ))
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root Q (by
    rw [degree_eq_natDegree hQ];exact_mod_cast hd)
  obtain ⟨L,hL⟩ := dvd_iff_isRoot.mpr hz
  have hn : L ≠ 0 := right_ne_zero_of_mul (hL ▸ hQ)
  have hlt : L.natDegree < Q.natDegree := by
    rw [hL,natDegree_mul (X_sub_C_ne_zero _) hn,natDegree_X_sub_C];omega
  have hv : z ≠ 0 ∧ L.coeff 0 ≠ 0 := by
    rw [hL,← Polynomial.constantCoeff_apply,map_mul,Polynomial.constantCoeff_apply,
      Polynomial.constantCoeff_apply,coeff_sub,coeff_X_zero,coeff_C_zero,zero_sub,neg_mul,
      neg_ne_zero,mul_ne_zero_iff] at hq
    exact hq
  by_cases hp : (derivative Q).eval z = 0
  · have hP := multiple_pole h h0 he hz hp
    obtain ⟨R,hR⟩ := dvd_iff_isRoot.mpr (show P.IsRoot z from hP)
    rw [hL,hR,Polynomial.coe_mul,Polynomial.coe_mul,mul_left_comm,
      mul_left_comm f] at he
    have hX : ((X-C z:K[X]) : PowerSeries K) ≠ 0 := mt Polynomial.coe_eq_zero_iff.mp (X_sub_C_ne_zero _)
    exact rank_one f R L h h0 hv.2 (mul_left_cancel₀ hX he)
  let a := P.eval z / (derivative Q).eval z
  have hl : (derivative Q).eval z = L.eval z := by
    rw [hL,derivative_mul,derivative_sub,derivative_X,derivative_C,sub_zero,one_mul,
      eval_add,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,add_zero]
  have hm : (P-C a*L).IsRoot z := by
    rw [IsRoot.def,eval_sub,eval_mul,eval_C,← hl,show a = _ from rfl,div_mul_cancel₀ _ hp,sub_self]
  obtain ⟨R,hR⟩ := dvd_iff_isRoot.mpr hm
  have hg := factor_all a z (simple_pole h h0 he hz hp)
  have hw : PowerSeries.constantCoeff (f * (factorSeries a z)⁻¹) ≠ 0 := by
    rw [map_mul,PowerSeries.constantCoeff_inv,factor_zero,inv_one,mul_one]
    exact h0
  rw [hL,sub_eq_iff_eq_add.mp hR,Polynomial.coe_add,Polynomial.coe_mul,
    Polynomial.coe_mul,Polynomial.coe_mul,Polynomial.coe_sub,Polynomial.coe_X,
    Polynomial.coe_C,Polynomial.coe_C] at he
  apply reassemble f a z hg
  exact rank_one _ R L (cancel_factor h hg) hw hv.2 (remove_factor f z a hv.1 R L he)
termination_by Q.natDegree

end
end PrimeWindows.RankOne

namespace PrimeWindows.RankOne
noncomputable section
open LamLitt Filter
variable {K : Type} [Field K] [CharZero K]
open PowerSeries

lemma finite_set {f : PowerSeries ℚ}
    (h : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ n, (coeff n f).den.Coprime p) :
    ∃ N : ℕ, IsCoeffIntegralAdjointInvNat f N := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp h
  let S := ℤAdjoinInvNat m.factorial
  have hs : 1 / (m.factorial:ℚ) ∈ S := Algebra.subset_adjoin (Set.mem_singleton _)
  have inv (n : ℕ) (hn : ∀ p, p.Prime → p ∣ n → p < m) : (n:ℚ)⁻¹ ∈ S := by
    induction n using Nat.recOnMul with
    | zero => simp
    | one => simp
    | prime p hp =>
      obtain ⟨k,he⟩ := Nat.dvd_factorial hp.pos (hn p hp dvd_rfl).le
      have hk : k ≠ 0 := right_ne_zero_of_mul (he ▸ Nat.factorial_ne_zero _)
      have heq : (p:ℚ)⁻¹ = k*(1/(m.factorial:ℚ)) := by
        rw [he,Nat.cast_mul]
        have := hp.pos
        field_simp
      rw [heq]
      exact S.mul_mem (S.natCast_mem _) hs
    | mul a b ha hb =>
      rw [Nat.cast_mul,mul_inv]
      exact S.mul_mem (ha fun p hp hd => hn p hp (dvd_mul_of_dvd_left hd _))
        (hb fun p hp hd => hn p hp (dvd_mul_of_dvd_right hd _))
  refine ⟨m.factorial,fun n => ?_⟩
  generalize he : coeff n f = x
  have hxd (p) (hp : Nat.Prime p) (hd : p ∣ x.den) : p < m := by
    by_contra! he'
    have h' := hm p he' hp n
    rw [he] at h'
    exact hp.coprime_iff_not_dvd.mp h'.symm hd
  simpa [← div_eq_mul_inv,Rat.num_div_den] using S.mul_mem (S.intCast_mem x.num) (inv x.den hxd)

lemma descend {f : PowerSeries ℚ} (h : allDen (map (algebraMap ℚ K) f)) :
    ∃ N : ℕ, IsCoeffIntegralAdjointInvNat f N := by
  apply finite_set
  filter_upwards [h] with p hp
  intro hP n
  obtain ⟨V,hv⟩ := above (K:=K) hP
  apply (rat_iff V hP hv _).mp
  have hh := hp hP V hv n
  rw [coeff_map] at hh
  exact hh

lemma lift_window (K : Type) [Field K] [CharZero K] {f : PowerSeries ℚ} (h : regular f) :
    smallDen (map (algebraMap ℚ K) f) := by
  intro m
  filter_upwards [h m] with p hp
  intro hP V hv n hn
  rw [coeff_map]
  exact (rat_iff V hP hv _).mpr (hp hP n hn)

theorem logarithmic_rational (f : PowerSeries ℚ) (P Q : Polynomial ℚ)
    (h : regular f) (h0 : constantCoeff f ≠ 0)
    (hq : Q.coeff 0 ≠ 0) (he : derivative ℚ f * ↑Q = f * ↑P) :
    ∃ N : ℕ, IsCoeffIntegralAdjointInvNat f N := by
  let : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := by
    convert! AlgebraicClosure.isAlgebraic ℚ using 1
  let g := algebraMap ℚ (AlgebraicClosure ℚ)
  have hm (F : Polynomial ℚ) : map g (F:PowerSeries ℚ) = (F.map g:PowerSeries (AlgebraicClosure ℚ)) := by
    ext n
    rw [coeff_map,Polynomial.coeff_coe,Polynomial.coeff_coe,Polynomial.coeff_map]
  have hd : map g (derivative ℚ f) = derivative (AlgebraicClosure ℚ) (map g f) := by
    ext n
    rw [coeff_map,coeff_derivative,coeff_derivative,coeff_map,map_mul,map_add,map_natCast,map_one]
  apply descend (K:=AlgebraicClosure ℚ)
  apply rank_one _ (P.map g) (Q.map g) (lift_window _ h)
  · rw [← coeff_zero_eq_constantCoeff,coeff_map,coeff_zero_eq_constantCoeff]
    exact (map_ne_zero_iff g g.injective).mpr h0
  · rw [Polynomial.coeff_map]
    exact (map_ne_zero_iff g g.injective).mpr hq
  have ha := congrArg (PowerSeries.map g) he
  rwa [map_mul,map_mul,hm,hm,hd] at ha

theorem logarithmic_rational_omega (f : PowerSeries ℚ) (P Q : Polynomial ℚ)
    (ω : Nat.Primes → ℤ) (hω : omegaSuperlinear ω) (h : omegaIntegral ω (coeff · f))
    (h0 : constantCoeff f ≠ 0) (hq : Q.coeff 0 ≠ 0) (he : derivative ℚ f * ↑Q = f * ↑P) :
    ∃ N : ℕ, IsCoeffIntegralAdjointInvNat f N :=
  logarithmic_rational f P Q (of_omega hω h) h0 hq he

end
end PrimeWindows.RankOne

namespace PrimeWindows.RankOne
noncomputable section
open LamLitt Filter
variable {K : Type} [Field K] [CharZero K]
open PowerSeries

lemma cancel_origin (f : PowerSeries ℚ) (P Q : Polynomial ℚ) (h : regular f)
    (h0 : constantCoeff f ≠ 0) (hq : Q ≠ 0) (he : derivative ℚ f * ↑Q = f * ↑P) :
    ∃ N : ℕ, IsCoeffIntegralAdjointInvNat f N := by
  by_cases hz : Q.coeff 0 = 0
  · have hm := congrArg constantCoeff he
    rw [map_mul,map_mul,Polynomial.constantCoeff_coe,Polynomial.constantCoeff_coe,hz,mul_zero] at hm
    obtain ⟨L,hL⟩ := Polynomial.X_dvd_iff.mpr hz
    obtain ⟨R,hR⟩ := Polynomial.X_dvd_iff.mpr ((mul_eq_zero.mp hm.symm).resolve_left h0)
    have hn := right_ne_zero_of_mul (show Polynomial.X*L ≠ 0 by rwa [← hL])
    have hlt : L.natDegree < Q.natDegree := by rw [hL,Polynomial.natDegree_X_mul hn];omega
    rw [hL,hR,Polynomial.coe_mul,Polynomial.coe_mul,Polynomial.coe_X,mul_left_comm,
      mul_left_comm f] at he
    exact cancel_origin f R L h h0 hn (mul_left_cancel₀ X_ne_zero he)
  exact logarithmic_rational f P Q h h0 hz he
termination_by Q.natDegree

theorem all_rational_log (f : PowerSeries ℚ) (P Q : Polynomial ℚ)
    (h : regular f) (hq : Q ≠ 0) (he : derivative ℚ f * ↑Q = f * ↑P) :
    ∃ N : ℕ, IsCoeffIntegralAdjointInvNat f N := by
  by_cases hz : f = 0
  · exact ⟨1,fun n => by rw [hz,map_zero];exact zero_mem _⟩
  let d := f.order.toNat
  let g := divXPowOrder f
  have hg : f = X^d*g := X_pow_order_mul_divXPowOrder.symm
  have hc : constantCoeff g ≠ 0 := by
    simpa [g,divXPowOrder] using coeff_order hz
  have hw : regular g := by
    intro M
    filter_upwards [h (M+d)] with p hp
    intro hP n hn
    unfold g divXPowOrder
    rw [coeff_mk]
    exact hp hP _ (by rw [add_mul];exact Nat.add_le_add hn (Nat.le_mul_of_pos_right _ hP.pos))
  have hde : derivative ℚ (X^d) * X = (d:PowerSeries ℚ) * X^d := by
    rw [Derivation.leibniz_pow,derivative_X,smul_eq_mul,mul_one,nsmul_eq_mul]
    cases d with
    | zero => simp
    | succ k => rw [Nat.succ_sub_one,pow_succ,mul_assoc]
  have he' : derivative ℚ g * ↑(Polynomial.X*Q : Polynomial ℚ) =
      g * ↑(Polynomial.X*P - Polynomial.C (d:ℚ)*Q : Polynomial ℚ) := by
    rw [Polynomial.coe_mul,Polynomial.coe_X,Polynomial.coe_sub,Polynomial.coe_mul,
      Polynomial.coe_mul,Polynomial.coe_X,Polynomial.coe_C,map_natCast]
    rw [hg,Derivation.leibniz,smul_eq_mul,smul_eq_mul] at he
    apply mul_left_cancel₀ (pow_ne_zero d (X_ne_zero (R:=ℚ)))
    linear_combination X*he - g*(Q:PowerSeries ℚ)*hde
  obtain ⟨N,hN⟩ := cancel_origin g _ _ hw hc (mul_ne_zero Polynomial.X_ne_zero hq) he'
  refine ⟨N,fun n => ?_⟩
  rw [hg,coeff_X_pow_mul']
  split
  · exact hN _
  exact zero_mem _

theorem omega_rank_one (f : PowerSeries ℚ) (P Q : Polynomial ℚ)
    (ω : Nat.Primes → ℤ) (hω : omegaSuperlinear ω) (h : omegaIntegral ω (coeff · f))
    (hq : Q ≠ 0) (he : derivative ℚ f * ↑Q = f * ↑P) :
    ∃ N : ℕ, IsCoeffIntegralAdjointInvNat f N :=
  all_rational_log f P Q (of_omega hω h) hq he

end
end PrimeWindows.RankOne

theorem OMA.solution : OMA.R_LamLitt_lam_litt_variants_omega_integrality_implies_algebraicity_R3_H2_R1.H1 := by
  exact PrimeWindows.RankOne.omega_rank_one
