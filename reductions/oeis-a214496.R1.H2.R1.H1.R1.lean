import OMAReductions.R_oeis_a214496_R1_H2_R1
import Mathlib

-- Reduction oeis-a214496.R1.H2.R1.H1.R1 of step oeis-a214496.R1.H2.R1.H1
-- Credit: @kumagi

/-!
# Removing the totient weight and the restriction modulo six

Split @Falcury's scalar input into the classical log-weighted Möbius limit
and a positive series with no Möbius cancellation. The local factor of the
correction at p is 1 for p = 2,3 and -1/(p-1) otherwise, applied once per
distinct prime divisor, with an overall factor 1/n. The sign disappears
from the summability problem. The lower bound for the signed Euler product
is proved here. The ordinary Möbius mean needed for the logarithmic cross
term will follow by harmonic convolution.
-/

namespace OMA.R_oeis_a214496_R1_H2_R1_H1_R1

open Finset Filter ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta Topology

/-- The classical logarithmically weighted limit with no local conditions. -/
def H1 : Prop :=
  Tendsto (fun t : ℕ => ∑ d ∈ Icc 1 t, -((μ d : ℝ) / d) * Real.log d)
    atTop (𝓝 1)

/-- A positive logarithmic moment of an explicit multiplicative majorant. -/
def H2 : Prop :=
  Summable (fun n : ℕ => (1 + Real.log n) / n *
    ∏ p ∈ n.primeFactors, if p ≤ 3 then (1:ℝ) else 1 / ((p:ℝ) - 1))
lemma factor (u : ℕ → ℝ) (hu : ∀ p, u p = if p ≤ 3 then 1 else -1 / ((p:ℝ)-1))
    (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors, ((μ (n/d) : ℝ) * ∏ p ∈ d.primeFactors, u p) =
      (μ n : ℝ) * n * (if n.Coprime 6 then (1:ℝ)/n.totient else 0) := by
  let F : ArithmeticFunction ℝ := ⟨fun k => (μ k : ℝ) * k *
    (if k.Coprime 6 then (1:ℝ)/k.totient else 0),by simp⟩
  have hF (k : ℕ) : F k = (μ k : ℝ) * k *
      (if k.Coprime 6 then (1:ℝ)/k.totient else 0) := rfl
  have hm : F.IsMultiplicative := by
    refine ⟨by simp [hF],?_⟩
    intro a b hc
    simp only [hF,isMultiplicative_moebius.map_mul_of_coprime hc,Nat.totient_mul hc,
      Nat.coprime_mul_iff_left,Nat.cast_mul,Int.cast_mul]
    split_ifs <;> first | ring1 | tauto
  have hp (p : ℕ) (h : p.Prime) : 1 + F p = u p := by
    rw [hu,hF,moebius_apply_prime h,Nat.totient_prime h]
    by_cases h3 : p ≤ 3
    · have h2 := h.two_le
      interval_cases p <;> norm_num [Nat.Coprime]
    have hc : p.Coprime 6 := by
      rw [h.coprime_iff_not_dvd,show 6 = 2*3 by rfl,h.dvd_mul]
      exact not_or.mpr ⟨fun hd => h3 ((Nat.le_of_dvd (by decide) hd).trans (by decide)),
        fun hd => h3 (Nat.le_of_dvd (by decide) hd)⟩
    have h1 : (1:ℝ) < p := by exact_mod_cast h.one_lt
    rw [if_pos hc,if_neg h3,Nat.cast_sub h.one_lt.le]
    push_cast
    have hpos := sub_pos.mpr h1
    field_simp
    ring
  have he (k : ℕ) (hk : 0 < k) :
      ∑ d ∈ k.divisors, F d = ∏ p ∈ k.primeFactors, u p := by
    induction k using Nat.recOnPosPrimePosCoprime with
    | zero => omega
    | one => simp [hm.map_one]
    | prime_pow p e hp' he =>
      rw [Nat.sum_divisors_prime_pow hp',Nat.primeFactors_prime_pow he.ne' hp',prod_singleton,
        ← hp p hp']
      have hs : ∑ d ∈ range 2, F (p^d) = ∑ d ∈ range (e+1), F (p^d) := by
        apply sum_subset (range_mono (by omega))
        intro i hi h2
        have hi2 : 2 ≤ i := le_of_not_gt (mt mem_range.mpr h2)
        rw [hF,moebius_apply_prime_pow hp' (by omega),if_neg (by omega)]
        simp
      rw [← hs]
      simp [sum_range_succ,hm.map_one]
    | coprime a b ha hb hc ia ib =>
      have h := (isMultiplicative_zeta.natCast.mul hm).map_mul_of_coprime hc
      simp only [coe_zeta_mul_apply] at h
      rw [h,ia (by omega),ib (by omega),Nat.primeFactors_mul (by omega) (by omega),
        prod_union hc.disjoint_primeFactors]
  have h := (sum_eq_iff_sum_mul_moebius_eq (f := ⇑F)
    (g := fun k => ∏ p ∈ k.primeFactors, u p)).mp he n hn
  rw [Nat.sum_divisorsAntidiagonal' (fun a b => (μ a : ℝ) * ∏ p ∈ b.primeFactors, u p)] at h
  exact h
lemma prime_factor_sum (u b : ℕ → ℝ)
    (hb : ∀ n, b n = (∏ p ∈ n.primeFactors, u p) / n)
    (p : ℕ) (hp : p.Prime) : ∑' e : ℕ, b (p^e) = 1 + u p / ((p:ℝ)-1) := by
  have h1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have h0 : (0:ℝ) < p := by linarith
  have h2 : (p:ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
  have hg := summable_geometric_of_lt_one (inv_nonneg.mpr h0.le) h2
  have he (k : ℕ) : b (p^(k+1)) = (u p / p) * ((p:ℝ)⁻¹)^k := by
    rw [hb,Nat.primeFactors_prime_pow (by omega) hp,prod_singleton,Nat.cast_pow,pow_succ]
    simp only [div_eq_mul_inv,mul_inv_rev,inv_pow]
    ring
  have hs : Summable (fun k : ℕ => b (p^k)) := by
    rw [← summable_nat_add_iff 1]
    simp only [he]
    exact hg.mul_left _
  rw [hs.tsum_eq_zero_add]
  simp only [he,tsum_mul_left,tsum_geometric_of_lt_one (inv_nonneg.mpr h0.le) h2,pow_zero,
    show b 1 = 1 by simp [hb]]
  have h3 := sub_pos.mpr h1
  have h4 := sub_pos.mpr h2
  field_simp

lemma partial_product (u : ℕ → ℝ) (hu : ∀ p, u p = if p ≤ 3 then 1 else -1 / ((p:ℝ)-1))
    (n : ℕ) (hn : 5 ≤ n) :
    9/4 * ((n:ℝ)-1) / ((n:ℝ)-2) ≤ ∏ p ∈ n.primesBelow, (1 + u p / ((p:ℝ)-1)) := by
  induction n,hn using Nat.le_induction with
  | base =>
    norm_num [show Nat.primesBelow 5 = {2,3} by decide,hu]
  | succ n hn ih =>
    have hx : (5:ℝ) ≤ n := by exact_mod_cast hn
    have h1 : 0 < (n:ℝ)-1 := by linarith
    have h2 : 0 < (n:ℝ)-2 := by linarith
    have h3 : 0 < (n:ℝ)+1-2 := by linarith
    rw [Nat.primesBelow_succ,Nat.cast_succ]
    split
    · rw [prod_insert (by simp [Nat.mem_primesBelow]),hu,if_neg (by omega)]
      have he : (9:ℝ)/4 * ((n:ℝ)+1-1) / ((n:ℝ)+1-2) =
          (1 + -1 / ((n:ℝ)-1) / ((n:ℝ)-1)) * (9/4 * ((n:ℝ)-1) / ((n:ℝ)-2)) := by
        field_simp
        ring
      rw [he]
      apply mul_le_mul_of_nonneg_left ih
      field_simp
      nlinarith
    · apply le_trans _ ih
      field_simp
      linarith

lemma mass (u b : ℕ → ℝ) (hu : ∀ p, u p = if p ≤ 3 then 1 else -1 / ((p:ℝ)-1))
    (hb : ∀ n, b n = (∏ p ∈ n.primeFactors, u p) / n)
    (hs : Summable (fun n => |b n|)) : 9/4 ≤ ∑' n, b n := by
  have hm {m n : ℕ} (hc : m.Coprime n) : b (m*n) = b m * b n := by
    by_cases hm : m = 0
    · simp [hm,hb]
    by_cases hn : n = 0
    · simp [hn,hb]
    rw [hb,hb,hb,Nat.primeFactors_mul hm hn,prod_union hc.disjoint_primeFactors,Nat.cast_mul,
      div_mul_div_comm]
  have he := EulerProduct.eulerProduct (f := b) (by simp [hb]) hm
    (by simpa only [Real.norm_eq_abs] using hs) (by simp [hb])
  refine ge_of_tendsto he ?_
  filter_upwards [eventually_ge_atTop 5] with n hn
  have hx : (5:ℝ) ≤ n := by exact_mod_cast hn
  have h := partial_product u hu n hn
  refine le_trans ?_ (h.trans (le_of_eq ?_))
  · rw [le_div_iff₀ (by linarith : 0 < (n:ℝ)-2)]
    linarith
  · exact prod_congr rfl fun p hp => (prime_factor_sum u b hb p (Nat.mem_primesBelow.mp hp).2).symm
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/379142
-- Credit: @kumagi (finite hyperbola summation and harmonic estimates)
lemma triangle (t : ℕ) (g : ℕ → ℕ → ℝ) :
    (∑ d ∈ Icc 1 t, ∑ e ∈ Icc 1 (t/d), g d e) =
      ∑ n ∈ Icc 1 t, ∑ d ∈ n.divisors, g d (n/d) := by
  rw [sum_sigma' (f := g), sum_sigma' (f := fun n d => g d (n/d))]
  apply sum_bij (fun z _ => ⟨z.1*z.2,z.1⟩)
  · rintro ⟨d,e⟩ hz
    obtain ⟨hd,he⟩ := mem_sigma.mp hz
    obtain ⟨hd,_⟩ := mem_Icc.mp hd
    obtain ⟨he,h⟩ := mem_Icc.mp he
    have hp := Nat.mul_pos hd he
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hp,by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd).mp h⟩,
      Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,hp.ne'⟩⟩
  · rintro ⟨d,e⟩ hx ⟨a,b⟩ _ he
    change (⟨d*e,d⟩ : Σ _ : ℕ, ℕ) = ⟨a*b,a⟩ at he
    have hd := (mem_Icc.mp (mem_sigma.mp hx).1).1
    have hda : d = a := congrArg (fun z : Σ _ : ℕ, ℕ => z.2) he
    subst a
    have heb := Nat.eq_of_mul_eq_mul_left hd (congrArg Sigma.fst he)
    rw [heb]
  · rintro ⟨n,d⟩ hx
    obtain ⟨hn,hd⟩ := mem_sigma.mp hx
    obtain ⟨_,hnt⟩ := mem_Icc.mp hn
    have hdp := Nat.pos_of_mem_divisors hd
    have hdn := Nat.divisor_le hd
    have he := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1
    refine ⟨⟨d,n/d⟩, mem_sigma.mpr ⟨mem_Icc.mpr ⟨hdp,hdn.trans hnt⟩,
      mem_Icc.mpr ⟨Nat.div_pos hdn hdp,Nat.div_le_div_right hnt⟩⟩,?_⟩
    change (⟨d*(n/d),d⟩ : Σ _ : ℕ, ℕ) = ⟨n,d⟩
    rw [he]
  · rintro ⟨d,e⟩ hx
    have hd : 0 < d := (mem_Icc.mp (mem_sigma.mp hx).1).1
    change g d e = g d (d*e/d)
    rw [Nat.mul_div_cancel_left _ hd]

lemma mu_sum (n : ℕ) : ∑ r ∈ n.divisors, (μ r : ℝ) = if n = 1 then 1 else 0 := by
  have h := congrArg (fun g : ArithmeticFunction ℤ => g n) moebius_mul_coe_zeta
  simp only [coe_mul_zeta_apply,one_apply] at h
  exact_mod_cast h

open Real (eulerMascheroniConstant)

lemma harmonic_est (k : ℕ) (x : ℝ) (hx : 0 < x) (h₁ : k ≤ x) (h₂ : x < k+1) :
    |(harmonic k : ℝ) - (Real.log x + eulerMascheroniConstant)| ≤ 2/x := by
  rw [abs_le]
  constructor
  · by_cases hk : k = 0
    · subst k
      norm_num at h₂ ⊢
      have hh := Real.log_nonpos hx.le h₂.le
      have hh' : 1 ≤ 2 / x := (le_div_iff₀ hx).mpr (by linarith)
      linarith [Real.eulerMascheroniConstant_lt_two_thirds]
    have kp : (0 : ℝ) < k := by positivity
    have hl := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' k
    rw [Real.eulerMascheroniSeq',if_neg hk] at hl
    have hd := Real.log_le_sub_one_of_pos (div_pos hx kp)
    rw [Real.log_div hx.ne' kp.ne'] at hd
    have hu : x / k - 1 ≤ 1 / (k : ℝ) := by
      rw [sub_le_iff_le_add,div_le_iff₀ kp,add_mul,div_mul_cancel₀ _ kp.ne']
      linarith
    have hh : 1/(k : ℝ) ≤ 2/x := (div_le_div_iff₀ kp hx).mpr (by
      have : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
      linarith)
    linarith
  · have hl := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant k
    unfold Real.eulerMascheroniSeq at hl
    have hd := Real.log_le_sub_one_of_pos (div_pos (show (0 : ℝ) < k+1 by positivity) hx)
    rw [Real.log_div (by positivity) hx.ne'] at hd
    have hu : ((k:ℝ)+1) / x - 1 ≤ 2/x := by
      rw [sub_le_iff_le_add,div_le_iff₀ hx,add_mul,div_mul_cancel₀ _ hx.ne']
      linarith
    linarith

lemma harmonic_scaled {t n : ℕ} (ht : 0 < t) (hn : 0 < n) :
    |(harmonic (t/n) : ℝ) - (Real.log t - Real.log n + eulerMascheroniConstant)| ≤
      2*(n:ℝ)/t := by
  have hn' : (0:ℝ) < n := by positivity
  rw [← Real.log_div (by positivity) hn'.ne', ← div_div_eq_mul_div]
  apply harmonic_est _ _ (by positivity)
  · rw [le_div_iff₀ hn']; exact_mod_cast Nat.div_mul_le_self t n
  · rw [div_lt_iff₀ hn']
    exact_mod_cast (show t < (t/n+1)*n by rw [mul_comm]; exact Nat.lt_mul_div_succ _ hn)


lemma basic (t : ℕ) (ht : 0 < t) :
    ∑ d ∈ Icc 1 t, ((μ d : ℝ)/d) * (harmonic (t/d) : ℝ) = 1 := by
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,mul_sum]
  rw [triangle t (fun d e => (μ d : ℝ)/d * (e:ℝ)⁻¹)]
  have he (n : ℕ) (_hn : n ∈ Icc 1 t) :
      ∑ d ∈ n.divisors, ((μ d : ℝ)/d) * (↑(n/d) : ℝ)⁻¹ =
        (if n = 1 then 1 else 0) / (n:ℝ) := by
    rw [← mu_sum, sum_div]
    apply sum_congr rfl
    intro d hd
    have h : (d:ℝ)*↑(n/d) = n := by exact_mod_cast Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1
    rw [div_eq_mul_inv, mul_assoc, mul_comm (d:ℝ)⁻¹,← mul_inv_rev,h, div_eq_mul_inv]
  rw [sum_congr rfl he,sum_eq_single_of_mem 1 (mem_Icc.mpr ⟨le_rfl,ht⟩)]
  · simp
  · intro n _ hn; simp [hn]

lemma M_zero (h : H1) :
    Tendsto (fun t : ℕ => ∑ d ∈ Icc 1 t, (μ d : ℝ)/d) atTop (𝓝 0) := by
  unfold H1 at h
  have hL : Tendsto (fun t : ℕ => Real.log t + eulerMascheroniConstant) atTop atTop := by
    refine tendsto_atTop.2 fun x => ?_
    filter_upwards [(Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
      (eventually_ge_atTop (x - eulerMascheroniConstant))] with t ht
    exact sub_le_iff_le_add.mp ht
  have hlim := (tendsto_const_nhds (x := (4:ℝ))).div_atTop hL
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hlim
  filter_upwards [eventually_gt_atTop (0:ℕ),hL.eventually (eventually_gt_atTop 0),
    h.eventually (lt_mem_nhds (show (0:ℝ) < 1 by norm_num)),
    h.eventually (gt_mem_nhds (show (1:ℝ) < 2 by norm_num))] with t ht hp hl hu
  change 0 < Real.log t + eulerMascheroniConstant at hp
  let L := ∑ d ∈ Icc 1 t, -((μ d : ℝ)/d) * Real.log d
  change 0 < L at hl
  change L < 2 at hu
  have hb : |(∑ d ∈ Icc 1 t, (μ d : ℝ)/d) * (Real.log t + eulerMascheroniConstant)
      + L - 1| ≤ 2 := by
    unfold L
    rw [← basic t ht,sum_mul,← sum_add_distrib,← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _d ∈ Icc 1 t, (2:ℝ)/t := by
        apply sum_le_sum
        intro d hd
        have hd0 : 0 < d := (mem_Icc.mp hd).1
        have ha : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := d))
        rw [show (μ d : ℝ)/d * (Real.log t + eulerMascheroniConstant) +
            -((μ d : ℝ)/d) * Real.log d - (μ d : ℝ)/d * (harmonic (t/d) : ℝ) =
            -((μ d : ℝ)/d) * ((harmonic (t/d) : ℝ) -
              (Real.log t - Real.log d + eulerMascheroniConstant)) by ring,
          abs_mul,abs_neg,abs_div,Nat.abs_cast]
        refine (mul_le_mul (div_le_div_of_nonneg_right ha (by positivity))
          (harmonic_scaled ht hd0) (abs_nonneg _) (by positivity)).trans ?_
        exact le_of_eq (by field_simp)
      _ = _ := by rw [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]; field_simp
  simp only [Function.comp_apply]
  rw [le_div_iff₀ hp,← abs_of_pos hp,← abs_mul,abs_le]
  rw [abs_le] at hb
  constructor <;> linarith
lemma convolution (u b : ℕ → ℝ)
    (hu : ∀ p, u p = if p ≤ 3 then 1 else -1 / ((p:ℝ)-1))
    (hb : ∀ n, b n = (∏ p ∈ n.primeFactors, u p) / n) (t : ℕ) :
    (∑' d : ℕ, b d * ((∑ e ∈ Icc 1 (t/d), -((μ e : ℝ)/e) * Real.log e) -
      Real.log d * ∑ e ∈ Icc 1 (t/d), (μ e : ℝ)/e)) =
    ∑ n ∈ Ioc 0 t, -((μ n : ℝ) * Real.log n) *
      (if n.Coprime 6 then (1:ℝ)/n.totient else 0) := by
  rw [tsum_eq_sum (s := Icc 1 t)]
  · simp only [mul_sum,← sum_sub_distrib,mul_sub]
    rw [triangle t (fun d e => b d * (-((μ e : ℝ)/e) * Real.log e) -
      b d * (Real.log d * ((μ e : ℝ)/e)))]
    have hs : Ioc 0 t = Icc 1 t := by ext; simp; omega
    rw [hs]
    apply sum_congr rfl
    intro n hn
    have hp : 0 < n := (mem_Icc.mp hn).1
    calc
      _ = (∑ d ∈ n.divisors, (μ (n/d) : ℝ) * ∏ p ∈ d.primeFactors, u p) *
          (-Real.log n / n) := by
        rw [sum_mul]
        apply sum_congr rfl
        intro d hd
        have he : (n:ℝ) = (d:ℝ)*↑(n/d) := by
          exact_mod_cast (Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1).symm
        have hd0 := Nat.pos_of_mem_divisors hd
        have he0 := Nat.div_pos (Nat.divisor_le hd) hd0
        rw [hb,he,Real.log_mul (by positivity) (by positivity)]
        ring
      _ = _ := by rw [factor u hu _ hp]; field_simp
  · intro d hd
    have he : t/d = 0 := by
      by_cases h : d = 0
      · simp [h]
      exact Nat.div_eq_of_lt (lt_of_not_ge fun h' =>
        hd (mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr h,h'⟩))
    simp [he]
lemma transfer (L M b : ℕ → ℝ) (hl : Tendsto L atTop (𝓝 1)) (hm : Tendsto M atTop (𝓝 0))
    (hb : b 0 = 0) (hs : Summable (fun n : ℕ => (1 + Real.log n)*|b n|)) :
    Tendsto (fun t : ℕ => ∑' d : ℕ, b d * (L (t/d) - Real.log d * M (t/d)))
      atTop (𝓝 (∑' d, b d)) := by
  obtain ⟨A,hA⟩ := hl.abs.bddAbove_range
  obtain ⟨B,hB⟩ := hm.abs.bddAbove_range
  have ha (t : ℕ) : |L t| ≤ A := hA ⟨t,rfl⟩
  have hc (t : ℕ) : |M t| ≤ B := hB ⟨t,rfl⟩
  have ha0 := (abs_nonneg _).trans (ha 0)
  have hb0 := (abs_nonneg _).trans (hc 0)
  apply tendsto_tsum_of_dominated_convergence (hs.mul_left (A+B))
  · intro d
    by_cases hd : d = 0
    · simp [hd,hb]
    have hlim : Tendsto (fun t : ℕ => t/d) atTop atTop := by
      refine tendsto_atTop.2 fun n => ?_
      filter_upwards [eventually_ge_atTop (n*d)] with t ht
      exact (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hd)).2 ht
    simpa using ((hl.comp hlim).sub ((hm.comp hlim).const_mul (Real.log d))).const_mul (b d)
  · refine Eventually.of_forall fun t d => ?_
    have h0 := Real.log_natCast_nonneg d
    rw [Real.norm_eq_abs,abs_mul]
    calc
      _ ≤ |b d| * (A + Real.log d * B) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        apply (abs_sub _ _).trans
        rw [abs_mul,abs_of_nonneg h0]
        exact add_le_add (ha _) (mul_le_mul_of_nonneg_left (hc _) h0)
      _ ≤ _ := by
        rw [mul_comm |b d|,← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        nlinarith

theorem main : H1 → H2 → OMA.R_oeis_a214496_R1_H2_R1.H1 := by
  intro hl hs
  let u := fun p : ℕ => if p ≤ 3 then (1:ℝ) else -1 / ((p:ℝ)-1)
  let b := fun n : ℕ => (∏ p ∈ n.primeFactors, u p) / n
  have hu (p : ℕ) : |u p| = if p ≤ 3 then (1:ℝ) else 1 / ((p:ℝ)-1) := by
    unfold u
    split
    · simp
    · have hp : (1:ℝ) < p := by exact_mod_cast (by omega : 1 < p)
      rw [abs_div,abs_of_pos (sub_pos.mpr hp)]
      simp
  have hsum : Summable (fun n : ℕ => (1 + Real.log n) * |b n|) := by
    unfold H2 at hs
    apply hs.congr
    intro n
    simp only [b,abs_div,abs_prod,hu,Nat.abs_cast]
    ring
  have hmass := mass u b (fun _ => rfl) (fun _ => rfl)
    (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n =>
      le_mul_of_one_le_left (abs_nonneg _) (le_add_of_nonneg_right (Real.log_natCast_nonneg n))) hsum)
  have h := transfer _ _ b hl (M_zero hl) (by simp [b]) hsum
  have h1 : (1:ℝ) < ∑' d, b d := by linarith
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.eventually (lt_mem_nhds h1))
  refine ⟨N,fun t ht => ?_⟩
  rw [← convolution u b (fun _ => rfl) (fun _ => rfl)]
  exact (hN t ht).le
end OMA.R_oeis_a214496_R1_H2_R1_H1_R1
