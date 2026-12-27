import OMAReductions.R_Erdos5_erdos_5_R1_H1_R2
import Mathlib

/-!
# Anchored local factorial moments

A variance proof of the anchored local sieve mean. In a complete period
the two-point correlation has initial sums bounded by the independent
model. The resulting variance estimate survives conditioning on a unit
because every fixed power of the inverse unit density is sublinear.

Write T(q) for Euler's totient and K(q) for q/T(q). For a reduced
anchor a let Y count the units at offsets 1 to H. The key estimates are

* pairUpper: the average of the two-point counts at shifts 1 to H
  is at most T(q)^2/q, even when H is shorter than a period.
* deviation: the mean absolute error of K(q) Y about H, conditional
  on a being a unit, is at most K(q) sqrt(H).
* stepBound: raising the falling factorial order from j to j+1 changes
  its normalized mean by at most K(q)^(j+1) (sqrt(H)+j)/H.

For q=H! the last expression tends to zero by costSmall, which uses
Chebyshev's upper bound on the prime counting function. This argument
does not require a prime-tuple conjecture.
-/

namespace Anchored
open Finset Filter
open scoped Topology
noncomputable section

/-- Indicator of a reduced residue. -/
def U (q a : ℕ) : ℝ := if a.Coprime q then 1 else 0

/-- Count anchors whose translate by d is also a unit. -/
def R (q d : ℕ) : ℝ := ∑ a ∈ range q, U q a * U q (a+d)

/-- The number of reduced residues as a real number. -/
def T (q : ℕ) : ℝ := q.totient

lemma sumU (q : ℕ) : (∑ a ∈ range q, U q a) = T q := by
  simp only [U, T, Nat.totient, Nat.coprime_comm (n := q), sum_boole]

lemma congrU {q a b : ℕ} (h : a ≡ b [MOD q]) : U q a = U q b := by
  simp only [U,Nat.coprime_iff_gcd_eq_one,h.gcd_eq]

lemma sumAffine {q b : ℕ} (hq : 0 < q) (hb : q.Coprime b) (a : ℕ)
    (f : ℕ → ℝ) (period : ∀ i j, i ≡ j [MOD q] → f i = f j) :
    (∑ i ∈ range q, f (a+i*b)) = ∑ i ∈ range q, f i := by
  let g (i : Fin q) : Fin q := ⟨(a+i.val*b)%q,Nat.mod_lt _ hq⟩
  have inj : Function.Injective g := by
    intro i j eq
    have h : a+i.val*b ≡ a+j.val*b [MOD q] := congrArg Fin.val eq
    have h' := Nat.ModEq.add_left_cancel (Nat.ModEq.refl a) h
    exact Fin.ext ((Nat.ModEq.cancel_right_of_coprime hb.gcd_eq_one h').eq_of_lt_of_lt
      i.isLt j.isLt)
  rw [← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range]
  let e := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨inj,rfl⟩)
  exact Fintype.sum_equiv e _ _ (fun i => period _ _ (Nat.mod_modEq _ _).symm)

lemma sumShift {q : ℕ} (hq : 0 < q) (a : ℕ) (f : ℕ → ℝ)
    (period : ∀ i j, i ≡ j [MOD q] → f i = f j) :
    (∑ i ∈ range q, f (i+a)) = ∑ i ∈ range q, f i := by
  simpa only [mul_one,add_comm a] using sumAffine hq (Nat.coprime_one_right q) a f period

lemma factorShift {q p : ℕ} (hq : 0 < q) (hc : q.Coprime p) (d : ℕ) :
    R q (d*p) = R q d := by
  unfold R
  rw [← sumAffine hq hc 0 (fun a => U q a * U q (a+d*p))
    (fun _ _ h => by rw [congrU h,congrU (h.add_right _)])]
  apply sum_congr rfl
  intro i _
  have mult (a : ℕ) : U q (a*p) = U q a := by
    have eq : (a*p).Coprime q ↔ a.Coprime q :=
      ⟨fun h => (Nat.coprime_mul_iff_left.mp h).1,fun h => h.mul_left hc.symm⟩
    unfold U
    rw [if_congr eq rfl rfl]
  rw [zero_add,← add_mul,mult,mult]

private lemma blocks (q p : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ range (q*p), f i) = ∑ a ∈ range q, ∑ j ∈ range p, f (a+j*q) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Nat.mul_succ,sum_range_add,ih]
    simp only [sum_range_succ,sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [mul_comm p,add_comm]

private lemma primeR {p : ℕ} (hp : p.Prime) (d : ℕ) :
    R p d = (p:ℝ)-2 + if p ∣ d then 1 else 0 := by
  have eq (i : ℕ) : U p i * U p (i+d) =
      U p i + U p (i+d) - 1 + (if p ∣ d then 1 else 0) * (1-U p i) := by
    by_cases h : p ∣ i
    · have iff : p ∣ i+d ↔ p ∣ d := Nat.dvd_add_right h
      have h0 : U p i = 0 := if_neg (fun hi => hp.coprime_iff_not_dvd.mp hi.symm h)
      rw [h0]
      by_cases hd : p ∣ d
      · have hz : U p (i+d) = 0 := if_neg (fun ht => hp.coprime_iff_not_dvd.mp ht.symm (iff.mpr hd))
        rw [hz,if_pos hd]; ring
      · have hz : U p (i+d) = 1 := if_pos (hp.coprime_iff_not_dvd.mpr (mt iff.mp hd)).symm
        rw [hz,if_neg hd]; ring
    · have hi : i.Coprime p := (hp.coprime_iff_not_dvd.mpr h).symm
      rw [show U p i = 1 from if_pos hi]; ring
  unfold R
  simp only [eq,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,
    sumShift hp.pos d (U p) (fun _ _ h => congrU h),sumU,T,Nat.totient_prime hp,
    Nat.cast_sub hp.one_le,Nat.cast_one]
  ring

/-- Adjoining a new prime excludes two residues unless it divides the shift. -/
lemma recurrence {q p : ℕ} (hp : p.Prime) (d : ℕ) :
    R (q*p) d = R q d * (if p ∣ q then (p:ℝ) else (p:ℝ)-2 + if p ∣ d then 1 else 0) := by
  unfold R
  rw [blocks,sum_mul]
  refine sum_congr rfl fun a _ => ?_
  have eq (j : ℕ) : U (q*p) (a+j*q) * U (q*p) (a+j*q+d) =
      U q a * U q (a+d) * (U p (a+j*q) * U p (a+j*q+d)) := by
    have e : (a+j*q) ≡ a [MOD q] := by simp [Nat.ModEq]
    have mul (n : ℕ) : U (q*p) n = U q n * U p n := by
      simp only [U,Nat.coprime_mul_iff_right]
      split_ifs <;> simp_all
    rw [mul,mul,congrU e,congrU (e.add_right d)]
    ring
  simp only [eq,← mul_sum]
  by_cases div : p ∣ q
  · rw [if_pos div]
    by_cases ha : a.Coprime q ∧ (a+d).Coprime q
    · have cond (j : ℕ) : U p (a+j*q) * U p (a+j*q+d) = 1 := by
        have e : (a+j*q) ≡ a [MOD p] :=
          (Nat.ModEq.add_left a (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right div j))).trans
            (by rw [add_zero])
        rw [congrU e,congrU (e.add_right d)]
        rw [show U p a = 1 from if_pos (ha.1.of_dvd_right div),
          show U p (a+d) = 1 from if_pos (ha.2.of_dvd_right div),one_mul]
      simp [cond]
    · have z : U q a * U q (a+d) = 0 := by
        unfold U
        split_ifs <;> simp_all
      simp [z]
  · rw [if_neg div,← primeR hp d]
    congr 1
    exact sumAffine hp.pos (hp.coprime_iff_not_dvd.mpr div) a
      (fun x => U p x * U p (x+d)) (fun _ _ h => by rw [congrU h,congrU (h.add_right _)])

lemma sumMultiples {q p : ℕ} (hq : 0 < q) (hp : p.Prime) (hc : q.Coprime p) (H : ℕ) :
    (∑ d ∈ (Icc 1 H).filter (fun d => p ∣ d), R q d) = ∑ d ∈ Icc 1 (H/p), R q d := by
  symm
  refine sum_bij (fun d _ => d*p) ?_ ?_ ?_ ?_
  · intro d hd
    obtain ⟨lo,hi⟩ := mem_Icc.mp hd
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos lo hp.pos,
      (Nat.le_div_iff_mul_le hp.pos).mp hi⟩,dvd_mul_left _ _⟩
  · intro a _ b _ eq
    exact Nat.eq_of_mul_eq_mul_right hp.pos eq
  · intro d hd
    obtain ⟨inside,div⟩ := mem_filter.mp hd
    obtain ⟨lo,hi⟩ := mem_Icc.mp inside
    exact ⟨d/p,mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd lo div) hp.pos,
      Nat.div_le_div_right hi⟩,Nat.div_mul_cancel div⟩
  · intro d _
    exact (factorShift hq hc d).symm

/-- The total pair count never exceeds the independent prediction. -/
theorem pairUpper (q H : ℕ) (hq : 0 < q) :
    (q:ℝ) * (∑ d ∈ Icc 1 H, R q d) ≤ (H:ℝ) * T q ^ 2 := by
  induction q using Nat.strong_induction_on generalizing H with
  | h n ih =>
    by_cases h1 : n = 1
    · subst n
      simp [R,U,T,Nat.card_Icc]
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h1
    obtain ⟨q,rfl⟩ := hd
    have hq' : 0 < q := Nat.pos_of_mul_pos_left hq
    have smaller : q < p*q := by nlinarith [hp.two_le]
    have prev := ih q smaller H hq'
    have pos : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
    have mult (d : ℕ) := recurrence (q := q) hp d
    by_cases div : p ∣ q
    · have eq : T (p*q) = (p:ℝ)*T q := by
        simp [T,Nat.totient_mul_of_prime_of_dvd hp div]
      rw [eq,mul_comm p q,Nat.cast_mul]
      simp only [mult,if_pos div,← sum_mul]
      linarith only [mul_le_mul_of_nonneg_left prev (sq_nonneg (p:ℝ))]
    · have eq : T (p*q) = ((p:ℝ)-1)*T q := by
        simp [T,Nat.totient_mul_of_prime_of_not_dvd hp div, Nat.cast_sub hp.one_le]
      have short := ih q smaller (H/p) hq'
      have sub : (p:ℝ) * ((H/p:ℕ):ℝ) ≤ (H:ℝ) := by exact_mod_cast Nat.mul_div_le H p
      have scale : 0 ≤ (p:ℝ)*((p:ℝ)-2) := by nlinarith
      have small := mul_le_mul_of_nonneg_left short (show 0 ≤ (p:ℝ) by positivity)
      have cut := mul_le_mul_of_nonneg_right sub (sq_nonneg (T q))
      have rest := mul_le_mul_of_nonneg_left prev scale
      rw [eq,mul_comm p q,Nat.cast_mul]
      simp only [mult,if_neg div,mul_add,mul_ite,mul_one,mul_zero,sum_add_distrib,
        ← sum_mul,← sum_filter,sumMultiples hq' hp (hp.coprime_iff_not_dvd.mpr div).symm]
      linarith only [small,cut,rest]

/-- Unit count on a half-open interval starting at a. -/
def X (q a H : ℕ) : ℝ := ∑ i ∈ range H, U q (a+i)

/-- Reciprocal density of reduced residues. -/
def K (q : ℕ) : ℝ := q / T q

/-- One complete period of reduced anchors. -/
def anchors (q : ℕ) := (range q).filter fun a => a.Coprime q

/-- Surviving positive offsets in the window after the anchor. -/
def hits (q H a : ℕ) := ((Icc 1 H).filter fun i => (a+i).Coprime q).card

lemma hits_eq (q H a : ℕ) : (hits q H a : ℝ) = X q (a+1) H := by
  have eq : Icc 1 H = (range H).image (fun i => i+1) := by
    ext i
    simp only [mem_Icc,mem_image,mem_range]
    constructor
    · intro h
      exact ⟨i-1,by omega,by omega⟩
    · rintro ⟨i,h,rfl⟩
      omega
  unfold hits X
  rw [← sum_boole,eq,sum_image (by exact (add_left_injective 1).injOn)]
  apply sum_congr rfl
  intro i _
  rw [show a + (i+1) = a+1+i by omega]
  rfl

lemma cardAnchors (q : ℕ) : ((anchors q).card:ℝ) = T q := by
  simpa only [U,anchors,sum_boole] using sumU q

lemma tpos {q : ℕ} (hq : 0 < q) : 0 < T q :=
  Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)

lemma kge {q : ℕ} (hq : 0 < q) : 1 ≤ K q := by
  exact (one_le_div (tpos hq)).mpr (by unfold T; exact_mod_cast Nat.totient_le q)

lemma kt {q : ℕ} (hq : 0 < q) : K q * T q = q := div_mul_cancel₀ _ (tpos hq).ne'

lemma periodicX {q a b : ℕ} (H : ℕ) (h : a ≡ b [MOD q]) : X q a H = X q b H :=
  sum_congr rfl (fun i _ => congrU (h.add_right i))

lemma meanX {q : ℕ} (hq : 0 < q) (H : ℕ) :
    (∑ a ∈ range q, X q a H) = H * T q := by
  unfold X
  rw [sum_comm]
  simp only [sumShift hq _ (U q) (fun _ _ h => congrU h),sumU,sum_const,card_range,nsmul_eq_mul]

lemma cross {q : ℕ} (hq : 0 < q) (H : ℕ) :
    (q:ℝ) * (∑ a ∈ range q, U q a * X q (a+1) H) ≤ H * T q ^ 2 := by
  unfold X
  conv_lhs =>
    rhs
    simp only [mul_sum]
  rw [sum_comm]
  have eq : (∑ i ∈ range H, ∑ a ∈ range q, U q a * U q (a+1+i)) =
      ∑ d ∈ Icc 1 H, R q d := by
    refine sum_bij (fun i _ => i+1) ?_ ?_ ?_ ?_
    · intro i hi
      have := mem_range.mp hi
      exact mem_Icc.mpr (by omega)
    · intros; omega
    · intro d hd
      obtain ⟨lo,hi⟩ := mem_Icc.mp hd
      exact ⟨d-1,mem_range.mpr (by omega),by omega⟩
    · intro i _
      unfold R
      exact sum_congr rfl (fun a _ => by rw [show a+1+i = a+(i+1) by omega])
  rw [eq]
  exact pairUpper q H hq

lemma second {q : ℕ} (hq : 0 < q) (H : ℕ) :
    (q:ℝ) * (∑ a ∈ range q, X q a H ^ 2) ≤ H*(q:ℝ)*T q + (H:ℝ)^2*T q^2 := by
  induction H with
  | zero => simp [X]
  | succ H ih =>
    have step (a : ℕ) : X q a (H+1)^2 =
        (X q (a+1) H)^2 + 2*(U q a*X q (a+1) H) + U q a := by
      have hx : X q a (H+1) = X q (a+1) H + U q a := by
        unfold X
        rw [sum_range_succ',add_zero]
        congr 1
        exact sum_congr rfl (fun i _ => by rw [show a+(i+1) = a+1+i by omega])
      rw [hx]
      have sqU : U q a ^ 2 = U q a := by unfold U; split <;> norm_num
      linear_combination sqU
    have shift := sumShift hq 1 (fun a => X q a H ^ 2)
      (fun _ _ h => by rw [periodicX H h])
    simp only [step,sum_add_distrib,← mul_sum,shift,sumU,Nat.cast_succ]
    have nonneg : 0 ≤ T q ^ 2 := sq_nonneg _
    linarith only [ih,cross hq H,nonneg]

/-- Variance over a complete period. Restricting to the desired anchors
can only decrease the sum of squares. -/
theorem variance {q : ℕ} (hq : 0 < q) (H : ℕ) :
    (∑ a ∈ anchors q, (K q * hits q H a - H)^2) ≤ (H:ℝ)*T q*K q^2 := by
  have sub : anchors q ⊆ range q := filter_subset _ _
  refine (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _)).trans ?_
  simp only [hits_eq]
  rw [sumShift hq 1 (fun a => (K q * X q a H - H)^2)
    (fun _ _ h => by rw [periodicX H h])]
  have eq (a : ℕ) : (K q * X q a H - H)^2 =
      (K q)^2 * X q a H ^ 2 - (2*K q*H)*X q a H + (H:ℝ)^2 := by ring
  simp only [eq,sum_add_distrib,sum_sub_distrib,← mul_sum,meanX hq,sum_const,card_range,
    nsmul_eq_mul]
  have bound := mul_le_mul_of_nonneg_left (second hq H) (sq_nonneg (K q))
  have norm := kt hq
  apply le_of_mul_le_mul_left _ (show 0 < (q:ℝ) by positivity)
  linear_combination bound + ((H:ℝ)^2 * (K q*T q-(q:ℝ)))*norm

lemma piSmall :
    Tendsto (fun n : ℕ => ((n.primeCounting:ℝ)+1) / n) atTop (𝓝 0) := by
  have lim := (tendsto_const_nhds (x := Real.log 4 + 1)).div_atTop
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have one := (tendsto_const_nhds (x := (1:ℝ))).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have big := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (Chebyshev.eventually_primeCounting_le (by norm_num : (0:ℝ) < 1))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using lim.add one :
      Tendsto (fun n : ℕ => (Real.log 4+1)/Real.log n + 1/(n:ℝ)) atTop (𝓝 0))
    (Eventually.of_forall (by intro; positivity)) ?_
  filter_upwards [big,eventually_gt_atTop 0] with n hn hpos
  rw [Nat.floor_natCast] at hn
  rw [add_div]
  refine add_le_add_left ?_ _
  rw [div_le_iff₀ (by positivity : 0 < (n:ℝ))]
  rwa [div_mul_eq_mul_div]

lemma costProduct (n : ℕ) :
    K n.factorial = ∏ p ∈ n.primesLE, ((p:ℝ)/((p:ℝ)-1)) := by
  have primes : n.factorial.primeFactors = n.primesLE := by
    ext p
    rw [Nat.mem_primeFactors,Nat.mem_primesLE]
    exact ⟨fun h => ⟨h.1.dvd_factorial.mp h.2.1,h.1⟩,
      fun h => ⟨h.2,h.2.dvd_factorial.mpr h.1,(Nat.factorial_pos _).ne'⟩⟩
  have eq := Nat.totient_mul_prod_primeFactors n.factorial
  rw [primes] at eq
  have positive : 0 < ∏ p ∈ n.primesLE, ((p:ℝ)-1) := by
    apply prod_pos
    intro p hp
    exact sub_pos.mpr (by exact_mod_cast Nat.one_lt_of_mem_primesLE hp)
  have sub : (∏ p ∈ n.primesLE, ((p:ℝ)-1)) =
      ((∏ p ∈ n.primesLE, (p-1) : ℕ) : ℝ) := by
    rw [Nat.cast_prod]
    apply prod_congr rfl
    intro p hp
    rw [Nat.cast_sub (Nat.one_lt_of_mem_primesLE hp).le,Nat.cast_one]
  unfold K
  rw [prod_div_distrib,div_eq_div_iff (tpos (Nat.factorial_pos _)).ne' positive.ne',sub,
    mul_comm _ (T _),← Nat.cast_prod]
  unfold T
  exact_mod_cast eq.symm

private theorem growthStep (j : ℕ) {p c : ℝ} (hp : 2 ≤ p) (hc : 0 ≤ c)
    (room : (j:ℝ)*(c+1) ≤ p) :
    (p/(p-1))^j*c ≤ c+1 := by
  have pp : 0 < p := by linarith
  have half : -2 ≤ -(1/p) := by
    have := (div_le_one pp).mpr (show 1 ≤ p by linarith)
    linarith
  have lower := one_add_mul_le_pow half j
  rw [show 1 + -(1/p) = (p-1)/p by field_simp; ring] at lower
  have gap : c ≤ (1+j*(-(1/p)))*(c+1) := by field_simp; linarith
  have prod := gap.trans (mul_le_mul_of_nonneg_right lower (by linarith : 0 ≤ c+1))
  have hden : 0 < p-1 := by linarith
  rw [← inv_div,inv_pow,inv_mul_le_iff₀ (pow_pos (div_pos hden pp) j)]
  exact prod

/-- Every fixed power of the inverse unit density modulo n! is sublinear. -/
theorem costSmall (j : ℕ) :
    Tendsto (fun n : ℕ => K n.factorial ^ j / n) atTop (𝓝 0) := by
  have small : ∀ᶠ n : ℕ in atTop, (j:ℝ)*((n.primeCounting:ℝ)+1) ≤ (n:ℝ) := by
    have lim : Tendsto (fun n : ℕ => (j:ℝ)*(((n.primeCounting:ℝ)+1)/n)) atTop (𝓝 0) := by
      simpa using piSmall.const_mul (j:ℝ)
    filter_upwards [lim.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),
      eventually_gt_atTop 0] with n h hn
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity : 0 < (n:ℝ)),one_mul] at h
    exact h.le
  obtain ⟨N,hN⟩ := eventually_atTop.1 small
  let B := (K N.factorial)^j
  have bp : 0 ≤ B := pow_nonneg (by linarith [kge (Nat.factorial_pos N)]) _
  have bound (n : ℕ) (hn : N ≤ n) : (K n.factorial)^j ≤ B*((n.primeCounting:ℝ)+1) := by
    induction n,hn using Nat.le_induction with
    | base => exact le_mul_of_one_le_right bp (by simp)
    | succ n hn ih =>
      have room := hN (n+1) (by omega)
      rw [costProduct,← Nat.primesLE_card_eq_primeCounting] at ih ⊢
      rw [Nat.primesLE_succ]
      split
      · rename_i hp
        have fresh := Nat.notMem_primesLE n
        rw [prod_insert fresh,card_insert_of_notMem fresh,mul_pow]
        rw [← Nat.primesLE_card_eq_primeCounting,Nat.primesLE_succ,if_pos hp,
          card_insert_of_notMem fresh,Nat.cast_add,Nat.cast_one] at room
        have h2 : (2:ℝ) ≤ ↑(n+1) := by exact_mod_cast hp.two_le
        have fac := growthStep j h2 (by positivity : 0 ≤ ((n.primesLE.card:ℝ)+1)) room
        have nonneg : 0 ≤ ((↑(n+1:ℕ):ℝ)/((↑(n+1:ℕ):ℝ)-1))^j := by
          have : 0 < (↑(n+1:ℕ):ℝ)-1 := by linarith
          positivity
        simp only [Nat.cast_add,Nat.cast_one] at fac nonneg ⊢
        refine (mul_le_mul_of_nonneg_left ih nonneg).trans ?_
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left fac bp
      · exact ih
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using piSmall.const_mul B :
      Tendsto (fun n : ℕ => B*(((n.primeCounting:ℝ)+1)/n)) atTop (𝓝 0)) ?_ ?_
  · exact Eventually.of_forall fun n => div_nonneg (pow_nonneg
      (by linarith [kge (Nat.factorial_pos n)]) _) (Nat.cast_nonneg n)
  · filter_upwards [eventually_ge_atTop N] with n hn
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (bound n hn) (Nat.cast_nonneg _)

/-- The mean absolute deviation on the reduced anchors is controlled by
the square root of the unconditional variance divided by their density. -/
lemma deviation {q : ℕ} (hq : 0 < q) (H : ℕ) :
    (∑ a ∈ anchors q, |K q * hits q H a - H|) ≤ T q * K q * Real.sqrt H := by
  have c := sq_sum_le_card_mul_sum_sq (s := anchors q)
    (f := fun a => |K q * hits q H a - H|)
  simp only [sq_abs,cardAnchors] at c
  have h := c.trans (mul_le_mul_of_nonneg_left (variance hq H) (tpos hq).le)
  have k : 0 < K q := lt_of_lt_of_le zero_lt_one (kge hq)
  have t := tpos hq
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  exact h.trans_eq (by ring)

/-- Falling factorial normalized by the predicted first moment. -/
def value (q H j a : ℕ) : ℝ :=
  ((hits q H a).descFactorial j : ℝ) * (K q / H)^j

/-- Mean of the normalized falling factorial over reduced anchors. -/
def average (q H j : ℕ) : ℝ :=
  (∑ a ∈ anchors q, value q H j a) / T q

lemma valueBound {q H : ℕ} (hq : 0 < q) (hH : 0 < H) (j a : ℕ) :
    0 ≤ value q H j a ∧ value q H j a ≤ K q ^ j := by
  have k : 0 < K q := lt_of_lt_of_le zero_lt_one (kge hq)
  have size : hits q H a ≤ H := by
    simpa [hits,Nat.card_Icc] using
      (card_filter_le (Icc 1 H) (fun i => (a+i).Coprime q))
  have bound : ((hits q H a).descFactorial j : ℝ) ≤ (H:ℝ)^j := by
    exact_mod_cast (Nat.descFactorial_le_pow _ j).trans (Nat.pow_le_pow_left size j)
  unfold value
  refine ⟨by positivity,(mul_le_mul_of_nonneg_right bound (by positivity : 0 ≤ (K q / H)^j)).trans_eq ?_⟩
  rw [← mul_pow,mul_div_cancel₀ _ (by positivity : (H:ℝ) ≠ 0)]

lemma increment {q H : ℕ} (hq : 0 < q) (hH : 0 < H) (j a : ℕ) :
    |value q H (j+1) a - value q H j a| ≤
      K q ^ j * (|K q * hits q H a - H| + j * K q) / H := by
  have k : 0 < K q := lt_of_lt_of_le zero_lt_one (kge hq)
  let n := hits q H a
  have step : value q H (j+1) a - value q H j a =
      value q H j a * (K q * (↑(n-j:ℕ):ℝ) - H) / H := by
    unfold value n
    rw [Nat.descFactorial_succ,Nat.cast_mul,pow_succ]
    field_simp
  have diff : |K q * (↑(n-j:ℕ):ℝ) - H| ≤ |K q * n - H| + j * K q := by
    have small : (↑(n-j:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.sub_le n j
    have big : (n:ℝ) ≤ ↑(n-j:ℕ) + (j:ℝ) := by exact_mod_cast (show n ≤ n-j+j by omega)
    apply abs_le.mpr
    constructor
    · linarith only [neg_le_abs (K q * n - H),mul_le_mul_of_nonneg_left big k.le]
    · linarith only [le_abs_self (K q * n - H),mul_le_mul_of_nonneg_left small k.le,
        mul_nonneg (Nat.cast_nonneg (α := ℝ) j) k.le]
  obtain ⟨lo,hi⟩ := valueBound hq hH j a
  rw [step,abs_div,abs_mul,abs_of_nonneg lo,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) H)]
  exact div_le_div_of_nonneg_right
    (mul_le_mul hi diff (abs_nonneg _) (by positivity)) (by positivity)

/-- Control consecutive orders by the mean absolute deviation. -/
theorem stepBound {q H : ℕ} (hq : 0 < q) (hH : 0 < H) (j : ℕ) :
    |average q H (j+1) - average q H j| ≤
      K q ^ (j+1) * (Real.sqrt H + j) / H := by
  have k : 0 < K q := lt_of_lt_of_le zero_lt_one (kge hq)
  have t := tpos hq
  unfold average
  rw [← sub_div,← sum_sub_distrib,abs_div,abs_of_pos t]
  have total := (abs_sum_le_sum_abs _ (anchors q)).trans
    (sum_le_sum (s := anchors q) (fun a _ => increment hq hH j a))
  rw [← sum_div,← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,cardAnchors] at total
  refine (div_le_div_of_nonneg_right total t.le).trans ?_
  have est := add_le_add_left (deviation hq H) (T q * ((j:ℝ)*K q))
  have upper := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left est (pow_nonneg k.le j)) (Nat.cast_nonneg (α := ℝ) H)) t.le
  refine upper.trans_eq ?_
  rw [pow_succ]
  field_simp

lemma errorLimit (j : ℕ) :
    Tendsto (fun H : ℕ => K H.factorial^(j+1) * (Real.sqrt H + j) / H) atTop (𝓝 0) := by
  have rootLimit := (costSmall ((j+1)*2)).sqrt
  rw [Real.sqrt_zero] at rootLimit
  have sm : Tendsto (fun H : ℕ => K H.factorial^(j+1) / Real.sqrt H)
      atTop (𝓝 0) := by
    refine rootLimit.congr (fun H => ?_)
    have nonneg : 0 ≤ K H.factorial := by linarith [kge (Nat.factorial_pos H)]
    rw [pow_mul,Real.sqrt_div (by positivity),Real.sqrt_sq (by positivity)]
  have both := sm.add ((costSmall (j+1)).mul_const (j:ℝ))
  rw [zero_mul,add_zero] at both
  refine both.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with H hH
  have h : 0 < (H:ℝ) := by positivity
  have root : 0 < Real.sqrt H := Real.sqrt_pos.mpr h
  have eq : K H.factorial^(j+1) / Real.sqrt H =
      K H.factorial^(j+1) * Real.sqrt H / H := by
    rw [div_eq_div_iff root.ne' h.ne',mul_assoc,← sq,Real.sq_sqrt h.le]
  rw [eq]
  ring

/-- All fixed normalized falling factorial moments converge to one. -/
theorem momentLimit (j : ℕ) :
    Tendsto (fun H : ℕ => average H.factorial H j) atTop (𝓝 1) := by
  induction j with
  | zero =>
    have eq (H : ℕ) : average H.factorial H 0 = 1 := by
      simp only [average,value,Nat.descFactorial_zero,Nat.cast_one,pow_zero,
        sum_const,nsmul_eq_mul,cardAnchors,mul_one]
      exact div_self (tpos (Nat.factorial_pos H)).ne'
    simp only [eq,tendsto_const_nhds]
  | succ j ih =>
    have diff : Tendsto (fun H : ℕ => average H.factorial H (j+1) - average H.factorial H j)
        atTop (𝓝 0) := by
      have low := (errorLimit j).neg
      rw [neg_zero] at low
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low (errorLimit j)
      · filter_upwards [eventually_gt_atTop 0] with H h
        exact (abs_le.mp (stepBound (Nat.factorial_pos H) h j)).1
      · filter_upwards [eventually_gt_atTop 0] with H h
        exact (abs_le.mp (stepBound (Nat.factorial_pos H) h j)).2
    simpa only [sub_add_cancel,zero_add] using diff.add ih

lemma model_eq (j H : ℕ) (L : ℝ) (hH : 0 < H) (hL : 0 < L) :
    (∑ a ∈ anchors H.factorial, ((hits H.factorial H a).choose j : ℝ)) /
        (anchors H.factorial).card *
        ((H.factorial:ℝ) / ((anchors H.factorial).card * L))^j =
      average H.factorial H j * ((H:ℝ)/L)^j / j.factorial := by
  let q := H.factorial
  have t : 0 < T q := tpos (Nat.factorial_pos H)
  have fact : 0 < (j.factorial : ℝ) := by positivity
  have eq (a : ℕ) : value q H j a =
      ((hits q H a).choose j : ℝ) * ((j.factorial : ℝ)*(K q/H)^j) := by
    rw [value,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
    ring
  change (∑ a ∈ anchors q, ((hits q H a).choose j : ℝ)) /
        (anchors q).card * ((q:ℝ) / ((anchors q).card * L))^j =
      average q H j * ((H:ℝ)/L)^j / j.factorial
  simp only [cardAnchors,average,eq,← sum_mul,K]
  simp only [div_pow,mul_pow]
  field_simp

end
end Anchored

open Filter Anchored
open scoped Topology

theorem OMA.solution : OMA.R_Erdos5_erdos_5_R1_H1_R2.H1 := by
  intro t ht j
  let H := fun N : ℕ => ⌊t * Real.log N⌋₊
  have logTop : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have large : Tendsto H atTop atTop :=
    tendsto_nat_floor_atTop.comp (logTop.const_mul_atTop ht)
  have scale : Tendsto (fun N : ℕ => (H N : ℝ)/Real.log N) atTop (𝓝 t) :=
    (tendsto_nat_floor_mul_div_atTop ht.le).comp logTop
  have limit := (((momentLimit j).comp large).mul (scale.pow j)).div_const (j.factorial : ℝ)
  rw [one_mul] at limit
  refine limit.congr' ?_
  filter_upwards [large.eventually (eventually_gt_atTop 0),
    logTop.eventually (eventually_gt_atTop 0)] with N hn hl
  exact (model_eq j (H N) (Real.log N) hn hl).symm
