import OMAReductions.R_mo_297054_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

-- Step mo-297054.R1.H2.R1.H2.R1.H2.R1.H3.R1.H1. Credit: @wanghaozong88.
-- Every contributing word has length one or d. The chronological
-- disk polynomial can be evaluated at ±1. Its coefficient weights then
-- give a convex interpolation or a factorial-dominated extrapolation.
-- The estimates hold for arbitrary masses and arbitrary d ≥ 6.

noncomputable section
open Finset PowerSeries

namespace KrzyzTransfer

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def moments (q : ℕ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk (fun k => if k = 0 then 0 else q k)

/-- Chronological product, applied to the left endpoint using the adjoints
of the ordered rank-one phase rotations. -/
def state (v : ℕ → H) (t : ℝ) (z : ℂ) : ℕ → H
  | 0 => v 0
  | j+1 =>
    let x := state v t z j
    let p := (inner ℂ (v (j+1)) x / (t : ℂ)) • v (j+1)
    (x-p) + (starRingEnd ℂ z) • p

theorem state_norm (v : ℕ → H) (t : ℝ) (ht : 0<t) (z : ℂ) (hz : ‖z‖=1)
    (diag : ∀ j, inner ℂ (v j) (v j) = (t : ℂ)) (n0 : ‖v 0‖^2 = t) :
    ∀ j, ‖state v t z j‖^2 = t := by
  have hc : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  intro j
  induction j with
  | zero => exact n0
  | succ j ih =>
    let x := state v t z j
    let p := (inner ℂ (v (j+1)) x / (t : ℂ)) • v (j+1)
    have member : inner ℂ (v (j+1)) p = inner ℂ (v (j+1)) x := by
      rw [show p = _ by rfl, inner_smul_right,diag,div_mul_cancel₀ _ hc]
    have orth : inner ℂ p (x-p) = 0 := by
      change inner ℂ ((_ : ℂ) • v (j+1)) (x-p) = 0
      rw [inner_smul_left, inner_sub_right, member, sub_self, mul_zero]
    have orth' : inner ℂ ((starRingEnd ℂ z) • p) (x-p) = 0 := by
      rw [inner_smul_left,orth,mul_zero]
    have h1 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ orth
    simp only [← sq] at h1
    have h2 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ orth'
    rw [add_comm ((starRingEnd ℂ z) • p) (x-p)] at h2
    simp only [← sq, norm_smul, Complex.norm_conj, hz, one_mul] at h2
    change ‖(x-p) + (starRingEnd ℂ z) • p‖^2=t
    rw [h2,← h1,add_sub_cancel]
    exact ih

def endpoint (v : ℕ → H) (t : ℝ) (z : ℂ) (k : ℕ) : ℂ :=
  inner ℂ (state v t z (k-1)) (v k)

theorem state_inner_step (v : ℕ → H) (t : ℝ) (z : ℂ) (j n : ℕ) :
    inner ℂ (state v t z (j+1)) (v n) = inner ℂ (state v t z j) (v n) +
      (z-1)/(t : ℂ)*endpoint v t z (j+1)*inner ℂ (v (j+1)) (v n) := by
  simp only [state, endpoint, Nat.add_sub_cancel, inner_add_left,inner_sub_left,inner_smul_left,
    map_div₀,Complex.conj_ofReal,inner_conj_symm,Complex.conj_conj]
  ring

theorem endpoint_rec (v : ℕ → H) (t : ℝ) (z : ℂ) (q : ℕ → ℂ)
    (ip : ∀ i j, i ≤ j → inner ℂ (v i) (v j) = q (j-i)) (n : ℕ) (hn : 0<n) :
    endpoint v t z n = q n + (z-1)/(t : ℂ) *
      ∑ j ∈ Ico 1 n, endpoint v t z j * q (n-j) := by
  have aux (k : ℕ) (hk : k ≤ n) : inner ℂ (state v t z k) (v n) =
      q n + (z-1)/(t : ℂ) * ∑ j ∈ Ico 1 (k+1), endpoint v t z j * q (n-j) := by
    induction k with
    | zero => simpa [state] using ip 0 n (Nat.zero_le _)
    | succ k ih =>
      rw [state_inner_step, ih (by omega), ip _ _ hk,
        sum_Ico_succ_top (by omega : 1 ≤ k+1)]
      ring
  simpa [endpoint,show n-1+1=n by omega] using aux (n-1) (by omega)

def evaluated (q : ℕ → ℂ) (c : ℂ) (d n : ℕ) : ℂ :=
  ∑ k ∈ range d, c^k * coeff n ((moments q)^(k+1))

theorem positive_convolution (q : ℕ → ℂ) (d n : ℕ) (hd : 0<d) (hn : 0<n) :
    coeff n ((moments q)^(d+1)) =
      ∑ j ∈ Ico 1 n, coeff j ((moments q)^d) * q (n-j) := by
  rw [pow_succ,KrzyzReduction.coeff_product,sum_range_succ,Nat.sub_self]
  have zero : coeff 0 (moments q) = 0 := by simp [moments]
  have ze := zero
  rw [coeff_zero_eq_constantCoeff_apply] at ze
  rw [zero,mul_zero,add_zero,sum_range_eq_add_Ico _ hn,coeff_zero_eq_constantCoeff_apply,
    map_pow,ze,zero_pow hd.ne',zero_mul,zero_add]
  apply sum_congr rfl
  intro j hj
  rw [moments, coeff_mk, if_neg (by have := (mem_Ico.mp hj).2; omega)]

theorem evaluated_succ (q : ℕ → ℂ) (c : ℂ) (d n : ℕ) (hn : 0<n) :
    evaluated q c (d+1) n = q n + c * ∑ j ∈ Ico 1 n, evaluated q c d j * q (n-j) := by
  unfold evaluated
  have hc : coeff n (moments q) = q n := by rw [moments,coeff_mk,if_neg hn.ne']
  rw [sum_range_succ',pow_zero,one_mul,zero_add,pow_one,hc]
  rw [add_comm]
  congr 1
  simp_rw [positive_convolution q _ n (Nat.succ_pos _) hn, Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  simp only [sum_mul,mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [pow_succ c j]
  ring

/-- The recurrence determines the sequence as the truncated geometric jet. -/
theorem endpoint_transfer (b q : ℕ → ℂ) (c : ℂ)
    (rec : ∀ n, 0<n → b n = q n + c * ∑ j ∈ Ico 1 n, b j*q (n-j)) (N : ℕ) :
    ∀ n, 0<n → n ≤ N → b n = evaluated q c N n := by
  induction N with
  | zero => intros; omega
  | succ N ih =>
    intro n hn hN
    rw [rec n hn, evaluated_succ q c N n hn]
    congr 2
    apply sum_congr rfl
    intro i hi
    rw [ih i (mem_Ico.mp hi).1 (by have := (mem_Ico.mp hi).2; omega)]

theorem circle_bound {n m : ℕ} (w : Fin m → ℝ) (u : Fin m → ℂ) (t : ℝ) (q : ℕ → ℂ)
    (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, ‖u i‖=1) (ht : 0<t) (hm : ∑ i, w i=t)
    (hq : ∀ j, q j=∑ i, (w i : ℂ)*u i^j) (hn : 0<n) (z : ℂ) (hz : ‖z‖=1) :
    ‖evaluated q ((z-1)/(t : ℂ)) n n‖ ≤ t := by
  let v (j : ℕ) : EuclideanSpace ℂ (Fin m) := WithLp.toLp 2
    (fun i => (Real.sqrt (w i) : ℂ)*u i^j)
  have ip (i j : ℕ) (h : i ≤ j) : inner ℂ (v i) (v j) = q (j-i) :=
    (KrzyzSparse.weighted_monomial_inner w u hw hu i j h).trans (hq _).symm
  have q0 : q 0 = t := by simp [hq, ←hm]
  have diag (i : ℕ) : inner ℂ (v i) (v i) = (t : ℂ) := by simpa [q0] using ip i i le_rfl
  have nv (j : ℕ) : ‖v j‖^2 = t := by
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),diag]
    exact Complex.ofReal_re t
  have normstate := state_norm v t ht z hz diag (nv 0) (n-1)
  have nel := norm_inner_le_norm (𝕜 := ℂ) (state v t z (n-1)) (v n)
  change ‖endpoint v t z n‖ ≤ _ at nel
  rw [← endpoint_transfer _ q _ (endpoint_rec v t z q ip) n n hn le_rfl]
  nlinarith only [nel,normstate,nv n,sq_nonneg (‖state v t z (n-1)‖ - ‖v n‖)]

/-- A nonzero power-series coefficient is witnessed by an active
 composition of the specified length. -/
theorem power_witness (q : ℕ → ℂ) (k n : ℕ) (h : coeff n ((moments q)^k) ≠ 0) :
    ∃ l : List ℕ, l.sum=n ∧ l.length=k ∧ ∀ j ∈ l, 0<j ∧ q j ≠ 0 := by
  induction k generalizing n with
  | zero => exact ⟨[], by simp_all [coeff_one], rfl, by simp⟩
  | succ k ih =>
    rw [pow_succ, coeff_mul] at h
    obtain ⟨⟨i, j⟩, hij, hp⟩ := exists_ne_zero_of_sum_ne_zero h
    obtain ⟨ha, hb⟩ := mul_ne_zero_iff.mp hp
    simp [moments] at hb
    obtain ⟨l, rfl, rfl, hl⟩ := ih i ha
    exact ⟨j :: l, by simpa [add_comm] using hij, rfl,
      List.forall_mem_cons.2 ⟨⟨Nat.pos_of_ne_zero hb.1, hb.2⟩, hl⟩⟩

theorem power_peak (d : ℕ) (hd : 0<d) (t : ℝ) (ht : 0 ≤ t) :
    t^d ≤ (d:ℝ)^d * Real.exp (t-d) := by
  have dp : 0<(d:ℝ) := by exact_mod_cast hd
  have h : t/d ≤ Real.exp (t/d-1) := by linarith only [Real.add_one_le_exp (t/d-1)]
  have hp := pow_le_pow_left₀ (div_nonneg ht dp.le) h d
  rw [div_pow,← Real.exp_nat_mul,show (d:ℝ)*(t/d-1)=t-d by field_simp] at hp
  simpa [mul_comm] using (div_le_iff₀ (pow_pos dp d)).mp hp

theorem factorial_peak (d : ℕ) (hd : 5 ≤ d) :
    2*(d:ℝ)^d ≤ (d.factorial:ℝ)*Real.exp (d-1) := by
  induction d, hd using Nat.le_induction with
  | base =>
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 4) 9
    norm_num [sum_range_succ,Nat.factorial] at h ⊢
    linarith
  | succ d hd ih =>
    have hp := power_peak d (by omega) ((d:ℝ)+1) (by positivity)
    rw [show (d:ℝ)+1-d=1 by ring] at hp
    have hf := mul_le_mul_of_nonneg_right ih (Real.exp_pos 1).le
    simp only [mul_assoc] at hf
    rw [← Real.exp_add,show (d:ℝ)-1+1=d by ring] at hf
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ,add_sub_cancel_right]
    calc 2*(((d:ℝ)+1)^d*((d:ℝ)+1)) ≤ (2*((d:ℝ)^d*Real.exp 1))*((d:ℝ)+1) := by
           nlinarith only [mul_le_mul_of_nonneg_right hp (show 0 ≤ (d:ℝ)+1 by positivity)]
         _ ≤ _ := by
           nlinarith only [mul_le_mul_of_nonneg_right hf (show 0 ≤ (d:ℝ)+1 by positivity)]

theorem factorial_budget (d : ℕ) (hd : 5 ≤ d) (t : ℝ) (ht : 0 ≤ t) :
    2*t^d / d.factorial ≤ Real.exp (t-1) := by
  have hf : (0:ℝ)<d.factorial := by positivity
  have hp := power_peak d (by omega) t ht
  have h := mul_le_mul_of_nonneg_right (factorial_peak d hd) (Real.exp_pos (t-d)).le
  simp only [mul_assoc] at h
  rw [← Real.exp_add,show (d:ℝ)-1+(t-d)=t-1 by ring] at h
  apply (div_le_iff₀ hf).2
  linarith only [hp,h]

/-- Sampling at 1 and −1 suffices when the centered disk polynomial has
only its constant and its degree-d terms. -/
theorem two_samples (d : ℕ) (hd : 5 ≤ d) (t : ℝ) (ht : 0<t) (A B : ℂ)
    (h : ∀ z : ℂ, ‖z‖=1 → ‖A + ((z-1)/t)^d * B‖ ≤ t) :
    Real.exp (-t) * ‖-2 * A + (-2:ℂ)^(d+1)/((d+1).factorial:ℂ) * B‖ ≤ 2/Real.exp 1 := by
  have h₀ : ‖A‖ ≤ t := by simpa [zero_pow (by omega : d ≠ 0)] using h 1 (by simp)
  let r := t^d/(d+1).factorial
  have hr : 0 ≤ r := by positivity
  have hb := factorial_budget (d+1) (by omega) t ht.le
  have heq : 2*t^(d+1)/(d+1).factorial = 2*t*r := by rw [pow_succ]; dsimp [r]; ring
  rw [heq] at hb
  have hY : ‖((1-r:ℝ):ℂ)*A + (r:ℂ)*(A+((-1-1)/t)^d*B)‖ ≤ Real.exp (t-1) := by
    have hn := norm_add_le (((1-r:ℝ):ℂ)*A) ((r:ℂ)*(A+((-1-1)/t)^d*B))
    rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
      Real.norm_eq_abs,abs_of_nonneg hr] at hn
    have h1 := mul_le_mul_of_nonneg_left h₀ (abs_nonneg (1-r))
    have h2 := mul_le_mul_of_nonneg_left (h (-1) (by simp)) hr
    rcases abs_cases (1-r) with ⟨h3, _⟩ | ⟨h3, _⟩ <;> rw [h3] at hn h1 <;>
      linarith [Real.add_one_le_exp (t-1)]
  have e : ((-1-1)/(t:ℂ))^d * (t:ℂ)^d = (-2)^d := by
    rw [← mul_pow, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 ht.ne')]
    norm_num
  have id : -2 * A + (-2:ℂ)^(d+1)/((d+1).factorial:ℂ) * B =
      -2 * (((1-r:ℝ):ℂ)*A + (r:ℂ)*(A+((-1-1)/t)^d*B)) := by
    simp only [r]
    push_cast
    linear_combination (2 * B / ((d+1).factorial:ℂ)) * e
  rw [id, norm_mul, norm_neg, Complex.norm_ofNat, div_eq_mul_inv (2:ℝ), ← Real.exp_neg,
    show (-1:ℝ) = -t+(t-1) by ring, Real.exp_add]
  linarith [mul_le_mul_of_nonneg_left hY (Real.exp_pos (-t)).le]

end KrzyzTransfer

theorem OMA.solution : OMA.R_mo_297054_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro n m hn _ w u hw hu t q Q hmass d hd hdn hs
  have ht : 0<t := by
    have hnn : 0 ≤ t := sum_nonneg (fun i _ => hw i)
    by_contra! hh
    rw [le_antisymm hh hnn,zero_mul] at hmass
    exact (Real.exp_pos _).not_gt hmass
  obtain ⟨d,rfl⟩ : ∃ k, d = k+1 := ⟨d-1, by omega⟩
  have two (N : ℕ) (hN : d < N) (g : ℕ → ℂ) :
      ∑ k ∈ range N, g k * coeff n (KrzyzTransfer.moments q^(k+1)) = _ :=
    sum_eq_add_of_mem 0 d (mem_range.2 (by omega)) (mem_range.2 hN) (by omega) fun k _ hk => by
      by_contra h
      obtain ⟨l, hl, hk', hm⟩ := KrzyzTransfer.power_witness q _ n (right_ne_zero_of_mul h)
      have := hs l hl hm
      omega
  have circle (z : ℂ) (hz : ‖z‖=1) :=
    KrzyzTransfer.circle_bound (n := n) w u t q hw hu ht rfl (fun _ => rfl) (by omega) z hz
  simp only [KrzyzTransfer.evaluated, two n (by omega), pow_zero, one_mul] at circle
  rw [show Q = KrzyzTransfer.moments q from rfl, map_sum, sum_range_succ']
  simp only [coeff_C_mul, two (d+1) (by omega)]
  have hn0 : n ≠ 0 := by omega
  simpa [coeff_one, hn0] using KrzyzTransfer.two_samples d (by omega) t ht _ _ circle

end
