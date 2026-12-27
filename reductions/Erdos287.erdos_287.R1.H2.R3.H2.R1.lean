import OMAReductions.R_Erdos287_erdos_287_R1_H2_R3
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.NormNum
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.IntervalCases
-- Reduction Erdos287.erdos_287.R1.H2.R3.H2.R1 of step Erdos287.erdos_287.R1.H2.R3.H2
-- Credit: @sloan111
-- Parent split by @marcusbuffett, followed by our reduction in receipt 130411.
-- Following Xuyang Peng's prime exclusion, reduce all subset and harmonic
-- conditions to two finite tasks involving just integers and primality.
-- The small prefix uses pairs p and 2p-1. The larger part asks for one
-- bounded cofactor certificate per dyadic interval.
-- Data and multi-file kernel checks are available at
-- https://github.com/sloan111/open-math-agents/tree/erdos287-adjacent-multiples/research/erdos287/day24

namespace OMA.R_Erdos287_erdos_287_R1_H2_R3_H2_R1
open Finset

/-- The prefix after the four initial windows checked below. -/
def H1 : Prop :=
  ∀ B : ℕ, 655 ≤ B → B < 2^2202 →
    ∃ p : ℕ, 300 < p ∧ Nat.Prime p ∧ Nat.Prime (2*p-1) ∧
      2*p ≤ B ∧ 10*B ≤ 27*(2*p-1)

/-- A single pair of prime multiples can certify the entire dyadic interval. -/
def H2 : Prop :=
  ∀ i : ℕ, 2202 ≤ i → i ≤ 13475 →
    ∃ x p q K D : ℕ, 1 ≤ x ∧ x+1 ≤ 2^i ∧ 10*(2^(i+1)-1) ≤ 27*x ∧
      Nat.Prime p ∧ Nat.Prime q ∧ p ∣ x ∧ q ∣ x+1 ∧
      0 < D ∧ (∀ j, 1 ≤ j → j ≤ K → j ∣ D) ∧
      2^(i+1) ≤ p*(K+1) ∧ 2^(i+1) ≤ q*(K+1) ∧ K*D < p ∧ K*D < q

theorem avoid_prod (p : ℕ) (hp : Nat.Prime p) (F : Finset ℕ)
    (he : ∀ i ∈ F, ¬ p ∣ i) : ¬ p ∣ ∏ i ∈ F, i := by
  induction F using Finset.induction_on with
  | empty => simpa using hp.not_dvd_one
  | @insert x t hx ih =>
    rw [Finset.prod_insert hx]
    intro h
    exact (hp.dvd_mul.mp h).elim (he x (by simp))
      (ih fun i hi => he i (mem_insert_of_mem hi))

theorem impossible {B y p D K : ℕ} (hp : Nat.Prime p) (py : p ∣ y)
    (hm : ∀ j, 1 ≤ j → j ≤ K → j ∣ D) (dp : 0 < D)
    (bound : B < p*(K+1)) (small : K*D < p) : 
    ∃ p D : ℕ, Nat.Prime p ∧ p ∣ y ∧ p ∣ D ∧
    (∀ n ∈ Finset.Icc 2 B, n ∣ D) ∧
    (∀ n ∈ Finset.Icc 2 B, ¬ p ∣ n → p ∣ D / n) ∧
    ∀ W : Finset ℕ, W ⊆ Finset.Icc 2 B → (∀ n ∈ W, p ∣ n) →
      y ∈ W → ¬ p ∣ (∑ n ∈ W, D / n) := by
  classical
  let F := (Icc 2 B).filter (fun n => ¬ p ∣ n)
  let R := ∏ i ∈ F, i
  have unit : ¬ p ∣ R := avoid_prod p hp F (fun i hi => (mem_filter.mp hi).2)
  have row (n : ℕ) (hn : n ∈ Icc 2 B) (hd : p ∣ n) :
      1 ≤ n/p ∧ n/p ≤ K ∧ (n/p) ∣ D ∧ n * (D / (n/p)) = p * D := by
    have he := Nat.mul_div_cancel' hd
    have h0 := (mem_Icc.mp hn).1
    have h1 : 1 ≤ n/p := Nat.div_pos (Nat.le_of_dvd (by omega) hd) hp.pos
    have h2 : n/p ≤ K := by
      by_contra hf
      have := Nat.mul_le_mul_left p (show K+1 ≤ n/p by omega)
      rw [he] at this
      exact (not_le.mpr bound) (this.trans (mem_Icc.mp hn).2)
    have hh := hm _ h1 h2
    refine ⟨h1,h2,hh,?_⟩
    calc
      _ = (p * (n/p)) * (D / (n/p)) := by rw [Nat.mul_div_cancel' hd]
      _ = _ := by rw [mul_assoc, Nat.mul_div_cancel' hh]
  refine ⟨p,p*D*R,hp,py, dvd_mul_of_dvd_left (dvd_mul_right _ _) _,?_,?_,?_⟩
  · intro n hn
    by_cases hd : p ∣ n
    · exact dvd_mul_of_dvd_left ⟨_,(row n hn hd).2.2.2.symm⟩ _
    · exact dvd_mul_of_dvd_right (dvd_prod_of_mem (fun i => i) (mem_filter.mpr ⟨hn,hd⟩ : n ∈ F)) _
  · intro n hn hd
    have hn0 : 0 < n := by have := (mem_Icc.mp hn).1; omega
    have nr : n ∣ R := dvd_prod_of_mem (fun i => i) (mem_filter.mpr ⟨hn,hd⟩ : n ∈ F)
    rw [Nat.mul_div_assoc _ nr]
    exact dvd_mul_of_dvd_left (dvd_mul_right p D) _
  · intro W hw hall hy hf
    have eqn (n : ℕ) (hn : n ∈ W) : p * D * R / n = D / (n/p) * R := by
      have hn0 : 0 < n := by have := (mem_Icc.mp (hw hn)).1; omega
      rw [← (row n (hw hn) (hall n hn)).2.2.2, mul_assoc, Nat.mul_div_cancel_left _ hn0]
    rw [sum_congr (rfl : W = W) eqn, ← sum_mul] at hf
    have hsum := (hp.dvd_mul.mp hf).resolve_right unit
    have cnt : W.card ≤ K := by
      have sub : W.image (fun n => n/p) ⊆ Icc 1 K := by
        intro i hi
        obtain ⟨n,hn,rfl⟩ := mem_image.mp hi
        have a := row n (hw hn) (hall n hn)
        exact mem_Icc.mpr ⟨a.1,a.2.1⟩
      have inj : Set.InjOn (fun n => n/p) (W : Set ℕ) := by
        intro a ha b hb eq
        have := congrArg (fun t => p*t) eq
        change p*(a/p) = p*(b/p) at this
        rwa [Nat.mul_div_cancel' (hall a ha), Nat.mul_div_cancel' (hall b hb)] at this
      have := card_le_card sub
      rw [card_image_of_injOn inj, Nat.card_Icc] at this
      omega
    have pos : 0 < ∑ n ∈ W, D / (n/p) := by
      apply sum_pos _ ⟨y,hy⟩
      intro n hn
      have h := row n (hw hn) (hall n hn)
      exact Nat.div_pos (Nat.le_of_dvd dp h.2.2.1) h.1
    have upper : (∑ n ∈ W, D / (n/p)) ≤ K * D := by
      calc
        _ ≤ ∑ _n ∈ W, D := sum_le_sum (fun _ _ => Nat.div_le_self _ _)
        _ = W.card * D := by simp
        _ ≤ _ := Nat.mul_le_mul_right D cnt
    exact not_le.mpr small ((Nat.le_of_dvd pos hsum).trans upper)

lemma harm (x b : ℕ) (hx : 1 ≤ x) (hxb : x ≤ b) :
    (∑ n ∈ Ioc x b, 1 / (n : ℝ)) ≤ Real.log b - Real.log x := by
  induction b, hxb using Nat.le_induction with
  | base => simp
  | succ b h ih =>
    have hb : 0 < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
    have hp : 0 < (b : ℝ)+1 := by positivity
    have hq := Real.log_le_sub_one_of_pos (div_pos hb hp)
    rw [Real.log_div hb.ne' hp.ne'] at hq
    have id : (b : ℝ)/(b+1) - 1 = - (1/(b+1 : ℝ)) := by field_simp; ring
    rw [id] at hq
    rw [show Ioc x (b+1) = insert (b+1) (Ioc x b) by
      ext i; simp only [mem_insert, mem_Ioc]; omega, sum_insert (by simp),Nat.cast_add_one]
    linarith

lemma window {B x p q K D : ℕ} (hx : 1 ≤ x) (xl : x+1 ≤ B)
    (xp : 10*B ≤ 27*x) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (px : p ∣ x) (qx : q ∣ x+1)
    (dp : 0 < D) (dk : ∀ j, 1 ≤ j → j ≤ K → j ∣ D)
    (kp : B < p*(K+1)) (kq : B < q*(K+1)) (sp : K*D < p) (sq : K*D < q) :
    ∃ x : ℕ, x+1 ≤ B ∧ (∑ n ∈ Ioc x B, 1 / (n : ℝ)) < 1 ∧
      ∀ y : ℕ, (y=x ∨ y=x+1) →
        ∃ p D : ℕ, Nat.Prime p ∧ p ∣ y ∧ p ∣ D ∧
        (∀ n ∈ Finset.Icc 2 B, n ∣ D) ∧
        (∀ n ∈ Finset.Icc 2 B, ¬ p ∣ n → p ∣ D / n) ∧
        ∀ W : Finset ℕ, W ⊆ Finset.Icc 2 B → (∀ n ∈ W, p ∣ n) →
          y ∈ W → ¬ p ∣ (∑ n ∈ W, D / n) := by
  refine ⟨x,xl,?_,?_⟩
  · have hx' : 0 < (x:ℝ) := by exact_mod_cast (show 0 < x by omega)
    have hb : 0 < (B:ℝ) := by exact_mod_cast (show 0 < B by omega)
    have ht : 10*(B:ℝ) ≤ 27*x := by exact_mod_cast xp
    apply lt_of_le_of_lt (harm x B hx (by omega))
    rw [← Real.log_div hb.ne' hx'.ne', Real.log_lt_iff_lt_exp (div_pos hb hx')]
    apply lt_of_le_of_lt _ Real.exp_one_gt_d9
    rw [div_le_iff₀ hx']
    linarith
  · rintro y (rfl | rfl)
    · exact impossible hp px dk dp kp sp
    · exact impossible hq qx dk dp kq sq

lemma smallD : ∀ j : ℕ, 1 ≤ j → j ≤ 5 → j ∣ 60 := by
  intro j hj hk
  interval_cases j <;> decide

theorem main : H1 → H2 → OMA.R_Erdos287_erdos_287_R1_H2_R3.H2 := by
  intro short big B lo hi
  by_cases h75 : B ≤ 75
  · exact window (x := 37) (p := 37) (q := 19) (K := 3) (D := 6)
      (by decide) (by omega) (by omega) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
      (by decide) (by intro j hj hk; interval_cases j <;> decide) (by omega) (by omega)
      (by decide) (by decide)
  by_cases h147 : B ≤ 147
  · exact window (x := 73) (p := 73) (q := 37) (K := 3) (D := 6)
      (by decide) (by omega) (by omega) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
      (by decide) (by intro j hj hk; interval_cases j <;> decide) (by omega) (by omega)
      (by decide) (by decide)
  by_cases h264 : B ≤ 264
  · exact window (x := 106) (p := 53) (q := 107) (K := 4) (D := 12)
      (by decide) (by omega) (by omega) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
      (by decide) (by intro j hj hk; interval_cases j <;> decide) (by omega) (by omega)
      (by decide) (by decide)
  by_cases h654 : B ≤ 654
  · exact window (x := 262) (p := 131) (q := 263) (K := 4) (D := 12)
      (by decide) (by omega) (by omega) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
      (by decide) (by intro j hj hk; interval_cases j <;> decide) (by omega) (by omega)
      (by decide) (by decide)
  by_cases cut : B < 2^2202
  · obtain ⟨p,hp,pp,qp,hb,ha⟩ := short B (by omega) cut
    exact window (x := 2*p-1) (p := 2*p-1) (q := p) (K := 5) (D := 60)
      (by omega) (by omega) ha qp pp (dvd_refl _)
      (by rw [Nat.sub_add_cancel (by omega)]; exact dvd_mul_left p 2)
      (by decide) smallD (by omega) (by omega) (by omega) (by omega)
  let i := Nat.log 2 B
  have bot : 2^i ≤ B := Nat.pow_log_le_self _ (by omega)
  have top : B < 2^(i+1) := Nat.lt_pow_succ_log_self (by decide) B
  have il : 2202 ≤ i := Nat.le_log_of_pow_le (b := 2) (by decide) (Nat.le_of_not_gt cut)
  have iu : i ≤ 13475 := by
    by_contra too
    have he : 2^13475 * 2 ≤ B := by
      rw [← pow_succ]
      exact le_trans (Nat.pow_le_pow_right (by decide) (by omega : 13475+1 ≤ i)) bot
    have hpos : 0 < (2:ℕ)^13475 := by positivity
    omega
  obtain ⟨x,p,q,K,D,hx,xl,xp,pp,qp,px,qx,dp,dk,kp,kq,sp,sq⟩ := big i il iu
  exact window hx (xl.trans bot) (by omega) pp qp px qx dp dk
    (top.trans_le kp) (top.trans_le kq) sp sq

end OMA.R_Erdos287_erdos_287_R1_H2_R3_H2_R1
