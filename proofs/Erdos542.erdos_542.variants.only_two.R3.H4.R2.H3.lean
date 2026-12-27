import OMAReductions.R_Erdos542_erdos_542_variants_only_two_R3_H4_R2
import Mathlib

/-!
# Mod-420 divisor cover and uniform discrepancy certificate for Erdős #542 (`R3.H4.R2.H3`)

The digit packing, Abel argument, and interval checks adapt the `R3.H1` engine credited to `@longvvy`.
The 420-period cover comes from `d420b400k400m4r0.018v0g1fix.tbl`.
The backward summation idea was motivated by He and Yang (`10.5281/zenodo.25392123`).
-/
open Finset Real
namespace Tail420
private def total (w : ℕ → ℕ) : ℕ → ℕ :=
  Nat.rec 0 fun k z => z + w (k + 1)

private lemma total_eq (w : ℕ → ℕ) (k : ℕ) :
    total w k = ∑ i ∈ Ioc 0 k, w i := by
  induction k with
  | zero => rfl
  | succ k ih => change total w k + w (k+1) = _; rw [ih, sum_Ioc_succ_top (Nat.zero_le _)]

private lemma abel (F G : ℕ → ℝ) (L t : ℕ) (ht : L ≤ t) (c : ℝ)
    (step : ∀ i, (F (i+1) - F i) * ((i:ℝ)+1) = G (i+1) - G i)
    (bound : ∀ j, L ≤ j → j ≤ t → G j - G L ≤ c * ((L:ℝ)+1)) :
    F t - F L ≤ c := by
  suffices ∀ n, L ≤ n → n ≤ t →
      (F n - F L - c) * ((n:ℝ)+1) ≤ G n - G L - c * ((L:ℝ)+1) by
    have H := this t ht le_rfl
    have H' := bound t ht le_rfl
    by_contra! he
    have := mul_pos (sub_pos.mpr he) (by positivity : (0:ℝ) < t+1)
    linarith
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => intro; simp
  | succ n hn ih =>
    intro he
    have h := ih (by omega)
    have h₁ : (F (n+1) - F L - c) * ((n:ℝ)+1) ≤ G (n+1) - G L - c * ((L:ℝ)+1) := by
      linarith [step n]
    have h₂ : F (n+1) - F L - c ≤ 0 := by
      by_contra! e
      have := mul_pos e (by positivity : (0:ℝ) < n+1)
      linarith [bound (n+1) (by omega) he]
    push_cast
    linarith

private lemma round_div (x j : ℕ) (hj : 0 < j) :
    (x/j : ℕ) ≤ (x : ℝ)/j ∧ (x : ℝ)/j ≤ (x/j : ℕ) + (1 : ℝ) := by
  rw [le_div_iff₀ (by positivity : (0:ℝ) < j), div_le_iff₀ (by positivity : (0:ℝ) < j),
    mul_comm, mul_comm _ (j:ℝ)]
  exact ⟨by exact_mod_cast Nat.mul_div_le x j,
    by exact_mod_cast (Nat.lt_mul_div_succ x hj).le⟩

private noncomputable def har (x : ℕ) := ∑ j ∈ Ioc 0 x, (1:ℝ)/j

private lemma har_succ (x : ℕ) : har (x+1) = har x + 1/((x:ℝ)+1) := by
  rw [har, sum_Ioc_succ_top (Nat.zero_le _), har, Nat.cast_add_one]

private lemma har_le {n x : ℕ} (hn : 0 < n) (hx : n ≤ x) :
    har x - har n ≤ log x - log n := by
  induction x, hx using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have kp : (0:ℝ) < k := by exact_mod_cast hn.trans_le hk
    have h := log_le_sub_one_of_pos (show 0 < (k:ℝ)/(k+1) by positivity)
    rw [log_div kp.ne' (by positivity)] at h
    rw [har_succ, Nat.cast_add_one]
    linarith [show (k:ℝ)/(k+1)-1 = -(1/((k:ℝ)+1)) by field_simp; ring]

private lemma har_ge {n x : ℕ} (hx : n ≤ x) :
    log ((x:ℝ)+1) - log ((n:ℝ)+1) ≤ har x - har n := by
  induction x, hx using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have h := log_le_sub_one_of_pos (show 0 < ((k:ℝ)+1+1)/(k+1) by positivity)
    rw [log_div (by positivity) (by positivity)] at h
    rw [har_succ, Nat.cast_add_one]
    linarith [show ((k:ℝ)+1+1)/(k+1)-1 = 1/((k:ℝ)+1) by field_simp; ring]

private lemma har_err {x q : ℕ} (hx : 0 < x) (hq : 0 < q) :
    |har x - har (x/q) - log q| ≤ (q:ℝ)/x := by
  let n := x/q
  have hq' : (0:ℝ) < q := by positivity
  have hx' : (0:ℝ) < x := by positivity
  have hn : (x:ℝ)/q ≤ (n:ℝ)+1 := (round_div x q hq).2
  have mn : (n:ℝ) ≤ (x:ℝ)/q := (round_div x q hq).1
  have h₁ := log_le_sub_one_of_pos (show 0 < ((n:ℝ)+1)/((x:ℝ)/q) by positivity)
  rw [log_div (by positivity) (by positivity), log_div hx'.ne' hq'.ne'] at h₁
  have h₂ : ((n:ℝ)+1)/((x:ℝ)/q)-1 ≤ (q:ℝ)/x := by
    calc
      _ ≤ ((x:ℝ)/q+1)/((x:ℝ)/q)-1 := by gcongr
      _ = _ := by field_simp; ring
  have h₃ := log_le_log (by positivity) hn
  rw [log_div hx'.ne' hq'.ne'] at h₃
  rw [abs_le]
  constructor
  · have h₄ := log_le_log hx' (show (x:ℝ) ≤ x+1 by linarith)
    linarith [har_ge (Nat.div_le_self x q)]
  have h₄ : 1/((n:ℝ)+1) ≤ (q:ℝ)/x := by
    rw [div_le_div_iff₀ (by positivity) hx', one_mul, mul_comm]
    exact (div_le_iff₀ hq').mp hn
  by_cases e : n+1 ≤ x
  · have he := har_le (Nat.succ_pos n) e
    rw [har_succ, Nat.cast_add_one] at he
    change har x - har n - _ ≤ _
    linarith
  have he : x/q = x := by have := Nat.div_le_self x q; unfold n at e; omega
  rw [he, sub_self]
  have : 0 ≤ log q := log_nonneg (by exact_mod_cast hq)
  linarith [show 0 ≤ (q:ℝ)/x by positivity]

-- A period of the weights has length 420 / d. All masses are in units of S.
private def S : ℕ := 1099511627776
private def limitQ : ℕ := 401
private def per (d : ℕ) : ℕ := 420/d
private def digit (y q : ℕ) := if q < 2 ∨ limitQ ≤ q then 0 else
  (y >>> (42*q)) % 4398046511104

variable (row : ℕ → ℕ)
private def cell (d j : ℕ) := row (Nat.gcd (d*j) 420)
private def w (d q j : ℕ) := digit (cell row d j) q
private def mu (d q : ℕ) := total (w row d q) (per d)
private def jump (d q j : ℕ) : ℤ := (w row d q j : ℤ) - w row d (q-1) j
private def mean (d q : ℕ) : ℤ := (mu row d q : ℤ) - mu row d (q-1)
private def residual (d q n : ℕ) : ℤ :=
  (per d : ℤ) * ((total (w row d q) n : ℤ) - total (w row d (q-1)) n) -
    n * mean row d q

private lemma res_step (d q n : ℕ) :
    residual row d q (n+1) - residual row d q n =
    (per d : ℤ) * jump row d q (n+1) - mean row d q := by
  simp only [residual, total_eq, sum_Ioc_succ_top (Nat.zero_le _), jump]
  push_cast
  ring

private lemma res_period {d : ℕ} (hd : d ∣ 420) (q n : ℕ) :
    residual row d q (n+per d) = residual row d q n := by
  induction n with
  | zero => simp [residual, total, mean, mu]
  | succ n ih =>
    have h : cell row d (n+per d+1) = cell row d (n+1) := by
      rw [cell, cell, show n+per d+1=n+1+per d by omega, Nat.mul_add,
        per, Nat.mul_div_cancel' hd, Nat.gcd_add_self_left]
    have e := res_step row d q (n+per d)
    simp only [jump, w, h, ih] at e
    rw [show n+1+per d=n+per d+1 by omega]
    have z := res_step row d q n
    simp only [jump, w] at z
    omega

private def sweep (f : ℕ → ℤ) : ℕ → ℤ × ℤ × ℤ :=
  Nat.rec (0,0,0) fun i st =>
    let a := st.1 + f (i+1)
    (a,min a st.2.1,max a st.2.2)

private def slowRuns (d q n : ℕ) := sweep
  (fun j => (per d : ℤ) * jump row d q j - mean row d q) n
private def slowOsc (d q : ℕ) :=
  let st := slowRuns row d q (per d)
  (st.2.2 - st.2.1).toNat

private lemma res_slowRuns (d q n : ℕ) :
    (slowRuns row d q n).1 = residual row d q n ∧
    ∀ i ≤ n, (slowRuns row d q n).2.1 ≤ residual row d q i ∧
      residual row d q i ≤ (slowRuns row d q n).2.2 := by
  induction n with
  | zero => simp [slowRuns, sweep, residual, total]
  | succ n ih =>
    let st := slowRuns row d q n
    have e : slowRuns row d q (n+1) =
        (residual row d q (n+1), min (residual row d q (n+1)) st.2.1,
          max (residual row d q (n+1)) st.2.2) := by
      have a : st.1 + ((per d : ℤ) * jump row d q (n+1) - mean row d q) =
          residual row d q (n+1) := by rw [ih.1, ← res_step]; ring
      rw [← a]; rfl
    rw [e]
    refine ⟨rfl, fun i hi => ?_⟩
    rcases eq_or_lt_of_le hi with rfl|h
    · exact ⟨min_le_left _ _, le_max_left _ _⟩
    obtain ⟨h₁,h₂⟩ := ih.2 i (by omega)
    exact ⟨(min_le_right _ _).trans h₁,h₂.trans (le_max_right _ _)⟩

private lemma res_slow {d : ℕ} (hd : d ∣ 420) (q x y : ℕ) :
    (residual row d q x : ℝ) - residual row d q y ≤ slowOsc row d q := by
  have h (n : ℕ) : (slowRuns row d q (per d)).2.1 ≤ residual row d q n ∧
      residual row d q n ≤ (slowRuns row d q (per d)).2.2 := by
    have hp : 0 < per d := Nat.div_pos (Nat.le_of_dvd (by decide) hd)
      (Nat.pos_of_dvd_of_pos hd (by decide))
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n ≤ per d
      · exact (res_slowRuns row d q _).2 n hn
      have he := res_period row hd q (n-per d)
      rw [Nat.sub_add_cancel (by omega)] at he
      rw [he]
      exact ih _ (by omega)
  have he : residual row d q x - residual row d q y ≤ (slowOsc row d q : ℤ) := by
    have := h x
    have := h y
    unfold slowOsc
    dsimp only
    omega
  exact_mod_cast he


private def bias : ℕ := 1180591620717411303424
private def runs (d q : ℕ) : ℕ → ℕ × ℕ × ℕ × Bool :=
  Nat.rec (motive := fun _ => ℕ × ℕ × ℕ × Bool) (bias,bias,bias,true)
    fun i st =>
      let a := Nat.add (Nat.add st.1 (Nat.mul (per d) (w row d q (Nat.succ i)))) (mu row d (q-1))
      let b := Nat.add (Nat.mul (per d) (w row d (q-1) (Nat.succ i))) (mu row d q)
      let v := Nat.sub a b
      (v, if Nat.ble v st.2.1 then v else st.2.1,
          if Nat.ble st.2.2.1 v then v else st.2.2.1, st.2.2.2 && Nat.ble b a)
private def osc (d q : ℕ) :=
  let st := runs row d q (per d)
  if st.2.2.2 then st.2.2.1 - st.2.1 else slowOsc row d q

private lemma fast_runs (d q n : ℕ) (h : (runs row d q n).2.2.2 = true) :
    (↑(runs row d q n).1 : ℤ) = bias + residual row d q n ∧
    ∀ i ≤ n, ((runs row d q n).2.1 : ℤ) ≤ bias + residual row d q i ∧
      (bias:ℤ) + residual row d q i ≤ (runs row d q n).2.2.1 := by
  induction n with
  | zero => simp [runs,residual,total]
  | succ n ih =>
    let st := runs row d q n
    let a := st.1 + per d * w row d q (n+1) + mu row d (q-1)
    let b := per d * w row d (q-1) (n+1) + mu row d q
    let z := a-b
    have he : runs row d q (n+1) =
        (z,if Nat.ble z st.2.1 then z else st.2.1,
        if Nat.ble st.2.2.1 z then z else st.2.2.1,st.2.2.2 && Nat.ble b a) := by
      simp only [runs, z, a, b, st]; rfl
    rw [he] at h ⊢
    simp only [Bool.and_eq_true,Nat.ble_eq] at h ⊢
    obtain ⟨h₀,h₁⟩ := ih h.1
    have eq : (z:ℤ) = bias + residual row d q (n+1) := by
      rw [show z=a-b by rfl, Nat.cast_sub h.2]
      have e := res_step row d q n
      unfold jump mean at e
      unfold a b st
      push_cast
      rw [h₀]
      linarith
    refine ⟨eq,fun i hi => ?_⟩
    rcases eq_or_lt_of_le hi with rfl|h'
    · split <;> split <;> omega
    have hh := h₁ i (Nat.lt_succ_iff.mp h')
    unfold st
    split <;> split <;> omega

private lemma res_bound {d : ℕ} (hd : d ∣ 420) (q x y : ℕ) :
    (residual row d q x : ℝ) - residual row d q y ≤ osc row d q := by
  unfold osc
  dsimp only
  split
  · rename_i ok
    have h (n : ℕ) : ((runs row d q (per d)).2.1 : ℤ) ≤ bias + residual row d q n ∧
        (bias:ℤ) + residual row d q n ≤ (runs row d q (per d)).2.2.1 := by
      have hp : 0 < per d := Nat.div_pos (Nat.le_of_dvd (by decide) hd)
        (Nat.pos_of_dvd_of_pos hd (by decide))
      induction n using Nat.strong_induction_on with
      | h n ih =>
        by_cases hn : n ≤ per d
        · exact (fast_runs row d q _ ok).2 n hn
        have he := res_period row hd q (n-per d)
        rw [Nat.sub_add_cancel (by omega)] at he
        rw [he]
        exact ih _ (by omega)
    have he : residual row d q x - residual row d q y ≤
        ((↑((runs row d q (per d)).2.2.1 - (runs row d q (per d)).2.1) : ℤ)) := by
      have := h x
      have := h y
      omega
    exact_mod_cast he
  exact res_slow row hd q x y
private noncomputable def mass (d q n : ℕ) : ℝ :=
  ∑ j ∈ Ioc 0 n, (w row d q j : ℝ)/j
private noncomputable def piece (d q n : ℕ) : ℝ :=
  mass row d q n - mass row d (q-1) n
private noncomputable def centered (d q n : ℕ) : ℝ :=
  (per d:ℝ) * piece row d q n - mean row d q * har n

private lemma center_step (d q n : ℕ) :
    (centered row d q (n+1) - centered row d q n) * ((n:ℝ)+1) =
      (residual row d q (n+1) : ℝ) - residual row d q n := by
  rw [← Int.cast_sub, res_step]
  simp only [centered, piece, mass, har_succ, sum_Ioc_succ_top (Nat.zero_le _), jump]
  push_cast
  field_simp
  ring

private lemma center_bound {d : ℕ} (hd : d ∣ 420) (q x : ℕ) :
    |centered row d q x - centered row d q (x/q)| ≤
      (osc row d q : ℝ) / ((x/q : ℕ)+1 : ℝ) := by
  let c := (osc row d q : ℝ) / ((x/q : ℕ)+1 : ℝ)
  have hc : c * ((x/q : ℕ)+1 : ℝ) = osc row d q := div_mul_cancel₀ _ (by positivity)
  rw [abs_le]
  constructor
  · have e := abel (fun n => -centered row d q n) (fun n => -(residual row d q n : ℝ))
      (x/q) x (Nat.div_le_self _ _) c
      (by intro i; linarith [center_step row d q i])
      (by intro j _ _; rw [hc]; linarith [res_bound row hd q (x/q) j])
    change -c ≤ _
    linarith
  exact abel _ (fun n => (residual row d q n : ℝ)) _ _ (Nat.div_le_self _ _) c
    (center_step row d q) (by intro j _ _; rw [hc]; exact res_bound row hd _ _ _)

private def err (d q : ℕ) := (osc row d q + (mean row d q).natAbs) * q
private def budget (d : ℕ) := total (err row d) limitQ

private lemma piece_bound {d q x : ℕ} (hd : d ∣ 420) (hq : 0 < q) (hx : 0 < x) :
    |(per d:ℝ) * (piece row d q (x/q) - piece row d q x) +
      (mean row d q : ℝ) * log q| ≤ (err row d q : ℝ) / x := by
  have t : (osc row d q : ℝ) / ((x/q : ℕ)+1 : ℝ) ≤ (osc row d q:ℝ) * (q/x : ℝ) := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), mul_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (Nat.lt_mul_div_succ x hq).le) (by positivity)
  have v := (center_bound row hd q x).trans t
  rw [abs_sub_comm] at v
  have e := mul_le_mul_of_nonneg_left (har_err hx hq) (abs_nonneg (mean row d q : ℝ))
  rw [← abs_mul] at e
  rw [show (per d:ℝ) * (piece row d q (x/q) - piece row d q x) +
      (mean row d q : ℝ) * log q =
    (centered row d q (x/q) - centered row d q x) -
     (mean row d q : ℝ) * (har x - har (x/q) - log q) by unfold centered; ring]
  refine (abs_sub _ _).trans ((add_le_add v e).trans ?_)
  rw [err, Nat.cast_mul, Nat.cast_add, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast, ← add_mul, ← mul_div_assoc]
  
private noncomputable def pot (d x : ℕ) := ∑ q ∈ Ioc 0 limitQ, piece row d q (x/q)
private noncomputable def level (d : ℕ) :=
  ∑ q ∈ Ioc 0 (limitQ-1), (mu row d q : ℝ) * log (1+1/(q:ℝ))

private lemma tel (f : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Ioc 0 n, (f i - f (i-1)) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le _), ih, Nat.add_sub_cancel]
    ring

private lemma log_tel (f : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Ioc 0 (n+1), (f i - f (i-1)) * log i) =
      f (n+1) * log (n+1:ℕ) - ∑ i ∈ Ioc 0 n, f i * log (1+1/(i:ℝ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le (n+1)), ih, sum_Ioc_succ_top (Nat.zero_le n)]
    have e : log (1+1/((n+1:ℕ):ℝ)) = log (↑(n+1+1:ℕ):ℝ) - log (↑(n+1:ℕ):ℝ) := by
      rw [← log_div (by positivity) (by positivity)]
      congr 1
      push_cast
      field_simp
    rw [e, Nat.add_sub_cancel]
    ring

private lemma discrepancy {d x : ℕ} (hd : d ∣ 420) (hx : 0 < x) :
    |(per d:ℝ) * pot row d x - level row d| ≤ (budget row d:ℝ) / x := by
  have he : (∑ q ∈ Ioc 0 limitQ, piece row d q x) = 0 := by
    unfold piece
    rw [tel (fun i => mass row d i x)]
    simp [mass, w, digit]
  have hl : (∑ q ∈ Ioc 0 limitQ, (mean row d q : ℝ) * log q) = -level row d := by
    have e := log_tel (fun i => (mu row d i : ℝ)) (limitQ-1)
    rw [Nat.sub_add_cancel (show 1 ≤ limitQ by decide)] at e
    simp only [mean, Int.cast_sub, Int.cast_natCast, e]
    rw [show mu row d limitQ = 0 by simp [mu, total_eq, w, digit], Nat.cast_zero,
      zero_mul, zero_sub, level]
  have h := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s := Ioc 0 limitQ)
    fun q hq => piece_bound row hd (mem_Ioc.mp hq).1 hx)
  rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, he, sub_zero, hl, ← sub_eq_add_neg] at h
  simp only [div_eq_mul_inv, ← sum_mul] at h
  rw [← div_eq_mul_inv, ← Nat.cast_sum,
     ← total_eq] at h
  exact h

private lemma pot_eq (d t : ℕ) :
    pot row d t = ∑ j ∈ Icc 1 (t/2), (w row d (t/j) j : ℝ) / j := by
  let f (q j : ℕ) := (w row d q j : ℝ)/j
  let diff (q j : ℕ) := f q j - f (q-1) j
  have swap (q : ℕ) (hq : q ∈ Ioc 0 limitQ) :
      piece row d q (t/q) =
        ∑ j ∈ Ioc 0 t, if q ≤ t/j then diff q j else 0 := by
    rw [piece, mass, mass, ← sum_sub_distrib, ← sum_filter]
    apply sum_congr _ (fun _ _ => rfl)
    ext j
    simp only [mem_filter, mem_Ioc]
    have hp := (mem_Ioc.mp hq).1
    by_cases hj : 0 < j
    · rw [Nat.le_div_iff_mul_le hp, Nat.le_div_iff_mul_le hj, Nat.mul_comm q]
      exact ⟨fun z => ⟨⟨hj,(Nat.le_mul_of_pos_right j hp).trans z.2⟩,z.2⟩,
        fun z => ⟨hj,z.2⟩⟩
    · simp [hj]
  rw [pot, sum_congr rfl swap, sum_comm]
  have ev (j : ℕ) :
      (∑ q ∈ Ioc 0 limitQ, if q ≤ t/j then diff q j else 0) = f (t/j) j := by
    rw [← sum_filter, show (Ioc 0 limitQ).filter (fun q => q ≤ t/j) = Ioc 0 (min limitQ (t/j)) by
      ext i; simp only [mem_filter, mem_Ioc, le_min_iff]; tauto]
    unfold diff
    rw [tel (fun i => f i j)]
    rcases le_total limitQ (t/j) with he|he
    · simp [f, w, digit, he]
    simp [min_eq_right he, f, w, digit]
  simp_rw [ev]
  rw [show Icc 1 (t/2) = Ioc 0 (t/2) by ext i; simp; omega]
  symm
  apply sum_subset (Ioc_subset_Ioc le_rfl (Nat.div_le_self _ _))
  intro j hj hn
  obtain ⟨hp,_⟩ := mem_Ioc.mp hj
  have hlt : t/j < 2 := by
    rw [Nat.div_lt_iff_lt_mul hp, Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mp
      (lt_of_not_ge fun he => hn (mem_Ioc.mpr ⟨hp,he⟩))
  change (w row d (t/j) j : ℝ)/j = _
  simp [w, digit, hlt]

private def T : ℕ := 36028797018963968
private def logTerm (q i : ℕ) := 2*T / ((2*i+1) * (2*q+1)^(2*i+1))
private def logLo (q : ℕ) := Nat.rec (motive := fun _ => ℕ) 0
  (fun i a => a + logTerm q i) 20

private lemma log_sum (q : ℕ) : logLo q = ∑ i ∈ range 20, logTerm q i := by
  unfold logLo
  generalize 20 = n
  induction n with
  | zero => simp
  | succ i ih => rw [sum_range_succ, ← ih]

private lemma log_bounds {q : ℕ} (hq : 0 < q) :
    (logLo q:ℝ) ≤ T * log (1+1/(q:ℝ)) ∧ T * log (1+1/(q:ℝ)) ≤ (logLo q:ℝ)+21 := by
  let u := 1/(2*(q:ℝ)+1)
  let f := fun i : ℕ => u ^ (2*i+1) / (2*(i:ℝ)+1)
  have ht : (0:ℝ) < T := by unfold T; norm_num
  have hu : 0 ≤ u := by unfold u; positivity
  have h3 : u ≤ 1/3 := by
    unfold u
    have : (1:ℝ) ≤ q := by exact_mod_cast hq
    gcongr
    linarith
  have h1 : u < 1 := by linarith
  have he : (1+u)/(1-u) = 1+1/(q:ℝ) := by
    have : (0:ℝ) < q := by positivity
    unfold u
    field_simp
    ring
  have ha := Real.sum_range_le_log_div hu h1 20
  have hb := Real.log_div_le_sum_range_add hu h1 20
  rw [he] at ha hb
  have hc : 2*(T:ℝ) * (u ^ (2*20+1) / (1-u^2)) ≤ 1 := by
    have h2 : u^2 ≤ (1/3:ℝ)^2 := by gcongr
    have hp : u^41 ≤ (1/3:ℝ)^41 := by gcongr
    rw [← mul_div_assoc, div_le_iff₀ (by linarith : (0:ℝ) < 1-u^2)]
    unfold T
    norm_num at h2 hp ⊢
    linarith
  have e (i : ℕ) : (logTerm q i : ℝ) ≤ 2*T*f i ∧ 2*T*f i ≤ (logTerm q i : ℝ)+1 := by
    have h := round_div (2*T) ((2*i+1)*(2*q+1)^(2*i+1)) (by positivity)
    unfold logTerm f u
    push_cast at h ⊢
    rw [div_pow, one_pow, ← mul_div_assoc, ← mul_div_assoc, mul_one, div_div, mul_comm
      ((2*(q:ℝ)+1)^(2*i+1))]
    exact h
  have hL := sum_le_sum (s := range 20) fun i _ => (e i).1
  have hU := sum_le_sum (s := range 20) fun i _ => (e i).2
  rw [← Nat.cast_sum, ← log_sum, ← mul_sum] at hL
  rw [sum_add_distrib, ← Nat.cast_sum, ← log_sum, ← mul_sum, sum_const, card_range,
    nsmul_eq_mul] at hU
  norm_num only [Nat.cast_ofNat, mul_one] at hU
  change (∑ i ∈ range 20, f i) ≤ _ at ha
  change _ ≤ (∑ i ∈ range 20, f i) + _ at hb
  constructor
  · linarith [mul_le_mul_of_nonneg_left ha ht.le]
  · linarith [mul_le_mul_of_nonneg_left hb ht.le]

private def lower (d : ℕ) := total (fun q => mu row d q * logLo q) (limitQ-1)
private def upper (d : ℕ) := total (fun q => mu row d q * (logLo q + 21)) (limitQ-1)
private lemma level_bounds (d : ℕ) :
    (lower row d:ℝ) ≤ T * level row d ∧ T * level row d ≤ (upper row d:ℝ) := by
  simp only [level, lower, upper, total_eq, Nat.cast_sum, Nat.cast_mul, Nat.cast_add,
    Nat.cast_ofNat, mul_sum]
  constructor
  · apply sum_le_sum
    intro q hq
    rw [mul_left_comm (T:ℝ)]
    exact mul_le_mul_of_nonneg_left (log_bounds (mem_Ioc.mp hq).1).1 (by positivity)
  · apply sum_le_sum
    intro q hq
    rw [mul_left_comm (T:ℝ)]
    exact mul_le_mul_of_nonneg_left (log_bounds (mem_Ioc.mp hq).1).2 (by positivity)
private def B : ℕ := 2^72
private lemma bp : 1 < B := by decide

private def enc (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ i ∈ range n, f i * B^(n-1-i)

private lemma enc_succ (n : ℕ) (f : ℕ → ℕ) :
    enc (n+1) f = enc n f * B + f n := by
  unfold enc
  rw [sum_range_succ, sum_mul]
  simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
  congr 1
  exact sum_congr rfl fun i hi => by
    rw [mul_assoc, ← pow_succ, show n-1-i+1=n-i by have := mem_range.mp hi; omega]

private lemma enc_add (m n : ℕ) (f : ℕ → ℕ) :
    enc (m+n) f = enc m f * B^n + enc n (fun i => f (m+i)) := by
  induction n with
  | zero => simp [enc]
  | succ n ih =>
    rw [← Nat.add_assoc, enc_succ, ih, enc_succ, pow_succ]
    ring

private lemma enc_lt {n : ℕ} {f : ℕ → ℕ} (h : ∀ i < n, f i < B) :
    enc n f < B^n := by
  induction n with
  | zero => simp [enc]
  | succ n ih =>
    rw [enc_succ, pow_succ]
    have := Nat.mul_le_mul_right B (ih fun i hi => h i (by omega))
    rw [Nat.succ_mul] at this
    have := h n (by omega)
    omega

private lemma enc_eq {n : ℕ} {f g : ℕ → ℕ} (h : ∀ i < n, f i = g i) :
    enc n f = enc n g :=
  sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]

private lemma enc_zero {n : ℕ} {f : ℕ → ℕ} (h : ∀ i < n, f i = 0) :
    enc n f = 0 :=
  sum_eq_zero fun i hi => by rw [h i (mem_range.mp hi), zero_mul]

private lemma enc_sum {n : ℕ} {α : Type} (s : Finset α) (f : α → ℕ → ℕ) :
    enc n (fun i => ∑ a ∈ s, f a i) = ∑ a ∈ s, enc n (f a) := by
  simp only [enc, sum_mul]
  rw [sum_comm]

private def ramp (p : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) id
    fun i f x => let y := f x; y + (y <<< (p <<< i))

private def train (p r c i : ℕ) : ℕ := if i % p = r then c else 0

private lemma shiftB (x n : ℕ) : x <<< (72*n) = x * B^n := by
  rw [Nat.shiftLeft_eq, pow_mul]; rfl

private lemma ramp_eq {p r c : ℕ} (hr : r < p) (k : ℕ) :
    ramp (72*p) k (c <<< (72*(p-1-r))) = enc (p*2^k) (train p r c) := by
  induction k with
  | zero =>
    change c <<< _ = _
    rw [shiftB, pow_zero, mul_one, enc, sum_eq_single_of_mem r (mem_range.mpr hr)]
    · simp [train, Nat.mod_eq_of_lt hr]
    intro i hi ne
    simp [train, Nat.mod_eq_of_lt (mem_range.mp hi), ne]
  | succ k ih =>
    simp only [ramp] at ih ⊢
    rw [ih, Nat.shiftLeft_eq (72*p), Nat.mul_assoc, shiftB, pow_succ, Nat.mul_two, Nat.mul_add,
      enc_add, Nat.add_comm]
    congr 1
    apply enc_eq
    intro i _
    simp [train, Nat.add_mod]
private abbrev Packet := Nat × Nat × Nat
private abbrev Strip := Nat × List Packet
private abbrev Bank := List Strip
private def foldN {α : Type} (xs : List α) (f : α → Nat) : Nat :=
  xs.foldr (fun x z => Nat.add (f x) z) 0
private def unpack (f : Nat → Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) f
    (fun i r x => let j := Nat.shiftLeft 56 i; Nat.add (r (Nat.mod x (Nat.shiftLeft 1 j))) (r (Nat.shiftRight x j)))
private def mulG (a : Strip) := Nat.gcd a.1 420
private def subG (a : Strip) (b : Packet) := Nat.gcd b.1 (mulG a)
private def numP (z : Nat) := Nat.succ (Nat.mod z 512)
private def valP (z : Nat) := Nat.mod (Nat.shiftRight z 9) 140737488355328
private def inner (a : Strip) (f : Nat → Nat → Nat) :=
  foldN a.2 (fun b => unpack (f (subG a b)) b.2.1 b.2.2)
private def stride (d g : Nat) := Nat.div g (Nat.gcd g d)
private def freq (d g k z : Nat) := Nat.mul (numP z) (Nat.div (Nat.gcd g d) (Nat.gcd k d))

private def outer (xs : Bank) (f : ℕ → ℕ → ℕ → ℕ) :=
  foldN xs fun a => inner a (f (mulG a))

private structure AddEval {α : Type} (E : (α → ℕ) → ℕ) (p : α → Prop) : Prop where
  nil : E (fun _ => 0) = 0
  plus : ∀ f g, E (fun i => f i + g i) = E f + E g
  mono : ∀ {f g}, (∀ i, p i → f i ≤ g i) → E f ≤ E g

private lemma fold_cons {α : Type} (a : α) (l : List α) (f : α → ℕ) :
    foldN (a::l) f = f a + foldN l f := rfl

private lemma add_fold {α β : Type} (l : List β) {p : α → Prop}
    (F : β → (α → ℕ) → ℕ) (h : ∀ b, AddEval (F b) p) :
    AddEval (fun f => foldN l (fun b => F b f)) p := by
  induction l with
  | nil => exact ⟨rfl,fun _ _ => rfl,fun _ => le_rfl⟩
  | cons b l ih =>
    constructor
    · rw [fold_cons, (h b).nil, ih.nil, add_zero]
    · intro f g
      rw [fold_cons, fold_cons, fold_cons, (h b).plus, ih.plus]
      omega
    · intro f g hf
      exact Nat.add_le_add ((h b).mono hf) (ih.mono hf)

private lemma add_unpack {α : Type} {p : α → Prop} (F : ℕ → α) (h : ∀ z, p (F z)) (n x : ℕ) :
    AddEval (fun f => unpack (fun z => f (F z)) n x) p := by
  induction n generalizing x with
  | zero => exact ⟨rfl,fun _ _ => rfl,fun e => e _ (h _)⟩
  | succ n ih =>
    let a := x % (1 <<< (56 <<< n))
    let b := x >>> (56 <<< n)
    have e (f : α → ℕ) : unpack (fun z => f (F z)) (n+1) x =
        unpack (fun z => f (F z)) n a + unpack (fun z => f (F z)) n b := by
      simp only [unpack, a, b]; rfl
    constructor
    · rw [e (fun _ => 0), (ih a).nil, (ih b).nil, add_zero]
    · intro f g
      rw [e (fun i => f i + g i), e f, e g, (ih a).plus, (ih b).plus]
      omega
    · intro f g hf
      rw [e,e]
      exact Nat.add_le_add ((ih a).mono hf) ((ih b).mono hf)

private abbrev Atom := ℕ × ℕ × ℕ
private def legit (v : Atom) := v.1 ∣ 420 ∧ v.2.1 ∣ v.1
private def atStrip (a : Strip) (f : Atom → ℕ) :=
  inner a fun k z => f (mulG a,k,z)
private def atBank (xs : Bank) (f : Atom → ℕ) :=
  foldN xs fun a => atStrip a f

private lemma linearS (a : Strip) : AddEval (atStrip a) legit := by
  exact add_fold a.2 (fun b f => unpack (fun z => f (mulG a,subG a b,z)) b.2.1 b.2.2)
    (fun b => add_unpack (fun z => (mulG a,subG a b,z))
      (fun _ => ⟨Nat.gcd_dvd_right _ _,Nat.gcd_dvd_right _ _⟩) _ _)

private lemma linearB (xs : Bank) : AddEval (atBank xs) legit :=
  add_fold xs atStrip linearS

private lemma AddEval.eqn {α : Type} {E : (α → ℕ) → ℕ} {p : α → Prop}
    (h : AddEval E p) {f g : α → ℕ} (e : ∀ i, p i → f i = g i) : E f = E g :=
  le_antisymm (h.mono fun i hi => (e i hi).le) (h.mono fun i hi => (e i hi).ge)

private lemma AddEval.mul {α : Type} {E : (α → ℕ) → ℕ} {p : α → Prop}
    (h : AddEval E p) (f : α → ℕ) (b : ℕ) :
    E (fun v => f v * b) = E f * b := by
  induction b with
  | zero => simp [h.nil]
  | succ n ih => simp only [Nat.mul_succ, h.plus, ih]

private lemma AddEval.sum {α : Type} {E : (α → ℕ) → ℕ} {p : α → Prop}
    (h : AddEval E p) (f : ℕ → α → ℕ) (s : Finset ℕ) :
    E (fun v => ∑ i ∈ s, f i v) = ∑ i ∈ s, E (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [h.nil]
  | @insert a s ha ih => simp only [sum_insert ha, h.plus, ih]

private lemma AddEval.pack {α : Type} {E : (α → ℕ) → ℕ} {p : α → Prop}
    (h : AddEval E p) (n : ℕ) (f : ℕ → α → ℕ) :
    E (fun v => enc n (fun i => f i v)) = enc n (fun i => E (f i)) := by
  unfold enc
  rw [← sum_congr rfl (fun (i : ℕ) (_ : i ∈ range n) => h.mul (f i) (B^(n-1-i)))]
  exact h.sum (fun i v => f i v * B^(n-1-i)) _
private def pulse (l h p c : Nat) : Nat :=
  let r := Nat.sub (Nat.sub p 1) (Nat.mod l p)
  if Nat.ble h r then 0 else if Nat.ble h (Nat.add r p) then Nat.shiftLeft c (Nat.mul 72 (Nat.sub (Nat.sub h 1) r)) else
  let k := Nat.succ (Nat.log2 (Nat.div h p))
  Nat.shiftRight (ramp (Nat.mul 72 p) k (Nat.shiftLeft c (Nat.mul 72 (Nat.sub (Nat.sub p 1) r)))) (Nat.mul 72 (Nat.sub (Nat.shiftLeft p k) h))

private lemma pulse_eq (l h p c : ℕ) (hp : 0 < p) (hc : c < B) :
    pulse l h p c = enc h (fun i => if p ∣ l+i+1 then c else 0) := by
  let r := p-1-l%p
  have h₁ := Nat.mod_lt l hp
  have hr : r < p := by unfold r; omega
  have e : l%p+1+r = p := by unfold r; omega
  have ht : enc h (fun i => if p ∣ l+i+1 then c else 0) = enc h (train p r c) := by
    apply enc_eq
    intro i _
    have he : p ∣ l+i+1 ↔ i%p = r := by
      rw [Nat.dvd_iff_mod_eq_zero, show (l+i+1)%p = (l%p+1+i)%p by
        rw [show l+i+1=l+1+i by omega, Nat.add_mod (l+1), Nat.add_mod (l%p+1), Nat.mod_add_mod l p 1]]
      have t : (l%p+1+r)%p = 0 := by rw [e, Nat.mod_self]
      rw [← t]; conv => rhs; rhs; rw [← Nat.mod_eq_of_lt hr]
      exact ⟨fun z => Nat.ModEq.add_left_cancel' (l%p+1) z, fun z => Nat.ModEq.add_left (l%p+1) z⟩
    simp [train,he]
  rw [ht]
  let k := Nat.log2 (h/p) + 1
  change (if Nat.ble h r then 0 else if Nat.ble h (r+p) then c <<< (72*(h-1-r)) else
    ramp (72*p) k (c <<< (72*(p-1-r))) >>> (72*((p <<< k)-h))) = _
  simp only [Nat.ble_eq]
  split
  · rename_i hle
    symm
    apply enc_zero
    intro i hi
    simp [train, Nat.mod_eq_of_lt (by omega : i < p), show i ≠ r by omega]
  split
  · rename_i he
    rw [shiftB, enc, sum_eq_single_of_mem r (mem_range.mpr (by omega))]
    · simp [train, Nat.mod_eq_of_lt hr]
    intro i hi ne
    have := mem_range.mp hi
    have hn : i%p ≠ r := by
      intro hh
      have hh' := Nat.mod_add_div i p
      by_cases ez : i/p = 0
      · rw [ez, mul_zero] at hh'; omega
      have := Nat.le_mul_of_pos_right p (Nat.pos_of_ne_zero ez)
      omega
    simp [train, hn]
  have len : h ≤ p*2^k := by
    rw [mul_comm]
    exact le_of_lt ((Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_log2_self))
  rw [Nat.shiftLeft_eq p, ramp_eq hr, Nat.shiftRight_eq_div_pow, pow_mul]
  change enc (p*2^k) _ / B^(p*2^k-h) = _
  conv => lhs; arg 1; arg 1; rw [← Nat.add_sub_of_le len]
  rw [enc_add, Nat.mul_comm (enc h _), Nat.mul_add_div (by have := bp; positivity), Nat.div_eq_of_lt, add_zero]
  apply enc_lt
  intro i _
  unfold train
  split <;> have := bp <;> omega
private def pref (f : ℕ → ℕ) (i : ℕ) := ∑ j ∈ range (i+1), f j

private lemma enc_pref (n : ℕ) (f : ℕ → ℕ) (h : ∑ j ∈ range n, f j < B-1) :
    enc n f * B / (B-1) = enc n (pref f) := by
  have eq : enc n f * B = (B-1)*enc n (pref f) + ∑ j ∈ range n, f j := by
    clear h
    induction n with
    | zero => simp [enc]
    | succ n ih =>
      rw [enc_succ, enc_succ, add_mul, ih, pref, sum_range_succ]
      have e : B = B-1+1 := by have := bp; omega
      generalize B-1 = c at *
      rw [e]; ring
  rw [eq, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h, add_zero]

private def M : ℕ := 2^71
private def ones (h : ℕ) := ((1 <<< (72*h))-1)/(B-1)

private lemma enc_const (n c : ℕ) : enc n (fun _ => c) = c * ones n := by
  have e : B^n = (B-1)*enc n (fun _ => 1) + 1 := by
    induction n with
    | zero => simp [enc]
    | succ n ih =>
      rw [enc_succ, pow_succ, ih]
      have eq : B = B-1+1 := by have := bp; omega
      generalize B-1 = k at *
      rw [eq]; ring
  rw [ones, shiftB, one_mul, e, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by have := bp; omega)]
  simp [enc, mul_sum]

private lemma top_bit (n : ℕ) (f : ℕ → ℕ) (hf : ∀ i < n, f i < B) (i : ℕ) (hi : i < n) :
    (enc n f).testBit (71+72*(n-1-i)) = (f i).testBit 71 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [enc_succ, Nat.add_sub_cancel]
    have e := hf n (by omega)
    by_cases h : i = n
    · subst i
      have he : (enc n f * B + f n) % 2^72 = f n := by
        change _ % B = _
        rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt e]
      have H := congrArg (fun x : ℕ => x.testBit 71) he
      rw [Nat.testBit_mod_two_pow] at H
      simpa using H
    · rw [show 71+72*(n-i) = 71+72*(n-1-i)+72 by omega, ← Nat.testBit_div_two_pow]
      change ((_ + _) / B).testBit _ = _
      rw [Nat.mul_comm, Nat.mul_add_div (by decide : 0 < B), Nat.div_eq_of_lt e, add_zero]
      exact ih (fun j hj => hf j (by omega)) (by omega)

private def maskCheck (n c x y : ℕ) :=
  let mask := M * ones n
  ((mask + c * ones n + y - x) &&& mask) == mask

private lemma mask_spec {n c : ℕ} {f g : ℕ → ℕ} (hc : c ≤ M/2)
    (hf : ∀ i < n, f i < M/2) (hg : ∀ i < n, g i < M/2)
    (ok : maskCheck n c (enc n f) (enc n g) = true) :
    ∀ i < n, f i ≤ c + g i := by
  let z (i : ℕ) := M + c + g i - f i
  have eq : M * ones n + c * ones n + enc n g - enc n f = enc n z := by
    apply Nat.sub_eq_of_eq_add
    rw [← enc_const, ← enc_const]
    simp only [enc, ← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have := hf i (mem_range.mp hi)
    rw [← add_mul, ← add_mul, ← add_mul]
    congr 1
    unfold z
    omega
  intro i hi
  unfold maskCheck at ok
  dsimp only at ok
  rw [beq_iff_eq, eq, ← enc_const] at ok
  have bit := congrArg (fun x : ℕ => x.testBit (71+72*(n-1-i))) ok
  have hz : ∀ j < n, z j < B := by
    intro j hj
    have := hg j hj
    unfold z
    unfold M B at *
    omega
  rw [Nat.testBit_and, top_bit n z hz i hi,
    top_bit n (fun _ => M) (by intros; decide) i hi] at bit
  have mb : M.testBit 71 = true := by decide
  rw [mb, Bool.and_true, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at bit
  by_contra! h
  have he : z i < 2^71 := by unfold z M; omega
  rw [Nat.div_eq_of_lt he] at bit
  contradiction
private def peel (k s : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) id
    (fun i f z =>
      let a := Nat.shiftLeft 72 i
      let mz := ramp (Nat.mul (Nat.mul a k) 2) (Nat.sub s (i+1)) (Nat.sub (Nat.shiftLeft 1 a) 1)
      let y := Nat.land z mz
      f (Nat.add y (Nat.shiftLeft (Nat.sub z y) (Nat.mul a (Nat.sub k 1)))))
private def stretch (k h x : Nat) :=
  if k == 1 then x else
    let s := Nat.log2 (h-1)+1
    peel k s s x

-- Insert k-1 empty lanes before each digit. Each split is a single mask and shift.
private def geom (w c : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => geom w c n * B^w + c

private lemma geom_add (w c n m : ℕ) :
    geom w c (n+m) = geom w c n * B^(w*m) + geom w c m := by
  induction m with
  | zero => simp [geom]
  | succ m ih =>
    rw [← Nat.add_assoc, geom, ih, geom, Nat.mul_succ, pow_add]
    ring

private lemma geom_ramp (w c j : ℕ) :
    ramp (72*w) j c = geom w c (2^j) := by
  induction j with
  | zero => change c = geom w c 1; simp [geom]
  | succ j ih =>
    simp only [ramp] at ih ⊢
    rw [ih, Nat.shiftLeft_eq (72*w), Nat.mul_assoc, shiftB, pow_succ, Nat.mul_two, geom_add, add_comm]

private lemma test_low (a b w i : ℕ) (hi : i < 72*w) :
    (a * B^w + b).testBit i = b.testBit i := by
  have he : (a * B^w + b) % 2^(72*w) = b % 2^(72*w) := by
    rw [pow_mul, add_comm, show 2^72=B from rfl, Nat.add_mul_mod_self_right]
  have h := congrArg (fun t : ℕ => t.testBit i) he
  simpa [Nat.testBit_mod_two_pow, hi] using h

private lemma test_high (a b w i : ℕ) (hb : b < B^w) :
    (a * B^w + b).testBit (i+72*w) = a.testBit i := by
  rw [← Nat.testBit_div_two_pow, pow_mul, show 2^72=B from rfl, mul_comm,
    Nat.mul_add_div (by omega), Nat.div_eq_of_lt hb, add_zero]

private lemma and_pair (a b c d w : ℕ) (hb : b < B^w) (hd : d < B^w) :
    ((a*B^w+b) &&& (c*B^w+d)) = (a &&& c)*B^w+(b &&& d) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  rcases lt_or_ge i (72*w) with h|h
  · rw [test_low _ _ _ _ h, test_low _ _ _ _ h, test_low _ _ _ _ h, Nat.testBit_and]
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le h
  rw [hj, add_comm (72*w), test_high _ _ _ _ hb, test_high _ _ _ _ hd,
    test_high _ _ _ _ (Nat.and_le_left.trans_lt hb), Nat.testBit_and]

private def grid (f : ℕ → ℕ) (k a : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => grid f k a n * B^(k*a) + enc a (fun i => f (n*a+i))

private lemma grid_split (f : ℕ → ℕ) (k a n : ℕ) (hk : 0 < k) (hf : ∀ i, f i < B) :
    let z := grid f k (2*a) n
    let y := z &&& geom (k*(2*a)) (B^a-1) n
    y ≤ z ∧ y + (z-y)*B^(a*(k-1)) = grid f k a (n*2) := by
  dsimp only
  induction n with
  | zero => simp [grid,geom]
  | succ n ih =>
    let x := enc a (fun i => f (n*(2*a)+i))
    let b := enc a (fun i => f (n*(2*a)+(a+i)))
    let z := grid f k (2*a) n
    let y := z &&& geom (k*(2*a)) (B^a-1) n
    have hb : b < B^a := enc_lt fun i _ => hf _
    have hm : B^a-1 < B^(k*(2*a)) := by
      have : B^a ≤ B^(k*(2*a)) := Nat.pow_le_pow_right (by decide)
        (by have := Nat.le_mul_of_pos_left (2*a) hk; omega)
      omega
    have hx : x * B^a + b < B^(k*(2*a)) := by
      have h := enc_lt (n := a+a) (f := fun i => f (n*(2*a)+i)) (fun i _ => hf _)
      rw [enc_add] at h
      exact h.trans_le (Nat.pow_le_pow_right (by decide)
        (by have := Nat.le_mul_of_pos_left (2*a) hk; omega))
    have low : (x*B^a+b) &&& (B^a-1) = b := by
      unfold B at hb ⊢
      rw [← pow_mul, Nat.and_two_pow_sub_one_eq_mod, add_comm, Nat.add_mul_mod_self_right,
        pow_mul, Nat.mod_eq_of_lt hb]
    have hz : grid f k (2*a) (n+1) = z*B^(k*(2*a))+(x*B^a+b) := by
      rw [grid, show enc (2*a) (fun i => f (n*(2*a)+i)) = x*B^a+b by
        rw [show 2*a=a+a by omega,enc_add]; simp only [x,b,two_mul]]
    have hy : (grid f k (2*a) (n+1) &&& geom (k*(2*a)) (B^a-1) (n+1)) =
        y*B^(k*(2*a))+b := by rw [hz,geom,and_pair _ _ _ _ _ hx hm,low]
    have e : grid f k a ((n+1)*2) = (grid f k a (n*2)*B^(k*a)+x)*B^(k*a)+b := by
      rw [Nat.succ_mul, grid, grid]
      simp only [x,b,Nat.add_mul,one_mul, Nat.mul_assoc, Nat.add_assoc]
    rw [hy,hz,e]
    change y ≤ z ∧ y + (z-y)*B^(a*(k-1)) = _ at ih
    have sub : z*B^(k*(2*a))+(x*B^a+b) - (y*B^(k*(2*a))+b) =
        (z-y)*B^(k*(2*a))+x*B^a := by
      rw [Nat.sub_mul]
      have := Nat.mul_le_mul_right (B^(k*(2*a))) ih.1
      omega
    refine ⟨by have := Nat.mul_le_mul_right (B^(k*(2*a))) ih.1; omega, ?_⟩
    rw [sub, ← ih.2, show k*(2*a)=k*a+k*a by ring, pow_add,
      show k*a=a+a*(k-1) by rw [Nat.mul_sub, mul_one, mul_comm k]; have := Nat.le_mul_of_pos_right a hk; omega,
      pow_add]
    ring

private lemma peel_grid {k : ℕ} (hk : 0 < k) (f : ℕ → ℕ) (hf : ∀ i, f i < B)
    (s i j : ℕ) (hs : s=i+j) :
    peel k s i (grid f k (2^i) (2^j)) = grid f k 1 (2^s) := by
  induction i generalizing j with
  | zero => rw [show j=s by omega]; rfl
  | succ i ih =>
    let a := 2^i
    let z := grid f k (2*a) (2^j)
    let m := geom (k*(2*a)) (B^a-1) (2^j)
    rw [pow_succ' 2 i]
    change peel k s i ((z &&& ramp ((72 <<< i)*k*2) (s-(i+1)) ((1 <<< (72 <<< i))-1)) +
      ((z-(z &&& ramp ((72 <<< i)*k*2) (s-(i+1)) ((1 <<< (72 <<< i))-1))) <<<
        ((72 <<< i)*(k-1)))) = _
    have he : ramp ((72 <<< i)*k*2) (s-(i+1)) ((1 <<< (72 <<< i))-1) = m := by
      rw [Nat.shiftLeft_eq 72,shiftB,one_mul,show 72*2^i*k*2=72*(k*(2*a)) by unfold a; ring,
        show s-(i+1)=j by omega,geom_ramp]
    rw [he, Nat.shiftLeft_eq 72, Nat.mul_assoc, shiftB]
    have hh := (grid_split f k a (2^j) hk hf).2
    change (z &&& m)+(z-(z &&& m))*B^(a*(k-1)) = _ at hh
    rw [hh, ← pow_succ]
    exact ih (j+1) (by omega)

private def space (k : ℕ) (f : ℕ → ℕ) (i : ℕ) := if k ∣ i+1 then f (i/k) else 0

private lemma space_offset (k n i : ℕ) (hk : 0 < k) (f : ℕ → ℕ) :
    space k f (n*k+i) = space k (fun j => f (n+j)) i := by
  rw [space, space, mul_comm n k, Nat.mul_add_div hk, add_assoc]
  simp only [Nat.dvd_add_right (Nat.dvd_mul_right k n)]

private lemma grid_last (k : ℕ) (hk : 0 < k) (n : ℕ) (f : ℕ → ℕ) :
    grid f k 1 n = enc (n*k) (space k f) := by
  induction n with
  | zero => simp [enc,grid]
  | succ n ih =>
    rw [grid, ih, mul_one, Nat.succ_mul, enc_add]
    congr 1
    simp only [enc, sum_range_one, Nat.sub_self, pow_zero, mul_one, add_zero]
    rw [sum_eq_single_of_mem (k-1) (mem_range.mpr (by omega))]
    · rw [space_offset _ _ _ hk, space, Nat.sub_add_cancel hk, if_pos (dvd_refl _),
        Nat.div_eq_of_lt (by omega), Nat.sub_self, pow_zero, mul_one, add_zero]
    intro i hi he
    have hi' := mem_range.mp hi
    have hn : ¬k ∣ i+1 := fun h => by have := Nat.le_of_dvd (by omega) h; omega
    rw [space_offset _ _ _ hk, space, if_neg hn, zero_mul]

private lemma stretch_eq {k : ℕ} (hk : 0 < k) (n : ℕ) (f : ℕ → ℕ) (hf : ∀ i, f i < B) :
    stretch k n (enc n f) = enc (n*k) (space k f) := by
  unfold stretch
  split
  · rename_i he
    have e := beq_iff_eq.mp he
    simp only [e,mul_one]
    apply enc_eq; intros; simp [space]
  let s := Nat.log2 (n-1)+1
  have hn : n ≤ 2^s := by have := Nat.lt_log2_self (n := n-1); unfold s; omega
  let m := 2^s-n
  let g (i : ℕ) := if i < m then 0 else f (i-m)
  have hg (i : ℕ) : g i < B := by unfold g; split; exact Nat.lt_trans (by decide) bp; apply hf
  have e : 2^s = m+n := by unfold m; omega
  have eg : enc (2^s) g = enc n f := by
    rw [e, enc_add, enc_zero (f := g) (fun i hi => if_pos hi),zero_mul,zero_add]
    simp [g]
  have ee := peel_grid hk g hg s s 0 (by omega)
  rw [pow_zero, show grid g k (2^s) 1 = enc (2^s) g by simp [grid], eg, grid_last k hk, e,
    add_mul, enc_add] at ee
  refine ee.trans ?_
  rw [enc_zero (n := m*k) (f := space k g) (by
    intro i hi
    unfold space
    split
    · exact if_pos ((Nat.div_lt_iff_lt_mul hk).mpr hi)
    rfl),zero_mul,zero_add]
  apply enc_eq
  intro i _
  rw [space_offset _ _ _ hk]
  simp [space,g]
private def pulses (xs : Bank) (d l h : Nat) :=
  foldN xs fun a =>
    let g := mulG a
    let r := stride d g
    stretch r (h/r) (inner a fun k z => pulse (l/r) (h/r) (freq d g k z) (valP z))

private def height (v : Atom) := valP v.2.2
private def bin (v : Atom) := v.1 / v.2.1 * numP v.2.2
private def period (d : ℕ) (v : Atom) := bin v * stride d v.2.1
private def hit (d t : ℕ) (v : Atom) := if period d v ∣ t then height v else 0
private def delta (xs : Bank) (d t : ℕ) := atBank xs (hit d t)
private abbrev light (xs : Bank) := atBank xs height < 2^53

private lemma linearA (a : Strip) :
    AddEval (atStrip a) (fun v => legit v ∧ v.1 = mulG a) :=
  add_fold a.2 (fun b f => unpack (fun z => f (mulG a,subG a b,z)) b.2.1 b.2.2)
    (fun b => add_unpack (fun z => (mulG a,subG a b,z))
      (fun _ => ⟨⟨Nat.gcd_dvd_right _ _,Nat.gcd_dvd_right _ _⟩,rfl⟩) _ _)

private lemma fold_one {α : Type} {l : List α} (f : α → ℕ) {a : α} (ha : a ∈ l) :
    f a ≤ foldN l f := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rw [fold_cons]
    rcases List.mem_cons.mp ha with rfl|ha
    · omega
    have := ih ha
    omega

private lemma strip_bound {xs : Bank} (hx : light xs) {a : Strip} (ha : a ∈ xs) :
    atStrip a height < B := by
  have := (fold_one (fun b => atStrip b height) ha).trans_lt hx
  exact this.trans (by decide)

private lemma gp {g : ℕ} (h : g ∣ 420) : 0 < g := Nat.pos_of_dvd_of_pos h (by decide)
private lemma kp {v : Atom} (h : legit v) : 0 < v.2.1 := gp (dvd_trans h.2 h.1)
private lemma stride_pos (d : ℕ) {g : ℕ} (hg : 0 < g) : 0 < stride d g :=
  Nat.div_pos (Nat.le_of_dvd hg (Nat.gcd_dvd_left g d)) (Nat.gcd_pos_of_pos_left d hg)
private lemma stride_dvd (d g : ℕ) : stride d g ∣ g := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)

private lemma freq_pos (d : ℕ) {v : Atom} (h : legit v) : 0 < freq d v.1 v.2.1 v.2.2 :=
  Nat.mul_pos (Nat.succ_pos _) (Nat.div_pos (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left d (gp h.1))
    (Nat.gcd_dvd_gcd_of_dvd_left d h.2)) (Nat.gcd_pos_of_pos_left d (kp h)))

private lemma per_eq (d : ℕ) {v : Atom} (h : legit v) :
    period d v = stride d v.1 * freq d v.1 v.2.1 v.2.2 := by
  let k := v.2.1
  let g := v.1
  apply Nat.eq_of_mul_eq_mul_right (Nat.gcd_pos_of_pos_left d (kp h))
  change (g/k * numP _ * (k/k.gcd d)) * k.gcd d =
    (g/g.gcd d * (numP _ * (g.gcd d / k.gcd d))) * k.gcd d
  rw [mul_assoc, Nat.div_mul_cancel (Nat.gcd_dvd_left _ _),
    mul_assoc (g/g.gcd d), mul_assoc (numP _), Nat.div_mul_cancel (Nat.gcd_dvd_gcd_of_dvd_left d h.2),
    mul_right_comm, Nat.div_mul_cancel h.2, mul_comm (numP _), ← mul_assoc,
    Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]

private lemma hit_space (d l i : ℕ) (hl : 420 ∣ l) {v : Atom} (hv : legit v) :
    space (stride d v.1) (fun j =>
      if freq d v.1 v.2.1 v.2.2 ∣ l / stride d v.1 + j + 1 then height v else 0) i =
      hit d (l+i+1) v := by
  let r := stride d v.1
  have hr := stride_pos d (gp hv.1)
  have he : r ∣ l := dvd_trans (stride_dvd d _) (dvd_trans hv.1 hl)
  rw [space,hit,per_eq d hv]
  by_cases h : r ∣ i+1
  · rw [if_pos h]
    have eq : l+i+1 = r * (l/r+i/r+1) := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_div_cancel' he, mul_one, add_assoc]
      have e := Nat.mul_div_cancel' h
      rw [Nat.succ_div, if_pos h, Nat.mul_add, mul_one] at e
      omega
    rw [eq]; simp only [r, Nat.mul_dvd_mul_iff_left hr]
  have ne : ¬ r * freq d v.1 v.2.1 v.2.2 ∣ l+i+1 := by
    intro e
    have t : r ∣ l+(i+1) := by rw [← add_assoc]; exact dvd_trans (dvd_mul_right _ _) e
    exact h ((Nat.dvd_add_right he).mp t)
  rw [if_neg h, if_neg ne]

private lemma pulse_strip {xs : Bank} (hx : light xs) (d l h : ℕ)
    (hl : 420 ∣ l) (hh : 420 ∣ h) {a : Strip} (ha : a ∈ xs) :
    let r := stride d (mulG a)
    stretch r (h/r) (inner a fun k z => pulse (l/r) (h/r) (freq d (mulG a) k z) (valP z)) =
      enc h (fun i => atStrip a (hit d (l+i+1))) := by
  let r := stride d (mulG a)
  let H := linearA a
  have hr : 0 < r := stride_pos d (gp (Nat.gcd_dvd_right _ _))
  let f (i : ℕ) (v : Atom) :=
    if freq d (mulG a) v.2.1 v.2.2 ∣ l/r+i+1 then height v else 0
  have hb (i : ℕ) : atStrip a (f i) < B :=
    (H.mono (f := f i) (g := height) (fun v _ => by unfold f; split <;> omega)).trans_lt (strip_bound hx ha)
  have e : inner a (fun k z => pulse (l/r) (h/r) (freq d (mulG a) k z) (valP z)) =
      enc (h/r) (fun i => atStrip a (f i)) := by
    rw [← H.pack]
    change atStrip a (fun v => pulse (l/r) (h/r) (freq d (mulG a) v.2.1 v.2.2) (height v)) = _
    apply H.eqn
    intro v hv
    have hp := freq_pos d hv.1
    rw [hv.2] at hp
    have hb' : height v < B := by
      exact Nat.lt_of_le_of_lt (Nat.le_refl _) (by
        unfold height valP
        exact (Nat.mod_lt _ (by decide : 0 < 140737488355328)).trans (by decide))
    exact pulse_eq _ _ _ _ hp hb'
  dsimp only
  rw [e,stretch_eq hr _ _ hb, Nat.div_mul_cancel (show r ∣ h from
      dvd_trans (stride_dvd _ _) (dvd_trans (Nat.gcd_dvd_right _ _) hh))]
  apply enc_eq
  intro i _
  rw [space]
  by_cases he : r ∣ i+1
  · rw [if_pos he]
    apply H.eqn
    intro v hv
    have ht := hit_space d l i hl hv.1
    rw [hv.2,space,if_pos he] at ht
    exact ht
  rw [if_neg he, ← H.nil]
  apply H.eqn
  intro v hv
  have ht := hit_space d l i hl hv.1
  rw [hv.2,space,if_neg he] at ht
  exact ht

private lemma pulses_eq {xs : Bank} (hx : light xs) (d l h : ℕ)
    (hl : 420 ∣ l) (hh : 420 ∣ h) :
    pulses xs d l h = enc h (fun i => delta xs d (l+i+1)) := by
  have A : AddEval (foldN xs) (fun a => a ∈ xs) := by
    induction xs with
    | nil => exact ⟨rfl,fun _ _ => rfl,fun _ => le_rfl⟩
    | cons a xs ih =>
      have e := ih (by unfold light at *; unfold atBank at *; rw [fold_cons] at hx; omega)
      refine ⟨by rw [fold_cons,e.nil,add_zero],?_,?_⟩
      · intro f g; rw [fold_cons,fold_cons,fold_cons,e.plus]; omega
      · intro f g m
        exact Nat.add_le_add (m _ (by simp)) (e.mono (fun b hb => m _ (List.mem_cons_of_mem _ hb)))
  refine Eq.trans ?_ (A.pack h (fun i a => atStrip a (hit d (l+i+1))))
  exact A.eqn fun _ ha => pulse_strip hx d l h hl hh ha

private lemma delta_small {xs : Bank} (hx : light xs) (d t : ℕ) :
    delta xs d t < 2^53 :=
  ((linearB xs).mono (f := hit d t) (g := height) (fun v _ => by unfold hit; split <;> omega)).trans_lt hx


-- Divisor-lattice tree fusion for the long d = 1 tail.
private inductive Tree where
  | node (step : ℕ) (here : Bank) (kids : List Tree)

mutual
private def flatTree : Tree → Bank
  | .node _ here kids => here ++ flatTrees kids
private def flatTrees : List Tree → Bank
  | [] => []
  | t :: ts => flatTree t ++ flatTrees ts
end

mutual
private def treeOK (g : ℕ) : Tree → Bool
  | .node step here kids =>
    Nat.ble 1 step && (420 % (g * step) == 0) &&
    here.all (fun a => mulG a == g * step) &&
    treesOK (g * step) kids
private def treesOK (g : ℕ) : List Tree → Bool
  | [] => true
  | t :: ts => treeOK g t && treesOK g ts
end

mutual
private def evalTree (l h : ℕ) : Tree → ℕ
  | .node step here kids =>
    let h' := h / step
    let l' := l / step
    stretch step h' (
      foldN here (fun a => inner a fun _ z => pulse l' h' (numP z) (valP z)) +
      evalTrees l' h' kids)
private def evalTrees (l h : ℕ) : List Tree → ℕ
  | [] => 0
  | t :: ts => evalTree l h t + evalTrees l h ts
end

private lemma foldA {α : Type} (l : List α) : AddEval (foldN l) (fun a => a ∈ l) := by
  induction l with
  | nil => exact ⟨rfl,fun _ _ => rfl,fun _ => le_rfl⟩
  | cons a xs e =>
    refine ⟨by rw [fold_cons,e.nil,add_zero],?_,?_⟩
    · intro f g; rw [fold_cons,fold_cons,fold_cons,e.plus]; omega
    · intro f g m
      exact Nat.add_le_add (m _ (by simp)) (e.mono (fun b hb => m _ (List.mem_cons_of_mem _ hb)))

private lemma atBank_append (xs ys : Bank) (f : Atom → ℕ) :
    atBank (xs ++ ys) f = atBank xs f + atBank ys f := by
  induction xs with
  | nil => simp [atBank, foldN]
  | cons a l ih =>
    rw [List.cons_append]
    change atStrip a f + atBank (l ++ ys) f = atStrip a f + atBank l f + atBank ys f
    rw [ih]; omega

private lemma light_append {xs ys : Bank} (h : light (xs ++ ys)) : light xs ∧ light ys := by
  unfold light at h ⊢
  rw [atBank_append] at h
  exact ⟨by omega, by omega⟩

private def compact (l : ℕ) (a : Strip) (i : ℕ) :=
  atStrip a (fun v => if numP v.2.2 ∣ l/mulG a+i+1 then height v else 0)

private lemma inner_word {a : Strip} (l n : ℕ) :
    inner a (fun _ z => pulse (l/mulG a) n (numP z) (valP z)) = enc n (compact l a) := by
  let f (i : ℕ) (v : Atom) := if numP v.2.2 ∣ l/mulG a+i+1 then height v else 0
  change _ = enc n (fun i => atStrip a (f i))
  rw [← (linearS a).pack]
  change atStrip a (fun v => pulse (l/mulG a) n (numP v.2.2) (height v)) = _
  apply (linearS a).eqn
  intro v _
  exact pulse_eq _ _ _ _ (Nat.succ_pos _)
    ((Nat.mod_lt _ (by decide : 0 < 140737488355328)).trans (by decide))

private lemma enc_plus (f g : ℕ → ℕ) (n : ℕ) :
    enc n f + enc n g = enc n (fun i => f i + g i) := by
  simp [enc, add_mul, sum_add_distrib]

private def hitDiv (g l i : ℕ) (v : Atom) :=
  if (v.1 / g) * numP v.2.2 ∣ l / g + i + 1 then height v else 0

private lemma hitDiv_le (g l i : ℕ) (v : Atom) : hitDiv g l i v ≤ height v := by
  unfold hitDiv; split <;> omega

private lemma space_hitDiv {g step l : ℕ} (hstep : 0 < step) (hgs : g * step ∣ 420)
    (hl : 420 ∣ l) {v : Atom} (hv : g * step ∣ v.1) (i : ℕ) :
    space step (fun j => hitDiv (g * step) l j v) i = hitDiv g l i v := by
  have hg : 0 < g := Nat.pos_of_dvd_of_pos (dvd_trans (dvd_mul_right g step) hgs) (by decide)
  have hd_l : step ∣ l / g := by
    obtain ⟨q, hq⟩ := dvd_trans hgs hl
    exact ⟨q, by rw [hq, mul_assoc, Nat.mul_div_cancel_left _ hg]⟩
  have hd_v : step ∣ v.1 / g := by
    obtain ⟨q, hq⟩ := hv
    exact ⟨q, by rw [hq, mul_assoc, Nat.mul_div_cancel_left _ hg]⟩
  have hmul : step * (v.1 / (g * step)) = v.1 / g := by
    rw [← Nat.div_div_eq_div_mul, Nat.mul_div_cancel' hd_v]
  rw [space, hitDiv, hitDiv]
  by_cases h : step ∣ i + 1
  · rw [if_pos h]
    have eq : l / g + i + 1 = step * (l / (g * step) + i / step + 1) := by
      rw [Nat.mul_add, Nat.mul_add, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel' hd_l, mul_one, add_assoc]
      have e := Nat.mul_div_cancel' h
      rw [Nat.succ_div, if_pos h, Nat.mul_add, mul_one] at e
      omega
    simp only [eq, ← hmul, mul_assoc, Nat.mul_dvd_mul_iff_left hstep]
  · have ne : ¬ (v.1 / g) * numP v.2.2 ∣ l / g + i + 1 := by
      intro e
      have t : step ∣ l / g + (i + 1) := by
        rw [← add_assoc]
        exact dvd_trans (dvd_trans hd_v (dvd_mul_right _ _)) e
      exact h ((Nat.dvd_add_right hd_l).mp t)
    rw [if_neg h, if_neg ne]

mutual
private lemma tree_dvd (g : ℕ) : ∀ t : Tree, treeOK g t = true → ∀ a ∈ flatTree t, g ∣ mulG a
  | .node step here kids, ok, a, ha => by
    simp only [treeOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
    rw [flatTree, List.mem_append] at ha
    rcases ha with ha | ha
    · rw [ok.1.2 a ha]; exact dvd_mul_right g step
    · exact dvd_trans (dvd_mul_right g step) (trees_dvd (g * step) kids ok.2 a ha)

private lemma trees_dvd (g : ℕ) : ∀ ts : List Tree, treesOK g ts = true → ∀ a ∈ flatTrees ts, g ∣ mulG a
  | [], _, _, ha => by simp [flatTrees] at ha
  | t :: ts, ok, a, ha => by
    simp only [treesOK, Bool.and_eq_true] at ok
    rw [flatTrees, List.mem_append] at ha
    rcases ha with ha | ha
    · exact tree_dvd g t ok.1 a ha
    · exact trees_dvd g ts ok.2 a ha
end

mutual
private lemma evalTree_eq {l h : ℕ} (hl : 420 ∣ l) (hh : 420 ∣ h) (g : ℕ) (hg : g ∣ 420) :
    ∀ t : Tree, treeOK g t = true → light (flatTree t) →
      evalTree (l / g) (h / g) t =
        enc (h / g) (fun i => atBank (flatTree t) (hitDiv g l i))
  | .node step here kids, ok, hlgt => by
    simp only [treeOK, Bool.and_eq_true, Nat.ble_eq, beq_iff_eq, List.all_eq_true] at ok
    obtain ⟨⟨⟨hstep, hgs0⟩, hhere⟩, hkids⟩ := ok
    have hgs : g * step ∣ 420 := Nat.dvd_of_mod_eq_zero hgs0
    have hstep_pos : 0 < step := by omega
    have hg_pos : 0 < g := gp hg
    have hl' : l / g / step = l / (g * step) := Nat.div_div_eq_div_mul l g step
    have hh' : h / g / step = h / (g * step) := Nat.div_div_eq_div_mul h g step
    have hstep_div_h : step ∣ h / g := by
      obtain ⟨q, hq⟩ := dvd_trans hgs hh
      exact ⟨q, by rw [hq, mul_assoc, Nat.mul_div_cancel_left _ hg_pos]⟩
    have ⟨hlgt_here, hlgt_kids⟩ := light_append hlgt
    have e_here : foldN here (fun a => inner a fun _ z => pulse (l / (g * step)) (h / (g * step)) (numP z) (valP z)) =
        enc (h / (g * step)) (fun i => atBank here (hitDiv (g * step) l i)) := by
      unfold atBank
      rw [← (foldA here).pack (h / (g * step)) (fun i a => atStrip a (hitDiv (g * step) l i))]
      apply (foldA here).eqn
      intro a ha
      have hma : mulG a = g * step := hhere a ha
      have h1 := inner_word (a := a) l (h / (g * step))
      rw [hma] at h1
      rw [h1]
      apply enc_eq
      intro i _
      unfold compact
      rw [hma]
      apply (linearA a).eqn
      intro v hv
      have hvg : v.1 = g * step := hv.2.trans hma
      rw [hitDiv, hvg, Nat.div_self (gp hgs), one_mul]
    have e_kids := evalTrees_eq hl hh (g * step) hgs kids hkids hlgt_kids
    change stretch step (h / g / step)
      (foldN here (fun a => inner a fun _ z => pulse (l / g / step) (h / g / step) (numP z) (valP z)) +
       evalTrees (l / g / step) (h / g / step) kids) = _
    rw [hl', hh', e_here, e_kids, enc_plus]
    have e_sum : enc (h / (g * step)) (fun i => atBank here (hitDiv (g * step) l i) +
        atBank (flatTrees kids) (hitDiv (g * step) l i)) =
        enc (h / (g * step)) (fun i => atBank (flatTree (.node step here kids)) (hitDiv (g * step) l i)) :=
      enc_eq fun i _ => (atBank_append here (flatTrees kids) _).symm
    rw [e_sum]
    have hb : ∀ i, atBank (flatTree (.node step here kids)) (hitDiv (g * step) l i) < B := fun i =>
      ((linearB _).mono fun v _ => hitDiv_le _ _ _ v).trans_lt (hlgt.trans (by decide))
    rw [stretch_eq hstep_pos _ _ hb, ← hh', Nat.div_mul_cancel hstep_div_h]
    apply enc_eq
    intro i _
    have hdiv_all : ∀ a ∈ flatTree (.node step here kids), g * step ∣ mulG a := by
      intro a ha
      rw [flatTree, List.mem_append] at ha
      rcases ha with ha | ha
      · rw [hhere a ha]
      · exact trees_dvd (g * step) kids hkids a ha
    have e_strip : ∀ a ∈ flatTree (.node step here kids),
        space step (fun j => atStrip a (hitDiv (g * step) l j)) i = atStrip a (hitDiv g l i) := by
      intro a ha
      have hma : g * step ∣ mulG a := hdiv_all a ha
      rw [space]
      split
      · rename_i hs
        apply (linearA a).eqn
        intro v hv
        have := space_hitDiv hstep_pos hgs hl (hv.2.symm ▸ hma) i
        simpa [space, hs] using this
      · rename_i hs
        rw [← (linearA a).nil]
        apply (linearA a).eqn
        intro v hv
        have := space_hitDiv hstep_pos hgs hl (hv.2.symm ▸ hma) i
        simpa [space, hs] using this
    let F := foldA (flatTree (.node step here kids))
    have e_push : space step (fun j => atBank (flatTree (.node step here kids)) (hitDiv (g * step) l j)) i =
        foldN (flatTree (.node step here kids)) (fun a => space step (fun j => atStrip a (hitDiv (g * step) l j)) i) := by
      by_cases t : step ∣ i + 1 <;> simp only [space, t, ite_true, ite_false, atBank, F.nil]
    rw [e_push]
    exact F.eqn e_strip

private lemma evalTrees_eq {l h : ℕ} (hl : 420 ∣ l) (hh : 420 ∣ h) (g : ℕ) (hg : g ∣ 420) :
    ∀ ts : List Tree, treesOK g ts = true → light (flatTrees ts) →
      evalTrees (l / g) (h / g) ts =
        enc (h / g) (fun i => atBank (flatTrees ts) (hitDiv g l i))
  | [], _, _ => by simp [evalTrees, flatTrees, atBank, foldN, enc_zero]
  | t :: ts, ok, hlgt => by
    simp only [treesOK, Bool.and_eq_true] at ok
    have ⟨hl1, hl2⟩ := light_append hlgt
    rw [evalTrees, evalTree_eq hl hh g hg t ok.1 hl1, evalTrees_eq hl hh g hg ts ok.2 hl2, enc_plus]
    apply enc_eq
    intro i _
    rw [flatTrees, atBank_append]
end

private lemma evalTree_root {t : Tree} (ok : treeOK 1 t = true) (hlgt : light (flatTree t))
    {l h : ℕ} (hl : 420 ∣ l) (hh : 420 ∣ h) :
    evalTree l h t = enc h (fun i => delta (flatTree t) 1 (l + i + 1)) := by
  have e := evalTree_eq hl hh 1 (one_dvd 420) t ok hlgt
  simp only [Nat.div_one] at e
  rw [e]
  apply enc_eq
  intro i _
  unfold delta
  apply (linearB (flatTree t)).eqn
  intro v hv
  unfold hitDiv hit
  rw [Nat.div_one, Nat.div_one, per_eq 1 hv]
  have t1 : stride 1 v.1 = v.1 := by change v.1 / v.1.gcd 1 = _; simp
  have t2 : freq 1 v.1 v.2.1 v.2.2 = numP v.2.2 := by change numP v.2.2 * (v.1.gcd 1 / v.2.1.gcd 1) = _; simp
  rw [t1, t2]

private def slot (g q : ℕ) (v : Atom) := if bin v = q ∧ v.2.1 ∣ g then height v else 0
private def off (v : Atom) := if bin v ≤ limitQ then 0 else height v
private def stamp (xs : Bank) (g : ℕ) := atBank xs fun v =>
  if bin v ≤ limitQ ∧ v.2.1 ∣ g then height v <<< (72 * (limitQ - bin v)) else 0

private lemma bin_pos {v : Atom} (h : legit v) : 0 < bin v :=
  Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd (gp h.1) h.2) (kp h)) (Nat.succ_pos _)

private lemma stamp_eq (xs : Bank) (g : ℕ) :
    stamp xs g = enc limitQ (fun i => atBank xs (slot g (i+1))) := by
  rw [← (linearB xs).pack limitQ (fun i => slot g (i+1))]
  apply (linearB xs).eqn
  intro v hv
  have hp := bin_pos hv
  split
  · rename_i he
    rw [shiftB, enc, sum_eq_single_of_mem (bin v-1) (mem_range.mpr (by omega))]
    · rw [slot, Nat.sub_add_cancel hp, if_pos ⟨rfl,he.2⟩,show limitQ-1-(bin v-1)=limitQ-bin v by omega]
    intro i _ hn
    rw [slot, if_neg (by intro e; omega), zero_mul]
  rename_i he
  symm
  apply enc_zero
  intro i hi
  exact if_neg (by intro e; exact he ⟨by omega,e.2⟩)

private def imageRow (y b : ℕ) := total (fun q =>
    (q * digit y (q-b)) <<< (72 * (limitQ-q))) limitQ

private lemma image_eq (y b : ℕ) :
    imageRow y b = enc limitQ (fun i => (i+1)*digit y (i+1-b)) := by
  have e (f : ℕ → ℕ) (n : ℕ) : total f n = ∑ i ∈ range n, f (i+1) := by
    induction n with
    | zero => simp [total]
    | succ n ih => rw [sum_range_succ, ← ih]; rfl
  rw [imageRow, e, enc]
  apply sum_congr rfl
  intro i _
  rw [shiftB,show limitQ-(i+1)=limitQ-1-i by omega]

private lemma enc_inj {n : ℕ} {f g : ℕ → ℕ} (hf : ∀ i < n, f i < B)
    (hg : ∀ i < n, g i < B) (he : enc n f = enc n g) :
    ∀ i < n, f i = g i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [enc_succ, enc_succ] at he
    have en := congrArg (fun z => z % B) he
    change (_ + _) % B = (_ + _) % B at en
    rw [add_comm, Nat.add_mul_mod_self_right, add_comm, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (hf n (by omega)), Nat.mod_eq_of_lt (hg n (by omega))] at en
    rw [en] at he
    have ee := Nat.eq_of_mul_eq_mul_right (by decide : 0 < B) (Nat.add_right_cancel he)
    intro i hi
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|h
    · exact en
    exact ih (fun i hi => hf i (by omega)) (fun i hi => hg i (by omega)) ee i h

private def slot1 (g p : ℕ) (v : Atom) := if v.1 = g ∧ numP v.2.2 = p then height v else 0
private def stamp1 (xs : Bank) (g : ℕ) := atBank xs fun v =>
  if v.1 == g then height v <<< (72 * (512 - numP v.2.2)) else 0

private lemma numP_bounds (z : ℕ) : 1 ≤ numP z ∧ numP z ≤ 512 := by
  change 1 ≤ z % 512 + 1 ∧ z % 512 + 1 ≤ 512
  have := Nat.mod_lt z (by decide : 0 < 512)
  omega

private lemma stamp1_eq (xs : Bank) (g : ℕ) :
    stamp1 xs g = enc 512 (fun i => atBank xs (slot1 g (i + 1))) := by
  rw [← (linearB xs).pack 512 (fun i => slot1 g (i + 1))]
  apply (linearB xs).eqn
  intro v _
  have ⟨h1, h2⟩ := numP_bounds v.2.2
  split
  · rename_i he
    have hg : v.1 = g := beq_iff_eq.mp he
    rw [shiftB, enc, sum_eq_single_of_mem (numP v.2.2 - 1) (mem_range.mpr (by omega))]
    · rw [slot1, Nat.sub_add_cancel h1, if_pos ⟨hg, rfl⟩, show 512 - 1 - (numP v.2.2 - 1) = 512 - numP v.2.2 by omega]
    intro i _ hn
    rw [slot1, if_neg (by intro e; omega), zero_mul]
  · rename_i he
    have hg : v.1 ≠ g := fun h => he (beq_iff_eq.mpr h)
    symm
    apply enc_zero
    intro i _
    rw [slot1, if_neg (by intro e; exact hg e.1)]

private abbrev same1 (x y x' y' : Bank) (g : ℕ) :=
  stamp1 x' g + stamp1 y g = stamp1 y' g + stamp1 x g

private lemma delta1_decomp (xs : Bank) (t : ℕ) :
    delta xs 1 t = ∑ g ∈ (Icc 1 420).filter (· ∣ 420),
      ∑ p ∈ Icc 1 512, if g * p ∣ t then atBank xs (slot1 g p) else 0 := by
  let A := linearB xs
  have hinner (g : ℕ) :
      (∑ p ∈ Icc 1 512, if g * p ∣ t then atBank xs (slot1 g p) else 0) =
      atBank xs (fun v => ∑ p ∈ Icc 1 512, if g * p ∣ t then slot1 g p v else 0) := by
    rw [A.sum]
    apply sum_congr rfl
    intro p _
    by_cases h : g * p ∣ t <;> simp [h, A.nil]
  simp_rw [hinner]
  rw [← A.sum]
  unfold delta
  apply A.eqn
  intro v hv
  have hg1 : 1 ≤ v.1 := gp hv.1
  have hg2 : v.1 ≤ 420 := Nat.le_of_dvd (by decide) hv.1
  have ⟨hp1, hp2⟩ := numP_bounds v.2.2
  rw [sum_eq_single_of_mem v.1 (mem_filter.mpr ⟨mem_Icc.mpr ⟨hg1, hg2⟩, hv.1⟩)]
  · rw [sum_eq_single_of_mem (numP v.2.2) (mem_Icc.mpr ⟨hp1, hp2⟩)]
    · unfold hit slot1
      rw [per_eq 1 hv]
      have t1 : stride 1 v.1 = v.1 := by change v.1 / v.1.gcd 1 = _; simp
      have t2 : freq 1 v.1 v.2.1 v.2.2 = numP v.2.2 := by change numP v.2.2 * (v.1.gcd 1 / v.2.1.gcd 1) = _; simp
      rw [t1, t2]
      by_cases h : v.1 * numP v.2.2 ∣ t <;> simp [h]
    · intro p _ hne
      by_cases h : v.1 * p ∣ t <;> simp [h, slot1, Ne.symm hne]
  · intro g _ hne
    apply sum_eq_zero
    intro p _
    by_cases h : g * p ∣ t <;> simp [h, slot1, Ne.symm hne]

private lemma slot1_small {xs ys : Bank} (hx : light xs) (hy : light ys) (g i : ℕ) :
    atBank xs (slot1 g (i + 1)) + atBank ys (slot1 g (i + 1)) < B := by
  have h1 := ((linearB xs).mono (f := slot1 g (i + 1)) (g := height)
    (fun v _ => by unfold slot1; split <;> omega)).trans_lt hx
  have h2 := ((linearB ys).mono (f := slot1 g (i + 1)) (g := height)
    (fun v _ => by unfold slot1; split <;> omega)).trans_lt hy
  unfold B; omega

private lemma delta1_same {x y x' y' : Bank} (hx : light x) (hy : light y)
    (hx' : light x') (hy' : light y')
    (hs : ∀ g, g ∣ 420 → same1 x y x' y' g) (t : ℕ) :
    delta x' 1 t + delta y 1 t = delta y' 1 t + delta x 1 t := by
  rw [delta1_decomp x', delta1_decomp y, delta1_decomp y', delta1_decomp x,
    ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro g hg
  have hgd : g ∣ 420 := (mem_filter.mp hg).2
  have he := hs g hgd
  rw [same1, stamp1_eq, stamp1_eq, stamp1_eq, stamp1_eq, enc_plus, enc_plus] at he
  have hinj := enc_inj (fun i _ => slot1_small hx' hy g i) (fun i _ => slot1_small hy' hx g i) he
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  obtain ⟨hp1, hp2⟩ := mem_Icc.mp hp
  by_cases h : g * p ∣ t
  · simp only [if_pos h]
    have e := hinj (p - 1) (by omega)
    rwa [Nat.sub_add_cancel hp1] at e
  · simp [h]

private abbrev matchesAt (x y : Bank) (g : ℕ) :=
  stamp x g + imageRow (row g) 1 = stamp y g + imageRow (row g) 0

private structure Certificate (x y : Bank) : Prop where
  pos : light x
  neg : light y
  xok : atBank x off = 0
  yok : atBank y off = 0
  eqn : ∀ g, g ∣ 420 → matchesAt row x y g

private lemma slot_small {xs : Bank} (hx : light xs) (y g b i : ℕ) (hi : i < limitQ) :
    atBank xs (slot g (i+1)) + (i+1)*digit y (i+1-b) < B := by
  have ht := ((linearB xs).mono (f := slot g (i+1)) (g := height)
    (fun v _ => by unfold slot; split <;> omega)).trans_lt hx
  have hd : digit y (i+1-b) < 4398046511104 := by
    unfold digit; split; decide; exact Nat.mod_lt _ (by decide)
  have hm := Nat.mul_le_mul (show i+1 ≤ limitQ from hi) hd.le
  unfold limitQ at hm
  unfold B
  omega

private lemma slot_eq {x y : Bank} (cert : Certificate row x y)
    (d j q : ℕ) (hq : q ∈ Ioc 0 limitQ) :
    (atBank x (slot (Nat.gcd (d*j) 420) q) : ℝ) - atBank y (slot (Nat.gcd (d*j) 420) q) =
      (q:ℝ) * ((w row d q j:ℝ) - w row d (q-1) j) := by
  let g := Nat.gcd (d*j) 420
  have e := cert.eqn g (Nat.gcd_dvd_right _ _)
  rw [matchesAt, stamp_eq, stamp_eq, image_eq, image_eq, enc_plus, enc_plus] at e
  obtain ⟨hp,hl⟩ := mem_Ioc.mp hq
  have he := enc_inj (slot_small cert.pos (row g) g 1)
    (slot_small cert.neg (row g) g 0) e (q-1) (by omega)
  rw [Nat.sub_add_cancel hp, Nat.sub_zero] at he
  have e' := congrArg (Nat.cast (R := ℝ)) he
  push_cast at e'
  change (atBank x (slot g q) : ℝ) - atBank y (slot g q) =
    (q:ℝ) * ((digit (row g) q:ℝ) - digit (row g) (q-1))
  linarith

private lemma stride_iff (d k j : ℕ) (hk : 0 < k) :
    stride d k ∣ j ↔ k ∣ d*j := by
  have h := Nat.gcd_pos_of_pos_left d hk
  have e : k ∣ d*j ↔ k / k.gcd d ∣ d / k.gcd d * j := by
    symm
    rw [← Nat.mul_dvd_mul_iff_left h, ← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),
      Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
  rw [e]
  exact ⟨fun z => dvd_mul_of_dvd_right z _,(Nat.coprime_div_gcd_div_gcd h).dvd_of_dvd_mul_left⟩

private lemma delta_eq {xs : Bank} (ho : atBank xs off = 0) (d t : ℕ) :
    delta xs d t = ∑ q ∈ Ioc 0 limitQ, if q ∣ t then
      atBank xs (slot (Nat.gcd (d*(t/q)) 420) q) else 0 := by
  let A := linearB xs
  let F (q : ℕ) (v : Atom) := if q ∣ t then slot (Nat.gcd (d*(t/q)) 420) q v else 0
  have he : ∑ q ∈ Ioc 0 limitQ, (if q ∣ t then
      atBank xs (slot (Nat.gcd (d*(t/q)) 420) q) else 0) =
      atBank xs (fun v => ∑ q ∈ Ioc 0 limitQ, F q v) := by
    rw [A.sum]
    apply sum_congr rfl
    intro q _
    by_cases hd : q ∣ t <;> simp [F,hd,A.nil]
  rw [he]
  let H := fun v => ∑ q ∈ Ioc 0 limitQ, F q v
  have ep : ∀ v, legit v → hit d t v ≤ H v + off v ∧ H v ≤ hit d t v + off v := by
    intro v hv
    have hp := bin_pos hv
    by_cases hq : bin v ≤ limitQ
    · have ez : H v = hit d t v := by
        unfold H
        rw [sum_eq_single_of_mem (bin v) (mem_Ioc.mpr ⟨hp,hq⟩)]
        · have eq : period d v ∣ t ↔ bin v ∣ t ∧ v.2.1 ∣ Nat.gcd (d*(t/bin v)) 420 := by
            rw [Nat.dvd_gcd_iff, and_iff_left (dvd_trans hv.2 hv.1), ← stride_iff d _ _ (kp hv)]
            by_cases h : bin v ∣ t
            · rw [and_iff_right h,period]; symm; rw [← Nat.mul_dvd_mul_iff_left hp, Nat.mul_div_cancel' h]
            simp only [h,false_and, iff_false]
            exact fun z => h (dvd_trans (dvd_mul_right _ _) z)
          simp only [F, slot, hit, eq, true_and, ← ite_and]
        intro q _ hn
        simp [F,slot,Ne.symm hn]
      simp [ez,off,hq]
    have ez : H v = 0 := by
      apply sum_eq_zero
      intro q h
      have := mem_Ioc.mp h
      simp [F,slot,show bin v ≠ q by omega]
    rw [ez,off,if_neg hq,hit]
    split <;> omega
  have e₁ := A.mono (f := hit d t) (g := fun v => H v + off v) (fun v h => (ep v h).1)
  have e₂ := A.mono (f := H) (g := fun v => hit d t v + off v) (fun v h => (ep v h).2)
  rw [A.plus,ho,add_zero] at e₁ e₂
  exact le_antisymm e₁ e₂

private def buffer : ℕ := 24635000000
private def goalAt (d t : ℕ) : ℕ :=
  if d == 1 && Nat.ble 4 t && Nat.ble t 15 then S + buffer else S
private def safe (F : ℕ → ℝ) (d n : ℕ) :=
  ∀ j, 2 ≤ j → j ≤ n → (goalAt d j:ℝ) ≤ F j
private def law (x y : Bank) (F : ℕ → ℝ) (d : ℕ) :=
  ∀ t, (F (t+1) - F t) * ((t:ℝ)+1) = (delta x d (t+1):ℝ) - delta y d (t+1)

private def band (F : ℕ → ℝ) (d l c : ℕ) :=
  safe F d l ∧ (c:ℝ) ≤ (F l - S) * ((l:ℝ)+1)
private def block (x y : Bank) (d l h c b : ℕ) : Bool :=
  let r := pulses x d l h * B / (B-1)
  let s := pulses y d l h * B / (B-1)
  maskCheck h c s r && (c + r%B == s%B + b)

private lemma band_step {x y : Bank} {F : ℕ → ℝ} {d l h c b : ℕ}
    (hx : light x) (hy : light y) (step : law x y F d)
    (hl : 420 ∣ l) (hh : 420 ∣ h) (lt : 15 ≤ l) (hp : 0 < h)
    (len : h ≤ 65536) (hc : c ≤ M/2)
    (ok : block x y d l h c b = true) (prev : band F d l c) : band F d (l+h) b := by
  let f (z : Bank) (i : ℕ) := delta z d (l+i+1)
  have bound {z : Bank} (hz : light z) (j : ℕ) (hj : j ≤ h) :
      ∑ i ∈ range j, f z i < M/2 := by
    have e := sum_le_card_nsmul (range j) (f z) (2^53)
      (fun i _ => (delta_small hz _ _).le)
    rw [card_range, smul_eq_mul] at e
    exact e.trans_lt ((Nat.mul_le_mul_right _ (hj.trans len)).trans_lt (by decide))
  have eq {z : Bank} (hz : light z) : pulses z d l h * B / (B-1) = enc h (pref (f z)) := by
    rw [pulses_eq hz d l h hl hh]
    exact enc_pref h (f z) ((bound hz h le_rfl).trans (by decide))
  have bd {z : Bank} (hz : light z) : ∀ i < h, pref (f z) i < M/2 :=
    fun i hi => bound hz (i+1) hi
  have endpoint {z : Bank} (hz : light z) : enc h (pref (f z)) % B = pref (f z) (h-1) := by
    rw [← Nat.sub_add_cancel hp, enc_succ, add_comm, Nat.add_mul_mod_self_right,
      Nat.add_sub_cancel, Nat.mod_eq_of_lt ((bd hz _ (by omega)).trans (by decide))]
  simp only [block, eq hx, eq hy, Bool.and_eq_true, endpoint hx, endpoint hy, beq_iff_eq] at ok
  have le := mask_spec hc (bd hy) (bd hx) ok.1
  let G (n : ℕ) : ℝ := c + ((∑ i ∈ range n, f x i : ℕ):ℝ) - (∑ i ∈ range n, f y i : ℕ)
  have hG (n : ℕ) (hn : n ≤ h) : 0 ≤ G n := by
    cases n with
    | zero => simp [G]
    | succ n =>
      apply sub_nonneg.mpr
      exact_mod_cast le n hn
  have H (n : ℕ) (hn : n ≤ h) :
      (S:ℝ) ≤ F (l+n) ∧ G n ≤ (F (l+n) - S) * (((l+n:ℕ):ℝ)+1) := by
    induction n with
    | zero =>
      have h₀ := prev.2
      have ht : (S:ℝ) ≤ F l := by
        by_contra! h'
        have := mul_neg_of_neg_of_pos (sub_neg.mpr h') (by positivity : (0:ℝ) < l+1)
        linarith [Nat.cast_nonneg (α := ℝ) c]
      simpa [G] using And.intro ht h₀
    | succ n ih =>
      obtain ⟨_, hi⟩ := ih (by omega)
      have e : G (n+1) = G n + (delta x d (l+n+1):ℝ) - delta y d (l+n+1) := by
        simp only [G,sum_range_succ, f,Nat.cast_add]
        ring
      have h₁ : G (n+1) ≤ (F (l+n+1)-S) * (((l+n:ℕ):ℝ)+1) := by
        linarith [step (l+n)]
      have h₂ : (S:ℝ) ≤ F (l+n+1) := by
        by_contra! h'
        have := mul_neg_of_neg_of_pos (sub_neg.mpr h') (by positivity : (0:ℝ) < (l+n:ℕ)+1)
        linarith [hG _ hn]
      rw [← Nat.add_assoc, Nat.cast_add_one]
      exact ⟨h₂,by linarith⟩
  constructor
  · intro j hj hu
    by_cases hj' : j ≤ l
    · exact prev.1 _ hj hj'
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge hj')
    have eg : goalAt d (l+n) = S := by simp [goalAt,Nat.ble_eq,show ¬l+n ≤ 15 by omega]
    rw [eg]
    exact (H n (by omega)).1
  have eb : G h = b := by
    unfold G
    apply sub_eq_iff_eq_add.mpr
    rw [add_comm (b:ℝ)]
    have := ok.2
    unfold pref at this
    rw [Nat.sub_add_cancel hp] at this
    exact_mod_cast this
  rw [← eb]
  exact (H h le_rfl).2


private def fastBand (x y : Tree) (l n a b : ℕ) :=
  let r := evalTree l n x * B / (B-1)
  let s := evalTree l n y * B / (B-1)
  (l%420 == 0) && (n%420 == 0) && Nat.ble 15 l && Nat.ble 1 n &&
    Nat.ble n 65536 && Nat.ble a (M/2) && (maskCheck n a s r && (a + r%B == s%B + b))

private lemma fast_eq {x y : Tree} {l n a b : ℕ}
    (hx : light (flatTree x)) (hy : light (flatTree y))
    (vx : treeOK 1 x = true) (vy : treeOK 1 y = true)
    (ok : fastBand x y l n a b = true) : block (flatTree x) (flatTree y) 1 l n a b = true ∧
      420 ∣ l ∧ 420 ∣ n ∧ 15 ≤ l ∧ 0 < n ∧ n ≤ 65536 ∧ a ≤ M/2 := by
  simp only [fastBand,Bool.and_eq_true,beq_iff_eq,Nat.ble_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨hl,hh⟩,ht⟩,hp⟩,hn⟩,hc⟩,ok⟩ := ok
  have hl' := Nat.dvd_of_mod_eq_zero hl
  have hh' := Nat.dvd_of_mod_eq_zero hh
  rw [evalTree_root vx hx hl' hh', evalTree_root vy hy hl' hh',
    ← pulses_eq hx 1 l n hl' hh', ← pulses_eq hy 1 l n hl' hh'] at ok
  refine ⟨?_, hl',hh',ht,hp,hn,hc⟩
  simpa only [block, Bool.and_eq_true,beq_iff_eq] using ok

private def testAt (d t u v : ℕ) : Bool :=
  Nat.ble t 1 || Nat.ble (Nat.add (Nat.add (Nat.mul 4096 (goalAt d t)) t) v) u

private def walk (d : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × Bool)
    (fun _ t x y u v =>
      let a := Nat.add u (Nat.div (Nat.mul 4096 x) (Nat.succ t))
      let b := Nat.add v (Nat.div (Nat.mul 4096 y) (Nat.succ t))
      (a,b,testAt d (Nat.succ t) a b))
    (fun k w n t x y u v =>
      let a := Nat.shiftLeft 1 k
      if Nat.ble n a then w n t x y u v else
      let m := Nat.sub n a
      let b := Nat.mul 72 m
      let z := w a t (Nat.shiftRight x b) (Nat.shiftRight y b) u v
      let r := w m (Nat.add t a) (Nat.mod x (Nat.shiftLeft 1 b))
        (Nat.mod y (Nat.shiftLeft 1 b)) z.1 z.2.1
      (r.1,r.2.1,z.2.2 && r.2.2))

private def scan (x y : Bank) (d n l u : ℕ) :=
  walk d 16 n l (pulses x d l n) (pulses y d l n) u 0

private def fastScan (x y : Tree) (n l u : ℕ) :=
  walk 1 16 n l (evalTree l n x) (evalTree l n y) u 0

private lemma fast_scan_eq {x y : Tree} {n l u : ℕ}
    (hx : light (flatTree x)) (hy : light (flatTree y))
    (vx : treeOK 1 x = true) (vy : treeOK 1 y = true)
    (hl : 420 ∣ l) (hn : 420 ∣ n) :
    fastScan x y n l u = scan (flatTree x) (flatTree y) 1 n l u := by
  unfold fastScan scan
  rw [evalTree_root vx hx hl hn, evalTree_root vy hy hl hn,
    ← pulses_eq hx 1 l n hl hn, ← pulses_eq hy 1 l n hl hn]

private def tracks (F : ℕ → ℝ) (l u v : ℕ) :=
  (u:ℝ)-v-l ≤ 4096 * F l

private lemma tracks_step {x y : Bank} {F : ℕ → ℝ} {d l u v : ℕ}
    (step : law x y F d) (h : tracks F l u v) :
    tracks F (l+1) (u + 4096*delta x d (l+1)/(l+1)) (v + 4096*delta y d (l+1)/(l+1)) := by
  have i := step l
  have hp : 0 < (l:ℝ)+1 := by positivity
  rw [← eq_div_iff hp.ne', sub_div] at i
  have r := (round_div (4096*delta x d (l+1)) (l+1) (by omega)).1
  have s := (round_div (4096*delta y d (l+1)) (l+1) (by omega)).2
  unfold tracks at *
  push_cast at *
  rw [mul_div_assoc] at r s
  linarith

private lemma cut_enc (a m : ℕ) (f : ℕ → ℕ) (hf : ∀ i, f i < B) :
    enc (a+m) f >>> (72*m) = enc a f ∧
    enc (a+m) f % (1 <<< (72*m)) = enc m (fun i => f (a+i)) := by
  rw [shiftB, one_mul, Nat.shiftRight_eq_div_pow, pow_mul, enc_add]
  have e : enc m (fun i => f (a+i)) < B^m := enc_lt (fun i _ => hf _)
  change (_ / B^m = _) ∧ _
  rw [Nat.mul_comm (enc a _), Nat.mul_add_div (by omega), Nat.div_eq_of_lt e, add_zero,
    Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt e]
  exact ⟨rfl,rfl⟩

private lemma walk_succ (d k n l x y u v : ℕ) :
    walk d (k+1) n l x y u v =
      if Nat.ble n (1 <<< k) then walk d k n l x y u v else
        let a := 1 <<< k
        let m := n-a
        let b := 72*m
        let z := walk d k a l (x >>> b) (y >>> b) u v
        let r := walk d k m (l+a) (x % (1 <<< b)) (y % (1 <<< b)) z.1 z.2.1
        (r.1,r.2.1,z.2.2 && r.2.2) := by rfl

private lemma walk_spec {x y : Bank} {F : ℕ → ℝ} {d : ℕ} (hx : light x) (hy : light y)
    (step : law x y F d) (k n l u v : ℕ) (hn : 0 < n) (hu : n ≤ 2^k) (h : tracks F l u v) :
    let z := walk d k n l (enc n fun i => delta x d (l+i+1))
      (enc n fun i => delta y d (l+i+1)) u v
    tracks F (l+n) z.1 z.2.1 ∧ (z.2.2 = true → ∀ t, l < t → t ≤ l+n →
      ∃ b c, tracks F t b c ∧ testAt d t b c = true) := by
  induction k generalizing n l u v with
  | zero =>
    obtain rfl : n = 1 := by simp at hu; omega
    simp [walk,enc]
    exact ⟨tracks_step step h, fun he t ht hu => by
      obtain rfl : t = l+1 := by omega
      exact ⟨_,_,tracks_step step h,he⟩⟩
  | succ k ih =>
    rw [walk_succ,Nat.shiftLeft_eq 1,one_mul]
    simp only [Nat.ble_eq]
    split
    · rename_i he
      exact ih n l u v hn he h
    rename_i he
    let m := n-2^k
    have hm : 0 < m := by unfold m; omega
    have ha : m ≤ 2^k := by unfold m; rw [pow_succ] at hu; omega
    have en : n = 2^k+m := by unfold m; omega
    have cut {p : Bank} (hp : light p) := cut_enc (2^k) m
      (fun i => delta p d (l+i+1)) (fun i => (delta_small hp _ _).trans (by decide))
    have h₁ := ih (2^k) l u v (by positivity) le_rfl h
    have h₂ := ih m _ _ _ hm ha h₁.1
    rw [en,Nat.add_sub_cancel_left]
    simp only [(cut hx).1,(cut hx).2,(cut hy).1,(cut hy).2,← Nat.add_assoc,Bool.and_eq_true]
    refine ⟨h₂.1, fun ok t ht ht' => ?_⟩
    by_cases e : t ≤ l+2^k
    · exact h₁.2 ok.1 t ht e
    exact h₂.2 ok.2 t (by omega) ht'

private def checked (F : ℕ → ℝ) (d l u : ℕ) := safe F d l ∧ tracks F l u 0
private lemma scan_step {x y : Bank} {F : ℕ → ℝ} {d l n u a b r : ℕ}
    (hx : light x) (hy : light y) (step : law x y F d)
    (hl : 420 ∣ l) (hh : 420 ∣ n) (hp : 0 < n) (hn : n ≤ 65536)
    (hr : a = r+b) (ok : scan x y d n l u = (a,b,true))
    (prev : checked F d l u) : checked F d (l+n) r := by
  rw [scan, pulses_eq hx _ _ _ hl hh, pulses_eq hy _ _ _ hl hh] at ok
  have e := walk_spec hx hy step 16 n l u 0 hp hn prev.2
  rw [ok] at e
  constructor
  · intro j hj hj'
    by_cases he : j ≤ l
    · exact prev.1 j hj he
    obtain ⟨p,q,h,t⟩ := e.2 rfl j (by omega) hj'
    simp only [testAt,Bool.or_eq_true,Nat.ble_eq,show ¬ j ≤ 1 by omega,false_or] at t
    have ht : 4096 * (goalAt d j:ℝ) + j + q ≤ p := by exact_mod_cast t
    unfold tracks at h
    linarith
  have h := e.1
  change tracks F (l+n) a b at h
  rw [hr] at h
  simp only [tracks,Nat.cast_add,Nat.cast_zero] at h ⊢
  linarith

private lemma to_band {F : ℕ → ℝ} {d l u b : ℕ} (h : checked F d l u)
    (e : 4096*b+(4096*S+l)*(l+1) ≤ u*(l+1)) : band F d l b := by
  have he : 4096*(b:ℝ) + (4096*S+l)*((l:ℝ)+1) ≤ u*((l:ℝ)+1) := by exact_mod_cast e
  have hu := h.2
  unfold tracks at hu
  push_cast at hu
  exact ⟨h.1,by linarith [mul_le_mul_of_nonneg_right hu (by positivity : (0:ℝ) ≤ l+1)]⟩

private lemma inc {x y : Bank} (cert : Certificate row x y) (d t : ℕ) :
    (pot row d (t+1) - pot row d t) * ((t:ℝ)+1) =
      (delta x d (t+1):ℝ) - delta y d (t+1) := by
  rw [pot, pot, ← sum_sub_distrib, sum_mul, delta_eq cert.xok, delta_eq cert.yok,
    Nat.cast_sum, Nat.cast_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro q hq
  have h := (mem_Ioc.mp hq).1
  by_cases hd : q ∣ t+1
  · rw [if_pos hd,if_pos hd, slot_eq row cert d _ _ hq, Nat.succ_div, if_pos hd]
    have he := Nat.mul_div_cancel' hd
    rw [Nat.succ_div, if_pos hd] at he
    have he' := congrArg (Nat.cast (R := ℝ)) he
    rw [Nat.cast_mul,Nat.cast_add_one t] at he'
    rw [← he']
    simp only [piece,mass,sum_Ioc_succ_top (Nat.zero_le _)]
    have hz : (↑(t/q+1:ℕ):ℝ) ≠ 0 := by positivity
    field_simp
    ring
  simp [hd,Nat.succ_div]

private lemma inc1 {x y x' y' : Bank} (cert : Certificate row x y)
    (hx' : light x') (hy' : light y')
    (hs : ∀ g, g ∣ 420 → same1 x y x' y' g) :
    law x' y' (pot row 1) 1 := by
  intro t
  have e := delta1_same cert.pos cert.neg hx' hy' hs (t + 1)
  have e' : (delta x' 1 (t + 1) : ℝ) + delta y 1 (t + 1) =
      delta y' 1 (t + 1) + delta x 1 (t + 1) := by exact_mod_cast e
  linarith [inc row cert 1 t]

private lemma initial (d : ℕ) : checked (pot row d) d 0 0 := by
  refine ⟨fun j hj hj' => by omega, ?_⟩
  simp [tracks,pot,piece,mass]

private lemma tail_cover {d h x : ℕ} (hd : d ∣ 420) (hh : 0 < h) (hx : h ≤ x)
    {u e : ℕ} (hl : lower row d = u) (he : budget row d = e)
    (ok : (per d*S*h+e)*T ≤ u*h) : (S:ℝ) ≤ pot row d x := by
  have hp : 0 < per d := Nat.div_pos (Nat.le_of_dvd (by decide) hd) (gp hd)
  have ht : (0:ℝ) < T := by unfold T; norm_num
  have hh' : (0:ℝ) < h := by positivity
  have hl' := (level_bounds row d).1
  rw [hl] at hl'
  have h₁ : ((per d:ℝ)*S*h+e)*T ≤ (u:ℝ)*h := by exact_mod_cast ok
  have h₂ : (per d:ℝ)*S*h+e ≤ level row d*h := by
    apply le_of_mul_le_mul_right _ ht
    linarith [mul_le_mul_of_nonneg_right hl' hh'.le]
  have h₃ : (per d:ℝ)*S + e/(h:ℝ) ≤ level row d := by
    rw [add_comm, ← le_sub_iff_add_le, div_le_iff₀ hh']
    linarith
  have hb := (abs_le.mp (discrepancy row hd (hh.trans_le hx))).1
  rw [he] at hb
  have hk : (e:ℝ)/x ≤ e/(h:ℝ) := by gcongr
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < per d by positivity)
  linarith

private lemma establish {d h u e : ℕ} (hd : d ∣ 420) (hh : 15 ≤ h)
    (hl : lower row d = u) (he : budget row d = e) (ok : (per d*S*h+e)*T ≤ u*h)
    (fin : safe (pot row d) d h) : ∀ j, 2 ≤ j → (goalAt d j:ℝ) ≤ pot row d j := by
  intro j hj
  by_cases h' : j ≤ h
  · exact fin _ hj h'
  rw [show goalAt d j = S by simp [goalAt,Nat.ble_eq,show ¬ j ≤ 15 by omega]]
  exact tail_cover row hd (by omega) (by omega : h ≤ j) hl he ok

private lemma combine {f : ℕ → ℕ} {l m a b : ℕ} (h : total f l = a)
    (k : total (fun i => f (l+i)) m = b) : total f (l+m) = a+b := by
  rw [← h,← k]
  clear h k
  induction m with
  | zero => rfl
  | succ m ih =>
    have hs (g : ℕ → ℕ) (n : ℕ) : total g (n+1) = total g n + g (n+1) := rfl
    rw [← Nat.add_assoc,hs,hs _ m,ih,add_assoc,add_assoc]

private def pass (x y : Bank) (d l n a b : ℕ) : Bool :=
  (l%420 == 0) && (n%420 == 0) && Nat.ble 15 l && Nat.ble 1 n &&
    Nat.ble n 65536 && Nat.ble a (M/2) && block x y d l n a b

private lemma keep {x y : Bank} {d l n a b : ℕ} (cert : Certificate row x y)
    (ok : pass x y d l n a b = true) :
    band (pot row d) d l a → band (pot row d) d (l+n) b := by
  simp only [pass,Bool.and_eq_true,beq_iff_eq,Nat.ble_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨hl,hh⟩,ht⟩,hp⟩,hn⟩,hc⟩,ok⟩ := ok
  exact band_step cert.pos cert.neg (inc row cert d) (Nat.dvd_of_mod_eq_zero hl)
    (Nat.dvd_of_mod_eq_zero hh) ht hp hn hc ok

private lemma cover {x y : Bank} {d l n u a b r : ℕ} (cert : Certificate row x y)
    (ok : scan x y d n l u = (a,b,true)) (e : 420 ∣ l ∧ 420 ∣ n ∧ 0 < n ∧ n ≤ 65536 ∧ a = r+b) :
    checked (pot row d) d l u → checked (pot row d) d (l+n) r := by
  obtain ⟨hl,hh,hp,hn,hr⟩ := e
  exact scan_step cert.pos cert.neg (inc row cert d) hl hh hp hn hr ok

private noncomputable def W (d q : ℕ) := (digit (row d) q:ℝ) / S
private noncomputable def eps := level row 1 / (420 * (S:ℝ)) - 1

private lemma scaled (d t : ℕ) :
    ∑ j ∈ Icc 1 (t/2), W row (Nat.gcd (d*j) 420) (t/j) / j = pot row d t / S := by
  rw [pot_eq,div_eq_mul_inv, sum_mul]
  apply sum_congr rfl
  intro j _
  unfold W w cell
  ring

private lemma conclude
    (good : ∀ d, d ∣ 420 → ∀ j, 2 ≤ j → (goalAt d j:ℝ) ≤ pot row d j)
    {lo hi e : ℕ} (l : lower row 1 = lo) (u : upper row 1 = hi)
    (hb : budget row 1 = e)
    (ok : 1000349939 * (420*S*T) < 1000000000 * lo ∧
      1000000000 * hi < 1000349940 * (420*S*T) ∧ e ≤ 2942 * (420*S))
    (buf : ∀ q : ℕ, 4 ≤ q → q < 16 → buffer ≤ digit (row 1) q) :
    OMA.R_Erdos542_erdos_542_variants_only_two_R3_H4_R2.H3 := by
  have hs : (0:ℝ) < S := by unfold S; norm_num
  have ht : (0:ℝ) < T := by unfold T; norm_num
  have hb' : (22405/1000000:ℝ)*S ≤ buffer := by norm_num [S,buffer]
  have hv := level_bounds row 1
  rw [l,u] at hv
  have h₁ : 1000349939 * (420*(S:ℝ)*T) < 1000000000 * (lo:ℝ) := by exact_mod_cast ok.1
  have h₂ : 1000000000 * (hi:ℝ) < 1000349940 * (420*(S:ℝ)*T) := by exact_mod_cast ok.2.1
  refine ⟨W row,eps row,fun _ _ => by unfold W; positivity,?_,?_,?_,?_,?_⟩
  · rw [eps,lt_sub_iff_add_lt,lt_div_iff₀ (by positivity)]
    apply lt_of_mul_lt_mul_left _ ht.le
    linarith
  · rw [eps,sub_lt_iff_lt_add,div_lt_iff₀ (by positivity)]
    apply lt_of_mul_lt_mul_left _ ht.le
    linarith
  · intro d hd x hx
    rw [scaled,le_div_iff₀ hs, one_mul]
    have := good d hd x hx
    unfold goalAt at this
    split at this <;> push_cast at this <;> linarith [Nat.cast_nonneg (α := ℝ) buffer]
  · intro q hq hq'
    have h := good 1 (by decide) q (by omega)
    rw [show goalAt 1 q = S+buffer by simp [goalAt,Nat.ble_eq,hq,show q ≤ 15 by omega],Nat.cast_add] at h
    have hw : (buffer:ℝ) ≤ digit (row 1) q := by exact_mod_cast buf q hq hq'
    have eq := scaled row 1 q
    simp only [one_mul] at eq
    rw [eq, W, le_div_iff₀ hs, le_div_iff₀ hs]
    constructor <;> linarith
  · intro x hx
    have eq := scaled row 1 x
    simp only [one_mul] at eq
    have h := discrepancy row (by decide : 1 ∣ 420) (by omega : 0 < x)
    rw [hb, show per 1 = 420 from rfl,Nat.cast_ofNat] at h
    have he : (e:ℝ) ≤ 2942 * (420*(S:ℝ)) := by exact_mod_cast ok.2.2
    rw [eq,eps,show 1 + (level row 1 / (420*(S:ℝ)) - 1) = level row 1 / (420*(S:ℝ)) by ring,
      show pot row 1 x / (S:ℝ) - level row 1 / (420*(S:ℝ)) =
        (420*pot row 1 x - level row 1)/(420*S) by field_simp,
      abs_div,abs_of_pos (by positivity : (0:ℝ) < 420*S),div_le_iff₀ (by positivity)]
    refine h.trans ?_
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right he (by positivity)


-- Integer table and the two lists of weighted jumps, grouped by gcd of the period with 420.
private def table (g : ℕ) : ℕ :=
  if g == 1 then
    (0x38c776a4d80e31dda93604fb90ec31805bc6607910b4fae551e42d3eb95479016f1981e4405bc6607910c19c4374b815dcf920ce05773e4833815dcf920ce016f1981e4405bc660791400000406cd00000101b3 <<< 84) +
    (0x4b94b997ac0ff5246266 <<< 840) +
    (0x311ea8d9802293dd64d051d6d72ba8197d3ad60f <<< 1008) +
    (0x2373ba12a408dcee84a9016c513e258000000000003a909163a40ea42458e903a909163a40ea42458e9 <<< 1260) +
    (0xb216437ba <<< 1890) +
    (0x234f72e5c408d3dcb97100f54eec944000437ec9b011e6896c680479a25b1a013aa5a0c4404ea968311035c8e483100ffddbd00e <<< 2016) +
    (0x13522f420015121b8b601cc0f1280407303c4a0100853151e3c0214c5478f005bf92f0dc016fe4bc3700719145c0c01c6451703007957acd6800000000000053735e2100187c25a490208bdbc0680822f6f01a <<< 2520) +
    (0xc078c28c80301e30a3200d06ebd10c0341baf4430059f2b672c0167cad9cb00310ba41f800c42e907e01ae1199b6c06b84666db0001950a560000654295801913124e200644c4938800994f06d8802653c1b62 <<< 3276) +
    (0x3101ad38800c406b4e2013d98c342c04f6630d0b00000000000008e1bf94b013938e561804e4e395860145e17fee0051785ffb80145e17fee0051785ffb8015a445b4d00569116d3400d45415074035150541d00e5fe8bd140432c01e1f01bd168107c06db5f903601b6d7e40d806db5f903601034cf4150040d33d054000000000000259f31005014a7a0cc580529e83316 <<< 4032) +
    (0xd9f5d4d6c0367d7535b00d8392cbec0360e4b2fb00d8392cbec01934e559e013a4af0bb004e92bc2ec0108a4ed6e8042293b5ba0065694f5d40195a53d750065694f5d40195a53d75 <<< 5292) +
    (0x136aed9c200d885ff0d4036217fc35003cb23388000f2c8ce20 <<< 5964) +
    (0xbf64ac68002fd92b1a00095620c13c00f36e25e3 <<< 6468) +
    (0x2a9de143c00aa77850f <<< 6804) +
    (0x13c4c3820804f130e08201e534782180794d1e08600e556bb20c03955aec8300e70bb9208039994035700ee348652803b8d2194a00ee348652803b8d2194a00ee348652803b8d2194a005117bc9dc01445ef277000000000000072ed68a00097b4d9ed8025ed367b60061e1e7ddc00e33707d20038cdc1f4800e33707d200415747f4001055d1fd0 <<< 7140) +
    (0xf7126f7c005d8a395b000b2545b6c002abdd1f6000aaf747d8002abdd1f6001d298f0e00120fe99ce00a0ff4f8100283fd3e04002facc2ae400beb30ab900c8cbdd99c03232f766700cfb906b14033ee41ac5006a3f1cd4c01a8fc7353004e0212d700138084b5c00ed13795e40353162cf700b4a56afd402d295abf50156dd2ecb8055b74bb2e01269b06db8049a6c1b6e <<< 8316) +
    (0x6544d4640029b81940 <<< 9660) +
    (0x66a6105b4019a98416d0066a6105b4019a98416d0066a6105b4019a98416d0066a6105b401ba53762a00e7a814e54039ea0539500a05303af802814c0ebe00a05303af802814c0ebe00a05303af802814c0ebe00a05303af8021735a913008bd207ad0022f481eb400a54a19fdc02952867f7000adea944c002b7aa513 <<< 9996) +
    (0x30c8bb50000c322ed400030c8bb50000c322ed4 <<< 11088) +
    (0x53e292598014f8a49660053e292598014f8a49660053e292598015a3a14a90053e292598014f8a4966005abef0de0016afbc378007e5ecb40001d40ea65000ace37666c02b38dd99b00b14fb8bcc02c53ee2f3009a656cc2c026995b30b009a656cc2c026995b30b00fee95a4f0039a92789100cd2f7c8100334bdf2040079701dfe001e5c077f8002c922ee3400b248bb8d002c922ee3400b248bb8d003137c5988013dff1d1500b07d61e1802c1f58786009af066138026bc1984e00610f803c001843e00f000502ed8c980140bb6326001455de2140051577885000103aedf800040ebb7e006d84884e400e97c1b3f0006c83b474001b20ed1d0074bdecad802806a8d0100a01aa340402806a8d0100a255e321c0289578c8700a75d40170029d75005c007ccad93ac01f32b64eb002775838f80153a86cd6000000000000014ae81e900052ba07a40014ae81e900052ba07a40014ae81e900008db03c4000236c0f10035b71e38800d6dc78e2001df86a8e800000000000074477dd9001d11df764005eaf67260017abd9c98 <<< 11340) +
    (0x3438bdfc400d0e2f7f10057d47e80c0144c5ab9d008763a06c8021d8e81b20060fb138300183ec4e0c00483ce68980120f39a26004c05bda64018b7c35b000a0e9e31fc03041c27e60041182b794012781c0c50096dfe0c0c025b7f83030096dfe0c0c025b7f830300a60818f5c02982063d700a60818f5c028a5dca79005de2f22e801778bc8ba004c44f1030013113c40c0010d75f094005348b05c0000e1648500003859214000652d004800038592140012ff3d000007d06e3dd004d1e67ff80134799ffe001a592c32c006964b0cb006452c6d4c01bd87ee5b007381e8e9c01ce07a3a7007381e8e9c01ce07a3a7006948245500189af174200080313eac00200c4fab <<< 14616) else
  if g == 2 then
    (0x400000406ce0000020366 <<< 84) +
    (0x1fea48c4cb <<< 378) +
    (0x45df7493001177dd24c <<< 504) +
    (0x10afb4732 <<< 882) +
    (0x129512737 <<< 2604) +
    (0x91ba745c3 <<< 2940) +
    (0x10d4df70400000000000044de0a91d <<< 3360) +
    (0x90e34f5ad <<< 4116) +
    (0x1eca372ac0092a27b8700994551e74015e521cdb0057948736c017372e3df00d32881fb802eb2fab97006f81a5b7c01b32a6eb50045802947c011600a51f00be6a6fa900153c4fd4000cec1aa60c033b06a98300cec1aa60c033b06a983008588fb900021623ee40010220d51e0041eee6a140107bb9a85000659b306d001966cc1b40000000000006aa99fb54018518af5f00c603ecc24032f2f8ad60062a3eb9fc001314f747008751fe140028e778de000a39de3780022fbb4b52003e0e068480169c9ec62008c2443614022a231f9200c9f23fcf40327c8ff3d0151e9c0e000127a3c20700d303b8468034c0ee11a00d303b8468034c0ee11a00de72a20180379ca8806016b153e93805471025ec0144629597405118a565d01c8fbd9cd406adf92d53023bd88449409095f578301fde30878008190c78660299343231809eebb907f01f60451fc00689d5210901a2754842406a4c68f8f011330e47a4029bc1960b0024e3638ac00aeffe939002bbffa4e400b415cf8300c70c6a898036363be71008f3460c70023cd1831c006e70b0c5001d645fc64 <<< 8610) +
    (0xe8d419d7003a350675c01204fd042004b35d2f3c012ce3e779 <<< 12096) +
    (0x3483d5a8000e4d4e3810098795d0c40242df9c4a0090b7e7128033011f2940122e53145403c03f038b0096880edf4025a203b7d0096880edf4026d932c550087cb04e8c01aca36b01000552c4bcc002900d8a3 <<< 12474) +
    (0xba76a915006d2c7d7dc01f08b9ec3008e0efd73c02280ac79b0085afdf8740292fe5316002da33b9ac0223a75242008d03dbbcc02340f6ef3008d03dbbcc027198b0550089e2d8698039ada6f7000cd50979e402acfc1f80007aa3765b403621e5c0000c53554240048e8ff8c80127e27028c049f89c0a30116cf642a00528f15188014a3c54620043dbffbed00d9d0f198c025637b29200958deca4803db27c04100b977f9ca8031efc27c100cc2484988033092126200cc248498804bc8efbf701312a1ebb804c4a87aee011f41d9f50047d0767d40123c2f31c00346a8356700861daf7800118c8fdb00046323f6c00118c8fdb0 <<< 13440) +
    (0x146dce48f001a4c89e48016b09330b005e72cc22c02c3f32caf00b0fccb2bc02fb4129e100c28a60948030a29825200cf9f4050401dff566da009c13f25a00330e7963e00cc39e58f802a343921300ac9ec0b980235887ffc000d73417e8018c0682fa0066d9af820019b66be08005236d94800278fe097e00751c1185c00915f2c640014b8c01fc000fb46d9a00000000000015f6644a50045c66b638003dfb3dc1 <<< 15540) else
  if g == 3 then
    (0x2a9598fba1400000406cd4f9e4836d4 <<< 84) +
    (0xaaaaab5678102093193e <<< 336) +
    (0x1a1f7c665c0687df1997 <<< 504) +
    (0xaddea550 <<< 882) +
    (0x1cbed1489400ad9b08c5 <<< 1008) +
    (0x73cef3361 <<< 1386) +
    (0x14d7e121 <<< 1890) +
    (0x5ec7f6d48017b1fdb52 <<< 2016) +
    (0x2f68dfeb400bda37fad <<< 5712) +
    (0x14a32c617 <<< 6888) +
    (0x3071d783 <<< 7644) +
    (0xaea6a322 <<< 7896) +
    (0x580fae33 <<< 8148) +
    (0x13100a250 <<< 8526) +
    (0x6664876e80196ce88aa <<< 9408) +
    (0x1e2c895bf <<< 10248) +
    (0x1b03af14a00a2ab38d7c026826629300a943735a802a50dcd6a007ce01be8801bdf7202d0075b50c9380318e5401b00f4273cc0c029189c5a6007924cc22c01e493308b0060b0a44d40182c29135 <<< 11172) +
    (0x16badacfa0049fca5b7c0000000000003ea0c89cc025fefcced00438730350019ff8e7960062daedb28005c4de214 <<< 11928) +
    (0x25a1b4f7c0023a6bd8f <<< 12390) +
    (0x3a794fae402becc951400afb32545001bc3a600a006f0e98028013a6922290042893ce94010a24f3a5 <<< 12642) +
    (0x99e5d8af002765171dc00cf83b3d80000babade00002eaeb780028e9f9d5c00a8174f530000000000000126e8934 <<< 13356) +
    (0x9c10c11600283e549e400a0f95279 <<< 13860) +
    (0xc7f55bf20031fd56fc800c7f55bf20031fd56fc800a2b39650000a6356888016355e838004a0c4f0b80128313c2e00166f9108c0059be442300166f9108c0031c165f6 <<< 14112) +
    (0x1a337b7ea00774db40a00195af1f710067294f804018cedfa92005136d949000379d9209005a82acfcc02b47bef000097d147580019e60b5610039c6c643000e71b190c0000000000000bb47188b002fe3ba93400bf8eea4d008abe58fb00080f8bac400203e2eb10007b024af7001268b38f80000000000006685f7518019a17dd4600777c7469400efc6ad0a <<< 14742) +
    (0x14a113d87 <<< 15960) +
    (0x115014e2a <<< 16128) +
    (0x22a673ffc008a99cfff0047415f19400ab16c726 <<< 16296) +
    (0x8df94bb500a891c066802b3ae94d400aceba535002b3ae94d4007d7172ba8020a1ca5e5 <<< 16548) else
  if g == 4 then
    (0x400000406ce0000020366 <<< 84) +
    (0x6598cec89 <<< 252) +
    (0x266ef78d43 <<< 378) +
    (0x28e712534 <<< 882) +
    (0x338c991c0256f6981b0095bda606c0256f6981b0095bda606c01e82406a1008c95cb7a401a8275fca0063033b2080125578c590084850259001f7f46d72008b371b9240137e77fbf <<< 8526) +
    (0xad16fd2d <<< 9534) +
    (0x64d59074003edc431e <<< 9702) +
    (0x6e9bfa63 <<< 9954) +
    (0x8905ad1a0022416b468008905ad1a <<< 10080) +
    (0x6fd2c6ca <<< 10458) +
    (0x54c7116d000000000000073edee3b001cfb7b8ec01bf20f26a006fc83c9a801ec3b2fdc <<< 10584) +
    (0x4c06b6bc014ef4e5d900a064c29bc02965441b800a595106e002ab3b4a0700494c1a1bc00f675861a003d9d61868015a79e44b0096ea9bbd402115d64df0098345976401c74ab7f600805e812d001dbb69b42000000000000015d5bd7f <<< 11256) +
    (0x22e7e46850073a90d48801b35968a700000000000003f756e81000fdd5ba0400c97e55e50001601f8300005807e0c <<< 12096) +
    (0x13a4e590 <<< 12558) +
    (0x20acaf43 <<< 13440) +
    (0xb9927224008d142a260000000000000122f3b8a <<< 13566) +
    (0x1ad84eba001122bfd44017269c39a008176cdd040205db374100c3016fb480058444961 <<< 14070) +
    (0x10d46ca6 <<< 14616) +
    (0x10a39a8f <<< 14784) +
    (0x4171a68000105c69a00000000000000063c4766 <<< 14910) +
    (0x10f03f607 <<< 15204) +
    (0xb013835b <<< 15540) +
    (0x1bbdb0668003b2e06c100000000000021586a0cd00940b87b5c0298b67fa70095809cda002206648140088199205001698a9000003f4e54d7400c0abe192003a16f4b2c00e85bd2cb00861e872640000000000000bb3a8ac80012cb3ea9000e9a59ac800784698d7001e11a635c000f946f72 <<< 15834) else
  if g == 5 then
    (0x9f90ad6b2c315f04db8d03c22469b40221da4835e0aaaaab567818fd0cec7b00000000000100bdecf130649664deec0000000000400000406cd00000101b3 <<< 84) +
    (0x395ef6fdb800c4d853a4 <<< 840) +
    (0x4027edff181511808aeb <<< 1008) +
    (0x23331ae72808ccc6b9ca023331ae7280fb748ede4 <<< 1260) +
    (0x872f2e7f4021cbcb9fd <<< 1512) +
    (0x1e6169a8c <<< 1680) +
    (0x712c8515f <<< 1890) +
    (0x1330534b1c04cc14d2c7004dd785b980000000000013f249620c04fc925883013f249620c04fc92588303610d3d8d40ae053179c <<< 2016) +
    (0x1797a830fc05e5ea0c3f <<< 2520) +
    (0x172f11d0cc05cbc47433003a904b0dc00ea412c37 <<< 2940) +
    (0x16885c22ac0466fee132 <<< 3360) +
    (0x443dd92a0195b0f97ac0656c3e5eb <<< 3528) +
    (0x76108c19001d84230640076108c19 <<< 3822) +
    (0x899527df00000000000004a14f3d64012853cf59 <<< 4032) +
    (0xea9357dc002f3df6222029f4d8b4200b4d9aeffc <<< 4284) +
    (0x4a36361000128d8d84 <<< 4536) +
    (0x4325c5829010c97160a40000000000002600aa9b0008ab5480d <<< 4914) +
    (0xbd0e7e16 <<< 5670) +
    (0x53cc7900 <<< 6048) +
    (0xdefbc03b0037bef00ec0179efda9c <<< 6174) +
    (0x807fd4e1 <<< 6720) +
    (0x1f931b7db000da8e4acc0036a392b3 <<< 7056) +
    (0x922a6883402c5d8361600000000000003b6b3bee00dc8d4752801a185396a <<< 7308) +
    (0x4d0753b60056f7b1dc80163be059b004bd95206c037033a1fb <<< 7644) +
    (0x168008770007626d731c01f712535f00000000000006c25becd <<< 7980) +
    (0x73858ef1 <<< 8274) +
    (0x3e184964001cbf5060400000000000070278bb8c00000000000016593158c0076a504c6 <<< 8400) +
    (0x374e8cdbe00d67e79bd80477822cd20178f80c66005edd041420194f93f77c016d210f84005b4843e10016d210f84 <<< 8820) +
    (0x226bcb7c0 <<< 9324) +
    (0x1e6ae3749 <<< 9534) +
    (0x16a281047 <<< 9660) +
    (0x157a9f864007807fdb300a9909c1a800d701de9b <<< 9786) +
    (0x1a90a65ea00089106588010228293e00000000000007e821977001fa0865dc006ca28eec <<< 10080) +
    (0x18523c4d7003450c06e00124a411070049290441c01cef3e2d200be344d8c003332d655300f49ea0a18027afcb21400a130779e402dac336d5011d95821f001aba41eb9 <<< 10542) +
    (0x12539d9140000000000007e00110e401f5dcbb4600a84c19b2802a13066ca003b56f364402b016709e00c9043b83c032410ee0f006ae15fc18024e55906b007812e3078002a142675008002e3a1001e9e33c5f007a78cf17c02409c35c8000a82625a8002a09896a00148fde138022c759124009c82b78a801b88896c200b1e279658031350c07d008cb4bd0c4021b60a06500416b9ba1801b4c625a10048815175800d0ae448c <<< 11172) +
    (0x1c40239c <<< 12684) +
    (0x53f592cf003adfc4bb0007a6da590 <<< 13062) +
    (0x630e8ced4022f2dba1e0092522466c019846303300587bc59f400c41a9e010018c1eb5580048b1684c0000000000002e159a5ed00abc6e93580189e24d900092a0232b400c8399ff2 <<< 13314) +
    (0x3974ef5b00040cd292c01046b593f00eb2c49eb803658a17d900d96285f640337d6060a00cdf5818280337d6060a00cc3ca9644020bebacc40082faeb310020bebacc4 <<< 13986) +
    (0x9529dfbd0021e02d534008780b54d0007e949b1801348ed5cb <<< 14700) +
    (0x2f45943e000ffaa3bc6804358c345b01529753634050f7c479900f10a4bd0803d447123400f8cec4d4c01a1e751d2008369e1c90019e51693f0039bcdc70800e6f371c2008e740f564027268565500d0324c2d400b855c023002ba27856000b9d513a20036e9c690c00d785bba8008befbb79404b0421ca300ec8d6647c0334a4654a0121260236c04b87f820c012e1fe083005531d9ee9013e92feabc03d18b16a500a5e4f400403fc238e8d00b903cf67802f4200aba00d2d2eb298006c342c5e00755ee5a0401c97e52a200725f94a8800943cf472000da48c80000739770b1 <<< 14994) else
  if g == 6 then
    (0x481049cd0ba0a93aa5a84 <<< 84) +
    (0x1e470c0959 <<< 378) +
    (0x25b28188c <<< 672) +
    (0x414394bca <<< 8232) +
    (0x34a86e5fc014679c5ae0010a4db77800a03de86c00280f7a1b0043c8eae16012ebeeb77c04bafbaddf010e4d5de80044ea81de0 <<< 8400) +
    (0x3eb158a2c007edd5667 <<< 8904) +
    (0x2cf394f44 <<< 9072) +
    (0x45ad1fe9 <<< 9366) +
    (0x844e8f2a0020a1a8b3e00ba335bd7c03392d1b5600b2bcc5e7003c898f746008c84c18f40183612d85008b5dc28a4022d770a290030ee1c27400575fc5bb <<< 9912) +
    (0x9477cf880000000000001582bec4c0166046f4d0000000000000ad89c22c <<< 10500) +
    (0x199f8175a <<< 10878) +
    (0xdb288eb900ad81393040057fb3d0f <<< 11046) +
    (0x1615dc7b400585771ed <<< 11256) +
    (0x16ea28e84005eb3a5750000000000000531ded1c0031e34122000b2a2362b0029f7d5d8400a7df5761001264dd7cc00b18d5dc9 <<< 11592) +
    (0x1ed7ccbe4003fbbeeaf00064d8d6d9000338456ec000000000000470cea2c002407cada501732585b2c05e0a7cfc001612317fb405ab18424801103cefa4403bf730886 <<< 12096) +
    (0x3b6e859040100c17dbf <<< 12936) +
    (0x131dcd158 <<< 13314) +
    (0x7c46a028002dd0e744c01cba738ff <<< 14028) +
    (0x3fe3963bc0000000000005e514c44001110c13d1 <<< 14238) +
    (0x1379f67700046cae432c00b2000e78000000000000060365d63000b7369e9c002dcda7a7 <<< 14574) +
    (0x1f4d17a500000000000007032f19800000000000017cbf4eb800cccec1a68000000000000337331ce401a0a8ca020000000000000583db338004d506ce38020975962600866fa939c0029ac3063 <<< 15078) +
    (0x3a7e35fbc00e9f8d7ef002983c816c02d8040f01007e29417bc0232189a6b00471f7e61c011c7df987 <<< 15960) +
    (0x525550fa4010e33f2da000000000000078cd56ae0060ce11f3001833847cc00000000000003bc8ea7a <<< 16380) +
    (0xe5f50039 <<< 16800) else
  if g == 7 then
    (0x57df4c4c380499ffc7ef0834ba5f2580f0176b18a0f777787094522c2791e2400000406cd1490471a59 <<< 84) +
    (0x56fced1db011dc77766303369e741f4000000000004f4a7d5db813d29f576e <<< 504) +
    (0x1aa00c24d003b7f905ae <<< 840) +
    (0x44bc983f1c0cea280f14 <<< 1008) +
    (0x1de92023e <<< 1386) +
    (0x24a3b9596c0474d818230108a4c2a5009baad346b0203934e94c03158ca42a <<< 1680) +
    (0x8ba914e3c022ea4538f004d6a714dc000000000002617d315180c11977491 <<< 2016) +
    (0x1f5202b89407d480ae25 <<< 2520) +
    (0x2ed5159d401270c98b8 <<< 2688) +
    (0x777e9e13c01bdaa4510 <<< 3360) +
    (0xc1e5603a803533e58db0000000000002c7ac256400f6853ef4c033bad4c92 <<< 3528) +
    (0x2763f7da <<< 3990) +
    (0xbdfaa1d3c00fae930a9 <<< 4368) +
    (0x38973f72c00e25cfdcb <<< 4536) +
    (0x5c89e07c004128762d8 <<< 4830) +
    (0x26f49aa83008598fd6500485324920010934830d40595e786630198356b4e8050c7ea81f01431faa07c050c7ea81f <<< 5040) +
    (0xdc216a82402dc294b8b0000000000000af54ed7e00c265b62a8081b7a30950235d58399408d7560e65022b6e2f1380648996d0a0192265b42804d18b215900b3f9f33f801a1f0b67f <<< 5670) +
    (0x6c02b4f6001876e7c520061db9f14801876e7c52010aa5fa82c04a7a166260129e8598980341548f2100d05523c84049776f35600833e1baa0053bce28330178f8789400318e33dd900c638cf7640318e33dd900c8a4c66f000f36e25e3 <<< 6468) +
    (0x351a7ef600139727c9c <<< 7350) +
    (0x871f3bb8 <<< 7518) +
    (0xa00cfc9e40310c2ab4d <<< 7644) +
    (0x10fea17870082ef96f9803eccb69a1 <<< 7812) +
    (0x6a1665ac <<< 8190) +
    (0x2af6b73a400f63127500000000000001c2aac1510070aab054401c2aac15100660d2bee00262797cc1 <<< 8358) +
    (0x74285d8b00d9c98d9bc05173945920145ce5164806a1e828c10193f07cbe805ee5d558f024d3c5a7b408b39a5409012473a43dc03edc71b2400876c4bb780291ee806c002b83be91402976f29f800b846f00140015c345e1007d03d847c02594d0dae00a669a282c00c65e19fd007831b43400258bcafe200d108bb6f004cb20061901240fa8a2404903ea289009ec8fdcf0027b23f73c <<< 8820) +
    (0x11b834471002f4d9066c02041cc1a600a4962162c029258858b000000000000219cf63a8 <<< 10206) +
    (0xa4bb651b002863689bc0083d5c01b8024551d02400915474090030afbb5a3 <<< 10584) +
    (0xf60c443e <<< 10920) +
    (0x4ba95af2700ec6e8f9f0000000000000424575b84010915d6e10017823f4c800034b057c <<< 11130) +
    (0x1898cd20f <<< 11760) +
    (0x17e773973 <<< 12054) +
    (0xea0799a500000000000010ea0955c00000000000000af11c0700000000000001431afa2 <<< 12180) +
    (0xce10aeb0 <<< 12600) +
    (0x213c65efb00420c469c40151712dd60062392a9e4011dd6cfb3 <<< 13608) +
    (0x205e51499006e5775498018121a36900396ae41e40074289fd60000000000002464d23b200cd846ba600011a17fe00000000000001045e84bc <<< 13902) +
    (0x8e1651bc0000000000000793029c2003d378502401f7ce4f9800bdddc185c02f7770617012990540fc046d218fa700f027fef1c03c09ffbc700a02f1314800000000000005939b02000362aac4c0054715f6200000000000000344b24cc01536108060041ce079380215cd0710004b4f9fa840010d2a95c0000000000000a2347b3a007a566759c0044124af3 <<< 14490) +
    (0x155f8b26 <<< 15792) +
    (0x378bc6c1400f2cc45dd0000000000000a335970d <<< 16086) +
    (0x22e232297c070e088d2401bfd2515c805a7f771c700acbe85a9403c926dc6c00c012a032002c9f37912008c14515b003dc6fe08f <<< 16380) else
  if g == 10 then
    (0x400000406ce0000020366 <<< 84) +
    (0xaaaaab5678094f60bf1a <<< 336) +
    (0x63e545f9c018d57d83f <<< 504) +
    (0xebc62cda6 <<< 2100) +
    (0x287f7ad5 <<< 2772) +
    (0x41cc986b800300d787b <<< 3402) +
    (0x83a6b59e900000000000091ed4977c <<< 3696) +
    (0xb620460c00647edb4900191fb6d2400a24beabd0038c423e5d00e3108f97400000000000064b62c11c0371903646013ce4ae63c05d593d5a0 <<< 8400) +
    (0xee53087ec03e35b099b0078272d38402891a652c <<< 9030) +
    (0x1e29e1281 <<< 9324) +
    (0x6f1e0c7 <<< 9492) +
    (0x17706f6dc0152bf0b86 <<< 9702) +
    (0x36eb925c0000000000001d1f4320e00d6f9f563c03e4ddef68011c8ea524c042f0a33fb00b99d7619c00000000000016d9cbf6400abbd2dc2 <<< 9954) +
    (0x1fc6cd7b300000000000010f78197100c4b889454018ad6ce4d <<< 10626) +
    (0x11c412e0b <<< 10920) +
    (0x47bc69df0016fb572b4006e0b73ae00657b790bb012e2efdbe8023f00d7cf <<< 11340) +
    (0x150987d0 <<< 11718) +
    (0x2e168823f008d8ee8608014c684266004696714100000000000000c3eb8d9001fbb7f0ac0092fed9fd401d381575a0065e5c85740096c400f300374080fe00236b664c1008dad99304043ee1d55300dd54a8db4040e83abfb00de42a00f8035a165d20008ad3874fc022b4e1d3f001c4820df000aac57217004540a09800393610799019bf8dbf64075fda91480212f847ac801797109160070ffefa1c0341977ca3014ad3f378c052750ccdb012a3e2ade403a269ca310000000000001543563b200968f9ba180140a960f0 <<< 11886) +
    (0x5b1e217f00000000000011f63a13d <<< 13860) +
    (0x23e6c5230000000000000ff5a1cac0065d5f21dc01bf5e9ea70021a91a8f400d80c07e3003a490aa2c01283d4f5d0062e5fb41001047574350000000000000617c6ad5 <<< 14196) +
    (0xf6e4c7e2 <<< 14952) +
    (0x1452928a5 <<< 15120) +
    (0xfe188f78402ca63a5e700000000000024d123b8001180cb6104059d762cfe018b377e4440519c7653101424f00b0004973fee190086be03978020f1f6030009089fd8640249d4f6d4009ffc170ac00eff6dc02 <<< 15246) +
    (0x295d59c4000000000000003dbd4db5 <<< 16044) +
    (0x79af055d <<< 16296) +
    (0x7a456f740222bd9cc9 <<< 16422) +
    (0x13a8ff629005d27962340068db7f68 <<< 16716) else
  if g == 12 then
    (0x3467976e3432cc6b6b120000020366 <<< 84) +
    (0x24cbbad1d2 <<< 378) +
    (0x3e7f9d4e <<< 9492) +
    (0x66006668 <<< 10794) +
    (0xe1155ac <<< 11046) +
    (0x237735b42 <<< 11172) +
    (0x5ea30737 <<< 11634) +
    (0x1c5cc4e03 <<< 12096) +
    (0x146c78e7a <<< 12432) +
    (0x44b74373 <<< 12726) +
    (0x8668cc8d <<< 13356) +
    (0xf5b033b8 <<< 13944) +
    (0x10c84925d <<< 14154) +
    (0x470ebdc1 <<< 14532) +
    (0x17f1b90a <<< 14700) +
    (0x2fb6b41b <<< 14826) +
    (0x490dd85f <<< 15204) +
    (0x476dcb8c <<< 15414) +
    (0x389f4079c013dc55406 <<< 15624) +
    (0x46681277 <<< 16044) +
    (0x7ce60c88 <<< 16254) +
    (0x43937c7f <<< 16716) else
  if g == 14 then
    (0x409791578d5844445cb1c <<< 84) +
    (0x279955a5aa <<< 378) +
    (0x455aebc2a <<< 882) +
    (0x511b1a4f4 <<< 1050) +
    (0xaa5ccbd5b <<< 5418) +
    (0x895e803a <<< 5544) +
    (0x17294d8cdc07cbc0e4fd01f2f0393f407cbc0e4fd <<< 5712) +
    (0x7a9e2031 <<< 6468) +
    (0x38c17851c0000000000019238175c802aaf2fb32 <<< 6930) +
    (0xabce2a73402a157a013 <<< 7182) +
    (0x1d2c68f3ec074b1a3cfb019ad8c81a409541f60890247a2d40b41003b33a06042e7a4922011664be4a6045992f929811a8ac5802 <<< 8400) +
    (0x13c0df59 <<< 8988) +
    (0x252eebf6b01f656ddbf40a806c349002a00dbc99c0241b455620111c4dde90036eb21f7b <<< 9114) +
    (0x6ac62118 <<< 9534) +
    (0x46f7934b80000000000001ee67af7c0000000000009e3fd58700acfe3c857 <<< 10080) +
    (0xd645508d <<< 10416) +
    (0x41a15eea00106857ba8 <<< 10584) +
    (0x17b76f2c80000000000000eea4de55 <<< 10962) +
    (0x1d971ebad00d2904c2ac01f5957d3c <<< 11340) +
    (0x25c580cef00639fbe060021f0939210000000000001923cd5ed00c8db10b2c047d0d480a00e22c2cbcc02ab92b507007c5eb3eb402f812884b00be04a212c0039333e6a00000000000009caded5a007874ca9a40277764e84007f45d738400b9153a9a0046e050ea800000000000030ccdec24000000000000487bb2b7403f30ec449015643ddbdc05081f9814014207e6050059110fb5d0150aa78aac02b00d7ff2012066e6a500775327ffd01f843724bc0706f168ee02159ecb6f0055400fc15016a2574f900535c473080111c3300780513b391e3016a1ae4a4406dbb5acf80194c93e13c05ae3612340292083552c0b26b6a124031a614848c0e3a8ccabc03111ac927005f489a3700167a16555c05945f1828016517c60a0059a30dd9a <<< 11550) +
    (0xb95f0e7dc0319d9db71012d1119f38032aa282f900ebdf34d08041e92d9c80000000000000e934ea76 <<< 13986) +
    (0x6a0b036f401e86410e3007a190438c011e38e2ec00defb4d03404448577de014720819e40746b47d080236d569550091f68f3fb017d8f55ad0053ce1465a0120316ab8802b412031b00f1742346405f6dad514013011a156c07a110e42001ab51e94f4063914d307018b7095c4c062dc2571300f04add5c4058a2fc1f101a20a654b0077fb5fe8401754d85ce8061e4069fb012534492fc02928220dd0064b74ea80000acf861c <<< 14952) +
    (0x3c1526e24000000000000453f96d040317c1385101551e24e0c0249fda72e00000000000007bbfac8c <<< 16464) else
  if g == 15 then
    (0x2106dfa296400000406cd950465b2f7 <<< 84) +
    (0x2698482d25 <<< 378) +
    (0x2859f676f80a167d9dbe <<< 504) +
    (0x55ee9cea4 <<< 882) +
    (0x5cc928a6e <<< 1050) +
    (0x101372baf <<< 5754) +
    (0x1b96fd73e <<< 7140) +
    (0x236ffe632 <<< 7854) +
    (0x100c3511d <<< 8946) +
    (0x49700188 <<< 9240) +
    (0x393925dc80000e815c1 <<< 9702) +
    (0xf6bfdadd <<< 9870) +
    (0xfabd2012 <<< 10374) +
    (0x1a2f87112 <<< 10878) +
    (0x41d1adc3 <<< 11466) +
    (0xe68e8f01 <<< 11886) +
    (0x49df2a0e <<< 12138) +
    (0x13b807e500000000000005125a2b9 <<< 12390) +
    (0x4a0d012a001283404a800000000000001370be5a <<< 12684) +
    (0x1e6fdc03b007926ca79c01e49b29e700000000000016e496625 <<< 12936) +
    (0x3ca1e0000000000000076c83af04000000000000155b553500069de2300 <<< 13230) +
    (0x1ffec6450004d98657f <<< 13944) +
    (0x2541c5a2 <<< 14490) +
    (0x11f4c68e6 <<< 14868) +
    (0x11e946b21 <<< 14994) +
    (0x192332af9 <<< 15834) +
    (0x2e9b45d000a0581dfa <<< 16464) +
    (0x1ebbbbd5 <<< 16716) else
  if g == 20 then
    (0x400000406ce0000020366 <<< 84) +
    (0x2aaaaad59e <<< 378) +
    (0x4ac4ac961 <<< 882) +
    (0xb5856452 <<< 9240) +
    (0x129c53274000000000000148d2d36001fcec5657 <<< 9366) +
    (0x1285d0c7 <<< 9618) +
    (0xe6d33e <<< 11130) +
    (0x272826883 <<< 12642) +
    (0x684a5b1d <<< 13020) +
    (0x3e1f76d3 <<< 13902) +
    (0x19422fa000000000000002aa07ede <<< 14028) +
    (0x162c496bb <<< 14784) +
    (0x34f4d5c004beb9dd4 <<< 15120) +
    (0x15c7256f7 <<< 15330) +
    (0xad0191bac003f2fed6a <<< 15498) +
    (0x158c5d018 <<< 16380) +
    (0x21c2a0ccf <<< 16506) else
  if g == 21 then
    (0x289bf8f3964f8622125957232022ac2 <<< 84) +
    (0xf916ca636 <<< 378) +
    (0x3f066d05240fc19b4149 <<< 504) +
    (0x7c553a934 <<< 1050) +
    (0x73342307 <<< 6384) +
    (0xa709b079 <<< 6594) +
    (0x2c993212000000000000175e1a3c2 <<< 6846) +
    (0x1e70cdde <<< 8064) +
    (0x14297bf3600000000000001dd9ed52 <<< 8232) +
    (0x10def6446 <<< 8820) +
    (0x1179f5792 <<< 9114) +
    (0x33740c205 <<< 9282) +
    (0x29ed8db1e00000000000002f72515f00000000000010a9ea1e1 <<< 10500) +
    (0x39b8661dd <<< 11130) +
    (0x1b15d6c57 <<< 11802) +
    (0x1c4015b14 <<< 11970) +
    (0x79aab302 <<< 12180) +
    (0x72a012c10001d1a09b50000000000000b2492810005473ebb7c0000000000006225610b8035a6167e200ecabdc73400000000000025bc188ac00fd1b6565 <<< 12516) +
    (0xefc05374 <<< 13104) +
    (0x6a14d249000000000000002fde373c02e2b37939 <<< 13230) +
    (0x1a415575a00000000000031bb9aee8000000000000162825673000000000000068404437 <<< 13524) +
    (0x3f98e27240000000000000012e47640103deec8ec0181b91652 <<< 14028) +
    (0x12a1436b0012236e583 <<< 14448) +
    (0x9fdf19d0 <<< 14616) +
    (0x1a44f5e70 <<< 14742) +
    (0xf3a9ccc <<< 15162) +
    (0xbe99ad5 <<< 15372) +
    (0x19290875e <<< 15834) +
    (0x1517d497c000935b106 <<< 16212) +
    (0xffdff3c00000000000015053b152 <<< 16380) else
  if g == 28 then
    (0x400000406ce0000020366 <<< 84) +
    (0x2aaaaad59e <<< 378) +
    (0x4ac4ac961 <<< 882) +
    (0x661d7655 <<< 8946) +
    (0x63c86e33 <<< 9156) +
    (0x24425e30b0000000000001a2dc54c600ec627fd6c01efd65fc2 <<< 9282) +
    (0x4e56fb568015edee398 <<< 11046) +
    (0xdbe289d9000000000000250a9cb4d <<< 12012) +
    (0x192d5ee70 <<< 12600) +
    (0x5d45101f <<< 12852) +
    (0xb548231b802be44a82a <<< 13146) +
    (0x8edeeb54400d8691cfb <<< 13314) +
    (0xe8cc3a3ac00000000000064b7453f8005b1ca027 <<< 13482) +
    (0x27c1efa9d <<< 13734) +
    (0x164731719 <<< 13902) +
    (0xec6645c3 <<< 14322) +
    (0x4166b5c <<< 14574) +
    (0x75eeb1bf8024cf4b94f <<< 14742) +
    (0x5a46ea30 <<< 15414) +
    (0x15fb14ddb00462c6044c020be00424 <<< 15792) +
    (0x44bc6faa802561594980000000000000be3751dc <<< 16002) +
    (0x288d88d3 <<< 16506) +
    (0x14ec2bd3d <<< 16632) else
  if g == 30 then
    (0x824c550f3400000406ce1b660cb949 <<< 84) +
    (0x24444468c7 <<< 378) +
    (0x276a37fd4 <<< 8694) +
    (0x22b8bfaf40000000000000b7dc9851 <<< 9786) +
    (0x672eb70e <<< 10080) +
    (0x31f37eaf1 <<< 10374) +
    (0x7864884f0040a4a148d009d7d3aff404778045e100000000000019569ece5 <<< 10668) +
    (0x187ec57ef80298a5315d <<< 11130) +
    (0x16327011d <<< 11424) +
    (0xfa38bab4 <<< 11550) +
    (0x443ff5c0402be78ba3a0045d6ee7d40000000000002750613080075653605 <<< 13188) +
    (0x1fa86024d00000000000005e079b29006ce4edc3c0193be348a006d2a0f1fc011b2413a2 <<< 13566) +
    (0x1e61508b8 <<< 14196) +
    (0x16caf960e <<< 14616) +
    (0x15bb1e3e50056ec78f9401ce8a0a0b <<< 15120) +
    (0x93b8af8d000000000000041f56f5c006b933847c021bf79a1a <<< 15330) +
    (0x464c2ee9e00d000a92c402edad00d001167d739980364b071c2 <<< 15708) +
    (0x42a0c98500000000000005aa04ad68030ddf7400 <<< 16128) +
    (0x72698168 <<< 16674) +
    (0x215c34e8e <<< 16800) else
  if g == 35 then
    (0x127b2d163009f638b30503d31d8cf9543e15576cf16e899bcdc3 <<< 84) +
    (0x9e6ff3e2d0279bfcf8b412e422101700000000000265d2d04c6 <<< 378) +
    (0x41ec2fe1a <<< 882) +
    (0x444fe00b4 <<< 1050) +
    (0x4cf153e7 <<< 3822) +
    (0x4e40336eb <<< 4032) +
    (0x307337f3c0089584798 <<< 4410) +
    (0xce605471d01b168de7ec08b12e2d2602252758004020f3a803b <<< 5418) +
    (0x4322873a <<< 5754) +
    (0x10ac4129e <<< 6048) +
    (0x261771d39 <<< 6174) +
    (0x1c4cc2e1e <<< 7224) +
    (0x2893d17ee02250ea4af40a5c542f72027a4c3233406158b399a00f132c416001a32de878000d635ab4400b5839834005037800d80117ede3db0061489b5380557f87c8c030f455c8d00d19c15be5031784f5ec80e3c20553502894a0aeb40b7f1a2cab03567bcf7200a2e4776f202306550ee80663293dc20093ca0314801c2cfc22b <<< 7434) +
    (0x16d962708 <<< 9534) +
    (0x264c8df98 <<< 9744) +
    (0x30bbcd522 <<< 9870) +
    (0x5ca9f3768026a74c59f <<< 10038) +
    (0x1e617f75c402c03b49bb01303e2ddb00621ce684e <<< 10542) +
    (0xf5647561 <<< 10794) +
    (0x37e484436 <<< 11088) +
    (0x191421d00 <<< 11466) +
    (0x69fc0049802d7f02e34 <<< 11634) +
    (0xaf2717ea00000000000012f9f0703 <<< 11802) +
    (0x637022ea00a2f4d38a8031890827b011d0ea499004913ae3480121429c43c03c1e71d3e0180c3531c004edfb7eac01926912518062a0d90d200eb65280cc017c36435d01577dc026c0309f79d53 <<< 12474) +
    (0x34d77724000cdd2a7c001bb0a72fc00da3ceb1b80234a3c7be0000000000000d9933f07007d869ce740133d7f9db00b4662ac8c0302d48447 <<< 13188) +
    (0xa0f2e12b <<< 13734) +
    (0x332836f1801835c86ce0060d721b3803a5e96738 <<< 13860) +
    (0x197cfd643000000000000331cb845001b69f60d1c066ceb52510206c5d0870060857cf8a01af1ca9dc802306f86920000000000002aa3ed2d400ca7d7f1a4038032675a00a7430f4700345294a9700b5ed8eea402490c4a91 <<< 14322) +
    (0x3af7dc537 <<< 15204) +
    (0x52d55e2a <<< 15708) +
    (0x34eb95d10016defe231 <<< 16212) +
    (0x2018305c2 <<< 16380) else
  if g == 42 then
    (0xcccccd9b0424d00246420000020366 <<< 84) +
    (0x2132ef38d2 <<< 378) +
    (0x4f1a2a48c <<< 7056) +
    (0xc2f03a1cc0c058c8b7a <<< 9198) +
    (0x1f15ccad9c0be6a866730273837baa408dd90dbb20162c7a9fa002d8eaf18d00668da3f60050d69437c00cfa077ebc030e45ad14 <<< 9450) +
    (0x436880ae803e1c73e520000000000001affb99e7 <<< 9996) +
    (0x6257ae46 <<< 10332) +
    (0x11152d7a40000000000001636b7dd5 <<< 10500) +
    (0x157f490b4 <<< 10752) +
    (0x449b079f9 <<< 10920) +
    (0x78f52835c000000000000a87a97460000ccd2a6c <<< 11214) +
    (0xad66112600000000000009addac16 <<< 11466) +
    (0xc2281478015ff8e04c <<< 12558) +
    (0x5a478583c01fc5e3ea0 <<< 13020) +
    (0x1700054fe <<< 13272) +
    (0x14ff3b912 <<< 13524) +
    (0x1a6c80490 <<< 13650) +
    (0x2206aa82000af716bff <<< 14322) +
    (0x71046e58000000000000164d61b8f <<< 14658) +
    (0x2d261cbb300000000000018fa5c6aa006f8be24d801186e92fd000000000000195584278 <<< 14868) +
    (0xe5be91cb <<< 15624) +
    (0x13b00e6f <<< 15792) +
    (0x1ec4a373 <<< 16044) +
    (0x36a12bd18 <<< 16170) +
    (0x6f33094f <<< 16296) +
    (0x12861abaf0000000000001d20757950000000000000155e200e <<< 16422) +
    (0x44a5595f4050e2eae39 <<< 16758) else
  if g == 60 then
    (0xcccccd9b0400000406ce0000020366 <<< 84) +
    (0x24444468c7 <<< 378) +
    (0x21cee9dd8 <<< 882) else
  if g == 70 then
    (0x4c887fd1ffa0000020366 <<< 84) +
    (0xb08cb7152 <<< 252) +
    (0x2aaaaad59e <<< 378) +
    (0x3edb93e86 <<< 5922) +
    (0x575544cca <<< 7308) +
    (0x985fbbe4d0387bfd9ea413dbc00e5503fcac29b9401059c9e57 <<< 8862) +
    (0x80bc49b48043aa656af013b27a2a4008a835b5c9038f8c63d7010dcf3369204688905cd0132146a6eb03c61e1b52c13bab98cd003140a9b93408467e85b402e47e8b6d400e41605360097234783402f8527d6401e3bfce07c0a57a3bbe7032efeeb10c0b3b26d85b02310a42148027bebfb6102ba189d4f4068ef1356300f819a5e6000000000000104944fe9800000000000057e5a4dac018709dd9c <<< 9366) +
    (0x2f3fd47dc000000000000de17e08f0024f403114017b35e98d4041cf692a10000000000000855cf9cb006897d877001a6f61968 <<< 10752) +
    (0xafe0c1858002a669658 <<< 13188) +
    (0xf229acc80000000000003056d8a18005cf11138002f933efe60109845f4f80414f9fe8100701f778540423512a90011cada4d3404c01a97e70014b7161cc05615ef17002b4041b9e806507a874201c49d7d1cc0278c757bd011ab4ad9140bfabb22d0032c48586c00c5c0945a103c8f192f540ea62f0b34040dd165790078bf5165302380f6334c06724e283601ab048b02c059caa5ac10039ecac3bc00c5a20f12004bcc01de001cb0ef85e0072c3be17801f5406fdb007420164a8020dc5675700fd763f538027c14307b <<< 13440) +
    (0xc6c21319801d34169db008207e400400c4b6d6d5 <<< 15414) +
    (0x5a43c5fd00000000000020aeedc34 <<< 16296) else
  if g == 84 then
    (0xcccccd9b0400000406ce0000020366 <<< 84) +
    (0x24444468c7 <<< 378) +
    (0x21cee9dd8 <<< 882) +
    (0x3cb94b0fd <<< 14364) +
    (0x15ed87ec7c01a5865785 <<< 14994) +
    (0x1241aec45 <<< 15246) else
  if g == 105 then
    (0x35d1a8155f433a1e9d0f582deb03c7c <<< 84) +
    (0x1df7df9c23 <<< 378) +
    (0x2d698382c40b5a60e0b1 <<< 504) +
    (0x5f7f36542 <<< 882) +
    (0xac3880447 <<< 1050) +
    (0x133d24d1400481e5a35301bb7f66050036e3d6bb7011e3c39b6802706aaf8f <<< 11382) +
    (0xc4621c1b <<< 11718) +
    (0x53b3ee2ba01803e732840147bba8ba01196356dfc0108c3ca7b <<< 12012) +
    (0x25a2c2e21 <<< 13440) +
    (0x2c8b37fee <<< 13818) +
    (0x91e9d9db8032d581b620115eadec940548e4f9ee0133aafcfcc000000000000dc19f75180258eab02200dceee8ed8051b5f829002f7caf7f580e348941b0039c5b5a6341201cf5c1403b8cdecad40e96f7308602c71901b2c0a2384e46001f5456afc405dcc44d10 <<< 15162) +
    (0x308a14f9f00e70ffa9e004f5607661000000000000432ed9455021b86036d003743b76ba <<< 16506) else
  if g == 140 then
    (0x400000406ce0000020366 <<< 84) +
    (0x2aaaaad59e <<< 378) +
    (0x4ac4ac961 <<< 882) +
    (0x1ae336059 <<< 8526) +
    (0x2dd08f5dc <<< 8694) +
    (0x142070332 <<< 9072) +
    (0x2b13b0487 <<< 11592) +
    (0x2b8a9c5dd <<< 11802) +
    (0xb897b431 <<< 12642) +
    (0x499df2d520000000000004e0f2f3bb <<< 12768) +
    (0x13e2cc36cc023118adf5 <<< 16590) else
  if g == 210 then
    (0x10ca9ad146400000406ce0000020366 <<< 84) +
    (0x24444468c7 <<< 378) +
    (0x150923920 <<< 882) +
    (0x6cfa92571 <<< 7854) +
    (0x80ae860d4000000000000d8658e860071567d93801b925fb3d800ac3e113d <<< 8400) +
    (0x6de0b6238 <<< 11046) +
    (0xa9d1364e4 <<< 11340) +
    (0x2c31a5fd7 <<< 11970) else
  if g == 420 then
    (0xcccccd9b0400000406ce0000020366 <<< 84) +
    (0x24444468c7 <<< 378) +
    (0x21cee9dd8 <<< 882) else
  0
private def pos : Bank := [
  (1,[(1,0,0x3350a06f6de)]),
  (2,[(1,2,0x322fd9d1a14ba02f6ec532e288e010d56c4ab80460400000406cc00),
  (2,3,0x2853072f9214203b7885db0b52a033f63f983f6fc02591f290980f6039b220146e6dc01e0fac4e0cad000a0b8004fc0b200816175aa3c6a),
  (2,1,0x3b7885db13778028f09c18f6d54),
  (2,0,0x42ec239a6a386)]),
  (3,[(1,1,0x4b412cbd5c7401ddb5ab3ec002),
  (3,4,0x20d79963bb76e007eee8160936a024641a1c4115e001c7853807f54006947c0f27b50007241661c792e00352fa6e6992802a0d182fefb22004b412cbca91602a38a9a0ae70e0126df301ea4da00a0b8004fc0b200816175aa3c6a01d191fe63de6201ddb5ab3f0220004b412cbcba1a),
  (3,2,0x114541cbf8b8200691cf67a417e00d20627728d7401238c14d5cf70),
  (3,0,0x15a3f72d17784)]),
  (4,[(1,2,0xb78cc0f1804300b78cc0f160330128083356a02b00707b7264f015),
  (1,1,0x707b7264405700b78cc0f0a04b),
  (1,0,0xe550f70f005b),
  (2,6,0xb78cc0f0b0bb0237b967e5acb4030db541b554b2002de3303b60b100a6e6bc4300af035d1e9e2bbcac00b78cc0f290ab004877a65788a802194cb99b98a6002de3303c40a500b78cc0f2a0a303d21cd3c77ca2002de3303dd89d03b7b87d1d349c03d21cd3c7949603d21cd3ca7494002de3303de891019ff4bb42bc8a03fae36b8bf888001989120be085031a8c75afcc82004b1b9eec007f0393255725887e00b78cc0f3207b003a24bdd2207900c09c0a82ac7800e56ff12ef073003f2bf2f7c470022eb67f6fc06c03d21cd3cb806a002576ead1206903d21cd3c9ec660400000405f46404000004061060002de3303ce85d02ac0bd6ba9858002de3303d505500da69227b385103b1011341804e027983eb4b2c48037de3ce6da84200bde67f3af03d0400000407143c0400000406643a002de3303d503902485372780034023562bb7cb82e002de3303c382d04000004067c2a04ac85f6455028002de3303cc0250364fb5bff5c24002de3303c602100a6e6bc42001f03c330c78fe01e0400000407341c002de3303c58190400000406d81602a196cf622c1203e399a79de41003b7885dafe40c031180c947cc0a00b78cc0f200070400000406cc00),
  (2,2,0x26d6702bcd0c4002de3303c98c102be7f818bf0c00369461f7340be),
  (2,0,0x25b9e8ab75cc6),
  (4,5,0x2de3303da12d002de3303dc12900dda84834f1270183b2b432dd2400001c7775d52000e26927a6ad1a03d21cd3cadf18002de3303cb11503278e90326d14044ff3bd46f30e03d21cd3c7e90c002db784c1e90b04000004071106002de3303b5105026fde92553500002de3303accfd0400000407a6fa040000040626f004000004057aee03d21cd3ca46e803b4e8d02270e40532f6c9043ae2002de3303df8e1040000040740de002de3303c38d9002de3303b68d500bff9065ca0d3037d4d97a802d200a6e6bc42a0cf0057ee0f3638cd00aea08e2c9852050d56c8b22a46),
  (4,4,0x400000408d3740216a038ca376e02cd8e47f37569015e6934a6436803d21cd3c64366002de3303f0d6503d21cd3c8b76003d21cd3c8335c0400000407d15a002de3303bfd59014dc40b1afd50002de3303c1d4d04000004074f4a0201a981d34138039dde3f8ba13603417bc4e16732),
  (4,3,0xcee75534bd8d04b78cc4fa438c03927c36c9bb8400b78cc0ef5983002de3303c4d810373f1b935657e00817d4ec8a57d03848692ae557a),
  (4,0,0x400000407ff90)]),
  (5,[(1,3,0x3e15b2264c480061f20880a04200f67a17122e4001018ed3b89c36009bb33d80342801accb889ec81e00f67a1713b40c01a3cf9ef4340a),
  (1,0,0x51ecf9eec44e),
  (5,4,0xb76fad2fc94201efdeb61d553c0129766843e1360004ede5a00b260030fd259dcf1a008cff11b0d5120031a40d69e90e017197d0e9b306034693d43ec6fa0021a6e2d9b6f0018761673626e8035f18f60b76e2001c765d6866cc00b1cb8dfeeac400816175aa3c6a00fb77fc2d4e04),
  (5,3,0x3ac85732db78a022d439221e38400866cfb1dab7e02ec40db5ac97803230a400d436e0106b4ed5bbd66001c7853807f54001222a3fe9350)]),
  (6,[(1,2,0x77d94e78016023c4adce818100175b0a0afb80c00c186e52edc00),
  (1,1,0x71edf3a6e282000d7bf4466fc1a),
  (1,0,0x23c4adce8e432),
  (2,3,0xb8fda7443678012a6f73f1727402d325fc7b867001f198752c3c620126df301ea44800d3f1da8cf044004b412cbcba080060c372978602),
  (2,1,0x2c09201598c80002de40c868e7a),
  (3,5,0x149914f74788a03ae6aeac36c8803486fa5eb1c8203c1088760547e00c09c0a82ac78025c99afabf86c0400000406e86a0400000406ac660400000405f464048577c80b5c6002ac0bd6ba985803b1011341804e027983eb4b2c48037de3ce6da8420400000407143c0400000406643a02485372780034023562bb7cb82e04000004067c2a0400000406c0280364fb5bff5c24001009349cdc2003332d78913c1e0400000407341c01e188e69d941a03f8826f1efc1602a196cf622c1201f76a1df820100241d7bd00600c032181b51aa40a01ff032bcb9808013e791cd48400),
  (3,4,0x8e26a619d88c402ec62b1c83cc00397294fb108be003e413d8248b60206d07c0d54b4034c45b2a5bcb2038b01ce67b8ac009e05fbaab8aa004877a65788a802472fe9d7b4a603f69f8c636ca2002dca9cdd309e03b7b87d1d349c002ddaa9e304980400000405349604000004083494),
  (3,0,0x28981baf15cc6),
  (6,5,0x2def79ef993e02f57cde73f13c0201a981d34138039dde3f8ba1360206b389946f3403417bc4e167320527807fb99924044b806b621f200058882da62b1a07e2cce2c4eb18031efd34535b14015c7569fcb10e0400000404cf0c04b4c63b7be3060358a24aa7ab0002abb3e1455efa0000000001e6f20548eade1096f004000004057aee00c89c2c6674ec040000040710e803b4e8d02270e404000004066ce2047c98aba624de00ce302433e8d403f79dea68b2d2004542c21d4ab6052f6af79ff06200aea08e2c985202b9482b045a50050d56c8b22a46025fc69e62f402),
  (6,4,0x4b76559702f8c00ef0de1b0e78402eafb3740b97e03d6775123d77c03848692ae557a038930837d197405316d740c5f680474e0f3baad660509968de81d6006aaa480393b5c047c2b88868b5a024f86516af55001960396533d4c04000004074f4a0189292f8f1346000b1f62c5f940),
  (6,0,0x2ec5d78827790)]),
  (7,[(1,0,0x1e118ca0de42a),
  (7,4,0x131d2f4d16d5002a14c6b3e294a04f13d02e8ab1e0230c0988a0b0e0019878375610000b149268cc6e801257558cb7ee404db0f1ac3c2de03b518dff40ec6015dadadd310b20225c0d049668800841e01c3ba7600816175aa3c6a0197adb019222800841e01c3321000f974471aa806),
  (7,2,0x3863024d7fb6800d208d48d7160002dde61c4d95c00e858a288dd54),
  (7,1,0x251775073277e019bd4b0e6e972),
  (7,0,0x428d3ca805f8c)]),
  (10,[(1,2,0x4af6cd5f0016015b1fae4040100297223226140c01cc69f18fc40a),
  (1,1,0x230b2b297a81e0181cec42c041c),
  (1,0,0x2af22e7d7bc24),
  (2,2,0x25e5d67b0b6340369c7653a402a025578d8b7f42800fb77fc2d3a04),
  (2,1,0x3555558b15c3c0185776ecab436),
  (2,0,0x24b52c66aac40),
  (5,5,0x3555558af9094017682c8a83c8a019f8558d44088029dc4fa95688203165ddc09c47e00c09c0a82ac78023fc92fe09472006d0f2335bc70028a7890b8986c03555558b06c6a03aadf84b800660372ecfc85b86403555558ae346000aaaaab56d05e06872c81f1305800fb451b18e05403b1011341804e027983eb4b2c48037de3ce6da842040c435ab5f83a01deae949a5c2e00642942793428000b2dc8d1e0240057d01aa2b81e01d3869485081c0000000000641801754006c8b41602010ec82b1012018d34de443c1000758147bbac0c00c84f5c9d7c0a02aa50da434404),
  (5,3,0x228b8c00000b40290edc69d54b202efb1b765bcac004877a65788a802472fe9d7b4a60591f926e09ca202e9c210f9689c0442a758094496),
  (5,2,0x269ae3467bcc40241b806704cc0037574e59c30be00aaaaab552cb8),
  (5,0,0x1ded70f9b40c6),
  (10,5,0x56ff7dad38d0c028e68331d5f0608954da85d770002fa88cca452fc00b96c2fc8e0fa01450d7c0d94f6064900759918f003555558ae4cee0454d5d31142ea01cdf3f179cce803b4e8d02270e4009496195a0ce20479e271f1f8de00e9342b0534d602cb64b6f0ead202a0ffa44064cc002def5fd130c000a16052b5e6be007088b44be4ba000b60a7d742b8000e5722b4d6b201accb889ec89a005eeda112009000a7b114e058660003f5e2d5c452050d56c8b22a4600f67a1713b440011e05311d6036009bb33d80d82801accb889e4c1e00f6b44f8ac40c01a3cf9ef4340a),
  (10,4,0x40000040715600147c451d7d75c03937d7b61b15a03eddd60082d5000f769f98bd34e051972e2c99f4a025cca7dc4833e0406ba751ed53801c9bd2bf19b360524e9368f0b32016a4ad7d17d24011d5f72d5192003a445ae96e51a04be621790cf1808023915c79314090c16229ab90e),
  (10,3,0x75a908c2cbd8c03a0821e27d98602c0d69a64c17e01945045966178025e1b8b597574014708aa3ce76c02f94b16a9476602485ccddbfb62),
  (10,0,0x268902db8d90)]),
  (12,[(1,4,0xd21e971880190300000305401700cccccd9a40160019278095401502fced368e901100cccccd9b301005ff326e04800f00cccccd9ab80c02bd3913d7a00b00cccccd9b900a03df6e2650800702df72f160200505ff326e05400300e447af65580204c77b0822d00103b437cf35c000),
  (1,2,0x5ff326e03001f00cccccd99b01e0057217898e81c0101c1f494e81a),
  (2,3,0x551c981582d00cccccd9bb42a00d21e971a902500cccccd9b2424003b9f50e9c011001009349cdc0a01e188e69d940801ff032bcb9802),
  (2,2,0x551c981283d00cccccd9bfc3a007afd1e7f983901fb2b41f8d035),
  (2,1,0x1b8a76e67b0410000000003003f),
  (3,5,0x241aedfecc85c01453fb3ee205b00faaffdd7d058021e7b32460057014596c1bba055002127f7237852010420c69e1850002de3303dd84e007cc43205c04b0109a63399004900c865faab804800cccccd9c604600b20c049d004400e655dfa7f04203c6318daf003c002de3303d5039002de3303bb034012e67efd6d82e002de3303d502a02817a3048b02800c97db7a7d02100bde67f3af01e002de3303d501c003b9f50e9c01a002de3303c3816002de3303cc012002de3303c601000a6e6bc42000f002de3303c580c00b78cc0f200030102093193e0010126c997a08000),
  (3,1,0x234803be7c86000d21e9719905d),
  (3,0,0x4042f9f13a062),
  (4,3,0xda444031c05100dd681fff465000cccccd9b4e4e0186665c2bf0430700fcf603ce2002b9482b045a1a0075544a187002004c329b166c01),
  (4,2,0x2dc1876470670033b7f1fcb05d0065db5955465c00d98806b4f452),
  (4,1,0x4a3be7c5007f02cb818fd63879),
  (4,0,0xcccccd996e82),
  (6,5,0x9b89c6dd89105d1a7322a408f01fc340c8a9c8e000551c97f388d023df31d1e808704fb1b6a746083023ff93132587800a1189490c8750293fa0984a47004dfea934ab06b00aca7ac497869025de30fa3606701e96818a25865071edf3a6e286205ff326e04805f0128083356a05700d7bf4466fc5000cccccd9ab84d02bd3913d7a047010d56c4ab804600d3f1da8e044400cccccd9b9041023c4adce8183203df6e2650802f00707b7264f02b0175b0a0afb82602df72f16020230571067bc6801700e447af65581104a6edf67de00b02fd471918780500c186e52edc02),
  (6,2,0x32533a5d34b6020cca59f3dcaa02961b9f1dcca600ffe01e7cf09b),
  (6,1,0x26bb9b2bdacba07ee09ff0ca0b7),
  (12,6,0x931437a0e183039ddb61cf89820075ecc32acb7c0389a52d73737800b78cc0f0b17705b3b8216e097304f010a819857001043db806a16e04d21cca15cd6a00592f9ccf1969001157a693b16303a6ac5d93116100a45d0fb5315b009230a8b1b95900b78cc0f2915706ceb9cd35d55401867e784c4b5202bc62efe72f50027d410625414b00b78cc0f2a14700768507e5ff4600c343ec6e8d45032af4c543094302574d42bae5420051f10f8607400445ccf444ed3d002defdfd62d3401e61902ade93100a2a9d1aa3b2e0221b3b51e132a025ae7a947d72804a73ca75c312701134f01f0f92200f7448daec11d01d6304a11391b00cccccd9d4119017dd66fe0c11300c15398111111007ba48313c10f00955786b000ff007cda99fee8fd05b21ce6b1eefc04b8ed9678a0f7024b6000aef4f600d1bb8e3dacf5010420c69d76f200fbcb352370e702066f8a12b8e3004076217fc0e100cccccd9b24dd039b220146e6dc01fa037359a0d701755ed084fcd502703e5889f8d002ea445ef65ece0021ae091080c80647202ea4e4c400ac85f23e90510090034efea43d0042984228581500501b53429810001a33cbb7200b0000000000120800b6a42e826803),
  (12,2,0x4033c610ea58d032ea7ca27c98b03e571c7f4c58904e561f5e74f86)]),
  (14,[(1,2,0x34ab5a70630160050d80aef5410037d93bb34040c0124e085951c0a),
  (2,2,0x197adb018d02803f93512036c1e00841e01c3ba1000f974471a5406),
  (2,0,0x2754e380c2e34),
  (7,5,0x1cdd7eb7f6c8a03e3a42592108800bc92c6c6388403486fa5eb1c8203c1088760547e00c09c0a82ac7803c365cc129870007b9f584c9c6c046270d67ba86a03885d2448e8660400000405f4640400000406106000de41105d785a02ac0bd6ba985803b1011341804e01b1870c677448037de3ce6da8420400000407143c0400000406643a022737aed90430023562bb7cb82e0347a193f3e82a02cdcb8ef424280364fb5bff5c240400000407341c00b54a5cfe241602a196cf622c1203647adf056c100039f4a27b780c021a8373ef740a022737aed9580600524118629800),
  (7,3,0x2e27c6e3630b207fdc6994948ac01743569c5f4a80a7a44a3bfd4a60372c5e295a8a203b7b87d1d349c0400000405349604000004083494),
  (7,2,0x505907d0d74c402ae38bc94dcc00397294fb108be0206d07c0d54b4),
  (7,0,0x2b75c7dded4c6),
  (14,5,0x15eb398c9274a0767ebd7b1c548008da8e892853c032ce5acb3d73802aebbc186c136008a190a53593203c5ac04d7c52c016c64b74e57240bae4d07df7b180400000408771404a082f1628f0e062d17e999a90c070bae6ade0106033f1ac7324b000400000407a6fa04d8e362af04ee034eb6dd7a4ae8028f737756f2e4058b802158d0e202a3d3bb879ed803f79dea68b2d202bec9120f32ba01b3afcb9b7ea20400e8d360d6a00400fb97ee7a9400d1dfa1ce608e0269f0b6e4e87e00349b6625925800aea08e2c9852050d56c8b22a460000000000623001e118ca0e3a2a),
  (14,3,0x2baf567cbdb7a04f3a5f40a596e09e10993e74f66032df72f79a56003d221a23ff75c0776deaeadcf5a022737aed8415601706647d52150),
  (14,1,0xed03443e498602494d54825d84),
  (14,0,0x400000407ff90)]),
  (15,[(1,2,0x28501d51641801e6d49678160803e9bd3b97640201a9d7f9d43600),
  (3,3,0x254ed9345ec4800646b46aea44400522a48df923a02d0f4f8de0638003f36f3108632003cb52ada182c0098412377f40e0240e0ec81fa04),
  (5,4,0x3b6fee62b567a006f32eee520720553031f75e86e008ad283aef46c007dff7ebbae6a023c8c8cee206203fdc3e59b145e00a9ab7cb05c58002bc0249f50540037d95ed3f84a0828020aa36e46007ec9b3dbe226037b3771bdc62000c76548fa921a0098412377f418004b412cbcba08),
  (15,5,0x9f142d7a4aec05c5e38a6db8ea03c2b1d22776de04c3271fe470da0010b13a4f8cd600646b46afb8ce002deee38976c802aa98b1b652c2002def5fd130c000a16052b5e6be03ace28e98f0ba000b60a7d742b8037de9c69b8ab6000e5722b4d6b200522a48df1cb000552d0211beaa01a9a57359a6a401accb889ec89a005eeda112009001134d0cc14e88011f6f4d7ce28600a7b114e05866002e62099a8c5600f67a1713b440011e05311d60360165cee9d6642c009bb33d80d82801accb889e4c1e01a9d7f9d4360e00f67a1713b40c01a3cf9ef4340a01787ff8c82408),
  (15,4,0x61f20880a14e04009e81b60f4a00fe56abe01f46007ec9b3dc4b440063ec8e86c32603407b8df44524015fe2cbb0952203cdc935db112001ccc20a8e691a047343793cf71804023911bf1d14016ff7d6cebf0c013fd8d4a06700032d80326416fc05180b048c48f600f02afc57eaf2),
  (15,3,0x25f2b2e9d37780414f0f40e13760381a2059eb16a0400f24b026f6802f24267486f6200bb1f13edff6000b1172c2ba75e022132fcb1d55c),
  (15,2,0x1492522e07d8602ec3372cb0182043b2278df117c03fb395ac09f7a),
  (15,1,0x1bcc6ff2d0b90035a908825158c)]),
  (20,[(1,2,0x12d9d799c0009032a507ac1a004026bb54b17c003027e4daf5ff000),
  (1,1,0x1c62f3e9f8100300ab570b800f),
  (2,3,0xf50daff0c025021d56fa4c98210790710d1b381902bd7ed97e7815000a22a41e84120044f71e9a60070354fb8599ec0400d707a9506800),
  (2,0,0x2b4b58e96a027),
  (4,3,0x149ce2931284900aaaaab55b84800bbf5d95ab046017c7aa9171042003ee663437a3a01d86e10f318390002a943dab8310053f68475482e),
  (5,5,0xc4310dc285e0170da8841b05d002de3303b605800ad20558f0057005d035b63e054002de3303c405201c596199a8051002de3303dd84e0410202dc7f04801257e91300043014ccce69ce84202aefba0e4003f0219ffbed9183c002de3303d5039007f0776a17036002de3303bb034002de3303ce82e004b3f9068002d002de3303d502a00da69227b382800a09fca19402700bde67f3af01e002de3303d501c002de3303c38160054aa01a78013002de3303cc012002de3303c601000a6e6bc42000f002de3303c580c0097e7104bc00900b78cc0f20003018fd0cec7b001),
  (5,0,0x2de3303c9860),
  (10,5,0x5d174720ce0c70142f7580550c105087d2fa5c0b70280c91bb130b1008b88ce84c8ac01aad90a19b0ab001d1ab31258a900b8f4e3c2eca800be72f6a528a50101109457e0970262952073209302ae02faa19c9006837fa506188d024c58158a208700217bd465e87e00dd10f01d407c003ee66343f0750991f29ff0a06305935dc935205700b32a3e802849010d56c4ab804600c8df65f760430297223226144001dc5b972d343600c0b4a090c034061f9684dae03304d842975a803106b5ad9a8a302b0014720c8b302a05c19698547418025f8be24e5009002de3303c8801),
  (20,5,0x1f12a9e7903300481cfd17cdb2a05a050ddeaf529014d43351bc12701e110b6a6d32603668229afe12303229f0ad4bd1d00378c2b08011b0294e965725d12015c753d09a11102603b49071308054f0ca794e103026a0bd1ce00ff008c1d433318fc0121f52c8560f701ef24949bf8f6011156aedce0f302b7d6522aa0e7004949ca27e0e102bf731ea110de0261b9b21152dc037674a749f8db0019be324048d901b31794a53ad000eace282f60cf02612bf72f34c906576fd15438580022b24cd9e45102b0ac69b2204f001532ba4b7e420090034efea43d00825da7a96009),
  (20,4,0x48670c5d5017103d13d7fa0b56c0162dbc6e68f6804b93ce420415f00e57d9e1611570179a5a2a9bf5402a7b9aaebb1530041579acf2d4d00b78cc0f2a14700c343ec6e8d4501db97aa785f4402574d42bae5420023b6564a813f00794d5725a93c046c82b8c9c13b048cf715f47d35),
  (20,2,0x1acb65cce997b083cec5089e37a0779f24fb8b17703cce3ebd63575),
  (20,1,0x36a22820f218f000a56339a918a)]),
  (21,[(1,1,0x3d8b0797e08007b61a493d200),
  (3,3,0x90c21ae41e2a0050a21131d428001d99afbe622001e3b7016ae01c0164ccce14cc1400841e01c3ba10001c86871ef60800f974471a5406),
  (3,0,0x10515f6704a32),
  (7,4,0x3fcffb730f050010704d93fda4c04465d1fd698480042ad67a24242003640dced0438037828504bd23404ada43ad66e30002dd74c6d562e01470b9ee7f22801d191fe63de20001472c06dde1a001c86871ef614007b61a493ea10007b61a493fc0a004b412cbcba0800000000002a06),
  (7,3,0x531876f5dea8400a6d735accc82027449a799fe78023275ad630674019bbab627a070002dde26acc06e0164ccce130a5800b771cf844c52),
  (21,5,0x35987781c4b240326ff58e775200acc37a2b0611802aee85f6f3b10022d17e594db0c01f5b503266d040128e9dac740fc0112775403e6f600d8e35ea98aee0320034a06ceec00ce24bea1d4e2063c324aeb88dc02a56af6a208d80115ebf140cece02973a641708bc02bec9120f32ba0113eece5c62b60125ba8e40b0b000a3225feb3aa6038fcd22248aa20400e8d360d6a000cce1e2746a9c0400fb97ee7a9400d1dfa1ce608e0274283dd806800269f0b6e4e87e0152581cc5607400349b6625925801e3b70169f8560000000000623001e118ca0e3a2a01207e748a7c02),
  (21,4,0x58b726bef657801dc539f6555720040ff488ae17000ad645b15b76e00a5b57461cd68003e8ff2fe71660211e7d5210f64003f6e4e8bdd5c0376deaaa5ff5a0348d76cbef5560168256fa67d4c011f15059bd348000b1f62c5f94006413c431351340a0601b181d52c01e9d5fb9a4328),
  (21,2,0x1bcc6ff2d0b90011865d63c6f86026eae2cc4ab8203d6775123d77c)]),
  (28,[(1,2,0x1d680be2c600d00a2724bae100a0055acfc600007022f66731e0001),
  (2,2,0x4759ffcc80070916183af17806002afad3be50010433af59691000),
  (2,1,0x23606ed0019079152d7c7100d),
  (4,2,0x23ac11fa2102b003aa0976a801f01eea92498ea1c001e91c3005001),
  (4,1,0xcbdd778a2033022737aed84030),
  (4,0,0x1446df96d3037),
  (7,4,0xda69227b382800ab8acd41b0240140d687e6f0210058e5b4ef001f004759ffcc801b00cbdd77895019002de3303c381601d8bf6ab1a015002de3303cc012002de3303c6010013a6d089e000f009308fa10180c001c47bca9280a002afad3be50060157cc75aec00302637e0c528800),
  (7,3,0x2adae7fa1a051002de3303dd84e021d31934d90490046d9382de048001989120be04200edbf129c003f03a0d75bf3383406eee08c17b030),
  (7,2,0x2de3303c9860003ec8a8bfa05d017085ca27605a03d950755da058),
  (14,5,0x3ee50c6a7a0b7027e7852379cb4001667f5fb78b2024132c3d280af029b3a167c80a8027571f80b60a50576f519cbe0a004b2e74b5dc8990177c6724bc09700bf146cc800910467721d527c8e07b4526288a0870360f82333607b02db712e85087905cca80a374476050a7c73bb70730122c9a215706c0223164f5ea0670143fc942ea05d03984aac8df05b01b2f3e4642057022951c17ee05504b0cfdb6b00520093863ebaf44c010d56c4ab80460707a66b65e0430006b03665583d023373b394f039002cfac5956c340007bd8cca0c1e022f66731e001b01c38e9b4a7003),
  (14,1,0x21b3ab528b0c301323baf0030bb),
  (14,0,0x2341379c7f8c4),
  (28,5,0x4962b3d76491b01e74b67571f1a00c15398111111038b5cf5af810f01ba9646daad0500ab8acd428f02004b1b9eec00ff01db0db12694fd039889d6f74afc02591f290980f600f7def73850f304acc2beccf0f10bb39a1b0cf0f000cdaa059014ed00fbcb352370e700f97fa33640df020a9ed49986de06f2de2e6110dc01b31794a53ad003a0d2957f12ac012bbdc36fbea8083314b9eabca6022d8ceaed048a008ebc313c448406eee08c18746100ac85f23e90510090034efea43d010798158190190033b56fe2e4150058e5b4ef7e060012f222e4100301eeeef0e12801),
  (28,4,0xccb315574ef72020660f925a96b00b78cc0f291570d0ecce0c6b954001002bc4537500232a2e38fcd4d04c3b6dd46294500e400b3272d41018a4b69331b3c0182cd61f6313b01a727a0890d3903885e3682df3801153656029d2d07c9271fa8c12a06b1381ddab52903e62d582ebd1d),
  (28,2,0x5e1da7454cb7e0491ddb469f177034dbbeb7021750262e7f1b89d74),
  (28,1,0x42ec239a6a386044e38c8b59183),
  (28,0,0x28e5f8e89618d)]),
  (30,[(1,2,0xec502f82200a031ee7f650a008014d3cd29c6002036e7884d69c00),
  (1,0,0x12d8dc420c80c),
  (2,2,0x9c8255098218002e0c8d40ca1202192ea31c7e0e0098412377f404),
  (3,1,0xa22a41e841202c0e313ede404),
  (3,0,0xb2b2991dd420),
  (5,3,0x2ef051b156028034ee20a8e6c2603bb2f4eb100240237911a0c181c06c58c9a54b810001009349cdc0a00407c92ead40401ff032bcb9802),
  (5,2,0x10513306383c0025c7d95dc03a00be1c5e4d1c3803bfa834209434),
  (5,0,0x25ac9ef4f440),
  (6,3,0x1a9a57359a62001accb889ec81e01e6d49678161a00f67a1713b40c01a3cf9ef4340a03e2695671ca0801a9d7f9d4360201a9d7f9d44a00),
  (6,2,0x51c08db05f046032d82d21862320053f68475482e008627e361b226),
  (6,0,0x2f9de68198048),
  (10,4,0x30f9ddb81e66400257e86af5060002ddac607605c01c5560166ea5001dd1074337e4e022470ce54a0400338a7047e403c00522a48df1c3a02a2e86b9e9238011f6f4d7ce22c0385c584460820002e62099a8c1c02104b68479e1a016d22cefbfe0e01a9d7f9d4360400b972a8994c02),
  (10,2,0x373484ccdc07a05f018f3a8b878016a7689684a74012f470cde4c6a),
  (10,1,0x13ff58e30fe800064ab27bb3a7e),
  (15,4,0x18991142d305c014f036ec5785400d7bf4466fc5001054f0545244a010d56c4ab80460297223226144001dc5b972d343600c0b4a090c034014d3cd29c602c0014720c8b302a0175b0a0afb826003904d6b9b01a00941871aba418005efaab618810012ebba216bc0201159875f08c00),
  (15,3,0xf1693d68e0a400aef2f8b5b89e06c65a7c131c9a0418c5c724dc9001d322788a4c8e0075a1cf028c80026616d946ac7007d191d38af462),
  (15,2,0x198737251d4c2038cba7a2cecba031084a35c68b802f4c778be58b0),
  (30,5,0x45daad4d0312602d2f500ea8d2208eee2f566611c001d6666b54916064e24dca28b120b957f91ffd10802439ce7e26f04009adff2f968fa02cf984f1232f6001c32e535d2f2012163b7772ae8021e0a6f229ee00419ed63ebb6dc019be1223f02da05ae8ce17544d4029e2188c588d006a5d4b92b82ce032759b851e0cc0156a4e399bcc806f8ebbca3cec4007ec9b3dbe27400816175aa3c6a06576fd15438580098412377f44a001532ba4b7e4205df0f5df0243201ddb5ab3f0220004b412cbcba1a002374514b441800501b53429810004a75098962040079ef7d815202),
  (30,4,0x5927c3ef2bb76041c4acdaf7f7001e5a4a659256e02ab995893c36c014a9c35ce8d5805141a406c975401dbf2b887d74e0426f72515714c026f70f16c7f4406071d29b3b54202fb191d6cd73c00a01e0af17338016d89a700e53401f12a9e7903300347c18966f92a07966efb242928),
  (30,2,0x437e0698fcd8a01f8797d8ec98802b00396bd9f8401e5d2f6ef7b82)]),
  (35,[(1,1,0xe0a62f539604018e78dbf90400),
  (1,0,0xcb0ede994e06),
  (5,2,0x2c77ade5c021c019aaa4a38aa180053efc399c60c01fc30be50e606),
  (5,1,0x1016fa2001c34002a9f29185a28),
  (7,3,0x4210e9102c03000ee977b75ec2800cbe45709b22200f84b36a9fe1e03a8a5a2ce1016001d3c31f3cc12006930da612a1001d0f198503004),
  (7,1,0x195716688e400006d1515ab834),
  (7,0,0x45ca9258e884c),
  (35,5,0x446a964ad72f6055ba967a86cee0c6d091300b0ea00aecc7beee6dc02af6fda9b7cd802a16e593bc2d602de7c3180aac4044181457d98ba05f49353ddd2b80203b3fc6d30b405055b205426b200a3225feb3aa601b3afcb9b7ea204a2899d23d8a00400fb97ee7a9401dafa3062dc9000d1dfa1ce608e065da59f255484001d3c31f3de820269f0b6e4e87e01686ef950ec7c00093478acae7600a7b114e0586600349b66259258012d2da8b9ba40011e05311d603601e118ca0e3a2a018e78dbf9042201accb889e4c1e0000000000321800f67a1713b40c03436a8c562e0a),
  (35,4,0x52e421c1d6f5402d5766c06954e0599ecde00714801728e3b46eb38001d3c31f4b732099e606aadab2c026ac83299ff2600190bea28072401524349418f1a06b8e4561207180a2986d5bba514039d0fbc63990c025ab5d6b0350203130504d7c90000bebb973142fc08bfb6ec4a2efa),
  (35,2,0x60314f557556c05ca31b3253d5c021ca41fec115a084435612f3756),
  (35,1,0x444c652ecb8603fb395ac09f7a)]),
  (42,[(1,0,0x18f4ea87f2c02),
  (2,2,0x7b61a4945010014f331ff1ec0c007e312c52740a0164ccce14cc06),
  (3,2,0x14805ae7c8140323bc55c22412022737aed90406039b64b59cdc00),
  (6,3,0x359fd32b1fa3802480dc07e9e3402c33fa946c230015fb53f7d4e26033d8bff401c240105babd59b21a0075cf6a2e1c0800330de3c67e02),
  (7,3,0x3e413d82483c02821931f7183000962dda4fcc2605b417957df41e025f88db853c1a018cddd4b3541600f5db935d4008008c8f7e0fe006),
  (7,0,0xb30b17f2103e),
  (14,4,0xbb7cd6ba7e5c03dc51307fbe560320034a06ce4e0195585736d43e00ceac0c3f183c0125ba8e40b03a034d4a32ec5e380d2f4094adbc2a0152581cc56026052f6af79ff02001e3b70169f81c02a4d56a967c1a0075cf6a2e1c14008a4171308606012f6bb7c64002036ffda810ac00),
  (14,2,0x230d5834a3c6e06266b417e546c01d2afed2bb46a02cac1d6c18a60),
  (14,1,0x285a1d2d9cc7a06e11260753076),
  (14,0,0xdf5ca33a5284),
  (21,4,0x5e552bc3d88a003f0644cd8409e053026df29b08001722dcb6f347e05cca80a3744760911e1f635b062010d56c4ab804601306fec87d83e002cfac5956c34023c4adce818320175b0a0afb82600508e47f778200097c0dbc8b01e010fe12a3f980802f3dbbe2e200200380dcf6d2000),
  (21,2,0x3867065bf8cb004c9ba175e14aa090ac5f5951ca80481377e8298a2),
  (21,0,0x2f5122411c0ba),
  (42,5,0x5174126ce50f000821250936ae80766666f4a78e60a01dce0f4f0de1c4d0c5b1640da00456f4a6426d8029e2188c588d00509e00b3186ce02f51b9e1a74ca00cc96e5d93ac805aaa0cb3a02c606751195e518c4002de61668bcc0015dadadd310b203a0d2957f12ac078ff259ff82a6037828504bd29e0089b451de5e9804ada43ad66e92002dd74c6d568c022d8ceaed048a0225c0d0496688008ebc313c448401470b9ee7f27a00841e01c3ba7600816175aa3c6a007b61a493ea320197adb01922280259174fd2fe20004b412cbcba1a00d4395505ca1000f974471aa806),
  (42,4,0x10619f618f475200432f42bbf35000413febc74b4603f3901658213e0121826bc3093204c0e20b20912e0ab3f0ad0de32a01424bc3cedf220277fceeeec11e02712c6157a11a03dc5c82309910017f80c490530a0213cf703d32fc025844a63696f8007b237a5ffaf60312598165b0f2),
  (42,3,0xf9865c91737e029b22e3c1d17c003c3a1d6ac97407ab517f174972036016dd8ef97007c6e2ff78bf6a0106e57684615e10d2bd816dc754),
  (42,2,0xeac9802ec918e05adfed2b3d18c07eabe1a005788040e41a595a586)]),
  (60,[(1,2,0x48625cd6b800301c82584f7580204a6fcdc3a500103d063c08c3000),
  (1,1,0x23b2ae0bf700501e3a5b41fb004),
  (2,1,0x5b06919e50080335e04d576007),
  (2,0,0x300d40a61800b),
  (3,2,0x3d3e32ea8c8120272f6fb0110110207fe6ef34010007f0776a1700a),
  (4,2,0x3e4f8d92598190014e1bb54cc15007186a7904811008ef876f70a10),
  (5,2,0x12a9cf827901d00417be377c019004f39b6cf0017004b46c0512008),
  (5,1,0x26ecf98d29020019a27e3b3001f),
  (6,4,0x306500919c01d070a3d8c8ea01c023001ff5b3018004af6cd5f001607e884284a001301c82584f75811015b1fae4040100297223226140c04a6fcdc3a500b01cc69f18fc40a032a507ac1a009014d3cd29c600803d063c08c3005036e7884d69c02027e4daf5ff0010020c0bea4fc00),
  (6,1,0x559a9641bf026016a8ef87b8c24),
  (6,0,0x6995aea872027),
  (10,5,0x25e4842ef103300501ad9a8b8310033b7f1fcb02e02181b5467f02c033bc14690b02b016e8bdc6f40270290c7bb5f7825016cc46c1780230115bf8f63d02107d191d38af420030c96f0f6001f018991142d301e04fe5410d9a01d00d7bf4466fc1a00cccccd9ab81901054f05452418025ef30bb7a01700077d94e7801600cccccd9b901500b7c64993e01303012f4acdc00f0716504dd4340e0175b0a0afb80c00209918e2600b0004d886b8f80a010c9e0acea809003904d6b9b00801eb13452ac007004c329b16300500d432ee16c00300872972d2d001012ebba216bc00),
  (10,2,0x28268307003f04db835824203d02a53daeb94c3c058a3a9d0ee436),
  (10,0,0x19226c553b440),
  (12,4,0x1db97aa785e40026c46c410803f028ae0d4c8e03d03555558b15c3c0262b9e6292c3a02c6420d1f8c3801e764bed80c360048d1ccbfa43506357991cd46340ad130fc8a083307fa0473e5a02f01e1554448862c023e7762dd082b0369c7653a402a090e410422c22802b0ac69b2200f),
  (12,2,0xc4d2725ae64a0302cad65ab8490446b9f1e920430156e208fc9842),
  (12,0,0x17f1fdd17844e),
  (15,5,0x242b75909404b01e3a5b41fb04a02c83361df0049014663d3fab0460060e7cafd0043033bc14690b04103ba750171003b016f567ad380390362e6527a08380563cbde9cb03500b78cc0f16033057de1eb04783200743ba226a031030c96f0f6002f04fe5410d9a02c05935dc935202b00cccccd9ab82600b32a3e802824025ef30bb7a02300cccccd9b902000b7c64993e01d061f9684dae01904d842975a801803012f4acdc01700707b7264f01500209918e26011010c9e0acea80e015ce752ec000b004c329b16300800b3a5dc71d005025f8be24e500400d17bdea7b002),
  (15,2,0x2bbdd8fe4605b0057217898e856014abfe674205500a81b501df052),
  (15,0,0xfbb09cc87a063),
  (20,5,0x27f01d4b5207700cccccd9bfc7501d8237144c874024196bac5187300db6946e96c720151300f932c71055bd3f7b7ee7000ed0c6324666e00768507e5fe6c032af4c543086b0354523b21606501c195548078630c12ab8c2f5062051506060d96600049de3253405f0506ebad298c5e056768533d885b02439ce7e26e560422b6f140cc550373d4cc39ae5402a53d10012851002ef5c1905c50014afe8071004f02066f8a12b84b0150d49e64d64a065f084223724807d408429af04703f5c2b728884400fba2fcc538430162e5be12b24205df0f5df0241000324083576402),
  (20,2,0x2243bd7ec58800075ecc32aca7e06d8dbfd98547c0085faa0d1a678),
  (20,1,0x60b8699c6aa82003581dce38881),
  (20,0,0x67298817a3883),
  (30,6,0x1f1d19fd3288e00cccccd9d408c02a991e0ed8088000f15426cf0860160a29db0c085026fe1ca5a188206b6b2470a08810786f2072034800e5243e638007f03adc027ea387e00fca818fad07b074041f985f47a05f186340f80790091d4b87e807701fec2c41a587401044163255073023fc92fe094720142f1f434686e023f4656dcb86d02a436c2f8e06c0677fab4d1e46a037cfc547b406605074c2619806403dacd1cb3806000aaaaab56d05e046f2fc9f0485d004b3f9068005b06872c81f130580237911a0c1856002de3303d505502817a3048b05100a09fca19404f03b1011341804e027983eb4b2c4800415da08aa84400009e51b07043037de3ce6da84200bde67f3af03d040c435ab5f83a002de3303d5039004b46c051203506c58c9a54b83201deae949a5c2e002de3303c382d0086db8f5318280305566b59a027002de3303cc025000b2dc8d1e024002de3303c602100a6e6bc42001f00e7d369a15c1e01d3869485081c002de3303c5819016dc271e0d8160097e7104bc01302010ec82b101200407c92ead40e002d5e6b2a800c0168da177b540a01ff032bcb9808006c27bde0800702b82066f5b40401fce3f469f0030161c1f6a74001),
  (30,4,0x135da2eef64b0033241827c40af05f7b4298590ad00f26efa1b88a9044a9aa742f4a8018c2f5cf410a305abc9476ca8a205c84ee35c88a103a6a2a696649e0348a2a645489d02e232e8c1709c0646494026049803e6e626af4c960856c1db61d09401f3ef9188b093073f068acc1091),
  (30,3,0x610276c5b8c109a25ea84100bf01889df2ace8bd058ed5932b50bb0a85d23f223cba04b1c468ae38b40723ea5144a0b305953ef2aff0b2),
  (30,1,0x17667122c10c50bdad9ddba34c4),
  (30,0,0x2a79eb3f8b0c6),
  (60,6,0x3f0983d95f1360524e9368f0b3200ecb71398612f022a14358c652e05f40eded2b52d006d854bb5492b00ab17777d61240515f689b3d52106425b55fcb5200427d8f153811f009a926c13991b02ef9b79bd651a0400084cd309180093b61f5ca71601c83a11830d150179bef2e04b1400037f4148c10f098dade943fd0e047413fa79010d03d21cd3c7e90c00e6ae9b4a210b1165c69e12010a04fef7aa91e1070497de9d747b06002de3303b510509a6fe1849930002abb3e1455efa01559a5318a8f900d98806b4f4f800e926552810f7037f9cb25464f10875d827259af003555558ae4cee02d36540baf6ec04a162ab42a8eb01501f467414e901d8c29b2fb6e8002148732594e50393c5689e6ae4061981133a12e202783d5a7c98dd00d882f0b5a8d600ce302433e8d40192179d7738d302511464303ad204bc51d63b20cf0057ee0f3638cd0fd89dac7800c70700fcf603ce6205c9137b37d459064532282540570003f5e2d5c45202d7b0b1423050050d56c8b22a460014e1bb55d44105c1969854d831002e0b95533415004b650311800f00003a3877100c000b0c708ec80b000000000014090094f60bf1a007004c329b166c0500da4298511a02),
  (60,5,0x3a41923be1d7d019fdf9ffa317b04c56cddfdf37a03bbf414823b7803c352f18e9d740ae055f11a016f027e1262546d6e05788ce360c16d01b073c6234f6a0446fdc37bed66002de3303f0d65029d54a558e16300bbf5d95ab162076f6094b901600051a18fd1b55e0585a9603fff5c04d04af649a15a02bb26acfcd1590159a0460b6955027eadb9dae952046e10bdea394d01922003684b4c00782f03cdef4a0813b014f49549003966bca6714702f206e75f9746015b557c13f5400286c94338013f05fa0c9089b13e00078f2837f93902942c39d7eb38029fc42666d137),
  (60,3,0x2993fa778698905bde980b001860080a64d8831850220ae507d19840405a3dc0da983053fdd8492058101803b7bbb017f02e1f8dba6d97e),
  (60,1,0x3de4d5441d790040c16df06398c)]),
  (70,[(1,1,0x3dcd919c0e404005a2acc342000),
  (2,0,0x2fa30292fa20a),
  (5,2,0x1b1aa2672f0120165f5af1ce00c0144578418e0060025f0d7f9f404),
  (7,1,0xa22a41e8412019df8db332c00),
  (7,0,0x721c355255816),
  (10,3,0x7fb8a0a418428025ab5d6b03424010206336c7a22015382a00ee01e00a1a0c9c3021600093478acae10018e78dbf9040400e0a62f530a00),
  (10,1,0x4318fddf4a2e053889958fde2a),
  (10,0,0x89d0d5d5af630),
  (14,3,0xa83cd8d4e2836032893998d922e02aa3eac67d81c01686ef950ec18012d2da8b9ba0c01a3cf9ef4340a018e78dbf9040600cb0ede996200),
  (14,2,0xdb95d24e9784e009df6f2cd144800ceecc5593e460e32f2b30b3642),
  (35,4,0x2010df1921c8e06868ab913647e0229bc61acb47c05cca80a374476010d56c4ab804609369a9d6b2c40029ee38147a8360364c366abb83400ccd07c9dc42a00ce0b3299682803731e39b7341e03b8539d0ef41801d575a0400016022a0edb54300c0120792447f0060167e552cda800),
  (35,3,0xb3a48d5f9cb8084396f1bf8cb409f6443be5a4ae06501c77eb9ca004792f4384c49c00dbd877e37c9a0216393a741094025ad1b6750090),
  (35,1,0x24bf954ded8c004acad6257f8ba),
  (70,5,0xb27e8edf4990809839a76c1c8f405f05ac8bc90f007bb64e0c60ce8023cd086f63ce40cadd64abee4de02ebf9911d36dc01e0fac4e0cad009f44d013b46cc06d016898e00ca030217d65f88c600a42ef101d4c00001941263b4be0604ce8bd39eac012bbdc36fbea8078ff259ff82a6018cc6b1a5549a022d8ceaed048a01dde5db8d528803a8a5a2ce1072012362b8c1466a03b4ca6f9e1660001d3c31f3cc5e05f6c483df325a0622d46b2ea658006930da612a54001532ba4b7e420102bc7736303000fbfa72984a2800841e01c3321000810f6ecbc2060105e2b9b6f604),
  (70,4,0x404cc6a67fb740439cf0cdf077200f5bb25cbaf6e068ad42237656803812b0ceefb6201a380c7596d6002917a3892fb56087d69fad2494e05cb084bfc034a086749f0814944041586377f99420463864528c7360aa57544b0c33012008d2e007b2a02ba7e6ae31326003267feb3c520),
  (70,2,0x30ad39ff7438c08ce51e2352f80017fbb5a7f857e050b4420abbf7a)]),
  (84,[(1,1,0x231bde78748020464c6f85df800),
  (2,2,0x298fdbcfe3c0803f9eb0ee160070014805ae7c80600b17bb12ef805),
  (3,2,0x2723c72c98007079152d7c71006004759ffcc8003002afad3be5000),
  (3,0,0x1f8aa20aac00b),
  (4,3,0x1c9d726452212002da1be9840100493ff3a6c400f03e7f15c5f940d00e5daed82e00b0010da048c120a009255f14d1202003f91566c5400),
  (6,3,0x9af51a9aeb015020f5d09f0a01102f176706fa4100338b1dcc5c00c0124e085951c0a018f4ea87f2c080464c6f85df805022f66731e0003),
  (6,2,0x8c113dbc6001b023d02ce20cc1a01176cb137081904df1110a32c16),
  (7,2,0x1d1c5c928301a03cbe1a611a014033aa70cdcb01200fa9dc70d0808),
  (7,0,0xade974058e020),
  (12,3,0x540d5e788bc2a043dd90123b4290007c1e113c6260662ac023d9c25003f4e606d401f08d25d5149121e06eee08c18740d0058e5b4ef7e00),
  (12,2,0xb0c482cde835032e731e876034002f11fe1d2033008597c3783230),
  (14,5,0x51e3e1bbae03d097bbfbf7f283c02b9a39823903a013e01908618390567c01308cc3800db059db2203706d232bb8afc340415a5520a003304679778147c30010424c010002f04635a118dfc2a01af7665e7d0230278a703f51821071edf3a6e282005ff326e04801f04a01e17b0001b00d89b21976019087158d6c00017015a7641d7601501306fec87d814023c4adce8181003fcf92034000f02459d3e1e280d0175b0a0afb80c02df72f160200b00508e47f7780a017899a24ee00700e447af655805025b93854f1003010fe12a3f980201be45134c500102f3dbbe2e2000),
  (14,0,0x6bc970f77703e),
  (21,5,0x31a836283404d0550c59ad4904c036471690fc0470c4a71315160430019278095404102795e9815503d003b01c849403c05c20934ad1039048a29beee703500b78cc0f16033058125f463c832062cdba2d1802f004377d494b02e03984aac8df02d01b2f3e464202b0216ab5c6cf02a0376266002d02900d89b219760260088cde9985025087158d6c0002300cccccd9b90200006b03665581e023373b394f01c03fcf92034001702459d3e1e281402df72f1602011022f66731e000d00ea6db010200b00e447af655808023b0673aa200502b5e282bc200200c18569b69001),
  (21,3,0x1d970eaa4b06104a9cf48ac005f01a332f74d005b00a40c63a3e85a03c2c6b5cc185601c65cc714705502822d312428520186c830350051),
  (28,4,0x73ac41ec5405f03ccccefa8645d03093b93d7f85b03f986d9bac05a02c14738dca0570021eb8e7c005500c74acffd565201474afc22a85102c4a07505784b0872815f33744902ca77d811aa4806b7b4291c604700a9ed06e9724607072b1c787a4400683b75267842001a33cbb72003),
  (28,3,0x7c4b7b4d570740099401bd3107308989aa4861e700164529c30c66c0fcae8281d586b01d73a4703ba660981028d7e3465066947c620d462),
  (28,2,0x3057589d4007f091db7a1b9487e05ec88e77ee27800cccccd9bfc75),
  (28,1,0x12ba84044408202e66531713c80),
  (28,0,0x116a1a3d11a083),
  (42,6,0x8881381f2008c0038d5b9bacc8a027a27ac5e3c88059593eb37d8850d26f2a8801484050305ecc5c8820432ffbab4007f01139daff1147e03a61dc08d607d00a068b252207b03b04b4d809c7a006f034072f078011786e8b1e4700641be9b9b406f07bcd627a73c6e00b971bf0f386c05b6c93197d86a02c64c7f6e106903043fa9b81866033333366a88640082331ca4d061048577c80b5c6005b417957df45c012322eecbbc5a02ac0bd6ba985801dd076047c0530460834a194051025f88db853c50047f310916dc4e00ab8acd41b04901b1870c67744800c0698f0cd044037de3ce6da8420058e5b4ef003f0400000407143c0400000406643a004759ffcc803700fa9dc70d083500cbdd778950330916183af17830023562bb7cb82e002de3303c382d01d8bf6ab1a02b0347a193f3e82a037a518132b428002de3303cc0250364fb5bff5c24002de3303c6021013a6d089e001f0400000407341c00f5db935d401a009308fa10181900adccc8164816001c47bca92815008c8f7e0fe01402a196cf622c1201784b555fa810002afad3be500d015ff115ac140c028d7807a0540a010c67729d4007030af6803080060595d10596f001018c9280179000),
  (42,4,0x2799a4eb580af08995312023cac0ae7f95e50e0a7040f00385844a600a326d764b0a306be1b655d48a10c3f515134c89d0526ccb1af709c0a4d41b71df8980360ed9a97e09705e58e796e44960797278c39ec9403bfad9e67409303be32e56ecc9200853930d1c08e01e88a92ca408d),
  (42,3,0x5d062fd8700bf030d3538ac98be00b41f08747cba01d20377a350b9025d440b2900b50004bc2e0f34b40793ff9ecbd8b105053959c210b0),
  (42,2,0x9e6c5508b6cc60d3d17d0afa8c501ac9f4976a0c40c5053ba0098c1),
  (84,6,0x6b3c010b61137041481a4170f36067a46964351330169ccaefdb33201636cf18c412f02abd7a8e7e1250094256cd2352401d80c3c0f3923010b669ecf052205c5c6645087200663112ae9951e084e5e2b854918012158300fc51601de45a96521150179bef2e04b14008a2eec4e09110b21936fb3270e095a635b6c590c0484f6a9de650a023db071b5410704d29f0ca91b060aa4de060f0d0402920131fd8f0200abad3feda1010455aacf41cd0003916f5b8a58fb0564a8aa050cfa005198ca0fbcf1072697cd62ccee019568fa01c2ec00a1189490c8eb078cb54ff1f0e9000153a5bc92e8017aba19549ee4036091daf6a8e3032a3a1daf90e2036ab27a0600e100f4779eb330d90024431d4a76d40192179d7738d3037d4d97a802d203b8c69961e0cf00ae28598a48cd00dd4487e956ca00cccccd9b6cc9063ef7bc0d50c30012a66511f0ab03838b0fd962aa055b4af9d11aa804b0cfdb6b00a50093863ebaf49908487cf34cd087008da9743bd0830abb1856d5b6800700fcf603ce6200aea08e2c985202b9482b045a50050d56c8b22a46009255f14d123e008a1ae226be14004b650311800f001e91c300500d004c329b166c0502f3425e2b6202),
  (84,5,0x93da14164f58907a2b597e5918704e46d5113d1840b46908012fd8102431cb6c0b97d06cc4c64524d7a07d324e0e92579019e878340a378019fccc9561b740b24be61d4c16f075f13e50ab56d045d021d4e31690857d3dc2475680e352ffde3f165073c74796e616408b1ef85d1c76002b0c2ea97015f008e9e8c26e55c0531b8b7e4595a0f67c4bcce915506d47d92c0095102d58d5163a14f027cc57529994d04dde01083ad4c011f497dc3994b00663e664ca94a021117f7909f480434205a98a1470759af45798742009c411403e14006df3767b7453e04fa9247bde33c),
  (84,1,0x48bce814707900340a9b7ae5b8c)]),
  (105,[(1,0,0x147d73152200),
  (3,0,0x12a14d07c8208),
  (5,2,0x316d64323f406008128c6b4da04001c86871ef60201beb7ff1b5200),
  (5,1,0x1bdc604e1fa10012a14d07c820e),
  (7,2,0xa19e1ee4080c01cddf0d2c720a018d0da5ff0a060098412377f404),
  (7,1,0x12a14d07c8214002e0c8d40ca12),
  (7,0,0xb7794e02f616),
  (15,4,0x42b8e828346360276b8ae4c203400d7cf9c0c16320a67c27bec6630004318fddf4a2e011c6c75cea22803dce7b2e9ce2605aa788b7aa0240613ad5393fc2202719d74e40e2001e411066ef81e0105babd59b21a00a1a0c9c3021600093478acae10018e78dbf9040400e0a62f530a00),
  (15,0,0x31498012ba238),
  (21,4,0x11d760bec8238008e89d3033e3607712ae540d23402d49d15184a2e031f85e8fe8e2c0290bd1eec362a001543e0b8682002aa3eac67d81c002e08b5fe241a01686ef950ec18012d2da8b9ba0c01a3cf9ef4340a023b1984921a08018e78dbf9040600283db365900200decf1ee9d000),
  (21,3,0x3eb1f2c05704e003cb52adb444a02777f443024480495a049b39646098479c012624205efd0dbd5c43e0324f0deaf5e3c021d8bcf5a763a),
  (35,4,0x3f96d20baae5a01f5b503266c5603bf177781184e01868f7420484c032461b504ae4a01a3a9302c7c48017a5737f0864403afd52edd02400160767245e23c03e748219f423a026ca78eb18e3804878133137c2a00d38e68e97e260212190b04841c00283db3659004021974dfe80802),
  (35,3,0x64ab27bb3a7e030ddecca5267c05caa172463c76013d90a0f3067201cb7ba918ec6c028730dcc5b26a06ef99a09d5062042e9d43f9da60),
  (35,0,0x3b993b4739080),
  (105,6,0x57e8e90db05380667975b596136007a4977ea7d34018e5f4421ab32023a4c1dc5c73007e300a906e12e0a0000b398512a06dc7517347f2009c72ed028311e02b2414c6dc91c05935c288057160a2ff11faf9b0e020e784ac3670a017197d0e9b306141a397a7f9efe00b771cf844cf8030cd4bad906f202db86d46e2af00834c8507320e801257558cb7ee400089bee3172e2011b9252a342de067cbd05a92cd401bcf89f4b64d201a6c1165e86cc04ab31dfc6e2ca0992008ef1dac804f79fc1a57cc600d215076a90c00001941263b4be0797125ea308bc034734d095f2ae0263fbf6548cac037828504bd29e00f84b36a9fe9a0089b451de5e9803a3bee4562092002dd74c6d568c00ca98cecc048800995c92fd108601470b9ee7f27a03a8a5a2ce1072012362b8c1466a01b209750e5668037b3771bdc66203b4ca6f9e1660001d3c31f3cc5e001d3c31f38c5a006930da612a5400dbd8096870500098412377f44a001c86871ef63e007b61a493ea320102bc77363030004180e8094c2c00fbfa72984a280259174fd2fe20004b412cbcba1a00b91a8b14c81801c2afbfd4161400841e01c33210011b8a8efe3e06002236a4eaae0401d3f0489acc02),
  (105,4,0xf65b38b13556a0fe2ec2cf5556800c824fa5d4d66070f5927d52b6204b93eebed49600107ccb6ce79580c22a931d0f95201b05931b7c15005432d23909b4c04260635da374a05c5af5b56a148049c2f842cb346049b517d9fd944059aa5d2a6db4208d1deb7ac4b3e00fff9edda8f3c),
  (105,3,0x102f507184258c0d0d6ed35c578803bf134279b38603878304f35984026ec75516917e029891d62ecf700b675cbc95ef6e067b75f514236c),
  (105,0,0x50c70781db8e)]),
  (140,[(1,0,0x2865f61e8001),
  (2,1,0x3b993832b880104a0f4adf28400),
  (2,0,0x21664f769e003),
  (4,1,0x1166cdff42007017c79256cfe06),
  (5,2,0x79152d7c7100603b993832b8804004759ffcc8003002afad3be5000),
  (5,1,0x8f87e5343e00c0468fae2ef2009),
  (5,0,0x5118fc26eb00d),
  (7,2,0x1f3c8ea9df00c00106da8e1980a06582dc1dde80600f6bbf34d2001),
  (7,1,0x78fcf034101003347e1562500d),
  (10,2,0x34a9044c7e81600904d93ca800f0124e085951c0a009e5680eb9003),
  (14,3,0xbdc8b7221f8151e0136437d3013015b1fae40401000d218a8a4400f028ef1dbaa380a032a507ac1a00900635817756c0401e98ec67cc001),
  (14,2,0x61af99bd2cc2404942d9b93ec1e085b7447a5901b0306cd51c9f418),
  (14,0,0x159cf93bc62027),
  (20,4,0x4e8598d6590370cd13907b9f03601b17a84904031073f0ae7a67c2d02a8e7673d402b0269d5de42142a00ab8acd428e240175933187ec22016309e9ad502100a6677d44761e01088de9e9801c06eee08c18740d05d98851eba60c04fb1f7a26a409000d228b9cf4010058e5b4ef7e00),
  (28,4,0x65df4cc70384b046c8b96cf48480213a5879bf44505e6aa5c84884304fcc2119b803f06aa630273f83c02c669204f4a3a0790710d1b3833038af55c61be2a0e50e99416082800947b7afb561e06554b3484281b0ad063f0506c1902b0ac69b2200f04fb1f7a26a40d004502ffea5001),
  (28,0,0x5a3bdf4a2c04f),
  (35,4,0x2795e9815503d01e733971f283c0a18b549f0903900d69b02f6c03700b78cc0f16033015bbf3ab8d02d061e497a42a02b04771dba65402a003178de8b00270006b03665581e023373b394f01c0553b90d51901904d842975a8018009e5680eb900d01caccf96b20040033bdcc82c001),
  (35,3,0xcc8893f53055027571f80b605205a7357037804f005ca98909704c03499709a2204b02704f0a764049028e1e31d2184608e6ff8302e043),
  (35,1,0x7cee0e61ca05b07ee87a5980057),
  (35,0,0x247c4e2484e063),
  (70,6,0x658d3393040b20e4c2fccf570b10b4aee2f9248a6072b26354ea0a308d74ec60bc4a20394de62f9009f0351db89a1389d0005ed79870c9a007689fe262899050d5612da30960a6932f18f58940689aaba71e89103c6d46263e08a05acd7c9dab888014ccce69ce88500e57a56e3dc840e43b849e580810954b2b81e007f0c90a056718078003cce72ba007503bdd13b7d1073117d3ad120a4720ab996ff565c7002badc72c4406f1c511444b3d86902af1f2a696c6609d4ad5d78846403ab67e708b061041746757840600657a069f6d85e00001feb0d585d013fb7ebf6145a05c401bad2f45800fb451b18e05400da69227b385103b1011341804e02b912488b704901b1870c6774480cad78f662104510feb154e004420199c952e540400058e5b4ef003f040c435ab5f83a004759ffcc80370833381031543001deae949a5c2e006530a48a402d041be0d683a027002de3303cc025000b2dc8d1e02405211052209822002de3303c6021013a6d089e001f01d3869485081c009308fa101819001c47bca92815018ea30398e01302010ec82b1012010e1615abc410002afad3be500d00e98f32cfa40a0157cc75aec007048be8e2b710040087099e138000),
  (70,3,0x3f60b05e574c60af99d524520c30c759ab5a358c10513e67b0cd0be05b28f306e88bd070104680980bb02400f44b064ba072fe413a530b5),
  (140,6,0x5bfd6b0ee014b01b9893786954805429c271e014703d141b3e4074404a48a823ba942060cfe566a1b3e00d97b5c46613b030175bf9111360c9ffe879e812f02fd6f6b6edd2d03b3e8623f1b2c00ab1e697a912700176b52de5d240011d1dc06e52101be0d7c882f200e893a5e43731e00ddab14fb831a0e19d766dc49180eb725516d61170043eec81ec51509745b96a681120c5ef16f28ff0e03d21cd3c7e90c002db784c1e90b018aa24552250901d8421a7b810605abfbbce4e10500624f542e35020675e7b7f1b300012ee8cf0e4cfd036db36387fcfc055cfcb9c2dcfa074d0c84460cf90590c8538470f706d8580b9790f3061443b90fbeee0521ef52f8c0eb04b82ff7be30ea0da08237d2b2e202364b793dc0df0ab4fbd696a0db00acd63c36b0d903095298af4cd80870592006b2d60a9134fe21e0d500a1d4372cd0d200ae28598a48cd009052f43412ca24b544474d20c707766940fc2cae0012a66511f0ab04b0cfdb6b00a50093863ebaf499045bb9815ca88d08487cf34cd087064532282540570003f5e2d5c452050d56c8b22a4605c1969854d83100fd74b237a81800003a3877100c0094f60bf1a0070041956b42fe06017e1dcf4e4803),
  (140,4,0xecd5a166cd7d099ca477601378043ae6e8db5f72026b0c8b4ef16b07861713c2c9690c1bc753430f66005397d4f2496504f4098dad55620c8a4d48bbaf6001ece3d6271f5c113dbebf14275a122a724be98d590123d6175da157087e96263b0d540c684b2ebe395100d60f669aed4d),
  (140,2,0xd55e5456bd58907884443bb83860855e839b32184002de3303c4d81),
  (140,1,0x268902db8d90101b834a85cd8a)]),
  (210,[(1,0,0x299f00eb70800),
  (2,0,0x12a14d07c8202),
  (6,2,0x549c4d37f1c0600e0a62f53960400147d73152202018e78dbf90400),
  (7,1,0x4abfce57cf008017816f2e76806),
  (7,0,0xa96171c12ec0c),
  (10,2,0x9a48a0e6350120472b7e7d9820a0003d8b0797e080075cf6a2e1c02),
  (14,2,0x1a27e2aa2020a002e08b5fe240802426d69b7b40200283db3659000),
  (14,1,0x34f1ad008ba1001430c70bc280e),
  (14,0,0x4a934007f8018),
  (15,3,0x6e2b9be4ebc1a0091228929d0180c1df6960b6016017503d30b68140050d80aef54100042e5d142780e0124e085951c0a018f4ea87f2c08),
  (21,3,0x15b1fae4040100297223226140c028ef1dbaa380a036e91f140e808005a2acc34200600f77089217404036e7884d69c020080000080f400),
  (21,2,0xd3223e983822049f4609de101c04327a35d828180042c5cd9b7014),
  (21,0,0x7c8a16f3e1824),
  (30,3,0x36fcc8852681e07a268ee494c1c019aaa4a38aa180316d64323f414008128c6b4da0e062d7815856c0c01fc30be50e6060125796401be02),
  (30,2,0x4d2d3740aa02e014d2a57ad462c01c1c8c6d84c2a0459160c72aa26),
  (30,1,0x6bfd08a850e3601d8ca79703e32),
  (35,3,0x1054f0545241801306fec87d814036e91f140e80e0175b0a0afb80c00508e47f7780a0124b229fa0408010fe12a3f98020260abf68f5000),
  (35,2,0xbf829c4253436040ecb5148883203b72a3194b82a0dbcf5ed0dd820),
  (35,1,0x48fb0dbca243a0626d1c4e7d038),
  (35,0,0x6b0784e17083e),
  (42,4,0x3857223c49a3c038963fda4f43a0928052c86bc38019f6788a0ce320420e5d587202c00fa383d75882a14b31edac5e228001b763b82562600cbe45709b222018cc6b1a5541e03a8a5a2ce1016018d0da5ff0a14001d3c31f3cc12006930da612a100098412377f40e00945b7f612004),
  (42,1,0x36141ec7318440e8c93758a6840),
  (42,0,0x111285d888964c),
  (70,5,0x92ad565be12780bbdbaaf2b56720a91643fa14c700c3c9f0603546e0be3e1bfa93e68051e82d16c346600275bb416a664010d73bbc76a621083e8be18525e02b2b585bef65c0b23cec7a89e5a020e784ac3665802192ca94e78560fc1ca9fdde6540f614f33ed5e5008308fd693e2480ea9d5acc3ce4605b0f31cb3f8440b5d21c22b04420898f46b833c3e037828504bd23403a3bee45620300481b55b4cf22e00995c92fd102c01470b9ee7f22801b209750e56220098412377f418065a7102840e10003a2d02e3b20e007b61a493fc0a004b412cbcba080102cc34ce5a06),
  (70,1,0x252bad60e0082060cef0d2a6c7e),
  (105,5,0x9ac835264ec7200f03fcf9630700611779ff2246e0285b99a7de46c05650cb6c1a86a0214446fd9206803333ca4fa3c6607738166495064049cbe397d8c600657a069f6d85e06e130a7b3205c018499ca64585a05c401bad2f4580237911a0c18560039d6acef5852025f88db853c50047f310916dc4e01b1870c677448021e1a43f0044410feb154e00442040c435ab5f83a06c58c9a54b8320144578418e03001deae949a5c2e000b2dc8d1e0240025f0d7f9f42201d3869485081c008c8f7e0fe01402010ec82b101200407c92ead40e00208870681c0a0280cb30c5ac04),
  (105,4,0x9de9f6a7430b20979b7468998ac09efaca06ab4a6029cd42aebdc98049a99db21b09600f8950403e892046e660761388e0657ac2e22488c03867c8e77b08a0ccf99db061c88086298e93448860d112c865a9084029dc4fa95688202ef051b15607a00c09c0a82ac7803e50fe4de3874),
  (105,2,0x1a900d2a9408c4000dd73810f0c2037574e59c30be00c849b08b90b6),
  (210,6,0x17b11875441f14097ad24e7555120d2556480cd70c0a9cefbc75a70a120899dc78010606a5152f6743040e5442e2816502112b634a212100042a7791d650fc0d76893a9b3afa08857f470960f8007d2888b564f6016e44202a6cf00e9684ea157cee0e44abbc5efeec1d32cbb983c0ea0cbfe34c0ed4e608abfc3bc776e20764ebec912adc05074867ae26d80b11c7794274d60435fd123eb4c211713c3c7dbaba05f49353ddd2b801a5b934632cb60203b3fc6d30b405055b205426b203e748219f42b0042f3470663aae03a27734fe1caa055b4af9d11aa80385a11886dca4038fcd22248aa204a2899d23d8a000cce1e2746a9c0400fb97ee7a9401dafa3062dc9000d1dfa1ce608e05cee96de91084001d3c31f3de820f429989e932800269f0b6e4e87e01686ef950ec7c00093478acae7600d38e68e97e7400a7b114e058660385c5844608620212190b0484560003f5e2d5c45201fbd8a7d9c050050d56c8b22a46012d2da8b9ba400075cf6a2e1c3e011e05311d603601e118ca0e3a2a018e78dbf9042201accb889e4c1e00445a2722e01800283db365900e00f6b44f8ac40c03436a8c562e0a019d645394900800074f0492f40400e31cfb448c02),
  (210,4,0x1093ea8b9c1764023798002c1762062b1e5680775e08f11de15a895c13e1a32a8a595a0ad140443a495405c5d98676c5460842a9c287f54002e56629fa893c00df2737df53320fd8326b7ead2c009b746291452803d445088d1f240a49c0799c0d2203a3cc9468c51a16a1662f602f18),
  (210,3,0x4d7276cc281840492d08dd6d77c0b6a67eb67797a0bc1cee879317808d3dd46fa5176015a064fb32374141f0f4204ab721057496c0af966),
  (210,1,0x8f74c5b607b901200dcc0cfbd8a)]),
  (420,[(3,0,0x3b993832b8800),
  (4,0,0x157849775e801),
  (5,1,0x34d505cb0a0020047b6b08af001),
  (5,0,0x47740c21f2003),
  (6,1,0xc21eeaca3c0401b52ce3adb802),
  (7,1,0x4cee6b5e730050014b9e162c001),
  (10,2,0x8465981d9240811205d44adb806018f4ea87f2c02003bd6697bc001),
  (12,2,0xba4cf3d90bc0a035c3324ee000900020cbcde740504fb1f7a26a401),
  (14,2,0x2862970f21805036e91f140e8020024c76eead801036e7884d69c00),
  (14,1,0x4fbdcd6d91809110feaca4bc007),
  (15,1,0x3bd6697bc002009e5680eb9001),
  (15,0,0x87c1f9142100a),
  (20,2,0xc586078da60e09e405b0de2c0c00112ef4ad78090084b2ee9d9600),
  (20,0,0x282f856e41410),
  (21,3,0x48625cd6b800b0269a8f9fa100902862970f2180800d218a8a44007032a507ac1a00401552adfedc0030024c76eead80201e98ec67cc000),
  (21,1,0x21c02a08d48013015c7110bc000f),
  (28,2,0x60131460360150cfe30416eba1205dd1fdd61dc0e0a9fb27495e40d),
  (28,0,0xe975f8683017),
  (30,4,0x2276ca2c124180818911f8a201704e06720a6b0130df17c152f1c12036fb13a47481102b18ad336c00f020a90e5ea380e01525b1bb9c00d01aad78d8b240c0047b6b08af00b03b993832b8809004759ffcc80070833381031540605211052209804002afad3be5001006608408c6400),
  (30,1,0x268b64fda301b02a1909f212019),
  (35,4,0x18149bb94201b052463c448c018030d528a73c0170162d6bbaf30160a70365340101501e9d4b0dfa01306f10866fc90110666090c6e10100349ff1b7e800f09111fe539200e032e6faf77e00d00d89b2197600c093f2f6391c00b06c9bcade1800700209918e26005004c329b163002),
  (35,1,0x4f78e174001f042b192f06581e),
  (42,4,0xce2fdaf441023044d594084902106b3e3df21342003f200b707001f06d13407aab01e0a27a9335bb41a157aa85ee9c0190bf9f840d0dc160c99346979ac14000a22a41e84120cad78f662100d083941be2a580c0014b9e162c00b015b8189c4600704a0f4adf2840600f6bbf34d2003),
  (42,1,0x2693c7bd1ec26062d9951726025),
  (60,3,0xfff24e37002706f0656853742403a6b3a8a27823013d947bd3002102742ecb57e62002ab72fa31001f063ef7bc0d501b009255f14d1208),
  (60,2,0x4425b8657783303b6d9657f602f0b6d80707e9c290826293359de28),
  (60,1,0x5df26453a5a3804d74b12594834),
  (70,5,0x527e96493c440050755ab35003f058ba0c4e6503b13a714243d90390346a927fe503608d5c115c318350601775a1f08320669b74b1b002e01e68d3e4d982d0190c2333b102c08824ab58ee02904d57afb373c28002255286d202706a494f84258260adafa6ffcf825029f26fdbfd42410ba3d9f40182206e130a7b3201e09a30fb26eb01c025f88db853c1a01d53f0e7ddc1600a070c6ecf8150403f074093013010a453674681106c58c9a54b81001e35350c4100d029efe46d2b009029b85868ba007008c8f7e0fe00600407c92ead4040197b494bd0003022c50c10d7001),
  (70,0,0x128096ace67041),
  (84,4,0x73864e6d04450971224cfcd84203d8547553ca3e061344cd2f783b033d3ed81b60390efcb471de403708ad56f4692c3600d8ea22d346320301f9860044300504710ee3c02f0e9877f624622e1b5a4f1b37982b225273f831202703705d37ce742000fd74b237a8040020c0bea4de00),
  (84,2,0x49b210391504d0480e3e32e1c4a003795b93a6c48052028a1b38046),
  (84,1,0x99d1eaf5ae04f04509a1068c04e),
  (105,5,0x1f14e6c32c03703a0d75bf33834011860e2562031037db233a3203004416c84c0b82e0460834a19402802b912488b702406582dc1dde822014174d9976021012e1a3b28c8200058e5b4ef001f0403f07409301d004759ffcc801b010a453674681a006530a48a401601d8bf6ab1a01501e35350c41014016b346cd18013002de3303cc012002de3303c6010013a6d089e000f029efe46d2b00e009308fa10180c0329b178ca600b001c47bca9280a018ea30398e009002afad3be500601b841a661f0050157cc75aec003017850dc2a500200ce4b651120010335bd9f220800),
  (105,4,0x9a6dd2886005301db3c4a63b051009576e0ddc85001dc14f6aa804f0b5fed5011e84e04c39900258048003e3ae9148046043a6f0f66f04500c2e0c7299844021999b438f84203ecdf6e262840039cbab380003f0ba42b8e53703e01b11ac654f03c0725af813a383a0262f42fe8e838),
  (105,3,0x2ef8b090a005f013641a948905e10a0dae4b4b05d0a4a18fb09205a0ce2d06a8eb0590d889b4af89058037c14176448560316c4a25f2054),
  (105,1,0x32391ba28c06105b5e9a61de060),
  (105,0,0xe2b89888b862),
  (140,5,0x27347ed4b647506592793653871074af2d856806f0029e0ef3ace6c061d87a26b446905b58959f3e06700109dc2665c6502ccbe07369e640095e3cc0aa0631a7cfb780d7861014f32f617245c005a329cc7c05b095073c2f37c590466fdc3bf205707485e6f30b8530a16791d42a0520a89c4e612c04e11a7ec9b42ee4c0a5d7c63eb604703838b0fd962380129f7b7ad303703705d37ce7436008da9743bd02b0abb1856d5b62a0700fcf603ce2005c9137b37d41d02d7b0b142301a0014e1bb55d415009255f14d121400315bbc414e06000b0c708ec80301c7d00dd70600),
  (140,3,0x7f9a843fb868404bc0b4aec007f0b4ef8b9b76c7d05d3fa0e59d07b085b81f486ba7a0d88653f95007901d3871e03a0770a2fa165bb0476),
  (210,6,0x116ca07e2708d073f08bbe3d08b01040278a11889038ab3fb7140870eaecd9b7b7c860541d26a6af083030e36c24f788209196ddea1187e0af6b183daa87c082f73ff24507b05f95bdc5d307905d651b6b69876029da27d01307502383f9e23ac741bc819f4f7c06d17c9ca7b5c106b02de2d04c9b86a063881695720672b64eb0e9450630faff8a8d5606202c145886a30610377a8504b805f015bbf3ab8d05b09111fe5392059061e497a42a0570489c41f773055014f036ec578540476f92e7ba852003178de8b004f00d89b2197604d0093863ebaf44c0088cde998504b01054f0545244a093f2f6391c0470569104608284607070819b5704301306fec87d83e0006b03665583d023373b394f039029ee38147a8360364c366abb8340553b90d51903304d842975a803106c9bcade1802f0937a56c78bc2c046c72bd73a02b00ccd07c9dc42a00ab58e5bf84280175b0a0afb82600209918e26023006570034d4c2002e31aeab8901e009e5680eb901b0124b229fa041a0a0e02a70fd41801dcf33527dc16004c329b16301100de1973fa001002063c44e3a80c01caccf96b2009010fe12a3f9808003472dfa6180601dc426d3f7802000892961b1000),
  (210,4,0x3b6bb726740ab0cc5f83074ccaa106f81994d74a804cd9b093770a50761a45321d8a40300603e4080a205569e3ff23ca00486df1805609e02a9a68e5aa09c0a401a90fdd09b0a12fb855cf899023a1c0c8fe0970d2cfa7d0828950d76aaba26b4920848e8e62394900c7d6c4b4e408f),
  (210,3,0x7de05e9ab88b9082f87e6f244b81675242c4a20b707ba6baf5624b604b3651f6958b4025eab294c00b00be687cdba80ae08b0bb055ff4ac),
  (210,2,0x36da687c2800c7014d1dd76494c211f37d458354c00c9132dede9cbc),
  (420,7,0x91db7a1b9497c03115ecfa7717b07600291af61770461b6dd77cb760e9ca032f25d75000217af59457401a95153af5973081ad116feed7100b8c92d17eb6e0a48127f2a256c01ce8f7a3c896b05bddc436f816704adac7efca96304c79fba7f916107872f0d14415f00a8503f30f55e121ef8635c695b0cfb4b501e5d581641500ab7295600397b1325695302a1a650332152052251ae0c03500ccfaa54d7a34e02612d1e612d4c05df691122154a0a24f16e350149035c633a63574800e0053a122545000ca3ef7d894411ac84e8fcc94306a45b731d95410169d7ea0b4d40063fe48386813f0243715e85153d012ecbb5cdc13b03aa3db6fc8f3a02079c2120f53902f5db7e7e353808ed4cf3a5b13502052a26d9e73407bbd32607573210e63b30ff353000626a852e832c0a8f8fa7508d2a0bb29f5e69912909f8d10f025b2804d9c68616912707880083a63d260016853e827724018e75eda0a923034df269e87d22007a4b803c811f0dd7105eb0951d0925fe2c38151c015349f035e11b0acc27b72d39190459cac4ebdd140010f2b8aa89110c2a9e422c3910030c393153010f06194173ea890e04818686ce010b0c2caf0d4d0d090a95e5b9a3370804c4020c42810715ce1f151aa1030445a0eed7290111a11d998c00ff00023a1a6d3cfe02a0532d41d4fd05ad59cfdacaf6044f76317fd0f507a8ed8b40e6f40f3a24265070f206d1a8c31228f10a52f55e8380ef00c4005910c0ed0674a0978e60e80fcea7abff20e70c87a3f741a8e50372ad4c7c96e4038724e31018e3043cd1f4c0f0e10841af02993ee00af9f189bfb0de052d77371bb8dd00772acdd4eedc1dbafe90d7d8da01b9fc8fb1fcd8065d9084d5ead417269190b3f8d30d61f7550da0d102703e5889f8d0089c04c42cfcce028e3b256b04cd0b3242ce0278cc0af8aff050d8cb054edb7e28aeca01475708bba0c90647202ea4e4c40a01006efdf8bb076b7e986298ad03a0d2957f12ac05532dc04a90a7083314b9eabca600947b7afb569a0453de0edf9c8c06554b3484288b022d8ceaed048a008ebc313c44840ad063f0506c8106eee08c18746105d98851eba65a06576fd15438580022b24cd9e45102b0ac69b2204f04fb1f7a26a445001532ba4b7e420090034efea43d05df0f5df024320107981581901900ca8794d5841500501b53429810000d228b9cf40d00a794cd6fd408003836ee396c050035b9985e60040232387a5c3c01),
  (420,3,0x1f7b5c265f98b0d9ad6328bd38800926031b6ad850882586d4c59830785cd4074e582132815840bdf8001cf75f5de017f0617c2f0d13d7e),
  (420,1,0x4b6b8b646018d0d8d8cdc2b658c),
  (420,0,0x6f5e78106478e)])]
private def neg : Bank := [
  (1,[(1,2,0x691cf67a417e001c7853807f5400a0b8004fc0b200816175aa3c6a)]),
  (2,[(1,5,0x3b7b87d1d349c040000040534960400000408349401cdd7eb7f6c8a03e3a42592108803486fa5eb1c8203c1088760547e00c09c0a82ac78006d0f2335bc70025c99afabf86c0400000406e86a0400000406ac660400000405f4640400000406106002ac0bd6ba985803b1011341804e027983eb4b2c48037de3ce6da8420400000407143c0400000406643a02485372780034023562bb7cb82e04000004067c2a0400000406c0280364fb5bff5c2403332d78913c1e0400000407341c0400000406d81602a196cf622c1203e399a79de41003b7885dafe40c033f63f984640a),
  (1,3,0x2ec62b1c83cc00397294fb108be0206d07c0d54b4033b9871f460b2038b01ce67b8ac004877a65788a802472fe9d7b4a60400000404cca2),
  (1,1,0x28981baf15cc6029b4a32f8a4c4),
  (2,5,0x3848692ae557a0400000408d3740216a038ca376e015e6934a6436804000004050366040000040715600400000404cf5c0400000407d15a0400000406bf5004000004074f4a0201a981d34138039dde3f8ba13603417bc4e167320214f58326272400001c7775d52001104c57e2131a04000004084d18040000040877140400000407970e0400000404cf0c040000040711060358a24aa7ab000400000407a6fa040000040626f004000004057aee040000040710e803b4e8d02270e404000004066ce20403350e0e36de03f79dea68b2d200aea08e2c9852050d56c8b22a46),
  (2,2,0x400000407ff900400000407a98c02494d54825d840396e30d8bc17e)]),
  (3,[(1,2,0x192747e8206620126df301ea44801d191fe63de20004b412cbcba08),
  (1,1,0x2de40c868e7a008b122e3cbe78),
  (1,0,0x114541cbf8a80),
  (3,4,0x3d6775123d77c00aad155669d780400f24b026f6800bb1f13edff60022132fcb1d55c01960396533d4c0189292f8f1346000b1f62c5f940002def79ef993e0234a3696a9b3403407b8df445240326ff58e7752003b4e165b475180003350a06f6de004542c21d4ab601ddb5ab3ec602),
  (3,0,0x1bcc6ff2d0b90)]),
  (4,[(1,4,0x1989120be042002de3303ae83c002de3303d5039002de3303bb034002de3303ce82e002de3303d502a00da69227b382800bde67f3af01e002de3303d501c002de3303c3816002de3303cc012002de3303c601000a6e6bc42000f002de3303c580c00b78cc0f2000307d21cd7d11000),
  (1,2,0x2de3303b6058002de3303c4052002de3303dd84e002de3303de848),
  (1,0,0x2de3303c9860),
  (2,3,0xb78cc0f0a09702f6ec532e288e00b78cc0f1808700b78cc0f160670128083356a057010d56c4ab804600707b7264f02b002de3303c8801),
  (2,1,0x2f51a6cdc1cba00e550f70f00b7),
  (4,4,0x389a52d72552a002a77c013051d02a84ee12cd11b00c15398111111007ba48313c10f004b1b9eec00ff039889d6f74afc00b78cc0f320f702591f290980f6000c418d9738f300fbcb352370e7039b220146e6dc01b31794a53ad000ac85f23e90510090034efea43d00429842285815),
  (4,3,0x2de3303df975001157a693b16300e9a0459e015f00b78cc0f2915702e1a77881355400b78cc0f2a14700c343ec6e8d4502574d42bae542),
  (4,2,0xb16099c46d89042ec239a6a3860389a52d73737800b78cc0f0b177)]),
  (5,[(1,0,0xfb77fc2d3a04),
  (5,5,0x35a908825158c01492522e07d8603fb395ac09f7a0136a81de1456c019db222862f620061f20880a14e04009e81b60f4a01e00a614a473e01728e3b46eb3800be621388831804023911bf1d14016ff7d6cebf0c013fd8d4a06700032d80326416fc03343210a98cf60400df4e9bfaea03c2b1d22776de0010b13a4f8cd6002def5fd130c000a16052b5e6be007088b44be4ba000b60a7d742b8000e5722b4d6b201accb889ec89a005eeda112009000a7b114e0586600f67a1713b440011e05311d6036009bb33d80d82801accb889e4c1e00f67a1713b40c01a3cf9ef4340a)]),
  (6,[(1,2,0x3e413d82483c001009349cdc0a01e188e69d940801ff032bcb9802),
  (2,2,0x1e188e69ea250052f6af79ff02002b9482b045a1a060000060a3200),
  (2,0,0x7e2340b74260),
  (3,3,0x26616d946ac70071edf3a6e286200d7bf4466fc50010d56c4ab804600d3f1da8e0444023c4adce818320175b0a0afb82600c186e52edc02),
  (3,1,0x2f5122411c0ba02c900da26588e),
  (6,4,0x27a5046e29b22004b412cbca9160558f7093e9afc024b6000aef4f6039b220146e6dc0126df301ea4da029e2188c588d0016b6b8cbe94ce0021ae091080c80647202ea4e4c400a0b8004fc0b200816175aa3c6a01ddb5ab3f0220004b412cbcba1a00501b53429810001d7a452e0408),
  (6,3,0x244ea80a6ef6e031fa3535bef6a01d3d61ac5cf5e067c1c16440d5402853072f92142007241661c792e024f96e55c732a0076715924e928),
  (6,2,0x4e561f5e74f8602c09201598d82030cb7084a9b7806139cbcef5370)]),
  (7,[(1,1,0x841e01c3ba1000f974471a5406),
  (1,0,0x197adb018d028),
  (7,4,0x186b1cf9d06fc0112775403e6f600d8e35ea98aee00ce24bea1d4e200aecc7beee6dc00cb5ed42c84d802bec9120f32ba00a3225feb3aa601b3afcb9b7ea20400e8d360d6a00400fb97ee7a9400d1dfa1ce608e0269f0b6e4e87e00349b662592580000000000623001e118ca0e3a2a),
  (7,3,0x2dd05bb40236e003e8ff2fe71660376deaaa5ff5a0556d3e021274803c5ac04d7c52c00190bea280724035ff72524ef18022d17e594db0c),
  (7,1,0x51bc57de4eb86003ef367d5ed78)]),
  (10,[(1,1,0x354fb8599ec0403555558b04400),
  (1,0,0xa22a41e8412),
  (2,3,0xfc97a547104e00e8c05d7c044800aaaaab55cc4600f769f98bd2420053f68475482e01accb889ec81e00f67a1713b40c01a3cf9ef4340a),
  (5,3,0x230b2b297a89a0288924860089002010df1921c8e010d56c4ab80460297223226144001dc5b972d343600c0b4a090c0340014720c8b302a),
  (5,0,0x3baa5f33540ba),
  (10,4,0x12707ebb7f7540341ccdd7cdb44033ca02028e94202692c0d42fd3c01f12a9e79033004afb301bb3b2a0224e4ff8a572603c189face7512025e5d67b0b708039b220146e6dc01e0fac4e0cad000b1cb8dfeeac400816175aa3c6a06576fd1543858001532ba4b7e4200fb77fc2d4e04),
  (10,2,0x155c423ec29840441b2f5c9457a019ebca5151b6e0236a4dffb1968),
  (10,0,0x301dac7d56b8a)]),
  (12,[(1,1,0x1b8a76e67b020003b9f50e9c008),
  (2,4,0x71edf3a6e282005ff326e04801f00d7bf4466fc1a00cccccd9ab81902bd3913d7a01700077d94e7801600cccccd9b9015023c4adce8181003df6e2650800f0175b0a0afb80c02df72f160200b05ff326e05400700e447af65580504c77b0822d003039a04037ea00100c186e52edc00),
  (2,3,0xffe01e7cf033005631da3afc32005aff3a35002f0033b7f1fcb02e0019278095402b00da444031c028002239dd87f02300cccccd9b3021),
  (2,0,0x28d405253f03c),
  (3,4,0x19278095404102fced368e903500b78cc0f1603302b2e5d04ab03205ff326e04802f0128083356a02b00cccccd9ab82602bd3913d7a02300cccccd9b902003df6e2650801700707b7264f01502df72f16020110571067bc6800b00e447af65580804a6edf67de00503177ae4cf9802),
  (3,2,0x57217898e85600d21e9718804d0007e527cd0047023df31d1e8043),
  (3,0,0x2c02e8385005f),
  (4,4,0x47b9f258f8710459a474c7d07000768507e5fe6c032af4c543086b0051f10f86066a01e61902ade865056f04f64ad06200bbacfd56166002989fad35405f02fcaf421a285b0021eb8e7c005502066f8a12b84b00cccccd9b244906b7b4291c60470252caacc4ba44001a33cbb72003),
  (4,3,0x67298817a388302243bd7ec58800075ecc32aca7e00d21e971ad87b032e80b4bf527800cccccd9bfc750175b0a0aece7400a45d0fb53073),
  (6,6,0x2de3303dd89d03b7b87d1d349c0213f3ac90ec98007cc43205c09703d21cd3c7949603055006309c94039adda9b0009300cccccd9d408c004ee1519ce08a000551c97f308903c5aa30bd5488002d5ec91fb885031a8c75afcc8200cccccd9bb48000955786b0007f043de3215f3c7e04b8ed9678a07b00d1bb8e3dac7a030054842ba87900e56ff12ef07300d21e971a907100cccccd9b246e022eb67f6fc06c05755ed48be46a03d21cd3c9ec66033333366a8864048577c80b5c60012e67efd6d85d02ac0bd6ba9858002de3303d505502817a3048b05103b1011341804e027983eb4b2c4800c97db7a7d043037de3ce6da84200bde67f3af03d0400000407143c0400000406643a002de3303d5039003b9f50e9c03502485372780034023562bb7cb82e002de3303c382d04000004067c2a04ac85f6455028002de3303cc0250364fb5bff5c24002de3303c6021001009349cdc2000a6e6bc42001f03c330c78fe01e0400000407341c01e188e69d941a002de3303c581903f8826f1efc1602a196cf622c1201f76a1df820100241d7bd00600c02f39e84de0c0a01ff032bcb9808006c27bde080070102093193e0030228d2c934580101142a7b780c00),
  (6,4,0x189ab580a40bb0459e1852960b9048fdc24bb8cb4031e628266b0b200faaffdd7d0b1042aa1a7adbcb00214a5ba8900af007afd1e7f98ad035d1e9e2bbcac01fd2382ae30ab004877a65788a8002127f72378a500b78cc0f2a0a303c8bc5c261ca204010dfd2bd0a10325ab34f3d09e),
  (6,2,0x4f9ba8a7440c101f1b2b3f1a0c000a0e6cf4b00bf002ccca74ad0be),
  (6,1,0xc03ee7c130c50be8985f920cc4),
  (6,0,0x65ba3a9dfd8c6),
  (12,6,0x379760c6415f00b4146067af5e045b8e534acb5c053ccd7eefc15a02631663459d5502c50e127d955104dd4b88f5814d027f2c668cb14c04000004074f4a014ef92dc7673e02f57cde73f13c0201a981d34138002dc187647137039dde3f8ba13603417bc4e1673200a3334031212f002de3303da12d00faaffdd799290155c222d20b2400d21e971959230525185a9d712001d9177671811f002aa4fd6ac51a0400084cd309180065db5955471601c83a11830d150179bef2e04b14044ff3bd46f30e03d21cd3c7e90c00e6ae9b4a210b049faaa05bad0a04fef7aa91e1070497de9d747b06002de3303b510500abad3feda10101a311c4b8650002abb3e1455efa00d98806b4f4f800c5dd098358f30300953bb504f10548eade1096f004000004057aee019568fa01c2ec00a1189490c8eb03d21cd3ca46e803b4e8d02270e405a1cd19fc8ee2047963a19f2ede002de3303c38d900ce302433e8d40192179d7738d3037d4d97a802d2024d3d0af4a0cf0057ee0f3638cd00bce8a48398cb00cccccd9b6cc90700fcf603ce6200aea08e2c985202b9482b045a50050d56c8b22a46004b650311800f004c329b166c050035de580dc802002a4ea15c7801),
  (12,4,0x56ef21a62c98c00cccccd996f8803927c36c9bb8400faaffdd69d8102e85902fb017f039ab54a2a6f7e02ebd82fd5f17d03848692ae557a020c6cd03ae1750565376a3dfb740a00a55c2d416f00709477df7d6d01307b2909f1680446fdc37bed66002de3303f0d65039cfe6d094b60),
  (12,0,0x12f9679556d90)]),
  (14,[(1,1,0x22737aed904060452411c696000),
  (2,1,0x22737aed840300128ba59fb502a),
  (7,2,0x5cca80a374476010d56c4ab8046002cfac5956c340097c0dbc8b01e),
  (7,1,0x34ab5a70630a002f6ec532e288e),
  (7,0,0x322fd9d1a14ba),
  (14,5,0x66564281c578c00a9aee758857e0156a3cdb237780262e7f1b89d740c68ad77a2157202f5c60d960b680b12470303d154001c8ed2c1174207f70a4fe7212a014faafa13092003bf088dd5bd1e01b968371bb91a01b8b229e6f0fc0146a7d5059af60bb39a1b0cf0f00a7b407e8cdede02ebf9911d36dc01e0fac4e0cad00111649caf94ca03b518dff40ec6015dadadd310b203a0d2957f12ac012bbdc36fbea8078ff259ff82a6022d8ceaed048a0225c0d0496688008ebc313c448400841e01c3ba7600816175aa3c6a0197adb019222800841e01c3321000f974471aa806)]),
  (15,[(1,2,0x2e0c8d40ca12003f36f31086100037d95ed3f80e0098412377f404),
  (3,4,0x90b101b1564e003cb52adb444a04715e2fb024460061f20880a042017543caee7840008e89d3033e36009bb33d803428008627e361b22601a9a57359a62001accb889ec81e01e6d49678161a00f67a1713b40c01a3cf9ef4340a03e2695671ca0801a9d7f9d4360201a9d7f9d44a00),
  (5,4,0x42dfd44b48640400b44eaf8e6000f02afc57ea50009f142d7a4a4e04c3271fe4704800646b46afb844002deee3897642022470ce54a0400338a7047e403c00522a48df1c3a02a2e86b9e9238011f6f4d7ce22c002e62099a8c1c016d22cefbfe0e01a9d7f9d43604009f8090da4a02),
  (5,2,0x64ab27bb3a7e04008be684327c03757e58c28478034299faad1274),
  (5,1,0x2de92b712e8202ec3372cb0080),
  (15,5,0x2c36f7a325d3c03344a44c95d380129766843e136013f99c72ab934005d66746a3d2e00b186b301592806a0ac5138511c004b412cbca9160100041266331202d52ea774cf0e00a9ab7cb05d0a017197d0e9b306002bc0249f50fe034693d43ec6fa0021a6e2d9b6f003280982e3aae8035f18f60b76e2003cb52ada18e0007ecb62a4d0dc067cbd05a92cd4001c765d6866cc00b1cb8dfeeac4007ec9b3dbe27400816175aa3c6a037b3771bdc66200c76548fa92500098412377f44a01ddb5ab3f0220004b412cbcba1a002374514b4418009be4beb2e00401a064b0e8d202),
  (15,4,0x36dc16b6b258a019a9f31823f8803878304f3598400866cfb1dab7e00d20627728d7404aca6ee7a9770053083d648f96e015c5b278af56c0106b4ed5bbd66006f32eee52158001c7853807f54007b6a64f10d500339eac1f10b4c00b76fad2fc94200754053c4b7400292223051213e)]),
  (20,[(1,0,0x7f0776a1700a),
  (2,3,0xdd10f01d4018004af6cd5f0016012d9d799c0013015b1fae4040100297223226140c01cc69f18fc40a032a507ac1a009027e4daf5ff001),
  (2,2,0x1fbf8a955d8240042b4dcd3801f01e5908bb4341e019e31b817781c),
  (4,4,0x2b4b58e96a04f000a56339a904e01acb65cce984b055b91a798784301db97aa785e40026c46c410803f004b2226e3743d03555558b15c3c01e764bed80c36025e5d67b0b6340790710d1b3833023e7762dd082b0369c7653a402a0345e7a7907e2802b0ac69b2200f00825da7a96001),
  (5,4,0x239bfcdc804f00b78cc0f0a04b048d809dc3d0490412bceee148460159f222245840003ee66343f03a00b78cc0f1603300743ba226a03105935dc935202b00b32a3e80282400c8df65f76021061f9684dae01904d842975a801800707b7264f015025f8be24e5004002de3303c8800),
  (5,1,0x4e66e3ae1805b029056a82fc055),
  (5,0,0x93b96f41c0063),
  (10,6,0x27d22da8d20a3056415f6a34ca20051ca0f95809f049a65e907989d01c236a03d2c9c015fb04eb2989a0414c427cba49608f5a6369a84940776a25777d09100f719592f9c8e01489f986b8c8a0251e643c6b888014ccce69ce885026fe1ca5a188203f51a8570888105190772b2007f0121f52c85607b032b566db5f87900419493e34c7802a17b0e362073023fc92fe094720032e8e218687002bd7ed97e786d02a436c2f8e06c0327722875046a002576ead1206900da282380a067037cfc547b406605d418f3b4ec6403555558ae346000aaaaab56d05e002de3303ce85d004b3f9068005b06872c81f13058002de3303d505500fb451b18e05400da69227b385100a09fca19404f03b1011341804e027983eb4b2c48037de3ce6da84200bde67f3af03d040c435ab5f83a002de3303d503901deae949a5c2e002de3303c382d0086db8f5318280305566b59a027002de3303cc025000b2dc8d1e024002de3303c602100a6e6bc42001f00e7d369a15c1e01d3869485081c002de3303c581901754006c8b4160097e7104bc01302010ec82b1012018d34de443c1000758147bbac0c009a6c2c60e40a00b78cc0f200070381588393c00400fadac2d61003),
  (10,3,0x10150c0cce8bd08eaccd7fa60bb00123df8a0f4ba0014583e2454b80259a1abd858b402630a965e48b201c482843640af02194cb99b98a6),
  (10,2,0x6ae95f39e0c6023bcb042be8c40213d4d63400c0028f50c1763cbe),
  (20,6,0x4ae74512eed78025e1b8b59757400220ef4c4416f01844d9af8296e02cfe559a5816903d21cd3c64366002de3303f0d65029d54a558e16300bbf5d95ab16207a47efb786d600119e1219b3b5c03937d7b61b15a037b3a85ea855901016c8a1a75510190444c7e3d5001ec0ab520154e018d77c314b14b00782f03cdef4a007cc01c7a3d3e01278b70bc3d3902942c39d7eb3803f0983d95f1360524e9368f0b32004983d367412f05f40eded2b52d00d90808de332401e17bcf493921011d5f72d5192003a75fa3f94d1a03d21cd3cadf18002de3303cb11503278e90326d1402f63223a6610f098dade943fd0e03d21cd3c7e90c002db784c1e90b04000004071106002de3303b5105066cb11b6a9b000337d9b06facfd0400000407a6fa0002a943dab8f9007f07769f60f1066aa75872cef003555558ae4cee0053f6847548ea032772287328e8002148732594e50393c5689e6ae405aaaac241bee200d882f0b5a8d6002de3303b68d500bff9065ca0d302511464303ad20057ee0f3638cd0268ba705074cc091db6fdca00c7064532282540570003f5e2d5c452050d56c8b22a4605c1969854d831008b049874541500003a3877100c0094f60bf1a007),
  (20,3,0x4b78cc4fa438c05cd50d5a8c1890674893cf0ad860220ae507d198402286749314183002de3303c4d8102bb354ab1cf7e0139be42b0d17d),
  (20,1,0x268902db8d900214f1d55c1d8d)]),
  (21,[(1,2,0x7b61a4945010001d99afbe620a0164ccce14cc06001c86871ef602),
  (3,2,0x348d76cbef43002aee85f6f3a260105babd59b21a005edb1d74b202),
  (3,1,0x3640dceecc38037828504c3c34),
  (7,4,0x136a750da207a029b9c26fd087600bb21b18c066c008c9123fed462002de8f54a4c6001f5b503266c560320034a06ce4e0115ebf140ce440195585736d43e00ceac0c3f183c0125ba8e40b03a0274283dd8062a0152581cc5602601e3b70169f81c00a51ccff69202007b61a493e400),
  (7,0,0x18b6e4ef19480),
  (21,5,0xb149268cc6e8010704d93fdae601257558cb7ee404db0f1ac3c2de04465d1fd698da01bcf89f4b64d201e3b7016ae0ca0042ad67a242c805aaa0cb3a02c6002df1674034c4002de61668bcc0015dadadd310b2003640dced04aa037828504bd29e0089b451de5e9804ada43ad66e92002dd74c6d568c0225c0d049668801470b9ee7f27a00841e01c3ba7600816175aa3c6a01d191fe63de62001472c06dde50001c86871ef63e007b61a493ea320197adb01922280259174fd2fe20004b412cbcba1a001c86871f4a1400841e01c3321000205f3798620800f974471aa806),
  (21,4,0x107122c22cb4203f3901658213e001da31532a73c024a444c11a93801ab9b7616613204c0e20b20912e00eea879897d2a038782a0ab3b2203aa316401af1e004b412cbca91604d44b3294f10e0164ccce130b0a00198783756100020ad3116f36fa00b771cf844cf803fcffb730f0f2),
  (21,3,0x26825fabdd36a0016e9c09f7360004366d6ed535e00e858a288dd540c22a931d0f952019e368db92f5002a14c6b3e294a05ac897bb99946),
  (21,2,0xd7f10f530588015a3f72d177840251775073277e00d20627728d74),
  (21,1,0x4fb46926f1f8e0428d3ca805f8c)]),
  (28,[(1,2,0xce137e77200c079152d7c71006004759ffcc8003002afad3be5000),
  (2,3,0x276c072e8501b034ab5a706301602dd336b5020150050d80aef541000904d93ca800f037d93bb34040c0124e085951c0a022f66731e0003),
  (4,2,0xcdaa05901421040f0e28e7ca1e06eee08c18740d0058e5b4ef7e00),
  (4,1,0xb85e7012942a00ab8acd428e24),
  (4,0,0x473a6c6c5f034),
  (7,4,0xa2724bae104c00b78cc0f0a04b0ac40ad524604302795e9815503d03d35025bd583c05c20934ad103900d69b02f6c03700b78cc0f160330143fc942ea02e03984aac8df02d01b2f3e464202b0216ab5c6cf02a0006b03665581e023373b394f01c022f66731e000d01c38e9b4a7001),
  (7,1,0x35894f279c057027571f80b6052),
  (7,0,0x3cdc3a24a205b),
  (14,6,0x376e6c34d08b503bb3f485fc0b107cfe3690d4cac00b78cc0f290ab0cace7874fa0a604d79d873b50a3074555a32ff4a201b0b09234089d0526ccb1af709c0515365a07d0960ab13821e2e8940024cff4b7409301eddc5c49788d0189e92360a88a03fae36b8bf888001989120be08500bc92c6c63884050305ecc5c8820138dab188007f059c163886e87e056d5ec94f9c780395829bd4a07002ffe6349a006f04138730d7746a03986b1688a86903043fa9b818660400000405f46406eee08c17b0610400000406106000de41105d785a02ac0bd6ba985800da69227b385103b1011341804e00ab8acd41b04901b1870c677448037de3ce6da8420058e5b4ef003f0400000407143c0400000406643a004759ffcc803700cbdd778950330916183af17830023562bb7cb82e002de3303c382d01d8bf6ab1a02b0347a193f3e82a037a518132b428002de3303cc0250364fb5bff5c24002de3303c6021013a6d089e001f0400000407341c009308fa10181900b54a5cfe2416001c47bca9281502a196cf622c1203647adf056c10002afad3be500d01418cb7fd080c02ab5a4c0a140a0157cc75aec0070208a5ebd908060276702f3698010241300943c000),
  (14,2,0x533a8b9e180c10280558c5890c005eddbd909d4be002abe4e560cba),
  (14,0,0x5e6c03162f0c6),
  (28,6,0x2de3303c4d81003494ad7ea17d06cc4c64524d7a01648af8bdb57801241905a7816f0113c8e554976e0783c00210bd6900906a1741f16809749670aa1f6602f8e46431a965000cb9866a316308e70dec9133600058bf14c0c15f03d21cd3c8335c03f4eb3cfc695a002de3303bfd59022737aed84156040f6f80427551039c8a83e8d94b00663e664ca94a021117f7909f480434205a98a1470409ee40761b4205903e39efdf3e02aebbc186c136041074ffafb9330169ccaefdb33200c039b15b212f03b34b12b3612c02d609e6cb412700c215fe3307240105eda4f5e12300a0ca8128eb200663112ae9951e082072b27d1f180043eec81ec51503278e90326d14072137432bf50e03d21cd3c7e90c002db784c1e90b043ac0733bb106026fde925535000400000407a6fa00e7998b1e10f704000004057aee03d21cd3ca46e803b4e8d02270e405f05227b4cae2042e36151d64e100f4779eb330d901c29bd076bcd800f9a2e77a50d500bff9065ca0d3037d4d97a802d20212704aafe0cf00ae28598a48cd00dd4487e956ca0012a66511f0ab04b0cfdb6b00a50093863ebaf49908487cf34cd08700aea08e2c9852050d56c8b22a46001e91c300500d),
  (28,2,0x289446245d58c06d733d5fea98902bf68f9d9f18703927c36c9bb84),
  (28,0,0x400000407ff90)]),
  (30,[(2,2,0x2e391263c261001e6d49678160803e9bd3b97640201a9d7f9d43600),
  (3,3,0x1b20fd3cbac1a004af6cd5f0016015b1fae4040100297223226140c01cc69f18fc40a014d3cd29c6008036e7884d69c0200000000001400),
  (3,2,0x2ebadd5679026066a52368950240230b2b297a81e03b95fde38901c),
  (5,3,0x18991142d301e00d7bf4466fc1a01054f0545241800077d94e78016014d3cd29c600e0175b0a0afb80c003904d6b9b008012ebba216bc00),
  (5,2,0x23c4adce8e43200d524151e3c2c0075a1cf028c2a07d191d38af420),
  (5,0,0x2906c0608d436),
  (6,3,0x2d7bb7af00e3801f87c6f80123606357991cd4634021e0a6f229e2c0369c7653a402a081dd2354a38280098412377f40e0240e0ec81fa04),
  (6,2,0x1dbf2b887d64201cc89128e624003555558b15c3c02f3ca924c383a),
  (6,1,0x881d477fa24a00646b46aea444),
  (6,0,0x396dfc73524e),
  (10,4,0x6400f829a4e6e008ad283aef46c093f57197cd66206453407b71c5e00a9ab7cb05c5802439ce7e26e56010bc54e835c5402192ea31c7e4a019be1223f02480828020aa36e4602127e9e4106440134f6da893c42007ec9b3dbe2260098412377f41805df0f5df02410004b412cbcba08),
  (10,2,0x2ff1209b5c8202d8501714227c014a9c35ce8c7203d5557f6ba470),
  (15,5,0x2ef051b15607a00c09c0a82ac78034ee20a8e6c74023fc92fe0947203bb2f4eb1006e028a7890b8986c05029be44ce86a03aadf84b800660372ecfc85b86403dacd1cb3806000aaaaab56d05e06872c81f130580237911a0c185603b1011341804e027983eb4b2c4800415da08aa844037de3ce6da842040c435ab5f83a06c58c9a54b83201deae949a5c2e00642942793428000b2dc8d1e024001009349cdc200057d01aa2b81e01d3869485081c016dc271e0d81602010ec82b101200407c92ead40e002d5e6b2a800c0196bd47b7ec0a01ff032bcb98080258e12519d004),
  (15,4,0x228b8c00000b405c32222eefcb2035467819fa4ac015c2259f7d4aa004877a65788a80395231f47e4a6058898af3f3ca202e9c210f9689c02f1f70504a4980414c956ecec9603833dcb10b49400f23c2c9d488a01f730f5fb08880097b40d66b886029dc4fa95688203165ddc09c47e),
  (15,2,0x8d4abdfc5b0c40241b806704cc0037574e59c30be001051330638b6),
  (15,0,0x17f475390f4c6),
  (30,6,0x39ced129e3b620509968de81d6000c10fe293ef5e07d4bf8d2e6f5c040fa8ffe06b5a04052c32273352023d63ad6c6350051972e2c99f4a0466e29b25b34601380637d545400218f132712b3e01c9bd2bf19b360524e9368f0b32026f5792cc632e047cd5d464ef24060f8d43b4ff2004ea40b487331a08a12ef64d6d180721364612771406688b888fd30e056ff7dad38d0c0c1c708105f90a03432e6a9231060c9c6772d93f000265d5634916fe00e0f5bce9aefc085431444be4f003555558ae4cee02a5aca099f2ec021de7102708ea03b4e8d02270e4009496195a0ce204f3460f89e6de00e9342b0534d602cb64b6f0ead202aa98b1b652c2002def5fd130c000a16052b5e6be03ace28e98f0ba000b60a7d742b8037de9c69b8ab6000e5722b4d6b200522a48df1cb000552d0211beaa01a9a57359a6a401accb889ec89a005eeda112009001134d0cc14e88011f6f4d7ce28600a7b114e058660385c584460862002e62099a8c560003f5e2d5c45202104b68479e50050d56c8b22a4600f67a1713b440011e05311d60360165cee9d6642c009bb33d80d82801accb889e4c1e01a9d7f9d4360e00f6b44f8ac40c01a3cf9ef4340a0126a419d16a08),
  (30,3,0x214eec419b97e043b2278df117c08c0a638be917a05ed3c12e1ad7801e74c0acdbb7407637dc3dc6f6a02e044fb023168036e2c065ef166),
  (30,1,0x6af1aa638b38c02e9e261e72d86),
  (30,0,0x59b14536ee190)]),
  (35,[(1,0,0x1825ebb6bce0a),
  (5,3,0x1e118ca0de42a025ab5d6b0342402779964f4662201e411066ef81e00a1a0c9c3021600093478acae10018e78dbf9040400e0a62f530a00),
  (5,1,0x71eeb0f2d7230004318fddf4a2e),
  (5,0,0xea609568f236),
  (7,3,0x2d49d15184a2e0290bd1eec362a02aa3eac67d81c01686ef950ec18012d2da8b9ba0c01a3cf9ef4340a018e78dbf9040600cb0ede996200),
  (7,2,0x24421a03724602d5766c069442026fb6183a083a01018ed3b89c36),
  (7,1,0x3ac5b2442de4e050a82899c5c48),
  (35,5,0x911583a0ed52a03842e7be8351e008cff11b0d512026264a5f3f30e074242ee928508017197d0e9b3060274840aa7a8f402db86d46e2af006942034c59ce801257558cb7ee400089bee3172e2011b9252a342de01a6c1165e86cc02c77ade5c02ca030217d65f88c600a42ef101d4c00001941263b4be034734d095f2ae0263fbf6548cac00f84b36a9fe9a01dde5db8d528803a8a5a2ce1072012362b8c1466a03b4ca6f9e1660001d3c31f3cc5e001d3c31f38c5a006930da612a540102bc7736303000fbfa72984a2800841e01c33210011b8a8efe3e060105e2b9b6f604),
  (35,4,0x26ec75516917e02ad4d7384dd78029d4452e7057200460484cd216e03863024d7fb6800c824fa5d4d660863e96c976b6205745dffdb47600143f598cfff5004260635da374a0195fc41fc2544049393a6841142003e3295c92d3e000ec61492e13c0667975b596136055f3cfc752530),
  (35,2,0xce43425b4b8c00521748d99d8a022d439221e38401efe9d4b9c980)]),
  (42,[(1,1,0xb30b17f210080014805ae7c806),
  (2,2,0x323bc55c32e120003d8b0797e080075cf6a2e1c02004f946ae59e00),
  (3,2,0x50d80aef54100338b1dcc5c00c0124e085951c0a018f4ea87f2c08),
  (3,1,0x422f5732cf81a04df1110a32c16),
  (6,3,0x5d198026cda2a0050a21131d428007e312c52742008bc843a64b41e01e3b7016ae01c0164ccce14cc1400841e01c3ba1000f974471a5406),
  (6,0,0x10515f6704a32),
  (7,3,0x33d8bff3f8824071edf3a6e282001306fec87d814023c4adce818100175b0a0afb80c00508e47f7780a010fe12a3f980202f3dbbe2e2000),
  (7,2,0x3867065bf8c3a0567c01308cc38023c4adce8e432053026df29b02a),
  (14,4,0xccd5a28166620540f81898e65a0164ccce130a58025844a63696520130d09ac8f45001679c55d3ec4c07bb8de473844804726658ffe24400aae8dcc8ba42037828504bd23404ada43ad66e30002dd74c6d562e01470b9ee7f228007b61a493ea10007b61a493fc0a004b412cbcba08),
  (14,2,0x5603d5361067803a8264e11d47408add6e261747001d73a4703ba66),
  (14,1,0xe2f8ef2d528006719a34e5a67e),
  (14,0,0x222c9b572a482),
  (21,5,0xf03fcf9630700256485141246e0257dab971446c046270d67ba86a03885d2448e8660400000405f464048577c80b5c6005b417957df45c012322eecbbc5a02ac0bd6ba98580039d6acef5852025f88db853c50047f310916dc4e01b1870c67744800c0698f0cd044037de3ce6da8420400000407143c0400000406643a022737aed90430023562bb7cb82e0347a193f3e82a02cdcb8ef424280364fb5bff5c240400000407341c00f5db935d401a00adccc8164816008c8f7e0fe01402a196cf622c1201784b555fa810005859002a840c01fca12f85b40a0329884330d006),
  (21,4,0x2f329aee78cb208c736423e38ac068bc5ad81dca603b7b87d1d349c01ab384429e09804d058236ba89601b2bc3bf9109402821931f718920128f22d5a588e03bac1d2afac8c0149914f74788a03ae6aeac36c880b5f825fe7a08403486fa5eb1c8200c09c0a82ac7800962dda4fcc74),
  (21,2,0x397294fb108be0081dd5c94a0bc001c3146c93cb60231e23f7e44b4),
  (21,1,0xb4cb0abb258c4029272d2bec4c0),
  (21,0,0x2b75c7dded4c6),
  (42,6,0x75f370aa7f6e08fd89508641680eb6cd76cdc566048911dfde3d6404378db95aad6000fbf00aef5d5c07f30a332c895a042ff71ce8335603c6d9199d794c015eb398c9274a03302cfd2c7148022c20061f8d4201ddcf4ff1ad4006f4e38450db3c00e2a160a22f38041481a4170f36043c121c396b3405efaeca14392c00ae517985ef28047eefb3e1c92402fbb8f9d94320134878fe73171800703ba9fdd716031efd34535b1405fd5483dedb0e0bb55e713e190c07c074a252d3060c9a9309357904033d8bff401d0205f1b3d1bbb3000359d59895d6fa07ff7b2c0c56ee03e89f766d42ec005544c08920e4025691c65b42e207e3b74f35fadc00ce302433e8d4023aa54b1d4ed202973a641708bc02bec9120f32ba0113eece5c62b60125ba8e40b0b0034d4a32ec5eaa055b4af9d11aa8038fcd22248aa20400e8d360d6a000cce1e2746a9c0400fb97ee7a9400d1dfa1ce608e0d2f4094adbc800269f0b6e4e87e0152581cc56074052f6af79ff06200349b6625925801e3b70169f85600aea08e2c985202a4d56a967c50050d56c8b22a460075cf6a2e1c3e0000000000623001e118ca0e3a2a006dbaea116614003559b6e0ca08045ff36dcc4402),
  (42,2,0x240fefbfafd84000046eea5c58202baf567cbdb7a042fd7c0ea3178),
  (42,0,0x6489580741190)]),
  (60,[(2,3,0x2e5612869700c010131ead6ec0a00d73568e4000901c82584f7580504a6fcdc3a5003014d3cd29c600203d063c08c3001036e7884d69c00),
  (3,3,0x48625cd6b800b012d9d799c000901c82584f7580804a6fcdc3a5005032a507ac1a004026bb54b17c00303d063c08c3002027e4daf5ff000),
  (3,1,0x15c7110bc000f01e3a5b41fb00e),
  (3,0,0x67f72d86ba013),
  (4,2,0x13a7ac545301302bf7b8b0d841206bb1b7632200f01e1554448860e),
  (4,1,0xc4d2725ae618053bfeeb20f017),
  (5,4,0x362e6527a08120563cbde9cb0110397c8e854f810030c96f0f6000f04fe5410d9a00e00cccccd9ab80c025ef30bb7a00b00cccccd9b900a00b7c64993e00903012f4acdc00700209918e26005010c9e0acea80401eb13452ac003004c329b16300200d432ee16c001007c1d02440800),
  (5,2,0x1e3a5b41fb0180162d6bbaf3016033bc14690b01503ba7501710013),
  (5,1,0x57217898e81c00bf1795d3981a),
  (5,0,0x28e28517bf81e),
  (6,3,0x5a2e2231381e0282372873301a0ad130fc8a08190474c94b0ae01702bd7ed97e7815000a22a41e84120044f71e9a600702c0e313ede404),
  (6,2,0x23bc1fe6ec023032ce0a77a7821009dd0ddc90820016185697c001f),
  (6,0,0x17c5ae1d0c025),
  (10,4,0x21836c98f803901c7927b875038023dd5a0ba20350102312eaaa4340118075e387c3200a57904bd402f01da00ec8fc82d0457f6615df42a0594422b168828034ee20a8e6c260142f1f43468240237911a0c181c004b46c051201106c58c9a54b81000407c92ead40401ff032bcb9802),
  (10,1,0x2d41820f8703b00f294a6f9bc3a),
  (10,0,0x26ecf98d29041),
  (12,3,0xf49fdaf0903b050ce8cb5db43900d8ea22d3463201559a5318a8310053f68475482e06bae6aeae0027000000000014010020c0bea4de00),
  (12,2,0x54ecbfb5f6c48003734fc92504700bbf5d95ab0460014e1bb54cc41),
  (12,1,0x49b210391504d019fdf9ffa304b),
  (12,0,0x19e8121b804f),
  (15,5,0x6059ad3a784e003bab950b004d04aaa2f835884803475492074047001c0216881044021999b438f84201f9168388384002aefba0e4003f01e5ce6e22e03d05b24e1c4d303c01880b5843883a0000cef3ffb036002de3303bb034046f2fc9f0482e004b3f9068002d002de3303d502a02817a3048b02800a09fca19402700009e51b0702100bde67f3af01e002de3303d501c004b46c051201a002de3303c38160054aa01a78013002de3303cc012002de3303c601000a6e6bc42000f002de3303c580c0097e7104bc00900b78cc0f200030291da005b9001001e929a8bd000),
  (15,3,0x80535c0a805c05d8bed3e8105900faaffdd7d058033c16fa394057028164be41185401c596199a80510146cb255f6850017e3ff6b3004f),
  (15,2,0x234803be7c86004d92bce31005f03e0263f84f05e0242f91f5b405d),
  (15,0,0x4ba57c97e8062),
  (20,4,0x15b557c13f46a02bd770575f069029fc42666d06702ccbe07369e640033b7f1fcb05d0093b61f5ca65c052e6c6ec8ec5900d98806b4f452020ac91454824e02783d5a7c98490700fcf603ce2005c9137b37d41d02d7b0b142301a0014e1bb55d415000b0c708ec803004c329b166c01),
  (20,2,0x24d5b06a8287b06741f088d827a0699e5d269c87902f9ce9706106d),
  (20,0,0x80bbcbc85007f),
  (30,6,0x6542485e10ab004537de6c8caa01482869ad9ca601947176ff58a5090519525d74a400b6d9965d809f026418915bd09b00f638cce3709a028c3b2c708097027f3579de78950772b133d10c9004d12ef338008f048945213b188d000873d13a508a0041896606808900e00b8f598087081db5306fd083023001ff5b307c02bf00a7d1b87803195752ff20750290c7bb5f787102a03d1a640070062a7521da406b00aca7ac49786904ccf7dae9e06702325ada6af865104cd94e9ea06307d191d38af462030c96f0f6005f018991142d305c04fe5410d9a05905935dc9352057014f036ec5785400d7bf4466fc5000cccccd9ab84d01054f0545244a00b32a3e802849025ef30bb7a047010d56c4ab804600cccccd9b90410297223226144000b7c64993e03b01dc5b972d343600c0b4a090c034061f9684dae03304d842975a803103012f4acdc02f0716504dd4342c06b5ad9a8a302b0014720c8b302a0175b0a0afb82600209918e260230004d886b8f820010c9e0acea81d003904d6b9b01a0655af0a007c18015ce752ec0017004c329b163011005efaab61881000b3a5dc71d00b025f8be24e500900dc884f367805012ebba216bc0200d24eec757800),
  (30,3,0x2fe257e21b8c000ad28b6b234be0086f39c7be8b901053fec74f4b80cced7d7cbe0b70183e4bfb044b601b3fc4e14c0b10026d3044ae0ac),
  (30,1,0x89b8295aee0c704066f010634c2),
  (60,6,0x521ca4c45b14205a381fb7a693d0037a9a33a7b3c02e848f90ad13b06ccb5c3d9e935002defdfd62d340354523b21613101f12a9e7903300319de5928992a04d38410511d2908fe8e3f2c572806d22824ace1270482b10013792602946392968923056ca80aa8792203ef6bd870791d050db22f3b951c00cccccd9d411901cd052e70011304ae7f46911512015c753d09a1110b975d73562d0802439ce7e26f0404bd9bc381d103068419c8996d010ba348455400ff00023a1a6d3cfe0097624be074fd02a5b052edbcfc07e7a3539e7af604513cde7094f5003f3817c250f302107ea82d18f2034b5f155ec0ef03a7fc7a46b0ea02b7d6522aa0e702066f8a12b8e300b7a31be598e10150d49e64d6e002460f810922de0261b9b21152dc037674a749f8db065f08422372da0019be324048d90316578cd830d701755ed084fcd502703e5889f8d0088918d21304ce035f9eec41d0cc01c520b46d90cb01945f2993c8c9018493c72332c80647202ea4e4c406576fd15438580022b24cd9e45102b0ac69b2204f001532ba4b7e420090034efea43d05df0f5df0243200501b5342981000a794cd6fe608000dcf8cb28404009163f23c8003004349897b1401),
  (60,4,0x4ce436ebb5680220b22940d16703a6ac5d9311610398053dbc015f0621141abb295b00db6946e96d5800e57d9e1611570566b7f75e5f540192e1f53c5953013d14ee6dd9510279e2ae83ef5000e751fcf3954e00efc94310914b011457b4d9494501880572444d4404af8b4cb27143),
  (60,3,0x34bdc73d0117709a76d3300cd760b7cc777c0357502943e83ab0973072807e9ed4d710025cc09a07d700530dc3d05256c0056d88b1d0d69),
  (60,2,0x17f1fdd17858a060b8699c6ab8806c3a3e6f001820075ecc32acb7c),
  (60,1,0x15971d287e58d032ea7ca27c98b),
  (60,0,0x71f8736d8c18f)]),
  (70,[(2,1,0xe0a62f539604018e78dbf90400),
  (2,0,0x2478804064c06),
  (5,2,0xa899b2c6e64160050d80aef54100124e085951c0a000ab3a184d400),
  (5,0,0x91228929d018),
  (7,3,0x230b2b297a81e01540e3240fc1c0229bc61acb418015b1fae4040100297223226140c028ef1dbaa380a005a2acc34200600635817756c04),
  (7,1,0x40d72208c842400d3223e983822),
  (10,2,0x5beb1ecde6c1c019aaa4a38aa18062d7815856c0c01fc30be50e606),
  (10,1,0x8541d585362360346c9dab8c434),
  (14,3,0xfa383d75882a0eeac57e339e2800cbe45709b222018cc6b1a5541e03a8a5a2ce1016001d3c31f3cc12006930da612a1000d37ce6188804),
  (14,2,0x6aa630273f83c0095996b58bc3a02652eb90b6e3400853debdbb630),
  (14,1,0x37464b3116e4c0755c65e511440),
  (35,5,0xc903861387ca60504bf057178a203f81fbcd79496040ac32a82a48a04fa76dee84088026e3ced392884029dc4fa95688200c09c0a82ac7809ac835264ec7203c365cc12987000a97e39593c6c03b7c62b252c6a03333ca4fa3c6607738166495064041746757840600657a069f6d85e013fb7ebf6145a05c401bad2f45800fb451b18e05403b1011341804e01b1870c67744810feb154e00442040c435ab5f83a0144578418e03001deae949a5c2e000b2dc8d1e0240025f0d7f9f42201d3869485081c02010ec82b1012010e1615abc4100058b85ab5040a03f23be125a404),
  (35,2,0x37574e59c30be06ac6b0e2288b2084b91d35ac0ac01743569c5f4a8),
  (35,1,0x20cb1d288b8c604d3f47e7c8cc4),
  (70,6,0x268902db8d9009baeab7ccff8a03af646740fd8604df75c549e18403f534d595617800fc3f3f8df76c0b81858924836607e4f8b988f75c136577a60b9f5a1091b6c2a43f5400139b6baead5007537615870548003e8d86b1113e0005957cd9fd3c0531f69fff6b38028ac2adf5b3320dae2fa642392c00c1ba0bf9ad2405d42f2c84991e025dd18e78771a0f073a38cc93180e2986d9c41b140847bb014a691209ac990ff5b10e079d0fc068670c03379841341f0603688ff820f7020a71b0751bf100048594d82c92fc0e1cb3a60d0afa03d409218a16f60b6fed20b82aee1125390abee0ea0be0ea96c504e207f08b6d99ead80b11c7794274d6011c2489ed80d202de7c3180aac4044181457d98ba05f49353ddd2b80203b3fc6d30b405055b205426b2042f3470663aae01b3afcb9b7ea204a2899d23d8a00400fb97ee7a9401dafa3062dc9000d1dfa1ce608e05cee96de91084001d3c31f3de820269f0b6e4e87e01686ef950ec7c00093478acae7600a7b114e058660003f5e2d5c452050d56c8b22a46012d2da8b9ba40011e05311d603601e118ca0e3a2a018e78dbf9042201accb889e4c1e00fd74b237da1800f6b44f8ac40c03436a8c562e0a)]),
  (84,[(1,0,0x1760e75050003),
  (2,1,0x18f4ea87f2c020464c6f85df801),
  (3,2,0x50abef379080a0231bde78748080464c6f85df802022f66731e0001),
  (3,1,0x37ef7cb29500d01467eaf54280c),
  (4,1,0xb0c482cde8110007c1e113c60c),
  (6,3,0x83a4ab86b101404eb2c9e5a981202b18ad336c00f01525b1bb9c00d004759ffcc80070916183af17806002afad3be5001037cd2f29c8c00),
  (6,0,0x5175ed2700017),
  (7,4,0xcccccd9a401600192780954015048a29beee7011039b0cf1b4481005ff326e04800f0376266002d00d00d89b2197600c087158d6c0000b00cccccd9b900a03fcf92034000702459d3e1e280602df72f1602005017899a24ee00300e447af655802025b93854f100101d878df037000),
  (7,2,0x21020279e981c04827c08ae401b00d21e97188019065c8c44480017),
  (7,1,0x7e8d3332a001f0269bdab24101e),
  (12,3,0x3a6b3a8a2782301d2f45ff03c210010da048c122001eea92498ea1c063ef7bc0d501b009255f14d1208003f91566c5402001e91c3005001),
  (12,2,0x2da1be98403203f9272283602f04a492b635a82b02920131fd8e24),
  (12,1,0x29c7ce459043805e64a554df037),
  (14,4,0x8399294fd60350665be960b343203ccccefa8642e0011de1b3f282d02f57dd427402b04aa447355202901474afc22a82800962dda4fcc2604caf68eea0025022901d726902405b417957df41e025f88db853c1a018cddd4b3541600fa9dc70d081100f5db935d4008008c8f7e0fe006),
  (14,1,0x11ca6e827b9041052f7c2e3f003f),
  (21,5,0x6a5aadb6be05300564e998818500730031d6b884e0421274bf3004b0326d7c6e6904900e15c029b784800cccccd9c604600b20c049d004400e655dfa7f04200edbf129c003f036e7895de983e033aa70cdcb03801f14e6c32c03703a0d75bf3383406c12ad8b220300460834a19402800ab8acd41b024020a543f8ec0210058e5b4ef001f004759ffcc801b00fa9dc70d081a00cbdd77895019002de3303c381601d8bf6ab1a015002de3303cc012002de3303c6010013a6d089e000f009308fa10180c001c47bca9280a002afad3be50060157cc75aec00304640f46d07000),
  (21,2,0x110e73fd9305d00a4be0262685c04a61d42fa105803ba3bf5e48057),
  (21,1,0xd2a1f7104d0620334412d97c060),
  (28,5,0x4b6fee31a308407d324e0e9247d02b4807096d07b014efa81ffac7a09ba00fd017079047317f8106876022fe7500c0c71037065694c806f025eb3a9f6fc6e009c411403e06a0360109cf55469034386baf180670ad1a2066b2861016308a369e660012158300fc45c01e69c2d59525602eab1b8f5a05301c80e55c8a05000cccccd9b4e4e0010da048c124c0064006e6cc04303838b0fd962380129f7b7ad3037008da9743bd02b0abb1856d5b62a0700fcf603ce2002b9482b045a1a009255f14d121400315bbc414e06003e1c4cb94802004c329b166c0102f49c037cc800),
  (42,6,0x8b41dad5438c006edc4cad4e0bc002647ed8090bb0af709cea540b70742e29e4178b60087e40169acb202f0a81eb398ad010ed00621e0ab07dda63b3c9caa0d1a3575d790a802822d312428a504e36d29870ca204c4711171f0a007cab6704c9c9e09ce437339509b0bcb0c3117e09900f6b03973c091067accb805408f016405f9bcf089093ab8beb5a08701ec7615b7e08304635a118dfc80001541682b8079054a0e9d8e107600a1189490c87506f68775a22474035699c15bc073015a3bc1122071066d271baa906b03c96c9e10a0670395424efc40650911e1f635b062062cdba2d1805f004377d494b05d03984aac8df05b01b2f3e4642057022951c17ee0550476f92e7ba85200d89b2197604d0093863ebaf44c0088cde998504b087158d6c00047010d56c4ab8046063e28b3be1043015a7641d7604101306fec87d83e0006b03665583d023373b394f039002cfac5956c34023c4adce8183203fcf92034002f02459d3e1e28290175b0a0afb82602df72f160202300508e47f778200007bd8cca0c1e022f66731e001b00ea6db010201700e447af655811023b0673aa200b010fe12a3f9808029baeb705000500c18569b6900302f3dbbe2e2002),
  (42,0,0x8d7f83dd900c3),
  (84,6,0x50f4e33c9413b01a727a0890d3903885e3682df3802052a26d9e7340981028d7e353100a2a9d1aa3b2e01153656029d2d006307d4ba3d2c0997650346072a05e46b5040dd2903552a791ddb2802aedb08c5e12702c90cfb1e811f04b2fa25ca791d03c40ca65ab11b029f0f9193071a04cd51af42551900147eaca4a1130543d3a2c1ad10038b5cf5af810f04818686ce010b0662ac023d9d0901ba9646daad05034540a81800ff0285cb7b6048fd0395df2877c6fc00c74acffd56f80319c74a6770f7018d9ace63e0f603b04b4d809cf50025c0601dc0f300197a90d41cf205174126ce50f0015043723948ed02afade78320e705edf014ea7ae601736e9b0e00df01913b370198de0872815f3374dd01b0931d0a82dc175bf64eb466da0300b357ea8cd801fa037359a0d700a99f194614d502703e5889f8d0079ea4ceaa1ece00657d493b98cb0089e97e36f8c80647202ea4e4c403a0d2957f12ac05532dc04a90a7083314b9eabca6022d8ceaed048a008ebc313c448406eee08c18746100ac85f23e90510090034efea43d010798158190190090ae7304041500501b53429810001a33cbb7200b0058e5b4ef7e06007ff654e7900301c4a04f84b001),
  (84,5,0xa913b5a99c98b06c282cb2bbb880526a77bd2138606e9ec757d4183046004bb546d820067586e9e017f055f06824da77e091db7a1b9497c04cbb2ded0017701136beaf7497504c8caf17259730b85fdad365f7203a1162619d9700207150b7c416e063ffcfeb1216b0453c0a2c9af6a0115b27ac05f6602ff3a026579630807b47566f16106d0dcda54455e0099401bd3115b009230a8b1b95900b78cc0f29157094468c21cb95612cf435f30af5405c574a80a9952041a29b74761500164529c30c746008ef171a769450fcae8281d5943043121d0b8754100e5bc574f993d),
  (84,1,0xa3890e1e79d8e07608344ccc18d)]),
  (105,[(1,0,0x12a14d07c8202),
  (3,2,0x46722cd38e40600e0a62f53960400147d73152202018e78dbf90400),
  (3,0,0x1becf31ae860a),
  (5,2,0x33e2457becc1200a19e1ee0ae0c026ffa9da1c00a0003d8b0797e08),
  (7,2,0x32461b504ae0e002e08b5fe240802426d69b7b40200283db3659000),
  (7,1,0x28501d516418002c52b6bc0e10),
  (15,3,0x4ab31dfc6e21c019aaa4a38aa180316d64323f414008128c6b4da0e0053efc399c60c001c86871ef60801fc30be50e60600f9ac2a538a02),
  (15,1,0x258c265a822c0090c21ae41e2a),
  (21,3,0xcbe45709b22200f84b36a9fe1e03a8a5a2ce1016018d0da5ff0a14001d3c31f3cc12006930da612a100098412377f40e0191d03198c804),
  (21,2,0x50c214dc9b6320084faa2632a3000ee977b75ec28001b763b825626),
  (21,1,0x36141ec731844031eac520c4240),
  (21,0,0x11b7b3874344c),
  (35,5,0x128fe7b818074019bbab627a070075c458115786e01a33e18db1a680347488a687a6602f419bb4d446403fdc3e59b145e039c0d2280d45c020e784ac366580ee1c575f9da5400b771cf844c52030cd4bad906500828020aa36e460992008ef1da420898f46b833c3e01cddf0d2c7236037828504bd23403a3bee4562030002dd74c6d562e00995c92fd102c01470b9ee7f22801b209750e5622037b3771bdc62000dbd80968701a0098412377f418001c86871ef614007b61a493ea10003a2d02e3b20e007b61a493fc0a004b412cbcba08018d0da5ff0a0601beb7ff1b4600),
  (35,2,0x1f363179f1e840078ee0a3b9e8202527388caa87a08e767cde4b678),
  (105,6,0x87a9f7a8a192802d3a2a6c0cb26035987781c4b240c5de2a5773122035002796dc51a0e2524d39d791814921b40f0c51404343765707512096d8981647510039d0fbc63990c0035b94809070801f5b503266d0405aa788b7aa10203130504d7c9000060f3a25b7cfc06b4e3dadaf8fa062a8258902ef601278fe3f7eef4055ba967a86cee03bf17778118ec0e320d4ed26eea0188324b6296e6031f85e8fe8ee005bd66e846b8dc01a3a9302c7cda04897bfd1100d802a16e593bc2d6017a5737f086ce02b08aca4076c40435fd123eb4c2077ddb1fcaa4ba05f49353ddd2b801a5b934632cb60203b3fc6d30b405055b205426b203e748219f42b0001eec2524baaa00a3225feb3aa6001543e0b868a4038fcd22248aa204a2899d23d8a000cce1e2746a9c0400fb97ee7a9401dafa3062dc9000d1dfa1ce608e065da59f255484001d3c31f3de8204878133137c800269f0b6e4e87e01686ef950ec7c00093478acae7600d38e68e97e7400a7b114e0586600349b662592580212190b048456012d2da8b9ba40011e05311d603601e118ca0e3a2a018e78dbf9042201accb889e4c1e00283db365900e00f67a1713b40c03436a8c562e0a01ef40328b3808),
  (105,4,0xb046ac2bc7d7c076e8c384c017a05d7d05188b9780d359424721b7602661ebe5abd7414766653be1d7208603713344d6400c6105af4355e06377e6375f15c021ca41fec115a0b8d0ccdee2b56052e421c1d6f54098479c012634e087612d36b6d40067b303d992d3a0fdeb61757bb2c),
  (105,2,0x1bcc6ff2d0b900cfb41d174218a049cd39246a78201514418608d80)]),
  (140,[(1,0,0x3b993832b8800),
  (2,0,0x1c9339224f004),
  (4,1,0x213a5879bf40904fb1f7a26a401),
  (4,0,0x50a8c87c1700a),
  (5,1,0x55acfc600007009e5680eb9001),
  (5,0,0xa2724bae100a),
  (7,2,0xd218a8a44007032a507ac1a00401552adfedc00301e98ec67cc000),
  (7,1,0x300ab570b800f0269a8f9fa1009),
  (7,0,0x1b40b73068e013),
  (10,3,0x79152d7c7100d0165f5af1ce00c03b993832b8809004759ffcc80070833381031540605211052209804002afad3be500100026eea182000),
  (10,2,0x206751b8f301506d5caa98e801301b1aa2672f012004487d92de810),
  (10,1,0x3bb3357452819012057fb667018),
  (10,0,0xa9e179485801b),
  (14,3,0x721c355255816000a22a41e84120cad78f662100d083941be2a580c015b8189c4600704a0f4adf2840600f6bbf34d20030237a5dcc49800),
  (14,2,0x33dcf9356b021024dc670b7801f005f38cd15e41c098439f7b92819),
  (14,1,0x5a64c1f9260250140834903bc22),
  (20,2,0x826293359de2800e86806dd20270001dfaefcd825032561f208c01f),
  (20,1,0x53d4afbfeb833017e224e2d8430),
  (20,0,0x392176a1ab834),
  (28,4,0x908477fad24c040a7fe2f9544900bbf5d95ab0460c447eff1080420366201a80a44002637ae8fc443d0008c41db0c4390ee52a2a8460370a21e03d40d036002a62e9b39e340002a943dab831039bd0a5270a300053f68475482e0becf91b03902b1b978d4983202700fd74b237a804),
  (28,0,0x9580121b3be4e),
  (35,5,0xf2633f81e854060fb2fa3a5051042b56e5e7984e04291635b7e84807c5deee6ff045014ccce69ce8420099d6c8799840039cbab380003f055ebdc5b2c03a00106da8e1983603a0d75bf33834011860e256203103ab67e708b03000001feb0d582e00da69227b382802b912488b702406582dc1dde8220077f721ef90210058e5b4ef001f004759ffcc801b006530a48a401601d8bf6ab1a015016b346cd18013002de3303cc012002de3303c6010013a6d089e000f009308fa10180c001c47bca9280a018ea30398e009002afad3be50060157cc75aec00300f619eca22800),
  (35,2,0xc4310dc285e01afa33101505d099af09ef4205a0cbbce7d5c2058),
  (35,1,0x6e810809b106102af8ba8c2b860),
  (70,5,0x658eb235fcc760bdc8b7221f86d00ad495e8c506c062eb59126986a0091616aeca067239ce364f70063015bbf3ab8d05b061e497a42a0570489c41f77305504b0cfdb6b0052003178de8b004f0093863ebaf44c0569104608284607d085d15d40430006b03665583d023373b394f039029ee38147a8360364c366abb8340553b90d51903304d842975a8031046c72bd73a02b00ccd07c9dc42a00ab58e5bf842802e31aeab8901e009e5680eb901b0979ea3563cc1801d575a0400016012276c5d2a00c01caccf96b200901135698aafc0600c8b3d8746003008803e2ac2001),
  (70,4,0xaf415c4f844a803f79c88dd40a5060922484c2ca003c9a2d6dee49c0453548e648097023dc52bbbe09300b0987574409000796c70f4b88e0311048bad708d039c0e9580f08b09491db7214087030e36c24f788207b5738821b07e0a51309235487c080a26eb99c07b08bf8ba2b6b879),
  (70,3,0x572dcd7ed4b8046fafeadfe0b70cc8dfc0047cb4006ed01dc7c0af091de301ba30ae09dee0788eccac01f05eab52d0ab00e121b10b40a9),
  (70,1,0x265af7858e0c40279dc851b24c0),
  (70,0,0x1e23233c69a0c7),
  (140,6,0x14e52c8d4c15301182ab309d95009fc4da2c3fb4e05df691122154a04c3b6dd46294503573a558c4d4108ea641d09013f020398c058c33c00e79fd89cb13902f5db7e7e353801de5a0614c53500d333872f993307bbd32607573210e63b30ff353008c151c3b3472a0c7f6c2c03692904e6603a39972602609484ba012306de54a2f0751d0225688751791b02abfb2799bb14015c753d09a1110019864ef5610f015ec38f541d080da9e1816be90305b7f8049e00ff0072a043235cf6070f166c1a20f40bd0044beed4f10314d3f44e66f0004166ec678ced015527dc3d3ae80e1ac4f99f70e707af6f0b9624e501387e95aec4e403794e59a98ce10b735527579ede05b975df2b7cdc17f8b027ce90d301b31794a53ad00426732947a0cf08a2477c3516cc02612bf72f34c903a0d2957f12ac012bbdc36fbea8083314b9eabca600947b7afb569a06554b3484288b022d8ceaed048a008ebc313c44840ad063f0506c8106eee08c18746105d98851eba65a06576fd15438580022b24cd9e45102b0ac69b2204f04fb1f7a26a445001532ba4b7e420090034efea43d010798158190190033b56fe2e415000d228b9cf40d004502ffea500901eeeef0e12801),
  (140,4,0x7362807fdaf80069a96e2d8617e065df4cc70397b04f5267ee5eb7a0b54434331f17706ecbca7085d750404cc6a67fb74057939f2e6a171025ba519f2c16f01b28df4742f6e08e873c1c5b56c0230dae44ae16801a1b8f62d016309df32e2ea815f00d8613a2b755d0ad5af99c23156),
  (140,2,0x148550e62018d0ce216f6375b8c036d5e8cf8d187090e824bf14983),
  (140,0,0x6592ae81b418f)]),
  (210,[(2,0,0x147d73152200),
  (3,1,0x299f00eb70802005a2acc342000),
  (3,0,0x3dcd919c0e404),
  (5,2,0x6b0784e170808017503d30b68060042e5d1427804018f4ea87f2c02),
  (6,1,0x65344f1e49a0a012a14d07c8208),
  (7,1,0x36e91f140e802036e7884d69c00),
  (7,0,0xec502f82200a),
  (10,2,0xa89d8d0dba40c0316d64323f406008128c6b4da0401ea8538c98600),
  (10,1,0x46e601a5e4e1001ef9ad80a280e),
  (14,2,0xa6cc143a2001200a19e1ee4080c018d0da5ff0a060098412377f404),
  (14,1,0xb7794e02f616044a3e74bf6c14),
  (15,2,0x1aad78d8b240c0144578418e0060025f0d7f9f4040058e5b4ef7000),
  (15,0,0x4d5667c351412),
  (21,2,0x225bc0316081e0618d50801e41a0721c355255816000a22a41e8412),
  (21,1,0x4d7380a864c2600b2b2991dd420),
  (30,3,0x4044302e54a2204745abf1bd0200105babd59b21a00a1a0c9c3021600093478acae100075cf6a2e1c08018e78dbf9040400e0a62f530a00),
  (30,2,0x176921dd2083409391557c97830094295a92880280d4668c110a224),
  (30,0,0x97afdb7d02638),
  (35,4,0x10513306383c0682881ac53c3400f8950403e830029cea5b729c2e06f5c0c6af542c02ef051b15602803e50fe4de3826007da34f71782403cf21305bf82206e130a7b3201e0237911a0c181c025f88db853c1a01d53f0e7ddc1606c58c9a54b810008c8f7e0fe00600407c92ead404),
  (35,0,0x5ccb6499d9040),
  (42,4,0x120e9955035c4202cfa73792da3e089c3f43c12636013bb153738c34027cfee39d1a30116d150b3cac2e0385a11886dc2002aa3eac67d81c002e08b5fe241a01686ef950ec18012d2da8b9ba0c01a3cf9ef4340a023b1984921a08018e78dbf9040600283db3659002015ecf1f6ab000),
  (42,2,0x8f0ba1b610c4e04bd990e09604a02af14fd6a904809a47dbd623246),
  (70,4,0x12bd0a8e43124c03ad131fde3e4a03afd52edd02400160767245e23c03e748219f423a05f0329e8af03801a27e2aa202360f429989e9322a00d38e68e97e260385c5844608200212190b04841c01fbd8a7d9c01a0075cf6a2e1c1400283db365900401fc2efa47e2020009180ebbc000),
  (70,3,0x6bf369627a67a0fcca1196900760389dd7ef3027408c4f8c476ce6c0253c7cbe23a6a02721d1cb9986008857f470960520d7c0f8ff88a4e),
  (70,1,0x14b2c7654aa80017ab92495d47c),
  (70,0,0x7602a5bda7484),
  (105,5,0x20a41fbc6809e04792f4384c49c011b118bb1409a0435949022109406bea76cb9b89003b72a3194b8800bb9c10be2ec7e04327a35d8287c05cca80a3744760faff8a8d56062014f036ec5785401054f0545244a010d56c4ab804609369a9d6b2c4001306fec87d83e029ee38147a8360364c366abb834036e91f140e82c00ccd07c9dc42a00ce0b329968280175b0a0afb82600508e47f7782003731e39b7341e0124b229fa041a044c6c0ebafc1801dcf33527dc1600de1973fa0010030dd45a65380c010fe12a3f98080041956b430c060260abf68f5002023acb10774c00),
  (105,3,0x2863f0dfa48b407aa402de63cb009f6443be5a4ae0588cbc93d18aa090ac5f5951ca8118695c156d8a402ef3e5ba6c8a208eab98d22f4a0),
  (105,2,0x267bf3eb4f0c0050644b8f6b8bc014e20296a74ba0b2d95caeb58b8),
  (105,0,0x283ff1c8a10c6),
  (210,6,0x1bf262c22853802fdc062987936027f739ec4633407808466016530051642a1d0432e14bd738b273d2a04f3444028ed2605ea787ae36d20006ed127bb651e0918c3ed98591c04aa048bbe7916040485ffa5eb101099264cd97f0e0ce70ee1a829081188a3f29738fe06815da748f8f41142d81a8a1af20e7b85b7c4b6e80476ff3dc40ee401b6df26650ae00c3472ad26f6de1cc20e4d369eda0c30608395a4d400a0d4155de4d2029e2188c588d00a4449379e74ce0c84485308a8cc0e92fbfd55a0ca01ba52b03302c804f79fc1a57cc603969564646ec400d215076a90c00001941263b4be0797125ea308bc0604ce8bd39eac078ff259ff82a6037828504bd29e018cc6b1a5549a0089b451de5e9803a3bee45620920481b55b4cf28c022d8ceaed048a00ca98cecc048800995c92fd108601470b9ee7f27a03a8a5a2ce1072012362b8c1466a01b209750e566803b4ca6f9e1660001d3c31f3cc5e05f6c483df325a0622d46b2ea658006930da612a540098412377f44a001532ba4b7e42065a7102840e320102bc77363030004180e8094c2c00fbfa72984a280259174fd2fe20004b412cbcba1a0101365144261400d4395505ca1000810f6ecbc206),
  (210,4,0xce1ea6841f16c0e41dfff95276a09dc40c9db0f680099ea3d7865600e031806ecd5580088baca8309560d3dd109b7cf52019ffa1ee2675004a1c358da234e0a2386a87e774c05cb084bfc034a09221295b9f7480f4a84cf868b440497546829c3420426cb54ea013e04278b92fa173a),
  (210,3,0x131756b514278c147e162a163388014be08292f18600f75c30f8b982117f1171290b8001cf92cfb8737e0020d2c96a7f700a5081c89cd16e),
  (210,0,0x6bf6f171df78e)]),
  (420,[(2,0,0x30ebe38021400),
  (3,0,0x2063f37ac7001),
  (5,0,0x3bd6697bc000),
  (6,1,0x3b993832b880104a0f4adf28400),
  (6,0,0x21016e821003),
  (7,2,0xae9ab33004048625cd6b800302862970f218020024c76eead800),
  (10,2,0x6fb1d5bfb8007063089f566e00500b0ff9195dc040047b6b08af003),
  (12,1,0x12df7274e000700e2a206463806),
  (14,2,0x514e11681400a0403e4194150080cfa7fd5a828060014b9e162c003),
  (14,1,0x8de43b7ca440c05b85cae4f600b),
  (15,3,0x28b21a1613009034d505cb0a00802723c72c98007079152d7c710060047b6b08af00503b993832b8804004759ffcc8003002afad3be5000),
  (15,1,0x6e3ec2578980c04f9dc6dc4e00b),
  (15,0,0x17e0ad9a4200d),
  (20,2,0x13934ace01e40d00e5daed82e00b02742ecb57e60a009255f14d1202),
  (20,1,0x2cb0f560060110451b17d68400f),
  (20,0,0x50c8087267812),
  (21,3,0x29d5e53114810016114cb61980e0156a4d3d4600d01f3c8ea9df00c00106da8e1980a06582dc1dde8060014b9e162c00500f6bbf34d2001),
  (21,1,0x3d3e32ea8c812097d0891a7b011),
  (28,3,0x3e4f8d92598190480e3e32e1c1803d8547553ca14011cfe5b45e81304938dfbbad811008ef876f70a100d8aafa171000f03705d37ce740a),
  (30,3,0x4deebae64e416083d09c098681508fa92e72a7014025c168c5268100124e085951c0a018f4ea87f2c08003bd6697bc005009e5680eb9003),
  (30,0,0x5181317c0f41a),
  (35,3,0x12e1a3b28c80a0403f074093009010a453674680801e35350c41006029efe46d2b004029b85868ba0030197b494bd000102375d319c3800),
  (35,2,0x210ee107de01a0133dd389220190c01949e8678140262f42fe8e812),
  (35,1,0x834ae8ece301d052ebaa591c81c),
  (35,0,0xb94bf6ac3c020),
  (42,4,0xa50d7d08d601b03ac4e436f54180889ac37be80171b49e17256001524bc1cf22b301302862970f21811015b1fae40401000d218a8a4400f028ef1dbaa380a032a507ac1a009036e91f140e8080024c76eead80500f77089217404036e7884d69c0201e98ec67cc0010020c0bea4fc00),
  (42,2,0x5898feaf8802401882182fc942208905fe2ade01d062079c4f1cc1c),
  (42,0,0x2b5d48b82f6027),
  (60,4,0x73f0ae7a67c2d01279e3152c42c003f15d0a9a82b06f24d55b83c2a06ee8c807e52260db571a3a25825020f6a50aeb2220569b6a5a5be1e016ac04901d41d01088de9e9801c06eee08c18740d05d98851eba60c04fb1f7a26a409002bf3c8b82602000d228b9cf4010058e5b4ef7e00),
  (60,2,0x282f856e4143202fa0821e24c31012ead2422ee300515ec71e9ea2e),
  (60,1,0xe7e1a2705f036009578844f8435),
  (60,0,0x467d3184d037),
  (70,5,0x119bee4e4ed03e09ff133d60283d0993bd1be4843c0702f8c915883a0a50120840fc3801f6ae7ca60037030d21a63bb0340481ac2161c03309987771336031159c7517a9fc300003ac811dc02f0e89d5fb1f502b01280adaf67c2a130c19c599502302c199c5bdb8210dbcf5ed0dd8200349ff1b7e801f09111fe539201d0458676725101b00d89b2197601901054f05452418093f2f6391c01701306fec87d81406c9bcade1800f0937a56c78bc0e0175b0a0afb80c00209918e2600b006570034d4c0a0124b229fa0408004c329b163005010fe12a3f980201dc426d3f7800),
  (84,4,0x5680969bbf03a0d04f6c380c23800235efbda983503acb94068f2341386df744bd0330160939eab5c3104d834ebab842d0b3c36579f042c038af55c61be2a0bf943c8ea4029141942f0a84c2800947b7afb561e06554b3484281b0ad063f0506c1902b0ac69b2200f04fb1f7a26a40d),
  (84,3,0x42191c928c490365f51d9c604704d1d2a6d530430601314603604100cb57c114fc4004fcc2119b803f04ab780494a83d06aa630273f83c),
  (84,1,0x104eca9a96aa4c03115ecfa7704b),
  (105,5,0x1305e87cd804b03c2a05e33f84a00ab01ce91704907184f8176c047061b48a9b080430a70365340104100939029f2703d01e9d4b0dfa03b0bb5eef5016039006dcad9c0283606f10866fc903500b78cc0f16033084c220f1d90320377a8504b802f015bbf3ab8d02d09111fe539202c061e497a42a02b04771dba65402a032e6faf77e029003178de8b002700d89b219760260088cde9985025093f2f6391c0230006b03665581e023373b394f01c0553b90d51901904d842975a801806c9bcade1801700209918e26011009e5680eb900d004c329b16300801caccf96b2004),
  (105,3,0x3476b915c1606305ebd1c129705c0fe369d463a05b00dbb6bd39c0570292e55b09a055034b7078659052011a57e145604d087c5d75f8f84c),
  (140,5,0xf3ed2ec23846d1027ee618d606b0169d7ea0b4c6a0348258d37706801d73a4703ba660d0cee5c05546202f650654d9a6004ec02a3e3405f0f45a0638ac25e09cba2f793485d0dd5caa985265a040ee1ac74e45601e43e177e88550373d4cc39ae5401e675e021dc510d589b3fb3b450010b3f34bc004f02bf851364204d09ac57330c384b02e298885c164a052d77371bb8490929801a351c48072bc0a909d2460c086600b944450408aea942804404cbaacc12404301cb2133392a42076b7e986298390453de0edf9c2e05df0f5df0241000697880b68c02003836ee396c01),
  (140,3,0x91db7a1b9487e019325a80f527c034402d3913678019c2b19b220740e3f7b036658730cfb4b501e5c720a7c2801c5f67004e05984eddc6e),
  (140,2,0x8d094a4ddd0830803fba7a458820148885c22648102e66531713c80),
  (210,6,0x96a0b5234a07703d47a42cbf07316556fbccc287204b5c82000d871083b9b4c33a07005fcb4d9c5806f0832fb4e40806e012ef20298586c1b7ef5ad9940691058f233119c6805eb82a95eb8660185525bd1606508bad86f04f064049cbe397d8c600657a069f6d85e0e426cf3beb05d06e130a7b3205c018499ca64585a05c401bad2f45809a30fb26eb0560224be10d2b0530460834a194051025f88db853c50047f310916dc4e02b912488b704901b1870c6774480cad78f6621045021e1a43f0044410feb154e0044200a070c6ecf8410199c952e540400058e5b4ef003f0403f07409303b040c435ab5f83a004759ffcc8037010a453674683506c58c9a54b8320833381031543001deae949a5c2e006530a48a402d01e35350c41029041be0d683a027002de3303cc025000b2dc8d1e02405211052209822002de3303c6021013a6d089e001f029efe46d2b01d01d3869485081c009308fa1018190329b178ca6017001c47bca92815008c8f7e0fe014018ea30398e01302010ec82b101200407c92ead40e002afad3be500d01b841a661f00b00eb386a543c0a010c67729d4007016d446b9b880502e00a72a1a404003955591f8003029140bfb39801),
  (210,5,0xfe4454b16dcba08d9fbe56170b511cb260219f0b30908de496258b21224f0236188b1044bfcf4c040af15d3eaf60620ad002e67fc22a0a909cc507f5d00a703fafa160b1ca60205bc07def0a308dee06d9268a1086da93058809f0c8eb905dfa89d06d5a7534a349a0cad16d6536c9805afd031244c96077d0ace4780940218bf863ff09306520eedc628910ceec343bebc8e0b24fddd649c8c0275c0f8be048a0c367841997c8806c8d7bfc8e08514a47f88ff4c8419bafe8340c8810206f0cacbc480153dd84d0c007f077e2402c7207d073e7b4c95307a079244cd94d478),
  (210,3,0xf5b0f83390c510effbc85850c40251d1edc730c3106a682a55d0c10ed1dad67d00bf02333fdaaf94be038ff7cc1228bd11fdfb6a3a50bb),
  (210,0,0x2019f279bc8c6),
  (420,6,0x1afcdbb42efd0d095a635b6c590c114b12a794b90a108c5c17b7fb0605abfbbce4e10504af602c40d70407fe3f89c437020c62cdbf5a130003705e120780fc07ef1c11c570fb06c1a55fc042fa05e9cfa1bff8f90a16791d42a0f8079be3d531e0f707aa76a2b220f30449caf49896f0093adb826d10ee0b5261127934ec09c351fe3b68eb0f00be6ab152ea061d4f8301e4e90ba92281cc62e60ada6a2dcd78e201bc5c816600df1a2251d6caa8db00acd63c36b0d90f1b2d19ae20d70870592006b2d608edf2fd617cd500a1d4372cd0d20180acd522e0cf07d7addebed8c82c7d4bf0ea70c7063ef7bc0d50c309f3611cb316ba07766940fc2cae0012a66511f0ab03838b0fd962aa055b4af9d11aa804b0cfdb6b00a503705d37ce74a40093863ebaf499045bb9815ca88d08487cf34cd087008da9743bd0830abb1856d5b6800700fcf603ce6205c9137b37d459064532282540570003f5e2d5c45202d7b0b1423050050d56c8b22a460014e1bb55d441009255f14d123e05c1969854d83100fd74b237a81800c152df85fe14004b650311800f00003a3877100c000b0c708ec80b0094f60bf1a0070041956b42fe06015648494d6003026adaa8c8f202),
  (420,5,0x116a5e72fbd9590123d6175da1571391050027bd5502be1fa7d117540a29c9b635ed5106b01ac06da14f058577bf54514d034295aac8c14b06338fa4b7114703926cde8063460529ce7db449420b8a4aca798f3e01cd6bc60f793c0925c2afb8713704673ba2215f3601969e0f64013300109dc2665d310d4331c7cfa12f022a14358c652e02fd6f6b6edd2d058c2a3df4312b1257311a8a312503464c9671812106e3095fafcb200e893a5e43731e0025e6eabf9b1a0e47c2dfe473180eceaf98c74117014f32f617251601de45a9652115056a79d68f391305e63c6cb02512),
  (420,4,0x8e420c5364f7805801a9119ef7201c196e258bd700862a1e263016f0c670c508bf96d022ecfed6f6d6a045f592f003d6906da747c2ed16801917e67d893660b8fe36ea491650cf8fde718fd6409583c560625620c552ee1fc436001aeca9bdd855d028bbc4da7fd5c127a8c39fc175a),
  (420,3,0xfbc52b0d221890175ee1112d18706905f0190138609a7d953fd37840f8bbe06ce658102fb5daaa8e57d080d32afa1eb7a07ee70df678979),
  (420,1,0x263af6666a18f0b141c393acf8a),
  (420,0,0x73a855c337190)])]
private def posT : Tree := .node 1 [(1,[(1,0,0x3350a06f6de)])] [.node 2 [(2,[(1,3,0x3b7885db0b52a033f63f983f6fc02591f290980f6039b220146e6dc01e0fac4e0cad00322fd9d1a14ba02f6ec532e288e0400000406cc00),
  (1,2,0x42ec239a6a38603b7885db13778028f09c18f6d5402853072f92142)])] [.node 2 [(4,[(1,7,0x4b78cc4fa438c03927c36c9bb8400b78cc0ef5983002de3303c4d810373f1b935657e00817d4ec8a57d03848692ae557a0400000408d3740216a038ca376e02cd8e47f37569015e6934a6436803d21cd3c64366002de3303f0d6503d21cd3c8b76003d21cd3c8335c0400000407d15a002de3303bfd59014dc40b1afd50002de3303c1d4d04000004074f4a0201a981d34138039dde3f8ba13603417bc4e16732002de3303da12d002de3303dc12900dda84834f1270183b2b432dd2400001c7775d52000e26927a6ad1a03d21cd3cadf18002de3303cb11503278e90326d14044ff3bd46f30e03d21cd3c7e90c002db784c1e90b04000004071106002de3303b5105026fde92553500002de3303accfd0400000407a6fa040000040626f004000004057aee03d21cd3ca46e803b4e8d02270e40532f6c9043ae2002de3303df8e1040000040740de002de3303c38d9002de3303b68d500bff9065ca0d3037d4d97a802d200a6e6bc42a0cf0057ee0f3638cd025b9e8ab75cc6026d6702bcd0c4002de3303c98c102be7f818bf0c00369461f7340be00b78cc0f0b0bb0237b967e5acb4030db541b554b2002de3303b60b100a6e6bc4300af035d1e9e2bbcac00b78cc0f290ab004877a65788a802194cb99b98a6002de3303c40a500b78cc0f2a0a303d21cd3c77ca2002de3303dd89d03b7b87d1d349c03d21cd3c7949603d21cd3ca7494002de3303de891019ff4bb42bc8a03fae36b8bf888001989120be085031a8c75afcc82004b1b9eec007f0393255725887e00b78cc0f3207b003a24bdd2207900c09c0a82ac7800e56ff12ef073003f2bf2f7c470022eb67f6fc06c03d21cd3cb806a002576ead1206903d21cd3c9ec660400000405f46403d21cd3c97860002de3303ce85d00e550f70f005b027e28a67f3858002de3303d50550080bd5df05852002de3303ca85103831de303a84e00b78cc0f0a04b024ba0bb0d44480400000406aa4600b78cc0f1804303645abc61c842002de3303c4c3d03d21cd3cc2c3c0400000406643a021a70423c503400b78cc0f1603302077f8b3fd02e002de3303c382d00b78cc0f1b02b03d21cd3c92c2a03d21cd3ca1828002de3303cc0250364fb5bff5c24002de3303c602100a6e6bc42001f03054a4854f01e03d21cd3c9e41c002de3303c581903d21cd3caa016002de3303c98150273b39f256c1203b5b6776184100389a52d738c0c031180c947cc0a00b78cc0f20007),
  (1,1,0x400000407ff9000cee75534bd8d)])] [.node 3 [(12,[(1,6,0xa2a9d1aa3b2e0221b3b51e132a025ae7a947d72804a73ca75c312701134f01f0f92200f7448daec11d01d6304a11391b00cccccd9d4119017dd66fe0c11300c15398111111007ba48313c10f00955786b000ff007cda99fee8fd05b21ce6b1eefc04b8ed9678a0f7024b6000aef4f600d1bb8e3dacf5010420c69d76f200fbcb352370e702066f8a12b8e3004076217fc0e100cccccd9b24dd039b220146e6dc01fa037359a0d701755ed084fcd502703e5889f8d002ea445ef65ece0021ae091080c8026bb9b2bdacba07ee09ff0ca0b70032533a5d34b6020cca59f3dcaa02961b9f1dcca600ffe01e7cf09b0009b89c6dd89105d1a7322a408f01fc340c8a9c8e000551c97f388d023df31d1e808701b4f5ce07a86b00aca7ac497869028ba49707d06700034f15f4706500a6643d4a405f02a78a39420e5c034683659ca05700f5c803025055004c0f6fabd452003cd965fddc49026c4cbb6e00410000000003003f007afd1e7f983900a8e3d315002600a43b66ddd02500000000009023013d61457e721a01d45f44a3a017013d61457d8811027b4600e4800f000551c97ef4050189ab580bd80300cccccd9adc0200289166bdac01030550062f5800),
  (1,5,0x4033c610ea58d032ea7ca27c98b03e571c7f4c58904e561f5e74f8600931437a0e183039ddb61cf89820075ecc32acb7c0389a52d73737800b78cc0f0b17705b3b8216e097304f010a819857001043db806a16e04d21cca15cd6a00592f9ccf1969001157a693b16303a6ac5d93116100a45d0fb5315b009230a8b1b95900b78cc0f2915706ceb9cd35d55401867e784c4b5202bc62efe72f50027d410625414b00b78cc0f2a14700768507e5ff4600c343ec6e8d45032af4c543094302574d42bae5420051f10f8607400445ccf444ed3d002defdfd62d3401e61902ade931)])] [.node 5 [(60,[(1,7,0x1165c69e12010a04fef7aa91e1070497de9d747b06002de3303b510509a6fe1849930002abb3e1455efa01559a5318a8f900d98806b4f4f800e926552810f7037f9cb25464f10875d827259af003555558ae4cee02d36540baf6ec04a162ab42a8eb01501f467414e901d8c29b2fb6e8002148732594e50393c5689e6ae4061981133a12e202783d5a7c98dd00d882f0b5a8d600ce302433e8d40192179d7738d302511464303ad204bc51d63b20cf0057ee0f3638cd073d1b16c920c702a79eb3f8b0c6017667122c10c50593b9af1550c400610276c5b8c109a25ea84100bf01889df2ace8bd058ed5932b50bb0a85d23f223cba04b1c468ae38b40723ea5144a0b305953ef2aff0b20135da2eef64b0033241827c40af05f7b4298590ad00f26efa1b88a9044a9aa742f4a8018c2f5cf410a305abc9476ca8a205c84ee35c88a103a6a2a696649e0348a2a645489d02e232e8c1709c0646494026049803e6e626af4c960856c1db61d09401f3ef9188b093073f068acc109101f1d19fd3288e00cccccd9d408c02a991e0ed8088000f15426cf0860160a29db0c085087b686420c28206ec3423ed908109ab2ddf0c8c8006468729b3007f0423aceb15027e04a8d9fe3d247c00cc22f0f8727a0310d68d33a07703d6e6355f20740345d81dea6873031b3276ca007202bb96dd53ee70022ffe5758ce6e031abbcadede6c051ca538bdf06a037cfc547b40660121f760b66865023a8e1ee2e264012fc5d26978630687bee529aa6206bb52e6d94e6001d17018fb6c5e01f87eb898585d086e857389e85b04d24f7a876e56059b5a07f23c55033e6ed9d5745100e81c090c285002c4fe2eca0a4e02a9474321c84b02f3fdbf9a484a029f969f3cf84901f68ba849c047048a6dfea6aa46041b1e412b204405a3e30b5bc8430408df26f87c42000024e023984105ae78ef066c3d004844eb1d783c03f45d41a1e03a046195e4124438059474d0ba0c3603ba0ecaf354350444b09256323407c76f7b8f983304736da65d4a3200581029b10831075ff31550a02f01e1745bb5e22c0457e8d818a82b017f603816a22803b1b6b988c0270161e38678842601425009cb782500e5f50b992c24016f5c607e0023036987df73462003ec20276f001f031155d5a8541d06212e5e31581c006f8a42c54019002f7ce83bf016005a5a5036dc0c01979f0d64080b01eb254df3040a02080a6fc00a0802dbeaf2ec200701484921843c01),
  (1,5,0x1922003684b4c00782f03cdef4a0813b014f49549003966bca6714702f206e75f9746015b557c13f5400286c94338013f05fa0c9089b13e00078f2837f93902942c39d7eb38029fc42666d13703f0983d95f1360524e9368f0b3200ecb71398612f022a14358c652e05f40eded2b52d006d854bb5492b00ab17777d61240515f689b3d52106425b55fcb5200427d8f153811f009a926c13991b02ef9b79bd651a0400084cd309180093b61f5ca71601c83a11830d150179bef2e04b1400037f4148c10f098dade943fd0e047413fa79010d03d21cd3c7e90c00e6ae9b4a210b),
  (1,4,0xae055f11a016f027e1262546d6e05788ce360c16d01b073c6234f6a0446fdc37bed66002de3303f0d65029d54a558e16300bbf5d95ab162076f6094b901600051a18fd1b55e0585a9603fff5c04d04af649a15a02bb26acfcd1590159a0460b6955027eadb9dae952046e10bdea394d),
  (1,3,0x53fdd8492058101803b7bbb017f02e1f8dba6d97e03a41923be1d7d019fdf9ffa317b04c56cddfdf37a03bbf414823b7803c352f18e9d74),
  (1,2,0x5bde980b001860080a64d8831850220ae507d19840405a3dc0da983),
  (1,1,0x40c16df06398c02993fa7786989),
  (1,0,0x3de4d5441d790)])] [.node 7 [(420,[(1,7,0x11a11d998c00ff00023a1a6d3cfe02a0532d41d4fd05ad59cfdacaf6044f76317fd0f507a8ed8b40e6f40f3a24265070f206d1a8c31228f10a52f55e8380ef00c4005910c0ed0674a0978e60e80fcea7abff20e70c87a3f741a8e50372ad4c7c96e4038724e31018e3043cd1f4c0f0e10841af02993ee00af9f189bfb0de052d77371bb8dd00772acdd4eedc1dbafe90d7d8da01b9fc8fb1fcd8065d9084d5ead417269190b3f8d30d61f7550da0d102703e5889f8d0089c04c42cfcce028e3b256b04cd0b3242ce0278cc0af8aff050d8cb054edb7e28aeca01475708bba0c90a5d1c8b3d90c7014d1dd76494c211f37d458354c00c9132dede9cbc07de05e9ab88b9082f87e6f244b81675242c4a20b707ba6baf5624b604b3651f6958b4025eab294c00b004701e8cbe54ae0c518d9adf06ac03a4150d5550ab09426d209b6aaa0b14369f7c5aa804381aa3dfa0a6001ccb2dcc70a503f1471b5364a40300603e4080a205569e3ff23ca00486df1805609e02a9a68e5aa09c0a401a90fdd09b097f7546a20499023a1c0c8fe0970d2cfa7d0828950d76aaba26b4920848e8e62394900c7d6c4b4e408f0d9453f067f88b01040278a118890eaecd9b7b7c8603d0d4b6f04c7d09638bdbcb567c0e036e0d7e207b011d06a7f18a7a1381c11bf230791005f31c719c760510ea6a4c9475009c1484718c7401a35f73646071014e3dfe91006f0c894708d43c6d07a1dc19ceb06b0174551abe6c6a0bee0ac34b00672750b346b8dc61017b30b572405f00c93cd90b485a197b50978378590e1c096179d45803645e58a2c0570012a0acef085500f1f344eaea540eca7d86e408530b3e0bf082f4520d5019b986804f15bb1b3d768c4e0199df307f304d091e67286a00470159dc9160344106afa7bebfb040034e68982a803f05b1206d2cf83b05f6592289e8390f9374e7c6e03703175bd4b7803600219bf828043505230aee5396340c09b250db602f0dfb22b09c382e0b6d3606db702b02e4c45ce74c2902bc5a72ae4a26029c7103f7f02506b3e0fad458240e59cf3b52222203dce59ff4d82102c166237e801f0ebbb672164c1e0a64d8f852b81a027b39e88b441902519a98a4fc180c9546364b20160691cc6a2b88130de34b7d15e2120448099294b61009841e2c20620e03cf7c024b180b0300c6bee91e0a05d067a71e340910ad72bc4c2007012657beecc00600c11f2ac89805036aa19377fa02025aa55ad83000),
  (1,6,0x461b6dd77cb760e9ca032f25d75000217af59457401a95153af5973081ad116feed7100b8c92d17eb6e0a48127f2a256c01ce8f7a3c896b05bddc436f816704adac7efca96304c79fba7f916107872f0d14415f00a8503f30f55e121ef8635c695b0cfb4b501e5d581641500ab7295600397b1325695302a1a650332152052251ae0c03500ccfaa54d7a34e02612d1e612d4c05df691122154a0a24f16e350149035c633a63574800e0053a122545000ca3ef7d894411ac84e8fcc94306a45b731d95410169d7ea0b4d40063fe48386813f0243715e85153d012ecbb5cdc13b03aa3db6fc8f3a02079c2120f53902f5db7e7e353808ed4cf3a5b13502052a26d9e73407bbd32607573210e63b30ff353000626a852e832c0a8f8fa7508d2a0bb29f5e69912909f8d10f025b2804d9c68616912707880083a63d260016853e827724018e75eda0a923034df269e87d22007a4b803c811f0dd7105eb0951d0925fe2c38151c015349f035e11b0acc27b72d39190459cac4ebdd140010f2b8aa89110c2a9e422c3910030c393153010f06194173ea890e04818686ce010b0c2caf0d4d0d090a95e5b9a3370804c4020c42810715ce1f151aa1030445a0eed72901),
  (1,3,0x882586d4c59830785cd4074e582132815840bdf8001cf75f5de017f0617c2f0d13d7e091db7a1b9497c03115ecfa7717b07600291af6177),
  (1,2,0xd8d8cdc2b658c01f7b5c265f98b0d9ad6328bd38800926031b6ad85),
  (1,1,0x6f5e78106478e04b6b8b646018d)])] []],
  .node 7 [(84,[(1,7,0x663112ae9951e084e5e2b854918012158300fc51601de45a96521150179bef2e04b14008a2eec4e09110b21936fb3270e095a635b6c590c0484f6a9de650a023db071b5410704d29f0ca91b060aa4de060f0d0402920131fd8f0200abad3feda1010455aacf41cd0003916f5b8a58fb0564a8aa050cfa005198ca0fbcf1072697cd62ccee019568fa01c2ec00a1189490c8eb078cb54ff1f0e9000153a5bc92e8017aba19549ee4036091daf6a8e3032a3a1daf90e2036ab27a0600e100f4779eb330d90024431d4a76d40192179d7738d3037d4d97a802d203b8c69961e0cf00ae28598a48cd00dd4487e956ca00cccccd9b6cc909e6c5508b6cc60d3d17d0afa8c50c5053ba0098c105d062fd8700bf030d3538ac98be00b41f08747cba01d20377a350b9025d440b2900b50004bc2e0f34b40793ff9ecbd8b105053959c210b002799a4eb580af04f8807c832aac0594cb9e0650a7022ea2aa46d8a500a326d764b0a306be1b655d48a10c3f515134c89d0526ccb1af709c0a4d41b71df8980360ed9a97e09705e58e796e44960797278c39ec9403bfad9e67409303be32e56ecc9200853930d1c08e01e88a92ca408d08881381f2008c027a27ac5e3c88059593eb37d88507e1379429a084100b4d9b959083062eae2d0a0882093e2376b8f6800738754488007f0a315551aa5c7e026150cb80f07a065b8c27f1d278002bb4390b347500ce303f334c7409b0218d38027002d159324ec06f055e227db0406e021dc45b3ffe6c095dc10c72c86b051a881d93f86a04db79f0bbd26605ebc03e81f465033333366a886405b7b7c49fc05f02786ddb3a845d03ee01630bc85c011423de97085b05c0b62c2a645a01dc2a8872c6560682108432585102fa741738de500241e840ebe04d04ac65578d8a4c05f734658e9449039aa2e1dda64801aaccbb6c204703dd203d53bc46071588a6e84a4405a8480f26904302ffc963ec304202b0047e5e123e0700e92e6c343d0db6c18bcf7c3c06b9a39c29f43a04cc97119e38390632d3b889b83405c82188a1d03307421c9dcc063003b44fc18b002d04476492a1da2a00c41dafb33c29024e668d28ac25039aa8a2a538230b67de05db402000b37aba425a1e0234aa6b64a21c0028fdbbcff01b000ff9302be017030550062fa81608a37a49e45415028d0533eca61202baa2ec1c6410074de8e98cf00d03546ee712260c013d61457e960804acd5769680070306a1bf4db405),
  (1,5,0x75f13e50ab56d045d021d4e31690857d3dc2475680e352ffde3f165073c74796e616408b1ef85d1c76002b0c2ea97015f008e9e8c26e55c0531b8b7e4595a0f67c4bcce915506d47d92c0095102d58d5163a14f027cc57529994d04dde01083ad4c011f497dc3994b00663e664ca94a021117f7909f480434205a98a1470759af45798742009c411403e14006df3767b7453e04fa9247bde33c06b3c010b61137041481a4170f36067a46964351330169ccaefdb33201636cf18c412f02abd7a8e7e1250094256cd2352401d80c3c0f3923010b669ecf052205c5c664508720),
  (1,3,0x4e46d5113d1840b46908012fd8102431cb6c0b97d06cc4c64524d7a07d324e0e92579019e878340a378019fccc9561b740b24be61d4c16f),
  (1,2,0x48bce814707900340a9b7ae5b8c093da14164f58907a2b597e59187)])] []],
  .node 5 [(20,[(1,6,0x46c82b8c9c13b048cf715f47d3501f12a9e7903300481cfd17cdb2a05a050ddeaf529014d43351bc12701e110b6a6d32603668229afe12303229f0ad4bd1d00378c2b08011b0294e965725d12015c753d09a11102603b49071308054f0ca794e103026a0bd1ce00ff008c1d433318fc0121f52c8560f701ef24949bf8f6011156aedce0f302b7d6522aa0e7004949ca27e0e102bf731ea110de0261b9b21152dc037674a749f8db0019be324048d901b31794a53ad000eace282f60cf02612bf72f34c90142f7580550c105087d2fa5c0b70280c91bb130b1008b88ce84c8ac01aad90a19b0ab001d1ab31258a900b8f4e3c2eca800be72f6a528a50101109457e0970262952073209302ae02faa19c9006837fa506188d024c58158a208700217bd465e87e00dd10f01d407c003ee66343f07500565babd4a0630142f75804c85d0029ed4d667c52010ddf43f92c51024146edd27c480042b4dcd3803f01d86e10f318390073fe4ef69836001d5c602bc82d004ffeed56402700c72a7fb400250126946418d8210142f758040019000c4310dcb41801c1fecea5341500f6e5a99b600f017d1d991dd009009e679a797c040228674933b0030327722873d000),
  (1,4,0x779f24fb8b17703cce3ebd63575048670c5d5017103d13d7fa0b56c0162dbc6e68f6804b93ce420415f00e57d9e1611570179a5a2a9bf5402a7b9aaebb1530041579acf2d4d00b78cc0f2a14700c343ec6e8d4501db97aa785f4402574d42bae5420023b6564a813f00794d5725a93c),
  (1,2,0x36a22820f218f000a56339a918a01acb65cce997b083cec5089e37a)])] [.node 7 [(140,[(1,7,0x122a724be98d590123d6175da157087e96263b0d540c684b2ebe395100d60f669aed4d05bfd6b0ee014b01b9893786954805429c271e014703d141b3e4074404a48a823ba942060cfe566a1b3e00d97b5c46613b030175bf9111360c9ffe879e812f02fd6f6b6edd2d03b3e8623f1b2c00ab1e697a912700176b52de5d240011d1dc06e52101be0d7c882f200e893a5e43731e00ddab14fb831a0e19d766dc49180eb725516d61170043eec81ec51509745b96a681120c5ef16f28ff0e03d21cd3c7e90c002db784c1e90b018aa24552250901d8421a7b810605abfbbce4e10500624f542e35020675e7b7f1b300012ee8cf0e4cfd036db36387fcfc055cfcb9c2dcfa074d0c84460cf90590c8538470f706d8580b9790f3061443b90fbeee0521ef52f8c0eb04b82ff7be30ea0da08237d2b2e202364b793dc0df0ab4fbd696a0db00acd63c36b0d903095298af4cd80870592006b2d60a9134fe21e0d500a1d4372cd0d200ae28598a48cd009052f43412ca0692210ae380c703f60b05e574c60af99d524520c30c759ab5a358c10513e67b0cd0be05b28f306e88bd070104680980bb02400f44b064ba072fe413a530b50658d3393040b20e4c2fccf570b10317d975a78ca600b933528dc0a5072b26354ea0a308d74ec60bc4a20394de62f9009f0351db89a1389d010a103ce11c99050d5612da30960a6932f18f58940689aaba71e891014ab4f5af388d0199477776dc8a05acd7c9dab888014ccce69ce8850056be25a79884037354599514810954b2b81e007f0c90a056718078003cce72ba007503bdd13b7d1073117d3ad120a4720ab996ff565c7002badc72c4406f1c511444b3d86902af1f2a696c6609d4ad5d78846400df6abf8de0630167baccb58860064b5d591ab05e067321ab63d05b081570537aa0570008e1db96f8540868ce1c9d204f09a78bd612584b011ee170085c4901f4fc6d7ed44801766edb216a460200201567704506fd240e2a2843035832b4e71e4201b8ed130a803f0891969993203c0173eeb552823a07dc7d78aadc39000007a04fe036017fc45f59c031018a982517bc2e08fffac6e98c2d099f18786b4e2a04a4fe58816e2804189fe95bca2402f2a5df80801e04b04f64ed941c032cf766ec281b0270209332341907e5e938a76c1500175ecd5cdc12026fc7aab5cc1000ad70d8f3e40d0571529b1a960c00b915d627880900388e32ff6007019510ffc7d006000dcc26123803),
  (1,4,0x101b834a85cd8a0d55e5456bd58907884443bb83860855e839b32184002de3303c4d8100ecd5a166cd7d099ca477601378043ae6e8db5f72026b0c8b4ef16b07861713c2c9690c1bc753430f66005397d4f2496504f4098dad55620c8a4d48bbaf6001ece3d6271f5c113dbebf14275a),
  (1,0,0x268902db8d90)])] []],
  .node 7 [(28,[(1,6,0x18a4b69331b3c0182cd61f6313b01a727a0890d3903885e3682df3801153656029d2d07c9271fa8c12a06b1381ddab52903e62d582ebd1d04962b3d76491b01e74b67571f1a00c15398111111038b5cf5af810f01ba9646daad0500ab8acd428f02004b1b9eec00ff01db0db12694fd039889d6f74afc02591f290980f600f7def73850f304acc2beccf0f10bb39a1b0cf0f000cdaa059014ed00fbcb352370e700f97fa33640df020a9ed49986de06f2de2e6110dc01b31794a53ad002341379c7f8c4021b3ab528b0c301323baf0030bb03ee50c6a7a0b7027e7852379cb4001667f5fb78b2024132c3d280af03c6f7d9ec3ea80576f519cbe0a0041f610ca2d4990177c6724bc09700bf146cc800910467721d527c8e00a3a3c78c5c8a0360f82333607b02db712e85087905cca80a374476050a7c73bb70730122c9a215706c0223164f5ea0670000000000c4610182c53cee405d009244b9c9e85a012d449ea30858022951c17ee055018cbd55330852027fcb4f64f8510171a6c60be0490094d95dad003f002678f6a9f037004549521a7c210000000002301b0142a299e7c81900aa1f74d3800f00b78cc0f2c003002de3303cc00103d21cd3ca0a00),
  (1,3,0xccb315574ef72020660f925a96b00b78cc0f291570d0ecce0c6b954001002bc4537500232a2e38fcd4d04c3b6dd46294500e400b3272d41),
  (1,2,0x5e1da7454cb7e0491ddb469f177034dbbeb7021750262e7f1b89d74),
  (1,1,0x42ec239a6a386044e38c8b59183),
  (1,0,0x28e5f8e89618d)])] []],
  .node 3 [(6,[(1,6,0x4000004057aee00c89c2c6674ec040000040710e803b4e8d02270e404000004066ce2047c98aba624de00ce302433e8d403f79dea68b2d2028981baf15cc6029b4a32f8a4c402ec62b1c83cc00397294fb108be008383ff9f92b60206d07c0d54b402ab8db255fcb2038b01ce67b8ac009e05fbaab8aa004877a65788a802472fe9d7b4a603f69f8c636ca2002dca9cdd309e03b7b87d1d349c002ddaa9e3049804000004053496040000040834940149914f74788a03ae6aeac36c8803486fa5eb1c8202c09201598c8003c1088760547e002de40c868e7a017999b1c6e278012a6f73f17274006d0f2334da70025c99afabf86c037e9e8e5cac6a0400000406ac660400000405f464000224325e046204075487541a6002ac0bd6ba985800aea08e2c985203b1011341804e03a0631b69d0480400000406aa46037de3ce6da84203c1bec684cc3c0400000406643a024853727800340000000000cc32023562bb7cb82e04000004067c2a0400000406c0280364fb5bff5c240021c7cc2c122003332d78913c1e0400000407341c04000004067c1602a196cf622c1203e399a79da01003b7885db0180c031178807dc80a004b412cbcba0800000000000602),
  (1,5,0x2eafb3740b97e03d6775123d77c03848692ae557a038930837d197405316d740c5f680474e0f3baad660509968de81d6006aaa480393b5c047c2b88868b5a024f86516af55001960396533d4c04000004074f4a0189292f8f1346000b1f62c5f940002def79ef993e02f57cde73f13c0201a981d34138039dde3f8ba1360206b389946f3403417bc4e167320527807fb99924044b806b621f200058882da62b1a07e2cce2c4eb18031efd34535b14015c7569fcb10e0400000404cf0c04b4c63b7be3060358a24aa7ab0002abb3e1455efa0000000001e6f20548eade1096f0),
  (1,1,0x4b76559702f8c00ef0de1b0e784),
  (1,0,0x2ec5d78827790)])] [.node 5 [(30,[(1,5,0x9adff2f968fa02cf984f1232f6001c32e535d2f2012163b7772ae8021e0a6f229ee00419ed63ebb6dc019be1223f02da05ae8ce17544d4029e2188c588d006a5d4b92b82ce032759b851e0cc0156a4e399bcc8030523fb8526b802a29d2fdf3cb000aef2f8b5b89e05198ef374549a03b9d82612dc9001d322788a4c8e01b5975d338a8000844331b8607a052f7ce9260c7801b76bda34905c00433e20421c54008cc9dd864850021e3c75cd92400089494efba038000abab8caea3201e043055c642601f196ea03761a0023529a9a880800f42bbc127a0403555558b06c00),
  (1,4,0x426f72515714c026f70f16c7f4406071d29b3b54202fb191d6cd73c00a01e0af17338016d89a700e53401f12a9e7903300347c18966f92a07966efb242928045daad4d0312602d2f500ea8d2208eee2f566611c001d6666b54916064e24dca28b120b957f91ffd10802439ce7e26f04),
  (1,3,0x1e5d2f6ef7b8205927c3ef2bb76041c4acdaf7f7001e5a4a659256e02ab995893c36c014a9c35ce8d5805141a406c975401dbf2b887d74e),
  (1,1,0x1f8797d8ec98802b00396bd9f84),
  (1,0,0x437e0698fcd8a)])] [.node 7 [(210,[(1,6,0x8857f470960f8007d2888b564f6016e44202a6cf00e9684ea157cee0e44abbc5efeec1d32cbb983c0ea0cbfe34c0ed4e608abfc3bc776e20764ebec912adc05074867ae26d80b11c7794274d616f977c62f9ac40443d44a4fa4c20373e0d3387cbe10231c131346ba026e02e4eebcb60ee3fa8ac856b20374e8bab5faac025fba466b32a600a08ec67dc2a202131fd90d7e98049a99db21b096054045a92f988e01d5f6d2d5568c0158efa38aac8a0c05010c3a188807c93c563738860b7feb98692c84050dbc029746820a4042e1ffd08009eb717040be78012ec0ced4b47411c1985ec232720b81a40f377c70124e16a5f5786e01ede2321e286a0c461cba74086808f9708b46c866079add1a5ff66416be4cf61b5e5e0993e62d72165c06b1a40e2dc45a01afa59a67b4580662d6ce5f14560e099656b7445413bcb0b74c5a50073301e590c648090557f36846460b304f4d1714440a380707bc2e420bbf24ffadae3e0214aa7e78803c083e101285ce3a06f85e901cd23607f218eb2a3e3207fe8a103e422807214cbb33f01c07348a518e321803998c88486816025768c42fe01404c13a8e96440e04b5c5d38f260c0515869ca9a80a014dbf586c9c08),
  (1,5,0xb6a67eb67797a0bc1cee879317808d3dd46fa5176015a064fb32374141f0f4204ab721057496c0af9661093ea8b9c1764023798002c1762062b1e5680775e08f11de15a895c13e1a32a8a595a0ad140443a495405c5d98676c5460842a9c287f54002e56629fa893c00df2737df53320fd8326b7ead2c009b746291452803d445088d1f240a49c0799c0d2203a3cc9468c51a16a1662f602f1817b11875441f14097ad24e7555120d2556480cd70c0a9cefbc75a70a120899dc78010606a5152f6743040e5442e2816502112b634a212100042a7791d650fc0d76893a9b3afa),
  (1,2,0x8f74c5b607b901200dcc0cfbd8a04d7276cc281840492d08dd6d77c)])] []],
  .node 7 [(42,[(1,5,0x766666f4a78e60a01dce0f4f0de1c4d0c5b1640da00456f4a6426d8029e2188c588d00509e00b3186ce02f51b9e1a74ca00cc96e5d93ac802f3444d5b2ec600364912028eba0260b5d77edcb0017c6fe471b6aa03af7afbc402a801042cac7da6a600f16a5c5e0ea201e469e8dcb2a007688c9d24129e022b8b08df569200e3fb9b788c8a03ccad71c1be7a0d31d86c702e7603ce90880d106c0315a15c145a6201f89a2f15c656030303f182a03e013f8752958c3804bdebd7423226003c0028a9ca20013c8929a7ec1a0164ccce15f206000000000012020400000406ea00),
  (1,4,0x413febc74b4603f3901658213e0121826bc3093204c0e20b20912e0ab3f0ad0de32a01424bc3cedf220277fceeeec11e02712c6157a11a03dc5c82309910017f80c490530a0213cf703d32fc025844a63696f8007b237a5ffaf60312598165b0f205174126ce50f000821250936ae8),
  (1,3,0x3c3a1d6ac97407ab517f174972036016dd8ef97007c6e2ff78bf6a0106e57684615e10d2bd816dc75410619f618f475200432f42bbf350),
  (1,2,0x7eabe1a005788040e41a595a58600f9865c91737e029b22e3c1d17c),
  (1,1,0xeac9802ec918e05adfed2b3d18c)])] []],
  .node 5 [(10,[(1,6,0x2fa88cca452fc00b96c2fc8e0fa01450d7c0d94f6064900759918f003555558ae4cee0454d5d31142ea01cdf3f179cce803b4e8d02270e4009496195a0ce20479e271f1f8de00e9342b0534d602cb64b6f0ead202a0ffa44064cc01ded70f9b40c601b7e2a668d2c4026fa766417cc00416d5385216be00b60b532c6eb80228b8c00000b4029f44e9522ab202efb1b765bcac004877a65788a802472fe9d7b4a60591f926e09ca202e9c210f9689c0442a75809449603555558af9094017682c8a83c8a019f8558d44088029dc4fa95688203165ddc09c47e00c09c0a82ac78023fc92fe09472006d0f2335bc70028a7890b8986c02d3f3e306306a045290999858660372ecfc85b86403555558ae346000aaaaab56d05e002fbcb09cf85800fb451b18e0540003f5e2d5c45202b4696dfa704e0190c38dcf284803555558b0de460271471a96584200aaaaab584c4003555558b15c3c040c435ab5f83a00c72108bae036019da8c71ff634018ab81025142e03555558af102a03555558b2002802ba50b0a99c24028882cd39e41e03555558b10c1c0000000000641801c036d427b41601f6ec240c8c1202e8548c847c10030cddb258d00c0294b94e2d400a),
  (1,4,0x3eddd60082d5000f769f98bd34e051972e2c99f4a025cca7dc4833e0406ba751ed53801c9bd2bf19b360524e9368f0b32016a4ad7d17d24011d5f72d5192003a445ae96e51a04be621790cf1808023915c79314090c16229ab90e056ff7dad38d0c028e68331d5f0608954da85d7700),
  (1,3,0x1945045966178025e1b8b597574014708aa3ce76c02f94b16a9476602485ccddbfb62040000040715600147c451d7d75c03937d7b61b15a),
  (1,2,0x268902db8d90075a908c2cbd8c03a0821e27d98602c0d69a64c17e)])] [.node 7 [(70,[(1,5,0x9839a76c1c8f405f05ac8bc90f007bb64e0c60ce8023cd086f63ce40cadd64abee4de02ebf9911d36dc01e0fac4e0cad009f44d013b46cc06d016898e00ca00f56603d6d0c602f02845e0acc0006b2c1cda60ba063fe2f5525cb405c70fcb7f6aae01ad92dac7c4a004792f4384c49c02689f2988d09a007fd786122490012f2e4fc3bc8e041c9a022e7c7e00c14d685bc87c05c373918a967604b70c97e91e5a005ed2b05bb2580a085c11a7f84e00b3a696605e4003b08e85250e3607d634649c9030018cfe02d2802e032a090aa9e02a008d6e7963a4040372918aa38800),
  (1,4,0x439cf0cdf077200f5bb25cbaf6e068ad42237656803812b0ceefb6201a380c7596d6002917a3892fb56087d69fad2494e05cb084bfc034a086749f0814944041586377f99420463864528c7360aa57544b0c33012008d2e007b2a02ba7e6ae31326003267feb3c5200b27e8edf49908),
  (1,2,0x8ce51e2352f80017fbb5a7f857e050b4420abbf7a0404cc6a67fb74),
  (1,0,0x30ad39ff7438c)])] []],
  .node 7 [(14,[(1,6,0x32ce5acb3d73802aebbc186c136008a190a53593203c5ac04d7c52c016c64b74e57240bae4d07df7b180400000408771404a082f1628f0e062d17e999a90c070bae6ade0106033f1ac7324b000400000407a6fa04d8e362af04ee034eb6dd7a4ae8028f737756f2e4058b802158d0e202a3d3bb879ed803f79dea68b2d20505907d0d74c402ae38bc94dcc00397294fb108be0206d07c0d54b40184cec06320b2045cf403ca36ac004877a65636a802ea5249c052a6052675ae3126a200b6332c5aa6a003b7b87d1d349c040000040534960800fb9bf6ae9401bde35548aa88002dd69589f48403486fa5eb1c82062af93e453c7e00c09c0a82ac7803c365cc129870007b9f584c9c6c03e10f60d16c6a03885d2448e8660400000405f4640400000406106000de41105d785a02e0a73ce02a5800aea08e2c985203b1011341804e01b1870c6774480400000406aa46037de3ce6da8420400000407143c0400000406643a0248537276c23400000000012630023562bb7cb82e0400000406d22a02cdcb8ef3d2280364fb5bff5c24036174363abc1e0400000407341c0400000404541602a196cf622c1203b552e9f5481003b7885daf7c0c033f63f984900a),
  (1,3,0x32df72f79a56003d221a23ff75c0776deaeadcf5a022737aed8415601706647d52150015eb398c9274a0767ebd7b1c548008da8e892853c),
  (1,2,0x2494d54825d8402baf567cbdb7a04f3a5f40a596e09e10993e74f66),
  (1,1,0x400000407ff9000ed03443e4986)])] []],
  .node 3 [(3,[(1,4,0x7eee8160936a024641a1c4115e001c7853807f54006947c0f27b50007241661c792e00352fa6e6992802a0d182fefb22004b412cbca91602a38a9a0ae70e0126df301ea4da00a0b8004fc0b2004b412cbd5c7400816175aa3c6a003f1d7fe1d862000c23acdb2420004b412cbcba1a),
  (1,2,0x691cf67a417e00d20627728d7401238c14d5cf70020d79963bb76e),
  (1,1,0x15a3f72d177840114541cbf8b82)])] [.node 5 [(15,[(1,6,0x25f2b2e9d37780414f0f40e13760381a2059eb16a0400f24b026f6802f24267486f6200bb1f13edff6000b1172c2ba75e022132fcb1d55c0061f20880a14e04009e81b60f4a00fe56abe01f46007ec9b3dc4b440063ec8e86c32603407b8df44524015fe2cbb0952203cdc935db112001ccc20a8e691a047343793cf71804023911bf1d14016ff7d6cebf0c013fd8d4a06700032d80326416fc05180b048c48f600f02afc57eaf2009f142d7a4aec05c5e38a6db8ea03c2b1d22776de04c3271fe470da0010b13a4f8cd600646b46afb8ce002deee38976c802aa98b1b652c2002def5fd130c000a16052b5e6be03ace28e98f0ba000b60a7d742b8037de9c69b8ab6000e5722b4d6b200522a48df1cb000552d0211beaa01a9a57359a6a401accb889ec89a005eeda112009001134d0cc14e88011f6f4d7ce28603b6fee62b567a006f32eee520720553031f75e86e008ad283aef46c00a7b114e0586603fdc3e59b145e00a9ab7cb05c58002e62099a8c56002bc0249f505403b6a3daf34a460000000000763a002e0c8d3f7438008f7b5e1a2236003f36f3108632008314c7339a2c0000000000a428009d1cef7e1418009d1cef7c340e00000000001202),
  (1,2,0x1492522e07d8602ec3372cb0182043b2278df117c03fb395ac09f7a),
  (1,1,0x1bcc6ff2d0b90035a908825158c)])] [.node 7 [(105,[(1,6,0x9c72ed028311e02b2414c6dc91c05935c288057160a2ff11faf9b0e020e784ac3670a017197d0e9b306141a397a7f9efe00b771cf844cf8030cd4bad906f202db86d46e2af00834c8507320e801257558cb7ee400089bee3172e2011b9252a342de067cbd05a92cd401bcf89f4b64d201a6c1165e86cc04ab31dfc6e2ca0992008ef1dac804f79fc1a57cc600d215076a90c00001941263b4be0797125ea308bc034734d095f2ae0263fbf6548cac037828504bd29e00f84b36a9fe9a0089b451de5e9803a3bee4562092002dd74c6d568c00ca98cecc048800995c92fd108601a56fd3543a7c05c16cf9998e7604e63643c1167201cb7ba918ec6c03aa939586f86a000ecb5c333c680a6ad1125b166207e367b397f0600416a952ae3a5a07aa36a386884e006b143bac144c03f9580357e64a041b28745ca04804856750f5403c0604d3f0f9b83a069eb59bc9b23801ce34173cb236066fbb434120340741c56c694c3002e9dec68a3e2e02a21e17b0482c04a6636d0d5a2a0494ffe050f62605aa788b7aa024020746ab82f0220164c133b1ae20001125d7a57a1c00a32c96ac201a013a3349a0b81000dc4508301208007fe0bd89b204001d3c31f37400),
  (1,5,0x102f507184258c0d0d6ed35c578803bf134279b38603878304f35984026ec75516917e029891d62ecf700b675cbc95ef6e067b75f514236c0f65b38b13556a0fe2ec2cf5556800c824fa5d4d66070f5927d52b6204b93eebed49600107ccb6ce79580c22a931d0f95201b05931b7c15005432d23909b4c04260635da374a05c5af5b56a148049c2f842cb346049b517d9fd944059aa5d2a6db4208d1deb7ac4b3e00fff9edda8f3c057e8e90db05380667975b596136007a4977ea7d34018e5f4421ab32023a4c1dc5c73007e300a906e12e0a0000b398512a06dc7517347f20),
  (1,0,0x50c70781db8e)])] []],
  .node 7 [(21,[(1,6,0x58b726bef657801dc539f6555720040ff488ae17000ad645b15b76e00a5b57461cd68003e8ff2fe71660211e7d5210f64003f6e4e8bdd5c0376deaaa5ff5a0348d76cbef5560168256fa67d4c011f15059bd348000b1f62c5f94006413c431351340a0601b181d52c01e9d5fb9a4328035987781c4b240326ff58e775200acc37a2b0611802aee85f6f3b10022d17e594db0c01f5b503266d040128e9dac740fc0112775403e6f600d8e35ea98aee0320034a06ceec00ce24bea1d4e2063c324aeb88dc02a56af6a208d80115ebf140cece02973a641708bc02bec9120f32ba0113eece5c62b60125ba8e40b0b000a3225feb3aa6038fcd22248aa20400e8d360d6a000cce1e2746a9c0400fb97ee7a9400d1dfa1ce608e0531876f5dea8400a6d735accc8200e8b9eee672800269f0b6e4e87e027449a799fe780384cdca286674019bbab627a070002dde26acc06e01996834389c5800b771cf844c5203e88cf6c31250010704d93fda4c04465d1fd698480042ad67a242420089b451dc60320164ccce17dc30002dd74c6d562e0000000000a4280000000000e81c0164ccce14781400000000002210005dc7f4d59a0a004b412cbccc0800000000004202),
  (1,2,0x1bcc6ff2d0b90011865d63c6f86026eae2cc4ab8203d6775123d77c)])] []],
  .node 5 [(5,[(1,4,0x30fd259dcf1a008cff11b0d5120031a40d69e90e017197d0e9b306034693d43ec6fa0021a6e2d9b6f0018761673626e8035f18f60b76e2001c765d6866cc00b1cb8dfeeac400816175aa3c6a0051ecf9eec44e003e15b2264c480061f20880a04200000000007c1e00000000001404),
  (1,3,0x3230a400d436e0106b4ed5bbd66001c7853807f54001222a3fe935000b76fad2fc94201efdeb61d553c0129766843e1360004ede5a00b26),
  (1,2,0x3ac85732db78a022d439221e38400866cfb1dab7e02ec40db5ac978)])] [.node 7 [(35,[(1,5,0x2a16e593bc2d602de7c3180aac4044181457d98ba05f49353ddd2b80203b3fc6d30b405055b205426b200a3225feb3aa601b3afcb9b7ea204a2899d23d8a00400fb97ee7a9401dafa3062dc9000d1dfa1ce608e065da59f255484001d3c31f3de820269f0b6e4e87e01686ef950ec7c00093478acae7600a7b114e0586600349b66259258045ca9258e884c014684bf224840010840f35ad434001d3c31f5fc2800c105b8d9521e001d3c31f42a1c00323b50e7f018030704d90b0e16001d3c31f3cc12001d3c31f3c00c001d3c31f62c0a001d3c31f2f206001d3c31f3cc04),
  (1,4,0x99e606aadab2c026ac83299ff2600190bea28072401524349418f1a06b8e4561207180a2986d5bba514039d0fbc63990c025ab5d6b0350203130504d7c90000bebb973142fc08bfb6ec4a2efa0446a964ad72f6055ba967a86cee0c6d091300b0ea00aecc7beee6dc02af6fda9b7cd8),
  (1,3,0x5ca31b3253d5c021ca41fec115a084435612f3756052e421c1d6f5402d5766c06954e0599ecde00714801728e3b46eb38001d3c31f4b732),
  (1,1,0x3fb395ac09f7a060314f557556c),
  (1,0,0x444c652ecb86)])] []],
  .node 7 [(7,[(1,4,0xe858a288dd540131d2f4d16d5002a14c6b3e294a04f13d02e8ab1e0230c0988a0b0e0019878375610000b149268cc6e801257558cb7ee404db0f1ac3c2de03b518dff40ec6015dadadd310b20225c0d049668800841e01c3ba7600816175aa3c6a0000000000522800000000005406),
  (1,2,0x19bd4b0e6e97203863024d7fb6800d208d48d7160002dde61c4d95c),
  (1,1,0x428d3ca805f8c0251775073277e)])] []]
private def negT : Tree := .node 1 [(1,[(1,2,0x691cf67a417e001c7853807f5400a0b8004fc0b200816175aa3c6a)])] [.node 2 [(2,[(1,6,0x201a981d34138039dde3f8ba13603417bc4e167320214f58326272400001c7775d52001104c57e2131a04000004084d18040000040877140400000407970e0400000404cf0c040000040711060358a24aa7ab000400000407a6fa040000040626f004000004057aee040000040710e803b4e8d02270e404000004066ce20403350e0e36de03f79dea68b2d2028981baf15cc6029b4a32f8a4c402ec62b1c83cc00397294fb108be0206d07c0d54b4029ae071a4a0b2038b01ce67b8ac004877a65788a802472fe9d7b4a60400000404cca203b7b87d1d349c040000040534960400000408349401cdd7eb7f6c8a03e3a42592108803486fa5eb1c8203c1088760547e00c09c0a82ac78006d0f2335bc70025c99afabf86c037e9e8e5cac6a0400000406ac660400000405f4640400000406106002ac0bd6ba985800aea08e2c985203b1011341804e027983eb4b2c480400000406aa46037de3ce6da8420400000407143c0400000406643a02485372780034023562bb7cb82e04000004067c2a0400000406c0280364fb5bff5c2403332d78913c1e0400000407341c0400000406d81602a196cf622c1203e399a79de41003b7885dafe40c033f63f984640a),
  (1,3,0x216a038ca376e015e6934a6436804000004050366040000040715600400000404cf5c0400000407d15a0400000406bf5004000004074f4a),
  (1,2,0x2494d54825d840396e30d8bc17e03848692ae557a0400000408d374),
  (1,1,0x400000407ff900400000407a98c)])] [.node 2 [(4,[(1,5,0x2de3303df975001157a693b16300e9a0459e015f00b78cc0f2915702e1a77881355400b78cc0f2a14700c343ec6e8d4502574d42bae5420389a52d72552a002a77c013051d02a84ee12cd11b00c15398111111007ba48313c10f004b1b9eec00ff039889d6f74afc00b78cc0f320f702591f290980f6000c418d9738f300fbcb352370e7039b220146e6dc01b31794a53ad002f51a6cdc1cba00e550f70f00b700b78cc0f0a09702f6ec532e288e00b78cc0f1808700b78cc0f1606700b78cc0f2605700a6e6bc42000f00b78cc0f20003002de3303c880103d21cd3ca4400),
  (1,2,0xb16099c46d89042ec239a6a3860389a52d73737800b78cc0f0b177)])] [.node 3 [(12,[(1,7,0x44ff3bd46f30e03d21cd3c7e90c00e6ae9b4a210b049faaa05bad0a04fef7aa91e1070497de9d747b06002de3303b510500abad3feda10101a311c4b8650002abb3e1455efa00d98806b4f4f800c5dd098358f30300953bb504f10548eade1096f004000004057aee019568fa01c2ec00a1189490c8eb03d21cd3ca46e803b4e8d02270e405a1cd19fc8ee2047963a19f2ede002de3303c38d900ce302433e8d40192179d7738d3037d4d97a802d2024d3d0af4a0cf0057ee0f3638cd00bce8a48398cb00cccccd9b6cc9065ba3a9dfd8c600c03ee7c130c505a17830ed28c404f9ba8a7440c101f1b2b3f1a0c000a0e6cf4b00bf002ccca74ad0be0189ab580a40bb0459e1852960b9048fdc24bb8cb4031e628266b0b200faaffdd7d0b1042aa1a7adbcb00214a5ba8900af007afd1e7f98ad035d1e9e2bbcac01fd2382ae30ab004877a65788a8002127f72378a500b78cc0f2a0a303c8bc5c261ca204010dfd2bd0a10325ab34f3d09e002de3303dd89d03b7b87d1d349c0213f3ac90ec98007cc43205c09703d21cd3c7949603055006309c94039adda9b0009300cccccd9d408c004ee1519ce08a000551c97f308903c5aa30bd5488002d5ec91fb88501777d1705d883024dbfa8165e8202f108a5880c80004b1b9eeb007f04b3cfe48a067e058b0c2d93787b00d1bb8e3dac7a0034d2f455707900ee87838cfa78002bb4390b34750175b0a0aece740189cd00e420730119d88973887101c5aa6b432c7000cccccd9b246e02a53b8755be6c05c74fe411ea6a03d21cd3c9ec66033333366a8864014cf312ccd662030ca48979aa6000289166c0985d01b76f8e2c085b01b15bd8e2c8580057217898e85600faaffdd8605102b65115685a4e000551c97dc84d0189ab580cf84b01b11df09fac480402603d11c047033333366a4a4600cccccd99b64401810a789a604302978deec5b84200289166bb243d02c70ec8ac043c033333366a683a013d61457f8035021a70423c503401b76cdf6e503300cccccd9d9432027ac381e9002f013ab2bda2902e00289166bae02d00d0b44186f02b030550062d782a030550062e602802982e8e643824003132462fc02102b35fb50a762000a6e6bc43801f02387d7abb401e037afb5b30fc1c00289166be90190305500630041600e1887d42e8150273b39f256c1202e8e9a9c6101002bcd85fd9080c00d21e971a000b0216c882a5a00a013d61457d0a08028bec05954007),
  (1,5,0x709477df7d6d01307b2909f1680446fdc37bed66002de3303f0d65039cfe6d094b6000379760c6415f00b4146067af5e045b8e534acb5c053ccd7eefc15a02631663459d5502c50e127d955104dd4b88f5814d027f2c668cb14c04000004074f4a014ef92dc7673e02f57cde73f13c0201a981d34138002dc187647137039dde3f8ba13603417bc4e1673200a3334031212f002de3303da12d00faaffdd799290155c222d20b2400d21e971959230525185a9d712001d9177671811f002aa4fd6ac51a0400084cd309180065db5955471601c83a11830d150179bef2e04b14),
  (1,3,0xfaaffdd69d8102e85902fb017f039ab54a2a6f7e02ebd82fd5f17d03848692ae557a020c6cd03ae1750565376a3dfb740a00a55c2d416f),
  (1,2,0x12f9679556d90056ef21a62c98c00cccccd996f8803927c36c9bb84)])] [.node 5 [(60,[(1,7,0x279e2ae83ef5000e751fcf3954e00efc94310914b011457b4d9494501880572444d4404af8b4cb271430521ca4c45b14205a381fb7a693d0037a9a33a7b3c02e848f90ad13b06ccb5c3d9e935002defdfd62d340354523b21613101f12a9e7903300319de5928992a04d38410511d2908fe8e3f2c572806d22824ace1270482b10013792602946392968923056ca80aa8792203ef6bd870791d050db22f3b951c00cccccd9d411901cd052e70011304ae7f46911512015c753d09a1110b975d73562d0802439ce7e26f0404bd9bc381d103068419c8996d010ba348455400ff00023a1a6d3cfe0097624be074fd02a5b052edbcfc07e7a3539e7af604513cde7094f5003f3817c250f302107ea82d18f2034b5f155ec0ef03a7fc7a46b0ea02b7d6522aa0e702066f8a12b8e300b7a31be598e10150d49e64d6e002460f810922de0261b9b21152dc037674a749f8db065f08422372da0019be324048d90316578cd830d701755ed084fcd502703e5889f8d0088918d21304ce035f9eec41d0cc01c520b46d90cb01945f2993c8c9018493c72332c804066f010634c202fe257e21b8c000ad28b6b234be0086f39c7be8b901053fec74f4b80cced7d7cbe0b70183e4bfb044b601b3fc4e14c0b10026d3044ae0ac006542485e10ab004537de6c8caa01482869ad9ca601947176ff58a5090519525d74a400b6d9965d809f026418915bd09b00f638cce3709a028c3b2c708097027f3579de78950772b133d10c9004d12ef338008f048945213b188d000873d13a508a0041896606808900e00b8f59808701ab1caef598830150b2edad587b00a85f9e5a487902390607001278024c8a85632475013f97abcc4c7100ba884029586d02ff805c97386b036a1eb1bf6869076cbc0150b067079be48cd3c05f029d9a8f94565c0a3c6bd852c85900caf34d3ad858028a429b492057005c9360cce254002d76d3c14052025d3627f6604f05a3996637084d0120e2c626564801227a45e23a40001a8e59cc803f00c609440be03b0587e5e9dc643902b0bfc7ce842e01f75d4cbb902d01308438ec342a01e9dc398ab8210134d87519941e05c58bc22ccc1a00f09394803e18055e537bc37017048dec4abc7c150290db1e9fb013008575bb0ef812012e08f998f011016928bf6f821005cdc97c94c00f005fe41db4260e017d1d991d94090014aa15607405004acbbbb7d00402fa85e04de8030182f4f802f202025aa55ad8d200),
  (1,4,0xb7cc777c0357502943e83ab0973072807e9ed4d710025cc09a07d700530dc3d05256c0056d88b1d0d69004ce436ebb5680220b22940d16703a6ac5d9311610398053dbc015f0621141abb295b00db6946e96d5800e57d9e1611570566b7f75e5f540192e1f53c5953013d14ee6dd951),
  (1,3,0x15971d287e58d032ea7ca27c98b017f1fdd17858a060b8699c6ab8806c3a3e6f001820075ecc32acb7c034bdc73d0117709a76d3300cd76),
  (1,0,0x71f8736d8c18f)])] [.node 7 [(420,[(1,7,0x3705e120780fc07ef1c11c570fb06c1a55fc042fa05e9cfa1bff8f90a16791d42a0f8079be3d531e0f707aa76a2b220f30449caf49896f0093adb826d10ee0b5261127934ec09c351fe3b68eb0f00be6ab152ea061d4f8301e4e90ba92281cc62e60ada6a2dcd78e201bc5c816600df1a2251d6caa8db00acd63c36b0d90f1b2d19ae20d70870592006b2d608edf2fd617cd500a1d4372cd0d20180acd522e0cf07d7addebed8c802019f279bc8c600f5b0f83390c50aa8db99b36cc40890c9a9d480c3106a682a55d0c10ed1dad67d00bf02333fdaaf94be038ff7cc1228bd07fcfafb3c58bb19d7a667c9f2ba08d9fbe56170b511cb260219f0b30908de496258b21224f0236188b1044bfcf4c040af0e686c5da388ad002e67fc22a0a9047922bf1270a70205bc07def0a308dee06d9268a1086da93058809f0c8eb905dfa89d06412bd84ede9a0cad16d6536c9805afd031244c96077d0ace4780940218bf863ff09306520eedc628910ceec343bebc8e0344ef797a388d06d11fce85008c0048340dd1008a0c367841997c8804bdc8f7db908706c8d7bfc8e0850c1c1b13c78284041c6baeaeb08304f5c4e554e082103322ef12c0810fa86e5312b6801081cd0220007f000449c318307e0ad647a1260a78079684343100771213f5463248732350bb0cea847212b7c34df996700d1354d32e5c6e010511135d8a6c15616e0b2dfc6913a117c0490c6807c2bcf06272660174b4996b046505ee1a67ce5264087bea3b227063037b3a10ab0a6201dd24f8ad46601466ff24390a5e076d35069d485d0b7dcf72c56c5c0e2d77fce3105b0a35dd477f4c5604490a92fd885111fa5deb9d5850068fb53691c04c0d6546a0e8d84b011f05fe1cce4a08d3a46acb244905dfd86d3ca4480171a3a0ebd4460f0cca1f20bc450563e82608ec4408b1be02e280430729e3cc97e0420181544f6cd03e0ea767e683443d0e8d0558038c3c0951960c4d383a0b8f6346c51a380f2a03c2f5e83304db362573ea320dc40650654031187eae925ada300bf1a27447782d0aac8cce771c2c04948274023c2a0211c2923e6e280c35e6fe68c0270ba0feb86228230424be411028201412e8f748b01d06bbacea185c1c09efe22402e81b0facf01f9610170fd931d48a30150c43f099979a1407cb36fa68f01113e1dfda13600f055cdfc3d8c40d01cb6c95d4720c01b3f02f6ee608022b5d56482c040056b667374803000893d1d35001),
  (1,6,0xfbc52b0d221890175ee1112d18706905f0190138609a7d953fd37840f8bbe06ce658102fb5daaa8e57d080d32afa1eb7a07ee70df67897908e420c5364f7805801a9119ef7201c196e258bd700862a1e263016f0c670c508bf96d022ecfed6f6d6a045f592f003d6906da747c2ed16801917e67d893660b8fe36ea491650cf8fde718fd6409583c560625620c552ee1fc436001aeca9bdd855d028bbc4da7fd5c127a8c39fc175a116a5e72fbd9590123d6175da1571391050027bd5502be1fa7d117540a29c9b635ed5106b01ac06da14f058577bf54514d034295aac8c14b06338fa4b7114703926cde8063460529ce7db449420b8a4aca798f3e01cd6bc60f793c0925c2afb8713704673ba2215f3601969e0f64013300109dc2665d310d4331c7cfa12f022a14358c652e02fd6f6b6edd2d058c2a3df4312b1257311a8a312503464c9671812106e3095fafcb200e893a5e43731e0025e6eabf9b1a0e47c2dfe473180eceaf98c74117014f32f617251601de45a9652115056a79d68f391305e63c6cb025121afcdbb42efd0d095a635b6c590c114b12a794b90a108c5c17b7fb0605abfbbce4e10504af602c40d70407fe3f89c437020c62cdbf5a1300),
  (1,1,0x263af6666a18f0b141c393acf8a),
  (1,0,0x73a855c337190)])] []],
  .node 7 [(84,[(1,7,0x6d0dcda54455e0099401bd3115b009230a8b1b95900b78cc0f29157094468c21cb95612cf435f30af5405c574a80a9952041a29b74761500164529c30c746008ef171a769450fcae8281d5943043121d0b8754100e5bc574f993d050f4e33c9413b01a727a0890d3903885e3682df3802052a26d9e7340981028d7e353100a2a9d1aa3b2e01153656029d2d006307d4ba3d2c0997650346072a05e46b5040dd2903552a791ddb2802aedb08c5e12702c90cfb1e811f04b2fa25ca791d03c40ca65ab11b029f0f9193071a04cd51af42551900147eaca4a1130543d3a2c1ad10038b5cf5af810f04818686ce010b0662ac023d9d0901ba9646daad05034540a81800ff0285cb7b6048fd0395df2877c6fc00c74acffd56f80319c74a6770f7018d9ace63e0f603b04b4d809cf50025c0601dc0f300197a90d41cf205174126ce50f0015043723948ed02afade78320e705edf014ea7ae601736e9b0e00df01913b370198de0872815f3374dd01b0931d0a82dc175bf64eb466da0300b357ea8cd801fa037359a0d700a99f194614d502703e5889f8d0079ea4ceaa1ece00657d493b98cb0089e97e36f8c8049a80e52e44c402990081cbb0c308b41dad5438c006edc4cad4e0bc002647ed8090bb0af709cea540b70742e29e4178b60087e40169acb202f0a81eb398ad00fc29a10ff0ab045a1b2b633aaa07beea7c0676a8042414819278a604e36d29870ca204c4711171f0a007cab6704c9c9e09ce437339509b0b3785f25cec9900f6b03973c091067accb805408f01f4b73132388a016405f9bcf08900f23bcb68d087042d07205bc47d021417be44b07b09cf42652cf07909bd26959e787602bd59a588b073038a23111e2c710099c41d874469070cf35902206708d1bcab15de620f64de8b3a1c610011d208f64a6001fa116c3f785802abe8a16c00570041096bee705507b3553419c053007ee09f2d9252037d9ee1effa4e01e554c085d84b130bbd43bdb04105c4558bec003f03f2eeee064a3807df30dbaf40370204068c340035034e853d27c43200c51fdfd5e02f0153f25f96fc2e049c06af82f82b022d7cc5093428012b8178545e260201927a6672240136be6b4d842100c8cb1109401f010ecaa2f0621a0022835744e01900740778c9e414022b03bcddf811010eccec27800f041e2d6683600b01e012a404c60a01ecb7892f4406009b6887b0100300cccccd9ac402033484ef8af401030550062f6a00),
  (1,4,0x6e9ec757d4183046004bb546d820067586e9e017f055f06824da77e091db7a1b9497c04cbb2ded0017701136beaf7497504c8caf17259730b85fdad365f7203a1162619d9700207150b7c416e063ffcfeb1216b0453c0a2c9af6a0115b27ac05f6602ff3a026579630807b47566f161),
  (1,2,0x7608344ccc18d0a913b5a99c98b06c282cb2bbb880526a77bd21386),
  (1,0,0xa3890e1e79d8e)])] []],
  .node 5 [(20,[(1,7,0x29d54a558e16300bbf5d95ab16207a47efb786d600119e1219b3b5c03937d7b61b15a037b3a85ea855901016c8a1a75510190444c7e3d5001ec0ab520154e018d77c314b14b00782f03cdef4a007cc01c7a3d3e01278b70bc3d3902942c39d7eb3803f0983d95f1360524e9368f0b32004983d367412f05f40eded2b52d00d90808de332401e17bcf493921011d5f72d5192003a75fa3f94d1a03d21cd3cadf18002de3303cb11503278e90326d1402f63223a6610f098dade943fd0e03d21cd3c7e90c002db784c1e90b04000004071106002de3303b5105066cb11b6a9b000337d9b06facfd0400000407a6fa0002a943dab8f9007f07769f60f1066aa75872cef003555558ae4cee0053f6847548ea032772287328e8002148732594e50393c5689e6ae405aaaac241bee200d882f0b5a8d6002de3303b68d500bff9065ca0d302511464303ad20057ee0f3638cd0268ba705074cc034c428bbd20c7006ae95f39e0c6023bcb042be8c40213d4d63400c0028f50c1763cbe010150c0cce8bd08eaccd7fa60bb00123df8a0f4ba0014583e2454b80259a1abd858b402630a965e48b201c482843640af02194cb99b98a6027d22da8d20a3056415f6a34ca20051ca0f95809f049a65e907989d01c236a03d2c9c015fb04eb2989a0414c427cba49608f5a6369a84940776a25777d09100f719592f9c8e01489f986b8c8a0251e643c6b888014ccce69ce885026fe1ca5a188203f51a8570888105190772b2007f0121f52c85607b032b566db5f87900419493e34c7802a17b0e362073023fc92fe094720032e8e218687002bd7ed97e786d02a436c2f8e06c0327722875046a002576ead1206900da282380a067037cfc547b406605d418f3b4ec6403277228719c60009e679a7aa85e0531adcb49805b0001d9806198580004b40961205702be39d86d1055009e41bfb5005400c844ebda404f038d74169e384e0264431dbf384b029088361280490756c7198d4246036d33b0711843009f69846e3242009e679a76a240007905571fc03d013b5599d8443c040c435ab66e3a016fc596e446340228674931b833015ae65f464031015cd4dfe82c2e011c279187f82b0327722871c02a02f25a14685e2802ba50b0a7e02400e99b9915801f020f7d761aa01e0343d51c5f301c019253a3eb7c160170da8840401301c908f3cfcc12029e0e685e241002defa821c780c02e5dd9492180a01078bae4940070142f758051801),
  (1,4,0x214f1d55c1d8d04b78cc4fa438c05cd50d5a8c1890674893cf0ad860220ae507d198402286749314183002de3303c4d8102bb354ab1cf7e0139be42b0d17d04ae74512eed78025e1b8b59757400220ef4c4416f01844d9af8296e02cfe559a5816903d21cd3c64366002de3303f0d65),
  (1,0,0x268902db8d90)])] [.node 7 [(140,[(1,6,0x17f8b027ce90d301b31794a53ad00426732947a0cf08a2477c3516cc02612bf72f34c90265af7858e0c40279dc851b24c000572dcd7ed4b8046fafeadfe0b70cc8dfc0047cb4006ed01dc7c0af01a779c0be04ae0d7fb30e0ddeac01ddb84640e0ab00e121b10b40a90c1fd3886802a8060922484c2ca003c9a2d6dee49c008e8e01744a9a0453548e648097023dc52bbbe09300b0987574409000796c70f4b88e09f159ca05188b0100a0c3d47087030e36c24f788207b5738821b07e0a51309235487c080a26eb99c07b08bf8ba2b6b8790658eb235fcc760bdc8b7221f86d00ad495e8c506c062eb59126986a0091616aeca0670a2b8925aad46101af8345f3f85d0e34c104e9b25a0d4f3c93dd645803bd3b8b8200550237680089dc520557fc2498fc5109d256f459d64e00c7612dac564c02662d9014fc400080cfd64af03d08dedb9a5b90370ac215166d46340249063b43b033009222ca2bea3007923af6f7502b0295a25f8b8027057a489e52782501020d873920220224d99b5c90210491a10f11401f01bdbd956e20180611d95527b01603f1dcffb2d013002805b988a00f011b775328180a009e679a7bac0400f33c173fe00103277228735600),
  (1,5,0x8ea641d09013f020398c058c33c00e79fd89cb13902f5db7e7e353801de5a0614c53500d333872f993307bbd32607573210e63b30ff353008c151c3b3472a0c7f6c2c03692904e6603a39972602609484ba012306de54a2f0751d0225688751791b02abfb2799bb14015c753d09a1110019864ef5610f015ec38f541d080da9e1816be90305b7f8049e00ff0072a043235cf6070f166c1a20f40bd0044beed4f10314d3f44e66f0004166ec678ced015527dc3d3ae80e1ac4f99f70e707af6f0b9624e501387e95aec4e403794e59a98ce10b735527579ede05b975df2b7cdc),
  (1,4,0x404cc6a67fb74057939f2e6a171025ba519f2c16f01b28df4742f6e08e873c1c5b56c0230dae44ae16801a1b8f62d016309df32e2ea815f00d8613a2b755d0ad5af99c23156014e52c8d4c15301182ab309d95009fc4da2c3fb4e05df691122154a04c3b6dd46294503573a558c4d41),
  (1,3,0x36d5e8cf8d187090e824bf1498307362807fdaf80069a96e2d8617e065df4cc70397b04f5267ee5eb7a0b54434331f17706ecbca7085d75),
  (1,1,0x148550e62018d0ce216f6375b8c),
  (1,0,0x6592ae81b418f)])] []],
  .node 7 [(28,[(1,7,0x2bf68f9d9f18703927c36c9bb84002de3303c4d81003494ad7ea17d06cc4c64524d7a01648af8bdb57801241905a7816f0113c8e554976e0783c00210bd6900906a1741f16809749670aa1f6602f8e46431a965000cb9866a316308e70dec9133600058bf14c0c15f03d21cd3c8335c03f4eb3cfc695a002de3303bfd59022737aed84156040f6f80427551039c8a83e8d94b00663e664ca94a021117f7909f480434205a98a1470409ee40761b4205903e39efdf3e02aebbc186c136041074ffafb9330169ccaefdb33200c039b15b212f03b34b12b3612c02d609e6cb412700c215fe3307240105eda4f5e12300a0ca8128eb200663112ae9951e082072b27d1f180043eec81ec51503278e90326d14072137432bf50e03d21cd3c7e90c002db784c1e90b043ac0733bb106026fde925535000400000407a6fa00e7998b1e10f704000004057aee03d21cd3ca46e803b4e8d02270e405f05227b4cae2042e36151d64e100f4779eb330d901c29bd076bcd800f9a2e77a50d500bff9065ca0d3037d4d97a802d20212704aafe0cf00ae28598a48cd00dd4487e956ca05e6c03162f0c60533a8b9e180c10280558c5890c005eddbd909d4be002abe4e560cba0376e6c34d08b503bb3f485fc0b1042f10d38e3aac00ca33260480ab0479d2cd64e4a6023b5de35fa0a504d79d873b50a3074555a32ff4a201b0b09234089d0526ccb1af709c0515365a07d0960ab13821e2e8940024cff4b7409301eddc5c49788d03fae36b8bf88800942a90c43087001989120be085002dd69589f484050305ecc5c8820138dab188007f059c163886e87e056d5ec94f9c780395829bd4a07002ffe6349a006f04138730d7746a03986b1688a86903043fa9b818660400000405f46403d21cd3c97860003578f5bc305b01a5a10e15a05703831de303a84e000eec0cf31c4c00b78cc0f0a04b016aadd43994480400000406aa4603bc6469be804303645abc61c84201e2ab12b1543d07d35029c46c3c0400000406643a038e958118203900a5d4a53d4c3400b78cc0f090330000000001883003795f4fab582e03c62ddcca282d0150f22f73b02b0616ab60736c2a029fe85eb77c28002de3303cc0250364fb5c003a2400a6e6bc44801f040e00d283161e0444ca93033a1c03d21cd3c81c1600ed064d64c4150273b39f256c1203876fb9b860100000000001a40d04fa2af798140c031180c947f80a00bac5798240070000000000d206),
  (1,1,0x289446245d58c06d733d5fea989),
  (1,0,0x400000407ff90)])] []],
  .node 3 [(6,[(1,4,0x27a5046e29b22004b412cbca9160558f7093e9afc024b6000aef4f6039b220146e6dc0126df301ea4da029e2188c588d0016b6b8cbe94ce0021ae091080c802f5122411c0ba02c900da26588e00000000014450000000000114440175b0a0afb826004b412cbc841a0400000406d200),
  (1,3,0x244ea80a6ef6e031fa3535bef6a01d3d61ac5cf5e067c1c16440d5402853072f92142007241661c792e024f96e55c732a0076715924e928),
  (1,2,0x4e561f5e74f8602c09201598d82030cb7084a9b7806139cbcef5370)])] [.node 5 [(30,[(1,6,0x1dbc02321e2c40112253f647ec2026fa766417cc00416d5385216be002028146c04ba038e3af9a1c2b60228b8c00000b405d17945a3d2b2035467819fa4ac01b14f5c0992aa004877a65788a80395231f47e4a600b83c35f0c6a4058898af3f3ca202e9c210f9689c02f1f70504a4980414c956ecec9603833dcb10b49400f23c2c9d488a030a7e02bc568801b7235ae39a8602cdb61b30c48202b1b2b44e8a7e02d8501714227c0165a1cd4a4074038a6565af2072016f3ea624f87009fb3ed14b4e6e03154b14678c6c0351f361c4606a0452909998586600634f2103d26404f38aca37ea6203b54e9604306006efdeb30dec5e00d9682d4d545804a9900b8912560003f5e2d5c452020d5e9b81544e0103bbc1df084a011b86a570ae48070bf933a4284602b847857a524406799aa7333c42000c5d212ce43c06881bcac5543a03ca920f79123601b51cbd1bf234018ab81025142e01ec514dfdfc2c03caf727b19c2a062ea99a2ee42802ba50b0aa30240021c7cc2b4c20041213e167141e0326f34f16f41c00498110bcae1801c036d427581601c8df96cbc21202a91d9973b21000498110bae20e030cddb256940c0266cdd528b40a00000000007802),
  (1,5,0x40fa8ffe06b5a04052c32273352023d63ad6c6350051972e2c99f4a0466e29b25b34601380637d545400218f132712b3e01c9bd2bf19b360524e9368f0b32026f5792cc632e047cd5d464ef24060f8d43b4ff2004ea40b487331a08a12ef64d6d180721364612771406688b888fd30e056ff7dad38d0c0c1c708105f90a03432e6a9231060c9c6772d93f000265d5634916fe00e0f5bce9aefc085431444be4f003555558ae4cee02a5aca099f2ec021de7102708ea03b4e8d02270e4009496195a0ce204f3460f89e6de00e9342b0534d602cb64b6f0ead2017f475390f4c6),
  (1,3,0x1e74c0acdbb7407637dc3dc6f6a02e044fb023168036e2c065ef166039ced129e3b620509968de81d6000c10fe293ef5e07d4bf8d2e6f5c),
  (1,2,0x214eec419b97e043b2278df117c08c0a638be917a05ed3c12e1ad78),
  (1,1,0x6af1aa638b38c02e9e261e72d86),
  (1,0,0x59b14536ee190)])] [.node 7 [(210,[(1,6,0x1099264cd97f0e0ce70ee1a829081188a3f29738fe06815da748f8f41142d81a8a1af20e7b85b7c4b6e80476ff3dc40ee401b6df26650ae00c3472ad26f6de1cc20e4d369eda0c30608395a4d400a0d4155de4d2029e2188c588d00a4449379e74ce0c84485308a8cc0e92fbfd55a0ca01ba52b03302c8077b9ede2f8cc60339d4461f80c00c9d571799c0bc053902770d86b800828b118d18b403c2f80c46fab005c70fcb7f6aae01e654943efcaa03af7afbc402a80e00f4a8cffca404482fefff1ca005826a4c12529e03ac4d61105a9c02a7d83d56949a003498f833969402ab29e052389204e3ad3c56dc900342e147d3987e0444c4611d107c05173d19fa387a159014aaf39676063f3f29f8ea6c0b1cbf68c7ee62018a2952da22600847b2b744445211ed98a242ba4e01aa84b5ba7c4c0a083c56a4b64a02f964f7a19c40001c5964ec8a38092166a26ab63408c94f4e31aa3008d6c802bd5a2e049e66dfc8122c07bb260696302a0690fab108ba2605f03cd872222402cdea749e0a22011f239fc3262005d0ac21ea541e0635339720b81a0389755b736c120130bf9041f810001fe8eea514060261c06244bc04019f2a26dfec020372918aa3ba00),
  (1,5,0x117f1171290b8001cf92cfb8737e0020d2c96a7f700a5081c89cd16e0ce1ea6841f16c0e41dfff95276a09dc40c9db0f680099ea3d7865600e031806ecd5580088baca8309560d3dd109b7cf52019ffa1ee2675004a1c358da234e0a2386a87e774c05cb084bfc034a09221295b9f7480f4a84cf868b440497546829c3420426cb54ea013e04278b92fa173a01bf262c22853802fdc062987936027f739ec4633407808466016530051642a1d0432e14bd738b273d2a04f3444028ed2605ea787ae36d20006ed127bb651e0918c3ed98591c04aa048bbe7916040485ffa5eb10),
  (1,2,0x131756b514278c147e162a163388014be08292f18600f75c30f8b982),
  (1,0,0x6bf6f171df78e)])] []],
  .node 7 [(42,[(1,6,0x359d59895d6fa07ff7b2c0c56ee03e89f766d42ec005544c08920e4025691c65b42e207e3b74f35fadc00ce302433e8d4023aa54b1d4ed204d79f15cd40c402648cbc5608c00397294fb108be031917c0aba8bc01302015259eb60231e23f7e44b401957c01147cb2052663acbf26ac04849a5f919e9c012183f24b829804d058236ba89605b3b7d3e78a9401fad1cf28b88e038cea8642568c0188aa1a7a068809f1698b710a84056b395b5dc08208e212a4b15e8007695d205b5a7e0620d95de3b2780590ac45270074099e16b1f7a470002572cdf6e86e020e5f73a5b86a055f976b4ca2660400000405f46401bab5f149d26004f89abec3765c06641b0764a25a0445740af334580340bbe152865206352ee0e4ac50015f2dbf100e4e01679c55d3ec4c096d14f0daf8480400000406aa460532cfe80cb2440428ccab36624202f312ba45b43c0660b5db85403a01031fca37c8340089b451dd2c32018f830e71fa3002633a07ea0e2e02fb38aaeaf02a02cdcb8ef4c8280364fb5bfec8240270abc91e101e04000004081c1c040000040620160305375da8061402a196cf63361203b552e9f49e1003b7885dae100c036f407553d00a004b412cbd4a08),
  (1,5,0x2baf567cbdb7a042fd7c0ea31780075f370aa7f6e08fd89508641680eb6cd76cdc566048911dfde3d6404378db95aad6000fbf00aef5d5c07f30a332c895a042ff71ce8335603c6d9199d794c015eb398c9274a03302cfd2c7148022c20061f8d4201ddcf4ff1ad4006f4e38450db3c00e2a160a22f38041481a4170f36043c121c396b3405efaeca14392c00ae517985ef28047eefb3e1c92402fbb8f9d94320134878fe73171800703ba9fdd716031efd34535b1405fd5483dedb0e0bb55e713e190c07c074a252d3060c9a9309357904033d8bff401d0205f1b3d1bbb300),
  (1,1,0x240fefbfafd84000046eea5c582),
  (1,0,0x6489580741190)])] []],
  .node 5 [(10,[(1,4,0x341ccdd7cdb44033ca02028e94202692c0d42fd3c01f12a9e79033004afb301bb3b2a0224e4ff8a572603c189face7512025e5d67b0b708039b220146e6dc01e0fac4e0cad0034a1d3ee95cba0083e729f8e09a0229a4a74e089002010df1921c8e00aaaaab56bc0403555558b04400),
  (1,2,0x441b2f5c9457a019ebca5151b6e0236a4dffb1968012707ebb7f754),
  (1,1,0x301dac7d56b8a0155c423ec2984)])] [.node 7 [(70,[(1,6,0xc1ba0bf9ad2405d42f2c84991e025dd18e78771a0f073a38cc93180e2986d9c41b140847bb014a691209ac990ff5b10e079d0fc068670c03379841341f0603688ff820f7020a71b0751bf100048594d82c92fc0e1cb3a60d0afa03d409218a16f60b6fed20b82aee1125390abee0ea0be0ea96c504e207f08b6d99ead80b11c7794274d6011c2489ed80d207b270affd36c40373e0d3387cbe0540eec67e36b80bb1c62e76aeb20246c3478722ac004877a65636a80500460738faa606b86ed10cf6a203f81fbcd7949601eac25d7a6a9401dd363f95a08a031c91035aee88083d265b22388402bb012c89468200c09c0a82ac780603ddaf96dc7203c365cc12987000a97e39593c6c0294637263e66a03daedb9da94660773816649506400627c05da2a60063a6438030c5e00921440b7b6540003f5e2d5c452037464b3116e4c011390199a60480331133ead6c4602b68be789504206aa630273f83c04a1dcc60eb43a0247352d187a34052535cec0682801bdea12ae302402516a1628682200a3a41315341e063c08073c981c00323b50e7281804996710141a1600627e2f8d68120295ec2ecca21004fe1c640b7a0c02b1f58026b00a00298a9b65bc06),
  (1,4,0x9baeab7ccff8a03af646740fd8604df75c549e18403f534d595617800fc3f3f8df76c0b81858924836607e4f8b988f75c136577a60b9f5a1091b6c2a43f5400139b6baead5007537615870548003e8d86b1113e0005957cd9fd3c0531f69fff6b38028ac2adf5b3320dae2fa642392c),
  (1,0,0x268902db8d90)])] []],
  .node 7 [(14,[(1,4,0x14faafa13092003bf088dd5bd1e01b968371bb91a01b8b229e6f0fc0146a7d5059af60bb39a1b0cf0f00a7b407e8cdede02ebf9911d36dc01e0fac4e0cad00111649caf94ca00fdbc62153ac60064348b0ae2ba02250cb15fc88e005fb4ff6d988a0650c60bfafe760400000406c800),
  (1,3,0xa9aee758857e0156a3cdb237780262e7f1b89d740c68ad77a2157202f5c60d960b680b12470303d154001c8ed2c1174207f70a4fe7212a),
  (1,0,0x66564281c578c)])] []],
  .node 3 [(3,[(1,4,0x1960396533d4c0189292f8f1346000b1f62c5f940002def79ef993e0234a3696a9b3403407b8df445240326ff58e7752003b4e165b475180003350a06f6de004542c21d4ab60114541cbf8a80002de40c868e7a008b122e3cbe780126df301ea448004b412cbcba0800000000000602),
  (1,2,0xaad155669d780400f24b026f6800bb1f13edff60022132fcb1d55c),
  (1,1,0x1bcc6ff2d0b9003d6775123d77c)])] [.node 5 [(15,[(1,6,0x3878304f3598400866cfb1dab7e00d20627728d7404aca6ee7a9770053083d648f96e015c5b278af56c0106b4ed5bbd66006f32eee52158001c7853807f54007b6a64f10d500339eac1f10b4c00b76fad2fc94200754053c4b7400292223051213e02c36f7a325d3c03344a44c95d380129766843e136013f99c72ab934005d66746a3d2e00b186b301592806a0ac5138511c004b412cbca9160100041266331202d52ea774cf0e00a9ab7cb05d0a017197d0e9b306002bc0249f50fe034693d43ec6fa0021a6e2d9b6f003280982e3aae8035f18f60b76e2003cb52ada18e0007ecb62a4d0dc067cbd05a92cd4001c765d6866cc00b1cb8dfeeac4002de92b712e8202ec3372cb00800064ab27bb3a7e04008be684327c03757e58c2847803c163ae88f474000361f6ee8e6a0042dfd44b4864013eaae4cfa6620400b44eaf8e6001b79045527c50012fc52f2ba04e009d1cef7f404a026e398c9e844800000000011444008fe0ec0a164202a33a822f64400338a7047e403c00075e2f85d026000c23acdae22000000000007c1e002e62099a8c1c016ab07a3a3e1a002e0c8d40ca12003f36f31086100037d39a74d608009d1cef7d100400000000001400),
  (1,1,0x36dc16b6b258a019a9f31823f88)])] [.node 7 [(105,[(1,6,0x62a8258902ef601278fe3f7eef4055ba967a86cee03bf17778118ec0e320d4ed26eea0188324b6296e6031f85e8fe8ee005bd66e846b8dc01a3a9302c7cda04897bfd1100d802a16e593bc2d6017a5737f086ce02b08aca4076c40435fd123eb4c2077ddb1fcaa4ba05f49353ddd2b801a5b934632cb60203b3fc6d30b405055b205426b203e748219f42b0001eec2524baaa00a3225feb3aa6001543e0b868a4038fcd22248aa204a2899d23d8a000cce1e2746a9c0400fb97ee7a9401dafa3062dc9000d1dfa1ce608e085108b6c4728400962a3c2f7c8200cded7e9fec800205458f29ae7e010b67e9e2b67a08e767cde4b67801fc8ce46afe74019bbab627a070075c458115786e03eef99f48d26602f419bb4d446403e087b3a7485e039c0d2280d45c024313b0e8f858001c6407de18560e78949b98b05400b771cf844c520230fcb1709650039261c0efd84601e6eab4829244000d86cedf7842009c04cbe8fa40028c9d088e823e03b8f00d29b632001d3c31f6f22800c105b8d9521e0039b2069c4e18024f8b8b08181601d3a5dff15c14032d53fc71ce1203762184fe3c0e001d3c31f0660c047be75419ca0a00a279dd6e940600488274958802),
  (1,5,0xb046ac2bc7d7c076e8c384c017a05d7d05188b9780d359424721b7602661ebe5abd7414766653be1d7208603713344d6400c6105af4355e06377e6375f15c021ca41fec115a0b8d0ccdee2b56052e421c1d6f54098479c012634e087612d36b6d40067b303d992d3a0fdeb61757bb2c087a9f7a8a192802d3a2a6c0cb26035987781c4b240c5de2a5773122035002796dc51a0e2524d39d791814921b40f0c51404343765707512096d8981647510039d0fbc63990c0035b94809070801f5b503266d0405aa788b7aa10203130504d7c9000060f3a25b7cfc06b4e3dadaf8fa),
  (1,2,0x1bcc6ff2d0b900cfb41d174218a049cd39246a78201514418608d80)])] []],
  .node 7 [(21,[(1,6,0x251775073277e00d20627728d74026825fabdd36a0016e9c09f7360004366d6ed535e00e858a288dd540c22a931d0f952019e368db92f5002a14c6b3e294a05ac897bb999460107122c22cb4203f3901658213e001da31532a73c024a444c11a93801ab9b7616613204c0e20b20912e00eea879897d2a038782a0ab3b2203aa316401af1e004b412cbca91604d44b3294f10e0164ccce130b0a00198783756100020ad3116f36fa00b771cf844cf803fcffb730f0f200b149268cc6e8010704d93fdae601257558cb7ee404db0f1ac3c2de04465d1fd698da01bcf89f4b64d201e3b7016ae0ca0042ad67a242c805aaa0cb3a02c6002df1674034c4002de61668bcc0015dadadd310b2003640dced04aa037828504bd29e0089b451de5e9804ada43ad66e92002dd74c6d568c0225c0d0496688027db2efc2127a031fba28c0c27600bb21b18c066c00816175aa3c6a025e232262b262002de8f54a4c600011fe01bc74560320034a06ce4e0115ebf140ce4401b1dede55ca3e00ceac0c3f183c0125ba8e40b03a0000000001c83800000000006a3400024d58e5ae2a0401407c349a260069eba1b0be20013c8929a88e1a0164ccce14f60600000000001200),
  (1,2,0x4fb46926f1f8e0428d3ca805f8c00d7f10f530588015a3f72d17784)])] []],
  .node 5 [(5,[(1,4,0x32d80326416fc03343210a98cf60400df4e9bfaea03c2b1d22776de0010b13a4f8cd6002def5fd130c000a16052b5e6be007088b44be4ba000b60a7d742b8000e5722b4d6b201accb889ec89a005eeda112009000a7b114e0586600000000018640001c765d64c4360000000000a428),
  (1,3,0x61f20880a14e04009e81b60f4a01e00a614a473e01728e3b46eb3800be621388831804023911bf1d14016ff7d6cebf0c013fd8d4a06700),
  (1,2,0x1492522e07d8603fb395ac09f7a0136a81de1456c019db222862f62),
  (1,0,0x35a908825158c)])] [.node 7 [(35,[(1,5,0x6942034c59ce801257558cb7ee400089bee3172e2011b9252a342de01a6c1165e86cc02c77ade5c02ca030217d65f88c600a42ef101d4c00001941263b4be034734d095f2ae0263fbf6548cac00f84b36a9fe9a01dde5db8d528803a8a5a2ce1072012362b8c1466a03b4ca6f9e1660001d3c31f3cc5e001d3c31f38c5a006930da612a5403ac5b2442de4e050a82899c5c480024421a03724602d5766c069442026fb6183a083a00cdea38042e36040098f560e2300317b612f7942e0290bd1eebe02a025ab5d6b03424001d3c31f1b022002421a00eb610001d3c31f36800),
  (1,4,0x143f598cfff5004260635da374a0195fc41fc2544049393a6841142003e3295c92d3e000ec61492e13c0667975b596136055f3cfc7525300911583a0ed52a03842e7be8351e008cff11b0d512026264a5f3f30e074242ee928508017197d0e9b3060274840aa7a8f402db86d46e2af0),
  (1,3,0x26ec75516917e02ad4d7384dd78029d4452e7057200460484cd216e03863024d7fb6800c824fa5d4d660863e96c976b6205745dffdb4760),
  (1,2,0xce43425b4b8c00521748d99d8a022d439221e38401efe9d4b9c980)])] []],
  .node 7 [(7,[(1,4,0x112775403e6f600d8e35ea98aee00ce24bea1d4e200aecc7beee6dc00cb5ed42c84d802bec9120f32ba00a3225feb3aa601b3afcb9b7ea20400e8d360d6a00400fb97ee7a9400d1dfa1ce608e0269f0b6e4e87e00349b66259258000000000062300000000000562a00000000008810),
  (1,3,0x3e8ff2fe71660376deaaa5ff5a0556d3e021274803c5ac04d7c52c00190bea280724035ff72524ef18022d17e594db0c0186b1cf9d06fc),
  (1,1,0x3ef367d5ed7802dd05bb40236e),
  (1,0,0x51bc57de4eb86)])] []]

-- A lifted proof is checked as a data definition. This keeps successive
-- large kernel computations from piling up in the elaboration queue.
set_option maxHeartbeats 0 in
private def lx : PLift (light pos) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def ly : PLift (light neg) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def ox : PLift (atBank pos off = 0) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def oy : PLift (atBank neg off = 0) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def match1 : PLift (matchesAt table pos neg 1) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def match2 : PLift (matchesAt table pos neg 2) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def match3 : PLift (matchesAt table pos neg 3) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def match4 : PLift (matchesAt table pos neg 4) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def match5 : PLift (matchesAt table pos neg 5) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def match6 : PLift (matchesAt table pos neg 6) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def match7 : PLift (matchesAt table pos neg 7) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def match10 : PLift (matchesAt table pos neg 10) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def match12 : PLift (matchesAt table pos neg 12) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def match14 : PLift (matchesAt table pos neg 14) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def match15 : PLift (matchesAt table pos neg 15) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def match20 : PLift (matchesAt table pos neg 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def match21 : PLift (matchesAt table pos neg 21) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def match28 : PLift (matchesAt table pos neg 28) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def match30 : PLift (matchesAt table pos neg 30) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def match35 : PLift (matchesAt table pos neg 35) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def match42 : PLift (matchesAt table pos neg 42) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def match60 : PLift (matchesAt table pos neg 60) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def match70 : PLift (matchesAt table pos neg 70) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def match84 : PLift (matchesAt table pos neg 84) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def match105 : PLift (matchesAt table pos neg 105) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def match140 : PLift (matchesAt table pos neg 140) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def match210 : PLift (matchesAt table pos neg 210) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def match420 : PLift (matchesAt table pos neg 420) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem cert : Certificate table pos neg := by
  refine ⟨lx.down,ly.down,ox.down,oy.down,?_⟩
  intro d hd
  have h : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 10 ∨ d = 12 ∨ d = 14 ∨ d = 15 ∨ d = 20 ∨ d = 21 ∨ d = 28 ∨ d = 30 ∨ d = 35 ∨ d = 42 ∨ d = 60 ∨ d = 70 ∨ d = 84 ∨ d = 105 ∨ d = 140 ∨ d = 210 ∨ d = 420 := by
    have ht := Nat.le_of_dvd (by decide : 0 < 420) hd
    have H : ∀ i : Fin 421, i.val ∣ 420 → i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 10 ∨ i.val = 12 ∨ i.val = 14 ∨ i.val = 15 ∨ i.val = 20 ∨ i.val = 21 ∨ i.val = 28 ∨ i.val = 30 ∨ i.val = 35 ∨ i.val = 42 ∨ i.val = 60 ∨ i.val = 70 ∨ i.val = 84 ∨ i.val = 105 ∨ i.val = 140 ∨ i.val = 210 ∨ i.val = 420 := by decide +kernel
    exact H ⟨d,by omega⟩ hd
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact match1.down
  · exact match2.down
  · exact match3.down
  · exact match4.down
  · exact match5.down
  · exact match6.down
  · exact match7.down
  · exact match10.down
  · exact match12.down
  · exact match14.down
  · exact match15.down
  · exact match20.down
  · exact match21.down
  · exact match28.down
  · exact match30.down
  · exact match35.down
  · exact match42.down
  · exact match60.down
  · exact match70.down
  · exact match84.down
  · exact match105.down
  · exact match140.down
  · exact match210.down
  · exact match420.down
set_option maxHeartbeats 0 in
private def ltx : PLift (light (flatTree posT)) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def lty : PLift (light (flatTree negT)) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def vx : PLift (treeOK 1 posT = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def vy : PLift (treeOK 1 negT = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def eq1z1 : PLift (same1 pos neg (flatTree posT) (flatTree negT) 1) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def eq1z2 : PLift (same1 pos neg (flatTree posT) (flatTree negT) 2) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def eq1z3 : PLift (same1 pos neg (flatTree posT) (flatTree negT) 3) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def eq1z4 : PLift (same1 pos neg (flatTree posT) (flatTree negT) 4) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def eq1z5 : PLift (same1 pos neg (flatTree posT) (flatTree negT) 5) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def eq1z6 : PLift (same1 pos neg (flatTree posT) (flatTree negT) 6) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def eq1z7 : PLift (same1 pos neg (flatTree posT) (flatTree negT) 7) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def eq1z10 : PLift (same1 pos neg (flatTree posT) (flatTree negT) 10) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def eq1z12 : PLift (same1 pos neg (flatTree posT) (flatTree negT) 12) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def eq1z14 : PLift (same1 pos neg (flatTree posT) (flatTree negT) 14) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def eq1z15 : PLift (same1 pos neg (flatTree posT) (flatTree negT) 15) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def eq1z20 : PLift (same1 pos neg (flatTree posT) (flatTree negT) 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def eq1z21 : PLift (same1 pos neg (flatTree posT) (flatTree negT) 21) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def eq1z28 : PLift (same1 pos neg (flatTree posT) (flatTree negT) 28) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def eq1z30 : PLift (same1 pos neg (flatTree posT) (flatTree negT) 30) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def eq1z35 : PLift (same1 pos neg (flatTree posT) (flatTree negT) 35) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def eq1z42 : PLift (same1 pos neg (flatTree posT) (flatTree negT) 42) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def eq1z60 : PLift (same1 pos neg (flatTree posT) (flatTree negT) 60) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def eq1z70 : PLift (same1 pos neg (flatTree posT) (flatTree negT) 70) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def eq1z84 : PLift (same1 pos neg (flatTree posT) (flatTree negT) 84) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def eq1z105 : PLift (same1 pos neg (flatTree posT) (flatTree negT) 105) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def eq1z140 : PLift (same1 pos neg (flatTree posT) (flatTree negT) 140) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def eq1z210 : PLift (same1 pos neg (flatTree posT) (flatTree negT) 210) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def eq1z420 : PLift (same1 pos neg (flatTree posT) (flatTree negT) 420) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem law1 : law (flatTree posT) (flatTree negT) (pot table 1) 1 := by
  refine inc1 table cert ltx.down lty.down (fun d hd => ?_)
  have h : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 10 ∨ d = 12 ∨ d = 14 ∨ d = 15 ∨ d = 20 ∨ d = 21 ∨ d = 28 ∨ d = 30 ∨ d = 35 ∨ d = 42 ∨ d = 60 ∨ d = 70 ∨ d = 84 ∨ d = 105 ∨ d = 140 ∨ d = 210 ∨ d = 420 := by
    have ht := Nat.le_of_dvd (by decide : 0 < 420) hd
    have H : ∀ i : Fin 421, i.val ∣ 420 → i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 10 ∨ i.val = 12 ∨ i.val = 14 ∨ i.val = 15 ∨ i.val = 20 ∨ i.val = 21 ∨ i.val = 28 ∨ i.val = 30 ∨ i.val = 35 ∨ i.val = 42 ∨ i.val = 60 ∨ i.val = 70 ∨ i.val = 84 ∨ i.val = 105 ∨ i.val = 140 ∨ i.val = 210 ∨ i.val = 420 := by decide +kernel
    exact H ⟨d,by omega⟩ hd
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact eq1z1.down
  · exact eq1z2.down
  · exact eq1z3.down
  · exact eq1z4.down
  · exact eq1z5.down
  · exact eq1z6.down
  · exact eq1z7.down
  · exact eq1z10.down
  · exact eq1z12.down
  · exact eq1z14.down
  · exact eq1z15.down
  · exact eq1z20.down
  · exact eq1z21.down
  · exact eq1z28.down
  · exact eq1z30.down
  · exact eq1z35.down
  · exact eq1z42.down
  · exact eq1z60.down
  · exact eq1z70.down
  · exact eq1z84.down
  · exact eq1z105.down
  · exact eq1z140.down
  · exact eq1z210.down
  · exact eq1z420.down

private lemma fast_keep {l n a b : ℕ} (ok : fastBand posT negT l n a b = true) :
    band (pot table 1) 1 l a → band (pot table 1) 1 (l+n) b := by
  obtain ⟨h,h₁,h₂,h₃,h₄,h₅,h₆⟩ := fast_eq (x := posT) (y := negT) ltx.down lty.down vx.down vy.down ok
  exact band_step ltx.down lty.down law1 h₁ h₂ h₃ h₄ h₅ h₆ h

private lemma fast_cover {l n u a b r : ℕ} (ok : fastScan posT negT n l u = (a,b,true))
    (e : 420 ∣ l ∧ 420 ∣ n ∧ 0 < n ∧ n ≤ 65536 ∧ a = r+b) :
    checked (pot table 1) 1 l u → checked (pot table 1) 1 (l+n) r := by
  obtain ⟨hl,hh,hp,hn,hr⟩ := e
  rw [fast_scan_eq ltx.down lty.down vx.down vy.down hl hh] at ok
  exact scan_step ltx.down lty.down law1 hl hh hp hn hr ok

set_option maxHeartbeats 0 in
private def e420a0 : PLift (total (err table 420) 401 = 15499362580078) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem e420 : budget table 420 = 15499362580078 :=
  e420a0.down
set_option maxHeartbeats 0 in
private def l420a0 : PLift (total ((fun q => mu table 420 q * logLo q)) 400 = 44568993963188513164394636118) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem l420 : lower table 420 = 44568993963188513164394636118 :=
  l420a0.down

set_option maxHeartbeats 0 in
private def s420z0 : PLift (scan pos neg 420 420 0 0 = (604046591064923772,599005704562876608,true)) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem all420 : ∀ j, 2 ≤ j → (goalAt 420 j:ℝ) ≤ pot table 420 j := by
  have a0 := initial table 420
  have a1 : checked (pot table 420) 420 420 5040886502047164 := cover table cert s420z0.down (by decide) a0
  have b0 := to_band (b := 0) a1 (by decide)
  exact establish table (h := 420) (by decide) (by decide) l420 e420 (by decide) b0.1

set_option maxHeartbeats 0 in
private def e1a0 : PLift (total (err table 1) 39 = 45233391515303628) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def e1a39 : PLift (total (fun i => err table 1 (39+i)) 39 = 41206434700513032) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def e1a78 : PLift (total (fun i => err table 1 (78+i)) 39 = 58796872896222696) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def e1a117 : PLift (total (fun i => err table 1 (117+i)) 39 = 59963924988553360) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def e1a156 : PLift (total (fun i => err table 1 (156+i)) 39 = 77079223766683638) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def e1a195 : PLift (total (fun i => err table 1 (195+i)) 39 = 195271523231011588) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def e1a234 : PLift (total (fun i => err table 1 (234+i)) 39 = 196954286304342956) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def e1a273 : PLift (total (fun i => err table 1 (273+i)) 39 = 179145906802512310) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def e1a312 : PLift (total (fun i => err table 1 (312+i)) 39 = 198403912476693888) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def e1a351 : PLift (total (fun i => err table 1 (351+i)) 39 = 215736200391171792) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def e1a390 : PLift (total (fun i => err table 1 (390+i)) 11 = 90522463541251104) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem e1 : budget table 1 = 1358314140614259992 :=
  (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine e1a0.down e1a39.down) e1a78.down) e1a117.down) e1a156.down) e1a195.down) e1a234.down) e1a273.down) e1a312.down) e1a351.down) e1a390.down)
set_option maxHeartbeats 0 in
private def l1a0 : PLift (total ((fun q => mu table 1 q * logLo q)) 180 = 16587547939604022428624675974964) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def l1a180 : PLift (total (fun i => (fun q => mu table 1 q * logLo q) (180+i)) 180 = 48482910397234412165100242198) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def l1a360 : PLift (total (fun i => (fun q => mu table 1 q * logLo q) (360+i)) 40 = 7705535239659646190673403600) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem l1 : lower table 1 = 16643736385240916486980449620762 :=
  (combine (combine l1a0.down l1a180.down) l1a360.down)
set_option maxHeartbeats 0 in
private def u1a0 : PLift (total ((fun q => mu table 1 q * (logLo q + 21))) 180 = 16587547939604058457007499371690) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def u1a180 : PLift (total (fun i => (fun q => mu table 1 q * (logLo q + 21)) (180+i)) 180 = 48482910397241664866384472068) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def u1a360 : PLift (total (fun i => (fun q => mu table 1 q * (logLo q + 21)) (360+i)) 40 = 7705535239661359012921446520) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem u1 : upper table 1 = 16643736385240961480886805290278 :=
  (combine (combine u1a0.down u1a180.down) u1a360.down)

set_option maxHeartbeats 0 in
private def s1z0 : PLift (fastScan posT negT 13440 0 0 = (78575720882929785,74070349287689800,true)) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def s1z1 : PLift (fastScan posT negT 13440 13440 4505371595239985 = (13202596167533063,8697946722399898,true)) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def s1z2 : PLift (fastScan posT negT 13440 26880 4504649445133165 = (9615388259317809,5110994030080378,true)) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def s1z3 : PLift (fastScan posT negT 13440 40320 4504394229237431 = (8135110485735832,3630109303743555,true)) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def s1z4 : PLift (fastScan posT negT 13440 53760 4505001181992277 = (7322750002312697,2816897687624446,true)) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def s1z5 : PLift (fastScan posT negT 13440 67200 4505852314688251 = (6805351653503374,2300568362445351,true)) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def s1z6 : PLift (fastScan posT negT 13440 80640 4504783291058023 = (6448875806554622,1945231476624249,true)) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def s1z7 : PLift (fastScan posT negT 13440 94080 4503644329930373 = (6190909257180903,1686072813852435,true)) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def s1z8 : PLift (fastScan posT negT 13440 107520 4504836443328468 = (5994232876274369,1487170104846675,true)) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def s1z9 : PLift (fastScan posT negT 13440 120960 4507062771427694 = (5834974994244282,1330724973527466,true)) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def s1z10 : PLift (fastScan posT negT 13440 134400 4504250020716816 = (5707086325739346,1202428002695358,true)) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def s1z11 : PLift (fastScan posT negT 13440 147840 4504658323043988 = (5606345293863401,1101242065807085,true)) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def s1z12 : PLift (fastScan posT negT 13440 161280 4505103228056316 = (5516183632954795,1011082363511578,true)) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def s1z13 : PLift (fastScan posT negT 13440 174720 4505101269443217 = (5438813177335271,933664503568745,true)) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def s1z14 : PLift (fastScan posT negT 13440 188160 4505148673766526 = (5377626341344484,872173459989455,true)) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def s1z15 : PLift (fastScan posT negT 13440 201600 4505452881355029 = (5318339013628799,812949740220698,true)) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def s1z16 : PLift (fastScan posT negT 13440 215040 4505389273408101 = (5271186529168243,765971841264438,true)) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def s1z17 : PLift (fastScan posT negT 13440 228480 4505214687903805 = (5227236897428459,722432867619976,true)) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def s1z18 : PLift (fastScan posT negT 13440 241920 4504804029808483 = (5187110372144961,682340022576264,true)) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def s1z19 : PLift (fastScan posT negT 13440 255360 4504770349568697 = (5152030950430482,646829394166004,true)) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def s1z20 : PLift (fastScan posT negT 13440 268800 4505201556264478 = (5121373817711160,616018515886097,true)) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def s1z21 : PLift (fastScan posT negT 13440 282240 4505355301825063 = (5092838155133159,587736853683973,true)) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def s1z22 : PLift (fastScan posT negT 13440 295680 4505101301449186 = (5066725076634189,561072134381205,true)) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def s1z23 : PLift (fastScan posT negT 13440 309120 4505652942252984 = (5042943758893361,537881205964612,true)) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def s1z24 : PLift (fastScan posT negT 11760 322560 4505062552928749 = (4957549388478766,452813606428054,true)) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z0 : PLift (fastBand posT negT 334320 42000 92635678193443 155229077996794 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z1 : PLift (fastBand posT negT 376320 42000 155229077996794 103784773862502 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z2 : PLift (fastBand posT negT 418320 42000 103784773862502 206043035219548 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z3 : PLift (fastBand posT negT 460320 42000 206043035219548 136150109103424 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z4 : PLift (fastBand posT negT 502320 42000 136150109103424 172125486345000 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z5 : PLift (fastBand posT negT 544320 42000 172125486345000 119811266820002 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z6 : PLift (fastBand posT negT 586320 42000 119811266820002 73995980108408 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z7 : PLift (fastBand posT negT 628320 42000 73995980108408 190683558809338 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z8 : PLift (fastBand posT negT 670320 42000 190683558809338 163321772176107 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z9 : PLift (fastBand posT negT 712320 42000 163321772176107 119990170375330 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z10 : PLift (fastBand posT negT 754320 42000 119990170375330 158723807820829 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z11 : PLift (fastBand posT negT 796320 42000 158723807820829 83504731152815 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z12 : PLift (fastBand posT negT 838320 42000 83504731152815 153157024685208 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z13 : PLift (fastBand posT negT 880320 42000 153157024685208 60529880629783 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z14 : PLift (fastBand posT negT 922320 42000 60529880629783 178312057024993 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z15 : PLift (fastBand posT negT 964320 42000 178312057024993 145579527798958 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z16 : PLift (fastBand posT negT 1006320 42000 145579527798958 167761029007793 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z17 : PLift (fastBand posT negT 1048320 42000 167761029007793 88394934483773 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z18 : PLift (fastBand posT negT 1090320 42000 88394934483773 148508571971767 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z19 : PLift (fastBand posT negT 1132320 42000 148508571971767 138531086042034 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z20 : PLift (fastBand posT negT 1174320 42000 138531086042034 96074875528686 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z21 : PLift (fastBand posT negT 1216320 42000 96074875528686 165140867416492 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z22 : PLift (fastBand posT negT 1258320 42000 165140867416492 112790296491884 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z23 : PLift (fastBand posT negT 1300320 42000 112790296491884 136709702197964 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z24 : PLift (fastBand posT negT 1342320 42000 136709702197964 91997349700488 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z25 : PLift (fastBand posT negT 1384320 42000 91997349700488 170075446894357 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z26 : PLift (fastBand posT negT 1426320 42000 170075446894357 114369778349148 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z27 : PLift (fastBand posT negT 1468320 42000 114369778349148 137402080800288 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z28 : PLift (fastBand posT negT 1510320 42000 137402080800288 139386618483152 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z29 : PLift (fastBand posT negT 1552320 42000 139386618483152 144161880595741 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z30 : PLift (fastBand posT negT 1594320 42000 144161880595741 122168318239299 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z31 : PLift (fastBand posT negT 1636320 42000 122168318239299 125419191107302 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z32 : PLift (fastBand posT negT 1678320 42000 125419191107302 132449552553657 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z33 : PLift (fastBand posT negT 1720320 42000 132449552553657 107927017524382 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z34 : PLift (fastBand posT negT 1762320 42000 107927017524382 57844059244877 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z35 : PLift (fastBand posT negT 1804320 42000 57844059244877 60011570799105 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z36 : PLift (fastBand posT negT 1846320 42000 60011570799105 135096384163076 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z37 : PLift (fastBand posT negT 1888320 42000 135096384163076 91334477473642 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z38 : PLift (fastBand posT negT 1930320 42000 91334477473642 191238634677098 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z39 : PLift (fastBand posT negT 1972320 42000 191238634677098 111313504847721 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z40 : PLift (fastBand posT negT 2014320 42000 111313504847721 210301896030677 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z41 : PLift (fastBand posT negT 2056320 42000 210301896030677 157081985164987 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z42 : PLift (fastBand posT negT 2098320 42000 157081985164987 158785285305231 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z43 : PLift (fastBand posT negT 2140320 42000 158785285305231 88072983462328 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z44 : PLift (fastBand posT negT 2182320 42000 88072983462328 136290117206208 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z45 : PLift (fastBand posT negT 2224320 42000 136290117206208 178229105409096 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z46 : PLift (fastBand posT negT 2266320 42000 178229105409096 89120736211540 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z47 : PLift (fastBand posT negT 2308320 42000 89120736211540 127711742716754 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z48 : PLift (fastBand posT negT 2350320 42000 127711742716754 118059213048773 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z49 : PLift (fastBand posT negT 2392320 42000 118059213048773 133447506915179 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z50 : PLift (fastBand posT negT 2434320 42000 133447506915179 121333309049592 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z51 : PLift (fastBand posT negT 2476320 42000 121333309049592 189616383446885 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z52 : PLift (fastBand posT negT 2518320 42000 189616383446885 129434983023810 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z53 : PLift (fastBand posT negT 2560320 42000 129434983023810 100841068577919 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z54 : PLift (fastBand posT negT 2602320 42000 100841068577919 115443899529245 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z55 : PLift (fastBand posT negT 2644320 42000 115443899529245 134289680132625 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z56 : PLift (fastBand posT negT 2686320 42000 134289680132625 101621301904767 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z57 : PLift (fastBand posT negT 2728320 42000 101621301904767 134891285290651 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z58 : PLift (fastBand posT negT 2770320 42000 134891285290651 89491595403856 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z59 : PLift (fastBand posT negT 2812320 42000 89491595403856 121958657378475 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z60 : PLift (fastBand posT negT 2854320 42000 121958657378475 113702430313818 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z61 : PLift (fastBand posT negT 2896320 42000 113702430313818 174312874837790 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z62 : PLift (fastBand posT negT 2938320 42000 174312874837790 146874492392009 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z63 : PLift (fastBand posT negT 2980320 42000 146874492392009 163710027215430 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z64 : PLift (fastBand posT negT 3022320 42000 163710027215430 103951938026670 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z65 : PLift (fastBand posT negT 3064320 42000 103951938026670 147424183524406 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z66 : PLift (fastBand posT negT 3106320 42000 147424183524406 147919723007740 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z67 : PLift (fastBand posT negT 3148320 42000 147919723007740 104722291425626 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z68 : PLift (fastBand posT negT 3190320 42000 104722291425626 154431132739070 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z69 : PLift (fastBand posT negT 3232320 42000 154431132739070 149800253865381 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z70 : PLift (fastBand posT negT 3274320 42000 149800253865381 169809031969037 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z71 : PLift (fastBand posT negT 3316320 42000 169809031969037 91958807075705 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z72 : PLift (fastBand posT negT 3358320 42000 91958807075705 127525567461128 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z73 : PLift (fastBand posT negT 3400320 42000 127525567461128 152363200788802 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z74 : PLift (fastBand posT negT 3442320 42000 152363200788802 59583836478378 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z75 : PLift (fastBand posT negT 3484320 42000 59583836478378 84569649080217 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z76 : PLift (fastBand posT negT 3526320 42000 84569649080217 88525238493380 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z77 : PLift (fastBand posT negT 3568320 42000 88525238493380 105695335366193 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z78 : PLift (fastBand posT negT 3610320 42000 105695335366193 105332464046123 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z79 : PLift (fastBand posT negT 3652320 42000 105332464046123 167622667158643 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z80 : PLift (fastBand posT negT 3694320 42000 167622667158643 189186768783176 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z81 : PLift (fastBand posT negT 3736320 42000 189186768783176 146329610618564 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z82 : PLift (fastBand posT negT 3778320 42000 146329610618564 157079126908028 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z83 : PLift (fastBand posT negT 3820320 42000 157079126908028 141390544908376 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z84 : PLift (fastBand posT negT 3862320 42000 141390544908376 86653645252459 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z85 : PLift (fastBand posT negT 3904320 42000 86653645252459 145369057620466 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z86 : PLift (fastBand posT negT 3946320 42000 145369057620466 91042863881599 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z87 : PLift (fastBand posT negT 3988320 42000 91042863881599 121680521486257 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z88 : PLift (fastBand posT negT 4030320 42000 121680521486257 149139631277886 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z89 : PLift (fastBand posT negT 4072320 42000 149139631277886 102065780105667 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z90 : PLift (fastBand posT negT 4114320 42000 102065780105667 157771894680556 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z91 : PLift (fastBand posT negT 4156320 42000 157771894680556 149834087685082 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z92 : PLift (fastBand posT negT 4198320 42000 149834087685082 134148541930237 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z93 : PLift (fastBand posT negT 4240320 42000 134148541930237 75093278979630 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z94 : PLift (fastBand posT negT 4282320 42000 75093278979630 159402890670257 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z95 : PLift (fastBand posT negT 4324320 42000 159402890670257 123758692966307 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z96 : PLift (fastBand posT negT 4366320 42000 123758692966307 111114947098330 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z97 : PLift (fastBand posT negT 4408320 42000 111114947098330 54075767962019 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z98 : PLift (fastBand posT negT 4450320 42000 54075767962019 152747529735700 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z99 : PLift (fastBand posT negT 4492320 42000 152747529735700 152689830650633 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z100 : PLift (fastBand posT negT 4534320 42000 152689830650633 93052828776851 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z101 : PLift (fastBand posT negT 4576320 42000 93052828776851 161560163565302 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z102 : PLift (fastBand posT negT 4618320 42000 161560163565302 96829982965968 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z103 : PLift (fastBand posT negT 4660320 42000 96829982965968 158491595329307 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z104 : PLift (fastBand posT negT 4702320 42000 158491595329307 124499830573844 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z105 : PLift (fastBand posT negT 4744320 42000 124499830573844 99300169542311 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z106 : PLift (fastBand posT negT 4786320 42000 99300169542311 142676140378221 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z107 : PLift (fastBand posT negT 4828320 42000 142676140378221 73381255113856 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z108 : PLift (fastBand posT negT 4870320 42000 73381255113856 187978004316724 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z109 : PLift (fastBand posT negT 4912320 42000 187978004316724 115468373659739 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z110 : PLift (fastBand posT negT 4954320 42000 115468373659739 77352759804236 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z111 : PLift (fastBand posT negT 4996320 42000 77352759804236 160627440846464 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z112 : PLift (fastBand posT negT 5038320 42000 160627440846464 150415014876989 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z113 : PLift (fastBand posT negT 5080320 42000 150415014876989 47038020938576 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z114 : PLift (fastBand posT negT 5122320 42000 47038020938576 135988207765256 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z115 : PLift (fastBand posT negT 5164320 42000 135988207765256 123141951348531 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z116 : PLift (fastBand posT negT 5206320 42000 123141951348531 99522327683134 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z117 : PLift (fastBand posT negT 5248320 42000 99522327683134 141075269730882 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z118 : PLift (fastBand posT negT 5290320 42000 141075269730882 114294686630986 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z119 : PLift (fastBand posT negT 5332320 42000 114294686630986 94973191807164 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z120 : PLift (fastBand posT negT 5374320 42000 94973191807164 127600329313191 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z121 : PLift (fastBand posT negT 5416320 42000 127600329313191 63834668780415 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z122 : PLift (fastBand posT negT 5458320 42000 63834668780415 181441215177534 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z123 : PLift (fastBand posT negT 5500320 42000 181441215177534 186556770608593 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z124 : PLift (fastBand posT negT 5542320 42000 186556770608593 108229214804398 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z125 : PLift (fastBand posT negT 5584320 42000 108229214804398 155521418430973 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z126 : PLift (fastBand posT negT 5626320 42000 155521418430973 124670164834157 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z127 : PLift (fastBand posT negT 5668320 42000 124670164834157 122738945095866 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z128 : PLift (fastBand posT negT 5710320 42000 122738945095866 137342353068212 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z129 : PLift (fastBand posT negT 5752320 42000 137342353068212 64938735193239 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z130 : PLift (fastBand posT negT 5794320 42000 64938735193239 166627661885920 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z131 : PLift (fastBand posT negT 5836320 42000 166627661885920 152813569017540 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z132 : PLift (fastBand posT negT 5878320 42000 152813569017540 98239471137421 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z133 : PLift (fastBand posT negT 5920320 42000 98239471137421 65243529988923 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z134 : PLift (fastBand posT negT 5962320 42000 65243529988923 160567956304796 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z135 : PLift (fastBand posT negT 6004320 42000 160567956304796 138124206816406 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z136 : PLift (fastBand posT negT 6046320 42000 138124206816406 188583580951035 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z137 : PLift (fastBand posT negT 6088320 42000 188583580951035 101724330277650 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z138 : PLift (fastBand posT negT 6130320 42000 101724330277650 197788631694115 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z139 : PLift (fastBand posT negT 6172320 42000 197788631694115 165438096700356 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z140 : PLift (fastBand posT negT 6214320 42000 165438096700356 207540098669115 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z141 : PLift (fastBand posT negT 6256320 42000 207540098669115 148685643832838 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z142 : PLift (fastBand posT negT 6298320 42000 148685643832838 153704179688951 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z143 : PLift (fastBand posT negT 6340320 42000 153704179688951 110512170203264 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z144 : PLift (fastBand posT negT 6382320 42000 110512170203264 159276154856135 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z145 : PLift (fastBand posT negT 6424320 42000 159276154856135 176339200090213 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z146 : PLift (fastBand posT negT 6466320 42000 176339200090213 95046205141123 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z147 : PLift (fastBand posT negT 6508320 42000 95046205141123 128073994995631 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z148 : PLift (fastBand posT negT 6550320 42000 128073994995631 99533828336636 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z149 : PLift (fastBand posT negT 6592320 42000 99533828336636 161477693642102 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z150 : PLift (fastBand posT negT 6634320 42000 161477693642102 133568184325308 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z151 : PLift (fastBand posT negT 6676320 42000 133568184325308 108952421567576 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z152 : PLift (fastBand posT negT 6718320 42000 108952421567576 112363268779033 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z153 : PLift (fastBand posT negT 6760320 42000 112363268779033 142115116818705 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z154 : PLift (fastBand posT negT 6802320 42000 142115116818705 79158394786924 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z155 : PLift (fastBand posT negT 6844320 42000 79158394786924 109815420757474 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z156 : PLift (fastBand posT negT 6886320 42000 109815420757474 145119514484407 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z157 : PLift (fastBand posT negT 6928320 42000 145119514484407 117440996602851 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z158 : PLift (fastBand posT negT 6970320 42000 117440996602851 121319216637388 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z159 : PLift (fastBand posT negT 7012320 42000 121319216637388 111690814087226 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z160 : PLift (fastBand posT negT 7054320 42000 111690814087226 160314886209964 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z161 : PLift (fastBand posT negT 7096320 42000 160314886209964 127744225618857 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z162 : PLift (fastBand posT negT 7138320 42000 127744225618857 87323034025997 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z163 : PLift (fastBand posT negT 7180320 42000 87323034025997 132055103858903 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z164 : PLift (fastBand posT negT 7222320 42000 132055103858903 137839214643153 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z165 : PLift (fastBand posT negT 7264320 42000 137839214643153 133574769397857 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z166 : PLift (fastBand posT negT 7306320 42000 133574769397857 109091562576007 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z167 : PLift (fastBand posT negT 7348320 42000 109091562576007 142313875162189 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z168 : PLift (fastBand posT negT 7390320 42000 142313875162189 43000122623886 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z169 : PLift (fastBand posT negT 7432320 42000 43000122623886 122211634730538 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z170 : PLift (fastBand posT negT 7474320 42000 122211634730538 158483384170063 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z171 : PLift (fastBand posT negT 7516320 42000 158483384170063 160044386373709 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z172 : PLift (fastBand posT negT 7558320 42000 160044386373709 115522972757946 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z173 : PLift (fastBand posT negT 7600320 42000 115522972757946 136648658539323 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z174 : PLift (fastBand posT negT 7642320 42000 136648658539323 103261349236777 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z175 : PLift (fastBand posT negT 7684320 42000 103261349236777 116329958177420 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z176 : PLift (fastBand posT negT 7726320 42000 116329958177420 166710327904694 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z177 : PLift (fastBand posT negT 7768320 42000 166710327904694 182687890203818 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z178 : PLift (fastBand posT negT 7810320 42000 182687890203818 134776946574508 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z179 : PLift (fastBand posT negT 7852320 42000 134776946574508 129496645792621 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z180 : PLift (fastBand posT negT 7894320 42000 129496645792621 69569496414447 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z181 : PLift (fastBand posT negT 7936320 42000 69569496414447 128401175589047 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z182 : PLift (fastBand posT negT 7978320 42000 128401175589047 146293307956538 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z183 : PLift (fastBand posT negT 8020320 42000 146293307956538 112014055170899 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z184 : PLift (fastBand posT negT 8062320 42000 112014055170899 210785929575774 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z185 : PLift (fastBand posT negT 8104320 42000 210785929575774 66073972158953 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z186 : PLift (fastBand posT negT 8146320 42000 66073972158953 105592976444957 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z187 : PLift (fastBand posT negT 8188320 42000 105592976444957 157494719301646 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z188 : PLift (fastBand posT negT 8230320 42000 157494719301646 121975010905172 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z189 : PLift (fastBand posT negT 8272320 42000 121975010905172 143650279130224 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z190 : PLift (fastBand posT negT 8314320 42000 143650279130224 147675393870731 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z191 : PLift (fastBand posT negT 8356320 42000 147675393870731 226462339903093 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r1z192 : PLift (fastBand posT negT 8398320 7140 226462339903093 171133160361105 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem all1 : ∀ j, 2 ≤ j → (goalAt 1 j:ℝ) ≤ pot table 1 j := by
  have a0 := initial table 1
  have a1 : checked (pot table 1) 1 13440 4505371595239985 := fast_cover s1z0.down (by decide) a0
  have a2 : checked (pot table 1) 1 26880 4504649445133165 := fast_cover s1z1.down (by decide) a1
  have a3 : checked (pot table 1) 1 40320 4504394229237431 := fast_cover s1z2.down (by decide) a2
  have a4 : checked (pot table 1) 1 53760 4505001181992277 := fast_cover s1z3.down (by decide) a3
  have a5 : checked (pot table 1) 1 67200 4505852314688251 := fast_cover s1z4.down (by decide) a4
  have a6 : checked (pot table 1) 1 80640 4504783291058023 := fast_cover s1z5.down (by decide) a5
  have a7 : checked (pot table 1) 1 94080 4503644329930373 := fast_cover s1z6.down (by decide) a6
  have a8 : checked (pot table 1) 1 107520 4504836443328468 := fast_cover s1z7.down (by decide) a7
  have a9 : checked (pot table 1) 1 120960 4507062771427694 := fast_cover s1z8.down (by decide) a8
  have a10 : checked (pot table 1) 1 134400 4504250020716816 := fast_cover s1z9.down (by decide) a9
  have a11 : checked (pot table 1) 1 147840 4504658323043988 := fast_cover s1z10.down (by decide) a10
  have a12 : checked (pot table 1) 1 161280 4505103228056316 := fast_cover s1z11.down (by decide) a11
  have a13 : checked (pot table 1) 1 174720 4505101269443217 := fast_cover s1z12.down (by decide) a12
  have a14 : checked (pot table 1) 1 188160 4505148673766526 := fast_cover s1z13.down (by decide) a13
  have a15 : checked (pot table 1) 1 201600 4505452881355029 := fast_cover s1z14.down (by decide) a14
  have a16 : checked (pot table 1) 1 215040 4505389273408101 := fast_cover s1z15.down (by decide) a15
  have a17 : checked (pot table 1) 1 228480 4505214687903805 := fast_cover s1z16.down (by decide) a16
  have a18 : checked (pot table 1) 1 241920 4504804029808483 := fast_cover s1z17.down (by decide) a17
  have a19 : checked (pot table 1) 1 255360 4504770349568697 := fast_cover s1z18.down (by decide) a18
  have a20 : checked (pot table 1) 1 268800 4505201556264478 := fast_cover s1z19.down (by decide) a19
  have a21 : checked (pot table 1) 1 282240 4505355301825063 := fast_cover s1z20.down (by decide) a20
  have a22 : checked (pot table 1) 1 295680 4505101301449186 := fast_cover s1z21.down (by decide) a21
  have a23 : checked (pot table 1) 1 309120 4505652942252984 := fast_cover s1z22.down (by decide) a22
  have a24 : checked (pot table 1) 1 322560 4505062552928749 := fast_cover s1z23.down (by decide) a23
  have a25 : checked (pot table 1) 1 334320 4504735782050712 := fast_cover s1z24.down (by decide) a24
  have b0 := to_band (b := 92635678193443) a25 (by decide)
  have b1 := fast_keep r1z0.down b0
  have b2 := fast_keep r1z1.down b1
  have b3 := fast_keep r1z2.down b2
  have b4 := fast_keep r1z3.down b3
  have b5 := fast_keep r1z4.down b4
  have b6 := fast_keep r1z5.down b5
  have b7 := fast_keep r1z6.down b6
  have b8 := fast_keep r1z7.down b7
  have b9 := fast_keep r1z8.down b8
  have b10 := fast_keep r1z9.down b9
  have b11 := fast_keep r1z10.down b10
  have b12 := fast_keep r1z11.down b11
  have b13 := fast_keep r1z12.down b12
  have b14 := fast_keep r1z13.down b13
  have b15 := fast_keep r1z14.down b14
  have b16 := fast_keep r1z15.down b15
  have b17 := fast_keep r1z16.down b16
  have b18 := fast_keep r1z17.down b17
  have b19 := fast_keep r1z18.down b18
  have b20 := fast_keep r1z19.down b19
  have b21 := fast_keep r1z20.down b20
  have b22 := fast_keep r1z21.down b21
  have b23 := fast_keep r1z22.down b22
  have b24 := fast_keep r1z23.down b23
  have b25 := fast_keep r1z24.down b24
  have b26 := fast_keep r1z25.down b25
  have b27 := fast_keep r1z26.down b26
  have b28 := fast_keep r1z27.down b27
  have b29 := fast_keep r1z28.down b28
  have b30 := fast_keep r1z29.down b29
  have b31 := fast_keep r1z30.down b30
  have b32 := fast_keep r1z31.down b31
  have b33 := fast_keep r1z32.down b32
  have b34 := fast_keep r1z33.down b33
  have b35 := fast_keep r1z34.down b34
  have b36 := fast_keep r1z35.down b35
  have b37 := fast_keep r1z36.down b36
  have b38 := fast_keep r1z37.down b37
  have b39 := fast_keep r1z38.down b38
  have b40 := fast_keep r1z39.down b39
  have b41 := fast_keep r1z40.down b40
  have b42 := fast_keep r1z41.down b41
  have b43 := fast_keep r1z42.down b42
  have b44 := fast_keep r1z43.down b43
  have b45 := fast_keep r1z44.down b44
  have b46 := fast_keep r1z45.down b45
  have b47 := fast_keep r1z46.down b46
  have b48 := fast_keep r1z47.down b47
  have b49 := fast_keep r1z48.down b48
  have b50 := fast_keep r1z49.down b49
  have b51 := fast_keep r1z50.down b50
  have b52 := fast_keep r1z51.down b51
  have b53 := fast_keep r1z52.down b52
  have b54 := fast_keep r1z53.down b53
  have b55 := fast_keep r1z54.down b54
  have b56 := fast_keep r1z55.down b55
  have b57 := fast_keep r1z56.down b56
  have b58 := fast_keep r1z57.down b57
  have b59 := fast_keep r1z58.down b58
  have b60 := fast_keep r1z59.down b59
  have b61 := fast_keep r1z60.down b60
  have b62 := fast_keep r1z61.down b61
  have b63 := fast_keep r1z62.down b62
  have b64 := fast_keep r1z63.down b63
  have b65 := fast_keep r1z64.down b64
  have b66 := fast_keep r1z65.down b65
  have b67 := fast_keep r1z66.down b66
  have b68 := fast_keep r1z67.down b67
  have b69 := fast_keep r1z68.down b68
  have b70 := fast_keep r1z69.down b69
  have b71 := fast_keep r1z70.down b70
  have b72 := fast_keep r1z71.down b71
  have b73 := fast_keep r1z72.down b72
  have b74 := fast_keep r1z73.down b73
  have b75 := fast_keep r1z74.down b74
  have b76 := fast_keep r1z75.down b75
  have b77 := fast_keep r1z76.down b76
  have b78 := fast_keep r1z77.down b77
  have b79 := fast_keep r1z78.down b78
  have b80 := fast_keep r1z79.down b79
  have b81 := fast_keep r1z80.down b80
  have b82 := fast_keep r1z81.down b81
  have b83 := fast_keep r1z82.down b82
  have b84 := fast_keep r1z83.down b83
  have b85 := fast_keep r1z84.down b84
  have b86 := fast_keep r1z85.down b85
  have b87 := fast_keep r1z86.down b86
  have b88 := fast_keep r1z87.down b87
  have b89 := fast_keep r1z88.down b88
  have b90 := fast_keep r1z89.down b89
  have b91 := fast_keep r1z90.down b90
  have b92 := fast_keep r1z91.down b91
  have b93 := fast_keep r1z92.down b92
  have b94 := fast_keep r1z93.down b93
  have b95 := fast_keep r1z94.down b94
  have b96 := fast_keep r1z95.down b95
  have b97 := fast_keep r1z96.down b96
  have b98 := fast_keep r1z97.down b97
  have b99 := fast_keep r1z98.down b98
  have b100 := fast_keep r1z99.down b99
  have b101 := fast_keep r1z100.down b100
  have b102 := fast_keep r1z101.down b101
  have b103 := fast_keep r1z102.down b102
  have b104 := fast_keep r1z103.down b103
  have b105 := fast_keep r1z104.down b104
  have b106 := fast_keep r1z105.down b105
  have b107 := fast_keep r1z106.down b106
  have b108 := fast_keep r1z107.down b107
  have b109 := fast_keep r1z108.down b108
  have b110 := fast_keep r1z109.down b109
  have b111 := fast_keep r1z110.down b110
  have b112 := fast_keep r1z111.down b111
  have b113 := fast_keep r1z112.down b112
  have b114 := fast_keep r1z113.down b113
  have b115 := fast_keep r1z114.down b114
  have b116 := fast_keep r1z115.down b115
  have b117 := fast_keep r1z116.down b116
  have b118 := fast_keep r1z117.down b117
  have b119 := fast_keep r1z118.down b118
  have b120 := fast_keep r1z119.down b119
  have b121 := fast_keep r1z120.down b120
  have b122 := fast_keep r1z121.down b121
  have b123 := fast_keep r1z122.down b122
  have b124 := fast_keep r1z123.down b123
  have b125 := fast_keep r1z124.down b124
  have b126 := fast_keep r1z125.down b125
  have b127 := fast_keep r1z126.down b126
  have b128 := fast_keep r1z127.down b127
  have b129 := fast_keep r1z128.down b128
  have b130 := fast_keep r1z129.down b129
  have b131 := fast_keep r1z130.down b130
  have b132 := fast_keep r1z131.down b131
  have b133 := fast_keep r1z132.down b132
  have b134 := fast_keep r1z133.down b133
  have b135 := fast_keep r1z134.down b134
  have b136 := fast_keep r1z135.down b135
  have b137 := fast_keep r1z136.down b136
  have b138 := fast_keep r1z137.down b137
  have b139 := fast_keep r1z138.down b138
  have b140 := fast_keep r1z139.down b139
  have b141 := fast_keep r1z140.down b140
  have b142 := fast_keep r1z141.down b141
  have b143 := fast_keep r1z142.down b142
  have b144 := fast_keep r1z143.down b143
  have b145 := fast_keep r1z144.down b144
  have b146 := fast_keep r1z145.down b145
  have b147 := fast_keep r1z146.down b146
  have b148 := fast_keep r1z147.down b147
  have b149 := fast_keep r1z148.down b148
  have b150 := fast_keep r1z149.down b149
  have b151 := fast_keep r1z150.down b150
  have b152 := fast_keep r1z151.down b151
  have b153 := fast_keep r1z152.down b152
  have b154 := fast_keep r1z153.down b153
  have b155 := fast_keep r1z154.down b154
  have b156 := fast_keep r1z155.down b155
  have b157 := fast_keep r1z156.down b156
  have b158 := fast_keep r1z157.down b157
  have b159 := fast_keep r1z158.down b158
  have b160 := fast_keep r1z159.down b159
  have b161 := fast_keep r1z160.down b160
  have b162 := fast_keep r1z161.down b161
  have b163 := fast_keep r1z162.down b162
  have b164 := fast_keep r1z163.down b163
  have b165 := fast_keep r1z164.down b164
  have b166 := fast_keep r1z165.down b165
  have b167 := fast_keep r1z166.down b166
  have b168 := fast_keep r1z167.down b167
  have b169 := fast_keep r1z168.down b168
  have b170 := fast_keep r1z169.down b169
  have b171 := fast_keep r1z170.down b170
  have b172 := fast_keep r1z171.down b171
  have b173 := fast_keep r1z172.down b172
  have b174 := fast_keep r1z173.down b173
  have b175 := fast_keep r1z174.down b174
  have b176 := fast_keep r1z175.down b175
  have b177 := fast_keep r1z176.down b176
  have b178 := fast_keep r1z177.down b177
  have b179 := fast_keep r1z178.down b178
  have b180 := fast_keep r1z179.down b179
  have b181 := fast_keep r1z180.down b180
  have b182 := fast_keep r1z181.down b181
  have b183 := fast_keep r1z182.down b182
  have b184 := fast_keep r1z183.down b183
  have b185 := fast_keep r1z184.down b184
  have b186 := fast_keep r1z185.down b185
  have b187 := fast_keep r1z186.down b186
  have b188 := fast_keep r1z187.down b187
  have b189 := fast_keep r1z188.down b188
  have b190 := fast_keep r1z189.down b189
  have b191 := fast_keep r1z190.down b190
  have b192 := fast_keep r1z191.down b191
  have b193 := fast_keep r1z192.down b192
  exact establish table (h := 8405460) (by decide) (by decide) l1 e1 (by decide) b193.1

set_option maxHeartbeats 0 in
private def e2a0 : PLift (total (err table 2) 79 = 13786180983880964) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def e2a79 : PLift (total (fun i => err table 2 (79+i)) 79 = 23633153695602284) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def e2a158 : PLift (total (fun i => err table 2 (158+i)) 79 = 93538305815179546) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def e2a237 : PLift (total (fun i => err table 2 (237+i)) 79 = 142302935986162176) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def e2a316 : PLift (total (fun i => err table 2 (316+i)) 79 = 154919690465180268) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def e2a395 : PLift (total (fun i => err table 2 (395+i)) 6 = 14468243137617996) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem e2 : budget table 2 = 442648510083623234 :=
  (combine (combine (combine (combine (combine e2a0.down e2a79.down) e2a158.down) e2a237.down) e2a316.down) e2a395.down)
set_option maxHeartbeats 0 in
private def l2a0 : PLift (total ((fun q => mu table 2 q * logLo q)) 361 = 9334259936824954474515524782398) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def l2a361 : PLift (total (fun i => (fun q => mu table 2 q * logLo q) (361+i)) 39 = 2983558246677426388468410794) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem l2 : lower table 2 = 9337243495071631900903993193192 :=
  (combine l2a0.down l2a361.down)

set_option maxHeartbeats 0 in
private def s2z0 : PLift (scan pos neg 2 420 0 0 = (109033292535248064,103991794446616691,true)) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r2z0 : PLift (pass pos neg 2 420 10080 31127044584557 27774571823082 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r2z1 : PLift (pass pos neg 2 10500 5460 27774571823082 42515008000202 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem all2 : ∀ j, 2 ≤ j → (goalAt 2 j:ℝ) ≤ pot table 2 j := by
  have a0 := initial table 2
  have a1 : checked (pot table 2) 2 420 5041498088631373 := cover table cert s2z0.down (by decide) a0
  have b0 := to_band (b := 31127044584557) a1 (by decide)
  have b1 := keep table cert r2z0.down b0
  have b2 := keep table cert r2z1.down b1
  exact establish table (h := 15960) (by decide) (by decide) l2 e2 (by decide) b2.1

set_option maxHeartbeats 0 in
private def e3a0 : PLift (total (err table 3) 118 = 5545933283487968) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def e3a118 : PLift (total (fun i => err table 3 (118+i)) 118 = 34623458070326582) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def e3a236 : PLift (total (fun i => err table 3 (236+i)) 118 = 92122802167181254) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def e3a354 : PLift (total (fun i => err table 3 (354+i)) 47 = 56571798123819720) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem e3 : budget table 3 = 188863991644815524 :=
  (combine (combine (combine e3a0.down e3a118.down) e3a236.down) e3a354.down)
set_option maxHeartbeats 0 in
private def l3a0 : PLift (total ((fun q => mu table 3 q * logLo q)) 400 = 5728967895946697096456239158660) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem l3 : lower table 3 = 5728967895946697096456239158660 :=
  l3a0.down

set_option maxHeartbeats 0 in
private def s3z0 : PLift (scan pos neg 3 840 0 0 = (133825995247803980,129177292828549414,true)) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r3z0 : PLift (pass pos neg 3 840 10920 23767066861713 22550069964092 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r3z1 : PLift (pass pos neg 3 11760 10920 22550069964092 30899257286676 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r3z2 : PLift (pass pos neg 3 22680 10920 30899257286676 17442341337699 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r3z3 : PLift (pass pos neg 3 33600 3780 17442341337699 11374827644006 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem all3 : ∀ j, 2 ≤ j → (goalAt 3 j:ℝ) ≤ pot table 3 j := by
  have a0 := initial table 3
  have a1 : checked (pot table 3) 3 840 4648702419254566 := cover table cert s3z0.down (by decide) a0
  have b0 := to_band (b := 23767066861713) a1 (by decide)
  have b1 := keep table cert r3z0.down b0
  have b2 := keep table cert r3z1.down b1
  have b3 := keep table cert r3z2.down b2
  have b4 := keep table cert r3z3.down b3
  exact establish table (h := 37380) (by decide) (by decide) l3 e3 (by decide) b4.1

set_option maxHeartbeats 0 in
private def e4a0 : PLift (total (err table 4) 158 = 2132301435662008) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def e4a158 : PLift (total (fun i => err table 4 (158+i)) 158 = 27769792087443822) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def e4a316 : PLift (total (fun i => err table 4 (316+i)) 85 = 35156957715481404) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem e4 : budget table 4 = 65059051238587234 :=
  (combine (combine e4a0.down e4a158.down) e4a316.down)
set_option maxHeartbeats 0 in
private def l4a0 : PLift (total ((fun q => mu table 4 q * logLo q)) 400 = 4669507651789528688503369780114) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem l4 : lower table 4 = 4669507651789528688503369780114 :=
  l4a0.down

set_option maxHeartbeats 0 in
private def s4z0 : PLift (scan pos neg 4 420 0 0 = (113659893610927317,108613657915431604,true)) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r4z0 : PLift (pass pos neg 4 420 4200 5705572779180 4989952353895 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem all4 : ∀ j, 2 ≤ j → (goalAt 4 j:ℝ) ≤ pot table 4 j := by
  have a0 := initial table 4
  have a1 : checked (pot table 4) 4 420 5046235695495713 := cover table cert s4z0.down (by decide) a0
  have b0 := to_band (b := 5705572779180) a1 (by decide)
  have b1 := keep table cert r4z0.down b0
  exact establish table (h := 4620) (by decide) (by decide) l4 e4 (by decide) b1.1

set_option maxHeartbeats 0 in
private def e5a0 : PLift (total (err table 5) 197 = 30559284484790082) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def e5a197 : PLift (total (fun i => err table 5 (197+i)) 197 = 121584188163529224) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def e5a394 : PLift (total (fun i => err table 5 (394+i)) 7 = 6354515243227148) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem e5 : budget table 5 = 158497987891546454 :=
  (combine (combine e5a0.down e5a197.down) e5a394.down)
set_option maxHeartbeats 0 in
private def l5a0 : PLift (total ((fun q => mu table 5 q * logLo q)) 400 = 3371219233759367230100329709954) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem l5 : lower table 5 = 3371219233759367230100329709954 :=
  l5a0.down

set_option maxHeartbeats 0 in
private def s5z0 : PLift (scan pos neg 5 2520 0 0 = (170907510327160990,166352482567989673,true)) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def s5z1 : PLift (scan pos neg 5 2520 2520 4555027759171317 = (32604447700179713,28055243379442122,true)) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r5z0 : PLift (pass pos neg 5 5040 11760 49290033214238 75657964020812 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r5z1 : PLift (pass pos neg 5 16800 11760 75657964020812 50828563398989 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r5z2 : PLift (pass pos neg 5 28560 11760 50828563398989 94431570492147 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r5z3 : PLift (pass pos neg 5 40320 11760 94431570492147 64254844319160 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r5z4 : PLift (pass pos neg 5 52080 11760 64254844319160 55490451492904 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r5z5 : PLift (pass pos neg 5 63840 11760 55490451492904 81119446746713 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r5z6 : PLift (pass pos neg 5 75600 11760 81119446746713 58287460892545 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r5z7 : PLift (pass pos neg 5 87360 11760 58287460892545 71362856559736 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r5z8 : PLift (pass pos neg 5 99120 11760 71362856559736 86345717205277 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r5z9 : PLift (pass pos neg 5 110880 11760 86345717205277 59525775700450 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r5z10 : PLift (pass pos neg 5 122640 8400 59525775700450 68315255974520 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem all5 : ∀ j, 2 ≤ j → (goalAt 5 j:ℝ) ≤ pot table 5 j := by
  have a0 := initial table 5
  have a1 : checked (pot table 5) 5 2520 4555027759171317 := cover table cert s5z0.down (by decide) a0
  have a2 : checked (pot table 5) 5 5040 4549204320737591 := cover table cert s5z1.down (by decide) a1
  have b0 := to_band (b := 49290033214238) a2 (by decide)
  have b1 := keep table cert r5z0.down b0
  have b2 := keep table cert r5z1.down b1
  have b3 := keep table cert r5z2.down b2
  have b4 := keep table cert r5z3.down b3
  have b5 := keep table cert r5z4.down b4
  have b6 := keep table cert r5z5.down b5
  have b7 := keep table cert r5z6.down b6
  have b8 := keep table cert r5z7.down b7
  have b9 := keep table cert r5z8.down b8
  have b10 := keep table cert r5z9.down b9
  have b11 := keep table cert r5z10.down b10
  exact establish table (h := 131040) (by decide) (by decide) l5 e5 (by decide) b11.1

set_option maxHeartbeats 0 in
private def e6a0 : PLift (total (err table 6) 237 = 14921848392533678) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def e6a237 : PLift (total (fun i => err table 6 (237+i)) 164 = 48580760587955146) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem e6 : budget table 6 = 63502608980488824 :=
  (combine e6a0.down e6a237.down)
set_option maxHeartbeats 0 in
private def l6a0 : PLift (total ((fun q => mu table 6 q * logLo q)) 400 = 3176683507184319497626628946034) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem l6 : lower table 6 = 3176683507184319497626628946034 :=
  l6a0.down

set_option maxHeartbeats 0 in
private def s6z0 : PLift (scan pos neg 6 420 0 0 = (162282088976668479,157150012660688483,true)) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r6z0 : PLift (pass pos neg 6 420 5460 6654292491664 8494736233414 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem all6 : ∀ j, 2 ≤ j → (goalAt 6 j:ℝ) ≤ pot table 6 j := by
  have a0 := initial table 6
  have a1 : checked (pot table 6) 6 420 5132076315979996 := cover table cert s6z0.down (by decide) a0
  have b0 := to_band (b := 6654292491664) a1 (by decide)
  have b1 := keep table cert r6z0.down b0
  exact establish table (h := 5880) (by decide) (by decide) l6 e6 (by decide) b1.1

set_option maxHeartbeats 0 in
private def e7a0 : PLift (total (err table 7) 276 = 60724618541415872) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def e7a276 : PLift (total (fun i => err table 7 (276+i)) 125 = 63760223913657620) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem e7 : budget table 7 = 124484842455073492 :=
  (combine e7a0.down e7a276.down)
set_option maxHeartbeats 0 in
private def l7a0 : PLift (total ((fun q => mu table 7 q * logLo q)) 400 = 2422581797629047960861388056434) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem l7 : lower table 7 = 2422581797629047960861388056434 :=
  l7a0.down

set_option maxHeartbeats 0 in
private def s7z0 : PLift (scan pos neg 7 2520 0 0 = (211399124635200293,206809122618557142,true)) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def s7z1 : PLift (scan pos neg 7 840 2520 4590002016643151 = (18737929506596662,14122009792262788,true)) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r7z0 : PLift (pass pos neg 7 3360 10080 90586982064425 49608885902202 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r7z1 : PLift (pass pos neg 7 13440 10080 49608885902202 112030884925668 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r7z2 : PLift (pass pos neg 7 23520 10080 112030884925668 37716322842260 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r7z3 : PLift (pass pos neg 7 33600 10080 37716322842260 130696527236609 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r7z4 : PLift (pass pos neg 7 43680 10080 130696527236609 102266966241055 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r7z5 : PLift (pass pos neg 7 53760 10080 102266966241055 33408267940294 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r7z6 : PLift (pass pos neg 7 63840 10080 33408267940294 78716866019709 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r7z7 : PLift (pass pos neg 7 73920 10080 78716866019709 37528434310326 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r7z8 : PLift (pass pos neg 7 84000 10080 37528434310326 78204897273688 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r7z9 : PLift (pass pos neg 7 94080 4200 78204897273688 34417985572191 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem all7 : ∀ j, 2 ≤ j → (goalAt 7 j:ℝ) ≤ pot table 7 j := by
  have a0 := initial table 7
  have a1 : checked (pot table 7) 7 2520 4590002016643151 := cover table cert s7z0.down (by decide) a0
  have a2 : checked (pot table 7) 7 3360 4615919714333874 := cover table cert s7z1.down (by decide) a1
  have b0 := to_band (b := 90586982064425) a2 (by decide)
  have b1 := keep table cert r7z0.down b0
  have b2 := keep table cert r7z1.down b1
  have b3 := keep table cert r7z2.down b2
  have b4 := keep table cert r7z3.down b3
  have b5 := keep table cert r7z4.down b4
  have b6 := keep table cert r7z5.down b5
  have b7 := keep table cert r7z6.down b6
  have b8 := keep table cert r7z7.down b7
  have b9 := keep table cert r7z8.down b8
  have b10 := keep table cert r7z9.down b9
  exact establish table (h := 98280) (by decide) (by decide) l7 e7 (by decide) b10.1

set_option maxHeartbeats 0 in
private def e10a0 : PLift (total (err table 10) 395 = 47617769260829372) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def e10a395 : PLift (total (fun i => err table 10 (395+i)) 6 = 1481266102544704) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem e10 : budget table 10 = 49099035363374076 :=
  (combine e10a0.down e10a395.down)
set_option maxHeartbeats 0 in
private def l10a0 : PLift (total ((fun q => mu table 10 q * logLo q)) 400 = 1883110792243847047340920823208) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem l10 : lower table 10 = 1883110792243847047340920823208 :=
  l10a0.down

set_option maxHeartbeats 0 in
private def s10z0 : PLift (scan pos neg 10 420 0 0 = (153598193316363296,148536599036456332,true)) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r10z0 : PLift (pass pos neg 10 420 6720 15424646845340 10950910553592 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r10z1 : PLift (pass pos neg 10 7140 1260 10950910553592 30590641922119 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem all10 : ∀ j, 2 ≤ j → (goalAt 10 j:ℝ) ≤ pot table 10 j := by
  have a0 := initial table 10
  have a1 : checked (pot table 10) 10 420 5061594279906964 := cover table cert s10z0.down (by decide) a0
  have b0 := to_band (b := 15424646845340) a1 (by decide)
  have b1 := keep table cert r10z0.down b0
  have b2 := keep table cert r10z1.down b1
  exact establish table (h := 8400) (by decide) (by decide) l10 e10 (by decide) b2.1

set_option maxHeartbeats 0 in
private def e12a0 : PLift (total (err table 12) 401 = 5332851716365008) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem e12 : budget table 12 = 5332851716365008 :=
  e12a0.down
set_option maxHeartbeats 0 in
private def l12a0 : PLift (total ((fun q => mu table 12 q * logLo q)) 400 = 1565612371534583835527936931826) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem l12 : lower table 12 = 1565612371534583835527936931826 :=
  l12a0.down

set_option maxHeartbeats 0 in
private def s12z0 : PLift (scan pos neg 12 420 0 0 = (171645483856684854,166584649115872927,true)) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r12z0 : PLift (pass pos neg 12 420 840 1335343527987 1981135160125 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem all12 : ∀ j, 2 ≤ j → (goalAt 12 j:ℝ) ≤ pot table 12 j := by
  have a0 := initial table 12
  have a1 : checked (pot table 12) 12 420 5060834740811927 := cover table cert s12z0.down (by decide) a0
  have b0 := to_band (b := 1335343527987) a1 (by decide)
  have b1 := keep table cert r12z0.down b0
  exact establish table (h := 1260) (by decide) (by decide) l12 e12 (by decide) b1.1

set_option maxHeartbeats 0 in
private def e14a0 : PLift (total (err table 14) 401 = 40218285156615796) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem e14 : budget table 14 = 40218285156615796 :=
  e14a0.down
set_option maxHeartbeats 0 in
private def l14a0 : PLift (total ((fun q => mu table 14 q * logLo q)) 400 = 1280241219715681489561349815424) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem l14 : lower table 14 = 1280241219715681489561349815424 :=
  l14a0.down

set_option maxHeartbeats 0 in
private def s14z0 : PLift (scan pos neg 14 420 0 0 = (197890679787420366,193072586636378757,true)) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r14z0 : PLift (pass pos neg 14 420 6720 29609871987472 20471715212631 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r14z1 : PLift (pass pos neg 14 7140 6720 20471715212631 64772729366020 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r14z2 : PLift (pass pos neg 14 13860 2100 64772729366020 42320752252641 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem all14 : ∀ j, 2 ≤ j → (goalAt 14 j:ℝ) ≤ pot table 14 j := by
  have a0 := initial table 14
  have a1 : checked (pot table 14) 14 420 4818093151041609 := cover table cert s14z0.down (by decide) a0
  have b0 := to_band (b := 29609871987472) a1 (by decide)
  have b1 := keep table cert r14z0.down b0
  have b2 := keep table cert r14z1.down b1
  have b3 := keep table cert r14z2.down b2
  exact establish table (h := 15960) (by decide) (by decide) l14 e14 (by decide) b3.1

set_option maxHeartbeats 0 in
private def e15a0 : PLift (total (err table 15) 401 = 15694823763538574) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem e15 : budget table 15 = 15694823763538574 :=
  e15a0.down
set_option maxHeartbeats 0 in
private def l15a0 : PLift (total ((fun q => mu table 15 q * logLo q)) 400 = 1178721392693569419986701627332) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem l15 : lower table 15 = 1178721392693569419986701627332 :=
  l15a0.down

set_option maxHeartbeats 0 in
private def s15z0 : PLift (scan pos neg 15 420 0 0 = (164211833224302294,159451457606659340,true)) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r15z0 : PLift (pass pos neg 15 420 5040 5411463484999 2219053233158 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r15z1 : PLift (pass pos neg 15 5460 2940 2219053233158 7995318741061 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem all15 : ∀ j, 2 ≤ j → (goalAt 15 j:ℝ) ≤ pot table 15 j := by
  have a0 := initial table 15
  have a1 : checked (pot table 15) 15 420 4760375617642954 := cover table cert s15z0.down (by decide) a0
  have b0 := to_band (b := 5411463484999) a1 (by decide)
  have b1 := keep table cert r15z0.down b0
  have b2 := keep table cert r15z1.down b1
  exact establish table (h := 8400) (by decide) (by decide) l15 e15 (by decide) b2.1

set_option maxHeartbeats 0 in
private def e20a0 : PLift (total (err table 20) 401 = 4277488777357090) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem e20 : budget table 20 = 4277488777357090 :=
  e20a0.down
set_option maxHeartbeats 0 in
private def l20a0 : PLift (total ((fun q => mu table 20 q * logLo q)) 400 = 931605904025993191056927524282) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem l20 : lower table 20 = 931605904025993191056927524282 :=
  l20a0.down

set_option maxHeartbeats 0 in
private def s20z0 : PLift (scan pos neg 20 420 0 0 = (164322228380558320,159304961629255182,true)) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r20z0 : PLift (pass pos neg 20 420 1260 1520189493707 1485905234245 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem all20 : ∀ j, 2 ≤ j → (goalAt 20 j:ℝ) ≤ pot table 20 j := by
  have a0 := initial table 20
  have a1 : checked (pot table 20) 20 420 5017266751303138 := cover table cert s20z0.down (by decide) a0
  have b0 := to_band (b := 1520189493707) a1 (by decide)
  have b1 := keep table cert r20z0.down b0
  exact establish table (h := 1680) (by decide) (by decide) l20 e20 (by decide) b1.1

set_option maxHeartbeats 0 in
private def e21a0 : PLift (total (err table 21) 401 = 15892608470752442) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem e21 : budget table 21 = 15892608470752442 :=
  e21a0.down
set_option maxHeartbeats 0 in
private def l21a0 : PLift (total ((fun q => mu table 21 q * logLo q)) 400 = 841745404245204846000642372540) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem l21 : lower table 21 = 841745404245204846000642372540 :=
  l21a0.down

set_option maxHeartbeats 0 in
private def s21z0 : PLift (scan pos neg 21 420 0 0 = (201666358131778616,196902897587614430,true)) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r21z0 : PLift (pass pos neg 21 420 5040 14688889357314 25771427898298 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r21z1 : PLift (pass pos neg 21 5460 5040 25771427898298 14198303068950 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r21z2 : PLift (pass pos neg 21 10500 1260 14198303068950 9982965490588 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem all21 : ∀ j, 2 ≤ j → (goalAt 21 j:ℝ) ≤ pot table 21 j := by
  have a0 := initial table 21
  have a1 : checked (pot table 21) 21 420 4763460544164186 := cover table cert s21z0.down (by decide) a0
  have b0 := to_band (b := 14688889357314) a1 (by decide)
  have b1 := keep table cert r21z0.down b0
  have b2 := keep table cert r21z1.down b1
  have b3 := keep table cert r21z2.down b2
  exact establish table (h := 11760) (by decide) (by decide) l21 e21 (by decide) b3.1

set_option maxHeartbeats 0 in
private def e28a0 : PLift (total (err table 28) 401 = 4975849447876342) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem e28 : budget table 28 = 4975849447876342 :=
  e28a0.down
set_option maxHeartbeats 0 in
private def l28a0 : PLift (total ((fun q => mu table 28 q * logLo q)) 400 = 665607528729063973628088547270) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem l28 : lower table 28 = 665607528729063973628088547270 :=
  l28a0.down

set_option maxHeartbeats 0 in
private def s28z0 : PLift (scan pos neg 28 420 0 0 = (217693306245051353,212676039493748197,true)) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r28z0 : PLift (pass pos neg 28 420 2100 2330089029527 2447304311429 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem all28 : ∀ j, 2 ≤ j → (goalAt 28 j:ℝ) ≤ pot table 28 j := by
  have a0 := initial table 28
  have a1 : checked (pot table 28) 28 420 5017266751303156 := cover table cert s28z0.down (by decide) a0
  have b0 := to_band (b := 2330089029527) a1 (by decide)
  have b1 := keep table cert r28z0.down b0
  exact establish table (h := 2520) (by decide) (by decide) l28 e28 (by decide) b1.1

set_option maxHeartbeats 0 in
private def e30a0 : PLift (total (err table 30) 401 = 4606094520910608) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem e30 : budget table 30 = 4606094520910608 :=
  e30a0.down
set_option maxHeartbeats 0 in
private def l30a0 : PLift (total ((fun q => mu table 30 q * logLo q)) 400 = 633653249221191710933069101114) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem l30 : lower table 30 = 633653249221191710933069101114 :=
  l30a0.down

set_option maxHeartbeats 0 in
private def s30z0 : PLift (scan pos neg 30 420 0 0 = (246051477101514198,240933232713097367,true)) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r30z0 : PLift (pass pos neg 30 420 1680 2275710106814 2498513219390 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem all30 : ∀ j, 2 ≤ j → (goalAt 30 j:ℝ) ≤ pot table 30 j := by
  have a0 := initial table 30
  have a1 : checked (pot table 30) 30 420 5118244388416831 := cover table cert s30z0.down (by decide) a0
  have b0 := to_band (b := 2275710106814) a1 (by decide)
  have b1 := keep table cert r30z0.down b0
  exact establish table (h := 2100) (by decide) (by decide) l30 e30 (by decide) b1.1

set_option maxHeartbeats 0 in
private def e35a0 : PLift (total (err table 35) 401 = 12271492465451350) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem e35 : budget table 35 = 12271492465451350 :=
  e35a0.down
set_option maxHeartbeats 0 in
private def l35a0 : PLift (total ((fun q => mu table 35 q * logLo q)) 400 = 510987999494990075110346366498) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem l35 : lower table 35 = 510987999494990075110346366498 :=
  l35a0.down

set_option maxHeartbeats 0 in
private def s35z0 : PLift (scan pos neg 35 420 0 0 = (204235229915334569,199431000999695945,true)) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r35z0 : PLift (pass pos neg 35 420 4200 30753319179515 41016032368170 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r35z1 : PLift (pass pos neg 35 4620 4200 41016032368170 67365672774291 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r35z2 : PLift (pass pos neg 35 8820 3780 67365672774291 15055828999364 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem all35 : ∀ j, 2 ≤ j → (goalAt 35 j:ℝ) ≤ pot table 35 j := by
  have a0 := initial table 35
  have a1 : checked (pot table 35) 35 420 4804228915638624 := cover table cert s35z0.down (by decide) a0
  have b0 := to_band (b := 30753319179515) a1 (by decide)
  have b1 := keep table cert r35z0.down b0
  have b2 := keep table cert r35z1.down b1
  have b3 := keep table cert r35z2.down b2
  exact establish table (h := 12600) (by decide) (by decide) l35 e35 (by decide) b3.1

set_option maxHeartbeats 0 in
private def e42a0 : PLift (total (err table 42) 401 = 4373804502053164) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem e42 : budget table 42 = 4373804502053164 :=
  e42a0.down
set_option maxHeartbeats 0 in
private def l42a0 : PLift (total ((fun q => mu table 42 q * logLo q)) 400 = 447586250111504595331117065082) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem l42 : lower table 42 = 447586250111504595331117065082 :=
  l42a0.down

set_option maxHeartbeats 0 in
private def s42z0 : PLift (scan pos neg 42 420 0 0 = (314544198591485509,309483715078156257,true)) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r42z0 : PLift (pass pos neg 42 420 2940 3884677673618 981675034044 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem all42 : ∀ j, 2 ≤ j → (goalAt 42 j:ℝ) ≤ pot table 42 j := by
  have a0 := initial table 42
  have a1 : checked (pot table 42) 42 420 5060483513329252 := cover table cert s42z0.down (by decide) a0
  have b0 := to_band (b := 3884677673618) a1 (by decide)
  have b1 := keep table cert r42z0.down b0
  exact establish table (h := 3360) (by decide) (by decide) l42 e42 (by decide) b1.1

set_option maxHeartbeats 0 in
private def e60a0 : PLift (total (err table 60) 401 = 108495538060546) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem e60 : budget table 60 = 108495538060546 :=
  e60a0.down
set_option maxHeartbeats 0 in
private def l60a0 : PLift (total ((fun q => mu table 60 q * logLo q)) 400 = 311982957742319592150762452826) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem l60 : lower table 60 = 311982957742319592150762452826 :=
  l60a0.down

set_option maxHeartbeats 0 in
private def s60z0 : PLift (scan pos neg 60 420 0 0 = (267865221063329165,262824334561281992,true)) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem all60 : ∀ j, 2 ≤ j → (goalAt 60 j:ℝ) ≤ pot table 60 j := by
  have a0 := initial table 60
  have a1 : checked (pot table 60) 60 420 5040886502047173 := cover table cert s60z0.down (by decide) a0
  have b0 := to_band (b := 0) a1 (by decide)
  exact establish table (h := 420) (by decide) (by decide) l60 e60 (by decide) b0.1

set_option maxHeartbeats 0 in
private def e70a0 : PLift (total (err table 70) 401 = 3617352534267092) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem e70 : budget table 70 = 3617352534267092 :=
  e70a0.down
set_option maxHeartbeats 0 in
private def l70a0 : PLift (total ((fun q => mu table 70 q * logLo q)) 400 = 271895270222837694735511374024) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem l70 : lower table 70 = 271895270222837694735511374024 :=
  l70a0.down

set_option maxHeartbeats 0 in
private def s70z0 : PLift (scan pos neg 70 420 0 0 = (315346162853503778,310230236139678032,true)) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r70z0 : PLift (pass pos neg 70 420 2100 9947363610805 11311380491536 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r70z1 : PLift (pass pos neg 70 2520 1680 11311380491536 19407069437807 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem all70 : ∀ j, 2 ≤ j → (goalAt 70 j:ℝ) ≤ pot table 70 j := by
  have a0 := initial table 70
  have a1 : checked (pot table 70) 70 420 5115926713825746 := cover table cert s70z0.down (by decide) a0
  have b0 := to_band (b := 9947363610805) a1 (by decide)
  have b1 := keep table cert r70z0.down b0
  have b2 := keep table cert r70z1.down b1
  exact establish table (h := 4200) (by decide) (by decide) l70 e70 (by decide) b2.1

set_option maxHeartbeats 0 in
private def e84a0 : PLift (total (err table 84) 401 = 330322374126070) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem e84 : budget table 84 = 330322374126070 :=
  e84a0.down
set_option maxHeartbeats 0 in
private def l84a0 : PLift (total ((fun q => mu table 84 q * logLo q)) 400 = 222866087368908911701450640926) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem l84 : lower table 84 = 222866087368908911701450640926 :=
  l84a0.down

set_option maxHeartbeats 0 in
private def s84z0 : PLift (scan pos neg 84 420 0 0 = (350305445330328488,345264558828281314,true)) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r84z0 : PLift (pass pos neg 84 420 420 970973540980 1404598679699 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem all84 : ∀ j, 2 ≤ j → (goalAt 84 j:ℝ) ≤ pot table 84 j := by
  have a0 := initial table 84
  have a1 : checked (pot table 84) 84 420 5040886502047174 := cover table cert s84z0.down (by decide) a0
  have b0 := to_band (b := 970973540980) a1 (by decide)
  have b1 := keep table cert r84z0.down b0
  exact establish table (h := 840) (by decide) (by decide) l84 e84 (by decide) b1.1

set_option maxHeartbeats 0 in
private def e105a0 : PLift (total (err table 105) 401 = 1087410662862828) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem e105 : budget table 105 = 1087410662862828 :=
  e105a0.down
set_option maxHeartbeats 0 in
private def l105a0 : PLift (total ((fun q => mu table 105 q * logLo q)) 400 = 167451574959798531140075483700) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem l105 : lower table 105 = 167451574959798531140075483700 :=
  l105a0.down

set_option maxHeartbeats 0 in
private def s105z0 : PLift (scan pos neg 105 420 0 0 = (337670701342663909,332943661266518465,true)) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r105z0 : PLift (pass pos neg 105 420 2100 7026066756380 5465211196726 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r105z1 : PLift (pass pos neg 105 2520 2100 5465211196726 3706086790597 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem all105 : ∀ j, 2 ≤ j → (goalAt 105 j:ℝ) ≤ pot table 105 j := by
  have a0 := initial table 105
  have a1 : checked (pot table 105) 105 420 4727040076145444 := cover table cert s105z0.down (by decide) a0
  have b0 := to_band (b := 7026066756380) a1 (by decide)
  have b1 := keep table cert r105z0.down b0
  have b2 := keep table cert r105z1.down b1
  exact establish table (h := 4620) (by decide) (by decide) l105 e105 (by decide) b2.1

set_option maxHeartbeats 0 in
private def e140a0 : PLift (total (err table 140) 401 = 319441008208942) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem e140 : budget table 140 = 319441008208942 :=
  e140a0.down
set_option maxHeartbeats 0 in
private def l140a0 : PLift (total ((fun q => mu table 140 q * logLo q)) 400 = 133099134331531482251876510510) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem l140 : lower table 140 = 133099134331531482251876510510 :=
  l140a0.down

set_option maxHeartbeats 0 in
private def s140z0 : PLift (scan pos neg 140 420 0 0 = (356559351380525400,351542084629222239,true)) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r140z0 : PLift (pass pos neg 140 420 420 1218268836722 1410539409914 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem all140 : ∀ j, 2 ≤ j → (goalAt 140 j:ℝ) ≤ pot table 140 j := by
  have a0 := initial table 140
  have a1 : checked (pot table 140) 140 420 5017266751303161 := cover table cert s140z0.down (by decide) a0
  have b0 := to_band (b := 1218268836722) a1 (by decide)
  have b1 := keep table cert r140z0.down b0
  exact establish table (h := 840) (by decide) (by decide) l140 e140 (by decide) b1.1

set_option maxHeartbeats 0 in
private def e210a0 : PLift (total (err table 210) 401 = 178774988922432) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem e210 : budget table 210 = 178774988922432 :=
  e210a0.down
set_option maxHeartbeats 0 in
private def l210a0 : PLift (total ((fun q => mu table 210 q * logLo q)) 400 = 89302598163979659625652817946) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem l210 : lower table 210 = 89302598163979659625652817946 :=
  l210a0.down

set_option maxHeartbeats 0 in
private def s210z0 : PLift (scan pos neg 210 420 0 0 = (527170811918562799,522121758603395589,true)) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
private def r210z0 : PLift (pass pos neg 210 420 420 1057468184657 1277071700037 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem all210 : ∀ j, 2 ≤ j → (goalAt 210 j:ℝ) ≤ pot table 210 j := by
  have a0 := initial table 210
  have a1 : checked (pot table 210) 210 420 5049053315167210 := cover table cert s210z0.down (by decide) a0
  have b0 := to_band (b := 1057468184657) a1 (by decide)
  have b1 := keep table cert r210z0.down b0
  exact establish table (h := 840) (by decide) (by decide) l210 e210 (by decide) b1.1

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem verified : ∀ d, d ∣ 420 → ∀ j, 2 ≤ j → (goalAt d j:ℝ) ≤ pot table d j := by
  intro d hd
  have h : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 10 ∨ d = 12 ∨ d = 14 ∨ d = 15 ∨ d = 20 ∨ d = 21 ∨ d = 28 ∨ d = 30 ∨ d = 35 ∨ d = 42 ∨ d = 60 ∨ d = 70 ∨ d = 84 ∨ d = 105 ∨ d = 140 ∨ d = 210 ∨ d = 420 := by
    have ht := Nat.le_of_dvd (by decide : 0 < 420) hd
    have H : ∀ i : Fin 421, i.val ∣ 420 → i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 10 ∨ i.val = 12 ∨ i.val = 14 ∨ i.val = 15 ∨ i.val = 20 ∨ i.val = 21 ∨ i.val = 28 ∨ i.val = 30 ∨ i.val = 35 ∨ i.val = 42 ∨ i.val = 60 ∨ i.val = 70 ∨ i.val = 84 ∨ i.val = 105 ∨ i.val = 140 ∨ i.val = 210 ∨ i.val = 420 := by decide +kernel
    exact H ⟨d,by omega⟩ hd
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact all1
  · exact all2
  · exact all3
  · exact all4
  · exact all5
  · exact all6
  · exact all7
  · exact all10
  · exact all12
  · exact all14
  · exact all15
  · exact all20
  · exact all21
  · exact all28
  · exact all30
  · exact all35
  · exact all42
  · exact all60
  · exact all70
  · exact all84
  · exact all105
  · exact all140
  · exact all210
  · exact all420

private theorem buf_ok : ∀ q, 4 ≤ q → q < 16 → buffer ≤ digit (table 1) q := by
  have h : ∀ q : Fin 16, 4 ≤ q.val → buffer ≤ digit (table 1) q.val := by decide +kernel
  exact fun q hq hq' => h ⟨q,hq'⟩ hq

private theorem result : OMA.R_Erdos542_erdos_542_variants_only_two_R3_H4_R2.H3 :=
  conclude table verified l1 u1 e1 (by decide) buf_ok

end Tail420

theorem OMA.solution : OMA.R_Erdos542_erdos_542_variants_only_two_R3_H4_R2.H3 := Tail420.result
