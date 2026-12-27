import OMAReductions.R_oeis_a237496_R1_H2_R1

-- Step oeis-a237496.R1.H2.R1.H1
-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A237496 (Zhi-Wei Sun)
-- Credit: @JeremyDevs (statement), @dtcrb and @sbkoth (prime-counting reductions)

/-!
The sharp constant on the stated prime interval is
log 24137 − 24137/2688. Prove the maximizer is unique without evaluating
a logarithm in the scan. For c = π(p), certify

  p/24137 < (1 + (p/c − 24137/2688)/128)^128

away from the maximizer. The logarithmic tangent inequality then suffices.
The prime counts at block boundaries are linked by checked counts, starting
at zero. No supplied table of counts or of primes is taken on trust.
-/

namespace PrimeWindow237496

def trial : List ℕ :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,
   103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,
   211,223,227,229,233,239,241]

def isP (p : ℕ) : Bool :=
  if p < 247 then decide (Nat.Prime p) else trial.all (fun d => p % d != 0)

def good (p c : ℕ) : Bool :=
  if p < 5393 then true else
    decide (0 < c) &&
    (if p = 24137 then decide (c = 2688) else
       decide (p * (344064*c)^128 < 24137 * (319927*c + 2688*p)^128))

def run : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, c, target => decide (c = target)
  | m+1, p, c, target =>
    if isP p then good p (c+1) && run m (p+1) (c+1) target
    else run m (p+1) c target

def boundary (i : ℕ) := (
  [0, 168, 303, 430, 550, 669, 783, 900, 1007, 1117, 1229, 1335, 1438, 1547, 1652, 1754, 1862, 1960, 2064, 2158, 2262, 2360, 2464, 2564, 2668, 2762, 2860, 2961, 3055, 3153, 3245, 3340, 3432, 3538, 3638, 3732, 3824, 3923, 4017, 4107, 4203, 4291, 4392, 4494, 4579, 4675, 4761, 4851, 4946, 5035, 5133, 5222, 5319, 5408, 5500, 5590, 5683, 5782, 5873, 5963, 6057, 6145] : List ℕ).getD i 0

def block (i : ℕ) : Bool := run 1000 (1000*i) (boundary i) (boundary (i+1))

theorem isP_correct (n : ℕ) (hn : n < 61000) : isP n = true ↔ n.Prime := by
  unfold isP
  split
  · exact decide_eq_true_iff
  · rename_i big
    rw [List.all_eq_true]
    constructor
    · intro h
      by_contra bad
      have hsq := Nat.minFac_sq_le_self (show 0 < n by omega) bad
      have bd : n.minFac < 247 := by
        by_contra! hh
        have : 247^2 ≤ n.minFac^2 := Nat.pow_le_pow_left hh _
        omega
      have tab : ∀ d : Fin 247, d.val.Prime → d.val ∈ trial := by decide +kernel
      have hm := tab ⟨n.minFac, bd⟩ (Nat.minFac_prime (by omega))
      have hn' := h n.minFac hm
      simp [Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)] at hn'
    · intro h d hd
      have valid : ∀ j ∈ trial, 2 ≤ j ∧ j < 247 := by decide +kernel
      obtain ⟨dl, dh⟩ := valid d hd
      exact bne_iff_ne.mpr fun he => Nat.prime_def_lt'.mp h |>.2 d dl (by omega)
        (Nat.dvd_of_mod_eq_zero he)

def Checked (n : ℕ) : Prop :=
  ∀ p < n, p.Prime → good p (Nat.primeCounting p) = true

theorem run_sound (m n c z : ℕ) (hn : n + m ≤ 61000) (hc : c = Nat.count Nat.Prime n)
    (initial : Checked n) (h : run m n c z = true) :
    z = Nat.count Nat.Prime (n+m) ∧ Checked (n+m) := by
  induction m generalizing n c with
  | zero =>
    rw [run, decide_eq_true_eq] at h
    exact ⟨h.symm.trans hc, initial⟩
  | succ m ih =>
    rw [run] at h
    rw [show n + (m+1) = n+1 + m by omega]
    split at h
    · rename_i hp
      have hp' := (isP_correct n (by omega)).mp hp
      rw [Bool.and_eq_true] at h
      have count : c+1 = Nat.count Nat.Prime (n+1) := by rw [Nat.count_succ, if_pos hp', hc]
      apply ih (n+1) (c+1) (by omega) count _ h.2
      intro p b pr
      rcases Nat.lt_succ_iff.mp b |>.eq_or_lt with rfl | lt
      · change good p (Nat.count Nat.Prime (p+1)) = true
        rw [← count]
        exact h.1
      exact initial p lt pr
    · rename_i hp
      have hp' : ¬n.Prime := fun hpr => hp ((isP_correct n (by omega)).mpr hpr)
      have count : c = Nat.count Nat.Prime (n+1) := by rw [Nat.count_succ, if_neg hp', hc, Nat.add_zero]
      apply ih (n+1) c (by omega) count _ h
      intro p b pr
      exact initial p (by have : p ≠ n := fun he => hp' (he ▸ pr); omega) pr

theorem checked (cert : ∀ i < 61, block i = true) : Checked 61000 := by
  have go (i : ℕ) (hi : i ≤ 61) :
      boundary i = Nat.count Nat.Prime (1000*i) ∧ Checked (1000*i) := by
    induction i with
    | zero => exact ⟨by decide +kernel, fun p hp => by omega⟩
    | succ i ih =>
      obtain ⟨hc,ok⟩ := ih (by omega)
      rw [Nat.mul_succ]
      exact run_sound 1000 (1000*i) _ _ (by omega) hc ok (cert i (by omega))
  exact (go 61 le_rfl).2

/-- Power test for a strictly smaller value of log p − p/c. -/
theorem compare (p c : ℕ) (hp : 5393 ≤ p) (hc : 0 < c)
    (h : p * (344064*c)^128 < 24137 * (319927*c + 2688*p)^128) :
    Real.log p - (p : ℝ)/c < Real.log 24137 - 24137/2688 := by
  have pp : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have pc : (0 : ℝ) < c := by exact_mod_cast hc
  let y := (319927*(c:ℝ) + 2688*p)/(344064*c)
  have py : 0 < y := by unfold y; positivity
  have e : (p:ℝ) / 24137 < y^128 := by
    unfold y
    rw [div_pow, div_lt_div_iff₀ (by norm_num) (by positivity)]
    rw [mul_comm _ (24137 : ℝ)]
    exact_mod_cast h
  have l := Real.log_lt_log (by positivity) e
  rw [Real.log_div pp.ne' (by norm_num), Real.log_pow] at l
  have t := Real.log_le_sub_one_of_pos py
  have eq : 128*(y-1) = (p : ℝ)/c - 24137/2688 := by
    unfold y
    field_simp
    ring
  norm_num at l
  linarith

/-- The tangent estimate for the single logarithm at the maximizer. -/
theorem constant_lt : Real.log 24137 - 24137/2688 < 111199/100000 := by
  let y : ℝ := 10000945945 / 10000000000
  have py : 0 < y := by unfold y; norm_num
  have test : (24137:ℕ) * 10000000000^4096 < 10000945945^4096 * 2^14 := by decide +kernel
  have e : (24137 : ℝ) / 2^14 < y^4096 := by
    unfold y
    rw [div_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast test
  have l := Real.log_lt_log (by positivity) e
  rw [Real.log_div (by norm_num) (by positivity), Real.log_pow, Real.log_pow] at l
  have t := Real.log_le_sub_one_of_pos py
  norm_num only [Nat.cast_ofNat] at l
  norm_num [y] at t
  linarith [Real.log_two_lt_d9]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem blocks0 : ∀ i : Fin 5, block (i.val+0) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem blocks5 : ∀ i : Fin 5, block (i.val+5) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem blocks10 : ∀ i : Fin 5, block (i.val+10) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem blocks15 : ∀ i : Fin 5, block (i.val+15) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem blocks20 : ∀ i : Fin 5, block (i.val+20) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem blocks25 : ∀ i : Fin 5, block (i.val+25) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem blocks30 : ∀ i : Fin 5, block (i.val+30) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem blocks35 : ∀ i : Fin 5, block (i.val+35) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem blocks40 : ∀ i : Fin 5, block (i.val+40) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem blocks45 : ∀ i : Fin 5, block (i.val+45) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem blocks50 : ∀ i : Fin 5, block (i.val+50) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem blocks55 : ∀ i : Fin 5, block (i.val+55) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem blocks60 : ∀ i : Fin 1, block (i.val+60) = true := by decide +kernel

theorem verified : Checked 61000 := by
  apply checked
  intro i hi
  by_cases h0 : i < 5
  · have h := blocks0 ⟨i-0, by omega⟩
    change block (i-0+0) = true at h
    rwa [show i-0+0 = i by omega] at h
  by_cases h5 : i < 10
  · have h := blocks5 ⟨i-5, by omega⟩
    change block (i-5+5) = true at h
    rwa [show i-5+5 = i by omega] at h
  by_cases h10 : i < 15
  · have h := blocks10 ⟨i-10, by omega⟩
    change block (i-10+10) = true at h
    rwa [show i-10+10 = i by omega] at h
  by_cases h15 : i < 20
  · have h := blocks15 ⟨i-15, by omega⟩
    change block (i-15+15) = true at h
    rwa [show i-15+15 = i by omega] at h
  by_cases h20 : i < 25
  · have h := blocks20 ⟨i-20, by omega⟩
    change block (i-20+20) = true at h
    rwa [show i-20+20 = i by omega] at h
  by_cases h25 : i < 30
  · have h := blocks25 ⟨i-25, by omega⟩
    change block (i-25+25) = true at h
    rwa [show i-25+25 = i by omega] at h
  by_cases h30 : i < 35
  · have h := blocks30 ⟨i-30, by omega⟩
    change block (i-30+30) = true at h
    rwa [show i-30+30 = i by omega] at h
  by_cases h35 : i < 40
  · have h := blocks35 ⟨i-35, by omega⟩
    change block (i-35+35) = true at h
    rwa [show i-35+35 = i by omega] at h
  by_cases h40 : i < 45
  · have h := blocks40 ⟨i-40, by omega⟩
    change block (i-40+40) = true at h
    rwa [show i-40+40 = i by omega] at h
  by_cases h45 : i < 50
  · have h := blocks45 ⟨i-45, by omega⟩
    change block (i-45+45) = true at h
    rwa [show i-45+45 = i by omega] at h
  by_cases h50 : i < 55
  · have h := blocks50 ⟨i-50, by omega⟩
    change block (i-50+50) = true at h
    rwa [show i-50+50 = i by omega] at h
  by_cases h55 : i < 60
  · have h := blocks55 ⟨i-55, by omega⟩
    change block (i-55+55) = true at h
    rwa [show i-55+55 = i by omega] at h
  have h := blocks60 ⟨i-60, by omega⟩
  change block (i-60+60) = true at h
  rwa [show i-60+60 = i by omega] at h

noncomputable def gap (p : ℕ) : ℝ :=
  Real.log p - (p:ℝ) / Nat.primeCounting p

theorem sharp :
    Nat.Prime 24137 ∧ Nat.primeCounting 24137 = 2688 ∧
    gap 24137 = Real.log 24137 - 24137/2688 ∧
    ∀ p : ℕ, 5393 ≤ p → p ≤ 60184 → p.Prime → p ≠ 24137 → gap p < gap 24137 := by
  have hp : Nat.Prime 24137 := (isP_correct 24137 (by decide)).mp (by decide +kernel)
  have h := verified 24137 (by decide) hp
  have hc : Nat.primeCounting 24137 = 2688 := by
    rw [good, if_neg (by decide), if_pos rfl, Bool.and_eq_true] at h
    exact of_decide_eq_true h.2
  have hg : gap 24137 = Real.log 24137 - 24137/2688 := by
    unfold gap
    rw [hc]
    norm_num
  refine ⟨hp,hc,hg,?_⟩
  intro p lo hi pr ne
  have hh := verified p (by omega) pr
  rw [good, if_neg (by omega), if_neg ne, Bool.and_eq_true] at hh
  rw [hg]
  exact compare p _ lo (of_decide_eq_true hh.1) (of_decide_eq_true hh.2)

theorem bound (p : ℕ) (lo : 5393 ≤ p) (hi : p ≤ 60184) (pr : p.Prime) :
    (Nat.primeCounting p : ℝ) ≤ (p : ℝ) / (Real.log (p : ℝ) - 139 / 125) := by
  obtain ⟨_,_,htop,h⟩ := sharp
  have g : gap p ≤ gap 24137 := by
    by_cases he : p = 24137
    · rw [he]
    · exact (h p lo hi pr he).le
  rw [htop] at g
  unfold gap at g
  have hlog : (0:ℝ) < Real.log p - 139 / 125 := by
    have hw : (4096:ℝ) ≤ p := by exact_mod_cast (by omega : 4096 ≤ p)
    have e := Real.log_le_log (by norm_num) hw
    rw [show (4096:ℝ) = 2^12 by norm_num, Real.log_pow] at e
    norm_num at e
    linarith [Real.log_two_gt_d9]
  have hc : (0:ℝ) < Nat.primeCounting p := by
    have hh := verified p (by omega) pr
    rw [good, if_neg (by omega), Bool.and_eq_true] at hh
    exact_mod_cast (of_decide_eq_true hh.1 : 0 < Nat.primeCounting p)
  rw [le_div_iff₀ hlog, mul_comm, ← le_div_iff₀ hc]
  linarith [constant_lt]

end PrimeWindow237496

theorem OMA.solution : OMA.R_oeis_a237496_R1_H2_R1.H1 :=
  PrimeWindow237496.bound
