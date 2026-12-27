import OMAReductions.R_oeis_a350072_R1_H1_R1

-- Step oeis-a350072.R1.H1.R1.H1
-- Credit: @Falcury
-- For primes p ≤ 100000, the only adjacent square divisibility is at p=53.
-- No cube divides. This excludes every positive power of each p in A350072.
-- Also covers every prime base for e at most eight, or whenever the\n-- next prime is within 22, with no bound on e in the latter case.\n-- Uses the geometric-sum and next-prime lemmas of the parent reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a350072.R1.lean
-- Credit: @yuka30240
namespace Adjacent
open Finset OMA.S_oeis_a350072 OMA.R_oeis_a350072_R1
def pr (p : ℕ) := if p ≤ 320 then decide p.Prime
  else decide (p < 102400 ∧ p.Coprime (Nat.factorial 320))
theorem pr_sound (p : ℕ) (h : pr p = true) : p.Prime := by
  unfold pr at h
  split at h
  · exact of_decide_eq_true h
  obtain ⟨hl, hc⟩ := of_decide_eq_true h
  by_contra hn
  have hs := Nat.minFac_sq_le_self (show 0 < p by omega) hn
  have hp := Nat.minFac_prime (show p ≠ 1 by omega)
  have he : p.minFac ≤ 320 := by nlinarith
  have hd := Nat.dvd_gcd (Nat.minFac_dvd p) (Nat.dvd_factorial hp.pos he)
  rw [hc.gcd_eq_one] at hd
  exact hp.ne_one (Nat.eq_one_of_dvd_one hd)

theorem pr_iff {p : ℕ} (h : p < 102400) : pr p = true ↔ p.Prime := by
  refine ⟨pr_sound _,fun hp => ?_⟩
  unfold pr
  split
  · exact decide_eq_true hp
  · exact decide_eq_true ⟨h,hp.coprime_iff_not_dvd.mpr fun hd => by
      have := hp.dvd_factorial.mp hd
      omega⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a033933.R1.H2.R1.lean
-- Credit: @Falcury
/-- Radix sixteen powering with modular reductions and a bound on the exponent bit length. -/
def power (p a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | f+1, e =>
    if e = 0 then 1 else
      (power p a f (e/16) ^ 16 % p) * (a ^ (e%16)) % p

theorem power_correct (p a f e : ℕ) (h : e < 16^f) :
    (power p a f e : ZMod p) = (a : ZMod p)^e := by
  induction f generalizing e with
  | zero =>
    have : e = 0 := by simpa using h
    simp [this,power]
  | succ f ih =>
    rw [pow_succ] at h
    have hh := ih (e/16) (by omega)
    by_cases hz : e = 0
    · simp [power,hz]
    · simp only [power,if_neg hz,ZMod.natCast_mod,Nat.cast_mul,Nat.cast_pow,hh,← pow_mul,← pow_add]
      congr 1
      omega

def passes (p a f e : ℕ) : Bool := power p a f e % p == 1 % p

theorem passes_iff (p a f e : ℕ) (he : e < 16^f) :
    passes p a f e = true ↔ (a : ZMod p)^e = 1 := by
  rw [← power_correct p a f e he]
  simpa only [passes, beq_iff_eq, Nat.cast_one] using
    (ZMod.natCast_eq_natCast_iff' (power p a f e) 1 p).symm


lemma step {p : ℕ} (h : 0 < p) :
    nextPrime (p-1) = if p.Prime then p else nextPrime p := by
  obtain ⟨hl,hr⟩ := next_spec (p-1)
  split
  · exact le_antisymm (next_le (by omega) ‹p.Prime›) (by omega)
  · have hs : p ≠ nextPrime (p-1) := fun he => ‹¬ p.Prime› (he.symm ▸ hr : p.Prime)
    exact le_antisymm (next_le (by have := (next_spec p).1; omega) (next_spec p).2)
      (next_le (by omega) hr)

def Wie (p e : ℕ) := nextPrime p ^ e ∣ p ^ (nextPrime p - 1) - 1
def Safe (p : ℕ) := ¬ Wie p 3 ∧ (Wie p 2 ↔ p = 53)

lemma good (p q : ℕ) (hp : p.Prime) (hq : nextPrime p = q)
    (hu : q ≤ 102400)
    (hh : (if p = 53 then true else !passes (q^2) p 5 (q-1)) = true) : Safe p := by
  by_cases h : p = 53
  · subst p
    have he : nextPrime 53 = 59 := next_value (by decide) (by decide) (by decide)
    unfold Safe Wie
    rw [he]
    decide +kernel
  · rw [if_neg h] at hh
    have h2 : ¬ Wie p 2 := by
      unfold Wie
      rw [hq]
      intro hd
      have hm := (Nat.modEq_iff_dvd' (Nat.one_le_pow (q-1) p hp.pos)).mpr hd
      have hk : (p : ZMod (q^2)) ^ (q-1) = 1 := by
        simpa using (ZMod.natCast_eq_natCast_iff' (p^(q-1)) 1 (q^2)).mpr hm.symm
      have hx := (passes_iff (q^2) p 5 (q-1) (by omega)).mpr hk
      simp [hx] at hh
    exact ⟨fun h3 => h2 ((pow_dvd_pow _ (by decide : 2 ≤ 3)).trans h3),iff_of_false h2 h⟩

def walk : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | t+1, p, q =>
    if pr p then (if p = 53 then true else !passes (q^2) p 5 (q-1)) &&
      walk t (p-1) p
    else walk t (p-1) q

def Segment (l h : ℕ) := ∀ p : ℕ, l ≤ p → p < h → p.Prime → Safe p
lemma walk_sound (t p q : ℕ) (ht : t ≤ p) (h : nextPrime p = q) (hb : q ≤ 102400)
    (hw : walk t p q = true) : Segment (p+1-t) (p+1) := by
  induction t generalizing p q with
  | zero =>
    intro x h1 h2
    omega
  | succ t ih =>
    have hp := (next_spec p).1
    rw [h] at hp
    have hv := pr_iff (show p < 102400 by omega)
    have he := step (show 0 < p by omega)
    intro x h1 h2 hx
    rw [walk] at hw
    by_cases hm : p.Prime
    · rw [if_pos (hv.mpr hm),Bool.and_eq_true] at hw
      rw [if_pos hm] at he
      by_cases hxp : x = p
      · exact hxp.symm ▸ good p q hm h hb hw.1
      · exact ih (p-1) p (by omega) he (by omega) hw.2 x (by omega) (by omega) hx
    · rw [if_neg (mt hv.mp hm)] at hw
      rw [if_neg hm,h] at he
      have : x ≠ p := fun e => hm (e ▸ hx)
      exact ih (p-1) q (by omega) he hb hw x (by omega) (by omega) hx

theorem block (l q : ℕ) (hl : 1 ≤ l) (hlt : l < q) (hu : q ≤ 102400)
    (a : pr q = true) (b : walk (q-l) (q-1) q = true) : Segment l q := by
  have he := step (show 0 < q by omega)
  rw [if_pos (pr_sound _ a)] at he
  have hg := walk_sound (q-l) (q-1) q (by omega) he hu b
  intro p h1 h2
  exact hg p (by omega) (by omega)

theorem glue {a b c : ℕ} (x : Segment a b) (y : Segment b c) : Segment a c := by
  intro p hl hu
  by_cases hm : p < b
  · exact x p hl hm
  · exact y p (by omega) hu

/-- For any length at least three, a geometric sum in base p dividing
a power of the next prime would force cubic divisibility. -/
theorem obstruction (p r k : ℕ) (hp : p.Prime) (hr : 3 ≤ r)
    (hd : (∑ j ∈ range r, p ^ j) ∣ nextPrime p ^ k) : Wie p 3 := by
  obtain ⟨hl, hq⟩ := next_spec p
  obtain ⟨hpr,hord⟩ := prime_length hp.one_lt hl hq (by omega : 1 < r) hd
  obtain ⟨b, -, hb⟩ := (Nat.dvd_prime_pow hq).mp hd
  obtain ⟨s,hs,hps,hs2⟩ := Nat.exists_prime_lt_and_le_two_mul p hp.ne_zero
  have hbound : nextPrime p ≤ 2*p := (next_le hps hs).trans hs2
  have hb2 : 2 ≤ b := by
    by_contra! h
    have hsmall := Nat.pow_le_pow_right hq.pos (show b ≤ 1 by omega)
    rw [pow_one] at hsmall
    have hlow := geom_mono_length p hr
    rw [cubic_sum, hb] at hlow
    nlinarith [hp.two_le]
  have hr5 : 5 ≤ r := by
    by_contra! h
    interval_cases r
    · have hlt := geom_lt_succ_pow p 0 hp.one_lt
      change (∑ j ∈ range 3, p ^ j) < (p + 1) ^ 2 at hlt
      rw [hb] at hlt
      exact hlt.not_ge ((Nat.pow_le_pow_left hl _).trans (Nat.pow_le_pow_right hq.pos hb2))
    · exact (by decide : ¬ Nat.Prime 4) hpr
  have hb3 : 3 ≤ b := by
    by_contra! h
    have hsmall := Nat.pow_le_pow_right hq.pos (show b ≤ 2 by omega)
    have hsq : nextPrime p ≤ p ^ 2 := by nlinarith [hp.two_le]
    have hpow : nextPrime p ^ 2 ≤ p ^ 4 :=
      (Nat.pow_le_pow_left hsq 2).trans_eq (pow_mul p 2 2).symm
    have hlow := geom_mono_length p hr5
    rw [hb] at hlow
    have hsum : (∑ j ∈ range 5, p ^ j) ≤ p ^ 4 := hlow.trans (hsmall.trans hpow)
    rw [show 5 = 4+1 by decide, sum_range_succ] at hsum
    have hpos := geom_large hp.one_lt (show 1 < 4 by decide)
    omega
  apply dvd_trans (pow_dvd_pow (nextPrime p) hb3)
  apply dvd_trans _ (Nat.pow_sub_one_dvd_pow_sub_one p hord)
  rw [← hb, ← geom_sum_mul_of_one_le hp.one_le r]
  exact dvd_mul_right _ _

lemma local_sum {p : ℕ} (hp : p.Prime) (e : ℕ) (he : 0 < e) (ha : a (p ^ e) = 1) :
    (∑ j ∈ range (e*2+1), p ^ j) ∣ nextPrime p ^ (e*2) := by
  have hn : (p ^ e) ^ 2 ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hp.ne_zero)
  have hg := Nat.div_mul_cancel (Nat.gcd_dvd_left (ArithmeticFunction.sigma 1 ((p ^ e)^2))
    (shift ((p ^ e)^2)))
  unfold a at ha
  rw [ha,one_mul] at hg
  have hd := Nat.gcd_dvd_right (ArithmeticFunction.sigma 1 ((p ^ e)^2)) (shift ((p ^ e)^2))
  rw [hg, ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn,
    shift, ← pow_mul, Nat.primeFactors_pow p (by positivity : e*2 ≠ 0), hp.primeFactors,
    Nat.factorization_pow, hp.factorization] at hd
  simp only [prod_singleton, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_eq_same,
    mul_one] at hd
  exact hd

theorem no_prime_power {p : ℕ} (hp : p.Prime) (hs : ¬ Wie p 3)
    (e : ℕ) (he : 0 < e) : a (p ^ e) ≠ 1 :=
  fun ha => hs (obstruction p (e*2+1) (e*2) hp (by omega) (local_sum hp e he ha))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
theorem chunk2000 : Segment 2 2003 :=
  block _ _ (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
theorem chunk4000 : Segment 2003 4001 :=
  block _ _ (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
theorem chunk6000 : Segment 4001 6007 :=
  block _ _ (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
theorem chunk8000 : Segment 6007 8009 :=
  block _ _ (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
theorem chunk10000 : Segment 8009 10007 :=
  block _ _ (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
theorem chunk12000 : Segment 10007 12007 :=
  block _ _ (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
theorem chunk14000 : Segment 12007 14009 :=
  block _ _ (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
theorem chunk16000 : Segment 14009 16001 :=
  block _ _ (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
theorem chunk18000 : Segment 16001 18013 :=
  block _ _ (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
theorem chunk20000 : Segment 18013 20011 :=
  block _ _ (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
theorem chunk22000 : Segment 20011 22003 :=
  block _ _ (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
theorem chunk24000 : Segment 22003 24001 :=
  block _ _ (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
theorem chunk26000 : Segment 24001 26003 :=
  block _ _ (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
theorem chunk28000 : Segment 26003 28001 :=
  block _ _ (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
theorem chunk30000 : Segment 28001 30011 :=
  block _ _ (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
theorem chunk32000 : Segment 30011 32003 :=
  block _ _ (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
theorem chunk34000 : Segment 32003 34019 :=
  block _ _ (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
theorem chunk36000 : Segment 34019 36007 :=
  block _ _ (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
theorem chunk38000 : Segment 36007 38011 :=
  block _ _ (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
theorem chunk40000 : Segment 38011 40009 :=
  block _ _ (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
theorem chunk42000 : Segment 40009 42013 :=
  block _ _ (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
theorem chunk44000 : Segment 42013 44017 :=
  block _ _ (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
theorem chunk46000 : Segment 44017 46021 :=
  block _ _ (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
theorem chunk48000 : Segment 46021 48017 :=
  block _ _ (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
theorem chunk50000 : Segment 48017 50021 :=
  block _ _ (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
theorem chunk52000 : Segment 50021 52009 :=
  block _ _ (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
theorem chunk54000 : Segment 52009 54001 :=
  block _ _ (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
theorem chunk56000 : Segment 54001 56003 :=
  block _ _ (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
theorem chunk58000 : Segment 56003 58013 :=
  block _ _ (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
theorem chunk60000 : Segment 58013 60013 :=
  block _ _ (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
theorem chunk62000 : Segment 60013 62003 :=
  block _ _ (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
theorem chunk64000 : Segment 62003 64007 :=
  block _ _ (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
theorem chunk66000 : Segment 64007 66029 :=
  block _ _ (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
theorem chunk68000 : Segment 66029 68023 :=
  block _ _ (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
theorem chunk70000 : Segment 68023 70001 :=
  block _ _ (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
theorem chunk72000 : Segment 70001 72019 :=
  block _ _ (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
theorem chunk74000 : Segment 72019 74017 :=
  block _ _ (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
theorem chunk76000 : Segment 74017 76001 :=
  block _ _ (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
theorem chunk78000 : Segment 76001 78007 :=
  block _ _ (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
theorem chunk80000 : Segment 78007 80021 :=
  block _ _ (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
theorem chunk82000 : Segment 80021 82003 :=
  block _ _ (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
theorem chunk84000 : Segment 82003 84011 :=
  block _ _ (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
theorem chunk86000 : Segment 84011 86011 :=
  block _ _ (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
theorem chunk88000 : Segment 86011 88001 :=
  block _ _ (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
theorem chunk90000 : Segment 88001 90001 :=
  block _ _ (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
theorem chunk92000 : Segment 90001 92003 :=
  block _ _ (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
theorem chunk94000 : Segment 92003 94007 :=
  block _ _ (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
theorem chunk96000 : Segment 94007 96001 :=
  block _ _ (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
theorem chunk98000 : Segment 96001 98009 :=
  block _ _ (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
theorem chunk100000 : Segment 98009 100003 :=
  block _ _ (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem total : Segment 2 100003 :=
  (glue (glue (glue (glue (glue (glue chunk2000 chunk4000) (glue chunk6000 chunk8000)) (glue (glue chunk10000 chunk12000) (glue chunk14000 chunk16000))) (glue (glue (glue chunk18000 chunk20000) (glue chunk22000 chunk24000)) (glue (glue chunk26000 chunk28000) (glue chunk30000 chunk32000)))) (glue (glue (glue (glue chunk34000 chunk36000) (glue chunk38000 chunk40000)) (glue (glue chunk42000 chunk44000) (glue chunk46000 chunk48000))) (glue (glue (glue chunk50000 chunk52000) (glue chunk54000 chunk56000)) (glue (glue chunk58000 chunk60000) (glue chunk62000 chunk64000))))) (glue (glue (glue (glue (glue chunk66000 chunk68000) (glue chunk70000 chunk72000)) (glue (glue chunk74000 chunk76000) (glue chunk78000 chunk80000))) (glue (glue (glue chunk82000 chunk84000) (glue chunk86000 chunk88000)) (glue (glue chunk90000 chunk92000) (glue chunk94000 chunk96000)))) (glue chunk98000 chunk100000)))

theorem prime_powers {p : ℕ} (hp : p.Prime) (hb : p ≤ 100000) (e : ℕ) (he : 0 < e) :
    a (p ^ e) ≠ 1 :=
  no_prime_power hp (total p hp.two_le (by omega) hp).1 e he

theorem size_condition {p q b : ℕ} (hp : 0 < p) (hpq : p < q) (hb : 2*b ≤ q)
    (hpow : p^(b+1) < q^b) :
    (p : ℝ)^2 < Real.exp ((q : ℝ) * ((q - (p : ℝ)) / p)) := by
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp
  have he : (p : ℝ) < ((q : ℝ) / p)^b := by
    rw [div_pow, lt_div_iff₀ (by positivity), ← pow_succ']
    exact_mod_cast hpow
  have h1 : (1 : ℝ) ≤ (q : ℝ) / p := by
    rw [one_le_div hp0]
    exact_mod_cast hpq.le
  have hex : (q : ℝ) / p ≤ Real.exp ((q - (p : ℝ)) / p) := by
    convert Real.add_one_le_exp ((q - (p : ℝ)) / p) using 1
    field_simp
    ring
  calc
    (p : ℝ)^2 < (((q : ℝ) / p)^b)^2 := by gcongr
    _ = ((q : ℝ) / p)^(2*b) := by rw [← pow_mul, mul_comm b]
    _ ≤ ((q : ℝ) / p)^q := pow_le_pow_right₀ h1 hb
    _ ≤ (Real.exp ((q - (p : ℝ)) / p))^q := by gcongr
    _ = _ := (Real.exp_nat_mul _ _).symm

theorem wide_gap (p r k : ℕ) (hp : p.Prime) (hr : 3 ≤ r)
    (hd : (∑ j ∈ range r, p ^ j) ∣ nextPrime p ^ k) :
    (p : ℝ)^2 < Real.exp ((nextPrime p : ℝ) * ((nextPrime p - (p : ℝ)) / p)) := by
  obtain ⟨hl, hq⟩ := next_spec p
  obtain ⟨hpr,hord⟩ := prime_length hp.one_lt hl hq (by omega : 1 < r) hd
  obtain ⟨b, -, hb⟩ := (Nat.dvd_prime_pow hq).mp hd
  have hbu : b < r - 1 := by
    by_contra! h
    have hu := geom_lt_succ_pow p (r - 3) hp.one_lt
    rw [show r - 3 + 3 = r by omega, show r - 3 + 2 = r - 1 by omega, hb] at hu
    exact hu.not_ge ((Nat.pow_le_pow_left hl _).trans (Nat.pow_le_pow_right hq.pos h))
  have h2 := hp.two_le
  obtain ⟨d,hd'⟩ := hq.odd_of_ne_two (by omega)
  rw [hd',Nat.add_sub_cancel] at hord
  have hrd := (hpr.dvd_mul.mp hord).resolve_left (by
    intro ht
    have := Nat.le_of_dvd (by decide : 0 < 2) ht
    omega)
  have := Nat.le_of_dvd (by omega : 0 < d) hrd
  apply size_condition hp.pos hl (by omega : 2*b ≤ nextPrime p)
  apply lt_of_le_of_lt (Nat.pow_le_pow_right hp.pos (by omega : b+1 ≤ r-1))
  rw [← hb]
  conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ r),sum_range_succ]
  exact Nat.lt_add_of_pos_left (by have := geom_large hp.one_lt (show 1 < r-1 by omega); omega)

lemma close_pair {p q : ℕ} (hp : 100000 < p) (hpq : p < q) (hgap : q ≤ p + 22) :
    Real.exp ((q : ℝ) * ((q - (p : ℝ)) / p)) ≤ (p : ℝ)^2 := by
  have hp0 : (100000 : ℝ) < p := by exact_mod_cast hp
  have hq0 : (q : ℝ) ≤ p + 22 := by exact_mod_cast hgap
  have hlt : (p : ℝ) < q := by exact_mod_cast hpq
  have he : (q : ℝ) * ((q - (p : ℝ)) / p) ≤ 23 := by
    rw [← mul_div_assoc, div_le_iff₀ (by linarith : 0 < (p : ℝ))]
    nlinarith
  calc
    _ ≤ Real.exp 23 := Real.exp_le_exp.mpr he
    _ = Real.exp 1 ^ 23 := by simpa using Real.exp_nat_mul 1 23
    _ ≤ (2.719 : ℝ)^23 := by
      exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_one_lt_d9.le.trans (by norm_num)) _
    _ ≤ (100000 : ℝ)^2 := by norm_num
    _ ≤ (p : ℝ)^2 := by gcongr

/-- The gap hypothesis puts no upper bound on the prime or on the exponent. -/
theorem near {p : ℕ} (hp : p.Prime) (hg : nextPrime p ≤ p+22)
    (e : ℕ) (he : 0 < e) : a (p ^ e) ≠ 1 := by
  by_cases hb : p ≤ 100000
  · exact prime_powers hp hb e he
  intro ha
  have hw := wide_gap p (e*2+1) (e*2) hp (by omega) (local_sum hp e he ha)
  exact hw.not_ge (close_pair (by omega) (next_spec p).1 hg)

theorem low_exponent {p e : ℕ} (hp : p.Prime) (he : 0 < e)
    (hsize : 2^(2*e-1) ≤ p) : a (p^e) ≠ 1 := by
  intro ha
  have hd := local_sum hp e he ha
  obtain ⟨hl,hq⟩ := next_spec p
  obtain ⟨b, -, hb⟩ := (Nat.dvd_prime_pow hq).mp hd
  have hbu : b < e*2 := by
    by_contra! h
    have hu := geom_lt_succ_pow p (e*2-2) hp.one_lt
    rw [show e*2-2+3 = e*2+1 by omega, show e*2-2+2 = e*2 by omega, hb] at hu
    exact hu.not_ge ((Nat.pow_le_pow_left hl _).trans (Nat.pow_le_pow_right hq.pos h))
  obtain ⟨s,hs,hps,hs2⟩ := Nat.exists_prime_lt_and_le_two_mul p hp.ne_zero
  have hbound : nextPrime p ≤ 2*p := (next_le hps hs).trans hs2
  have hpow : nextPrime p ^ b ≤ p ^ (e*2) := calc
    _ ≤ (2*p)^b := Nat.pow_le_pow_left hbound _
    _ = 2^b * p^b := mul_pow _ _ _
    _ ≤ p * p^b := Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right (by decide : 0 < 2)
      (by omega : b ≤ 2*e-1)).trans hsize)
    _ = p^(b+1) := (pow_succ' _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right hp.pos hbu
  rw [← hb, sum_range_succ] at hpow
  have := geom_large hp.one_lt (by omega : 1 < e*2)
  omega

theorem small_exponents {p e : ℕ} (hp : p.Prime) (he : 0 < e)
    (hu : e ≤ 8) : a (p ^ e) ≠ 1 := by
  by_cases hb : p ≤ 100000
  · exact prime_powers hp hb e he
  · apply low_exponent hp he
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2*e-1 ≤ 15)).trans
      ((by decide : 2^15 ≤ 100000).trans (by omega))

end Adjacent

theorem OMA.solution : OMA.R_oeis_a350072_R1_H1_R1.H1 := by
  intro p r b hu hp _ _ _ _ _ _ h
  exact False.elim ((Adjacent.total p hp.two_le (by omega) hp).1 h)
