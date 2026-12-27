import OMAReductions.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R1_H3_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
Moll's Gaussian products, the small-prime range up to n = 4095.
Lean proof by @mjkang-estrella. Source problem https://oeis.org/A105751
and https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66/FormalConjectures/OEIS/105751.lean .
The upper estimate was proposed by @arindale and split by @1-13rm0d
https://github.com/lefttosolve2/open-math-agents/pull/262345
and @walterreade https://lefttosolve.com/r/137881 .

Credit for the exceptions goes to @shayan621993 and the discussion at
https://github.com/lefttosolve2/open-math-agents/issues/249402 .
See @ksepehr's earlier Lean classification up to 1000 (wiki fcc95aee7c1d20c3609b)
and the notes by @para1lel and @Falcury at
https://lefttosolve.com/p/OeisA105751.conjecture.variants.moll_p_mod_4_eq_1.R1.H3.R1.H1.R1.H1.R1.H1 .
Here we extend this finite result, using an independently written proof with a
factorial sieve and exact Gaussian recursion. For each candidate we check one
nondivisibility. The short power ladder only has to underestimate the logarithm.
The two exceptions attain excess 3 and 14 respectively, and there are no more
up to 4095. This proves the registered 301..1000 window while leaving the
asymptotic question open. The uncorrected claim for the full 0..1000 range fails.
-/

namespace MollWindow
def candidates : List ℕ :=
  ((List.range 4097).filter fun p => Nat.beq (p % 4) 1 &&
    (bif Nat.blt p 65 then decide p.Prime else Nat.beq (Nat.gcd p (64).factorial) 1))

lemma coverage (p : ℕ) (hn : p < 4097) (h4 : p % 4 = 1) (hp : p.Prime) : p ∈ candidates := by
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr hn, ?_⟩
  rw [h4]; simp only [Bool.and_eq_true]; refine ⟨rfl, ?_⟩
  cases h : Nat.blt p 65 with
  | true => exact decide_eq_true hp
  | false =>
    have hlt : 64 < p := by
      have hnp : ¬p < 65 := fun hv => Bool.false_ne_true (h.symm.trans (Nat.blt_eq.mpr hv))
      omega
    have co : Nat.Coprime p (64).factorial := hp.coprime_iff_not_dvd.mpr (mt (hp.dvd_factorial).mp (not_le.mpr hlt))
    change Nat.beq (Nat.gcd p (64).factorial) 1 = true
    rw [co.gcd_eq_one];rfl
def approx (n p : ℕ) : ℕ :=
  bif Nat.blt (n+1) (p*p) then 1 else
  bif Nat.blt (n+1) (p^3) then 2 else
  bif Nat.blt (n+1) (p^4) then 3 else
  bif Nat.blt (n+1) (p^5) then 4 else 5

def next (k : ℕ) (z : ℤ × ℤ) : ℤ × ℤ := (z.1 - k*z.2, z.2 + k*z.1)

def point : ℕ → ℤ × ℤ
  | 0 => (1,0)
  | n+1 => next (n+1) (point n)

def correction (n p : ℕ) : ℕ :=
  bif Nat.beq p 13 then bif Nat.beq n 117 then 3 else bif Nat.beq n 154 then 14 else 0 else 0

def cap (n p : ℕ) := (n + correction n p) / (p-1) + approx n p + 1

def test (n m p : ℕ) : Bool :=
  Nat.blt (n+1) p || !Nat.beq (Nat.mod m (Nat.pow p (cap n p + 1))) 0

def row (n : ℕ) (z : ℤ × ℤ) : Bool :=
  candidates.all (test n z.2.natAbs)

def scan : ℕ → ℕ → ℤ × ℤ → Bool
  | 0, _, _ => true
  | len+1, n, z => row n z && scan len (n+1) (next (n+1) z)
lemma lower (n p : ℕ) (hp : p.Prime) (hpn : p ≤ n+1) : approx n p ≤ Nat.log p (n+1) := by
  apply Nat.le_log_of_pow_le hp.one_lt
  unfold approx
  simp only [Bool.cond_eq_ite, Nat.blt_eq, ← pow_two]
  split_ifs <;> first | simpa using hpn | omega

open Complex
lemma complex_point (n : ℕ) :
    (∏ k ∈ Finset.range (n+1), (1 + (k:ℂ) * I)) =
    ((point n).1 : ℂ) + ((point n).2 : ℂ) * I := by
  induction n with
  | zero => simp [point]
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, point, next]
    push_cast
    linear_combination ((point n).2 : ℂ) * ((n:ℂ)+1) * Complex.I_sq

lemma value (n : ℕ) : OeisA105751.a n = (point n).2 := by
  unfold OeisA105751.a
  dsimp only
  rw [complex_point]
  simp

lemma row_ok (n p : ℕ) (hn : n ≤ 4095) (hp : p.Prime) (h4 : p % 4 = 1) (hpn : p ≤ n+1)
    (h : row n (point n) = true) : padicValInt p (OeisA105751.a n) ≤ cap n p := by
  have ht := List.all_eq_true.mp h p (coverage p (by omega) h4 hp)
  have hnz : ¬ p^(cap n p+1) ∣ (point n).2.natAbs := by
    intro hd
    have hmod := Nat.mod_eq_zero_of_dvd hd
    have bad : Nat.blt (n+1) p = false := by
      exact Bool.eq_false_iff.mpr fun he => (not_lt_of_ge hpn) (Nat.blt_eq.mp he)
    unfold test at ht
    change (Nat.blt (n+1) p || !Nat.beq ((point n).2.natAbs % p^(cap n p+1)) 0) = true at ht
    rw [bad, hmod] at ht
    exact Bool.false_ne_true ht
  rw [value]
  by_contra! hv
  have hd : (p:ℤ)^(cap n p+1) ∣ (point n).2 :=
    (padicValInt_dvd_iff_of_ne_one hp.ne_one _ _).mpr (Or.inr hv)
  exact hnz (by simpa using Int.natAbs_dvd_natAbs.mpr hd)

lemma scan_ok (len k n : ℕ) (h : scan len k (point k) = true) (hk : k ≤ n)
    (ht : n < k+len) : row n (point n) = true := by
  induction len generalizing k with
  | zero => omega
  | succ len ih =>
    rw [scan, Bool.and_eq_true] at h
    by_cases he : k = n
    · exact he ▸ h.1
    exact ih (k+1) h.2 (by omega) (by omega)

theorem measured (n p : ℕ) (hn : n ≤ 4095) (hp : p.Prime) (h4 : p % 4 = 1) (hpn : p ≤ n+1)
    (h : row n (point n) = true) :
    (p - 1) * padicValInt p (OeisA105751.a n) ≤
      n + (p - 1) * (Nat.log p (n + 1) + 1) + correction n p := by
  have hv := Nat.mul_le_mul_left (p-1) (row_ok n p hn hp h4 hpn h)
  have hdiv := Nat.mul_div_le (n + correction n p) (p-1)
  have hlow := Nat.mul_le_mul_left (p-1) (lower n p hp hpn)
  rw [cap, Nat.mul_add, Nat.mul_add] at hv
  rw [Nat.mul_add (p-1) (Nat.log p _)]
  omega

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
lemma check4 : scan 252 4 (point 4) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
lemma check256 : scan 256 256 (point 256) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
lemma check512 : scan 256 512 (point 512) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
lemma check768 : scan 256 768 (point 768) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
lemma check1024 : scan 256 1024 (point 1024) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
lemma check1280 : scan 256 1280 (point 1280) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
lemma check1536 : scan 256 1536 (point 1536) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
lemma check1792 : scan 256 1792 (point 1792) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
lemma check2048 : scan 256 2048 (point 2048) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
lemma check2304 : scan 256 2304 (point 2304) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
lemma check2560 : scan 256 2560 (point 2560) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
lemma check2816 : scan 256 2816 (point 2816) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
lemma check3072 : scan 256 3072 (point 3072) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
lemma check3328 : scan 256 3328 (point 3328) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
lemma check3584 : scan 256 3584 (point 3584) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
lemma check3840 : scan 256 3840 (point 3840) = true := by decide +kernel

lemma certificate (n : ℕ) (hl : 4 ≤ n) (hn : n ≤ 4095) : row n (point n) = true := by
  by_cases h256 : n < 256
  · exact scan_ok _ _ _ check4 (by omega) (by omega)
  by_cases h512 : n < 512
  · exact scan_ok _ _ _ check256 (by omega) (by omega)
  by_cases h768 : n < 768
  · exact scan_ok _ _ _ check512 (by omega) (by omega)
  by_cases h1024 : n < 1024
  · exact scan_ok _ _ _ check768 (by omega) (by omega)
  by_cases h1280 : n < 1280
  · exact scan_ok _ _ _ check1024 (by omega) (by omega)
  by_cases h1536 : n < 1536
  · exact scan_ok _ _ _ check1280 (by omega) (by omega)
  by_cases h1792 : n < 1792
  · exact scan_ok _ _ _ check1536 (by omega) (by omega)
  by_cases h2048 : n < 2048
  · exact scan_ok _ _ _ check1792 (by omega) (by omega)
  by_cases h2304 : n < 2304
  · exact scan_ok _ _ _ check2048 (by omega) (by omega)
  by_cases h2560 : n < 2560
  · exact scan_ok _ _ _ check2304 (by omega) (by omega)
  by_cases h2816 : n < 2816
  · exact scan_ok _ _ _ check2560 (by omega) (by omega)
  by_cases h3072 : n < 3072
  · exact scan_ok _ _ _ check2816 (by omega) (by omega)
  by_cases h3328 : n < 3328
  · exact scan_ok _ _ _ check3072 (by omega) (by omega)
  by_cases h3584 : n < 3584
  · exact scan_ok _ _ _ check3328 (by omega) (by omega)
  by_cases h3840 : n < 3840
  · exact scan_ok _ _ _ check3584 (by omega) (by omega)
  exact scan_ok _ _ _ check3840 (by omega) (by omega)
theorem estimate (n p : ℕ) (hn : n ≤ 4095) (hp : p.Prime) (h4 : p % 4 = 1) (hpn : p ≤ n+1) :
    (p - 1) * padicValInt p (OeisA105751.a n) ≤
      n + (p - 1) * (Nat.log p (n + 1) + 1) + correction n p := by
  apply measured n p hn hp h4 hpn
  exact certificate n (by have := hp.two_le; omega) hn

lemma corr_zero (n p : ℕ) (hh : n ≠ 117) (hj : n ≠ 154) : correction n p = 0 := by
  unfold correction
  simp [Bool.cond_eq_ite, Nat.beq_eq, hh, hj]

lemma lower_witness (n k : ℕ) (hd : (13:ℤ)^k ∣ (point n).2) (hnz : (point n).2 ≠ 0) :
    k ≤ padicValInt 13 (OeisA105751.a n) := by
  rw [value]
  exact ((padicValInt_dvd_iff_of_ne_one (by decide : (13:ℕ) ≠ 1) _ _).mp hd).resolve_left hnz

lemma first_witness : 12 ≤ padicValInt 13 (OeisA105751.a 117) :=
  lower_witness 117 12 (by decide +kernel) (by decide +kernel)

lemma second_witness : 16 ≤ padicValInt 13 (OeisA105751.a 154) :=
  lower_witness 154 16 (by decide +kernel) (by decide +kernel)

theorem exact_excess (n p : ℕ) (hn : n ≤ 4095) (hp : p.Prime) (h4 : p % 4 = 1)
    (hpn : p ≤ n+1) :
    (p - 1) * padicValInt p (OeisA105751.a n) -
      (n + (p - 1) * (Nat.log p (n + 1) + 1)) = correction n p := by
  have ub := estimate n p hn hp h4 hpn
  have aux : correction n p ≤ (p - 1) * padicValInt p (OeisA105751.a n) -
      (n + (p - 1) * (Nat.log p (n + 1) + 1)) := by
    by_cases h : p = 13
    · subst p
      by_cases h : n = 117
      · subst n
        rw [show Nat.log 13 (117 + 1) = 1 by decide, show correction 117 13 = 3 by decide]
        have := first_witness
        omega
      by_cases g : n = 154
      · subst n
        rw [show Nat.log 13 (154 + 1) = 1 by decide, show correction 154 13 = 14 by decide]
        have := second_witness
        omega
      rw [corr_zero n 13 h g]
      omega
    simp [correction, Bool.cond_eq_ite, Nat.beq_eq, h]
  omega

end MollWindow

theorem OMA.solution : OMA.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro n hn hn' p hp h4 hpn
  have h := MollWindow.estimate n p (by omega) hp h4 hpn
  rw [MollWindow.corr_zero n p (by omega) (by omega), Nat.add_zero] at h
  exact h
