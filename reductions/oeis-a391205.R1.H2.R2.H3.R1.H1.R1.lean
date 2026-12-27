import OMAReductions.R_oeis_a391205_R1_H2_R2_H3_R1

/-!
A periodic carry test for the six sparse residues in OEIS A391205.
Source: https://oeis.org/A391205

Write q = 10^p. In the kth power of 2 + qt the carry out of the linear
term is floor(k 2^(k-1) t / q). For the next six digits we may first
replace t by s = t mod (10^6 q). A single integer c = floor(L s / q)
determines all fourteen carries for this representative, since every
k 2^(k-1) divides L = 738017280. The test only uses c and t mod 10^6.

For each of the six residues we also certify an interval of c in which
one fixed exponent forces a seven. The exclusions recur in every period,
even when the full linear coefficient is arbitrarily large.
-/

namespace OMA.R_oeis_a391205_R1_H2_R2_H3_R1_H1_R1

open OMA.R_oeis_a391205_R1

-- The expansion, digit comparison and carry lemma are due to William7743,
-- following KeyJayY and using the parent digit lemma of ellisjr.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a391205.R1.H2.R1.H2.R1.lean (via LTS Wiki)
private lemma expand (q t k : ℕ) : ∃ z : ℕ,
    (2+q*t)^k = 2^k + q*(k*2^(k-1)*t +
       q*(k.choose 2*2^(k-2)*t^2 + q*z)) := by
  match k with
  | 0 => exact ⟨0, by simp⟩
  | 1 => exact ⟨0, by simp [Nat.choose]⟩
  | n+2 =>
    induction n with
    | zero => exact ⟨0, by norm_num [Nat.choose]; ring⟩
    | succ n ih =>
      obtain ⟨z,hz⟩ := ih
      refine ⟨(2+q*t)*z + (n+2).choose 2*2^n*t^3, ?_⟩
      rw [pow_succ, hz, Nat.choose_succ_succ (n+2) 1, Nat.choose_one_right]
      simp only [Nat.add_sub_cancel, Nat.succ_sub_one, pow_succ]
      ring

private lemma digit_eq {x y i : ℕ} (h : x ≡ y [MOD 10^i*10]) :
    x/10^i%10 = y/10^i%10 := by
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self y]
  exact congrArg (· / 10^i) h

private lemma block {j t k i : ℕ} (hj : 6 ≤ j) (hk : k ≤ 14) (hi : i < j) :
    (2+10^j*t)^k / 10^(j+j+i) % 10 =
      (k.choose 2*2^(k-2)*t^2 + k*2^(k-1)*t/10^j)/10^i%10 := by
  have hq : 0 < (10:ℕ)^j := by positivity
  have small : 2^k < (10:ℕ)^j :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
      (lt_of_lt_of_le (by decide : 2^14 < (10:ℕ)^6)
        (Nat.pow_le_pow_right (by decide) hj))
  obtain ⟨z,hz⟩ := expand (10^j) t k
  rw [pow_add, ← Nat.div_div_eq_div_mul, pow_add, ← Nat.div_div_eq_div_mul,
    hz, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt small, zero_add,
    Nat.add_mul_div_left _ _ hq]
  apply digit_eq
  have hd : 10^i*10 ∣ (10:ℕ)^j := by rw [← pow_succ]; exact pow_dvd_pow 10 hi
  rw [← add_assoc, add_comm (_ / _)]
  exact (dvd_mul_of_dvd_left hd z).modEq_zero_nat.add_left _ |>.trans (by rw [add_zero])

-- The first six digits of the quadratic block are unchanged on passing to s.
private lemma truncate {p t k i : ℕ} (hi : i < 6) :
    (2+10^p*t)^k / 10^(p+p+i) % 10 =
      (2+10^p*(t % 10^(p+6)))^k / 10^(p+p+i) % 10 := by
  have h := ((Nat.mod_modEq t (10^(p+6))).mul_left' (10^p)).add_left 2
  apply digit_eq
  apply (h.symm.pow k).of_dvd
  rw [← pow_succ, ← pow_add]
  exact pow_dvd_pow 10 (by omega)

-- Divisibility lets us defer the final division until after taking the floor.
private lemma decode {k : ℕ} (hk : 1 ≤ k) (h : k ≤ 14) (s q : ℕ) :
    738017280 * s / q / (738017280 / (k*2^(k-1))) = k*2^(k-1)*s / q := by
  let a := k*2^(k-1)
  let d := 738017280 / a
  have hd : d * a = 738017280 := by
    unfold d a
    interval_cases k <;> decide
  have hp : 0 < d := Nat.pos_of_ne_zero (by intro hz; rw [hz, zero_mul] at hd; omega)
  change 738017280 * s / q / d = a * s / q
  rw [Nat.div_div_eq_div_mul, ← hd, mul_assoc, mul_comm q d, Nat.mul_div_mul_left _ _ hp]

private lemma screen {p t : ℕ} (hp : 8 ≤ p)
    (miss : ¬ ∃ k : ℕ, k ≤ 14 ∧ 7 ∈ Nat.digits 10 ((2+10^p*t)^k)) :
    let r := t % 10^6
    let c := 738017280 * (t % 10^(p+6)) / 10^p
    ∀ k : ℕ, 1 ≤ k → k ≤ 14 → ∀ i : ℕ, i < 6 →
      (k.choose 2 * 2^(k-2) * r^2 + c / (738017280 / (k*2^(k-1)))) / 10^i % 10 ≠ 7 := by
  intro r c k hk h i hi hit
  let s := t % 10^(p+6)
  have hr : r ≡ s [MOD 10^6] := by
    exact (Nat.mod_modEq t _).trans ((Nat.mod_modEq t _).of_dvd
      (pow_dvd_pow 10 (by omega : 6 ≤ p+6))).symm
  have hc : c / (738017280 / (k*2^(k-1))) = k*2^(k-1)*s / 10^p :=
    decode hk h s (10^p)
  rw [hc] at hit
  have hsq := ((hr.pow 2).mul_left (k.choose 2 * 2^(k-2))).add_right (k*2^(k-1)*s / 10^p)
  have hd : 10^i*10 ∣ (10:ℕ)^6 := by rw [← pow_succ]; exact pow_dvd_pow 10 hi
  apply miss
  refine ⟨k,h,mem7 (p+p+i) _ ?_⟩
  rw [truncate hi]
  exact (block (t := s) (by omega : 6 ≤ p) h (by omega : i < p)).trans
    ((digit_eq (hsq.of_dvd hd)).symm.trans hit)

/-- One explicit witness on each excluded interval. -/
private lemma cutoff {r c : ℕ} (hr : r ∈ ([13,45,58,1005,2008,20005] : List ℕ))
    (avoid : ∀ k : ℕ, 1 ≤ k → k ≤ 14 → ∀ i : ℕ, i < 6 →
      (k.choose 2 * 2^(k-2) * r^2 + c / (738017280 / (k*2^(k-1)))) / 10^i % 10 ≠ 7) :
    (if r = 13 then 9*738017280 else if r = 45 then 738017280/12
      else if r = 58 then 9*738017280 else if r = 1005 then 141*738017280
      else if r = 2008 then 952*738017280 else 36*738017280) ≤ c := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · have h := avoid 9 (by decide) (by decide) 5 (by decide)
    norm_num [Nat.choose] at h ⊢
    omega
  · have h := avoid 14 (by decide) (by decide) 5 (by decide)
    norm_num [Nat.choose] at h ⊢
    omega
  · have h := avoid 10 (by decide) (by decide) 5 (by decide)
    norm_num [Nat.choose] at h ⊢
    omega
  · have h := avoid 7 (by decide) (by decide) 5 (by decide)
    norm_num [Nat.choose] at h ⊢
    omega
  · have h := avoid 4 (by decide) (by decide) 5 (by decide)
    norm_num [Nat.choose] at h ⊢
    omega
  · have h := avoid 9 (by decide) (by decide) 5 (by decide)
    norm_num [Nat.choose] at h ⊢
    omega

/-- Finite search in the first period, above the digits already screened. -/
def H1 : Prop :=
  ∀ p t : ℕ, p ≤ 300 → 8 ≤ p → t < 10^(p+6) →
    (∀ k : Fin 15, ∀ i, i < p → k.val*2^(k.val-1)*t / 10^i % 10 ≠ 7) →
    t % 10^(p+7) ≠ t % 10^6 →
    let r := t % 10^6
    let c := 738017280 * (t % 10^(p+6)) / 10^p
    r ∈ ([13,45,58,1005,2008,20005] : List ℕ) →
    (if r = 13 then 9*738017280 else if r = 45 then 738017280/12
      else if r = 58 then 9*738017280 else if r = 1005 then 141*738017280
      else if r = 2008 then 952*738017280 else 36*738017280) ≤ c →
    (∀ k : ℕ, 1 ≤ k → k ≤ 14 → ∀ i : ℕ, i < 6 →
      (k.choose 2 * 2^(k-2) * r^2 + c / (738017280 / (k*2^(k-1)))) / 10^i % 10 ≠ 7) →
    ∃ k ≤ 14, ∃ i ≥ 6, (2+10^p*t)^k / 10^(p+p+i) % 10 = 7

/-- Higher periods have the same test but different digits above the window. -/
def H2 : Prop :=
  ∀ p t : ℕ, p ≤ 300 → 8 ≤ p → 10^(p+6) ≤ t →
    (∀ k : Fin 15, ∀ i, i < p → k.val*2^(k.val-1)*t / 10^i % 10 ≠ 7) →
    t % 10^(p+7) ≠ t % 10^6 →
    let r := t % 10^6
    let c := 738017280 * (t % 10^(p+6)) / 10^p
    r ∈ ([13,45,58,1005,2008,20005] : List ℕ) →
    (if r = 13 then 9*738017280 else if r = 45 then 738017280/12
      else if r = 58 then 9*738017280 else if r = 1005 then 141*738017280
      else if r = 2008 then 952*738017280 else 36*738017280) ≤ c →
    (∀ k : ℕ, 1 ≤ k → k ≤ 14 → ∀ i : ℕ, i < 6 →
      (k.choose 2 * 2^(k-2) * r^2 + c / (738017280 / (k*2^(k-1)))) / 10^i % 10 ≠ 7) →
    ∃ k ≤ 14, ∃ i ≥ 6, (2+10^p*t)^k / 10^(p+p+i) % 10 = 7

theorem main : H1 → H2 → OMA.R_oeis_a391205_R1_H2_R2_H3_R1.H1 := by
  intro first later p t top hp linear sparse extra
  by_contra miss
  have avoid := screen hp miss
  have bound := cutoff sparse avoid
  rcases lt_or_ge t (10^(p+6)) with h | h
  · obtain ⟨k,hk,i,_,hit⟩ := first p t top hp h linear extra sparse bound avoid
    exact miss ⟨k,hk,mem7 (p+p+i) _ hit⟩
  · obtain ⟨k,hk,i,_,hit⟩ := later p t top hp h linear extra sparse bound avoid
    exact miss ⟨k,hk,mem7 (p+p+i) _ hit⟩

end OMA.R_oeis_a391205_R1_H2_R2_H3_R1_H1_R1
