import OMAReductions.R_oeis_a361831_R1

-- Reduction oeis-a361831.R1.H1.R3 of step oeis-a361831.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a361831_R1_H1_R3

open OMA.S_oeis_a361831

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1c2c7971cbd1e8ab85da24a430b9575c3689e882/reductions/oeis-a361831.R1.H1.R1.lean#L20-L93
-- Credit: @wesleyfei1
lemma digit_sum_step {m : ℕ} (hm : m ≠ 0) :
    (Nat.digits 10 m).sum = m % 10 + (Nat.digits 10 (m / 10)).sum := by
  rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hm, List.sum_cons]

lemma prefix_bound (d r m : ℕ) (hr : r ≤ 9) (hm : m < (r + 1) * 10 ^ d) :
    (Nat.digits 10 m).sum ≤ 9 * d + r ∧
      ((Nat.digits 10 m).sum = 9 * d + r → m + 1 = (r + 1) * 10 ^ d) := by
  induction d generalizing m with
  | zero =>
      simp only [pow_zero, mul_one, mul_zero, zero_add] at hm ⊢
      by_cases hz : m = 0
      · subst m
        simp
        omega
      · rw [Nat.digits_of_lt 10 m hz (by omega)]
        simp only [List.sum_cons, List.sum_nil, add_zero]
        omega
  | succ d ih =>
      have hpow : (r + 1) * 10 ^ (d + 1) = (r + 1) * 10 ^ d * 10 := by ring
      have hmod := Nat.mod_add_div m 10
      have hlow := Nat.mod_lt m (by decide : 0 < 10)
      have hquot : m / 10 < (r + 1) * 10 ^ d := by omega
      obtain ⟨hb, he⟩ := ih (m / 10) hquot
      by_cases hz : m = 0
      · subst m
        simp
        omega
      rw [digit_sum_step hz]
      refine ⟨by omega, fun h => ?_⟩
      have hq := he (by omega)
      omega

lemma prefix_lower (d r m : ℕ) (hr : r ≤ 9) (hs : 9 * d + r ≤ (Nat.digits 10 m).sum) :
    (r + 1) * 10 ^ d ≤ m + 1 := by
  by_contra! hlt
  have hb := prefix_bound d r m hr (by omega)
  have := hb.2 (by omega)
  omega

/-- Lowest possible integer of the given digit sum whose final digit is at most 7. -/
theorem last_at_most_seven (d r m : ℕ) (hr : r ≤ 9) (hm : m ≠ 0)
    (hs : (Nat.digits 10 m).sum = 9 * d + r + 7) (he : m % 10 ≤ 7) :
    10 * ((r + 1) * 10 ^ d - 1) + 7 ≤ m := by
  have hstep := digit_sum_step hm
  have hdecomp := Nat.mod_add_div m 10
  have hpos : 0 < (r + 1) * 10 ^ d := by positivity
  have hq := prefix_lower d r (m / 10) hr (by omega)
  by_cases h : m / 10 < (r + 1) * 10 ^ d
  · have hb := (prefix_bound d r (m / 10) hr h).1
    omega
  · omega

theorem ending_eight_requires_nine (m i p : ℕ) (hp : p.Prime)
    (hm : m = 3 ^ i * p) (hs : 25 < (Nat.digits 10 m).sum) (he : m % 10 = 8) :
    p = 2 ∧ 9 ∣ (Nat.digits 10 m).sum := by
  have h2 : 2 ∣ m := by omega
  rw [hm] at h2
  have h2p : 2 ∣ p := (Nat.prime_two.dvd_mul.mp h2).resolve_left fun h =>
    (by decide : ¬2 ∣ 3) (Nat.prime_two.dvd_of_dvd_pow h)
  have hp2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2p
  subst p
  refine ⟨rfl, ?_⟩
  have hi : 2 ≤ i := by
    by_contra! h
    have hsmall : m < 100 := by interval_cases i <;> norm_num at hm <;> omega
    have hbound := (prefix_bound 2 0 m (by decide) (by simpa using hsmall)).1
    omega
  have h9 : 9 ∣ m := by
    rw [hm]
    exact dvd_mul_of_dvd_left (show (3 : ℕ) ^ 2 ∣ 3 ^ i from pow_dvd_pow 3 hi) _
  rw [Nat.dvd_iff_mod_eq_zero] at h9 ⊢
  have hmod := Nat.modEq_nine_digits_sum m
  change m % 9 = (Nat.digits 10 m).sum % 9 at hmod
  exact hmod.symm.trans h9

lemma split_sum (m : ℕ) :
    (Nat.digits 10 m).sum = m % 10 + (Nat.digits 10 (m / 10)).sum := by
  by_cases h : m = 0
  · subst m; simp
  exact digit_sum_step h

lemma pow40 (i : ℕ) :
    (3^i * 2 : ℕ) % 40 = 2 ∨ 3^i * 2 % 40 = 6 ∨
      3^i * 2 % 40 = 18 ∨ 3^i * 2 % 40 = 14 := by
  induction i with
  | zero => norm_num
  | succ i ih =>
    rw [show 3^(i+1)*2 = 3^i*2*3 by ring]
    omega

lemma ten_mod_nine (d : ℕ) : 10^d % 9 = 1 := by
  induction d with
  | zero => decide
  | succ d ih => rw [pow_succ]; omega

lemma suffix_calc (m u v q : ℕ) (e : m = 1000*q+100*v+10*u+8)
    (hu : u ≤ 9) (hv : v ≤ 9) (large : 17 ≤ u+v)
    (modulo : m % 40 = 18) : u = 9 ∧ v = 8 := by
  have cases : (u = 8 ∧ v = 9) ∨ (u = 9 ∧ v = 8) ∨ (u = 9 ∧ v = 9) := by omega
  rcases cases with h | h | h
  · omega
  · exact h
  · omega

set_option maxHeartbeats 700000 in
/-- In the only possible class for an eight, a small candidate would
end in 898. Its prefix must attain equality in the digit bound. -/
lemma eight_gap (m d i : ℕ) (hd : 3 ≤ d)
    (hs : (Nat.digits 10 m).sum = 9*d) (he : m % 10 = 8)
    (hm : m = 3^i*2) : 3*10^d ≤ m := by
  by_contra! below
  have hi : 3 ≤ i := by
    by_contra! small
    have hsmall : m < 100 := by interval_cases i <;> norm_num at hm <;> omega
    have hb := (prefix_bound 2 0 m (by decide) (by simpa using hsmall)).1
    omega
  have dvd : 27 ∣ m := by
    rw [hm]
    exact dvd_mul_of_dvd_left (show (3 : ℕ)^3 ∣ 3^i from pow_dvd_pow 3 hi) _
  have res := pow40 i
  rw [← hm] at res
  have ten : 10^d = 10^(d-3)*1000 := by
    rw [← show (10 : ℕ)^3 = 1000 by decide, ← pow_add, Nat.sub_add_cancel hd]
  have h := prefix_bound (d-3) 2 (m/10/10/10) (by decide) (by omega)
  have a := split_sum m
  have b := split_sum (m/10)
  have c := split_sum (m/10/10)
  have h40 : m % 40 = 18 := by
    clear * - he res
    omega
  have expand : m = 1000*(m/10/10/10) + 100*(m/10/10%10) + 10*(m/10%10) + 8 := by
    clear * - he
    omega
  have large : 17 ≤ m/10%10 + m/10/10%10 := by
    clear * - a b c h hd hs he
    omega
  have tail := suffix_calc m _ _ _ expand (by omega) (by omega) large h40
  have exact_prefix := h.2 (by
    clear * - tail hd hs he a b c
    omega)
  have boundary : m + 102 = 3 * 10^d := by
    clear * - expand tail exact_prefix ten
    omega
  have nine := ten_mod_nine d
  clear * - boundary nine dvd
  omega

/-- All eligible numbers with the prescribed sum ending in a digit
other than nine lie on or above the same frontier. -/
lemma frontier (n m d c : ℕ) (hd : 3 ≤ d) (hc : 2 ≤ c) (hu : c ≤ 10)
    (heq : n+3 = 9*d+c) (ha : InA106843 m)
    (hs : (Nat.digits 10 m).sum = n) (hne : m%10 ≠ 9) :
    c*10^d ≤ m+3 := by
  obtain ⟨i,p,hp,hm⟩ := ha
  by_cases height : m % 10 = 8
  · have ⟨hp2,hn⟩ := ending_eight_requires_nine m i p hp hm (by omega) height
    have hc3 : c = 3 := by omega
    subst c
    subst p
    exact (eight_gap m d i hd (by omega) height hm).trans (by omega)
  have hmpos : m ≠ 0 := by rw [hm]; exact Nat.mul_ne_zero (by positivity) hp.ne_zero
  have low := last_at_most_seven (d-1) (c-1) m (by omega) hmpos (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ c)] at low
  have pw : c*10^d = c*10^(d-1)*10 := by
    rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]
  omega

lemma prefix_shift (d v : ℕ) (hv : v < 10^d) :
    (Nat.digits 10 (10^d + v)).sum = (Nat.digits 10 v).sum + 1 := by
  induction d generalizing v with
  | zero =>
    have : v = 0 := by norm_num at hv; omega
    subst v
    decide
  | succ d ih =>
    rw [pow_succ] at hv ⊢
    rw [split_sum (10^d * 10 + v), split_sum v]
    have md : (10^d*10+v)%10 = v%10 := by omega
    have dv : (10^d*10+v)/10 = 10^d+v/10 := by omega
    rw [md, dv, ih (v/10) (by omega), add_assoc]

lemma exception_lower (d m : ℕ) (positive : 1 ≤ d)
    (hs : (Nat.digits 10 m).sum = 9*d+7)
    (he : m%10 ≤ 7) (low : m+3 < 19*10^d) : m+3 = 10*10^d := by
  have pw : 10^d = 10^(d-1)*10 := by rw [← pow_succ, Nat.sub_add_cancel positive]
  have a := split_sum m
  by_cases small : m/10 < 10^d
  · have b := prefix_bound (d-1) 9 (m/10) (by decide) (by omega)
    have eq := b.2 (by omega)
    omega
  let v := m/10 - 10^d
  have e : m/10 = 10^d + v := by unfold v; omega
  have sm : (Nat.digits 10 (m/10)).sum = (Nat.digits 10 v).sum + 1 := by
    rw [e]; exact prefix_shift d v (by omega)
  have b := prefix_bound (d-1) 8 v (by decide) (by omega)
  have eq := b.2 (by omega)
  omega

/-- A two-level Boolean table keeps the kernel recursion depth small. -/
lemma block_prime (n blocks : ℕ) (h : 2 ≤ n) (s : Nat.sqrt n < 100*blocks+2)
    (ok : ((List.range blocks).all fun j =>
      (List.range 100).all fun k => n % (100*j+k+2) != 0) = true) :
    Nat.Prime n := by
  refine Nat.prime_def_le_sqrt.mpr ⟨h, ?_⟩
  intro m hm hu
  have h1 := List.all_eq_true.mp ok ((m-2)/100) (List.mem_range.mpr (by omega))
  have h2 := List.all_eq_true.mp h1 ((m-2)%100) (List.mem_range.mpr (by omega))
  have he : 100*((m-2)/100)+(m-2)%100+2 = m := by omega
  rw [he] at h2
  simpa only [bne_iff_ne, Nat.dvd_iff_mod_eq_zero] using h2

set_option maxHeartbeats 1200000 in
lemma two_checks : Nat.Prime 17989 ∧ Nat.Prime 189997999 ∧
    ¬ Nat.Prime 9997 ∧ ¬ Nat.Prime 99999997 := by
  refine ⟨block_prime _ 2 (by decide) (by decide +kernel) ?_,
    block_prime _ 138 (by decide) (by decide +kernel) ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro hp
    exact (Nat.prime_def_le_sqrt.mp hp).2 13 (by decide) (by decide +kernel) (by decide)
  · intro hp
    exact (Nat.prime_def_le_sqrt.mp hp).2 1297 (by decide) (by decide +kernel) (by decide)

lemma not_multiple_three_prime (m : ℕ) (ha : InA106843 m)
    (h3 : ¬ 3 ∣ m) : m.Prime := by
  obtain ⟨i, p, hp, hm⟩ := ha
  cases i with
  | zero => rw [hm, pow_zero, one_mul]; exact hp
  | succ i =>
    exfalso
    apply h3
    rw [hm, pow_succ]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _

lemma exception_case (n m d t : ℕ) (hd : d = 3 ∨ d = 7)
    (hn : n = 9*d+7) (hf : IsFirst n m) (ht : t.Prime)
    (hs : (Nat.digits 10 t).sum = n) (hb : t+3 < 19*10^d) : m%10 = 9 := by
  have hm : m ≤ t := le_of_not_gt fun h =>
    hf.2.2 t h ⟨0,t,ht,by simp⟩ hs
  obtain ⟨i,p,hp,eq⟩ := hf.1
  have sum := hf.2.1
  by_contra ne
  have small : m%10 ≤ 7 := by
    by_contra! h
    have hdvd := (ending_eight_requires_nine m i p hp eq (by omega) (by omega)).2
    omega
  have edge := exception_lower d m (by omega) (by omega) small (by omega)
  rcases hd with h | h
  · subst d
    have val : m = 9997 := by norm_num at edge; omega
    rw [val] at hf
    exact two_checks.2.2.1 (not_multiple_three_prime _ hf.1 (by decide))
  · subst d
    have val : m = 99999997 := by norm_num at edge; omega
    rw [val] at hf
    exact two_checks.2.2.2 (not_multiple_three_prime _ hf.1 (by decide))

lemma complement_one (d c m : ℕ) (hc : c ≤ 10)
    (eq : m + 1 = c*10^d) : (Nat.digits 10 m).sum + 1 = 9*d+c := by
  induction d generalizing m with
  | zero =>
    simp only [pow_zero, mul_one] at eq
    have : (Nat.digits 10 m).sum = m := by
      by_cases hm : m = 0
      · subst m; simp
      rw [Nat.digits_of_lt 10 m hm (by omega)]; simp
    omega
  | succ d ih =>
    rw [pow_succ, ← mul_assoc] at eq
    have h := ih (m/10) (by omega)
    rw [split_sum m]
    omega

lemma complement_two (d c m a : ℕ) (hc : c ≤ 10)
    (ha : a ≤ d) (eq : m + 1 + 10^a = c*10^d) :
    (Nat.digits 10 m).sum + 2 = 9*d+c := by
  induction d generalizing a m with
  | zero =>
    have : a = 0 := by omega
    subst a
    simp only [pow_zero, mul_one] at eq
    by_cases hm : m = 0
    · subst m; simp; omega
    rw [Nat.digits_of_lt 10 m hm (by omega)]; simp; omega
  | succ d ih =>
    rw [pow_succ, ← mul_assoc] at eq
    rw [split_sum m]
    cases a with
    | zero =>
      rw [pow_zero] at eq
      have h := complement_one d c (m/10) hc (by omega)
      omega
    | succ a =>
      rw [pow_succ] at eq
      have h := ih (m/10) a (by omega) (by omega)
      omega

lemma complement_three (d c m a b : ℕ) (hc : c ≤ 10)
    (ha : a ≤ b) (hb : b ≤ d) (eq : m + 1 + 10^a + 10^b = c*10^d) :
    (Nat.digits 10 m).sum + 3 = 9*d+c := by
  induction d generalizing a b m with
  | zero =>
    have ea : a = 0 := by omega
    have eb : b = 0 := by omega
    subst a; subst b
    simp only [pow_zero, mul_one] at eq
    by_cases hm : m = 0
    · subst m; simp; omega
    rw [Nat.digits_of_lt 10 m hm (by omega)]; simp; omega
  | succ d ih =>
    rw [pow_succ, ← mul_assoc] at eq
    rw [split_sum m]
    cases a with
    | zero =>
      rw [pow_zero] at eq
      cases b with
      | zero =>
        have h := complement_one d c (m/10) hc (by omega)
        omega
      | succ b =>
        rw [pow_succ] at eq
        have h := complement_two d c (m/10) b hc (by omega) (by omega)
        omega
    | succ a =>
      cases b with
      | zero => omega
      | succ b =>
        simp only [pow_succ] at eq
        have h := ih (m/10) a b (by omega) (by omega) (by omega)
        omega

/-- The first family asks for a prime differing from a decimal
multiple by one and two powers of ten. Digit sums 34 and 70 are
handled separately by the numerical certificates above. -/
def H1 : Prop :=
  ∀ d c : ℕ, 3 ≤ d → 2 ≤ c → c ≤ 10 → ¬3 ∣ c →
    (c = 10 → d ≠ 3 ∧ d ≠ 7) →
    ∃ a b p : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ d ∧ p.Prime ∧
      p + 1 + 10^a + 10^b = c*10^d

/-- In the classes three and six modulo nine the witness has
one factor of three. -/
def H2 : Prop :=
  ∀ d c : ℕ, 3 ≤ d → (c = 6 ∨ c = 9) →
    ∃ a b p : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ d ∧ p.Prime ∧
      3*p + 1 + 10^a + 10^b = c*10^d

/-- For digit sums divisible by nine allow further powers of three. -/
def H3 : Prop :=
  ∀ d : ℕ, 3 ≤ d →
    ∃ a b j p : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ d ∧ p.Prime ∧
      3^(j+2)*p + 1 + 10^a + 10^b = 3*10^d

lemma witness (d c : ℕ) (hd : 3 ≤ d) (hc : 2 ≤ c) (hu : c ≤ 10)
    (regular : c = 10 → d ≠ 3 ∧ d ≠ 7)
    (h1 : H1) (h2 : H2) (h3 : H3) :
    ∃ t : ℕ, InA106843 t ∧ (Nat.digits 10 t).sum + 3 = 9*d+c ∧
      t + 3 < c*10^d := by
  have build : ∀ a b t : ℕ, 1 ≤ a → a ≤ b → b ≤ d → InA106843 t →
      t+1+10^a+10^b = c*10^d →
      ∃ x : ℕ, InA106843 x ∧ (Nat.digits 10 x).sum + 3 = 9*d+c ∧
        x+3 < c*10^d := by
    intro a b t ha hab hb ht eq
    refine ⟨t, ht, complement_three d c t a b hu hab hb eq, ?_⟩
    have power : 1 < (10 : ℕ)^a := one_lt_pow₀ (by decide) (by omega)
    have pos : 0 < (10 : ℕ)^b := by positivity
    omega
  by_cases h : 3 ∣ c
  · by_cases hc3 : c = 3
    · subst c
      obtain ⟨a,b,j,p,ha,hab,hb,hp,eq⟩ := h3 d hd
      exact build a b _ ha hab hb ⟨j+2,p,hp,rfl⟩ eq
    · obtain ⟨a,b,p,ha,hab,hb,hp,eq⟩ := h2 d c hd (by omega)
      exact build a b (3*p) ha hab hb ⟨1,p,hp,by simp⟩ eq
  · obtain ⟨a,b,p,ha,hab,hb,hp,eq⟩ := h1 d c hd hc hu h regular
    exact build a b p ha hab hb ⟨0,p,hp,by simp⟩ eq

theorem main : H1 → H2 → H3 → OMA.R_oeis_a361831_R1.H1 := by
  intro h1 h2 h3 n m hn hf
  let d := (n+1)/9
  let c := (n+1)%9 + 2
  have hd : 3 ≤ d := by unfold d; omega
  have hc : 2 ≤ c := by unfold c; omega
  have hu : c ≤ 10 := by unfold c; omega
  have eq : n+3 = 9*d+c := by unfold d c; omega
  by_cases h34 : n = 34
  · subst n
    exact exception_case 34 m 3 17989 (by decide) (by decide) hf
      two_checks.1 (by decide +kernel) (by decide)
  by_cases h70 : n = 70
  · subst n
    exact exception_case 70 m 7 189997999 (by decide) (by decide) hf
      two_checks.2.1 (by decide +kernel) (by decide)
  obtain ⟨t,ht,hs,lower⟩ := witness d c hd hc hu (by omega) h1 h2 h3
  by_contra h
  have upper := frontier n m d c hd hc hu eq hf.1 hf.2.1 h
  exact hf.2.2 t (by omega) ht (by omega)

end OMA.R_oeis_a361831_R1_H1_R3
