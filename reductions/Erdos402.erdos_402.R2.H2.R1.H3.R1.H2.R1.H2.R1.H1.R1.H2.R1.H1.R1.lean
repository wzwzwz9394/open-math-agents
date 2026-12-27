import OMAReductions.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1

-- Reduction Erdos402.erdos_402.R2.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1 of step Erdos402.erdos_402.R2.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1

/-!
## Log-factorial costs and a hyperbola decomposition

The grid lies in the range of Büthe, https://arxiv.org/abs/1511.02032,
Theorem 2 and Table 1. We do not assume a bound from that table.

Möbius inversion expresses ψ(n) in terms of log-factorials at the
distinct quotients n/d. For large arguments we extrapolate from the
prefix at 20 million and prove a uniform cost bound. A harmonic sum
controls the accumulated error. The remaining assertions separate
the fixed-point logarithm from a finite integer inequality.
-/

open Finset Real Chebyshev
open scoped ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt ArithmeticFunction.zeta

/-- A single-argument logarithm estimate. Repeated squaring extracts
52 bits from a mantissa scaled by 2^64. The final scale is 10^15. -/
def H1 : Prop :=
  let L := fun m : ℕ =>
    let s := (18446744073709551616*m / 2^m.log2, m.log2)
    let step := fun q : ℕ × ℕ =>
      let b := if 2*18446744073709551616^2 ≤ q.1^2 then 1 else 0
      (q.1^2 / (18446744073709551616 * 2^b), 2*q.2 + b)
    693147180559945309 * (step^[52] s).2 / 4503599627370496000
  ∀ m : ℕ, 1 ≤ m → m ≤ 1000000000000000000 →
    |(L m:ℝ) - 1000000000000000 * log m| ≤ 2

/-- Integer computation only. The small prefix of log-factorial costs
can be shared. M is the Mertens function, so equal quotients need
only differences of prefix values. The two outer sums have at most
2 sqrt(n) terms together. Computing the Mertens values is extra work. -/
def H2 : Prop :=
  let L := fun m : ℕ =>
    let s := (18446744073709551616*m / 2^m.log2, m.log2)
    let step := fun q : ℕ × ℕ =>
      let b := if 2*18446744073709551616^2 ≤ q.1^2 then 1 else 0
      (q.1^2 / (18446744073709551616 * 2^b), 2*q.2 + b)
    693147180559945309 * (step^[52] s).2 / 4503599627370496000
  let A := fun m : ℕ =>
    let b := min m 20000000
    2 * (∑ i ∈ Icc 1 b, (L i:ℤ)) + (2*(m:ℤ)+1)*L m -
      (2*(b:ℤ)+1)*L b - 2000000000000000*((m:ℤ)-b)
  let M := fun i : ℕ => ∑ d ∈ Ioc 0 i, μ d
  ∀ k j : ℕ, 21 ≤ k → k ≤ 36 → 8388608 ≤ j → j < 16777216 →
    let n := 2^k*j
    31000000000000 ≤ n → n ≤ 1000000000000000000 →
    let s := n.sqrt
    let v := (∑ d ∈ Ioc 0 s, μ d * A (n/d)) +
      ∑ i ∈ Ioc 0 (n/(s+1)), (M (n/i) - M (max s (n/(i+1)))) * A i
    2000000000000000 * (n:ℤ) ≤ v + 1878000000000000 * (s:ℤ)

lemma logfac (n : ℕ) : ∑ j ∈ Icc 1 n, log (j:ℝ) = log (n.factorial:ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega),ih,Nat.factorial_succ,Nat.cast_mul,
      Real.log_mul (by positivity) (by positivity),add_comm]

-- Sum Λ = μ * log by grouping the same factor pairs in two ways.
lemma inversion (n : ℕ) :
    psi (n:ℝ) = ∑ d ∈ Icc 1 n, (μ d:ℝ) * log ((n/d).factorial:ℝ) := by
  have e : (↑(μ : ArithmeticFunction ℤ) : ArithmeticFunction ℝ) *
      ArithmeticFunction.log = ArithmeticFunction.vonMangoldt := by
    rw [← ArithmeticFunction.vonMangoldt_mul_zeta,mul_comm ArithmeticFunction.vonMangoldt,
      ← mul_assoc,ArithmeticFunction.coe_moebius_mul_coe_zeta,one_mul]
  rw [Chebyshev.psi_eq_sum_Icc,Nat.floor_natCast,← e]
  simp_rw [ArithmeticFunction.mul_apply,ArithmeticFunction.intCoe_apply,
    ArithmeticFunction.log_apply,← logfac,mul_sum]
  rw [Finset.sum_sigma',Finset.sum_sigma']
  apply Finset.sum_bij (fun t _ => ⟨t.2.1,t.2.2⟩)
  · rintro ⟨i,d,j⟩ ht
    simp only [mem_sigma,mem_Icc,Nat.mem_divisorsAntidiagonal] at ht ⊢
    obtain ⟨⟨_,hi⟩,rfl,h⟩ := ht
    have p : 0 < d := Nat.pos_of_ne_zero (by intro e; simp [e] at h)
    have q : 0 < j := Nat.pos_of_ne_zero (by intro e; simp [e] at h)
    exact ⟨⟨p,le_trans (Nat.le_mul_of_pos_right d q) hi⟩,q,
      (Nat.le_div_iff_mul_le p).mpr ((mul_comm j d).trans_le hi)⟩
  · rintro ⟨i,d,j⟩ hi ⟨k,a,b⟩ hk h
    simp only [mem_sigma,mem_Icc,Nat.mem_divisorsAntidiagonal] at hi hk
    have v := congrArg Sigma.fst h
    change d = a at v
    subst a
    have y := congrArg (fun p : Σ _ : ℕ, ℕ => p.2) h
    change j = b at y
    subst b
    rw [← hi.2.1,← hk.2.1]
  · rintro ⟨d,j⟩ h
    simp only [mem_sigma,mem_Icc] at h
    refine ⟨⟨d*j,d,j⟩,?_,rfl⟩
    simp only [mem_sigma,mem_Icc,Nat.mem_divisorsAntidiagonal]
    exact ⟨⟨Nat.zero_le _,(mul_comm d j).trans_le ((Nat.le_div_iff_mul_le h.1.1).mp h.2.2)⟩,
      trivial,(Nat.mul_pos h.1.1 h.2.1).ne'⟩
  · intros; rfl

-- Apply a two-term expansion of log(1-u) with u = 1/(t+1).
-- The resulting error telescopes, so an absolute Stirling constant
-- is unnecessary.
lemma increment {t : ℝ} (p : 0 < t) :
    |1 + (t+1/2) * (log t - log (t+1))| ≤ 2/t - 2/(t+1) := by
  have a : 0 < 1/(t+1) := by positivity
  have b : |1/(t+1)| < 1 := by
    rw [abs_of_pos a,div_lt_one (by positivity)]; linarith
  have r := Real.abs_log_sub_add_sum_range_le b 2
  have i : 1-1/(t+1) = t/(t+1) := by field_simp; ring
  rw [abs_of_pos a,i,log_div p.ne' (by positivity)] at r
  norm_num only [sum_range_succ,sum_range_zero,Nat.cast_zero,Nat.cast_one,zero_add,
    one_add_one_eq_two,pow_one,div_one] at r
  have q : (t+1/2) * (1/(t+1))^3 / (t/(t+1)) + 1/(4*(t+1)^2) ≤
      2/t - 2/(t+1) := by
    field_simp; nlinarith
  have e : 1 + (t+1/2) * (log t - log (t+1)) =
      (t+1/2) * ((1/(t+1) + (1/(t+1))^2/2) + (log t - log (t+1))) + 1/(4*(t+1)^2) := by
    field_simp; ring
  rw [e]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos (show 0 < t + 1/2 by linarith),
    abs_of_pos (by positivity : 0 < 1/(4*(t+1)^2))]
  apply le_trans _ q
  rw [mul_div_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left r (by positivity)) le_rfl

lemma anchor (b n : ℕ) (p : 0 < b) (h : b ≤ n) :
    |log (n.factorial:ℝ) - log (b.factorial:ℝ) -
      (((n:ℝ)+1/2)*log n - ((b:ℝ)+1/2)*log b - ((n:ℝ)-b))| ≤ 2/(b:ℝ) - 2/(n:ℝ) := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have q : 0 < (n:ℝ) := by exact_mod_cast p.trans_le hn
    have f := Nat.factorial_pos n
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,log_mul (by positivity) (by positivity)]
    rw [abs_le] at ih ⊢
    have e := abs_le.mp (increment q)
    constructor <;> linarith

-- For d > s the fiber with quotient j is exactly
-- (max(s, floor(n/(j+1))), floor(n/j)].
lemma group_quotients (n s : ℕ) (hs : s ≤ n) (A : ℕ → ℤ) :
    let M (i : ℕ) := ∑ d ∈ Ioc 0 i, μ d
    (∑ d ∈ Icc 1 n, μ d * A (n/d)) =
      (∑ d ∈ Ioc 0 s, μ d * A (n/d)) +
      ∑ j ∈ Ioc 0 (n/(s+1)), (M (n/j) - M (max s (n/(j+1)))) * A j := by
  intro M
  rw [show Icc 1 n = Ioc 0 n by ext; rw [mem_Icc,mem_Ioc];omega,
    ← sum_Ioc_consecutive _ (Nat.zero_le s) hs]
  apply congrArg (_ + ·)
  have map : ∀ d ∈ Ioc s n, n/d ∈ Ioc 0 (n/(s+1)) := by
    intro d hd
    obtain ⟨l,v⟩ := mem_Ioc.mp hd
    exact mem_Ioc.mpr ⟨Nat.div_pos v (by omega),Nat.div_le_div_left l (by omega)⟩
  rw [← sum_fiberwise_of_maps_to (g:=fun d => n/d) map]
  refine sum_congr rfl fun j hj => ?_
  obtain ⟨l,v⟩ := mem_Ioc.mp hj
  have e : max s (n/(j+1)) ≤ n/j := by
    have c := (Nat.le_div_iff_mul_le (by omega : 0 < s+1)).mp v
    apply max_le _ (Nat.div_le_div_left (by omega) l)
    rw [Nat.le_div_iff_mul_le l]
    rw [mul_add,mul_one,mul_comm j s] at c
    omega
  have f : (Ioc s n).filter (fun d => n/d = j) = Ioc (max s (n/(j+1))) (n/j) := by
    ext d
    rw [mem_filter,mem_Ioc,mem_Ioc,max_lt_iff,Nat.div_lt_iff_lt_mul (by omega),Nat.le_div_iff_mul_le l]
    by_cases m : s < d
    · have a : 0 < d := by omega
      have b : n/d = j ↔ j ≤ n/d ∧ n/d < j+1 := by omega
      rw [b,Nat.le_div_iff_mul_le a,Nat.div_lt_iff_lt_mul a,mul_comm j d,mul_comm (j+1) d]
      have w := Nat.le_mul_of_pos_right d l
      omega
    · tauto
  have u : M (n/j) - M (max s (n/(j+1))) =
      ∑ d ∈ Ioc (max s (n/(j+1))) (n/j), μ d := by
    rw [sub_eq_iff_eq_add,add_comm]
    exact (sum_Ioc_consecutive _ (Nat.zero_le _) e).symm
  rw [u,sum_mul,← f]
  refine sum_congr rfl fun d hd => ?_
  rw [(mem_filter.mp hd).2]

lemma logfac_cost (L : ℕ → ℕ) (h : ∀ m : ℕ, 1 ≤ m → m ≤ 1000000000000000000 →
    |(L m:ℝ) - 1000000000000000 * log m| ≤ 2)
    (m : ℕ) (p : 1 ≤ m) (u : m ≤ 1000000000000000000) :
    let A := fun m : ℕ =>
    let b := min m 20000000
    2 * (∑ i ∈ Icc 1 b, (L i:ℤ)) + (2*(m:ℤ)+1)*L m -
      (2*(b:ℤ)+1)*L b - 2000000000000000*((m:ℤ)-b)
    |(A m:ℝ) - 2000000000000000 * log (m.factorial:ℝ)| ≤ 30 * m := by
  intro A
  let b := min m 20000000
  have t : b ≤ m := min_le_left _ _
  have j : 1 ≤ b := le_min p (by decide)
  have y : (b:ℝ) ≤ m := by exact_mod_cast t
  have r : (1:ℝ) ≤ b := by exact_mod_cast j
  have d : |(∑ i ∈ Icc 1 b, (L i:ℝ)) - 1000000000000000 * log (b.factorial:ℝ)| ≤ 2*b := by
    rw [← logfac,mul_sum,← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans (b:=∑ _i ∈ Icc 1 b, (2:ℝ))
    · refine sum_le_sum fun i hi => h i (mem_Icc.mp hi).1 ((mem_Icc.mp hi).2.trans (t.trans u))
    · simp [Nat.card_Icc,mul_comm]
  have gb : 0 ≤ 2*(b:ℝ)+1 := by positivity
  have gm : 0 ≤ 2*(m:ℝ)+1 := by positivity
  have e := abs_le.mp (h m p u)
  have f := abs_le.mp (h b j (t.trans u))
  change |((2 * (∑ i ∈ Icc 1 b, (L i:ℤ)) + (2*(m:ℤ)+1)*L m -
      (2*(b:ℤ)+1)*L b - 2000000000000000*((m:ℤ)-b) : ℤ):ℝ) - _| ≤ _
  push_cast
  have a := anchor b m j t
  have v : 2000000000000000*(2/(b:ℝ) - 2/(m:ℝ)) ≤ 10*m := by
    by_cases hb : m ≤ 20000000
    · rw [show b = m from min_eq_left hb]; simp
    · have k : b = 20000000 := min_eq_right (by omega)
      have l : (20000000:ℝ) ≤ m := by exact_mod_cast (show 20000000 ≤ m by omega)
      rw [k]
      norm_num
      linarith [show 0 ≤ 2/(m:ℝ) by positivity]
  rw [abs_le] at d a ⊢
  have h1 := mul_le_mul_of_nonneg_left e.1 gm
  have h2 := mul_le_mul_of_nonneg_left e.2 gm
  have h3 := mul_le_mul_of_nonneg_left f.1 gb
  have h4 := mul_le_mul_of_nonneg_left f.2 gb
  constructor <;> linarith only [d,a,v,h1,h2,h3,h4,r,y]

lemma reciprocal (n : ℕ) (p : 1 ≤ n) (u : n ≤ 1000000000000000000) :
    ∑ d ∈ Icc 1 n, ((n/d:ℕ):ℝ) ≤ 50*n := by
  have h : (n:ℝ) ≤ 2^60 := by exact_mod_cast (show n ≤ 2^60 by omega)
  have v := Real.log_le_log (by positivity) h
  rw [Real.log_pow] at v
  norm_num at v
  have r : (harmonic n:ℝ) ≤ 50 := by linarith [harmonic_le_one_add_log n,log_two_lt_d9]
  apply le_trans _ (mul_le_mul_of_nonneg_right r (Nat.cast_nonneg _))
  rw [harmonic_eq_sum_Icc,Rat.cast_sum,sum_mul]
  apply sum_le_sum
  intro i hi
  have t := (mem_Icc.mp hi).1
  rw [Rat.cast_inv,Rat.cast_natCast,inv_mul_eq_div,le_div_iff₀ (by positivity)]
  exact_mod_cast Nat.div_mul_le_self n i

-- Charge every Möbius sign at its worst. The total error is at most
-- 1500 n in the scaled sum, covered by 0.001 sqrt(n) after rescaling.
lemma sum_cost (A : ℕ → ℤ) (h : ∀ m : ℕ, 1 ≤ m → m ≤ 1000000000000000000 →
    |(A m:ℝ) - 2000000000000000 * log (m.factorial:ℝ)| ≤ 30 * m)
    (n : ℕ) (p : 1 ≤ n) (u : n ≤ 1000000000000000000) :
    ((∑ d ∈ Icc 1 n, μ d * A (n/d) : ℤ):ℝ) - 2000000000000000 * psi n ≤ 1500*n := by
  push_cast
  rw [inversion,mul_sum,← sum_sub_distrib]
  have e := mul_le_mul_of_nonneg_left (reciprocal n p u) (show (0:ℝ) ≤ 30 by norm_num)
  rw [mul_sum] at e
  apply le_trans _ (le_trans e (le_of_eq (by ring)))
  apply sum_le_sum
  intro d hd
  have a : |(μ d:ℝ)| ≤ 1 := by exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=d))
  have r := mem_Icc.mp hd
  have y := h (n/d) (Nat.div_pos r.2 r.1) ((Nat.div_le_self _ _).trans u)
  rw [mul_left_comm (2000000000000000:ℝ), ← mul_sub]
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact le_trans (mul_le_of_le_one_left (abs_nonneg _) a) y

lemma criterion (logs : H1) (counts : H2) :
    ∀ k j : ℕ, 21 ≤ k → k ≤ 36 → 8388608 ≤ j → j < 16777216 →
    let y := ((2^k*j : ℕ) : ℝ)
    31000000000000 ≤ y → y ≤ 1000000000000000000 → y - psi y ≤ 0.94*√y := by
  let L := fun m : ℕ =>
    let s := (18446744073709551616*m / 2^m.log2, m.log2)
    let step := fun q : ℕ × ℕ =>
      let b := if 2*18446744073709551616^2 ≤ q.1^2 then 1 else 0
      (q.1^2 / (18446744073709551616 * 2^b), 2*q.2 + b)
    693147180559945309 * (step^[52] s).2 / 4503599627370496000
  let A := fun m : ℕ =>
    let b := min m 20000000
    2 * (∑ i ∈ Icc 1 b, (L i:ℤ)) + (2*(m:ℤ)+1)*L m -
      (2*(b:ℤ)+1)*L b - 2000000000000000*((m:ℤ)-b)
  intro k j k1 k2 j1 j2 y hy vy
  let n := 2^k*j
  have hn : 31000000000000 ≤ n := by exact_mod_cast (show 31000000000000 ≤ (n:ℝ) from hy)
  have u : n ≤ 1000000000000000000 := by exact_mod_cast (show (n:ℝ) ≤ 1000000000000000000 from vy)
  have p : 1 ≤ n := by omega
  have z := sum_cost A (logfac_cost L logs) n p u
  have w : 2000000000000000 * (n:ℤ) ≤
      (∑ d ∈ Icc 1 n, μ d * A (n/d)) + 1878000000000000 * (n.sqrt:ℤ) := by
    rw [group_quotients n n.sqrt (Nat.sqrt_le_self _) A]
    exact counts k j k1 k2 j1 j2 hn u
  have b : 2000000000000000 * (n:ℝ) ≤
      ((∑ d ∈ Icc 1 n, μ d * A (n/d) : ℤ):ℝ) + 1878000000000000 * (n.sqrt:ℝ) := by
    exact_mod_cast w
  have s : (n.sqrt:ℝ) ≤ √y := by
    apply Real.le_sqrt_of_sq_le
    rw [sq]
    change (n.sqrt:ℝ)*n.sqrt ≤ (n:ℝ)
    exact_mod_cast Nat.sqrt_le n
  have r : √y ≤ 1000000000 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  have e : y ≤ 1000000000 * √y := by
    nlinarith [mul_le_mul_of_nonneg_right r (Real.sqrt_nonneg y),
      Real.sq_sqrt (show 0 ≤ y by linarith)]
  change 2000000000000000 * y ≤ _ + _ at b
  change _ - 2000000000000000 * psi y ≤ 1500*y at z
  linarith [Real.sqrt_nonneg y]

theorem main : H1 → H2 → OMA.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  exact criterion

end OMA.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
