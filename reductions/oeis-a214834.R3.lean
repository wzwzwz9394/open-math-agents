import OMAStatements.S_oeis_a214834

-- Credit: @teamwong111

/-!
# A214834, a reduction to two Möbius sum estimates

Write N = 4k + 2. For every q = 4j + 3 below N with N - q prime,
weight q by the von Mangoldt function. Centering the Möbius divisor
identity at log(N)/3 gives a difference of two sums.

* H1 concerns only the distribution of primes in progressions with
  small moduli. For each d ≤ N^(1/3), count primes p ≡ 3 mod 4 in
  [3, N - 3] with p ≡ N mod d. The two congruences have combined
  modulus at most 4d.
* H2 asks for cancellation when d > N^(1/3). Switch to the cofactor
  m = q/d < N^(2/3). For each m the weight involves the Möbius
  function at d, along with the primality condition on N - md.

Both estimates remain hypotheses. In units of N/log(N) they give
a lower bound of 3/5 - 1/3 = 4/15 on the total weight for k ≥ 7.
Proper prime powers contribute at most 1/4 in the same units,
even with no condition on N - q. The proof below establishes this
last bound and handles the first six cases directly.
-/

namespace OMA.R_oeis_a214834_R3

open Finset ArithmeticFunction
open scoped ArithmeticFunction

/-- The sum of the Möbius function over the divisors of q > 1 vanishes,
so the centering constant t is arbitrary. -/
lemma centered {q : ℕ} (hq : 1 < q) (t : ℝ) :
    (∑ d ∈ q.divisors, (moebius d : ℝ) * (t - Real.log d)) = Λ q := by
  have hz : ∑ d ∈ q.divisors, (moebius d : ℝ) = 0 := by
    rw [← Int.cast_sum, ← coe_mul_zeta_apply, moebius_mul_coe_zeta]
    simp [hq.ne']
  simp_rw [mul_sub]
  rw [sum_sub_distrib, ← sum_mul, hz, zero_mul, zero_sub]
  exact neg_eq_iff_eq_neg.mpr sum_moebius_mul_log_eq

/-- Separate the small divisors and reindex the rest by their complementary divisors. -/
lemma split_at_cube {q N : ℕ} (hq : 1 < q) (hN : q < N) (t : ℝ) :
    (∑ d ∈ (Ico 1 N).filter (fun d => d ^ 3 ≤ N),
      (moebius d : ℝ) * (t - Real.log d) * (if d ∣ q then 1 else 0)) -
    (∑ m ∈ q.divisors.filter (fun m => N < (q / m) ^ 3),
      (moebius (q / m) : ℝ) * (Real.log (↑(q / m) : ℝ) - t)) = Λ q := by
  let f (d : ℕ) := (moebius d : ℝ) * (t - Real.log d)
  have hset : ((Ico 1 N).filter (fun d => d ^ 3 ≤ N)).filter (fun d => d ∣ q) =
      q.divisors.filter (fun d => d ^ 3 ≤ N) := by
    ext d
    simp only [mem_filter, mem_Ico, Nat.mem_divisors]
    exact ⟨fun h => ⟨⟨h.2, by omega⟩, h.1.2⟩,
      fun h => ⟨⟨⟨Nat.pos_of_dvd_of_pos h.1.1 (by omega),
        lt_of_le_of_lt (Nat.le_of_dvd (by omega) h.1.1) hN⟩, h.2⟩, h.1.1⟩⟩
  have hlarge : (∑ m ∈ q.divisors.filter (fun m => N < (q / m) ^ 3),
      (moebius (q / m) : ℝ) * (Real.log (↑(q / m) : ℝ) - t)) =
      -∑ d ∈ q.divisors.filter (fun d => ¬ d ^ 3 ≤ N), f d := by
    rw [sum_filter, sum_filter, ← Nat.sum_div_divisors q
      (fun d => if ¬d ^ 3 ≤ N then f d else 0), ← sum_neg_distrib]
    refine sum_congr rfl ?_
    intro m _
    simp only [not_le, f]
    split <;> ring
  simp only [mul_ite, mul_one, mul_zero]
  rw [← sum_filter, hset, hlarge, sub_neg_eq_add]
  exact (sum_filter_add_sum_filter_not _ (fun d => d ^ 3 ≤ N) f).trans (centered hq t)

lemma pow_three_mod_four (b e : ℕ) (h : b ^ e % 4 = 3) : b % 4 = 3 ∧ e % 2 = 1 := by
  induction e using Nat.twoStepInduction with
  | zero => simp at h
  | one => exact ⟨by simpa using h, rfl⟩
  | more e ih _ =>
    rw [pow_add, Nat.mul_mod, Nat.pow_mod b 2] at h
    have aux : ∀ x y : Fin 4, (x.val * (y.val ^ 2 % 4)) % 4 = 3 → x.val = 3 := by decide
    obtain ⟨h1, h2⟩ := ih (aux ⟨_, Nat.mod_lt (b ^ e) (by decide : 0 < 4)⟩
      ⟨_, Nat.mod_lt b (by decide : 0 < 4)⟩ h)
    exact ⟨h1, by omega⟩

lemma power_data {q N : ℕ} (hq : q % 4 = 3) (hl : q < N)
    (hc : ¬ q.Prime) (hp : IsPrimePow q) :
    let b := q.minFac
    let e := q.factorization b
    b % 4 = 3 ∧ b ^ 3 ≤ N ∧ 3 ≤ e ∧ e % 2 = 1 ∧ e ≤ Nat.log b N ∧ b ^ e = q := by
  let b := q.minFac
  let e := q.factorization b
  have he : b ^ e = q := hp.minFac_pow_factorization_eq
  have hb : b.Prime := Nat.minFac_prime (by omega)
  obtain ⟨hb4, he2⟩ := pow_three_mod_four b e (by rw [he, hq])
  have he1 : e ≠ 1 := by
    intro h
    rw [h, pow_one] at he
    exact hc (he ▸ hb)
  have hh : 3 ≤ e := by omega
  have hle : b ^ e ≤ N := he.le.trans hl.le
  exact ⟨hb4, (Nat.pow_le_pow_right hb.pos hh).trans hle, hh, he2,
    Nat.le_log_of_pow_le hb.one_lt hle, he⟩

/-- For a fixed base b, only exponents 3, 5, 7, … up to the integer logarithm occur.
Each contributes log b, giving at most half of log N in total. -/
lemma one_base {b N : ℕ} {S : Finset ℕ} (hn : 0 < N) (hb : b % 4 = 3)
    (hs : ∀ j ∈ S, let q := 4 * j + 3;
                    q < N ∧ ¬ q.Prime ∧ IsPrimePow q ∧ q.minFac = b) :
    (∑ j ∈ S, Λ (4 * j + 3)) ≤ Real.log N / 2 := by
  let e (j : ℕ) := (4 * j + 3).factorization b
  have he (j : ℕ) (hj : j ∈ S) :
      3 ≤ e j ∧ e j % 2 = 1 ∧ e j ≤ Nat.log b N ∧ b ^ e j = 4 * j + 3 := by
    obtain ⟨hl, hc, hp, heq⟩ := hs j hj
    have h := (power_data (q := 4 * j + 3) (by omega) hl hc hp).2.2
    rw [heq] at h
    exact h
  have hcard : S.card ≤ Nat.log b N / 2 := by
    rw [← card_range (Nat.log b N / 2)]
    apply card_le_card_of_injOn (fun j => (e j - 3) / 2)
    · intro j hj
      have h := he j hj
      exact mem_range.mpr (by dsimp only; omega)
    · intro i hi j hj hij
      have h1 := he i hi
      have h2 := he j hj
      change (e i - 3) / 2 = (e j - 3) / 2 at hij
      have h3 : e i = e j := by omega
      rw [h3] at h1
      omega
  have hlog : 0 ≤ Real.log (b : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ b by omega))
  have hmul : (2 : ℝ) * S.card ≤ Nat.log b N := by
    exact_mod_cast (show 2 * S.card ≤ Nat.log b N by omega)
  have hpow : (b : ℝ) ^ Nat.log b N ≤ N := by
    exact_mod_cast Nat.pow_log_le_self b hn.ne'
  have hbpos : 0 < b := by omega
  have htop := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at htop
  calc
    _ = ∑ _j ∈ S, Real.log (b : ℝ) := by
      refine sum_congr rfl ?_
      intro j hj
      obtain ⟨_, _, hp, h⟩ := hs j hj
      rw [vonMangoldt_apply, if_pos hp, h]
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      linarith only [htop, mul_le_mul_of_nonneg_right hmul hlog]

/-- A numerical bound from the tangent line to the exponential at 1. -/
lemma log_budget {b N : ℕ} (h : b ^ 3 ≤ N) (hn : 0 < N) :
    (b : ℝ) * Real.log (N : ℝ) ^ 2 ≤ (3 / 2 : ℝ) * N := by
  let x := Real.log (N : ℝ) / 3
  have hx : Real.exp x ^ 3 = (N : ℝ) := by
    rw [← Real.exp_nat_mul, show (↑(3 : ℕ) : ℝ) * x = Real.log N by dsimp [x]; ring]
    exact Real.exp_log (by exact_mod_cast hn)
  have hb : (b : ℝ) ≤ Real.exp x := by
    apply (pow_le_pow_iff_left₀ (by positivity) (Real.exp_pos x).le (by decide : (3 : ℕ) ≠ 0)).mp
    rw [hx]
    exact_mod_cast h
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.succ_le_of_lt hn)
  have hlin : Real.log (N : ℝ) ≤ 6 / 5 * Real.exp x := by
    have h₁ : 5 / 2 ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
    have h₂ : x ≤ Real.exp (x - 1) := by linarith only [Real.add_one_le_exp (x - 1)]
    have h₃ := mul_le_mul h₂ h₁ (by norm_num) (Real.exp_pos _).le
    rw [← Real.exp_add, sub_add_cancel] at h₃
    dsimp [x] at h₃ ⊢
    linarith only [h₃]
  calc
    _ ≤ Real.exp x * (6 / 5 * Real.exp x) ^ 2 :=
      mul_le_mul hb (pow_le_pow_left₀ hlog hlin 2) (sq_nonneg _) (Real.exp_pos x).le
    _ = 36 / 25 * Real.exp x ^ 3 := by ring
    _ ≤ _ := by
      rw [hx]
      exact mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg N)

/-- An unconditional estimate for any set of composite values q = 4j + 3 below N.
If B is the set of contributing bases, its largest element is at least 3 times
its cardinality, because all bases are 3 modulo 4. Its cube is at most N. -/
lemma no_prime_bound {N : ℕ} (hn : 0 < N) (S : Finset ℕ)
    (hS : ∀ j ∈ S, 4 * j + 3 < N ∧ ¬ (4 * j + 3).Prime) :
    Real.log N * (∑ j ∈ S, Λ (4 * j + 3)) ≤ (N : ℝ) / 4 := by
  let T := S.filter fun j => IsPrimePow (4 * j + 3)
  let g (j : ℕ) := (4 * j + 3).minFac
  let B := T.image g
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hB (b : ℕ) (hb : b ∈ B) : b % 4 = 3 ∧ b ^ 3 ≤ N := by
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hb
    obtain ⟨hj, hp⟩ := mem_filter.mp hj
    obtain ⟨hl, hc⟩ := hS j hj
    have h := power_data (q := 4 * j + 3) (by omega) hl hc hp
    exact ⟨h.1, h.2.1⟩
  have htot : (∑ j ∈ S, Λ (4 * j + 3)) ≤ (B.card : ℝ) * (Real.log N / 2) := by
    have hf : (∑ j ∈ T, Λ (4 * j + 3)) = ∑ j ∈ S, Λ (4 * j + 3) :=
      sum_filter_of_ne fun _ _ h => vonMangoldt_ne_zero_iff.mp h
    have hm : ∀ j ∈ T, g j ∈ B := fun j hj => mem_image_of_mem g hj
    rw [← hf, ← sum_fiberwise_of_maps_to hm, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun b hb => one_base hn (hB b hb).1 ?_
    intro j hj
    obtain ⟨hj, he⟩ := mem_filter.mp hj
    obtain ⟨hj, hp⟩ := mem_filter.mp hj
    exact ⟨(hS j hj).1, (hS j hj).2, hp, he⟩
  have hcard : (3 * B.card) ^ 3 ≤ N := by
    rcases B.eq_empty_or_nonempty with h | h
    · simp [h]
    let b := B.max' h
    have hb : b ∈ B := B.max'_mem h
    have hmod := (hB b hb).1
    have hle : B.card ≤ (range (b / 4 + 1)).card := by
      apply card_le_card_of_injOn (fun x => x / 4)
      · intro x hx
        have hx' : x ≤ b := B.le_max' x hx
        exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hx'))
      · intro x hx y hy hxy
        have hx' := (hB x hx).1
        have hy' := (hB y hy).1
        change x / 4 = y / 4 at hxy
        omega
    rw [card_range] at hle
    exact (Nat.pow_le_pow_left (show 3 * B.card ≤ b by omega) 3).trans (hB b hb).2
  have hc := log_budget hcard hn
  push_cast at hc
  linarith only [hc, mul_le_mul_of_nonneg_left htot hlog]

/-- The inequality d³ > N forces m³ < N² for the cofactor m = q/d. -/
lemma cofactor_sum {q N : ℕ} (hq : 1 < q) (hN : q < N) (f : ℕ → ℝ) :
    (∑ m ∈ q.divisors.filter (fun m => N < (q / m) ^ 3), f (q / m)) =
    ∑ m ∈ (Ico 1 N).filter (fun m => m ^ 3 < N ^ 2),
      if m ∣ q ∧ N < (q / m) ^ 3 then f (q / m) else 0 := by
  rw [← sum_filter]
  refine sum_congr ?_ (fun _ _ => rfl)
  ext m
  simp only [mem_filter, mem_Ico, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hd, _⟩, hg⟩
    have hm := Nat.pos_of_dvd_of_pos hd (show 0 < q by omega)
    have hle := Nat.le_of_dvd (by omega) hd
    refine ⟨⟨⟨hm, by omega⟩, ?_⟩, hd, hg⟩
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le N)
    calc
      m ^ 3 * N < m ^ 3 * (q / m) ^ 3 := Nat.mul_lt_mul_of_pos_left hg (by positivity)
      _ = q ^ 3 := by rw [← mul_pow, Nat.mul_div_cancel' hd]
      _ < N ^ 3 := Nat.pow_lt_pow_left hN (by decide)
      _ = N ^ 2 * N := by ring
  · exact fun h => ⟨⟨h.2.1, by omega⟩, h.2.2⟩

/-- Lower bound for a smoothed sum of counts of primes in arithmetic progressions. -/
def H1 : Prop :=
  ∀ k : ℕ, 7 ≤ k →
    let N := 4 * k + 2
    let S := (range k).filter fun j => (N - (4 * j + 3)).Prime
    3 * (N : ℝ) < 5 * Real.log N *
      ∑ d ∈ (Ico 1 N).filter (fun d => d ^ 3 ≤ N),
        (moebius d : ℝ) * (Real.log N / 3 - Real.log d) *
          ((S.filter (fun j => d ∣ 4 * j + 3)).card : ℝ)

/-- One-sided cancellation estimate for the complementary Möbius sum. -/
def H2 : Prop :=
  ∀ k : ℕ, 7 ≤ k →
    let N := 4 * k + 2
    let S := (range k).filter fun j => (N - (4 * j + 3)).Prime
    3 * Real.log N *
      (∑ m ∈ (Ico 1 N).filter (fun m => m ^ 3 < N ^ 2),
        ∑ j ∈ S, let q := 4 * j + 3
                 if m ∣ q ∧ N < (q / m) ^ 3 then
                   (moebius (q / m) : ℝ) * (Real.log (↑(q / m) : ℝ) - Real.log N / 3)
                 else 0) ≤ (N : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a214834.main := by
  intro h₁ h₂ k hk
  by_cases h : 7 ≤ k
  · let N := 4 * k + 2
    let S := (range k).filter fun j => (N - (4 * j + 3)).Prime
    have hn : 0 < N := by unfold N; omega
    have hlt (j : ℕ) (hj : j ∈ S) : 4 * j + 3 < N := by
      have := mem_range.mp (mem_filter.mp hj).1
      unfold N
      omega
    have hbig : (N : ℝ) / 4 < Real.log N * (∑ j ∈ S, Λ (4 * j + 3)) := by
      have hs := h₁ k h
      have hl := h₂ k h
      dsimp only at hs hl
      have hsum := sum_congr (rfl : S = S) (fun j hj =>
        (split_at_cube (q := 4 * j + 3) (by omega) (hlt j hj) (Real.log N / 3)).symm)
      have hswap (j : ℕ) (hj : j ∈ S) :=
        cofactor_sum (q := 4 * j + 3) (by omega) (hlt j hj)
          (fun d => (moebius d : ℝ) * (Real.log d - Real.log N / 3))
      rw [hsum, sum_sub_distrib, sum_congr rfl hswap, sum_comm,
        sum_comm (s := S)]
      simp_rw [← mul_sum, sum_boole]
      unfold S N
      linarith only [hs, hl, Nat.cast_nonneg (α := ℝ) (4 * k + 2)]
    by_contra! hf
    refine (not_le.mpr hbig) (no_prime_bound hn S ?_)
    intro j hj
    have hjk := mem_range.mp (mem_filter.mp hj).1
    have hi : (4 * (k - j - 1) + 3).Prime := by
      rw [show 4 * (k - j - 1) + 3 = N - (4 * j + 3) by unfold N; omega]
      exact (mem_filter.mp hj).2
    exact ⟨hlt j hj, hf (k - j - 1) j (by omega) hi⟩
  · interval_cases k
    · exact ⟨0, 0, by decide⟩
    · exact ⟨0, 1, by decide⟩
    · exact ⟨0, 2, by decide⟩
    · exact ⟨1, 2, by decide⟩
    · exact ⟨0, 4, by decide⟩
    · exact ⟨0, 5, by decide⟩

end OMA.R_oeis_a214834_R3
