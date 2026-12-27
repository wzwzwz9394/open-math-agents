import OMAReductions.R_Erdos234_erdos_234_R2

-- Reduction Erdos234.erdos_234.R2.H1.R1 of step Erdos234.erdos_234.R2.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_Erdos234_erdos_234_R2_H1_R1

open Finset Filter Topology

/-!
Use prime tuples anchored at the nth prime. The inner count W n sees all
later primes with displacement strictly below q log n. Its binomial
moments count unordered choices of distinct offsets. No prescribed
Poisson limit or uniformity in the tuple size is needed.
-/

/-- Convergence of each fixed order of the averaged prime tuple count. -/
def H1 : Prop :=
  ∀ q : ℚ, 0 ≤ q →
    let W := fun n : ℕ => ((Ico 1 ⌈(q : ℝ) * Real.log n⌉₊).filter
      (fun h => Nat.Prime (Nat.nth Nat.Prime n + h))).card
    ∀ j : ℕ, 1 ≤ j → ∃ a : ℝ, Tendsto
      (fun N : ℕ => (∑ n ∈ range N, ((W n).choose j : ℝ)) / N) atTop (𝓝 a)

/-- One sufficiently small order per tolerance, with no rate required. -/
def H2 : Prop :=
  ∀ q : ℚ, 0 ≤ q →
    let W := fun n : ℕ => ((Ico 1 ⌈(q : ℝ) * Real.log n⌉₊).filter
      (fun h => Nat.Prime (Nat.nth Nat.Prime n + h))).card
    ∀ ε : ℝ, 0 < ε → ∃ d : ℕ, 1 ≤ d ∧ ∀ᶠ N : ℕ in atTop,
      (∑ n ∈ range N, ((W n).choose d : ℝ)) / N ≤ ε

lemma prime_window (n : ℕ) (hn : 2 ≤ n) (q : ℝ) :
    (primeGap n : ℝ) / Real.log n < q ↔
      0 < ((Ico 1 ⌈q * Real.log n⌉₊).filter
        (fun h => Nat.Prime (Nat.nth Nat.Prime n + h))).card := by
  have hlog := Real.log_pos (show (1 : ℝ) < n by exact_mod_cast hn)
  rw [div_lt_iff₀ hlog, ← Nat.lt_ceil, card_pos]
  have hlt : Nat.nth Nat.Prime n < Nat.nth Nat.Prime (n + 1) := (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).2 (Nat.lt_succ_self n)
  constructor
  · intro h
    refine ⟨primeGap n, mem_filter.mpr ⟨mem_Ico.mpr ⟨?_, h⟩, ?_⟩⟩
    · unfold primeGap; omega
    · rw [show Nat.nth Nat.Prime n + primeGap n = Nat.nth Nat.Prime (n+1) by
        unfold primeGap; omega]
      exact Nat.prime_nth_prime _
  · rintro ⟨h, hh⟩
    obtain ⟨hi, hp⟩ := mem_filter.mp hh
    obtain ⟨h1, h2⟩ := mem_Ico.mp hi
    have := show Nat.nth Nat.Prime (n+1) ≤ Nat.nth Nat.Prime n + h from by
      by_contra! hsmall
      have := Nat.le_nth_of_lt_nth_succ hsmall hp
      omega
    unfold primeGap
    omega

lemma alternating (c d : ℕ) :
    (∑ j ∈ range d, (-1 : ℝ)^j * ((c+1).choose (j+1) : ℝ)) =
      1 - (-1 : ℝ)^d * (c.choose d : ℝ) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ, ih, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
    ring

lemma remainder (w d : ℕ) :
    |(if 0 < w then (1 : ℝ) else 0) -
      ∑ j ∈ range d, (-1 : ℝ)^j * (w.choose (j+1) : ℝ)| ≤ (w.choose d : ℝ) := by
  cases w with
  | zero => simp
  | succ c =>
    rw [if_pos (Nat.succ_pos _), alternating, sub_sub_cancel, abs_mul, abs_pow]
    simpa using (show (c.choose d : ℝ) ≤ ((c+1).choose d : ℝ) by
      exact_mod_cast Nat.choose_le_succ c d)

lemma approximate (q : ℝ) (W : ℕ → ℕ)
    (hw : ∀ n : ℕ, 2 ≤ n → ((primeGap n : ℝ) / Real.log n < q ↔ 0 < W n))
    (N d : ℕ) :
    |(((range N).filter (fun n => (primeGap n : ℝ) / Real.log n < q)).card : ℝ) / N -
      ∑ j ∈ range d, (-1 : ℝ)^j * ((∑ n ∈ range N, ((W n).choose (j+1) : ℝ)) / N)| ≤
      (∑ n ∈ range N, ((W n).choose d : ℝ)) / N + 2 / N := by
  let X := fun n => if (primeGap n : ℝ) / Real.log n < q then (1 : ℝ) else 0
  let B := fun j n : ℕ => (-1 : ℝ)^j * ((W n).choose (j+1) : ℝ)
  have e (n : ℕ) : |X n - ∑ j ∈ range d, B j n| ≤
      ((W n).choose d : ℝ) + (if n < 2 then 1 else 0) := by
    by_cases h : n < 2
    · rw [if_pos h, add_comm]
      refine (abs_sub_le (X n) (if 0 < W n then 1 else 0) _).trans
        (add_le_add ?_ (remainder _ _))
      dsimp [X]
      split_ifs <;> norm_num
    · simp only [if_neg h, add_zero, X, hw n (le_of_not_gt h), B]
      exact remainder _ _
  have bound : (∑ n ∈ range N, if n < 2 then (1 : ℝ) else 0) ≤ 2 := by
    rw [sum_boole]
    have hsub : ((range N).filter fun n => n < 2) ⊆ range 2 :=
      fun n hn => mem_range.mpr (mem_filter.mp hn).2
    exact_mod_cast ((card_le_card hsub).trans_eq (card_range 2))
  have he : (∑ n ∈ range N, ∑ j ∈ range d, B j n) / (N : ℝ) =
      ∑ j ∈ range d, (-1 : ℝ)^j * ((∑ n ∈ range N, ((W n).choose (j+1) : ℝ)) / N) := by
    rw [sum_comm, sum_div]
    simp only [B, ← mul_sum, mul_div_assoc]
  rw [← he, ← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N), ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [← sum_boole, ← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ => e i)).trans
    (by rw [sum_add_distrib]; exact add_le_add le_rfl bound))

theorem main : H1 → H2 → OMA.R_Erdos234_erdos_234_R2.H1 := by
  intro moments small q hq k hk
  let W := fun n : ℕ => ((Ico 1 ⌈(q : ℝ) * Real.log n⌉₊).filter
    (fun h => Nat.Prime (Nat.nth Nat.Prime n + h))).card
  let m := fun j N : ℕ => (∑ n ∈ range N, ((W n).choose j : ℝ)) / N
  let freq := fun N : ℕ =>
    (((range N).filter fun n => (primeGap n : ℝ) / Real.log n < (q : ℝ)).card : ℝ) / N
  let ε := (1 / (k : ℝ)) / 6
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨d, _, hd⟩ := small q hq ε hε
  have hm : ∀ j : ℕ, ∃ a : ℝ, Tendsto (m (j + 1)) atTop (𝓝 a) :=
    fun j => moments q hq (j + 1) (by omega)
  choose a ha using hm
  let S := fun N => ∑ j ∈ range d, (-1 : ℝ)^j * m (j+1) N
  let A := ∑ j ∈ range d, (-1 : ℝ)^j * a j
  have hS : Tendsto S atTop (𝓝 A) :=
    tendsto_finsetSum (range d) (fun j _ => (ha j).const_mul ((-1 : ℝ)^j))
  have h2 : Tendsto (fun N : ℕ => (2 : ℝ) / N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have he : ∀ᶠ N : ℕ in atTop, |freq N - A| ≤ 3 * ε := by
    filter_upwards [hd, h2.eventually (gt_mem_nhds hε), (Metric.tendsto_nhds.mp hS) ε hε]
      with N hdN h2N hSN
    rw [Real.dist_eq] at hSN
    have hest : |freq N - S N| ≤ m d N + 2 / N :=
      approximate q W (fun n hn => prime_window n hn q) N d
    change m d N ≤ ε at hdN
    change (2 : ℝ) / N < ε at h2N
    linarith only [abs_sub_le (freq N) (S N) A, hest, hSN, hdN, h2N]
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 he
  refine ⟨N₀, ?_⟩
  intro M hM N hN
  change |freq M - freq N| ≤ 1 / (k : ℝ)
  have h := abs_sub_le (freq M) A (freq N)
  rw [abs_sub_comm A (freq N)] at h
  have hk' : 6 * ε = 1 / (k : ℝ) := by unfold ε; ring
  linarith only [h, hN₀ M hM, hN₀ N hN, hk']

end OMA.R_Erdos234_erdos_234_R2_H1_R1
