import OMAReductions.R_oeis_a221218_R3

-- Reduction oeis-a221218.R3.H2.R2 of step oeis-a221218.R3.H2
-- Credit: @Badnuker

/-!
Vladimir Shevelev's periodicity conjecture, https://oeis.org/A221218.
Peter J. C. Moses observed period 36 through n = 209. We certify the first
8 starts directly, using the cycle in https://oeis.org/A214156.

Call a semiprime sum a reset. Let R count resets in [0,N), D the positions
in [0,N) starting two consecutive resets. An isolated reset leaves one old
coordinate. A double reset, however, takes a pair of height M to one of
height at most 2√M. Charging these drops to the logarithmic height proves
D log₈ N ≤ 5N + Oₙ(1) on any orbit of distinct pairs. Thus it suffices to
control two statistics of the reset indicators, without bounding the time
between resets or the size of the terms at resets.
-/

namespace OMA.R_oeis_a221218_R3_H2_R2

open OMA.S_oeis_a221218 Finset

private lemma reset_sq (s : ℕ) (h : s.primeFactorsList.length = 2) : (f s)^2 ≤ s := by
  rw [f, if_pos h]
  apply Nat.minFac_sq_le_self
  · by_contra! hs
    simp [show s = 0 by omega] at h
  · intro hp
    simp [Nat.primeFactorsList_prime hp] at h

private lemma growth (x y : ℕ) : max y (f (x+y)) ≤ max x y * 2 := by
  have hf : f (x+y) ≤ x+y := by
    by_cases h : (x+y).primeFactorsList.length = 2
    · exact (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (reset_sq (x+y) h)
    · exact le_of_eq (if_neg h)
  omega

private lemma log_double (x : ℕ) : Nat.log 2 (x * 2) ≤ Nat.log 2 x + 1 := by
  by_cases hx : x = 0
  · simp [hx]
  · exact (Nat.log_mul_base (by decide : 1 < 2) hx).le

private lemma log_drop {x y : ℕ} (h : y^2 ≤ x * 2 * 2) :
    2 * Nat.log 2 y ≤ Nat.log 2 x + 2 := by
  by_cases hy : y = 0
  · simp [hy]
  have hpow : 2 ^ (Nat.log 2 y * 2) ≤ x * 2 * 2 := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 hy) 2).trans h
  have hyx := Nat.le_log_of_pow_le (by decide : 1 < 2) hpow
  have h₂ := log_double (x * 2)
  have h₁ := log_double x
  omega

/-- A telescoping inequality using overlapping two-step windows. -/
private lemma budget (L : ℕ → ℕ) (P : ℕ → Prop) [DecidablePred P]
    (h : ∀ t, 2 * L (t+2) + (if P t then L t else 0) ≤ 2 * L t + 4) (N : ℕ) :
    (∑ t ∈ (range N).filter P, L t) ≤ 2 * L 0 + 2 * L 1 + 4 * N := by
  rw [sum_filter]
  suffices (∑ t ∈ range N, if P t then L t else 0) + 2 * L N + 2 * L (N+1) ≤
      2 * L 0 + 2 * L 1 + 4 * N by omega
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have hn := h n
    rw [show n + 2 = n + 1 + 1 by rfl] at hn
    omega

/-- At most 4^k distinct pairs have both coordinates below 2^k. -/
private lemma count_low (u : ℕ → ℕ × ℕ) (hu : Function.Injective u) (S : Finset ℕ) (k : ℕ) :
    (S.filter fun t => Nat.log 2 (max (u t).1 (u t).2) < k).card ≤ 2^k * 2^k := by
  let B := range (2^k)
  have box : (B ×ˢ B).card = 2^k * 2^k := by simp [B]
  rw [← box]
  apply card_le_card_of_injOn u _ hu.injOn
  intro t ht
  have h := (mem_filter.mp ht).2
  have small := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (max (u t).1 (u t).2)).trans_le
    (Nat.pow_le_pow_right (by decide : 0 < 2) h)
  exact mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩

/-- Unconditional sparsity theorem for trajectories that never repeat. -/
theorem sparse (n : ℕ) (hinj : Function.Injective (st n)) :
    ∃ A : ℕ, ∀ N : ℕ,
      let hit := fun t => ((st n t).1 + (st n t).2).primeFactorsList.length = 2
      Nat.log 8 N * ((range N).filter fun t => hit t ∧ hit (t+1)).card ≤ A + 5*N := by
  let M := fun t => max (st n t).1 (st n t).2
  let L := fun t => Nat.log 2 (M t)
  let hit := fun t => ((st n t).1 + (st n t).2).primeFactorsList.length = 2
  let P := fun t => hit t ∧ hit (t+1)
  have grow (t : ℕ) : M (t+1) ≤ M t * 2 := growth (st n t).1 (st n t).2
  have step (t : ℕ) : 2 * L (t+2) + (if P t then L t else 0) ≤ 2 * L t + 4 := by
    split
    · rename_i hp
      have reset (i : ℕ) (hi : hit i) : (st n (i+1)).2 ^ 2 ≤ M i * 2 := by
        apply (reset_sq _ hi).trans
        dsimp [M]
        omega
      have one := reset t hp.1
      have two := (reset (t+1) hp.2).trans (Nat.mul_le_mul_right 2 (grow t))
      have hs : M (t+2) ^ 2 ≤ M t * 2 * 2 := by
        change (max (st n (t+1)).2 (st n (t+2)).2) ^ 2 ≤ _
        rcases le_total (st n (t+1)).2 (st n (t+2)).2 with h | h
        · rwa [max_eq_right h]
        · rw [max_eq_left h]; omega
      have h := log_drop hs
      change 2 * L (t+2) ≤ L t + 2 at h
      omega
    · have up (i : ℕ) : L (i+1) ≤ L i + 1 :=
        (Nat.log_mono_right (grow i)).trans (log_double _)
      have h₁ := up t
      have h₂ : L (t+2) ≤ L (t+1) + 1 := up (t+1)
      omega
  refine ⟨2 * L 0 + 2 * L 1, ?_⟩
  intro N
  let k := Nat.log 8 N
  let S := (range N).filter P
  change k * S.card ≤ _
  by_cases hN : N = 0
  · simp [k, hN]
  have small : k * (S.filter fun t => L t < k).card ≤ N := by
    calc
      _ ≤ k * (2^k * 2^k) := Nat.mul_le_mul_left k (count_low _ hinj S k)
      _ ≤ 2^k * (2^k * 2^k) := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
      _ = 8^k := by rw [← mul_pow, ← mul_pow]; rfl
      _ ≤ N := Nat.pow_log_le_self 8 hN
  have large : k * (S.filter fun t => ¬ L t < k).card ≤ 2 * L 0 + 2 * L 1 + 4 * N := by
    calc
      _ = ∑ _t ∈ S.filter (fun t => ¬ L t < k), k := by simp [Nat.mul_comm]
      _ ≤ ∑ t ∈ S.filter (fun t => ¬ L t < k), L t :=
        sum_le_sum fun _ ht => Nat.le_of_not_gt (mem_filter.mp ht).2
      _ ≤ ∑ t ∈ S, L t := sum_le_sum_of_subset (filter_subset _ _)
      _ ≤ _ := budget L P step N
  rw [← card_filter_add_card_filter_not (s := S) (fun t => L t < k), Nat.mul_add]
  omega

-- Adapted from the repeated-pair argument of @Air-crypto.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/reductions/oeis-a221218.R2.lean#L498-L517 (via LTS Wiki)
private lemma repeat_period (n i j : ℕ) (lt : i < j) (eq : st n i = st n j) :
    ∀ m ≥ i, b n (m + (j-i)) = b n m := by
  have same (k : ℕ) : st n (i+k) = st n (j+k) := by
    induction k with
    | zero => exact eq
    | succ k ih => exact congrArg (fun v : ℕ × ℕ => (v.2, f (v.1 + v.2))) ih
  intro m hm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [show i+k+(j-i) = j+k by omega]
  exact congrArg Prod.fst (same k).symm

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/proofs/oeis-a221218.R3.H1.lean#L9-L14 (via LTS Wiki)
private lemma advance (n i k : ℕ) :
    st n (i+k) = (fun v : ℕ × ℕ => (v.2, f (v.1 + v.2)))^[k] (st n i) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ← ih]; rfl

private lemma entry (n x y t : ℕ)
    (h : x.Prime ∧ y.Prime ∧ Nat.count Nat.Prime x = n-1 ∧ Nat.count Nat.Prime y = n ∧
      (fun v : ℕ × ℕ => (v.2, f (v.1 + v.2)))^[t] (x,y) = (2,3)) :
    ∃ i, st n i = (2,3) := by
  obtain ⟨hx, hy, cx, cy, reach⟩ := h
  refine ⟨0+t, ?_⟩
  have ix := Nat.nth_count hx
  have iy := Nat.nth_count hy
  rw [cx] at ix
  rw [cy] at iy
  rw [advance, st, ix, iy]
  exact reach

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private lemma first_eight (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ 8) :
    ∃ i, st n i = (2,3) := by
  interval_cases n
  · exact entry 1 2 3 0 (by decide +kernel)
  · exact entry 2 3 5 35 (by decide +kernel)
  · exact entry 3 5 7 23 (by decide +kernel)
  · exact entry 4 7 11 44 (by decide +kernel)
  · exact entry 5 11 13 74 (by decide +kernel)
  · exact entry 6 13 17 47 (by decide +kernel)
  · exact entry 7 17 19 41 (by decide +kernel)
  · exact entry 8 19 23 23 (by decide +kernel)

/-- Along some prefixes the reset frequency beats every constant multiple
of 1/√(log N). No lower bound on individual windows is required. -/
def H1 : Prop :=
  ∀ n : ℕ, 8 < n → ∀ C : ℕ, ∃ N : ℕ,
    let hit := fun t => ((st n t).1 + (st n t).2).primeFactorsList.length = 2
    C * N^2 < Nat.log 8 N * ((range N).filter hit).card^2

/-- A lower bound for lag-one coincidences at the scale of the square of
the reset frequency. The constant may depend on the starting index. -/
def H2 : Prop :=
  ∀ n : ℕ, 8 < n → ∃ c : ℕ, ∀ N : ℕ,
    let hit := fun t => ((st n t).1 + (st n t).2).primeFactorsList.length = 2
    ((range N).filter hit).card^2 ≤
      c * N * (((range N).filter fun t => hit t ∧ hit (t+1)).card + 1)

theorem main : H1 → H2 → OMA.R_oeis_a221218_R3.H2 := by
  intro many paired n hn
  suffices ∃ i j : ℕ, i < j ∧ st n i = st n j by
    obtain ⟨i, j, lt, eq⟩ := this
    exact ⟨i, j-i, by omega, repeat_period n i j lt eq⟩
  by_cases base : n ≤ 8
  · obtain ⟨i, hi⟩ := first_eight n hn base
    refine ⟨i, i+36, by omega, ?_⟩
    rw [advance n i 36, hi]
    decide +kernel
  by_contra norep
  have inj : Function.Injective (st n) := by
    intro i j eq
    rcases lt_trichotomy i j with lt | e | lt
    · exact False.elim (norep ⟨i, j, lt, eq⟩)
    · exact e
    · exact False.elim (norep ⟨j, i, lt, eq.symm⟩)
  obtain ⟨A, cap⟩ := sparse n inj
  obtain ⟨c, pairs⟩ := paired n (by omega)
  obtain ⟨N, high⟩ := many n (by omega) (c * (A+6))
  let hit := fun t => ((st n t).1 + (st n t).2).primeFactorsList.length = 2
  let R := ((range N).filter hit).card
  let D := ((range N).filter fun t => hit t ∧ hit (t+1)).card
  let k := Nat.log 8 N
  change c * (A+6) * N^2 < k * R^2 at high
  have low : k * D ≤ A + 5*N := cap N
  have corr : R^2 ≤ c * N * (D+1) := pairs N
  have pos : 0 < N := by
    by_contra! h
    have : N = 0 := by omega
    simp [k, this] at high
  have bound : k * (D+1) ≤ (A+6)*N := by
    have hk : k ≤ N := Nat.log_le_self 8 N
    have hA := Nat.le_mul_of_pos_right A pos
    rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]
    omega
  apply high.not_ge
  calc
    _ ≤ k * (c * N * (D+1)) := Nat.mul_le_mul_left k corr
    _ = c * N * (k * (D+1)) := by ring
    _ ≤ c * N * ((A+6)*N) := Nat.mul_le_mul_left _ bound
    _ = _ := by ring

end OMA.R_oeis_a221218_R3_H2_R2
