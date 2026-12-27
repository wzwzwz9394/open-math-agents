import OMAReductions.R_Erdos1062_erdos_1062_parts_ii_R1_H2_R1

-- Reduction Erdos1062.erdos_1062.parts.ii.R1.H2.R1.H2.R1 of Erdős Problem 1062 (Part ii)
-- Credit: @wojcik-kacper
-- Proof architecture: Liam Kruer and Jensen Kohlmeyer, hexagon:2611.00774v1 (CC BY 4.0)
-- Lean 4 formalization source: miraleung/formal-conjectures-proofs/erdos-1062 (Apache-2.0)

/-
# Exact-Formula Reduction of Erdős Problem 1062 (Part ii)

Reduces the rational-exclusion hypothesis `OMA.R_Erdos1062_erdos_1062_parts_ii_R1_H2_R1.H2`
using the explicit Kruer–Kohlmeyer formula `U(n)` for the largest fork-free subset of `{1, ..., n}`:

`U(n) = ∑_{1 ≤ m ≤ n, gcd(m, 6) = 1} (R(n / m) - 1_B(n / m))`

where, writing `q = ⌊n / m⌋`, `j = ⌊log_4 q⌋`, `b = ⌊log_3 q⌋`, and `bB = ⌊log_3 ⌊q / 10⌋⌋`:
- `R(n / m) = 1 + j + b + 1_E(n / m)` with `n / m ∈ E ↔ 2 * 4 ^ j ≤ q ∧ 2 * 3 ^ b ≤ q`,
- `n / m ∈ B ↔ 10 ≤ q ∧ 10 * 3 ^ bB ≤ q ∧ q < 12 * 3 ^ bB ∧ 4 * q < 5 * 4 ^ j`.

Because every endpoint of `E` and (for `x ≥ 10`) of `B` is an integer (`5 * 4 ^ j / 4 = 5 * 4 ^ (j - 1)`
since `j ≥ 1` whenever `q ≥ 10`), these pure natural-number conditions agree exactly with the
real-interval definitions of `E` and `B`.

This splits the target into three independent components:
1. `H1`: **Top-interval lower bound** — for every `n ≥ 1`, there is a fork-free subset of
   `(n / 8, n]` of size at least `U(n)`, i.e., `U n ≤ topCount 8 n`.
2. `H2`: **Grid upper bound** — for every `n ≥ 1`, `f n ≤ U n`.
3. `H3`: **Limiting density and irrationality of `U(n) / n`** — there exists an irrational `c : ℝ`
   such that `U(n) / n → c` as `n → ∞`.

Combining `H1` and `H2` with `bounds` and monotonicity of `topCount` gives `topCount d n = U n`
for all `d ≥ 8` and `n ≥ 1`. Hence for any `q : ℚ`, choosing `d ≥ 8` with `1 / d < |c - q|`
excludes `q` from the closed interval `[c, c + 1 / d]`.
-/

namespace OMA.R_Erdos1062_erdos_1062_parts_ii_R1_H2_R1_H2_R1

open Filter Erdos1062
open scoped Topology Classical

/-- Top-interval lower bound: for all `n ≥ 1`, `U n ≤ topCount 8 n` (the parity-restricted `{2, 3}`-grid
construction places every element in `(n / 8, n]`). -/
def H1 : Prop :=
  let topCount (d n : ℕ) : ℕ :=
    Nat.findGreatest (fun k => ∃ A ⊆ Set.Ioc (n / d) n, ForkFree A ∧ A.ncard = k) n
  let U (n : ℕ) : ℕ :=
    ((Finset.Icc 1 n).filter (fun m => Nat.Coprime m 6)).sum fun m =>
      let q := n / m
      let j := Nat.log 4 q
      let b := Nat.log 3 q
      let bB := Nat.log 3 (q / 10)
      1 + j + b + (if 2 * 4 ^ j ≤ q ∧ 2 * 3 ^ b ≤ q then 1 else 0) -
        (if 10 ≤ q ∧ 10 * 3 ^ bB ≤ q ∧ q < 12 * 3 ^ bB ∧ 4 * q < 5 * 4 ^ j then 1 else 0)
  ∀ n : ℕ, 1 ≤ n → U n ≤ topCount 8 n

/-- Exact `{2, 3}`-grid upper bound: for all `n ≥ 1`, `f n ≤ U n`. -/
def H2 : Prop :=
  let U (n : ℕ) : ℕ :=
    ((Finset.Icc 1 n).filter (fun m => Nat.Coprime m 6)).sum fun m =>
      let q := n / m
      let j := Nat.log 4 q
      let b := Nat.log 3 q
      let bB := Nat.log 3 (q / 10)
      1 + j + b + (if 2 * 4 ^ j ≤ q ∧ 2 * 3 ^ b ≤ q then 1 else 0) -
        (if 10 ≤ q ∧ 10 * 3 ^ bB ≤ q ∧ q < 12 * 3 ^ bB ∧ 4 * q < 5 * 4 ^ j then 1 else 0)
  ∀ n : ℕ, 1 ≤ n → f n ≤ U n

/-- Analytic and Diophantine core: `U(n) / n` converges to an irrational constant `c`. -/
def H3 : Prop :=
  let U (n : ℕ) : ℕ :=
    ((Finset.Icc 1 n).filter (fun m => Nat.Coprime m 6)).sum fun m =>
      let q := n / m
      let j := Nat.log 4 q
      let b := Nat.log 3 q
      let bB := Nat.log 3 (q / 10)
      1 + j + b + (if 2 * 4 ^ j ≤ q ∧ 2 * 3 ^ b ≤ q then 1 else 0) -
        (if 10 ≤ q ∧ 10 * 3 ^ bB ≤ q ∧ q < 12 * 3 ^ bB ∧ 4 * q < 5 * 4 ^ j then 1 else 0)
  ∃ c : ℝ, Tendsto (fun n : ℕ => (U n : ℝ) / (n : ℝ)) atTop (𝓝 c) ∧ Irrational c

lemma topCount_mono {d₁ d₂ : ℕ} (hd₁ : 0 < d₁) (hd : d₁ ≤ d₂) (n : ℕ) :
  let topCount (d n : ℕ) : ℕ :=
    Nat.findGreatest (fun k => ∃ A ⊆ Set.Ioc (n / d) n, ForkFree A ∧ A.ncard = k) n
  topCount d₁ n ≤ topCount d₂ n := by
  intro topCount
  unfold topCount
  obtain ⟨A, hA, hf, he⟩ := Nat.findGreatest_spec (P := fun k =>
    ∃ A ⊆ Set.Ioc (n / d₁) n, ForkFree A ∧ A.ncard = k) (Nat.zero_le n)
    ⟨∅, Set.empty_subset _, by simp [ForkFree], by simp⟩
  refine Nat.le_findGreatest (Nat.findGreatest_le _) ⟨A, ?_, hf, he⟩
  intro a ha
  exact ⟨lt_of_le_of_lt (Nat.div_le_div_left hd hd₁) (hA ha).1, (hA ha).2⟩

theorem main : H1 → H2 → H3 → OMA.R_Erdos1062_erdos_1062_parts_ii_R1_H2_R1.H2 := by
  intro h1 h2 h3
  let topCount (d n : ℕ) : ℕ :=
    Nat.findGreatest (fun k => ∃ A ⊆ Set.Ioc (n / d) n, ForkFree A ∧ A.ncard = k) n
  let density (d k : ℕ) : ℝ :=
    (topCount d (k ^ 2) : ℝ) / ((k ^ 2 : ℕ) : ℝ)
  let U (n : ℕ) : ℕ :=
    ((Finset.Icc 1 n).filter (fun m => Nat.Coprime m 6)).sum fun m =>
      let q := n / m
      let j := Nat.log 4 q
      let b := Nat.log 3 q
      let bB := Nat.log 3 (q / 10)
      1 + j + b + (if 2 * 4 ^ j ≤ q ∧ 2 * 3 ^ b ≤ q then 1 else 0) -
        (if 10 ≤ q ∧ 10 * 3 ^ bB ≤ q ∧ q < 12 * 3 ^ bB ∧ 4 * q < 5 * 4 ^ j then 1 else 0)
  change ∀ n : ℕ, 1 ≤ n → U n ≤ topCount 8 n at h1
  change ∀ n : ℕ, 1 ≤ n → f n ≤ U n at h2
  change ∃ c : ℝ, Tendsto (fun n : ℕ => (U n : ℝ) / (n : ℝ)) atTop (𝓝 c) ∧ Irrational c at h3
  obtain ⟨c, hU_lim, hU_irr⟩ := h3
  have h_eq : ∀ d : ℕ, 8 ≤ d → ∀ n : ℕ, 1 ≤ n → topCount d n = U n := by
    intro d hd n hn
    apply le_antisymm
    · exact (OMA.R_Erdos1062_erdos_1062_parts_ii_R1_H2_R1.bounds d n).1.trans (h2 n hn)
    · exact (h1 n hn).trans (topCount_mono (by decide) hd n)
  have h_sq_lim : Tendsto (fun k : ℕ => (U (k ^ 2) : ℝ) / ((k ^ 2 : ℕ) : ℝ)) atTop (𝓝 c) :=
    hU_lim.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
  intro q
  have hne : c ≠ (q : ℝ) := fun heq => hU_irr ⟨q, heq.symm⟩
  have hpos : 0 < |c - (q : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hpos
  let d := max 8 (m + 1)
  refine ⟨d, by omega, ?_⟩
  intro c' hc'
  have hd_lim : Tendsto (density d) atTop (𝓝 c) := by
    refine h_sq_lim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    dsimp only [density]
    rw [h_eq d (le_max_left _ _) (k ^ 2) (by nlinarith)]
  have hcc' : c' = c := tendsto_nhds_unique hc' hd_lim
  rw [hcc']
  have h1d : 1 / (d : ℝ) < |c - (q : ℝ)| := by
    refine lt_of_le_of_lt ?_ hm
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hle : (m : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast le_max_right 8 (m + 1)
    have : 1 / (d : ℝ) ≤ 1 / ((m : ℝ) + 1) := one_div_le_one_div_of_le hm_pos hle
    simpa [Nat.cast_add, Nat.cast_one] using this
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · right
    rw [abs_of_neg (sub_neg.mpr hlt)] at h1d
    linarith
  · left
    exact hgt

end OMA.R_Erdos1062_erdos_1062_parts_ii_R1_H2_R1_H2_R1
