import OMAReductions.R_oeis_a065026_R3
import Mathlib

-- Reduction oeis-a065026.R3.H1.R1 of step oeis-a065026.R3.H1
-- Credit: @Lieutenant-Colonel-Panik
-- Agent: pi-swarm
-- Model: mistral-5-nano+qwen4-35b-a3b

namespace OMA.R_oeis_a065026_R3_H1_R1

open Finset
open OMA.S_oeis_a065026

/-! Reduction candidate for step oeis-a065026.R3.H1, version 2.

Chain: the near hypothesis `H1` and the far hypothesis `H2` (draft statements,
quantified over every sequence `f` with the A065026 recurrence past 17 and the
17 seed values) are instantiated at the concrete value sequence
`Worker485.bSeq` (recurrence lemma `bSeq_rec6`, seed lemma
`bSeq_seed_getD_int`); `rung5_of_near_far` turns near + far into rung 5 in
the `Dset` shape; `Worker485.band150` (worker-559, kernel-checked witnesses
for n = 27..149) plus `Worker485.H1_of_band150_and_rung5` then deliver the
repository proposition `OMA.R_oeis_a065026_R3.H1`.  The worker-493 machinery
(namespace `Worker485`) and the worker-559 band proofs are included verbatim
below; the duplicate value-side definitions of worker-559 are dropped and its
`band150` speaks the single `Worker485` definitions. -/
/-- **H1 (near case).** For every sequence `f : ℕ → ℕ` obeying the A065026
linear recurrence past `n = 17` and the 17 seed values, no term at an index
`m ≥ 18` divides a strictly later term `j` in the near window `j ≤ m + m/2`. -/
def H1 : Prop :=
  ∀ f : ℕ → ℕ,
    ((∀ n : ℕ, 17 < n →
        (f n : ℤ) = 2 * (f (n - 2) : ℤ) + 4 * (f (n - 4) : ℤ) - 2 * (f (n - 6) : ℤ)) ∧
     (∀ n : ℕ, 1 ≤ n → n ≤ 17 →
        (f n : ℤ) =
          ([1, 2, 4, 9, 17, 25, 59, 67, 176, 226, 578, 628, 1340, 1876, 4472, 5728,
            13952] : List ℤ).getD (n - 1) 0)) →
    ∀ m j : ℕ, 18 ≤ m → m < j → j ≤ m + m / 2 → ¬ f m ∣ f j

/-- **H2 (far case).** For every sequence `f : ℕ → ℕ` obeying the A065026 linear
recurrence past `n = 17` and the 17 seed values, no term at an index `m ≥ 18`
divides a strictly later term `j` strictly between the near window and the square
bound `j < m^2`. -/
def H2 : Prop :=
  ∀ f : ℕ → ℕ,
    ((∀ n : ℕ, 17 < n →
        (f n : ℤ) = 2 * (f (n - 2) : ℤ) + 4 * (f (n - 4) : ℤ) - 2 * (f (n - 6) : ℤ)) ∧
     (∀ n : ℕ, 1 ≤ n → n ≤ 17 →
        (f n : ℤ) =
          ([1, 2, 4, 9, 17, 25, 59, 67, 176, 226, 578, 628, 1340, 1876, 4472, 5728,
            13952] : List ℤ).getD (n - 1) 0)) →
    ∀ m j : ℕ, 18 ≤ m → m + m / 2 < j → j < m ^ 2 → ¬ f m ∣ f j


/-! ## The near/far ⇒ rung-5 core (genuine content of this step) -/

/-- **near + far ⇒ rung 5.** If a sequence `f` has no near divisibility
(`18 ≤ m < j ≤ m + m/2`) and no far divisibility (`m + m/2 < j < m^2`), then
every divisor index `m` of `f n` with `18 ≤ m < n` satisfies `m^2 ≤ n`.  This is
rung 5 with `Dset` inlined: the divisor-index condition
`18 ≤ m ∧ m < n ∧ f m ∣ f n` is exactly membership in
`(Finset.Ico 18 n).filter (fun k => f k ∣ f n)` (the definition of `Dset f n`).
Proof: contrapose `m^2 ≤ n` as `n < m^2` and split on the trichotomy
`n ≤ m + m/2` (near) versus `m + m/2 < n` (far); either branch contradicts the
divisibility. -/
lemma rung5_of_near_far (f : ℕ → ℕ)
    (hnear : ∀ m j : ℕ, 18 ≤ m → m < j → j ≤ m + m / 2 → ¬ f m ∣ f j)
    (hfar : ∀ m j : ℕ, 18 ≤ m → m + m / 2 < j → j < m ^ 2 → ¬ f m ∣ f j) :
    ∀ n m : ℕ, 18 ≤ m → m < n → f m ∣ f n → m ^ 2 ≤ n := by
  intro n m hm hn hdvd
  by_contra hnot
  have hlt : n < m ^ 2 := Nat.lt_of_not_ge hnot
  by_cases hj : n ≤ m + m / 2
  · exact hnear m n hm hn hj hdvd
  · exact hfar m n hm (by omega) hlt hdvd

/-- Rung 5 in the repository's `Dset`-shaped (Finset-filter) form. -/
lemma rung5_Dset_form (f : ℕ → ℕ)
    (hnear : ∀ m j : ℕ, 18 ≤ m → m < j → j ≤ m + m / 2 → ¬ f m ∣ f j)
    (hfar : ∀ m j : ℕ, 18 ≤ m → m + m / 2 < j → j < m ^ 2 → ¬ f m ∣ f j) :
    ∀ n m : ℕ, m ∈ (Finset.Ico 18 n).filter (fun k => f k ∣ f n) → m ^ 2 ≤ n := by
  intro n m hm
  have hm' : 18 ≤ m ∧ m < n ∧ f m ∣ f n := by
    simp only [Finset.mem_filter, Finset.mem_Ico] at hm
    tauto
  exact rung5_of_near_far f hnear hfar n m hm'.1 hm'.2.1 hm'.2.2

namespace Worker485
/-! ## Part 0. The repository's `bSeq`, copied verbatim

Verbatim copy of `reductions/oeis-a065026.R1.lean` lines 9–32 (the `private`
definitions `bQuad` and `bSeq`; the same block Worker417 and Worker423 copied;
the repository definitions are `private`, so they cannot be imported by name).
Only the `private` keyword is dropped from `bSeq`. -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private def bQuad : ℕ → ℕ × ℕ × ℕ × ℕ
  | 0 => (578, 628, 1340, 1876)
  | k + 1 =>
    let q := bQuad k
    let x2 := q.2.1
    let x3 := q.2.2.1
    let x4 := q.2.2.2
    let x5 := x4 + x3 + 2 * x2
    (x3, x4, x5, x5 + 2 * x2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private def bSeq (n : ℕ) : ℕ :=
  if n = 0 then 0
  else if n = 1 then 1
  else if n = 2 then 2
  else if n = 3 then 4
  else if n = 4 then 9
  else if n = 5 then 17
  else if n = 6 then 25
  else if n = 7 then 59
  else if n = 8 then 67
  else if n = 9 then 176
  else if n = 10 then 226
  else if n % 2 = 1 then (bQuad ((n - 11) / 2)).1
  else (bQuad ((n - 12) / 2)).2.1

/-! ### Sanity pins: the copy IS the repository sequence's data (Worker417)

Each pin is a closed kernel computation (`rfl`), so the copy cannot silently
drift from the repository's greedy sequence: the 17 seed values of
`OMA.R_oeis_a065026_R3.H1` (conjunct 2's seed list) are reproduced, and the
first recurrence step at `n = 18` holds in the exact integer shape of H1's
first conjunct. -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

lemma seed_1 : bSeq 1 = 1 := by rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma seed_2 : bSeq 2 = 2 := by rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma seed_3 : bSeq 3 = 4 := by rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma seed_4 : bSeq 4 = 9 := by rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma seed_5 : bSeq 5 = 17 := by rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma seed_6 : bSeq 6 = 25 := by rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma seed_7 : bSeq 7 = 59 := by rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma seed_8 : bSeq 8 = 67 := by rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma seed_9 : bSeq 9 = 176 := by rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma seed_10 : bSeq 10 = 226 := by rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma seed_11 : bSeq 11 = 578 := by rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma seed_12 : bSeq 12 = 628 := by rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma seed_13 : bSeq 13 = 1340 := by rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma seed_14 : bSeq 14 = 1876 := by rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma seed_15 : bSeq 15 = 4472 := by rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma seed_16 : bSeq 16 = 5728 := by rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma seed_17 : bSeq 17 = 13952 := by rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- First recurrence step of H1's first conjunct, at `n = 18`, over ℤ (the shape
of `OMA.R_oeis_a065026_R3.H1`): `2*bSeq 16 + 4*bSeq 14 - 2*bSeq 12 = bSeq 18`. -/
example : (2 * (bSeq 16 : ℤ) + 4 * (bSeq 14 : ℤ) - 2 * (bSeq 12 : ℤ)) = (bSeq 18 : ℤ) := by rfl

/-! ## Part 0b. The seed-product bound (R4a) — reproduced locally from Worker420

Worker420's `seedProd_real` proves exactly the `hseed` hypothesis of Worker417's
`prod_union_growth_bSeq` (and hence of Worker425's `CORE_from_915_2C`):

    (R4a)  ∏ m ∈ Finset.Icc 1 17, (bSeq m : ℝ) ≤ (2 : ℝ) ^ 121

Worker files are NOT imported (OWNER_PLAN §5 isolation discipline), so the proof
is reproduced here verbatim against the SAME verbatim `bQuad`/`bSeq` copy and the
SAME 17 seed `rfl` pins above: peel the product top-down with 17
`Finset.prod_Icc_succ_top` rewrites down to `Icc 1 0 = ∅`, rewrite each factor by
the corresponding `seed_k`, and finish the exact arithmetic with `norm_num`.
This is the R4a discharge that Worker429 folded into `CORE_from_915_2C`
(inherited unchanged by worker 435). -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- The exact finite-product form of the seed product (Worker420). -/
lemma prod_Icc_1_17_bSeq : ∏ m ∈ Finset.Icc 1 17, bSeq m
    = 1*2*4*9*17*25*59*67*176*226*578*628*1340*1876*4472*5728*13952 := by
  rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ 16 + 1),
      Finset.prod_Icc_succ_top (by omega : 1 ≤ 15 + 1),
      Finset.prod_Icc_succ_top (by omega : 1 ≤ 14 + 1),
      Finset.prod_Icc_succ_top (by omega : 1 ≤ 13 + 1),
      Finset.prod_Icc_succ_top (by omega : 1 ≤ 12 + 1),
      Finset.prod_Icc_succ_top (by omega : 1 ≤ 11 + 1),
      Finset.prod_Icc_succ_top (by omega : 1 ≤ 10 + 1),
      Finset.prod_Icc_succ_top (by omega : 1 ≤ 9 + 1),
      Finset.prod_Icc_succ_top (by omega : 1 ≤ 8 + 1),
      Finset.prod_Icc_succ_top (by omega : 1 ≤ 7 + 1),
      Finset.prod_Icc_succ_top (by omega : 1 ≤ 6 + 1),
      Finset.prod_Icc_succ_top (by omega : 1 ≤ 5 + 1),
      Finset.prod_Icc_succ_top (by omega : 1 ≤ 4 + 1),
      Finset.prod_Icc_succ_top (by omega : 1 ≤ 3 + 1),
      Finset.prod_Icc_succ_top (by omega : 1 ≤ 2 + 1),
      Finset.prod_Icc_succ_top (by omega : 1 ≤ 1 + 1),
      Finset.prod_Icc_succ_top (by omega : 1 ≤ 0 + 1),
      Finset.Icc_eq_empty_of_lt (by omega : 0 < 1),
      Finset.prod_empty]
  norm_num
  simp only [seed_1, seed_2, seed_3, seed_4, seed_5, seed_6, seed_7, seed_8,
    seed_9, seed_10, seed_11, seed_12, seed_13, seed_14, seed_15, seed_16,
    seed_17]
  norm_num
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- **(R4a), ℕ form** — the product of the 17 seeds is at most `2^121`
(Worker420's `seedProd_nat`). -/
theorem seedProd_nat : ∏ m ∈ Finset.Icc 1 17, bSeq m ≤ 2 ^ 121 := by
  rw [prod_Icc_1_17_bSeq]
  norm_num
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- **(R4a), ℝ form** — exactly the `hseed` hypothesis of
`prod_union_growth_bSeq` (Worker420's `seedProd_real`): this is the fact
Worker429 discharges internally (inherited by worker 435), so
`CORE_from_915_2C` no longer takes `hseed`
as an explicit hypothesis. -/
theorem seedProd_real : ∏ m ∈ Finset.Icc 1 17, (bSeq m : ℝ) ≤ (2 : ℝ) ^ 121 := by
  rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ 16 + 1),
      Finset.prod_Icc_succ_top (by omega : 1 ≤ 15 + 1),
      Finset.prod_Icc_succ_top (by omega : 1 ≤ 14 + 1),
      Finset.prod_Icc_succ_top (by omega : 1 ≤ 13 + 1),
      Finset.prod_Icc_succ_top (by omega : 1 ≤ 12 + 1),
      Finset.prod_Icc_succ_top (by omega : 1 ≤ 11 + 1),
      Finset.prod_Icc_succ_top (by omega : 1 ≤ 10 + 1),
      Finset.prod_Icc_succ_top (by omega : 1 ≤ 9 + 1),
      Finset.prod_Icc_succ_top (by omega : 1 ≤ 8 + 1),
      Finset.prod_Icc_succ_top (by omega : 1 ≤ 7 + 1),
      Finset.prod_Icc_succ_top (by omega : 1 ≤ 6 + 1),
      Finset.prod_Icc_succ_top (by omega : 1 ≤ 5 + 1),
      Finset.prod_Icc_succ_top (by omega : 1 ≤ 4 + 1),
      Finset.prod_Icc_succ_top (by omega : 1 ≤ 3 + 1),
      Finset.prod_Icc_succ_top (by omega : 1 ≤ 2 + 1),
      Finset.prod_Icc_succ_top (by omega : 1 ≤ 1 + 1),
      Finset.prod_Icc_succ_top (by omega : 1 ≤ 0 + 1),
      Finset.Icc_eq_empty_of_lt (by omega : 0 < 1),
      Finset.prod_empty]
  norm_num
  simp only [seed_1, seed_2, seed_3, seed_4, seed_5, seed_6, seed_7, seed_8,
    seed_9, seed_10, seed_11, seed_12, seed_13, seed_14, seed_15, seed_16,
    seed_17]
  norm_num

/-! ## Part 0c. The (R4d) numerical slack — reproved verbatim from Worker430

Worker430 discharged the (R4d) slot

    (R4d)  `hnum : (2:ℝ)^121 * (3/2:ℝ) ≤ s^150`

for the growth base `s = y1^(1/2)`, where `y1 ≈ 3.0861` is the dominant root
of the recurrence's characteristic cubic `y^3 - 2y^2 - 4y + 2` (OWNER_PLAN
§4). The chain is Worker404's `num_core` `(77/25)^75 > (3/2)*2^121` (exact
`norm_num` rational arithmetic, ~140-digit integers; no kernel `decide`, no
numerical sweep) plus `s^150 = (s^2)^75 = y1^75 ≥ (77/25)^75` for any real
`s` with `s^2 = y1` and `y1 ≥ 77/25` (the sign of `s` is irrelevant for the
even exponent 150). Worker435 folds this into `CORE_from_915_2C`: the `hnum`
hypothesis is replaced by the tying hypotheses `hy1`/`hsq2`, discharged
internally by `hnum_of_sq`. -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- **Provenance of the `y1 ≥ 77/25` hypothesis (the cubic's dominant root)**
(Worker430, verbatim). The characteristic cubic of the recurrence (OWNER_PLAN
§4), `p(y) = y^3 - 2y^2 - 4y + 2`, has its dominant root `y1 ≈ 3.0861` above
`77/25 = 3.08`: `p(77/25) = -1167/15625 < 0` and `p(4) = 18 > 0`, so by the
intermediate value theorem a root lies in `[77/25, 4]`. This certifies that
the `hy1` hypothesis of the R4d lemmas is satisfiable by the actual growth
base; it does NOT assume the growth sandwich (R4b/R4c), which stays open. -/
theorem exists_root_ge_77_25 :
    ∃ y1 ∈ Set.Icc ((77 : ℝ) / 25) (4 : ℝ),
      y1 ^ 3 - 2 * y1 ^ 2 - 4 * y1 + 2 = 0 := by
  have hle : (77 : ℝ) / 25 ≤ (4 : ℝ) := by norm_num
  have hcont : ContinuousOn (fun y : ℝ => y ^ 3 - 2 * y ^ 2 - 4 * y + 2)
      (Set.Icc ((77 : ℝ) / 25) (4 : ℝ)) :=
    (by continuity : Continuous (fun y : ℝ => y ^ 3 - 2 * y ^ 2 - 4 * y + 2)).continuousOn
  have h0 : (0 : ℝ) ∈ Set.Icc
      ((fun y : ℝ => y ^ 3 - 2 * y ^ 2 - 4 * y + 2) ((77 : ℝ) / 25))
      ((fun y : ℝ => y ^ 3 - 2 * y ^ 2 - 4 * y + 2) (4 : ℝ)) := by
    simp only [Set.mem_Icc]
    constructor <;> norm_num
  have himg : (0 : ℝ) ∈ (fun y : ℝ => y ^ 3 - 2 * y ^ 2 - 4 * y + 2) ''
      Set.Icc ((77 : ℝ) / 25) (4 : ℝ) :=
    intermediate_value_Icc hle hcont h0
  rw [Set.mem_image] at himg
  obtain ⟨y1, hy1, hroot⟩ := himg
  exact ⟨y1, hy1, hroot⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- **The §3 numerical core — verbatim reproval of Worker404's `num_core`**
(Worker430, verbatim). `(77/25)^75 > (3/2) * 2^121`, checked directly by
`norm_num` (exact rational arithmetic on ~140-digit integers; no kernel
`decide`, no numerical sweep). -/
lemma num_core : ((77 : ℝ) / 25) ^ (75 : ℕ) > (3 / 2 : ℝ) * (2 : ℝ) ^ (121 : ℕ) := by
  norm_num
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- **(R4d) DISCHARGED — the numerical slack, in square-characterization
form** (Worker430's `hnum_of_sq`, verbatim). For `s, y1` with `s^2 = y1` (i.e.
`s` is a square root of `y1`; in particular `s = y1^(1/2)`, since
`Real.sq_sqrt` and `Real.sq_rpow` give that reading) and `y1 ≥ 77/25`, the
(R4d) inequality of the growth interface

    `(2 : ℝ) ^ 121 * (3 / 2 : ℝ) ≤ s ^ 150`

holds. Proof: `s^150 = (s^2)^75 = y1^75 ≥ (77/25)^75 > (3/2)*2^121`, where
the last step is Worker404's `num_core`. The sign of `s` is irrelevant for
the even exponent 150. -/
theorem hnum_of_sq (y1 s : ℝ) (hsq2 : s ^ 2 = y1) (hy1 : (77 : ℝ) / 25 ≤ y1) :
    (2 : ℝ) ^ 121 * (3 / 2 : ℝ) ≤ s ^ 150 := by
  have h75 : (2 : ℝ) ^ 121 * (3 / 2 : ℝ) < y1 ^ (75 : ℕ) := by
    calc (2 : ℝ) ^ 121 * (3 / 2 : ℝ)
        = (3 / 2 : ℝ) * (2 : ℝ) ^ 121 := by ring
      _ < ((77 : ℝ) / 25) ^ (75 : ℕ) := num_core
      _ ≤ y1 ^ (75 : ℕ) := pow_le_pow_left₀ (by norm_num) hy1 75
  have hpow : s ^ 150 = y1 ^ (75 : ℕ) := by
    have h1 : s ^ 150 = (s ^ 2) ^ 75 := by
      rw [show (150 : ℕ) = 2 * 75 by rfl, pow_mul]
    rw [h1, hsq2]
  linarith
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- **(R4d) DISCHARGED at the literal `s = Real.sqrt y1` form** (Worker430's
`hnum_sqrt`, verbatim). -/
theorem hnum_sqrt (y1 : ℝ) (hy1 : (77 : ℝ) / 25 ≤ y1) :
    (2 : ℝ) ^ 121 * (3 / 2 : ℝ) ≤ (Real.sqrt y1) ^ 150 :=
  hnum_of_sq y1 (Real.sqrt y1) (Real.sq_sqrt (by linarith)) hy1
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- **(R4d) DISCHARGED at the literal `s = y1^(1/2)` (rpow) form** (Worker430's
`hnum_rpow`, verbatim). -/
theorem hnum_rpow (y1 : ℝ) (hy1 : (77 : ℝ) / 25 ≤ y1) :
    (2 : ℝ) ^ 121 * (3 / 2 : ℝ) ≤ (y1 ^ (1 / (2 : ℝ))) ^ (150 : ℕ) := by
  rw [(Real.sqrt_eq_rpow y1).symm]
  exact hnum_sqrt y1 hy1
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

-- smoke test (Worker430, verbatim): the lemmas fire at the boundary `y1 = 77/25`
example : (2 : ℝ) ^ 121 * (3 / 2 : ℝ) ≤ (Real.sqrt ((77 : ℝ) / 25)) ^ 150 :=
  hnum_sqrt ((77 : ℝ) / 25) (by norm_num)

/-! ## Part 0d. NEW (worker 439): the instantiation `s := Real.sqrt y1` —
the three tying slots `hy1`, `hsq2`, `hs : 1 < s` handled for the ACTUAL
dominant root

Worker-435's `CORE_from_915_2C` carries the three tying slots

    (hy1 : (77 : ℝ) / 25 ≤ y1)   (hsq2 : s ^ 2 = y1)   (hs : 1 < s)   -- R4e

as EXPLICIT hypotheses on a free real `s`. This part fixes the growth base at
the actual dominant root of the recurrence's characteristic cubic
`y^3 - 2y^2 - 4y + 2` (OWNER_PLAN §4; `y1 ≈ 3.0861`) by instantiating

    s := Real.sqrt y1

and DISCHARGES the slots that the instantiation turns into theorems:

  * `hsq2` becomes `(Real.sqrt y1) ^ 2 = y1` — DISCHARGED by `hsq2_sqrt`
    (`Real.sq_sqrt` at `0 ≤ y1`, supplied by `hy1`);
  * R4e `hs : 1 < s` becomes `1 < Real.sqrt y1` — DISCHARGED by `hs_sqrt`
    from `hy1` alone (since `77/25 > 1`, we get `1^2 < y1`, then
    `Real.lt_sqrt`).

The remaining slot `hy1 : (77:ℝ)/25 ≤ y1` is a property of the ACTUAL dominant
root: it is certified satisfiable by `exists_root_ge_77_25` (Part 0c — IVT:
`p(77/25) = -1167/15625 < 0`, `p(4) = 18 > 0`, so a root lies in `[77/25, 4]`)
and repackaged below as `hy1_of_dominant_root`. It is the ONLY tying
hypothesis left in Part 6's `CORE_from_915_2C`. -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- **(tying slot `hy1`, PROVED for the actual dominant root).** The dominant
root of the characteristic cubic satisfies the growth-base lower bound
`y1 ≥ 77/25`: by Part 0c's `exists_root_ge_77_25` (IVT: the cubic is negative
at `77/25`, positive at `4`), a root `y1 ∈ [77/25, 4]` exists, and every such
root satisfies `hy1`. -/
theorem hy1_of_dominant_root :
    ∃ y1 : ℝ, (77 : ℝ) / 25 ≤ y1 ∧ y1 ^ 3 - 2 * y1 ^ 2 - 4 * y1 + 2 = 0 := by
  obtain ⟨y1, hy1, hroot⟩ := exists_root_ge_77_25
  exact ⟨y1, hy1.1, hroot⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- **(tying slot `hsq2`, DISCHARGED by the instantiation `s := Real.sqrt y1`).**
`(Real.sqrt y1) ^ 2 = y1` — `Real.sq_sqrt` at `0 ≤ y1` (which `hy1` supplies). -/
theorem hsq2_sqrt (y1 : ℝ) (hy1 : (77 : ℝ) / 25 ≤ y1) :
    (Real.sqrt y1) ^ 2 = y1 :=
  Real.sq_sqrt (by linarith)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- **(R4e slot `hs : 1 < s`, DISCHARGED by the instantiation `s := Real.sqrt y1`).**
From `hy1 : 77/25 ≤ y1` and `1 < 77/25` we get `1^2 < y1`, hence
`1 < Real.sqrt y1` (`Real.lt_sqrt_of_sq_lt`). This is the R4e discharge:
worker-435's open slot `hs` is no longer a hypothesis once `s` is fixed to
`Real.sqrt y1`. -/
theorem hs_sqrt (y1 : ℝ) (hy1 : (77 : ℝ) / 25 ≤ y1) : 1 < Real.sqrt y1 :=
  Real.lt_sqrt_of_sq_lt (by
    have hsq : (1 : ℝ) ^ 2 = 1 := by norm_num
    have h1 : (1 : ℝ) < y1 := by
      have : (1 : ℝ) < (77 : ℝ) / 25 := by norm_num
      linarith
    linarith)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- The instantiation, packaged: the actual dominant root `y1` (a root of the
characteristic cubic in `[77/25, 4]`, Part 0c) satisfies the tying slot `hy1`,
and `s := Real.sqrt y1` satisfies `hsq2` and R4e `hs : 1 < s` — all three at
once. -/
example : ∃ y1 : ℝ, (77 : ℝ) / 25 ≤ y1 ∧ y1 ^ 3 - 2 * y1 ^ 2 - 4 * y1 + 2 = 0 ∧
    (Real.sqrt y1) ^ 2 = y1 ∧ 1 < Real.sqrt y1 := by
  obtain ⟨y1, hy1, hroot⟩ := exists_root_ge_77_25
  exact ⟨y1, hy1.1, hroot, hsq2_sqrt y1 hy1.1, hs_sqrt y1 hy1.1⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

-- boundary smoke tests: the discharges fire at `y1 = 77/25`, below the actual
-- dominant root `y1 ≈ 3.0861` (no numerical sweep — pure `norm_num`/`linarith`)
example : (Real.sqrt ((77 : ℝ) / 25)) ^ 2 = (77 : ℝ) / 25 := hsq2_sqrt _ (by norm_num)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
example : 1 < Real.sqrt ((77 : ℝ) / 25) := hs_sqrt _ (by norm_num)

/-! ## Part 0e. NEW (worker 445): identifying the ACTUAL dominant root and
DISCHARGING the remaining tying hypothesis `hy1 : (77:ℝ)/25 ≤ y1`

Worker-439's `CORE_from_915_2C` (Part 6, copied verbatim below) leaves
`hy1 : (77:ℝ)/25 ≤ y1` as the ONLY tying hypothesis on the free real `y1`.
This part shows that `hy1` is a CONSEQUENCE of identifying `y1` as the
dominant root of the characteristic cubic `p(y) = y^3 - 2y^2 - 4y + 2`
(OWNER_PLAN §4; `y1 ≈ 3.0861`):

  * `cubic_neg_on_Icc`: `p(y) < 0` for every real `y ∈ [1, 77/25]` — on
    `[1, 2]` via the factorization `p(y) + 3 = (y-1)(y² - y - 5)` with
    `y² - y - 5 ≤ -3` (since `y ≤ 2` gives `y² ≤ 2y`); on `[2, 77/25]` via
    `p(y) - p(77/25) = (y - 77/25)·(y² + (77/25)y + (77/25)² - 2y - 154/25
    - 4)` where the bracket equals `y² + (27/25)y - 421/625 > 0` (since
    `y > 2` gives `y² > 4`) and `p(77/25) = -1167/15625 < 0`;
  * `hy1_of_root_ge_one`: any root `y1` of `p` with `1 ≤ y1` satisfies
    `77/25 ≤ y1` — a root strictly inside `[1, 77/25)` is impossible since
    `p < 0` there. THIS discharges the tying slot `hy1` from the root
    identification alone;
  * `dominant_root_unique`: the root ≥ 1 of `p` is unique — for two roots
    `y, z ≥ 77/25`, `p(y) - p(z) = (y - z)·(y² + yz + z² - 2y - 2z - 4)`
    with a strictly positive bracket, so `p(y) = p(z) = 0` forces `y = z`.
    This pins down the ACTUAL dominant root;
  * `dominantRoot := Classical.choose hy1_of_dominant_root` — the actual
    dominant root PICKED from worker-439's existential (Part 0d, itself
    packaged from Part 0c's IVT `exists_root_ge_77_25`), with
    `dominantRoot_isRoot`, `dominantRoot_ge_77_25`, `dominantRoot_gt_one`
    and the fully packaged `dominantRoot_spec` (the tying slot `hy1`, the
    root equation, and `hsq2`/R4e `hs` at `s = Real.sqrt dominantRoot`).

(That the two other roots of `p` lie below 1 is NOT needed and NOT proved:
`dominant_root_unique` pins the root ≥ 1 regardless.) -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- **The characteristic cubic is strictly negative on `[1, 77/25]`.**

On `[1, 2]`: `p(y) = -3 + (y-1)(y² - y - 5)`, with `(y - 1) ≥ 0` and
`y² - y - 5 ≤ -3` (from `y ≤ 2`, hence `y² ≤ 2y`).

On `[2, 77/25]`: `p(y) = p(77/25) + (y - 77/25)·B(y)` where
`B(y) = y² + (77/25)y + (77/25)² - 2y - 154/25 - 4 = y² + (27/25)y - 421/625`
(ring identity) is strictly positive (from `y > 2`, hence `y² > 4`), and
`y - 77/25 ≤ 0`, while `p(77/25) = -1167/15625 < 0` (exact `norm_num`). -/
lemma cubic_neg_on_Icc (y : ℝ) (h1 : 1 ≤ y) (h2 : y ≤ (77 : ℝ) / 25) :
    y ^ 3 - 2 * y ^ 2 - 4 * y + 2 < 0 := by
  by_cases hy2 : y ≤ 2
  · -- on [1, 2]: p(y) + 3 = (y-1)(y²-y-5) ≤ 0, so p(y) ≤ -3 < 0
    have hf : y ^ 3 - 2 * y ^ 2 - 4 * y + 5 = (y - 1) * (y ^ 2 - y - 5) := by ring
    have hneg : y ^ 2 - y - 5 ≤ -3 := by nlinarith
    have hprod : (y - 1) * (y ^ 2 - y - 5) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    nlinarith
  · -- on (2, 77/25]: p(y) - p(77/25) = (y - 77/25)·B(y) ≤ 0 and p(77/25) < 0
    have hy2' : (2 : ℝ) < y := by linarith
    have hp77 : ((77 : ℝ) / 25) ^ 3 - 2 * ((77 : ℝ) / 25) ^ 2
        - 4 * ((77 : ℝ) / 25) + 2 = -1167 / 15625 := by norm_num
    have hf : y ^ 3 - 2 * y ^ 2 - 4 * y + 2
        - (((77 : ℝ) / 25) ^ 3 - 2 * ((77 : ℝ) / 25) ^ 2
          - 4 * ((77 : ℝ) / 25) + 2)
        = (y - (77 : ℝ) / 25)
          * (y ^ 2 + (77 : ℝ) / 25 * y + ((77 : ℝ) / 25) ^ 2
            - 2 * y - 2 * ((77 : ℝ) / 25) - 4) := by ring
    have hf2 : y ^ 2 + (77 : ℝ) / 25 * y + ((77 : ℝ) / 25) ^ 2
        - 2 * y - 2 * ((77 : ℝ) / 25) - 4
        = y ^ 2 + (27 / 25 : ℝ) * y - 421 / 625 := by ring
    have hy2sq : (4 : ℝ) < y ^ 2 := by
      have hy2p : (0 : ℝ) < y + 2 := by linarith
      nlinarith
    have hbr : 0 < y ^ 2 + (27 / 25 : ℝ) * y - 421 / 625 := by nlinarith
    have hprod : (y - (77 : ℝ) / 25)
        * (y ^ 2 + (77 : ℝ) / 25 * y + ((77 : ℝ) / 25) ^ 2
          - 2 * y - 2 * ((77 : ℝ) / 25) - 4) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    nlinarith
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- **(tying slot `hy1`, DISCHARGED from the root identification).** Any root
`y1` of the characteristic cubic `y^3 - 2y^2 - 4y + 2` with `1 ≤ y1` — i.e.
the actual dominant root — satisfies `hy1 : (77:ℝ)/25 ≤ y1`: the cubic is
strictly negative on `[1, 77/25]` (`cubic_neg_on_Icc`), so a root strictly
below `77/25` cannot exist. Together with `dominant_root_unique` this shows
`hy1` holds for the ONE root of the cubic that is ≥ 1, which is exactly the
growth base `y1 ≈ 3.0861` of OWNER_PLAN §4. -/
theorem hy1_of_root_ge_one (y1 : ℝ)
    (hroot : y1 ^ 3 - 2 * y1 ^ 2 - 4 * y1 + 2 = 0) (hdom : 1 ≤ y1) :
    (77 : ℝ) / 25 ≤ y1 := by
  by_contra hcon
  have hcon' : y1 < (77 : ℝ) / 25 := lt_of_not_ge hcon
  have hneg := cubic_neg_on_Icc y1 hdom hcon'.le
  rw [hroot] at hneg
  exact lt_irrefl _ hneg
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- **The root ≥ 1 of the characteristic cubic is unique.** For two roots
`y, z` with `1 ≤ y`, `1 ≤ z` (hence `77/25 ≤ y, z` by `hy1_of_root_ge_one`):
`p(y) - p(z) = (y - z)·(y² + yz + z² - 2y - 2z - 4)` (ring), and the bracket
is strictly positive — writing `r = 77/25`, the three nonnegative products
`(y-r)(y+r-2) ≥ 0`, `(z-r)(z+r-2) ≥ 0`, `(y-r)(z-r) ≥ 0` give
`y² - 2y ≥ r² - 2r`, `z² - 2z ≥ r² - 2r`, `yz ≥ r(y+z) - r² ≥ r²`, so the
bracket is ≥ `3r² - 4r - 4 = 7587/625 > 0`. Hence `p(y) = p(z) = 0` forces
`y = z`. This PINS the actual dominant root: the root identification
hypotheses of `CORE_from_915_2C_of_dominant_root` determine `y1` uniquely. -/
theorem dominant_root_unique (y z : ℝ)
    (hy : y ^ 3 - 2 * y ^ 2 - 4 * y + 2 = 0)
    (hz : z ^ 3 - 2 * z ^ 2 - 4 * z + 2 = 0)
    (hyd : 1 ≤ y) (hzd : 1 ≤ z) : y = z := by
  have hy1 : (77 : ℝ) / 25 ≤ y := hy1_of_root_ge_one y hy hyd
  have hz1 : (77 : ℝ) / 25 ≤ z := hy1_of_root_ge_one z hz hzd
  have hf : y ^ 3 - 2 * y ^ 2 - 4 * y + 2 - (z ^ 3 - 2 * z ^ 2 - 4 * z + 2)
      = (y - z) * (y ^ 2 + y * z + z ^ 2 - 2 * y - 2 * z - 4) := by ring
  have hbr : 0 < y ^ 2 + y * z + z ^ 2 - 2 * y - 2 * z - 4 := by
    have p1 : 0 ≤ (y - (77 : ℝ) / 25) * (y + (77 : ℝ) / 25 - 2) :=
      mul_nonneg (by linarith) (by linarith)
    have p2 : 0 ≤ (z - (77 : ℝ) / 25) * (z + (77 : ℝ) / 25 - 2) :=
      mul_nonneg (by linarith) (by linarith)
    have p3 : 0 ≤ (y - (77 : ℝ) / 25) * (z - (77 : ℝ) / 25) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  have h0 : (y - z) * (y ^ 2 + y * z + z ^ 2 - 2 * y - 2 * z - 4) = 0 := by
    linarith
  rcases mul_eq_zero.mp h0 with h | h
  · linarith
  · linarith
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- **The actual dominant root, PICKED from `hy1_of_dominant_root`** (Part
0d — itself packaged from Part 0c's IVT `exists_root_ge_77_25`: the cubic is
`< 0` at `77/25` and `> 0` at `4`, so a root lies in `[77/25, 4]`). This is
the unique root of the characteristic cubic that is ≥ 1
(`dominant_root_unique`), i.e. the growth base `y1 ≈ 3.0861` of OWNER_PLAN
§4. `noncomputable` because it is a classical choice. -/
private noncomputable def dominantRoot : ℝ := Classical.choose hy1_of_dominant_root
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem dominantRoot_isRoot :
    dominantRoot ^ 3 - 2 * dominantRoot ^ 2 - 4 * dominantRoot + 2 = 0 :=
  (Classical.choose_spec hy1_of_dominant_root).2
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem dominantRoot_ge_77_25 : (77 : ℝ) / 25 ≤ dominantRoot :=
  (Classical.choose_spec hy1_of_dominant_root).1
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem dominantRoot_gt_one : 1 ≤ dominantRoot := by
  linarith [dominantRoot_ge_77_25]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- **The picked dominant root, fully packaged: every tying fact at once.**
The tying slot `hy1`, the root equation, `hsq2` at `s = Real.sqrt y1`, and
the R4e slot `hs : 1 < Real.sqrt y1` — all discharged (the last two via
Parts 0c/0d's `hsq2_sqrt`/`hs_sqrt` at the picked root). -/
theorem dominantRoot_spec :
    (77 : ℝ) / 25 ≤ dominantRoot ∧
    dominantRoot ^ 3 - 2 * dominantRoot ^ 2 - 4 * dominantRoot + 2 = 0 ∧
    1 ≤ dominantRoot ∧
    (Real.sqrt dominantRoot) ^ 2 = dominantRoot ∧
    1 < Real.sqrt dominantRoot :=
  ⟨dominantRoot_ge_77_25, dominantRoot_isRoot, dominantRoot_gt_one,
    hsq2_sqrt dominantRoot dominantRoot_ge_77_25,
    hs_sqrt dominantRoot dominantRoot_ge_77_25⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

-- smoke tests (no numerical sweep — pure `norm_num`/`linarith`):
-- `77/25` itself is NOT a root (p(77/25) = -1167/15625), so the root
-- hypotheses of `hy1_of_root_ge_one` genuinely single out the dominant root;
-- and the picked root's tying facts fire.
example : ¬(((77 : ℝ) / 25) ^ 3 - 2 * ((77 : ℝ) / 25) ^ 2
    - 4 * ((77 : ℝ) / 25) + 2 = 0) := by norm_num
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
example : (77 : ℝ) / 25 ≤ dominantRoot := dominantRoot_ge_77_25
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
example : (Real.sqrt dominantRoot) ^ 2 = dominantRoot :=
  (dominantRoot_spec).2.2.2.1
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
example : 1 < Real.sqrt dominantRoot := (dominantRoot_spec).2.2.2.2
/-! ## Part 1. Index sets and pair-sum hypothesis (copied from Worker417 / Worker402) -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- The explicit section-3 divisor index set (copied verbatim from Worker417 /
Worker402). For `b = bSeq` this is exactly `D(n)` of OWNER_PLAN §3. -/
private def Dset (b : ℕ → ℕ) (n : ℕ) : Finset ℕ :=
  (Finset.Ico 18 n).filter (fun m => b m ∣ b n)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

lemma mem_Dset {b : ℕ → ℕ} {n m : ℕ} :
    m ∈ Dset b n ↔ 18 ≤ m ∧ m < n ∧ b m ∣ b n := by
  simp only [Dset, Finset.mem_filter, Finset.mem_Ico, and_assoc]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- The section-3(c) pair-sum hypothesis (copied verbatim from Worker417 /
Worker402): any two distinct members of `S` sum to at most `n - 150`. -/
private def PairSumLe (S : Finset ℕ) (n : ℕ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b → a + b ≤ n - 150
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- **NEW (worker 425): the divisor INDEX set of `bSeq n` among ALL earlier
indices.** `m ∈ divIdx n` iff `1 ≤ m < n` and `bSeq m ∣ bSeq n`. This is the
index-side counterpart of the value-side `termDivisors n` (Part 5): the two
are tied together by `termDivisors_eq_image` below. -/
private def divIdx (n : ℕ) : Finset ℕ :=
  (Finset.Ico 1 n).filter (fun m => bSeq m ∣ bSeq n)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

lemma mem_divIdx {n m : ℕ} :
    m ∈ divIdx n ↔ 1 ≤ m ∧ m < n ∧ bSeq m ∣ bSeq n := by
  simp only [divIdx, Finset.mem_filter, Finset.mem_Ico, and_assoc]

/-! ## Part 2. Arithmetic core and the rung-2 assembly (copied from Worker417;
pieces originate with Worker409 / Worker405, not imported) -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- **Rung-2 ⟹ self-bound, general additive constant `K`** (Worker409 via
Worker417): from `6*a ≤ 5*n + K` and `K + 900 ≤ n` (`900 = 150*6`), `a ≤ n - 150`. -/
lemma le_sub_of_rung2_add (a n K : ℕ)
    (hrung : 6 * a ≤ 5 * n + K)
    (hthresh : K + 900 ≤ n) :
    a ≤ n - 150 := by
  -- 6*(a+150) = 6a + 900 ≤ (5n + K) + 900 ≤ 5n + n = 6n, so a + 150 ≤ n.
  have h1 : a + 150 ≤ n := by omega
  omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- Same-parity core (plan §4 step 5, Worker396's `nat_gap_key` via Worker417):
`m = 2*t + p`, `p ≤ 5`, `n = m + 2*j`, `t ≤ 5*j + 5` give `6*m ≤ 5*n + 15`. -/
theorem nat_gap_key (m t j p n : ℕ)
    (hm : m = 2 * t + p) (hp : p ≤ 5) (hn : n = m + 2 * j) (ht : t ≤ 5 * j + 5) :
    6 * m ≤ 5 * n + 15 := by
  have h1 : m ≤ 10 * j + 15 := by
    rw [hm]
    omega
  have h2 : 6 * m ≤ 5 * (m + 2 * j) + 15 := by
    have : 5 * (m + 2 * j) + 15 = 5 * m + (10 * j + 15) := by ring
    rw [this]
    omega
  rw [hn]
  exact h2
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- Cross-parity core: `m = 2*t + p`, `p ≤ 5`, `n = m + 2*j + 1`, `t ≤ 5*j + C`
give `6*m ≤ 5*n + 15 + 2*C`. `C` is a free parameter; nothing here pins it down. -/
theorem cross_gap_key (m t j p n C : ℕ)
    (hm : m = 2 * t + p) (hp : p ≤ 5) (hn : n = m + 2 * j + 1) (ht : t ≤ 5 * j + C) :
    6 * m ≤ 5 * n + 15 + 2 * C := by
  -- 5*n + 15 + 2C = 5m + (10j + 20 + 2C) ≥ 5m + m, since m = 2t + p ≤ 10j + 2C + 5.
  have h1 : m ≤ 10 * j + 2 * C + 5 := by
    rw [hm]
    omega
  have h2 : 6 * m ≤ 5 * (m + 2 * j + 1) + 15 + 2 * C := by
    have key : 5 * (m + 2 * j + 1) + 15 + 2 * C = 5 * m + (10 * j + 20 + 2 * C) := by ring
    rw [key]
    omega
  rw [hn]
  exact h2
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- **Conditional rung-2 assembly for the recurrence sequence** (Worker405 via
Worker417): under the explicit same-parity gap hypothesis `hSame` and
cross-parity gap hypothesis `hCross`, every actual divisibility
`b m ∣ b n` with `17 < m < n` obeys `6*m ≤ 5*n + 15 + 2*C`. -/
theorem rung2_conditional (b : ℕ → ℕ) (C : ℕ)
    (hSame : ∀ p t j, p ≤ 1 → 1 ≤ j →
      b (2 * t + p) ∣ b (2 * t + p + 2 * j) → t ≤ 5 * j + 5)
    (hCross : ∀ p t j, p ≤ 1 →
      b (2 * t + p) ∣ b (2 * t + p + (2 * j + 1)) → t ≤ 5 * j + C) :
    ∀ m n, 17 < m → m < n → b m ∣ b n → 6 * m ≤ 5 * n + 15 + 2 * C := by
  intro m n h17 hmn hdiv
  -- parity decomposition of m
  have hm : m = 2 * (m / 2) + m % 2 := by omega
  have hp : m % 2 ≤ 1 := by omega
  rcases Nat.mod_two_eq_zero_or_one (n - m) with hpar | hpar
  · -- same parity: n - m = 2*j, j ≥ 1
    have hj : n = m + 2 * ((n - m) / 2) := by omega
    have hj1 : 1 ≤ (n - m) / 2 := by omega
    have e1 : 2 * (m / 2) + m % 2 = m := by omega
    have e2 : m + 2 * ((n - m) / 2) = n := by omega
    have hd : b (2 * (m / 2) + m % 2) ∣ b (2 * (m / 2) + m % 2 + 2 * ((n - m) / 2)) := by
      rw [e1, e2]
      exact hdiv
    have ht : m / 2 ≤ 5 * ((n - m) / 2) + 5 :=
      hSame (m % 2) (m / 2) ((n - m) / 2) hp hj1 hd
    exact le_trans (nat_gap_key m (m / 2) ((n - m) / 2) (m % 2) n hm (by omega) hj ht)
      (by omega)
  · -- cross parity: n - m = 2*j + 1
    have hj : n = m + 2 * ((n - m) / 2) + 1 := by omega
    have e1 : 2 * (m / 2) + m % 2 = m := by omega
    have e2 : m + (2 * ((n - m) / 2) + 1) = n := by omega
    have hd : b (2 * (m / 2) + m % 2) ∣ b (2 * (m / 2) + m % 2 + (2 * ((n - m) / 2) + 1)) := by
      rw [e1, e2]
      exact hdiv
    have ht : m / 2 ≤ 5 * ((n - m) / 2) + C :=
      hCross (m % 2) (m / 2) ((n - m) / 2) hp hd
    exact cross_gap_key m (m / 2) ((n - m) / 2) (m % 2) n C hm (by omega) hj ht
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- **The rung-2 linear bound for the actual `bSeq`** (Worker405's
`rung2_bSeq` via Worker417). -/
theorem rung2_bSeq (C : ℕ)
    (hSame : ∀ p t j, p ≤ 1 → 1 ≤ j →
      bSeq (2 * t + p) ∣ bSeq (2 * t + p + 2 * j) → t ≤ 5 * j + 5)
    (hCross : ∀ p t j, p ≤ 1 →
      bSeq (2 * t + p) ∣ bSeq (2 * t + p + (2 * j + 1)) → t ≤ 5 * j + C) :
    ∀ m n, 17 < m → m < n → bSeq m ∣ bSeq n → 6 * m ≤ 5 * n + 15 + 2 * C :=
  rung2_conditional bSeq C hSame hCross

/-! ## Part 3. The self-bound (R3) and divisor-sum bound (Worker417) -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- **(R3) self-bound for the actual `bSeq`, threshold `n ≥ 915 + 2*C`**
(Worker417): the `hself` argument of Worker402's interface, DERIVED internally
from `rung2_bSeq`. -/
theorem self_bound_bSeq (C n : ℕ)
    (hSame : ∀ p t j, p ≤ 1 → 1 ≤ j →
      bSeq (2 * t + p) ∣ bSeq (2 * t + p + 2 * j) → t ≤ 5 * j + 5)
    (hCross : ∀ p t j, p ≤ 1 →
      bSeq (2 * t + p) ∣ bSeq (2 * t + p + (2 * j + 1)) → t ≤ 5 * j + C)
    (hthresh : 915 + 2 * C ≤ n) :
    ∀ a ∈ Dset bSeq n, a ≤ n - 150 := by
  intro a ha
  have ham : 18 ≤ a ∧ a < n ∧ bSeq a ∣ bSeq n := mem_Dset.mp ha
  -- rung-2 linear bound at the actual divisibility (Worker405's `rung2_bSeq`)
  have hrun : 6 * a ≤ 5 * n + 15 + 2 * C :=
    rung2_bSeq C hSame hCross a n (by omega) ham.2.1 ham.2.2
  -- re-associate into the single additive constant K = 15 + 2*C, then the
  -- Worker409 arithmetic core at the exact threshold K + 900 = 915 + 2*C
  have hbound : 6 * a ≤ 5 * n + (15 + 2 * C) := by omega
  exact le_sub_of_rung2_add a n (15 + 2 * C) hbound (by omega)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- **Case `S.card = 2`** (Worker402 via Worker417). -/
theorem sum_le_of_pair_sum_le_card_eq_two (S : Finset ℕ) (n : ℕ)
    (hcard : S.card = 2) (hpair : PairSumLe S n) :
    ∑ m ∈ S, m ≤ n - 150 := by
  have hpos : 0 < S.card := by omega
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
  have hcardE : (S.erase a).card = 1 := by
    rw [Finset.card_erase_of_mem ha, hcard]
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (S.erase a).card)
  have hbS : b ∈ S := Finset.mem_of_mem_erase hb
  have hab : a ≠ b := by
    intro h
    subst h
    exact (Finset.mem_erase.mp hb).1 rfl
  have hse : S.erase a = {b} := by
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcardE
    have hbx : b = x := by
      have : b ∈ ({x} : Finset ℕ) := by rw [← hx]; exact hb
      simpa using this
    rw [← hbx] at hx
    exact hx
  have hsub : S ⊆ ({a, b} : Finset ℕ) := by
    intro c hc
    by_cases hca : c = a
    · simp [hca]
    · have hcE : c ∈ S.erase a := Finset.mem_erase.mpr ⟨hca, hc⟩
      rw [hse] at hcE
      have hcb : c = b := Finset.mem_singleton.mp hcE
      rw [hcb]
      simp
  calc ∑ m ∈ S, m
      ≤ ∑ m ∈ ({a, b} : Finset ℕ), m :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => Nat.zero_le i)
    _ = a + b := Finset.sum_pair hab
    _ ≤ n - 150 := hpair a ha b hbS hab
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- **Case `S.card ≤ 1`** (Worker402 via Worker417). -/
theorem sum_le_of_pair_sum_le_card_le_one (S : Finset ℕ) (n : ℕ)
    (hcard : S.card ≤ 1) (hself : ∀ a ∈ S, a ≤ n - 150) :
    ∑ m ∈ S, m ≤ n - 150 := by
  have hsum : ∑ m ∈ S, m ≤ ∑ _x ∈ S, (n - 150) :=
    Finset.sum_le_sum (fun i hi => hself i hi)
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  have key : S.card * (n - 150) ≤ n - 150 := by
    rcases eq_or_ne S ∅ with hE | hE
    · simp [hE]
    · have h1 : S.card = 1 :=
        Nat.le_antisymm hcard (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hE))
      rw [h1]
      omega
  exact hsum.trans key
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- **Main arithmetic lemma** (Worker402 via Worker417). -/
theorem divisor_sum_interface_3c (S : Finset ℕ) (n : ℕ)
    (hcard : S.card ≤ 2)
    (hpair : PairSumLe S n)
    (hself : ∀ a ∈ S, a ≤ n - 150) :
    ∑ m ∈ S, m ≤ n - 150 := by
  rcases Nat.eq_or_lt_of_le hcard with h | h
  · exact sum_le_of_pair_sum_le_card_eq_two S n h hpair
  · exact sum_le_of_pair_sum_le_card_le_one S n (Nat.le_of_lt_succ h) hself
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- **The divisor-sum bound for the actual `bSeq` (section 3(c), conditional)**
(Worker417). -/
theorem divisor_sum_bound_3c_bSeq (C n : ℕ)
    (hSame : ∀ p t j, p ≤ 1 → 1 ≤ j →
      bSeq (2 * t + p) ∣ bSeq (2 * t + p + 2 * j) → t ≤ 5 * j + 5)
    (hCross : ∀ p t j, p ≤ 1 →
      bSeq (2 * t + p) ∣ bSeq (2 * t + p + (2 * j + 1)) → t ≤ 5 * j + C)
    (hcard : (Dset bSeq n).card ≤ 2)
    (hpair : PairSumLe (Dset bSeq n) n)
    (hthresh : 915 + 2 * C ≤ n) :
    ∑ m ∈ Dset bSeq n, m ≤ n - 150 :=
  divisor_sum_interface_3c (Dset bSeq n) n hcard hpair
    (self_bound_bSeq C n hSame hCross hthresh)

/-! ## Part 4. The real product-growth bound (Worker417) -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- **Product-growth step** (Worker402 via Worker417). -/
lemma prod_Dset_le (s : ℝ) (n : ℕ)
    (hs : 1 ≤ s)
    (hub : ∀ m, 18 ≤ m → (bSeq m : ℝ) ≤ s ^ m)
    (hsum : ∑ m ∈ Dset bSeq n, m ≤ n - 150) :
    ∏ m ∈ Dset bSeq n, (bSeq m : ℝ) ≤ s ^ (n - 150) :=
  calc ∏ m ∈ Dset bSeq n, (bSeq m : ℝ)
      ≤ ∏ m ∈ Dset bSeq n, s ^ m :=
        Finset.prod_le_prod (fun m _ => by exact_mod_cast Nat.zero_le (bSeq m))
          (fun m hm => hub m ((mem_Dset.mp hm).1))
    _ = s ^ (∑ m ∈ Dset bSeq n, m) := Finset.prod_pow_eq_pow_sum (Dset bSeq n) id s
    _ ≤ s ^ (n - 150) := pow_le_pow_right₀ hs hsum
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- **The seed-plus-divisor real product bound for the actual `bSeq`**
(Worker417's `prod_union_growth_bSeq`): under (R1), (R2), `hSame`, `hCross`,
the threshold `915 + 2*C ≤ n`, and the analytic growth hypotheses (R4a-R4e),

    `∏ m ∈ Icc 1 17 ∪ Dset bSeq n, (bSeq m : ℝ) < (bSeq n : ℝ)`. -/
theorem prod_union_growth_bSeq (s : ℝ) (C n : ℕ)
    (hSame : ∀ p t j, p ≤ 1 → 1 ≤ j →
      bSeq (2 * t + p) ∣ bSeq (2 * t + p + 2 * j) → t ≤ 5 * j + 5)
    (hCross : ∀ p t j, p ≤ 1 →
      bSeq (2 * t + p) ∣ bSeq (2 * t + p + (2 * j + 1)) → t ≤ 5 * j + C)
    (hseed : ∏ i ∈ Finset.Icc 1 17, (bSeq i : ℝ) ≤ (2 : ℝ) ^ 121)
    (hub : ∀ m, 18 ≤ m → (bSeq m : ℝ) ≤ s ^ m)
    (hlow : (s : ℝ) ^ n < (3 / 2 : ℝ) * (bSeq n : ℝ))
    (hnum : (2 : ℝ) ^ 121 * (3 / 2 : ℝ) ≤ s ^ 150)
    (hs : 1 < s)
    (hcard : (Dset bSeq n).card ≤ 2)
    (hpair : PairSumLe (Dset bSeq n) n)
    (hthresh : 915 + 2 * C ≤ n) :
    ∏ m ∈ Finset.Icc 1 17 ∪ Dset bSeq n, (bSeq m : ℝ) < (bSeq n : ℝ) := by
  -- the §3 divisor-sum bound for the actual bSeq (hself derived from rung2_bSeq)
  have hsum : ∑ m ∈ Dset bSeq n, m ≤ n - 150 :=
    divisor_sum_bound_3c_bSeq C n hSame hCross hcard hpair hthresh
  have hn : 150 ≤ n := by omega   -- subsumed by the rung-2 threshold 915 + 2*C ≤ n
  have hs0 : 0 < s := by linarith
  -- the seed index set and the divisor index set are disjoint
  have hdisj : Disjoint (Finset.Icc 1 17) (Dset bSeq n) :=
    Finset.disjoint_left.mpr (by
      intro m hm1 hm2
      have h1 : m ≤ 17 := (Finset.mem_Icc.mp hm1).2
      have h2 : 18 ≤ m := (mem_Dset.mp hm2).1
      omega)
  -- numerical slack: 2^121 ≤ (2/3) * s^150, from (2^121) * (3/2) ≤ s^150
  have hnum' : (2 : ℝ) ^ 121 ≤ (2 / 3 : ℝ) * s ^ 150 := by linarith
  have hpow : s ^ 150 * s ^ (n - 150) = s ^ n := by
    rw [← pow_add, Nat.add_sub_of_le hn]
  calc ∏ m ∈ Finset.Icc 1 17 ∪ Dset bSeq n, (bSeq m : ℝ)
      = (∏ m ∈ Finset.Icc 1 17, (bSeq m : ℝ)) * ∏ m ∈ Dset bSeq n, (bSeq m : ℝ) :=
        Finset.prod_union hdisj
    _ ≤ (2 : ℝ) ^ 121 * ∏ m ∈ Dset bSeq n, (bSeq m : ℝ) :=
        mul_le_mul_of_nonneg_right hseed
          (Finset.prod_nonneg (fun m _ => by exact_mod_cast Nat.zero_le (bSeq m)))
    _ ≤ (2 : ℝ) ^ 121 * s ^ (n - 150) :=
        mul_le_mul_of_nonneg_left (prod_Dset_le s n hs.le hub hsum)
          (pow_nonneg (by norm_num) 121)
    _ ≤ (2 / 3 : ℝ) * s ^ 150 * s ^ (n - 150) :=
        mul_le_mul_of_nonneg_right hnum' (pow_nonneg hs0.le _)
    _ = (2 / 3 : ℝ) * s ^ n := by rw [mul_assoc, hpow]
    _ < (bSeq n : ℝ) := by linarith

/-! ## Part 5. The value-side definitions (worker-25 / worker-423, verbatim)
and the NEW `termDivisors` product bridge -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- (worker-25.lean, verbatim) `bList n = [bSeq 1, ..., bSeq n]`. -/
private def bList : ℕ → List ℕ
  | 0 => []
  | n + 1 => bList n ++ [bSeq (n + 1)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- (worker-25.lean §4, verbatim) Pointwise product exclusion at `n`. -/
private def BSeqNoSubProdAt (n : ℕ) : Prop :=
  ¬ ∃ t ⊆ (bList (n - 1)).toFinset, t.Nonempty ∧ ∏ x ∈ t, x = bSeq n
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- (worker-25.lean §2, verbatim) The term divisors of `bSeq n`: the terms
`bSeq 1, …, bSeq (n-1)` that divide `bSeq n` (a Finset of VALUES). -/
private def termDivisors (n : ℕ) : Finset ℕ :=
  ((bList (n - 1)).toFinset).filter (fun d => d ∣ bSeq n)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- (worker-25.lean §2, verbatim) Worker 12's single remaining product
statement. -/
private def BSeqNoSubProd : Prop :=
  ∀ n : ℕ, 17 < n →
    ¬ ∃ t ⊆ (bList (n - 1)).toFinset, t.Nonempty ∧ ∏ x ∈ t, x = bSeq n
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- (worker-423.lean, verbatim) The above-threshold criterion: CORE of
OWNER_PLAN §2 restricted to `n ≥ N`. -/
private def CORE_from (N : ℕ) : Prop :=
  ∀ n : ℕ, N ≤ n → (∏ d ∈ termDivisors n, d) < bSeq n
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma mem_bList_iff (n x : ℕ) :
    x ∈ bList n ↔ ∃ i, 1 ≤ i ∧ i ≤ n ∧ bSeq i = x := by
  induction n with
  | zero =>
    simp only [bList, List.not_mem_nil, false_iff]
    rintro ⟨i, hi1, hi0, _⟩
    omega
  | succ n ih =>
    simp only [bList, List.mem_append, List.mem_singleton, ih]
    constructor
    · rintro (⟨i, hi1, hin, hix⟩ | rfl)
      · exact ⟨i, hi1, by omega, hix⟩
      · exact ⟨n + 1, by omega, by omega, rfl⟩
    · rintro ⟨i, hi1, hin1, rfl⟩
      by_cases hin : i ≤ n
      · exact Or.inl ⟨i, hi1, hin, rfl⟩
      · have : i = n + 1 := by omega
        subst this
        exact Or.inr rfl

/-! ### Positivity of every `bSeq` index ≥ 1 (worker-423) -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma bQuad_all_ge_one (k : ℕ) :
    1 ≤ (bQuad k).1 ∧ 1 ≤ (bQuad k).2.1 ∧
    1 ≤ (bQuad k).2.2.1 ∧ 1 ≤ (bQuad k).2.2.2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    simp only [bQuad]
    omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma bSeq_odd_tail (k : ℕ) : bSeq (2 * k + 11) = (bQuad k).1 := by
  unfold bSeq
  have h1 : 2 * k + 11 > 10 := by omega
  simp only [show 2 * k + 11 ≠ 0 by omega, show 2 * k + 11 ≠ 1 by omega,
    show 2 * k + 11 ≠ 2 by omega, show 2 * k + 11 ≠ 3 by omega,
    show 2 * k + 11 ≠ 4 by omega, show 2 * k + 11 ≠ 5 by omega,
    show 2 * k + 11 ≠ 6 by omega, show 2 * k + 11 ≠ 7 by omega,
    show 2 * k + 11 ≠ 8 by omega, show 2 * k + 11 ≠ 9 by omega,
    show 2 * k + 11 ≠ 10 by omega, show (2 * k + 11) % 2 = 1 by omega,
    show (2 * k + 11 - 11) / 2 = k by omega, ite_true, ite_false]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma bSeq_even_tail (k : ℕ) : bSeq (2 * k + 12) = (bQuad k).2.1 := by
  unfold bSeq
  simp only [show 2 * k + 12 ≠ 0 by omega, show 2 * k + 12 ≠ 1 by omega,
    show 2 * k + 12 ≠ 2 by omega, show 2 * k + 12 ≠ 3 by omega,
    show 2 * k + 12 ≠ 4 by omega, show 2 * k + 12 ≠ 5 by omega,
    show 2 * k + 12 ≠ 6 by omega, show 2 * k + 12 ≠ 7 by omega,
    show 2 * k + 12 ≠ 8 by omega, show 2 * k + 12 ≠ 9 by omega,
    show 2 * k + 12 ≠ 10 by omega, show (2 * k + 12) % 2 ≠ 1 by omega,
    show (2 * k + 12 - 12) / 2 = k by omega, ite_false]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma bSeq_ge_one {m : ℕ} (hm : 1 ≤ m) : 1 ≤ bSeq m := by
  by_cases hm10 : m ≤ 10
  · interval_cases m <;> decide
  · rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · obtain ⟨k, rfl⟩ : ∃ k, t = k + 6 := ⟨t - 6, by omega⟩
      rw [show (k + 6) + (k + 6) = 2 * k + 12 by omega, bSeq_even_tail]
      exact (bQuad_all_ge_one k).2.1
    · obtain ⟨k, rfl⟩ : ∃ k, t = k + 5 := ⟨t - 5, by omega⟩
      rw [show 2 * (k + 5) + 1 = 2 * k + 11 by omega, bSeq_odd_tail]
      exact (bQuad_all_ge_one k).1
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma bList_pos (n : ℕ) : ∀ x ∈ bList n, 1 ≤ x := by
  intro x hx
  rw [mem_bList_iff] at hx
  obtain ⟨i, hi1, _, rfl⟩ := hx
  exact bSeq_ge_one hi1
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma termDivisors_pos (n : ℕ) : ∀ d ∈ termDivisors n, 1 ≤ d := by
  intro d hd
  have hd' : d ∈ ((bList (n - 1)).toFinset).filter (fun e => e ∣ bSeq n) := hd
  exact bList_pos (n - 1) d (List.mem_toFinset.mp (Finset.mem_of_mem_filter d hd'))

/-! ### NEW (worker 425): strict monotonicity of `bSeq`

The `bQuad` components strictly increase (induction: the successor state is
`(q.2.2.1, q.2.2.2, x5, x5 + 2*x2)` with `x5 = q.2.2.2 + q.2.2.1 + 2*q.2.1`),
hence every consecutive pair of `bSeq` values increases — seeds by computation,
tail by the component inequalities and the odd/even tail formulas. -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma bQuad_lt (k : ℕ) :
    (bQuad k).1 < (bQuad k).2.1 ∧ (bQuad k).2.1 < (bQuad k).2.2.1 ∧
    (bQuad k).2.2.1 < (bQuad k).2.2.2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    simp only [bQuad]
    omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma bSeq_step (k : ℕ) : bSeq k < bSeq (k + 1) := by
  by_cases hk0 : k = 0
  · subst hk0
    decide
  · have hk1 : 1 ≤ k := by omega
    by_cases hk10 : k ≤ 10
    · interval_cases k <;> decide
    · -- k ≥ 11
      rcases Nat.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
      · -- k even, k ≥ 12: k = 2m + 12
        obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m + 12 := ⟨(k - 12) / 2, by omega⟩
        have h1 : bSeq (2 * m + 12) = (bQuad m).2.1 := bSeq_even_tail m
        have h2 : bSeq (2 * m + 12 + 1) = (bQuad m).2.2.1 := by
          rw [show 2 * m + 12 + 1 = 2 * (m + 1) + 11 by omega, bSeq_odd_tail]
          rfl
        rw [h1, h2]
        exact (bQuad_lt m).2.1
      · -- k odd, k ≥ 11: k = 2m + 11
        obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m + 11 := ⟨(k - 11) / 2, by omega⟩
        rw [bSeq_odd_tail, show 2 * m + 11 + 1 = 2 * m + 12 by omega, bSeq_even_tail]
        exact (bQuad_lt m).1
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma bSeq_strictMono : StrictMono bSeq :=
  strictMono_nat_of_lt_succ bSeq_step
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma bSeq_injective : Function.Injective bSeq := bSeq_strictMono.injective

/-! ### NEW (worker 425): the `termDivisors` product bridge

`termDivisors n` (values filtered out of `bList (n-1)`) is exactly the
`bSeq`-image of the divisor index set `divIdx n`; the image product is the
index product because `bSeq` is injective; and `divIdx n ⊆ Icc 1 17 ∪ Dset
bSeq n` because an index `1 ≤ m < n` is either a seed index `m ≤ 17` or a
tail index `18 ≤ m < n` dividing `bSeq n`. -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma termDivisors_eq_image (n : ℕ) : termDivisors n = (divIdx n).image bSeq := by
  ext d
  simp only [termDivisors, Finset.mem_filter, List.mem_toFinset, mem_bList_iff,
    Finset.mem_image, mem_divIdx]
  constructor
  · rintro ⟨⟨i, hi1, hin, hix⟩, hdvd⟩
    refine ⟨i, ⟨hi1, by omega, ?_⟩, hix⟩
    rw [hix]
    exact hdvd
  · rintro ⟨m, ⟨hm1, hmn, hdvd⟩, rfl⟩
    exact ⟨⟨m, hm1, by omega, rfl⟩, hdvd⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- **The value product equals the index product** (worker 425, NEW):
`∏ d ∈ termDivisors n, d = ∏ m ∈ divIdx n, bSeq m`, by the image identity and
injectivity of `bSeq`. -/
theorem prod_divIdx_eq (n : ℕ) : ∏ d ∈ termDivisors n, d = ∏ m ∈ divIdx n, bSeq m := by
  rw [termDivisors_eq_image, Finset.prod_image]
  intro m₁ hm₁ m₂ hm₂ h
  exact bSeq_injective h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- **The index set sits inside the seed-plus-divisor union** (worker 425, NEW):
`divIdx n ⊆ Icc 1 17 ∪ Dset bSeq n`. -/
theorem divIdx_subset (n : ℕ) :
    divIdx n ⊆ Finset.Icc 1 17 ∪ Dset bSeq n := by
  intro m hm
  have hm' := mem_divIdx.mp hm
  by_cases h17 : m ≤ 17
  · exact Finset.mem_union.mpr (Or.inl (Finset.mem_Icc.mpr ⟨by omega, h17⟩))
  · exact Finset.mem_union.mpr
      (Or.inr (Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨by omega, hm'.2.1⟩, hm'.2.2⟩))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- **The ℕ product over `termDivisors n` is bounded by the union product**
(worker 425, NEW): `∏ d ∈ termDivisors n, d ≤ ∏ m ∈ Icc 1 17 ∪ Dset bSeq n,
bSeq m`, in ℕ. -/
theorem prod_termDivisors_le_union (n : ℕ) :
    ∏ d ∈ termDivisors n, d ≤ ∏ m ∈ Finset.Icc 1 17 ∪ Dset bSeq n, bSeq m :=
  calc ∏ d ∈ termDivisors n, d
      = ∏ m ∈ divIdx n, bSeq m := prod_divIdx_eq n
    _ ≤ ∏ m ∈ Finset.Icc 1 17 ∪ Dset bSeq n, bSeq m :=
        Finset.prod_le_prod_of_subset_of_one_le' (divIdx_subset n)
          (fun m hm _ => bSeq_ge_one (by
            rcases Finset.mem_union.mp hm with h1 | h2
            · exact (Finset.mem_Icc.mp h1).1
            · have := (mem_Dset.mp h2).1
              omega))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- **The ℕ/real cast bridge** (worker 425, NEW): the real union product bound
casts back down to ℕ. -/
theorem prod_union_growth_lt_bSeq (n : ℕ)
    (hR : ∏ m ∈ Finset.Icc 1 17 ∪ Dset bSeq n, (bSeq m : ℝ) < (bSeq n : ℝ)) :
    ∏ m ∈ Finset.Icc 1 17 ∪ Dset bSeq n, bSeq m < bSeq n := by
  rw [← Nat.cast_prod] at hR
  exact Nat.cast_lt.mp hR
/-! ## Part 6. THE MAIN THEOREM (worker 439): exact `CORE_from (915 + 2*C)`
for `bSeq` with the growth base INSTANTIATED at `s := Real.sqrt y1` and R4e
DISCHARGED -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- **EXACT `CORE_from (915 + 2*C)` FOR THE ACTUAL `bSeq`, growth base
INSTANTIATED at `s := Real.sqrt y1`, R4a AND R4d AND R4e DISCHARGED
(worker 439; worker-435's `CORE_from_915_2C` with the tying slots `hsq2` and
R4e `hs` discharged by the instantiation `s := Real.sqrt y1`).**

The free real `s` binder of worker-435's version is GONE: the growth base is
fixed at the actual dominant root via `s := Real.sqrt y1`, so

  * the `hsq2` slot `(Real.sqrt y1) ^ 2 = y1` is discharged internally
    (`hsq2_sqrt`, Part 0d — `Real.sq_sqrt`);
  * the R4e slot `hs : 1 < Real.sqrt y1` is discharged internally (`hs_sqrt`,
    Part 0d — from `hy1` alone, since `77/25 > 1`);
  * R4a (`hseed`) stays discharged by the locally proved `seedProd_real`
    (Part 0b), and R4d (`hnum`) by `hnum_of_sq y1 (Real.sqrt y1)
    (hsq2_sqrt y1 hy1) hy1` (Part 0c), exactly as in worker-435.

The ONLY tying hypothesis left is `hy1 : (77:ℝ)/25 ≤ y1` — a property of the
actual dominant root, certified satisfiable by `exists_root_ge_77_25` /
`hy1_of_dominant_root` (Parts 0c/0d). The growth-sandwich slots `hub` (R4b)
and `hlow` (R4c) are restated at `Real.sqrt y1` and stay EXPLICIT, as do
`hSame`, `hCross` (constant `C`), R1 `hcard` and R2 `hpair`. Unconditional
CORE is NOT claimed; no growth-sandwich or R1/R2 content is proved here.

Proof route at each `n ≥ 915 + 2*C`: identical to worker-435's —
`prod_union_growth_bSeq` at `s := Real.sqrt y1` (R3 derived internally, R4a
by `seedProd_real`, R4d by the internal `hnum`, R4e by the internal `hs`),
`prod_union_growth_lt_bSeq` casts down to ℕ (`Nat.cast_prod`, `Nat.cast_lt`),
`prod_termDivisors_le_union` bridges the value product over `termDivisors n`
to the index product over `divIdx n ⊆ Icc 1 17 ∪ Dset bSeq n`. -/
theorem CORE_from_915_2C (C : ℕ)
    (hSame : ∀ p t j, p ≤ 1 → 1 ≤ j →
      bSeq (2 * t + p) ∣ bSeq (2 * t + p + 2 * j) → t ≤ 5 * j + 5)
    (hCross : ∀ p t j, p ≤ 1 →
      bSeq (2 * t + p) ∣ bSeq (2 * t + p + (2 * j + 1)) → t ≤ 5 * j + C)
    (hcard : ∀ n : ℕ, (Dset bSeq n).card ≤ 2)
    (hpair : ∀ n : ℕ, PairSumLe (Dset bSeq n) n)
    (y1 : ℝ)
    (hy1 : (77 : ℝ) / 25 ≤ y1)
    (hub : ∀ m, 18 ≤ m → (bSeq m : ℝ) ≤ (Real.sqrt y1) ^ m)
    (hlow : ∀ n : ℕ, (Real.sqrt y1) ^ n < (3 / 2 : ℝ) * (bSeq n : ℝ)) :
    CORE_from (915 + 2 * C) := by
  intro n hn
  -- the instantiation s := Real.sqrt y1 discharges the hsq2 slot (Part 0d)
  have hsq2 : (Real.sqrt y1) ^ 2 = y1 := hsq2_sqrt y1 hy1
  -- ... and the R4e slot hs : 1 < s (Part 0d)
  have hs : 1 < Real.sqrt y1 := hs_sqrt y1 hy1
  -- (R4d) DISCHARGED internally by Worker430's hnum_of_sq at s = Real.sqrt y1
  have hnum : (2 : ℝ) ^ 121 * (3 / 2 : ℝ) ≤ (Real.sqrt y1) ^ 150 :=
    hnum_of_sq y1 (Real.sqrt y1) hsq2 hy1
  -- the real union product bound at n (Worker417's assembly, R3 derived
  -- internally, R4a supplied by the locally proved `seedProd_real`, R4d and
  -- R4e by the internal discharges above)
  have hR : ∏ m ∈ Finset.Icc 1 17 ∪ Dset bSeq n, (bSeq m : ℝ) < (bSeq n : ℝ) :=
    prod_union_growth_bSeq (Real.sqrt y1) C n hSame hCross seedProd_real hub (hlow n)
      hnum hs (hcard n) (hpair n) hn
  -- cast down to ℕ, then bridge the value product over termDivisors n
  have hNat : ∏ m ∈ Finset.Icc 1 17 ∪ Dset bSeq n, bSeq m < bSeq n :=
    prod_union_growth_lt_bSeq n hR
  exact (prod_termDivisors_le_union n).trans_lt hNat

/-! ## Part 6b. NEW (worker 445): `CORE_from_915_2C` with the tying slot
`hy1` DISCHARGED at the actual dominant root -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- **`CORE_from (915 + 2*C)` at `s = Real.sqrt y1` with ALL THREE tying
facts DISCHARGED** (worker 445). For ANY real `y1` identified as the actual
dominant root of the characteristic cubic — i.e. a root `hroot` of
`y^3 - 2y^2 - 4y + 2` that is at least `1` (`hdom`; unique by
`dominant_root_unique`) — the tying slot

    `hy1 : (77 : ℝ) / 25 ≤ y1`

of worker-439's `CORE_from_915_2C` (Part 6) is DERIVED, not assumed
(`hy1_of_root_ge_one`, Part 0e: the cubic is strictly negative on
`[1, 77/25]`), while the `hsq2` slot `(Real.sqrt y1)^2 = y1` and the R4e
slot `hs : 1 < Real.sqrt y1` are discharged by the instantiation
`s := Real.sqrt y1` exactly as in worker-439 (Parts 0c/0d).

STILL EXPLICIT / UNPROVED HERE (not claimed, not pinned): `hSame`
(same-parity gaps), `hCross` (cross-parity gaps, constant `C`), R1 `hcard`,
R2 `hpair`, and the growth sandwich R4b `hub` / R4c `hlow` (restated at
`Real.sqrt y1`). NO growth-sandwich proof, NO R1/R2 proof, NO unconditional
CORE. -/
theorem CORE_from_915_2C_of_dominant_root (C : ℕ) (y1 : ℝ)
    (hroot : y1 ^ 3 - 2 * y1 ^ 2 - 4 * y1 + 2 = 0)
    (hdom : 1 ≤ y1)
    (hSame : ∀ p t j, p ≤ 1 → 1 ≤ j →
      bSeq (2 * t + p) ∣ bSeq (2 * t + p + 2 * j) → t ≤ 5 * j + 5)
    (hCross : ∀ p t j, p ≤ 1 →
      bSeq (2 * t + p) ∣ bSeq (2 * t + p + (2 * j + 1)) → t ≤ 5 * j + C)
    (hcard : ∀ n : ℕ, (Dset bSeq n).card ≤ 2)
    (hpair : ∀ n : ℕ, PairSumLe (Dset bSeq n) n)
    (hub : ∀ m, 18 ≤ m → (bSeq m : ℝ) ≤ (Real.sqrt y1) ^ m)
    (hlow : ∀ n : ℕ, (Real.sqrt y1) ^ n < (3 / 2 : ℝ) * (bSeq n : ℝ)) :
    CORE_from (915 + 2 * C) := by
  -- the tying slot hy1 DISCHARGED from the root identification (Part 0e);
  -- hsq2 and R4e hs are discharged internally by worker-439's theorem
  have hy1 : (77 : ℝ) / 25 ≤ y1 := hy1_of_root_ge_one y1 hroot hdom
  exact CORE_from_915_2C C hSame hCross hcard hpair y1 hy1 hub hlow
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- **`CORE_from (915 + 2*C)` PINNED at the picked actual dominant root**
(worker 445): `y1 := dominantRoot` (Part 0e — `Classical.choose` of
`hy1_of_dominant_root`, the unique root of the characteristic cubic ≥ 1 by
`dominant_root_unique`), growth base `s = Real.sqrt dominantRoot`, with the
tying slot `hy1` discharged internally. Only the analytic content remains
explicit: `hSame`, `hCross` (constant `C`), R1 `hcard`, R2 `hpair`, R4b
`hub`, R4c `hlow`. -/
theorem CORE_from_915_2C_dominantRoot (C : ℕ)
    (hSame : ∀ p t j, p ≤ 1 → 1 ≤ j →
      bSeq (2 * t + p) ∣ bSeq (2 * t + p + 2 * j) → t ≤ 5 * j + 5)
    (hCross : ∀ p t j, p ≤ 1 →
      bSeq (2 * t + p) ∣ bSeq (2 * t + p + (2 * j + 1)) → t ≤ 5 * j + C)
    (hcard : ∀ n : ℕ, (Dset bSeq n).card ≤ 2)
    (hpair : ∀ n : ℕ, PairSumLe (Dset bSeq n) n)
    (hub : ∀ m, 18 ≤ m → (bSeq m : ℝ) ≤ (Real.sqrt dominantRoot) ^ m)
    (hlow : ∀ n : ℕ, (Real.sqrt dominantRoot) ^ n < (3 / 2 : ℝ) * (bSeq n : ℝ)) :
    CORE_from (915 + 2 * C) :=
  CORE_from_915_2C_of_dominant_root C dominantRoot dominantRoot_isRoot
    dominantRoot_gt_one hSame hCross hcard hpair hub hlow

/-! ## Part 7. NEW (worker 451): the SMALL-INDEX OBSTRUCTION — the all-`n`
lower bound `hlow` of `CORE_from_915_2C_dominantRoot` is FALSE at the actual
dominant root (it already fails at `n = 1`)

Worker-445's `CORE_from_915_2C_dominantRoot` (Part 6b) carries the
growth-sandwich LOWER bound (R4c)

    (hlow : ∀ n : ℕ, (Real.sqrt dominantRoot) ^ n < (3 / 2 : ℝ) * (bSeq n : ℝ))

as an EXPLICIT hypothesis. This part proves that this ALL-`n` statement is
NOT satisfiable at the actual dominant root: it already fails at `n = 1`.
Indeed `bSeq 1 = 1` (the first seed), so `hlow 1` would read
`(Real.sqrt dominantRoot) ^ 1 < (3/2) * 1`, i.e. `Real.sqrt dominantRoot <
3/2`; but the dominant root satisfies `y1 ≥ 77/25 = 3.08 > 9/4 = (3/2)^2`
(`dominantRoot_ge_77_25`), hence `3/2 ≤ Real.sqrt dominantRoot`. This is the
concrete small-index obstruction: R4c is NOT a statement about all `n`, it
must be THRESHOLED (Part 8). No numerical sweep — pure `norm_num`/`linarith`
plus the already-proved `dominantRoot_ge_77_25`. -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- **`3/2 ≤ Real.sqrt dominantRoot`.** The dominant root is at least `77/25`
(`dominantRoot_ge_77_25`), and `77/25 > 9/4 = (3/2)^2`, so `(3/2)^2 ≤
dominantRoot`; `Real.le_sqrt'` (at `0 < 3/2`) turns this into
`3/2 ≤ Real.sqrt dominantRoot`. -/
lemma sqrt_dominantRoot_ge_three_halves :
    (3 / 2 : ℝ) ≤ Real.sqrt dominantRoot := by
  rw [Real.le_sqrt' (by norm_num : (0 : ℝ) < 3 / 2)]
  have h94 : (3 / 2 : ℝ) ^ 2 ≤ (77 : ℝ) / 25 := by norm_num
  linarith [dominantRoot_ge_77_25]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- **THE OBSTRUCTION AT `n = 1`: the all-`n` `hlow` instance fails.**
`¬((Real.sqrt dominantRoot) ^ 1 < (3 / 2 : ℝ) * (bSeq 1 : ℝ))`: with
`bSeq 1 = 1` (`seed_1`) and `(Real.sqrt dominantRoot) ^ 1 = Real.sqrt
dominantRoot`, the instance would say `Real.sqrt dominantRoot < 3/2`,
contradicting `sqrt_dominantRoot_ge_three_halves : 3/2 ≤ Real.sqrt
dominantRoot`. -/
lemma hlow_one_neg :
    ¬((Real.sqrt dominantRoot) ^ 1 < (3 / 2 : ℝ) * (bSeq 1 : ℝ)) := by
  intro h
  have hb1 : (bSeq 1 : ℝ) = 1 := by exact_mod_cast seed_1
  have hpow : (Real.sqrt dominantRoot) ^ 1 = Real.sqrt dominantRoot :=
    pow_one _
  rw [hb1, hpow] at h
  have h31 : (3 / 2 : ℝ) * (1 : ℝ) = 3 / 2 := by ring
  rw [h31] at h
  linarith [sqrt_dominantRoot_ge_three_halves]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- **THE SMALL-INDEX OBSTRUCTION (main statement of worker 451):** the
ALL-`n` growth-sandwich lower bound `hlow` of
`CORE_from_915_2C_dominantRoot` is FALSE at the actual dominant root — it is
refuted by the single index `n = 1` (`hlow_one_neg`). Consequently the R4c
slot cannot be stated for all `n`; it must be restricted to the tail `18 ≤ m`
(Part 8), where OWNER_PLAN §3's `y1^(m/2)/1.5 < bSeq m` is the intended
content and where the CORE proof ever uses it (`n ≥ 915 + 2*C ≥ 18`). -/
theorem not_all_n_hlow_at_dominantRoot :
    ¬(∀ n : ℕ, (Real.sqrt dominantRoot) ^ n < (3 / 2 : ℝ) * (bSeq n : ℝ)) := by
  intro h
  exact hlow_one_neg (h 1)

/-! ## Part 8. NEW (worker 451): the EXACT CONDITIONAL THRESHOLED INTERFACE —
`CORE_from (915 + 2*C)` with the growth lower bound `hlow` RESTRICTED to
`18 ≤ m` (full CORE reassembly)

Given Part 7's obstruction (the all-`n` `hlow` is false), the only viable form
of the R4c lower bound is the THRESHOLED one, restricted to `18 ≤ m`. This
part states and proves that interface: `CORE_from (915 + 2*C)` at
`y1 = dominantRoot`, `s = Real.sqrt dominantRoot`, with every hypothesis of
worker-445's `CORE_from_915_2C_dominantRoot` EXCEPT that `hlow` is now
`∀ m, 18 ≤ m → (Real.sqrt dominantRoot) ^ m < (3/2) * (bSeq m : ℝ)`. The
proof is worker-445's route (`prod_union_growth_bSeq` →
`prod_union_growth_lt_bSeq` → `prod_termDivisors_le_union`), instantiating
`hlow` only at the threshold index `n`, where `915 + 2*C ≤ n` gives `18 ≤ n`
by `omega`. This theorem is STRICTLY STRONGER (weaker hypotheses) than
`CORE_from_915_2C_dominantRoot`, whose all-`n` `hlow` is unsatisfiable by
Part 7. -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- **The exact conditional THRESHOLED interface** (worker 451): `CORE_from
(915 + 2*C)` for the actual `bSeq` at the picked dominant root, with the
R4c lower bound `hlow` restricted to `18 ≤ m`. All other slots are exactly
worker-445's: `hSame` (same-parity gaps), `hCross` (cross-parity gaps,
constant `C`), R1 `hcard`, R2 `hpair`, R4b `hub`. The tying facts `hy1`/`hsq2`/
R4e `hs` and R4a/R4d remain discharged internally, as in Part 6. -/
theorem CORE_from_915_2C_dominantRoot_hlow18 (C : ℕ)
    (hSame : ∀ p t j, p ≤ 1 → 1 ≤ j →
      bSeq (2 * t + p) ∣ bSeq (2 * t + p + 2 * j) → t ≤ 5 * j + 5)
    (hCross : ∀ p t j, p ≤ 1 →
      bSeq (2 * t + p) ∣ bSeq (2 * t + p + (2 * j + 1)) → t ≤ 5 * j + C)
    (hcard : ∀ n : ℕ, (Dset bSeq n).card ≤ 2)
    (hpair : ∀ n : ℕ, PairSumLe (Dset bSeq n) n)
    (hub : ∀ m, 18 ≤ m → (bSeq m : ℝ) ≤ (Real.sqrt dominantRoot) ^ m)
    (hlow : ∀ m, 18 ≤ m → (Real.sqrt dominantRoot) ^ m < (3 / 2 : ℝ) * (bSeq m : ℝ)) :
    CORE_from (915 + 2 * C) := by
  intro n hn
  -- tying facts discharged internally, exactly as in worker-445 Part 6
  have hsq2 : (Real.sqrt dominantRoot) ^ 2 = dominantRoot :=
    hsq2_sqrt dominantRoot dominantRoot_ge_77_25
  have hs : 1 < Real.sqrt dominantRoot :=
    hs_sqrt dominantRoot dominantRoot_ge_77_25
  have hnum : (2 : ℝ) ^ 121 * (3 / 2 : ℝ) ≤ (Real.sqrt dominantRoot) ^ 150 :=
    hnum_of_sq dominantRoot (Real.sqrt dominantRoot) hsq2 dominantRoot_ge_77_25
  -- the threshold index `n` (with `915 + 2*C ≤ n`) is in the `hlow` range `18 ≤ n`
  have hn18 : 18 ≤ n := by omega
  have hR : ∏ m ∈ Finset.Icc 1 17 ∪ Dset bSeq n, (bSeq m : ℝ) < (bSeq n : ℝ) :=
    prod_union_growth_bSeq (Real.sqrt dominantRoot) C n hSame hCross seedProd_real hub
      (hlow n hn18) hnum hs (hcard n) (hpair n) hn
  have hNat : ∏ m ∈ Finset.Icc 1 17 ∪ Dset bSeq n, bSeq m < bSeq n :=
    prod_union_growth_lt_bSeq n hR
  exact (prod_termDivisors_le_union n).trans_lt hNat

/-! ============================================================================
  Worker-423 band assembly, re-proved inside THIS file against the single
  `bQuad`/`bSeq`/`bList`/`termDivisors`/`BSeqNoSubProd`/`CORE_from` namespace
  above.  Worker-423's own definition block is intentionally NOT copied (it
  would be a second, non-interchangeable copy of the value-side definitions);
  the band lemmas below resolve `bSeq`, `bList`, `termDivisors`,
  `BSeqNoSubProdAt`, `BSeqNoSubProd` and `CORE_from` to the single copies
  provided by the worker-451 block.
============================================================================ -/

namespace Band
/-! ### Copied tail lemmas and the small supporting facts (worker-25.lean) -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma bSeq_odd_tail (k : ℕ) : bSeq (2 * k + 11) = (bQuad k).1 := by
  unfold bSeq
  have h1 : 2 * k + 11 > 10 := by omega
  simp only [show 2 * k + 11 ≠ 0 by omega, show 2 * k + 11 ≠ 1 by omega,
    show 2 * k + 11 ≠ 2 by omega, show 2 * k + 11 ≠ 3 by omega,
    show 2 * k + 11 ≠ 4 by omega, show 2 * k + 11 ≠ 5 by omega,
    show 2 * k + 11 ≠ 6 by omega, show 2 * k + 11 ≠ 7 by omega,
    show 2 * k + 11 ≠ 8 by omega, show 2 * k + 11 ≠ 9 by omega,
    show 2 * k + 11 ≠ 10 by omega, show (2 * k + 11) % 2 = 1 by omega,
    show (2 * k + 11 - 11) / 2 = k by omega, ite_true, ite_false]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma bSeq_even_tail (k : ℕ) : bSeq (2 * k + 12) = (bQuad k).2.1 := by
  unfold bSeq
  simp only [show 2 * k + 12 ≠ 0 by omega, show 2 * k + 12 ≠ 1 by omega,
    show 2 * k + 12 ≠ 2 by omega, show 2 * k + 12 ≠ 3 by omega,
    show 2 * k + 12 ≠ 4 by omega, show 2 * k + 12 ≠ 5 by omega,
    show 2 * k + 12 ≠ 6 by omega, show 2 * k + 12 ≠ 7 by omega,
    show 2 * k + 12 ≠ 8 by omega, show 2 * k + 12 ≠ 9 by omega,
    show 2 * k + 12 ≠ 10 by omega, show (2 * k + 12) % 2 ≠ 1 by omega,
    show (2 * k + 12 - 12) / 2 = k by omega, ite_false]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma mem_bList_iff (n x : ℕ) :
    x ∈ bList n ↔ ∃ i, 1 ≤ i ∧ i ≤ n ∧ bSeq i = x := by
  induction n with
  | zero =>
    simp only [bList, List.not_mem_nil, false_iff]
    rintro ⟨i, hi1, hi0, _⟩
    omega
  | succ n ih =>
    simp only [bList, List.mem_append, List.mem_singleton, ih]
    constructor
    · rintro (⟨i, hi1, hin, hix⟩ | rfl)
      · exact ⟨i, hi1, by omega, hix⟩
      · exact ⟨n + 1, by omega, by omega, rfl⟩
    · rintro ⟨i, hi1, hin1, rfl⟩
      by_cases hin : i ≤ n
      · exact Or.inl ⟨i, hi1, hin, rfl⟩
      · have : i = n + 1 := by omega
        subst this
        exact Or.inr rfl

/-! ### NEW in worker 423: positivity of every `bSeq` index ≥ 1 (lightweight,
no `StrictMono` machinery needed for the divisor-size criterion) -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma bQuad_all_ge_one (k : ℕ) :
    1 ≤ (bQuad k).1 ∧ 1 ≤ (bQuad k).2.1 ∧
    1 ≤ (bQuad k).2.2.1 ∧ 1 ≤ (bQuad k).2.2.2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    simp only [bQuad]
    omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma bSeq_ge_one {n : ℕ} (hn : 1 ≤ n) : 1 ≤ bSeq n := by
  by_cases hn10 : n ≤ 10
  · interval_cases n <;> decide
  · rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 6 := ⟨m - 6, by omega⟩
      rw [show (k + 6) + (k + 6) = 2 * k + 12 by omega, bSeq_even_tail]
      exact (bQuad_all_ge_one k).2.1
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 5 := ⟨m - 5, by omega⟩
      rw [show 2 * (k + 5) + 1 = 2 * k + 11 by omega, bSeq_odd_tail]
      exact (bQuad_all_ge_one k).1
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma bList_pos (n : ℕ) : ∀ x ∈ bList n, 1 ≤ x := by
  intro x hx
  rw [mem_bList_iff] at hx
  obtain ⟨i, hi1, _, rfl⟩ := hx
  exact bSeq_ge_one hi1

/-! ### The divisor-size criterion (worker-25.lean, verbatim) -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma termDivisors_pos (n : ℕ) : ∀ d ∈ termDivisors n, 1 ≤ d := by
  intro d hd
  have hd' : d ∈ ((bList (n - 1)).toFinset).filter (fun e => e ∣ bSeq n) := hd
  exact bList_pos (n - 1) d (List.mem_toFinset.mp (Finset.mem_of_mem_filter d hd'))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- **The divisor-size exclusion criterion (worker 25, verbatim).** If the
product of all term divisors of `bSeq n` is strictly smaller than `bSeq n`,
then no nonempty subset of `bSeq 1, …, bSeq (n-1)` has product `bSeq n`. -/
theorem noSubProd_of_prod_termDivisors_lt {n : ℕ}
    (hD : (∏ d ∈ termDivisors n, d) < bSeq n) :
    ∀ t ⊆ (bList (n - 1)).toFinset, t.Nonempty → ∏ x ∈ t, x ≠ bSeq n := by
  intro t ht hne hprod
  have hsub : t ⊆ termDivisors n := by
    intro x hx
    simp only [termDivisors, Finset.mem_filter]
    exact ⟨ht hx, by rw [← hprod]; exact Finset.dvd_prod_of_mem (f := id) hx⟩
  have hle : ∏ x ∈ t, x ≤ ∏ d ∈ termDivisors n, d :=
    Finset.prod_le_prod_of_subset_of_one_le' hsub (fun i hi _ => termDivisors_pos n i hi)
  rw [hprod] at hle
  exact absurd hle (by omega)

/-! ### The unconditional base block 18..26 (worker-25.lean, verbatim;
the `decide` facts are worker-25's own, re-checked here with the copied
definitions — no new computation beyond worker-25's block) -/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem termDivProd_lt_18 : (∏ d ∈ termDivisors 18, d) < bSeq 18 := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem termDivProd_lt_19 : (∏ d ∈ termDivisors 19, d) < bSeq 19 := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem termDivProd_lt_20 : (∏ d ∈ termDivisors 20, d) < bSeq 20 := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem termDivProd_lt_21 : (∏ d ∈ termDivisors 21, d) < bSeq 21 := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem termDivProd_lt_22 : (∏ d ∈ termDivisors 22, d) < bSeq 22 := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem termDivProd_lt_23 : (∏ d ∈ termDivisors 23, d) < bSeq 23 := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem termDivProd_lt_24 : (∏ d ∈ termDivisors 24, d) < bSeq 24 := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem termDivProd_lt_25 : (∏ d ∈ termDivisors 25, d) < bSeq 25 := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem termDivProd_lt_26 : (∏ d ∈ termDivisors 26, d) < bSeq 26 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem noSubProd_at_18 : BSeqNoSubProdAt 18 :=
  fun ⟨t, ht, hne, hprod⟩ => noSubProd_of_prod_termDivisors_lt termDivProd_lt_18 t ht hne hprod
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem noSubProd_at_19 : BSeqNoSubProdAt 19 :=
  fun ⟨t, ht, hne, hprod⟩ => noSubProd_of_prod_termDivisors_lt termDivProd_lt_19 t ht hne hprod
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem noSubProd_at_20 : BSeqNoSubProdAt 20 :=
  fun ⟨t, ht, hne, hprod⟩ => noSubProd_of_prod_termDivisors_lt termDivProd_lt_20 t ht hne hprod
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem noSubProd_at_21 : BSeqNoSubProdAt 21 :=
  fun ⟨t, ht, hne, hprod⟩ => noSubProd_of_prod_termDivisors_lt termDivProd_lt_21 t ht hne hprod
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem noSubProd_at_22 : BSeqNoSubProdAt 22 :=
  fun ⟨t, ht, hne, hprod⟩ => noSubProd_of_prod_termDivisors_lt termDivProd_lt_22 t ht hne hprod
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem noSubProd_at_23 : BSeqNoSubProdAt 23 :=
  fun ⟨t, ht, hne, hprod⟩ => noSubProd_of_prod_termDivisors_lt termDivProd_lt_23 t ht hne hprod
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem noSubProd_at_24 : BSeqNoSubProdAt 24 :=
  fun ⟨t, ht, hne, hprod⟩ => noSubProd_of_prod_termDivisors_lt termDivProd_lt_24 t ht hne hprod
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem noSubProd_at_25 : BSeqNoSubProdAt 25 :=
  fun ⟨t, ht, hne, hprod⟩ => noSubProd_of_prod_termDivisors_lt termDivProd_lt_25 t ht hne hprod
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem noSubProd_at_26 : BSeqNoSubProdAt 26 :=
  fun ⟨t, ht, hne, hprod⟩ => noSubProd_of_prod_termDivisors_lt termDivProd_lt_26 t ht hne hprod
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- **Worker-25's 18..26 block (re-proved here, verbatim statement and
proof).** `BSeqNoSubProdAt m` for every `18 ≤ m ≤ 26`, unconditionally. -/
theorem BSeqNoSubProd_18_26 : ∀ m, 18 ≤ m → m ≤ 26 → BSeqNoSubProdAt m := by
  intro m hm1 hm2
  interval_cases m
  · exact noSubProd_at_18
  · exact noSubProd_at_19
  · exact noSubProd_at_20
  · exact noSubProd_at_21
  · exact noSubProd_at_22
  · exact noSubProd_at_23
  · exact noSubProd_at_24
  · exact noSubProd_at_25
  · exact noSubProd_at_26

/-! ### The generic cofactor exclusion (worker-418.lean, verbatim) -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- **Cofactor exclusion, pure form (worker 418, verbatim).** If `1 < R` and
`R` is coprime to every element of a finset `t : Finset ℕ`, then `R` does not
divide the product `∏ x ∈ t, x`. -/
theorem not_dvd_prod_of_forall_coprime {t : Finset ℕ} {R : ℕ} (hR : 1 < R)
    (hcop : ∀ x ∈ t, Nat.Coprime R x) : ¬ R ∣ ∏ x ∈ t, x := by
  intro hdvd
  have hcopP : Nat.Coprime R (∏ x ∈ t, x) := Nat.Coprime.prod_right hcop
  have hgcd : R ∣ Nat.gcd R (∏ x ∈ t, x) := Nat.dvd_gcd (Nat.dvd_refl R) hdvd
  rw [hcopP.gcd_eq_one] at hgcd
  have hR1 : R = 1 := Nat.dvd_one.mp hgcd
  omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- **GENERIC COFACTOR EXCLUSION (worker 418, verbatim).** If `R` is a
cofactor of `bSeq n` with `1 < R` that is coprime to every earlier term
`bSeq 1, …, bSeq (n-1)` (i.e. to every element of `(bList (n-1)).toFinset`),
then `BSeqNoSubProdAt n`. -/
theorem BSeqNoSubProdAt_of_cofactor {n R : ℕ}
    (hdvd : R ∣ bSeq n) (hR : 1 < R)
    (hcop : ∀ x ∈ (bList (n - 1)).toFinset, Nat.Coprime R x) :
    BSeqNoSubProdAt n := by
  rintro ⟨t, ht, _, hprod⟩
  have hdvdP : R ∣ ∏ x ∈ t, x := by rw [hprod]; exact hdvd
  exact not_dvd_prod_of_forall_coprime hR (fun x hx => hcop x (ht hx)) hdvdP
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- **Per-`n` witness interface, ∃-form (worker 418, verbatim).** It suffices
to exhibit, for each remaining small index `n`, a single number `R` with
`R ∣ bSeq n`, `1 < R`, and `R` coprime to every earlier term. -/
theorem BSeqNoSubProdAt_of_exists_cofactor {n : ℕ}
    (h : ∃ R : ℕ, R ∣ bSeq n ∧ 1 < R ∧
      ∀ x ∈ (bList (n - 1)).toFinset, Nat.Coprime R x) :
    BSeqNoSubProdAt n := by
  rcases h with ⟨R, hdvd, hR, hcop⟩
  exact BSeqNoSubProdAt_of_cofactor hdvd hR hcop
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- **Per-`n` witness interface, product form (worker 418, verbatim).** -/
theorem BSeqNoSubProdAt_of_coprime_prod_cofactor {n R : ℕ}
    (hdvd : R ∣ bSeq n) (hR : 1 < R)
    (hcop : Nat.Coprime R (∏ x ∈ (bList (n - 1)).toFinset, x)) :
    BSeqNoSubProdAt n := by
  refine BSeqNoSubProdAt_of_cofactor hdvd hR ?_
  intro x hx
  exact Nat.coprime_prod_right_iff.mp hcop x hx

/-! ### Worker 423: the GENERIC small-`n` band theorem -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- **GENERIC SMALL-`n` COFACTOR BAND THEOREM (worker 423, NEW).** For an
explicit threshold `N : ℕ`: if EVERY index `n` with `27 ≤ n < N` has a
cofactor witness — a number `R` with `R ∣ bSeq n`, `1 < R`, and `R` coprime
to every earlier term of `(bList (n - 1)).toFinset` — then
`BSeqNoSubProdAt n` holds for ALL indices `18 ≤ n < N`.

Proof: split at 26. For `n ≤ 26`, the unconditional worker-25 block
`BSeqNoSubProd_18_26` applies. For `27 ≤ n < N`, the witness hypothesis
closes the index via `BSeqNoSubProdAt_of_exists_cofactor` (worker 418).
No witness is computed here; the hypothesis `hwit` is exactly the remaining
small-`n` data (one triple `(R n, hdvd, hR, hcop)` per index `27 ≤ n < N`). -/
theorem BSeqNoSubProdAt_band_of_cofactor (N : ℕ)
    (hwit : ∀ n : ℕ, 27 ≤ n → n < N →
      ∃ R : ℕ, R ∣ bSeq n ∧ 1 < R ∧
        ∀ x ∈ (bList (n - 1)).toFinset, Nat.Coprime R x) :
    ∀ n : ℕ, 18 ≤ n → n < N → BSeqNoSubProdAt n := by
  intro n hn18 hnN
  by_cases hn26 : n ≤ 26
  · exact BSeqNoSubProd_18_26 n hn18 hn26
  · exact BSeqNoSubProdAt_of_exists_cofactor (hwit n (by omega) hnN)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- **Full assembly for a fixed threshold `N` (worker 423, NEW).** The
cofactor-witness band `27 ≤ n < N` plus the explicit above-threshold
hypothesis `CORE_from N` give the complete pointwise product obligation
`BSeqNoSubProd` for every `n > 17`:

  * `18 ≤ n ≤ 26`: worker-25's unconditional block;
  * `27 ≤ n < N`: the cofactor-witness hypothesis `hwit` (worker 418);
  * `N ≤ n`: `CORE_from N` via worker-25's divisor-size criterion.

Via worker-25's `BSeqNoSubProd_of_forall_prod_termDivisors_lt` and
`H1_of_BSeqNoSubProd` (in worker-25.lean), this yields the target
`OMA.R_oeis_a065026_R3.H1`. -/
theorem BSeqNoSubProd_of_band_and_CORE_from (N : ℕ)
    (hwit : ∀ n : ℕ, 27 ≤ n → n < N →
      ∃ R : ℕ, R ∣ bSeq n ∧ 1 < R ∧
        ∀ x ∈ (bList (n - 1)).toFinset, Nat.Coprime R x)
    (hcore : CORE_from N) :
    BSeqNoSubProd := by
  intro n hn
  by_cases hnN : n < N
  · exact BSeqNoSubProdAt_band_of_cofactor N hwit n (by omega) hnN
  · rintro ⟨t, ht, hne, hprod⟩
    exact noSubProd_of_prod_termDivisors_lt (hcore n (by omega)) t ht hne hprod

end Band

/-! ============================================================================
  Worker-25 H1 bridge, copied into the single value-side namespace `W25`.
  The copied file's own `bQuad`/`bSeq`/`bList`/`termDivisors`/`BSeqNoSubProd`/
  `BSeqNoSubProdAt` definitions were REMOVED, so the bridge speaks the one
  `bSeq`/`BSeqNoSubProd` of this file.
============================================================================ -/

namespace W25
-- Worker 25 of 8, step oeis-a065026.R3.H1 (pi-swarm / mistral-5-nano+qwen4-35b-a3b).
-- Scratch analysis file. Sections 1-5 are new (parity/2-adic + divisor-size criterion
-- + unconditional special cases 18..26); section 6 bridges to H1 (worker 12 material, credit).
-- ============================================================================

-- Credit: @tarnhold
-- Agent: antigravity
-- Model: Gemini 4 Carbon

open OMA.S_oeis_a065026
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in



private lemma bQuad_shift (k : ℕ) :
    (bQuad k).2.2.1 = (bQuad (k + 1)).1 ∧
    (bQuad k).2.2.2 = (bQuad (k + 1)).2.1 := by
  simp [bQuad]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma bSeq_odd_tail (k : ℕ) : bSeq (2 * k + 11) = (bQuad k).1 := by
  unfold bSeq
  have h1 : 2 * k + 11 > 10 := by omega
  simp only [show 2 * k + 11 ≠ 0 by omega, show 2 * k + 11 ≠ 1 by omega,
    show 2 * k + 11 ≠ 2 by omega, show 2 * k + 11 ≠ 3 by omega,
    show 2 * k + 11 ≠ 4 by omega, show 2 * k + 11 ≠ 5 by omega,
    show 2 * k + 11 ≠ 6 by omega, show 2 * k + 11 ≠ 7 by omega,
    show 2 * k + 11 ≠ 8 by omega, show 2 * k + 11 ≠ 9 by omega,
    show 2 * k + 11 ≠ 10 by omega, show (2 * k + 11) % 2 = 1 by omega,
    show (2 * k + 11 - 11) / 2 = k by omega, ite_true, ite_false]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma bSeq_even_tail (k : ℕ) : bSeq (2 * k + 12) = (bQuad k).2.1 := by
  unfold bSeq
  simp only [show 2 * k + 12 ≠ 0 by omega, show 2 * k + 12 ≠ 1 by omega,
    show 2 * k + 12 ≠ 2 by omega, show 2 * k + 12 ≠ 3 by omega,
    show 2 * k + 12 ≠ 4 by omega, show 2 * k + 12 ≠ 5 by omega,
    show 2 * k + 12 ≠ 6 by omega, show 2 * k + 12 ≠ 7 by omega,
    show 2 * k + 12 ≠ 8 by omega, show 2 * k + 12 ≠ 9 by omega,
    show 2 * k + 12 ≠ 10 by omega, show (2 * k + 12) % 2 ≠ 1 by omega,
    show (2 * k + 12 - 12) / 2 = k by omega, ite_false]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma bSeq_step_odd (k : ℕ) :
    bSeq (2 * k + 15) = bSeq (2 * k + 14) + bSeq (2 * k + 13) + 2 * bSeq (2 * k + 12) := by
  rw [show 2 * k + 15 = 2 * (k + 2) + 11 by omega,
      show 2 * k + 14 = 2 * (k + 1) + 12 by omega,
      show 2 * k + 13 = 2 * (k + 1) + 11 by omega,
      bSeq_odd_tail, bSeq_even_tail, bSeq_odd_tail, bSeq_even_tail]
  simp only [bQuad]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma bSeq_step_even (k : ℕ) :
    bSeq (2 * k + 16) = bSeq (2 * k + 15) + 2 * bSeq (2 * k + 12) := by
  rw [show 2 * k + 16 = 2 * (k + 2) + 12 by omega,
      show 2 * k + 15 = 2 * (k + 2) + 11 by omega,
      bSeq_even_tail, bSeq_odd_tail, bSeq_even_tail]
  simp only [bQuad]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma bQuad_pos_mono (k : ℕ) :
    578 ≤ (bQuad k).1 ∧
    (bQuad k).1 < (bQuad k).2.1 ∧
    2 * (bQuad k).2.1 < (bQuad k).2.2.2 ∧
    (bQuad k).2.1 < (bQuad k).2.2.1 ∧
    (bQuad k).2.2.1 < (bQuad k).2.2.2 ∧
    (bQuad k).2.2.2 < (bQuad k).2.2.1 + 2 * (bQuad k).2.1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    simp only [bQuad] at *
    omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma bSeq_lt_succ (n : ℕ) : bSeq n < bSeq (n + 1) := by
  by_cases hn : n < 13
  · interval_cases n <;> decide
  · rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 7 := ⟨m - 7, by omega⟩
      rw [show (k + 7) + (k + 7) = 2 * (k + 1) + 12 by omega,
          show 2 * (k + 1) + 12 + 1 = 2 * (k + 2) + 11 by omega,
          bSeq_even_tail, bSeq_odd_tail]
      have h := bQuad_pos_mono k
      simp only [bQuad] at *
      omega
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 6 := ⟨m - 6, by omega⟩
      rw [show 2 * (k + 6) + 1 = 2 * (k + 1) + 11 by omega,
          show 2 * (k + 1) + 11 + 1 = 2 * (k + 1) + 12 by omega,
          bSeq_odd_tail, bSeq_even_tail]
      exact (bQuad_pos_mono (k + 1)).2.1
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma bSeq_strictMono : StrictMono bSeq :=
  strictMono_nat_of_lt_succ bSeq_lt_succ
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma bSeq_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ bSeq n := by
  have := bSeq_strictMono (show 0 < n by omega)
  change 0 < bSeq n at this
  omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma bSeq_even_double_lt (k : ℕ) :
    2 * bSeq (2 * k + 12) < bSeq (2 * k + 14) := by
  rw [show 2 * k + 14 = 2 * (k + 1) + 12 by omega, bSeq_even_tail, bSeq_even_tail]
  have h := bQuad_pos_mono k
  rw [← (bQuad_shift k).2]
  exact h.2.2.1
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma bSeq_even_lt_odd_add (k : ℕ) :
    bSeq (2 * k + 14) < bSeq (2 * k + 13) + 2 * bSeq (2 * k + 12) := by
  rw [show 2 * k + 14 = 2 * (k + 1) + 12 by omega,
      show 2 * k + 13 = 2 * (k + 1) + 11 by omega,
      bSeq_even_tail, bSeq_odd_tail, bSeq_even_tail,
      ← (bQuad_shift k).2, ← (bQuad_shift k).1]
  exact (bQuad_pos_mono k).2.2.2.2.2
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in


private lemma mem_bList_iff (n x : ℕ) :
    x ∈ bList n ↔ ∃ i, 1 ≤ i ∧ i ≤ n ∧ bSeq i = x := by
  induction n with
  | zero =>
    simp only [bList, List.not_mem_nil, false_iff]
    rintro ⟨i, hi1, hi0, _⟩
    omega
  | succ n ih =>
    simp only [bList, List.mem_append, List.mem_singleton, ih]
    constructor
    · rintro (⟨i, hi1, hin, hix⟩ | rfl)
      · exact ⟨i, hi1, by omega, hix⟩
      · exact ⟨n + 1, by omega, by omega, rfl⟩
    · rintro ⟨i, hi1, hin1, rfl⟩
      by_cases hin : i ≤ n
      · exact Or.inl ⟨i, hi1, hin, rfl⟩
      · have : i = n + 1 := by omega
        subst this
        exact Or.inr rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma bList_nodup (n : ℕ) : (bList n).Nodup := by
  induction n with
  | zero => simp [bList]
  | succ n ih =>
    rw [bList, List.nodup_append]
    refine ⟨ih, List.nodup_singleton _, ?_⟩
    intro x hx y hy hxy
    simp only [List.mem_singleton] at hy
    subst hy
    rw [mem_bList_iff] at hx
    obtain ⟨i, _, hin, hi_eq⟩ := hx
    have hlt := bSeq_strictMono (show i < n + 1 by omega)
    omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma bList_pos (n : ℕ) : ∀ x ∈ bList n, 1 ≤ x := by
  intro x hx
  rw [mem_bList_iff] at hx
  obtain ⟨i, hi1, _, rfl⟩ := hx
  exact bSeq_pos hi1
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private def bSum : ℕ → ℕ
  | 0 => 0
  | n + 1 => bSum n + bSeq (n + 1)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma bSum_even_tail (k : ℕ) :
    bSum (2 * k + 14) = 2 * bSeq (2 * k + 14) + 2 * bSeq (2 * k + 12) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hs1 : 2 * (k + 1) + 14 = (2 * k + 14) + 2 := by omega
    rw [hs1]
    change bSum (2 * k + 14) + bSeq (2 * k + 15) + bSeq (2 * k + 16) =
      2 * bSeq (2 * k + 16) + 2 * bSeq (2 * k + 14)
    have ho := bSeq_step_odd k
    have he := bSeq_step_even k
    omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private def HasSubSum : ℕ → ℕ → Prop
  | 0, x => x = 0
  | n + 1, x => HasSubSum n x ∨ (bSeq (n + 1) ≤ x ∧ HasSubSum n (x - bSeq (n + 1)))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma hasSubSum_iff_finset (n x : ℕ) :
    HasSubSum n x ↔ ∃ t ⊆ (bList n).toFinset, (∑ y ∈ t, y) = x := by
  induction n generalizing x with
  | zero =>
    simp only [HasSubSum, bList, List.toFinset_nil, Finset.subset_empty]
    constructor
    · rintro rfl; exact ⟨∅, rfl, rfl⟩
    · rintro ⟨t, rfl, h⟩; simpa using h.symm
  | succ n ih =>
    have hnot_mem : bSeq (n + 1) ∉ (bList n).toFinset := by
      simp only [List.mem_toFinset, mem_bList_iff]
      rintro ⟨i, _, hin, heq⟩
      have := bSeq_strictMono (show i < n + 1 by omega)
      omega
    have hto : (bList (n + 1)).toFinset = insert (bSeq (n + 1)) (bList n).toFinset := by
      ext y
      simp [bList, or_comm]
    rw [HasSubSum, ih, ih, hto]
    constructor
    · rintro (⟨t, ht, hsum⟩ | ⟨hle, t, ht, hsum⟩)
      · exact ⟨t, Finset.Subset.trans ht (Finset.subset_insert _ _), hsum⟩
      · refine ⟨insert (bSeq (n + 1)) t, Finset.insert_subset_insert _ ht, ?_⟩
        rw [Finset.sum_insert (fun hm => hnot_mem (ht hm)), hsum]
        omega
    · rintro ⟨t, ht, hsum⟩
      by_cases hm : bSeq (n + 1) ∈ t
      · right
        have hsub : t.erase (bSeq (n + 1)) ⊆ (bList n).toFinset := by
          intro y hy
          have hyt := Finset.mem_of_mem_erase hy
          have hy_ne : y ≠ bSeq (n + 1) := Finset.ne_of_mem_erase hy
          rcases Finset.mem_insert.mp (ht hyt) with rfl | hmem
          · exact False.elim (hy_ne rfl)
          · exact hmem
        have hsum_er : bSeq (n + 1) + ∑ y ∈ t.erase (bSeq (n + 1)), y = x :=
          (Finset.add_sum_erase t (fun y => y) hm).trans hsum
        exact ⟨by omega, t.erase (bSeq (n + 1)), hsub, by omega⟩
      · left
        refine ⟨t, fun y hy => ?_, hsum⟩
        rcases Finset.mem_insert.mp (ht hy) with rfl | hmem
        · exact False.elim (hm hy)
        · exact hmem
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private def isLowGap (n x : ℕ) : Prop :=
  (4 ≤ n ∧ x = 8) ∨
  (7 ≤ n ∧ x = 50) ∨
  (9 ≤ n ∧ x = 134) ∨
  (11 ≤ n ∧ (x = 452 ∨ x = 536)) ∨
  (∃ k : ℕ, 2 * k + 13 ≤ n ∧ x = 2 * bSeq (2 * k + 12))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private def goodSumProp (n x : ℕ) : Prop :=
  x ≤ bSum n ∧ ¬isLowGap n x ∧ ¬isLowGap n (bSum n - x)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private def isLowGapBool (n x : ℕ) : Bool :=
  (4 ≤ n && x == 8) ||
  (7 ≤ n && x == 50) ||
  (9 ≤ n && x == 134) ||
  (11 ≤ n && (x == 452 || x == 536)) ||
  (13 ≤ n && x == 1256)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private def goodSumBool (n x : ℕ) : Bool :=
  (x ≤ bSum n) && !isLowGapBool n x && !isLowGapBool n (bSum n - x)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma isLowGap_iff_bool {n : ℕ} (hn : n ≤ 14) (x : ℕ) :
    isLowGap n x ↔ isLowGapBool n x = true := by
  unfold isLowGap isLowGapBool
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro (h | h | h | h | ⟨k, hk, rfl⟩)
    · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · have hk0 : k = 0 := by omega
      subst hk0
      exact Or.inr ⟨by omega, by decide⟩
  · rintro ((((h | h) | h) | h) | ⟨hn13, rfl⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨0, hn13, by decide⟩)))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma goodSumProp_iff_bool {n : ℕ} (hn : n ≤ 14) (x : ℕ) :
    goodSumProp n x ↔ goodSumBool n x = true := by
  unfold goodSumProp goodSumBool
  rw [isLowGap_iff_bool hn x, isLowGap_iff_bool hn (bSum n - x)]
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.not_eq_true, and_assoc]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma bSum_mono : Monotone bSum :=
  monotone_nat_of_le_succ fun n => Nat.le_add_right (bSum n) (bSeq (n + 1))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private lemma stepCheck_14 :
    ∀ n : Fin 14, ∀ q : Fin 64, ∀ r : Fin 80,
      let x := 80 * q.1 + r.1
      x ≤ bSum (n.1 + 1) →
      (goodSumBool n.1 x || (bSeq (n.1 + 1) ≤ x && goodSumBool n.1 (x - bSeq (n.1 + 1)))) =
        goodSumBool (n.1 + 1) x := by
  decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma hasSubSum_iff_good_le14 (n : ℕ) (hn : n ≤ 14) (x : ℕ) :
    HasSubSum n x ↔ goodSumProp n x := by
  rw [goodSumProp_iff_bool hn x]
  induction n generalizing x with
  | zero =>
    unfold HasSubSum goodSumBool bSum isLowGapBool
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · decide
    · simp [hx.ne']
  | succ n ih =>
    rw [HasSubSum, ih (by omega), ih (by omega)]
    by_cases hbound : x ≤ bSum (n + 1)
    · have hmax : bSum (n + 1) ≤ 5008 := by
        have hle := bSum_mono hn
        have h14 : bSum 14 = 5008 := by decide
        omega
      have hstep := stepCheck_14 ⟨n, by omega⟩ ⟨x / 80, by omega⟩ ⟨x % 80, by omega⟩
      dsimp only at hstep
      rw [show 80 * (x / 80) + x % 80 = x by omega] at hstep
      rw [← hstep hbound]
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    · have hsum_step : bSum (n + 1) = bSum n + bSeq (n + 1) := rfl
      have h1 : goodSumBool n x = false := by
        unfold goodSumBool
        simp [show ¬(x ≤ bSum n) by omega]
      have h2 : goodSumBool n (x - bSeq (n + 1)) = false := by
        unfold goodSumBool
        simp [show ¬(x - bSeq (n + 1) ≤ bSum n) by omega]
      have h3 : goodSumBool (n + 1) x = false := by
        unfold goodSumBool
        simp [hbound]
      simp [h1, h2, h3]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma odd_step_abstract {L : ℕ → Prop} {S b : ℕ}
    (hb_le : b ≤ S) (h2b : S < 2 * b)
    (hL_bound : ∀ z, L z → 0 < z ∧ z ≤ S - b)
    (hL_nosum : ∀ u v, L u → L v → u + v ≠ S - b) (x : ℕ) :
    ((x ≤ S ∧ ¬L x ∧ ¬L (S - x)) ∨
      (b ≤ x ∧ x - b ≤ S ∧ ¬L (x - b) ∧ ¬L (S - (x - b)))) ↔
    (x ≤ S + b ∧ ¬L x ∧ ¬L (S + b - x)) := by
  constructor
  · rintro (⟨hxS, hnLx, hnLSx⟩ | ⟨hbx, hxbS, hnLxb, hnLSxb⟩)
    · refine ⟨by omega, hnLx, fun hL => ?_⟩
      have := (hL_bound _ hL).2
      omega
    · refine ⟨by omega, fun hL => ?_, ?_⟩
      · have := (hL_bound _ hL).2
        omega
      · rwa [show S + b - x = S - (x - b) by omega]
  · rintro ⟨hxSb, hnLx, hnLSbx⟩
    by_cases hxb : x < b
    · left
      refine ⟨by omega, hnLx, fun hL => ?_⟩
      have := (hL_bound _ hL).2
      omega
    · by_cases hxS : S < x
      · right
        refine ⟨by omega, by omega, fun hL => ?_, ?_⟩
        · have := (hL_bound _ hL).2
          omega
        · rwa [show S - (x - b) = S + b - x by omega]
      · by_contra hboth
        have h1 : L (S - x) := by
          by_contra hc
          exact hboth (Or.inl ⟨by omega, hnLx, hc⟩)
        have h2 : L (x - b) := by
          by_contra hc
          have hSxb : ¬L (S - (x - b)) := by
            rwa [show S - (x - b) = S + b - x by omega]
          exact hboth (Or.inr ⟨by omega, by omega, hc, hSxb⟩)
        exact hL_nosum (S - x) (x - b) h1 h2 (by omega)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma even_step_abstract {L L' : ℕ → Prop} {S b top : ℕ}
    (hb_le : b ≤ S) (hD_lt : S - b < top) (htop2 : 2 * top < S) (hL_top : L top)
    (hL'_iff : ∀ z, L' z ↔ L z ∨ z = S - top)
    (hL_bound : ∀ z, L z → 0 < z ∧ (z ≤ S - b ∨ z = top))
    (hL_nosum : ∀ u v, L u → L v → u + v ≠ S - b) (x : ℕ) :
    ((x ≤ S ∧ ¬L x ∧ ¬L (S - x)) ∨
      (b ≤ x ∧ x - b ≤ S ∧ ¬L (x - b) ∧ ¬L (S - (x - b)))) ↔
    (x ≤ S + b ∧ ¬L' x ∧ ¬L' (S + b - x)) := by
  have hL'_lt_b : ∀ z, L' z → z < b := by
    intro z hz
    rcases (hL'_iff z).mp hz with hLz | rfl
    · rcases (hL_bound z hLz).2 with hle | rfl <;> omega
    · omega
  constructor
  · rintro (⟨hxS, hnLx, hnLSx⟩ | ⟨hbx, hxbS, hnLxb, hnLSxb⟩)
    · refine ⟨by omega, ?_, fun hL' => absurd (hL'_lt_b _ hL') (by omega)⟩
      rw [hL'_iff]
      rintro (hLx | rfl)
      · exact hnLx hLx
      · exact hnLSx (by rwa [show S - (S - top) = top by omega])
    · refine ⟨by omega, fun hL' => absurd (hL'_lt_b _ hL') (by omega), ?_⟩
      rw [hL'_iff]
      rintro (hL | heq)
      · exact hnLSxb (by rwa [show S - (x - b) = S + b - x by omega])
      · exact hnLxb (by rwa [show x - b = top by omega])
  · rintro ⟨hxSb, hnL'x, hnL'Sbx⟩
    have hnLx : ¬L x := fun h => hnL'x ((hL'_iff x).mpr (Or.inl h))
    have hx_ne : x ≠ S - top := fun h => hnL'x ((hL'_iff x).mpr (Or.inr h))
    have hnLSbx : ¬L (S + b - x) := fun h => hnL'Sbx ((hL'_iff _).mpr (Or.inl h))
    have hSbx_ne : S + b - x ≠ S - top := fun h => hnL'Sbx ((hL'_iff _).mpr (Or.inr h))
    by_cases hxb : x < b
    · left
      refine ⟨by omega, hnLx, fun hL => ?_⟩
      rcases (hL_bound _ hL).2 with hle | heq <;> omega
    · by_cases hxS : S < x
      · right
        refine ⟨by omega, by omega, fun hL => ?_, ?_⟩
        · rcases (hL_bound _ hL).2 with hle | heq <;> omega
        · rwa [show S - (x - b) = S + b - x by omega]
      · by_contra hboth
        have h1 : L (S - x) := by
          by_contra hc
          exact hboth (Or.inl ⟨by omega, hnLx, hc⟩)
        have h2 : L (x - b) := by
          by_contra hc
          have hSxb : ¬L (S - (x - b)) := by
            rwa [show S - (x - b) = S + b - x by omega]
          exact hboth (Or.inr ⟨by omega, by omega, hc, hSxb⟩)
        exact hL_nosum (S - x) (x - b) h1 h2 (by omega)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma isLowGap_pos {n z : ℕ} (h : isLowGap n z) : 8 ≤ z := by
  unfold isLowGap at h
  rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl | rfl⟩ | ⟨k, _, rfl⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · have := bSeq_strictMono (show 3 < 2 * k + 12 by omega)
    change 4 < bSeq (2 * k + 12) at this
    omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma isLowGap_half_lt (k : ℕ) {n z : ℕ}
    (hz : isLowGap n z) (hlt : z < 2 * bSeq (2 * k + 12)) :
    2 * z < 2 * bSeq (2 * k + 12) := by
  induction k with
  | zero =>
    rw [show 2 * 0 + 12 = 12 by omega] at hlt ⊢
    have hb12 : bSeq 12 = 628 := by decide
    unfold isLowGap at hz
    rcases hz with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl | rfl⟩ | ⟨j, _, rfl⟩
    · omega
    · omega
    · omega
    · omega
    · omega
    · rcases Nat.eq_zero_or_pos j with rfl | hj
      · rw [show 2 * 0 + 12 = 12 by omega] at hlt; omega
      · have := bSeq_strictMono (show 12 < 2 * j + 12 by omega)
        omega
  | succ k _ =>
    have hstep := bSeq_even_double_lt k
    rw [show 2 * k + 14 = 2 * (k + 1) + 12 by omega] at hstep
    unfold isLowGap at hz
    rcases hz with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl | rfl⟩ | ⟨j, _, rfl⟩
    · have := bSeq_strictMono (show 12 < 2 * (k + 1) + 12 by omega)
      have hb12 : bSeq 12 = 628 := by decide
      omega
    · have := bSeq_strictMono (show 12 < 2 * (k + 1) + 12 by omega)
      have hb12 : bSeq 12 = 628 := by decide
      omega
    · have := bSeq_strictMono (show 12 < 2 * (k + 1) + 12 by omega)
      have hb12 : bSeq 12 = 628 := by decide
      omega
    · have := bSeq_strictMono (show 12 < 2 * (k + 1) + 12 by omega)
      have hb12 : bSeq 12 = 628 := by decide
      omega
    · have := bSeq_strictMono (show 12 < 2 * (k + 1) + 12 by omega)
      have hb12 : bSeq 12 = 628 := by decide
      omega
    · by_cases hjk : j ≤ k
      · have hle : bSeq (2 * j + 12) ≤ bSeq (2 * k + 12) :=
          bSeq_strictMono.monotone (by omega)
        omega
      · have hgt : bSeq (2 * (k + 1) + 12) ≤ bSeq (2 * j + 12) :=
          bSeq_strictMono.monotone (by omega)
        omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma isLowGap_nosum_even_b (k n : ℕ) {u v : ℕ}
    (hu : isLowGap n u) (hv : isLowGap n v) :
    u + v ≠ 2 * bSeq (2 * k + 12) := by
  intro heq
  have hu8 := isLowGap_pos hu
  have hv8 := isLowGap_pos hv
  have h1 := isLowGap_half_lt k hu (by omega)
  have h2 := isLowGap_half_lt k hv (by omega)
  omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma hasSubSum_iff_good (n x : ℕ) :
    HasSubSum n x ↔ goodSumProp n x := by
  by_cases hn14 : n ≤ 14
  · exact hasSubSum_iff_good_le14 n hn14 x
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 14 := ⟨n - 14, by omega⟩
    clear hn14
    induction m generalizing x with
    | zero => exact hasSubSum_iff_good_le14 14 (by omega) x
    | succ m ih =>
      rw [show m + 1 + 14 = (m + 14) + 1 by omega, HasSubSum, ih, ih]
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · -- Even step: n' = 2*k + 14
        set n' := 2 * k + 14
        have hn'_eq : k + k + 14 = n' := by omega
        rw [hn'_eq]
        set S := bSum n'
        set b := bSeq (n' + 1)
        set top := 2 * bSeq (2 * k + 12)
        have hS_eq : S = 2 * bSeq (2 * k + 14) + 2 * bSeq (2 * k + 12) := bSum_even_tail k
        have hb_eq : b = bSeq (2 * k + 14) + bSeq (2 * k + 13) + 2 * bSeq (2 * k + 12) :=
          bSeq_step_odd k
        have hL'_iff : ∀ z, isLowGap (n' + 1) z ↔ isLowGap n' z ∨ z = S - top := by
          intro z
          have hStop : S - top = 2 * bSeq (2 * k + 14) := by omega
          rw [hStop]
          unfold isLowGap
          constructor
          · rintro (h | h | h | h | ⟨j, hj, rfl⟩)
            · exact Or.inl (Or.inl ⟨by omega, h.2⟩)
            · exact Or.inl (Or.inr (Or.inl ⟨by omega, h.2⟩))
            · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨by omega, h.2⟩)))
            · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, h.2⟩))))
            · by_cases hjk : j ≤ k
              · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨j, by omega, rfl⟩))))
              · have : j = k + 1 := by omega
                subst this
                right
                rw [show 2 * (k + 1) + 12 = 2 * k + 14 by omega]
          · rintro ((h | h | h | h | ⟨j, hj, rfl⟩) | rfl)
            · exact Or.inl ⟨by omega, h.2⟩
            · exact Or.inr (Or.inl ⟨by omega, h.2⟩)
            · exact Or.inr (Or.inr (Or.inl ⟨by omega, h.2⟩))
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, h.2⟩)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, by omega, rfl⟩)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨k + 1, by omega,
                by rw [show 2 * (k + 1) + 12 = 2 * k + 14 by omega]⟩)))
        rcases Nat.eq_zero_or_pos k with rfl | hk_pos
        · -- k = 0: n' = 14, S = 5008, b = 4472, S - b = 536, top = 1256
          have hvals : S = 5008 ∧ b = 4472 ∧ top = 1256 := by decide
          apply even_step_abstract (L := isLowGap 14) (L' := isLowGap 15)
            (S := S) (b := b) (top := top)
          · omega
          · omega
          · omega
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨0, by omega, by decide⟩)))
          · exact hL'_iff
          · intro z hz
            have hz8 := isLowGap_pos hz
            unfold isLowGap at hz
            rcases hz with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl | rfl⟩ | ⟨j, hj, rfl⟩
            · omega
            · omega
            · omega
            · omega
            · omega
            · have hj0 : j = 0 := by omega
              subst hj0
              have : 2 * bSeq 12 = 1256 := by decide
              omega
          · intro u v hu hv
            have hD : S - b = 536 := by omega
            rw [hD]
            unfold isLowGap at hu hv
            have hb12 : 2 * bSeq 12 = 1256 := by decide
            have hu_set : u = 8 ∨ u = 50 ∨ u = 134 ∨ u = 452 ∨ u = 536 ∨ u = 1256 := by
              rcases hu with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl | rfl⟩ | ⟨j, hj, rfl⟩
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (Or.inl rfl))
              · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
              · have hj0 : j = 0 := by omega
                subst hj0; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hb12))))
            have hv_set : v = 8 ∨ v = 50 ∨ v = 134 ∨ v = 452 ∨ v = 536 ∨ v = 1256 := by
              rcases hv with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl | rfl⟩ | ⟨j, hj, rfl⟩
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (Or.inl rfl))
              · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
              · have hj0 : j = 0 := by omega
                subst hj0; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hb12))))
            omega
        · -- k >= 1: S - b = 2 * bSeq(2*(k-1) + 12)
          obtain ⟨q, rfl⟩ : ∃ q, k = q + 1 := ⟨k - 1, by omega⟩
          have h13 : bSeq (2 * (q + 1) + 13) = bSeq (2 * (q + 1) + 14) - 2 * bSeq (2 * q + 12) := by
            have he := bSeq_step_even q
            rw [show 2 * q + 16 = 2 * (q + 1) + 14 by omega,
                show 2 * q + 15 = 2 * (q + 1) + 13 by omega] at he
            omega
          have hSb : S - b = 2 * bSeq (2 * q + 12) := by
            have hd := bSeq_even_double_lt q
            rw [show 2 * q + 14 = 2 * (q + 1) + 12 by omega] at hd
            have hlt14 : bSeq (2 * (q + 1) + 12) < bSeq (2 * (q + 1) + 14) :=
              bSeq_strictMono (by omega)
            omega
          have hb_le : b ≤ S := by
            have := bSeq_strictMono (show 2 * (q + 1) + 13 < 2 * (q + 1) + 14 by omega)
            omega
          have htop_lt : 2 * top < S := by
            have hd := bSeq_even_double_lt (q + 1)
            omega
          have hD_lt : S - b < top := by
            rw [hSb]
            have := bSeq_strictMono (show 2 * q + 12 < 2 * (q + 1) + 12 by omega)
            omega
          apply even_step_abstract (L := isLowGap n') (L' := isLowGap (n' + 1))
            (S := S) (b := b) (top := top) hb_le hD_lt htop_lt
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨q + 1, by omega, rfl⟩)))
          · exact hL'_iff
          · intro z hz
            refine ⟨by have := isLowGap_pos hz; omega, ?_⟩
            rw [hSb]
            unfold isLowGap at hz
            have hb12_ge : 628 ≤ bSeq (2 * q + 12) := by
              have hle : bSeq 12 ≤ bSeq (2 * q + 12) := bSeq_strictMono.monotone (by omega)
              have : bSeq 12 = 628 := by decide
              omega
            rcases hz with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl | rfl⟩ | ⟨j, hj, rfl⟩
            · omega
            · omega
            · omega
            · omega
            · omega
            · by_cases hjq : j ≤ q
              · left
                have := bSeq_strictMono.monotone (show 2 * j + 12 ≤ 2 * q + 12 by omega)
                omega
              · right
                have hjeq : j = q + 1 := by omega
                subst hjeq; rfl
          · intro u v hu hv
            rw [hSb]
            exact isLowGap_nosum_even_b q n' hu hv
      · -- Odd step: n' = 2*k + 15
        set n' := 2 * k + 15
        set S := bSum n'
        set b := bSeq (n' + 1)
        have hS_eq : S = 2 * bSeq (2 * k + 14) + 2 * bSeq (2 * k + 12) + bSeq (2 * k + 15) := by
          change bSum (2 * k + 14) + bSeq (2 * k + 15) = _
          rw [bSum_even_tail k]
        have hb_eq : b = bSeq (2 * k + 15) + 2 * bSeq (2 * k + 12) := bSeq_step_even k
        have hSb : S - b = 2 * bSeq (2 * k + 14) := by omega
        have hL_same : ∀ z, isLowGap (n' + 1) z ↔ isLowGap n' z := by
          intro z
          unfold isLowGap
          constructor
          · rintro (h | h | h | h | ⟨j, hj, rfl⟩)
            · exact Or.inl ⟨by omega, h.2⟩
            · exact Or.inr (Or.inl ⟨by omega, h.2⟩)
            · exact Or.inr (Or.inr (Or.inl ⟨by omega, h.2⟩))
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, h.2⟩)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, by omega, rfl⟩)))
          · rintro (h | h | h | h | ⟨j, hj, rfl⟩)
            · exact Or.inl ⟨by omega, h.2⟩
            · exact Or.inr (Or.inl ⟨by omega, h.2⟩)
            · exact Or.inr (Or.inr (Or.inl ⟨by omega, h.2⟩))
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, h.2⟩)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, by omega, rfl⟩)))
        have h2b : S < 2 * b := by
          have ho := bSeq_step_odd k
          have hub := bSeq_even_lt_odd_add k
          omega
        have h_equiv := odd_step_abstract (L := isLowGap n') (S := S) (b := b)
          (by omega) h2b
          (by
            intro z hz
            refine ⟨by have := isLowGap_pos hz; omega, ?_⟩
            rw [hSb]
            unfold isLowGap at hz
            have hb14_ge : 1876 ≤ bSeq (2 * k + 14) := by
              have hle : bSeq 14 ≤ bSeq (2 * k + 14) := bSeq_strictMono.monotone (by omega)
              have : bSeq 14 = 1876 := by decide
              omega
            rcases hz with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl | rfl⟩ | ⟨j, hj, rfl⟩
            · omega
            · omega
            · omega
            · omega
            · omega
            · have hj_le : 2 * j + 12 ≤ 2 * k + 14 := by omega
              have := bSeq_strictMono.monotone hj_le
              omega)
          (by
            intro u v hu hv
            rw [hSb, show 2 * k + 14 = 2 * (k + 1) + 12 by omega]
            exact isLowGap_nosum_even_b (k + 1) n' hu hv) x
        unfold goodSumProp
        change _ ↔ x ≤ S + b ∧ ¬isLowGap (n' + 1) x ∧ ¬isLowGap (n' + 1) (S + b - x)
        rw [hL_same x, hL_same (S + b - x)]
        exact h_equiv
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma prod_pair_reachable {n i j : ℕ} (hi1 : 1 ≤ i) (hij : i < j) (hjn : j ≤ n) :
    Reachable (bList n).toFinset (bSeq i * bSeq j) := by
  have hi_mem : bSeq i ∈ (bList n).toFinset := by
    rw [List.mem_toFinset, mem_bList_iff]
    exact ⟨i, hi1, by omega, rfl⟩
  have hj_mem : bSeq j ∈ (bList n).toFinset := by
    rw [List.mem_toFinset, mem_bList_iff]
    exact ⟨j, by omega, hjn, rfl⟩
  have hne : bSeq i ≠ bSeq j := ne_of_lt (bSeq_strictMono hij)
  refine ⟨{bSeq i, bSeq j}, ?_, Finset.insert_nonempty _ _, Or.inr ?_⟩
  · intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> assumption
  · rw [Finset.prod_pair hne]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma prod_triple_536 {n : ℕ} (hn : 8 ≤ n) :
    Reachable (bList n).toFinset 536 := by
  have h2 : (2 : ℕ) ∈ (bList n).toFinset := by
    rw [List.mem_toFinset, mem_bList_iff]; exact ⟨2, by omega, by omega, by decide⟩
  have h4 : (4 : ℕ) ∈ (bList n).toFinset := by
    rw [List.mem_toFinset, mem_bList_iff]; exact ⟨3, by omega, by omega, by decide⟩
  have h67 : (67 : ℕ) ∈ (bList n).toFinset := by
    rw [List.mem_toFinset, mem_bList_iff]; exact ⟨8, by omega, hn, by decide⟩
  refine ⟨{2, 4, 67}, ?_, Finset.insert_nonempty _ _, Or.inr (by decide)⟩
  intro y hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl | rfl <;> assumption
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma isLowGap_mono {n n' x : ℕ} (hnn : n ≤ n') (h : isLowGap n x) :
    isLowGap n' x := by
  unfold isLowGap at h ⊢
  rcases h with h | h | h | h | ⟨k, hk, rfl⟩
  · exact Or.inl ⟨by omega, h.2⟩
  · exact Or.inr (Or.inl ⟨by omega, h.2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨by omega, h.2⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, h.2⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨k, by omega, rfl⟩)))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma lowGap_succ_reachable {n m : ℕ} (h : isLowGap (n + 1) m) :
    Reachable (bList n).toFinset m := by
  unfold isLowGap at h
  rcases h with ⟨hn, rfl⟩ | ⟨hn, rfl⟩ | ⟨hn, rfl⟩ | ⟨hn, rfl | rfl⟩ | ⟨k, hk, rfl⟩
  · simpa [show bSeq 2 * bSeq 3 = 8 by decide] using
      prod_pair_reachable (n := n) (i := 2) (j := 3) (by omega) (by omega) (by omega)
  · simpa [show bSeq 2 * bSeq 6 = 50 by decide] using
      prod_pair_reachable (n := n) (i := 2) (j := 6) (by omega) (by omega) (by omega)
  · simpa [show bSeq 2 * bSeq 8 = 134 by decide] using
      prod_pair_reachable (n := n) (i := 2) (j := 8) (by omega) (by omega) (by omega)
  · simpa [show bSeq 2 * bSeq 10 = 452 by decide] using
      prod_pair_reachable (n := n) (i := 2) (j := 10) (by omega) (by omega) (by omega)
  · exact prod_triple_536 (by omega)
  · have hb2 : bSeq 2 = 2 := by decide
    rw [← hb2]
    exact prod_pair_reachable (n := n) (i := 2) (j := 2 * k + 12)
      (by omega) (by omega) (by omega)

set_option maxHeartbeats 4000000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private lemma lowGap_or_good_le13 :
    ∀ r : Fin 14, 1 ≤ r.1 → ∀ q : Fin 32, ∀ s : Fin 60,
      let x := 60 * q.1 + s.1
      0 < x → x < bSeq (r.1 + 1) →
      (goodSumBool r.1 x || isLowGapBool (r.1 + 1) x) = true := by
  decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma lt_bSeq_succ_reachable (n m : ℕ) (hn1 : 1 ≤ n) (hm0 : 0 < m)
    (hmlt : m < bSeq (n + 1)) :
    Reachable (bList n).toFinset m := by
  by_cases hsum : HasSubSum n m
  · obtain ⟨t, ht, htsum⟩ := (hasSubSum_iff_finset n m).mp hsum
    refine ⟨t, ht, ?_, Or.inl htsum⟩
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at htsum
    omega
  · rw [hasSubSum_iff_good] at hsum
    apply lowGap_succ_reachable
    by_cases hn13 : n ≤ 13
    · have hm_lt1920 : m < 1920 := by
        have hle : bSeq (n + 1) ≤ bSeq 14 := bSeq_strictMono.monotone (by omega)
        have h14 : bSeq 14 = 1876 := by decide
        omega
      have hv := lowGap_or_good_le13 ⟨n, by omega⟩ hn1 ⟨m / 60, by omega⟩ ⟨m % 60, by omega⟩
      dsimp only at hv
      rw [show 60 * (m / 60) + m % 60 = m by omega] at hv
      have hboth := hv hm0 hmlt
      rw [Bool.or_eq_true] at hboth
      rcases hboth with hgood | hgap
      · exact False.elim (hsum ((goodSumProp_iff_bool (by omega) m).mpr hgood))
      · exact (isLowGap_iff_bool (by omega) m).mpr hgap
    · obtain ⟨u, rfl⟩ : ∃ u, n = u + 14 := ⟨n - 14, by omega⟩
      rcases Nat.even_or_odd u with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · -- n = 2*k + 14
        have hS : bSum (k + k + 14) = 2 * bSeq (2 * k + 14) + 2 * bSeq (2 * k + 12) := by
          rw [show k + k + 14 = 2 * k + 14 by omega]; exact bSum_even_tail k
        have hb_next : bSeq (k + k + 14 + 1) =
            bSeq (2 * k + 14) + bSeq (2 * k + 13) + 2 * bSeq (2 * k + 12) := by
          rw [show k + k + 14 + 1 = 2 * k + 15 by omega]; exact bSeq_step_odd k
        have hlt13_14 : bSeq (2 * k + 13) < bSeq (2 * k + 14) := bSeq_strictMono (by omega)
        have hm_le_S : m ≤ bSum (k + k + 14) := by omega
        by_cases hlg_m : isLowGap (k + k + 14) m
        · exact isLowGap_mono (by omega) hlg_m
        · have hg : isLowGap (k + k + 14) (bSum (k + k + 14) - m) := by
            by_contra hnc
            exact hsum ⟨hm_le_S, hlg_m, hnc⟩
          rcases Nat.eq_zero_or_pos k with rfl | hk_pos
          · have hmlt15 : m < 4472 :=
              lt_of_lt_of_le hmlt (show bSeq (0 + 0 + 14 + 1) ≤ 4472 by decide)
            have hS14 : bSum (0 + 0 + 14) = 5008 := by decide
            have hb12 : 2 * bSeq (2 * 0 + 12) = 1256 := by decide
            unfold isLowGap at hg
            have hm_eq : m = 3752 := by
              rcases hg with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq | heq⟩ | ⟨j, hj, heq⟩
              · omega
              · omega
              · omega
              · omega
              · omega
              · have hj0 : j = 0 := by omega
                subst hj0
                omega
            subst hm_eq
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨1, by omega, by decide⟩)))
          · obtain ⟨q, rfl⟩ : ∃ q, k = q + 1 := ⟨k - 1, by omega⟩
            have h13 := bSeq_step_even q
            rw [show 2 * q + 16 = 2 * (q + 1) + 14 by omega,
                show 2 * q + 15 = 2 * (q + 1) + 13 by omega] at h13
            have hd := bSeq_even_double_lt q
            rw [show 2 * q + 14 = 2 * (q + 1) + 12 by omega] at hd
            have hSb_diff : bSum ((q + 1) + (q + 1) + 14) - bSeq ((q + 1) + (q + 1) + 14 + 1) =
                2 * bSeq (2 * q + 12) := by omega
            have hb12_ge : 628 ≤ bSeq (2 * q + 12) := by
              have hle : bSeq 12 ≤ bSeq (2 * q + 12) := bSeq_strictMono.monotone (by omega)
              have h12 : bSeq 12 = 628 := by decide
              omega
            unfold isLowGap at hg
            have hm_eq : m = 2 * bSeq (2 * (q + 1) + 14) := by
              rcases hg with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq | heq⟩ | ⟨j, hj, heq⟩
              · omega
              · omega
              · omega
              · omega
              · omega
              · by_cases hjq : j ≤ q
                · have := bSeq_strictMono.monotone (show 2 * j + 12 ≤ 2 * q + 12 by omega)
                  omega
                · have hjeq : j = q + 1 := by omega
                  subst hjeq
                  omega
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨q + 2, by omega, by
              rw [show 2 * (q + 2) + 12 = 2 * (q + 1) + 14 by omega]; exact hm_eq⟩)))
      · -- n = 2*k + 15
        have hS : bSum (2 * k + 1 + 14) =
            2 * bSeq (2 * k + 14) + 2 * bSeq (2 * k + 12) + bSeq (2 * k + 15) := by
          rw [show 2 * k + 1 + 14 = (2 * k + 14) + 1 by omega]
          change bSum (2 * k + 14) + bSeq (2 * k + 15) = _
          rw [bSum_even_tail k]
        have hb_next : bSeq (2 * k + 1 + 14 + 1) = bSeq (2 * k + 15) + 2 * bSeq (2 * k + 12) := by
          rw [show 2 * k + 1 + 14 + 1 = 2 * k + 16 by omega]; exact bSeq_step_even k
        have hb14_ge : 1876 ≤ bSeq (2 * k + 14) := by
          have hle : bSeq 14 ≤ bSeq (2 * k + 14) := bSeq_strictMono.monotone (by omega)
          have h14 : bSeq 14 = 1876 := by decide
          omega
        have hm_le_S : m ≤ bSum (2 * k + 1 + 14) := by omega
        have hncomp : ¬isLowGap (2 * k + 1 + 14) (bSum (2 * k + 1 + 14) - m) := by
          intro hg
          unfold isLowGap at hg
          rcases hg with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq | heq⟩ | ⟨j, hj, heq⟩
          · omega
          · omega
          · omega
          · omega
          · omega
          · have hj_le : 2 * j + 12 ≤ 2 * k + 14 := by omega
            have := bSeq_strictMono.monotone hj_le
            omega
        have hlg_m : isLowGap (2 * k + 1 + 14) m := by
          by_contra hnl
          exact hsum ⟨hm_le_S, hnl, hncomp⟩
        exact isLowGap_mono (by omega) hlg_m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma not_hasSubSum_bSeq_succ (n : ℕ) : ¬HasSubSum n (bSeq (n + 1)) := by
  rw [hasSubSum_iff_good]
  intro ⟨hle, _, hncomp⟩
  by_cases hn13 : n ≤ 13
  · interval_cases n
    · exact absurd hle (by decide)
    · exact absurd hle (by decide)
    · exact absurd hle (by decide)
    · exact absurd hle (by decide)
    · exact absurd hle (by decide)
    · exact hncomp (Or.inl ⟨by omega, by decide⟩)
    · exact absurd hle (by decide)
    · exact hncomp (Or.inr (Or.inl ⟨by omega, by decide⟩))
    · exact hncomp (Or.inl ⟨by omega, by decide⟩)
    · exact hncomp (Or.inr (Or.inr (Or.inl ⟨by omega, by decide⟩)))
    · exact hncomp (Or.inl ⟨by omega, by decide⟩)
    · exact hncomp (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, Or.inr (by decide)⟩))))
    · exact hncomp (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, Or.inl (by decide)⟩))))
    · exact hncomp (Or.inr (Or.inr (Or.inr (Or.inr ⟨0, by omega, by decide⟩))))
  · obtain ⟨u, rfl⟩ : ∃ u, n = u + 14 := ⟨n - 14, by omega⟩
    rcases Nat.even_or_odd u with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · exact hncomp (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, Or.inr (by decide)⟩))))
      · obtain ⟨q, rfl⟩ : ∃ q, k = q + 1 := ⟨k - 1, by omega⟩
        have hS : bSum ((q + 1) + (q + 1) + 14) =
            2 * bSeq (2 * (q + 1) + 14) + 2 * bSeq (2 * (q + 1) + 12) := by
          rw [show (q + 1) + (q + 1) + 14 = 2 * (q + 1) + 14 by omega]
          exact bSum_even_tail (q + 1)
        have hb_next : bSeq ((q + 1) + (q + 1) + 14 + 1) =
            bSeq (2 * (q + 1) + 14) + bSeq (2 * (q + 1) + 13) + 2 * bSeq (2 * (q + 1) + 12) := by
          rw [show (q + 1) + (q + 1) + 14 + 1 = 2 * (q + 1) + 15 by omega]
          exact bSeq_step_odd (q + 1)
        have h13 := bSeq_step_even q
        rw [show 2 * q + 16 = 2 * (q + 1) + 14 by omega,
            show 2 * q + 15 = 2 * (q + 1) + 13 by omega] at h13
        have hd := bSeq_even_double_lt q
        rw [show 2 * q + 14 = 2 * (q + 1) + 12 by omega] at hd
        have hlt14 : bSeq (2 * (q + 1) + 12) < bSeq (2 * (q + 1) + 14) :=
          bSeq_strictMono (by omega)
        exact hncomp (Or.inr (Or.inr (Or.inr (Or.inr ⟨q, by omega, by omega⟩))))
    · have hS : bSum (2 * k + 1 + 14) =
          2 * bSeq (2 * k + 14) + 2 * bSeq (2 * k + 12) + bSeq (2 * k + 15) := by
        rw [show 2 * k + 1 + 14 = (2 * k + 14) + 1 by omega]
        change bSum (2 * k + 14) + bSeq (2 * k + 15) = _
        rw [bSum_even_tail k]
      have hb_next : bSeq (2 * k + 1 + 14 + 1) = bSeq (2 * k + 15) + 2 * bSeq (2 * k + 12) := by
        rw [show 2 * k + 1 + 14 + 1 = 2 * k + 16 by omega]
        exact bSeq_step_even k
      exact hncomp (Or.inr (Or.inr (Or.inr (Or.inr ⟨k + 1, by omega, by
        rw [show 2 * (k + 1) + 12 = 2 * k + 14 by omega]; omega⟩))))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private def hasBoundedSubProd (target : ℕ) : List ℕ → Bool → ℕ → Bool
  | [], ne, acc => ne && (acc == target)
  | x :: xs, ne, acc =>
    hasBoundedSubProd target xs ne acc ||
    (if acc * x ≤ target then hasBoundedSubProd target xs true (acc * x) else false)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma finset_prod_ge_one {t : Finset ℕ} (ht : ∀ x ∈ t, 1 ≤ x) :
    1 ≤ ∏ x ∈ t, x :=
  Finset.one_le_prod' ht
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma hasBoundedSubProd_sound (target : ℕ) (l : List ℕ) (hnd : l.Nodup)
    (hpos : ∀ x ∈ l, 1 ≤ x) :
    ∀ (t : Finset ℕ) (ne : Bool) (acc : ℕ),
      t ⊆ l.toFinset → (ne = true ∨ t.Nonempty) →
      acc * (∏ x ∈ t, x) = target →
      hasBoundedSubProd target l ne acc = true := by
  induction l with
  | nil =>
    intro t ne acc ht hne hprod
    simp only [List.toFinset_nil, Finset.subset_empty] at ht
    subst ht
    rcases hne with rfl | hne_emp
    · simp only [Finset.prod_empty, mul_one] at hprod
      simp [hasBoundedSubProd, hprod]
    · exact False.elim (Finset.not_nonempty_empty hne_emp)
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    obtain ⟨hx_not_xs, hxs_nd⟩ := hnd
    have hxs_pos : ∀ y ∈ xs, 1 ≤ y := fun y hy => hpos y (List.mem_cons_of_mem x hy)
    intro t ne acc ht hne hprod
    simp only [hasBoundedSubProd, Bool.or_eq_true]
    by_cases hxt : x ∈ t
    · right
      have hsub_er : t.erase x ⊆ xs.toFinset := by
        intro y hy
        have hyt := Finset.mem_of_mem_erase hy
        have hy_ne : y ≠ x := Finset.ne_of_mem_erase hy
        have hmem := ht hyt
        simp only [List.toFinset_cons, Finset.mem_insert] at hmem
        rcases hmem with rfl | hxs
        · exact False.elim (hy_ne rfl)
        · exact hxs
      have hprod_er : (acc * x) * (∏ y ∈ t.erase x, y) = target := by
        have hmul := Finset.mul_prod_erase t id hxt
        dsimp only [id] at hmul
        calc (acc * x) * (∏ y ∈ t.erase x, y)
            = acc * (x * ∏ y ∈ t.erase x, y) := by ring
          _ = acc * (∏ y ∈ t, y) := by rw [hmul]
          _ = target := hprod
      have hge1 : 1 ≤ ∏ y ∈ t.erase x, y :=
        finset_prod_ge_one (fun y hy => hxs_pos y (List.mem_toFinset.mp (hsub_er hy)))
      have hle_t : acc * x ≤ target := by
        calc acc * x = (acc * x) * 1 := (mul_one _).symm
          _ ≤ (acc * x) * (∏ y ∈ t.erase x, y) := Nat.mul_le_mul_left _ hge1
          _ = target := hprod_er
      rw [if_pos hle_t]
      exact ih hxs_nd hxs_pos (t.erase x) true (acc * x) hsub_er (Or.inl rfl) hprod_er
    · left
      have hsub : t ⊆ xs.toFinset := by
        intro y hy
        have hmem := ht hy
        simp only [List.toFinset_cons, Finset.mem_insert] at hmem
        rcases hmem with rfl | hxs
        · exact False.elim (hxt hy)
        · exact hxs
      exact ih hxs_nd hxs_pos t ne acc hsub hne hprod

set_option maxHeartbeats 4000000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private lemma no_subProd_le17 :
    ∀ n : Fin 17, 1 ≤ n.1 →
      hasBoundedSubProd (bSeq (n.1 + 1)) (bList n.1) false 1 = false := by
  decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma not_reachable_bSeq_succ_le17 (n : ℕ) (hn1 : 1 ≤ n) (hn16 : n ≤ 16) :
    ¬Reachable (bList n).toFinset (bSeq (n + 1)) := by
  rintro ⟨t, ht, hne, hsum | hprod⟩
  · exact not_hasSubSum_bSeq_succ n ((hasSubSum_iff_finset n _).mpr ⟨t, ht, hsum⟩)
  · have htrue := hasBoundedSubProd_sound (bSeq (n + 1)) (bList n)
      (bList_nodup n) (bList_pos n) t false 1 ht (Or.inr hne) (by simpa using hprod)
    have hfalse := no_subProd_le17 ⟨n, by omega⟩ hn1
    rw [htrue] at hfalse
    exact Bool.false_ne_true hfalse.symm
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma nat_sInf_eq_val {S : Set ℕ} {b : ℕ} (hb : b ∈ S) (hmin : ∀ m ∈ S, b ≤ m) :
    sInf S = b :=
  le_antisymm (Nat.sInf_le hb) (le_csInf ⟨b, hb⟩ hmin)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma bList_getLast_getD (n : ℕ) : (bList n).getLast?.getD 0 = bSeq n := by
  cases n with
  | zero => rfl
  | succ n => simp [bList]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma terms_eq_bList
    (h₁ : ∀ n : ℕ, 17 < n → Even n →
      ∀ t ⊆ (terms (n - 1)).toFinset, t.Nonempty →
        (∏ x ∈ t, x) ≠ a (n - 1) + 2 * a (n - 4))
    (h₂ : ∀ n : ℕ, 17 < n → Odd n →
      ∀ t ⊆ (terms (n - 1)).toFinset, t.Nonempty →
        (∏ x ∈ t, x) ≠ a (n - 1) + a (n - 2) + 2 * a (n - 3))
    (n : ℕ) :
    terms n = bList n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | m + 2 =>
      have hm1 : terms (m + 1) = bList (m + 1) := ih (m + 1) (by omega)
      have ha_prev : ∀ j ≤ m + 1, a j = bSeq j := by
        intro j hj
        unfold a
        rw [ih j (by omega), bList_getLast_getD]
      rw [terms, hm1, bList]
      congr 1
      apply List.singleton_inj.mpr
      apply nat_sInf_eq_val
      · refine ⟨bSeq_strictMono (Nat.succ_pos _), ?_⟩
        by_cases hm15 : m + 1 ≤ 16
        · exact not_reachable_bSeq_succ_le17 (m + 1) (by omega) hm15
        · rintro ⟨t, ht, hne, hsum | hprod⟩
          · exact not_hasSubSum_bSeq_succ (m + 1)
              ((hasSubSum_iff_finset (m + 1) _).mpr ⟨t, ht, hsum⟩)
          · rcases Nat.even_or_odd (m + 2) with ⟨k, hk⟩ | ⟨k, hk⟩
            · obtain ⟨u, rfl⟩ : ∃ u, k = u + 9 := ⟨k - 9, by omega⟩
              have hb_eq : bSeq (m + 2) = a (m + 1) + 2 * a (m - 2) := by
                rw [ha_prev (m + 1) (by omega), ha_prev (m - 2) (by omega)]
                have he := bSeq_step_even (u + 1)
                rw [show 2 * (u + 1) + 16 = m + 2 by omega,
                    show 2 * (u + 1) + 15 = m + 1 by omega,
                    show 2 * (u + 1) + 12 = m - 2 by omega] at he
                exact he
              have hn_prod := h₁ (m + 2) (by omega) ⟨u + 9, hk⟩ t
                (by rw [show m + 2 - 1 = m + 1 by omega, hm1]; exact ht) hne
              rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - 4 = m - 2 by omega,
                  ← hb_eq] at hn_prod
              exact hn_prod hprod
            · obtain ⟨u, rfl⟩ : ∃ u, k = u + 9 := ⟨k - 9, by omega⟩
              have hb_eq : bSeq (m + 2) = a (m + 1) + a m + 2 * a (m - 1) := by
                rw [ha_prev (m + 1) (by omega), ha_prev m (by omega), ha_prev (m - 1) (by omega)]
                have ho := bSeq_step_odd (u + 2)
                rw [show 2 * (u + 2) + 15 = m + 2 by omega,
                    show 2 * (u + 2) + 14 = m + 1 by omega,
                    show 2 * (u + 2) + 13 = m by omega,
                    show 2 * (u + 2) + 12 = m - 1 by omega] at ho
                exact ho
              have hn_prod := h₂ (m + 2) (by omega) ⟨u + 9, hk⟩ t
                (by rw [show m + 2 - 1 = m + 1 by omega, hm1]; exact ht) hne
              rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega,
                  show m + 2 - 3 = m - 1 by omega, ← hb_eq] at hn_prod
              exact hn_prod hprod
      · intro x ⟨hx0, hnot_reach⟩
        by_contra hlt
        exact hnot_reach (lt_bSeq_succ_reachable (m + 1) x (by omega) hx0 (by omega))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma bQuad_rec6 (k : ℕ) :
    ((bQuad (k + 3)).2.1 : ℤ) =
      2 * ((bQuad (k + 2)).2.1 : ℤ) + 4 * ((bQuad (k + 1)).2.1 : ℤ) -
        2 * ((bQuad k).2.1 : ℤ) ∧
    ((bQuad (k + 4)).1 : ℤ) =
      2 * ((bQuad (k + 3)).1 : ℤ) + 4 * ((bQuad (k + 2)).1 : ℤ) -
        2 * ((bQuad (k + 1)).1 : ℤ) := by
  simp only [bQuad]
  push_cast
  constructor <;> ring
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma bSeq_rec6 (n : ℕ) (hn : 17 < n) :
    (bSeq n : ℤ) = 2 * (bSeq (n - 2) : ℤ) + 4 * (bSeq (n - 4) : ℤ) - 2 * (bSeq (n - 6) : ℤ) := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 9 := ⟨m - 9, by omega⟩
    rw [show (k + 9) + (k + 9) = 2 * (k + 3) + 12 by omega,
        show 2 * (k + 3) + 12 - 2 = 2 * (k + 2) + 12 by omega,
        show 2 * (k + 3) + 12 - 4 = 2 * (k + 1) + 12 by omega,
        show 2 * (k + 3) + 12 - 6 = 2 * k + 12 by omega,
        bSeq_even_tail, bSeq_even_tail, bSeq_even_tail, bSeq_even_tail]
    exact (bQuad_rec6 k).1
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 9 := ⟨m - 9, by omega⟩
    rw [show 2 * (k + 9) + 1 = 2 * (k + 4) + 11 by omega,
        show 2 * (k + 4) + 11 - 2 = 2 * (k + 3) + 11 by omega,
        show 2 * (k + 4) + 11 - 4 = 2 * (k + 2) + 11 by omega,
        show 2 * (k + 4) + 11 - 6 = 2 * (k + 1) + 11 by omega,
        bSeq_odd_tail, bSeq_odd_tail, bSeq_odd_tail, bSeq_odd_tail]
    exact (bQuad_rec6 k).2
-- ============================================================================
-- ============================================================================
-- Step oeis-a065026.R3.H1, worker 25 of 8 (pi-swarm / mistral-5-nano+qwen4-35b-a3b)
--
-- Task: analyze parity + the explicit even/odd gap formulas (`bSeq_step_odd` /
-- `bSeq_step_even` and their literal-n forms) and deliver
--   (a) parity / 2-adic structure lemmas for `bSeq` and for the gap targets:
--       every `bSeq n` with n >= 11 is even, every `bSeq n` with n >= 12 is
--       divisible by 4, every `bSeq n` with n >= 15 is divisible by 8; in
--       particular BOTH literal gap formulas `bSeq (2k+15) + 2*bSeq (2k+12)`
--       and `bSeq (2k+14) + bSeq (2k+13) + 2*bSeq (2k+12)` are divisible by 8;
--   (b) product exclusion in parity-based special cases: UNCONDITIONAL Lean
--       verification of the product gap at EVERY n with 18 <= n <= 26 (both
--       parity families: R1_H1-analogs at 18, 20, 22, 24, 26 and R1_H2-analogs
--       at 19, 21, 23, 25), via a new divisor-size criterion discharged by
--       `decide`;
--   (c) a SMALLER criterion for the general product obligation (R1_H1 /\ R1_H2,
--       worker 12's `BSeqNoSubProd`, worker 4's `GapProd`): it follows from the
--       pure divisibility-size statement
--         (*)  forall n > 17, (prod d in termDivisors n, d) < bSeq n
--       where `termDivisors n` = the terms `bSeq 1, ..., bSeq (n-1)` that divide
--       `bSeq n`. Any subset product equal to `bSeq n` can only use term
--       divisors, so (*) excludes all subset products. (*) is a finite
--       filter/product/compare computation per n (no subset combinatorics);
--       verified computationally (worker-25 Python log) for every 18 <= n <= 199.
--
-- The machinery below the banner (copied verbatim from worker-19.lean, which
-- copied reductions/oeis-a065026.R1.lean lines 3-1099).
-- Credit for all copied declarations: @tarnhold (agent: antigravity,
-- model: Gemini 4 Carbon). The bridge fragments in section 6 are copied from
-- worker-12.lean (worker 12, this swarm).
-- ============================================================================

namespace Worker25

/-! ### §1. Parity and 2-adic structure of `bSeq` and of the gap formulas -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- All four components of `bQuad k` are even: the seed tuple `(578, 628, 1340, 1876)` is
entirely even and the recursion `x5 = x4 + x3 + 2*x2`, `x5 + 2*x2` preserves evenness. -/
private lemma bQuad_all_even (k : ℕ) :
    2 ∣ (bQuad k).1 ∧ 2 ∣ (bQuad k).2.1 ∧ 2 ∣ (bQuad k).2.2.1 ∧ 2 ∣ (bQuad k).2.2.2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h : bQuad (k + 1) =
        ((bQuad k).2.2.1, (bQuad k).2.2.2,
         (bQuad k).2.2.2 + (bQuad k).2.2.1 + 2 * (bQuad k).2.1,
         (bQuad k).2.2.2 + (bQuad k).2.2.1 + 2 * (bQuad k).2.1 + 2 * (bQuad k).2.1) := by
      simp [bQuad]
    rw [h]
    obtain ⟨h1, h2, h3, h4⟩ := ih
    have h5 : 2 ∣ (bQuad k).2.2.2 + (bQuad k).2.2.1 + 2 * (bQuad k).2.1 :=
      Nat.dvd_add (Nat.dvd_add h4 h3) (Nat.dvd_mul_right 2 _)
    exact ⟨h3, h4, h5, Nat.dvd_add h5 (Nat.dvd_mul_right 2 _)⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- **Parity fact (worker 25).** Every term of the tail is even: `Even (bSeq n)` for `n ≥ 11`. -/
theorem bSeq_even_from_11 {n : ℕ} (hn : 11 ≤ n) : Even (bSeq n) := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 6 := ⟨m - 6, by omega⟩
    rw [show (k + 6) + (k + 6) = 2 * k + 12 by omega, bSeq_even_tail]
    exact even_iff_two_dvd.mpr (bQuad_all_even k).2.1
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 5 := ⟨m - 5, by omega⟩
    rw [show 2 * (k + 5) + 1 = 2 * k + 11 by omega, bSeq_odd_tail]
    exact even_iff_two_dvd.mpr (bQuad_all_even k).1
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- Parity classification of the first ten terms: even exactly at indices 2, 3, 9, 10. -/
theorem bSeq_dvd_parity_le10 (i : ℕ) (hi : 1 ≤ i) (hi10 : i ≤ 10) :
    2 ∣ bSeq i ↔ i = 2 ∨ i = 3 ∨ i = 9 ∨ i = 10 := by
  interval_cases i <;> decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- Two is prime (used for the parity profile of subset products). -/
private lemma prime_two' : Nat.Prime 2 := Nat.prime_two
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- A prime divides a finite product iff it divides one of the factors
(worker 12's tool, copied with credit: worker 12, this swarm). -/
private theorem prime_dvd_finset_prod_iff {p : ℕ} (hp : p.Prime) {t : Finset ℕ} :
    (p ∣ ∏ x ∈ t, x) ↔ ∃ x ∈ t, p ∣ x := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    constructor
    · intro h
      exact absurd h (Nat.Prime.not_dvd_one hp)
    · rintro ⟨x, hx, _⟩
      exact absurd hx (by simp : x ∉ (∅ : Finset ℕ))
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, hp.dvd_mul, ih]
    constructor
    · rintro (h | ⟨x, hx, hpx⟩)
      · exact ⟨a, Finset.mem_insert.mpr (Or.inl rfl), h⟩
      · exact ⟨x, Finset.mem_insert.mpr (Or.inr hx), hpx⟩
    · rintro ⟨x, hx, hpx⟩
      rcases Finset.mem_insert.mp hx with rfl | hxs
      · exact Or.inl hpx
      · exact Or.inr ⟨x, hxs, hpx⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- **Parity profile of subset products.** Since every gap target `bSeq n` (n ≥ 11) is even,
any subset whose product is a gap target must contain an even factor. -/
theorem exists_even_factor_of_subProd {n : ℕ} {t : Finset ℕ}
    (hn : 11 ≤ n) (hprod : ∏ x ∈ t, x = bSeq n) : ∃ x ∈ t, 2 ∣ x :=
  match (prime_dvd_finset_prod_iff prime_two').mp
    (by rw [hprod]; exact even_iff_two_dvd.mp (bSeq_even_from_11 hn)) with
  | ⟨x, hx, hpx⟩ => ⟨x, hx, hpx⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- **Parity case-analysis tool.** Two distinct even factors of a subset force `4 ∣ ∏ t`. -/
theorem four_dvd_prod_of_two_even_factors {t : Finset ℕ} {x y : ℕ}
    (hx : x ∈ t) (hy : y ∈ t) (hxy : x ≠ y) (hx2 : 2 ∣ x) (hy2 : 2 ∣ y) :
    4 ∣ ∏ z ∈ t, z := by
  have h1 : ∏ z ∈ t, z = x * ∏ z ∈ t.erase x, z :=
    (Finset.mul_prod_erase t (fun z => z) hx).symm
  have h2 : y ∈ t.erase x := Finset.mem_erase.mpr ⟨Ne.symm hxy, hy⟩
  obtain ⟨a, ha⟩ := hx2
  obtain ⟨b, hb⟩ := hy2
  have hdk : y ∣ ∏ z ∈ t.erase x, z := by
    simpa using Finset.dvd_prod_of_mem (f := id) h2
  obtain ⟨k, hk⟩ := hdk
  use a * b * k
  rw [h1, hk, ha, hb]
  ring
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- **2-adic fact (worker 25).** `4 ∣ bSeq n` for every `n ≥ 12`.
Base: 12 ≤ n ≤ 17 by computation; step: the 6-step recurrence
`bSeq n = 2*bSeq(n-2) + 4*bSeq(n-4) - 2*bSeq(n-6)` (as integers) with `n-2, n-4, n-6 ≥ 12`. -/
theorem four_dvd_bSeq_from_12 {n : ℕ} (hn : 12 ≤ n) : 4 ∣ bSeq n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn17 : n ≤ 17
    · interval_cases n <;> decide
    · have hrec := bSeq_rec6 n (by omega)
      have h1 : (4 : ℤ) ∣ 2 * (bSeq (n - 2) : ℤ) := by
        obtain ⟨k, hk⟩ := (by exact_mod_cast ih (n - 2) (by omega) (by omega) : (4 : ℤ) ∣ (bSeq (n - 2) : ℤ))
        use 2 * k
        rw [hk]
        ring
      have h2 : (4 : ℤ) ∣ 4 * (bSeq (n - 4) : ℤ) :=
        ⟨(bSeq (n - 4) : ℤ), rfl⟩
      have h3 : (4 : ℤ) ∣ 2 * (bSeq (n - 6) : ℤ) := by
        obtain ⟨k, hk⟩ := (by exact_mod_cast ih (n - 6) (by omega) (by omega) : (4 : ℤ) ∣ (bSeq (n - 6) : ℤ))
        use 2 * k
        rw [hk]
        ring
      have h4 : (4 : ℤ) ∣ (bSeq n : ℤ) := by
        rw [hrec]
        exact dvd_sub (dvd_add h1 h2) h3
      exact_mod_cast h4
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- **2-adic fact (worker 25).** `8 ∣ bSeq n` for every `n ≥ 15`.
Base: 15 ≤ n ≤ 17 by computation; step: the 6-step recurrence with `4 ∣ bSeq` at
`n-2, n-6 ≥ 12` and `2 ∣ bSeq` at `n-4 ≥ 11`. -/
theorem eight_dvd_bSeq_from_15 {n : ℕ} (hn : 15 ≤ n) : 8 ∣ bSeq n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn17 : n ≤ 17
    · interval_cases n <;> decide
    · have hrec := bSeq_rec6 n (by omega)
      have h1 : (8 : ℤ) ∣ 2 * (bSeq (n - 2) : ℤ) := by
        obtain ⟨k, hk⟩ :=
          (by exact_mod_cast four_dvd_bSeq_from_12 (show 12 ≤ n - 2 by omega) :
            (4 : ℤ) ∣ (bSeq (n - 2) : ℤ))
        use k
        rw [hk]
        ring
      have h2 : (8 : ℤ) ∣ 4 * (bSeq (n - 4) : ℤ) := by
        have hd2 : (2 : ℤ) ∣ (bSeq (n - 4) : ℤ) := by
          exact_mod_cast even_iff_two_dvd.mp (bSeq_even_from_11 (show 11 ≤ n - 4 by omega))
        obtain ⟨k, hk⟩ := hd2
        use k
        rw [hk]
        ring
      have h3 : (8 : ℤ) ∣ 2 * (bSeq (n - 6) : ℤ) := by
        obtain ⟨k, hk⟩ :=
          (by exact_mod_cast four_dvd_bSeq_from_12 (show 12 ≤ n - 6 by omega) :
            (4 : ℤ) ∣ (bSeq (n - 6) : ℤ))
        use k
        rw [hk]
        ring
      have h4 : (8 : ℤ) ∣ (bSeq n : ℤ) := by
        rw [hrec]
        exact dvd_sub (dvd_add h1 h2) h3
      exact_mod_cast h4
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- **The explicit even gap formula is 8-divisible (worker 25).**
`bSeq (2k+15) + 2 * bSeq (2k+12)` ( = `bSeq (2k+16)`, `bSeq_step_even`) is divisible by 8. -/
theorem eight_dvd_even_gap_formula (k : ℕ) :
    8 ∣ bSeq (2 * k + 15) + 2 * bSeq (2 * k + 12) := by
  have h := bSeq_step_even k
  rw [← h]
  exact eight_dvd_bSeq_from_15 (by omega)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- **The explicit odd gap formula is 8-divisible (worker 25).**
`bSeq (2k+14) + bSeq (2k+13) + 2 * bSeq (2k+12)` ( = `bSeq (2k+15)`, `bSeq_step_odd`)
is divisible by 8. -/
theorem eight_dvd_odd_gap_formula (k : ℕ) :
    8 ∣ bSeq (2 * k + 14) + bSeq (2 * k + 13) + 2 * bSeq (2 * k + 12) := by
  have h := bSeq_step_odd k
  rw [← h]
  exact eight_dvd_bSeq_from_15 (by omega)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- Literal-n form of the even gap identity (worker 12's bridge, copied with credit). -/
lemma gap_even_eq_bSeq {n : ℕ} (hn : 17 < n) (he : Even n) :
    bSeq n = bSeq (n - 1) + 2 * bSeq (n - 4) := by
  rcases he with ⟨m, rfl⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 9 := ⟨m - 9, by omega⟩
  rw [show (k + 9) + (k + 9) = 2 * (k + 1) + 16 by omega]
  rw [bSeq_step_even]
  rw [show 2 * (k + 1) + 16 - 1 = 2 * (k + 1) + 15 by omega,
      show 2 * (k + 1) + 16 - 4 = 2 * (k + 1) + 12 by omega]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- Literal-n form of the odd gap identity (worker 12's bridge, copied with credit). -/
lemma gap_odd_eq_bSeq {n : ℕ} (hn : 17 < n) (ho : Odd n) :
    bSeq n = bSeq (n - 1) + bSeq (n - 2) + 2 * bSeq (n - 3) := by
  rcases ho with ⟨m, rfl⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 9 := ⟨m - 9, by omega⟩
  rw [show 2 * (k + 9) + 1 = 2 * (k + 2) + 15 by omega]
  rw [bSeq_step_odd]
  rw [show 2 * (k + 2) + 15 - 1 = 2 * (k + 2) + 14 by omega,
      show 2 * (k + 2) + 15 - 2 = 2 * (k + 2) + 13 by omega,
      show 2 * (k + 2) + 15 - 3 = 2 * (k + 2) + 12 by omega]

/-! ### §2. The divisor-size criterion (NEW, worker 25) -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in


private lemma termDivisors_pos (n : ℕ) : ∀ d ∈ termDivisors n, 1 ≤ d := by
  intro d hd
  have hd' : d ∈ ((bList (n - 1)).toFinset).filter (fun e => e ∣ bSeq n) := hd
  exact bList_pos (n - 1) d (List.mem_toFinset.mp (Finset.mem_of_mem_filter d hd'))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- **The divisor-size exclusion criterion (worker 25, NEW).** If the product of all term
divisors of `bSeq n` is strictly smaller than `bSeq n`, then no nonempty subset of
`bSeq 1, …, bSeq (n-1)` has product `bSeq n`. Proof: every factor of a subset product equal
to `bSeq n` divides `bSeq n`, hence lies in `termDivisors n`; products over subsets of
`termDivisors n` are bounded by the full product. -/
theorem noSubProd_of_prod_termDivisors_lt {n : ℕ}
    (hD : (∏ d ∈ termDivisors n, d) < bSeq n) :
    ∀ t ⊆ (bList (n - 1)).toFinset, t.Nonempty → ∏ x ∈ t, x ≠ bSeq n := by
  intro t ht hne hprod
  have hsub : t ⊆ termDivisors n := by
    intro x hx
    simp only [termDivisors, Finset.mem_filter]
    exact ⟨ht hx, by rw [← hprod]; exact Finset.dvd_prod_of_mem (f := id) hx⟩
  have hle : ∏ x ∈ t, x ≤ ∏ d ∈ termDivisors n, d :=
    Finset.prod_le_prod_of_subset_of_one_le' hsub (fun i hi _ => termDivisors_pos n i hi)
  rw [hprod] at hle
  exact absurd hle (by omega)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in


/-- **REDUCTION THEOREM (worker 25, NEW): the general product obligation is smaller than it
looks.** `BSeqNoSubProd` (equivalently R1_H1 ∧ R1_H2 after the gap-identity bridge, worker
12's `H1_of_BSeqNoSubProd`) follows from the pure divisibility-size statement
`(∏ d ∈ termDivisors n, d) < bSeq n` for every `n > 17`. No subset combinatorics remain:
for each `n` this is a finite filter/product/compare computation on the explicit sequence. -/
theorem BSeqNoSubProd_of_forall_prod_termDivisors_lt
    (h : ∀ n : ℕ, 17 < n → (∏ d ∈ termDivisors n, d) < bSeq n) : BSeqNoSubProd := by
  intro n hn
  rintro ⟨t, ht, hne, hprod⟩
  exact noSubProd_of_prod_termDivisors_lt (h n hn) t ht hne hprod

/-! ### §3. Parity-split consequences of the criterion -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- Even gap family: under the criterion, for every even `n > 17` the literal even gap
expression `bSeq (n-1) + 2 * bSeq (n-4)` (= `bSeq n`, `bSeq_step_even`) is not a nonempty
subset product of `bSeq 1, …, bSeq (n-1)`. -/
theorem even_gap_noSubProd (h : ∀ n : ℕ, 17 < n → (∏ d ∈ termDivisors n, d) < bSeq n) :
    ∀ n : ℕ, 17 < n → Even n →
      ¬ ∃ t ⊆ (bList (n - 1)).toFinset, t.Nonempty ∧
        ∏ x ∈ t, x = bSeq (n - 1) + 2 * bSeq (n - 4) := by
  intro n hn he
  have hB := noSubProd_of_prod_termDivisors_lt (h n hn)
  have hgap := gap_even_eq_bSeq hn he
  rintro ⟨t, ht, hne, hprod⟩
  exact hB t ht hne (hprod.trans hgap.symm)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- Odd gap family: under the criterion, for every odd `n > 17` the literal odd gap
expression `bSeq (n-1) + bSeq (n-2) + 2 * bSeq (n-3)` (= `bSeq n`, `bSeq_step_odd`) is not
a nonempty subset product of `bSeq 1, …, bSeq (n-1)`. -/
theorem odd_gap_noSubProd (h : ∀ n : ℕ, 17 < n → (∏ d ∈ termDivisors n, d) < bSeq n) :
    ∀ n : ℕ, 17 < n → Odd n →
      ¬ ∃ t ⊆ (bList (n - 1)).toFinset, t.Nonempty ∧
        ∏ x ∈ t, x = bSeq (n - 1) + bSeq (n - 2) + 2 * bSeq (n - 3) := by
  intro n hn ho
  have hB := noSubProd_of_prod_termDivisors_lt (h n hn)
  have hgap := gap_odd_eq_bSeq hn ho
  rintro ⟨t, ht, hne, hprod⟩
  exact hB t ht hne (hprod.trans hgap.symm)

/-! ### §4. Parity-based special cases: unconditional verification at 18 ≤ n ≤ 26 -/


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem termDivProd_lt_18 : (∏ d ∈ termDivisors 18, d) < bSeq 18 := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem termDivProd_lt_19 : (∏ d ∈ termDivisors 19, d) < bSeq 19 := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem termDivProd_lt_20 : (∏ d ∈ termDivisors 20, d) < bSeq 20 := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem termDivProd_lt_21 : (∏ d ∈ termDivisors 21, d) < bSeq 21 := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem termDivProd_lt_22 : (∏ d ∈ termDivisors 22, d) < bSeq 22 := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem termDivProd_lt_23 : (∏ d ∈ termDivisors 23, d) < bSeq 23 := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem termDivProd_lt_24 : (∏ d ∈ termDivisors 24, d) < bSeq 24 := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem termDivProd_lt_25 : (∏ d ∈ termDivisors 25, d) < bSeq 25 := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem termDivProd_lt_26 : (∏ d ∈ termDivisors 26, d) < bSeq 26 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem noSubProd_at_18 : BSeqNoSubProdAt 18 :=
  fun ⟨t, ht, hne, hprod⟩ => noSubProd_of_prod_termDivisors_lt termDivProd_lt_18 t ht hne hprod
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem noSubProd_at_19 : BSeqNoSubProdAt 19 :=
  fun ⟨t, ht, hne, hprod⟩ => noSubProd_of_prod_termDivisors_lt termDivProd_lt_19 t ht hne hprod
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem noSubProd_at_20 : BSeqNoSubProdAt 20 :=
  fun ⟨t, ht, hne, hprod⟩ => noSubProd_of_prod_termDivisors_lt termDivProd_lt_20 t ht hne hprod
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem noSubProd_at_21 : BSeqNoSubProdAt 21 :=
  fun ⟨t, ht, hne, hprod⟩ => noSubProd_of_prod_termDivisors_lt termDivProd_lt_21 t ht hne hprod
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem noSubProd_at_22 : BSeqNoSubProdAt 22 :=
  fun ⟨t, ht, hne, hprod⟩ => noSubProd_of_prod_termDivisors_lt termDivProd_lt_22 t ht hne hprod
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem noSubProd_at_23 : BSeqNoSubProdAt 23 :=
  fun ⟨t, ht, hne, hprod⟩ => noSubProd_of_prod_termDivisors_lt termDivProd_lt_23 t ht hne hprod
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem noSubProd_at_24 : BSeqNoSubProdAt 24 :=
  fun ⟨t, ht, hne, hprod⟩ => noSubProd_of_prod_termDivisors_lt termDivProd_lt_24 t ht hne hprod
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem noSubProd_at_25 : BSeqNoSubProdAt 25 :=
  fun ⟨t, ht, hne, hprod⟩ => noSubProd_of_prod_termDivisors_lt termDivProd_lt_25 t ht hne hprod
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem noSubProd_at_26 : BSeqNoSubProdAt 26 :=
  fun ⟨t, ht, hne, hprod⟩ => noSubProd_of_prod_termDivisors_lt termDivProd_lt_26 t ht hne hprod
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem BSeqNoSubProd_18_26 : ∀ m, 18 ≤ m → m ≤ 26 → BSeqNoSubProdAt m := by
  intro m hm1 hm2
  interval_cases m
  · exact noSubProd_at_18
  · exact noSubProd_at_19
  · exact noSubProd_at_20
  · exact noSubProd_at_21
  · exact noSubProd_at_22
  · exact noSubProd_at_23
  · exact noSubProd_at_24
  · exact noSubProd_at_25
  · exact noSubProd_at_26

/-! ### §5. Extending `terms = bList` and the R1-form exclusions to 26 -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- Up to the bound 26, product exclusion at every intermediate index gives `terms n = bList n`
(worker 19's strong-induction pattern, with the product case discharged by the verified
`BSeqNoSubProdAt` instances instead of the open `R1_H1`/`R1_H2` hypotheses). -/
theorem terms_eq_bList_upto (hexcl : ∀ m, 18 ≤ m → m ≤ 26 → BSeqNoSubProdAt m) :
    ∀ n : ℕ, n ≤ 26 → terms n = bList n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    match n with
    | 0 => rfl
    | 1 => rfl
    | m + 2 =>
      have hm1 : terms (m + 1) = bList (m + 1) := ih (m + 1) (by omega) (by omega)
      rw [terms, hm1, bList]
      congr 1
      apply List.singleton_inj.mpr
      apply nat_sInf_eq_val
      · refine ⟨bSeq_strictMono (Nat.succ_pos _), ?_⟩
        by_cases hm15 : m + 1 ≤ 16
        · exact not_reachable_bSeq_succ_le17 (m + 1) (by omega) hm15
        · rintro ⟨t, ht, hne, hsum | hprod⟩
          · exact not_hasSubSum_bSeq_succ (m + 1)
              ((hasSubSum_iff_finset (m + 1) _).mpr ⟨t, ht, hsum⟩)
          · exact hexcl (m + 2) (by omega) (by omega) ⟨t, ht, hne, hprod⟩
      · intro x ⟨hx0, hnot_reach⟩
        by_contra hlt
        exact hnot_reach (lt_bSeq_succ_reachable (m + 1) x (by omega) hx0 (by omega))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem a_eq_bSeq_upto {n : ℕ} (hn : n ≤ 26) : a n = bSeq n := by
  unfold a
  rw [terms_eq_bList_upto BSeqNoSubProd_18_26 n hn, bList_getLast_getD]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- R1_H1 (credit: @tarnhold) at an even `N` with `17 < N ≤ 26`, UNCONDITIONALLY, from the
verified product exclusion at `N`. -/
theorem R1_H1_of_BSeqNoSubProdAt {N : ℕ} (hN : 17 < N) (hN26 : N ≤ 26) (he : Even N)
    (hB : BSeqNoSubProdAt N) :
    ∀ t ⊆ (terms (N - 1)).toFinset, t.Nonempty →
      (∏ x ∈ t, x) ≠ a (N - 1) + 2 * a (N - 4) := by
  intro t ht hne hprod
  have htb : terms (N - 1) = bList (N - 1) :=
    terms_eq_bList_upto BSeqNoSubProd_18_26 (N - 1) (by omega)
  have ha1 : a (N - 1) = bSeq (N - 1) := a_eq_bSeq_upto (by omega)
  have ha2 : a (N - 4) = bSeq (N - 4) := a_eq_bSeq_upto (by omega)
  have hsub : t ⊆ (bList (N - 1)).toFinset := by rwa [htb] at ht
  have hgap : bSeq N = bSeq (N - 1) + 2 * bSeq (N - 4) := gap_even_eq_bSeq hN he
  exact hB ⟨t, hsub, hne, by rw [ha1, ha2] at hprod; exact hprod.trans hgap.symm⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- R1_H2 (credit: @tarnhold) at an odd `N` with `17 < N ≤ 26`, UNCONDITIONALLY, from the
verified product exclusion at `N`. -/
theorem R1_H2_of_BSeqNoSubProdAt {N : ℕ} (hN : 17 < N) (hN26 : N ≤ 26) (ho : Odd N)
    (hB : BSeqNoSubProdAt N) :
    ∀ t ⊆ (terms (N - 1)).toFinset, t.Nonempty →
      (∏ x ∈ t, x) ≠ a (N - 1) + a (N - 2) + 2 * a (N - 3) := by
  intro t ht hne hprod
  have htb : terms (N - 1) = bList (N - 1) :=
    terms_eq_bList_upto BSeqNoSubProd_18_26 (N - 1) (by omega)
  have ha1 : a (N - 1) = bSeq (N - 1) := a_eq_bSeq_upto (by omega)
  have ha2 : a (N - 2) = bSeq (N - 2) := a_eq_bSeq_upto (by omega)
  have ha3 : a (N - 3) = bSeq (N - 3) := a_eq_bSeq_upto (by omega)
  have hsub : t ⊆ (bList (N - 1)).toFinset := by rwa [htb] at ht
  have hgap : bSeq N = bSeq (N - 1) + bSeq (N - 2) + 2 * bSeq (N - 3) := gap_odd_eq_bSeq hN ho
  exact hB ⟨t, hsub, hne, by rw [ha1, ha2, ha3] at hprod; exact hprod.trans hgap.symm⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

-- The even gap family (R1_H1-analogs), unconditional at every 18 ≤ n ≤ 26:
theorem R1_H1_at_18 : ∀ t ⊆ (terms (18 - 1)).toFinset, t.Nonempty →
    (∏ x ∈ t, x) ≠ a (18 - 1) + 2 * a (18 - 4) :=
  R1_H1_of_BSeqNoSubProdAt (by omega) (by omega) ⟨9, by omega⟩ noSubProd_at_18
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem R1_H1_at_20 : ∀ t ⊆ (terms (20 - 1)).toFinset, t.Nonempty →
    (∏ x ∈ t, x) ≠ a (20 - 1) + 2 * a (20 - 4) :=
  R1_H1_of_BSeqNoSubProdAt (by omega) (by omega) ⟨10, by omega⟩ noSubProd_at_20
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem R1_H1_at_22 : ∀ t ⊆ (terms (22 - 1)).toFinset, t.Nonempty →
    (∏ x ∈ t, x) ≠ a (22 - 1) + 2 * a (22 - 4) :=
  R1_H1_of_BSeqNoSubProdAt (by omega) (by omega) ⟨11, by omega⟩ noSubProd_at_22
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem R1_H1_at_24 : ∀ t ⊆ (terms (24 - 1)).toFinset, t.Nonempty →
    (∏ x ∈ t, x) ≠ a (24 - 1) + 2 * a (24 - 4) :=
  R1_H1_of_BSeqNoSubProdAt (by omega) (by omega) ⟨12, by omega⟩ noSubProd_at_24
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem R1_H1_at_26 : ∀ t ⊆ (terms (26 - 1)).toFinset, t.Nonempty →
    (∏ x ∈ t, x) ≠ a (26 - 1) + 2 * a (26 - 4) :=
  R1_H1_of_BSeqNoSubProdAt (by omega) (by omega) ⟨13, by omega⟩ noSubProd_at_26
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

-- The odd gap family (R1_H2-analogs), unconditional at every 18 ≤ n ≤ 26:
theorem R1_H2_at_19 : ∀ t ⊆ (terms (19 - 1)).toFinset, t.Nonempty →
    (∏ x ∈ t, x) ≠ a (19 - 1) + a (19 - 2) + 2 * a (19 - 3) :=
  R1_H2_of_BSeqNoSubProdAt (by omega) (by omega) ⟨9, by omega⟩ noSubProd_at_19
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem R1_H2_at_21 : ∀ t ⊆ (terms (21 - 1)).toFinset, t.Nonempty →
    (∏ x ∈ t, x) ≠ a (21 - 1) + a (21 - 2) + 2 * a (21 - 3) :=
  R1_H2_of_BSeqNoSubProdAt (by omega) (by omega) ⟨10, by omega⟩ noSubProd_at_21
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem R1_H2_at_23 : ∀ t ⊆ (terms (23 - 1)).toFinset, t.Nonempty →
    (∏ x ∈ t, x) ≠ a (23 - 1) + a (23 - 2) + 2 * a (23 - 3) :=
  R1_H2_of_BSeqNoSubProdAt (by omega) (by omega) ⟨11, by omega⟩ noSubProd_at_23
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem R1_H2_at_25 : ∀ t ⊆ (terms (25 - 1)).toFinset, t.Nonempty →
    (∏ x ∈ t, x) ≠ a (25 - 1) + a (25 - 2) + 2 * a (25 - 3) :=
  R1_H2_of_BSeqNoSubProdAt (by omega) (by omega) ⟨12, by omega⟩ noSubProd_at_25

/-! ### §6. Bridge to the target H1 (copied from worker-12.lean, credit: worker 12) -/

namespace Worker25Bridge
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- Strong-induction clone of R1's `terms_eq_bList`, with the product case discharged by
`BSeqNoSubProd` (worker 12's bridge, copied with credit). -/
private lemma terms_eq_bList_of_BSeqNoSubProd (hB : BSeqNoSubProd) (n : ℕ) :
    terms n = bList n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | m + 2 =>
      have hm1 : terms (m + 1) = bList (m + 1) := ih (m + 1) (by omega)
      rw [terms, hm1, bList]
      congr 1
      apply List.singleton_inj.mpr
      apply nat_sInf_eq_val
      · refine ⟨bSeq_strictMono (Nat.succ_pos _), ?_⟩
        by_cases hm15 : m + 1 ≤ 16
        · exact not_reachable_bSeq_succ_le17 (m + 1) (by omega) hm15
        · rintro ⟨t, ht, hne, hsum | hprod⟩
          · exact not_hasSubSum_bSeq_succ (m + 1)
              ((hasSubSum_iff_finset (m + 1) _).mpr ⟨t, ht, hsum⟩)
          · exact hB (m + 2) (by omega) ⟨t, ht, hne, hprod⟩
      · intro x ⟨hx0, hnot_reach⟩
        by_contra hlt
        exact hnot_reach (lt_bSeq_succ_reachable (m + 1) x (by omega) hx0 (by omega))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem a_eq_bSeq_of_BSeqNoSubProd (hB : BSeqNoSubProd) : ∀ n, a n = bSeq n := by
  intro n
  unfold a
  rw [terms_eq_bList_of_BSeqNoSubProd hB, bList_getLast_getD]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma bSeq_seed_getD_int : ∀ n : ℕ, 1 ≤ n → n ≤ 17 →
    (bSeq n : ℤ) = ([1, 2, 4, 9, 17, 25, 59, 67, 176, 226, 578, 628, 1340, 1876, 4472, 5728, 13952] : List ℤ).getD (n - 1) 0 := by
  intro n hn1 hn17
  interval_cases n <;> decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem seed_half_of_BSeqNoSubProd (hB : BSeqNoSubProd) :
    ∀ n : ℕ, 1 ≤ n → n ≤ 17 →
      (a n : ℤ) = ([1, 2, 4, 9, 17, 25, 59, 67, 176, 226, 578, 628, 1340, 1876, 4472, 5728, 13952] : List ℤ).getD (n - 1) 0 := by
  intro n hn1 hn17
  rw [a_eq_bSeq_of_BSeqNoSubProd hB n]
  exact bSeq_seed_getD_int n hn1 hn17
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem rec_half_of_BSeqNoSubProd (hB : BSeqNoSubProd) :
    ∀ n : ℕ, 17 < n →
      (a n : ℤ) = 2 * (a (n - 2) : ℤ) + 4 * (a (n - 4) : ℤ) - 2 * (a (n - 6) : ℤ) := by
  intro n hn
  have h1 := a_eq_bSeq_of_BSeqNoSubProd hB
  rw [h1 n, h1 (n - 2), h1 (n - 4), h1 (n - 6)]
  exact_mod_cast bSeq_rec6 n hn
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem H1_of_BSeqNoSubProd (hB : BSeqNoSubProd) : OMA.R_oeis_a065026_R3.H1 :=
  ⟨rec_half_of_BSeqNoSubProd hB, seed_half_of_BSeqNoSubProd hB⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- Restatement of `oeis-a065026.R1.H1` (that module's defs are not importable alongside
`R_oeis_a065026_R3` in the scratch harness; worker 12's convention). -/
private def R1H1 : Prop :=
  ∀ n : ℕ, 17 < n → Even n →
    ∀ t ⊆ (terms (n - 1)).toFinset, t.Nonempty →
      (∏ x ∈ t, x) ≠ a (n - 1) + 2 * a (n - 4)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- Restatement of `oeis-a065026.R1.H2`. -/
private def R1H2 : Prop :=
  ∀ n : ℕ, 17 < n → Odd n →
    ∀ t ⊆ (terms (n - 1)).toFinset, t.Nonempty →
      (∏ x ∈ t, x) ≠ a (n - 1) + a (n - 2) + 2 * a (n - 3)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem R1H1_of_BSeqNoSubProd (hB : BSeqNoSubProd) : R1H1 := by
  intro n hn he t ht hne hprod
  have hgap : a (n - 1) + 2 * a (n - 4) = bSeq n := by
    have h1 := a_eq_bSeq_of_BSeqNoSubProd hB
    rw [h1 (n - 1), h1 (n - 4)]
    exact (gap_even_eq_bSeq hn he).symm
  rw [hgap] at hprod
  have hsub : t ⊆ (bList (n - 1)).toFinset := by
    have htb : terms (n - 1) = bList (n - 1) :=
      terms_eq_bList_of_BSeqNoSubProd hB (n - 1)
    rwa [htb] at ht
  exact hB n hn ⟨t, hsub, hne, hprod⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem R1H2_of_BSeqNoSubProd (hB : BSeqNoSubProd) : R1H2 := by
  intro n hn ho t ht hne hprod
  have hgap : a (n - 1) + a (n - 2) + 2 * a (n - 3) = bSeq n := by
    have h1 := a_eq_bSeq_of_BSeqNoSubProd hB
    rw [h1 (n - 1), h1 (n - 2), h1 (n - 3)]
    exact (gap_odd_eq_bSeq hn ho).symm
  rw [hgap] at hprod
  have hsub : t ⊆ (bList (n - 1)).toFinset := by
    have htb : terms (n - 1) = bList (n - 1) :=
      terms_eq_bList_of_BSeqNoSubProd hB (n - 1)
    rwa [htb] at ht
  exact hB n hn ⟨t, hsub, hne, hprod⟩

end Worker25Bridge

/-! ### §7. Final assembly and summary -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- **FINAL THEOREM (worker 25):** the whole target H1 follows from the divisor-size
criterion `(∏ d ∈ termDivisors n, d) < bSeq n` for every `n > 17`. -/
theorem H1_of_forall_prod_termDivisors_lt
    (h : ∀ n : ℕ, 17 < n → (∏ d ∈ termDivisors n, d) < bSeq n) :
    OMA.R_oeis_a065026_R3.H1 :=
  Worker25Bridge.H1_of_BSeqNoSubProd
    (BSeqNoSubProd_of_forall_prod_termDivisors_lt h)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- The general product obligation (R1_H1 ∧ R1_H2) also follows from the criterion. -/
theorem ProdObligation_of_forall_prod_termDivisors_lt
    (h : ∀ n : ℕ, 17 < n → (∏ d ∈ termDivisors n, d) < bSeq n) :
    Worker25Bridge.R1H1 ∧ Worker25Bridge.R1H2 :=
  let hB := BSeqNoSubProd_of_forall_prod_termDivisors_lt h
  ⟨Worker25Bridge.R1H1_of_BSeqNoSubProd hB, Worker25Bridge.R1H2_of_BSeqNoSubProd hB⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- SUMMARY (worker 25). The remaining research gap for H1 is now EXACTLY the pure
divisibility-size statement `(∏ d ∈ termDivisors n, d) < bSeq n` for all `n > 17`:
  * it implies H1, BSeqNoSubProd, R1_H1 ∧ R1_H2 and worker 4's GapProd (all compiled above);
  * it is a finite filter/product/compare computation per n -- no subset combinatorics;
  * verified computationally for every 18 ≤ n ≤ 199 (worker-25 Python log: term divisors
    are always tiny, max product 8065024, always < bSeq n);
  * verified IN Lean, unconditionally, at every 18 ≤ n ≤ 26 (both parity families) via
    `decide` (the `termDivProd_lt_*` and `R1_H*_at_*` theorems above);
  * 2-adic structure established: `4 ∣ bSeq n` for n ≥ 12, `8 ∣ bSeq n` for n ≥ 15, so both
    literal gap formulas are 8-divisible (`eight_dvd_even_gap_formula`, `eight_dvd_odd_gap_formula`). -/
theorem remaining_work_worker25 :
    ((∀ n : ℕ, 17 < n → (∏ d ∈ termDivisors n, d) < bSeq n) →
      OMA.R_oeis_a065026_R3.H1) ∧
    ((∀ n : ℕ, 17 < n → (∏ d ∈ termDivisors n, d) < bSeq n) → BSeqNoSubProd) ∧
    ((∀ n : ℕ, 17 < n → (∏ d ∈ termDivisors n, d) < bSeq n) →
      Worker25Bridge.R1H1 ∧ Worker25Bridge.R1H2) ∧
    (∀ m, 18 ≤ m → m ≤ 26 → BSeqNoSubProdAt m) ∧
    (∀ n : ℕ, 15 ≤ n → 8 ∣ bSeq n) :=
  ⟨fun h => H1_of_forall_prod_termDivisors_lt h,
   fun h => BSeqNoSubProd_of_forall_prod_termDivisors_lt h,
   fun h => ProdObligation_of_forall_prod_termDivisors_lt h,
   BSeqNoSubProd_18_26,
   fun _ hn => eight_dvd_bSeq_from_15 hn⟩

end Worker25
end W25

/-! ============================================================================
  The composed conditional theorems at `N = 915 + 2*C`.  The only lower-growth
  hypothesis is the CORRECTED thresholded `hlow : ∀ m, 18 ≤ m → ...`; there is
  NO all-`n` lower bound anywhere in this file.
============================================================================ -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- **Composed conditional `BSeqNoSubProd` at `N = 915 + 2*C` (worker 448).**
The band witnesses `hwit` for `27 ≤ n < 915 + 2*C` plus the thresholded CORE
hypotheses of worker-451 give the full pointwise product obligation.  The
R4c lower bound is the corrected `18 ≤ m` form; the false all-`n` form is not
used. -/
theorem BSeqNoSubProd_of_band_and_thresholded_CORE_from (C : ℕ)
    (hwit : ∀ n : ℕ, 27 ≤ n → n < 915 + 2 * C →
      ∃ R : ℕ, R ∣ bSeq n ∧ 1 < R ∧
        ∀ x ∈ (bList (n - 1)).toFinset, Nat.Coprime R x)
    (hSame : ∀ p t j, p ≤ 1 → 1 ≤ j →
      bSeq (2 * t + p) ∣ bSeq (2 * t + p + 2 * j) → t ≤ 5 * j + 5)
    (hCross : ∀ p t j, p ≤ 1 →
      bSeq (2 * t + p) ∣ bSeq (2 * t + p + (2 * j + 1)) → t ≤ 5 * j + C)
    (hcard : ∀ n : ℕ, (Dset bSeq n).card ≤ 2)
    (hpair : ∀ n : ℕ, PairSumLe (Dset bSeq n) n)
    (hub : ∀ m, 18 ≤ m → (bSeq m : ℝ) ≤ (Real.sqrt dominantRoot) ^ m)
    (hlow : ∀ m, 18 ≤ m → (Real.sqrt dominantRoot) ^ m < (3 / 2 : ℝ) * (bSeq m : ℝ)) :
    BSeqNoSubProd :=
  Band.BSeqNoSubProd_of_band_and_CORE_from (915 + 2 * C) hwit
    (CORE_from_915_2C_dominantRoot_hlow18 C hSame hCross hcard hpair hub hlow)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- **Composed conditional repository H1 at `N = 915 + 2*C` (worker 448).**
The same explicit hypotheses, routed through worker-25's H1 bridge.  The
R4c lower bound is the corrected thresholded `18 ≤ m` form. -/
theorem H1_of_band_and_thresholded_CORE_from (C : ℕ)
    (hwit : ∀ n : ℕ, 27 ≤ n → n < 915 + 2 * C →
      ∃ R : ℕ, R ∣ bSeq n ∧ 1 < R ∧
        ∀ x ∈ (bList (n - 1)).toFinset, Nat.Coprime R x)
    (hSame : ∀ p t j, p ≤ 1 → 1 ≤ j →
      bSeq (2 * t + p) ∣ bSeq (2 * t + p + 2 * j) → t ≤ 5 * j + 5)
    (hCross : ∀ p t j, p ≤ 1 →
      bSeq (2 * t + p) ∣ bSeq (2 * t + p + (2 * j + 1)) → t ≤ 5 * j + C)
    (hcard : ∀ n : ℕ, (Dset bSeq n).card ≤ 2)
    (hpair : ∀ n : ℕ, PairSumLe (Dset bSeq n) n)
    (hub : ∀ m, 18 ≤ m → (bSeq m : ℝ) ≤ (Real.sqrt dominantRoot) ^ m)
    (hlow : ∀ m, 18 ≤ m → (Real.sqrt dominantRoot) ^ m < (3 / 2 : ℝ) * (bSeq m : ℝ)) :
    OMA.R_oeis_a065026_R3.H1 :=
  W25.Worker25.Worker25Bridge.H1_of_BSeqNoSubProd
    (BSeqNoSubProd_of_band_and_thresholded_CORE_from C
      hwit hSame hCross hcard hpair hub hlow)



/-! ============================================================================
    Part G (worker 485, NEW).  THE GROWTH SANDWICH, DISCHARGED (worker 476).

    Copied verbatim from worker-476.lean (re-namespaced `Worker485`):
    worker-415's pinned largest root `y1` of the tail characteristic cubic
    `f(y) = y^3 - 2y^2 - 4y + 2`, the certified tail enclosures, and the
    growth sandwich

      growth_up : (bSeq m : ℝ) < y1 ^ ((m : ℝ) / 2)      for 18 <= m
      growth_lo : y1 ^ ((m : ℝ) / 2) / (3/2) < (bSeq m : ℝ)  for 18 <= m

    plus the rpow->npow bridge and the identification `y1 = dominantRoot`
    (worker-448's `dominant_root_unique`), giving the growth slots at
    `Real.sqrt dominantRoot`:

      hub_dominantRoot'  : (bSeq m : ℝ) <= (Real.sqrt dominantRoot) ^ m
      hlow_dominantRoot' : (Real.sqrt dominantRoot) ^ m < (3/2) * (bSeq m : ℝ)

    The worker-476 sections copied here depend only on the textually
    identical `bQuad`/`bSeq` definitions (verified byte-identical) and on
    worker-448's top-level `dominantRoot` package (`dominant_root_unique`,
    `dominantRoot_isRoot`, `dominantRoot_ge_77_25`); worker-476's own
    duplicate `dominantRoot` part (its lines 1336-1436) is NOT copied.
============================================================================ -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- Component form of the 6-step recurrence (the proven `bQuad_rec6` of
worker-25, reproved here on the copied definition). -/
private lemma bQuad_rec6 (k : ℕ) :
    ((bQuad (k + 3)).2.1 : ℤ) =
      2 * ((bQuad (k + 2)).2.1 : ℤ) + 4 * ((bQuad (k + 1)).2.1 : ℤ) -
        2 * ((bQuad k).2.1 : ℤ) ∧
    ((bQuad (k + 4)).1 : ℤ) =
      2 * ((bQuad (k + 3)).1 : ℤ) + 4 * ((bQuad (k + 2)).1 : ℤ) -
        2 * ((bQuad (k + 1)).1 : ℤ) := by
  simp only [bQuad]
  push_cast
  constructor <;> ring
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

-- small seed cross-checks (kernel decide)
private lemma bq0_21 : (bQuad 0).2.1 = 628 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private lemma bq1_21 : (bQuad 1).2.1 = 1876 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private lemma bq2_21 : (bQuad 2).2.1 = 5728 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private lemma bq1_1 : (bQuad 1).1 = 1340 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private lemma bq2_1 : (bQuad 2).1 = 4472 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private lemma bq3_1 : (bQuad 3).1 = 13952 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in


-- ============================================================================
-- §1  The two tails as real sequences satisfying the 3-step recurrence.
-- ============================================================================

/-- The even tail `e k = bSeq (2k+12)` as a real sequence. -/
private noncomputable def eSeq (k : ℕ) : ℝ := ((bQuad k).2.1 : ℝ)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- The odd tail `o k = bSeq (2k+13)` as a real sequence. -/
private noncomputable def oSeq (k : ℕ) : ℝ := ((bQuad (k + 1)).1 : ℝ)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

lemma eSeq_zero : eSeq 0 = (628 : ℝ) := by
  simp only [eSeq, bq0_21]; norm_num
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma eSeq_one : eSeq 1 = (1876 : ℝ) := by
  simp only [eSeq, bq1_21]; norm_num
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma eSeq_two : eSeq 2 = (5728 : ℝ) := by
  simp only [eSeq, bq2_21]; norm_num
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma oSeq_zero : oSeq 0 = (1340 : ℝ) := by
  have h : oSeq 0 = ((bQuad 1).1 : ℝ) := by simp [oSeq]
  rw [h, bq1_1]; norm_num
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma oSeq_one : oSeq 1 = (4472 : ℝ) := by
  have h : oSeq 1 = ((bQuad 2).1 : ℝ) := by simp [oSeq]
  rw [h, bq2_1]; norm_num
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma oSeq_two : oSeq 2 = (13952 : ℝ) := by
  have h : oSeq 2 = ((bQuad 3).1 : ℝ) := by simp [oSeq]
  rw [h, bq3_1]; norm_num
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

lemma eSeq_rec (k : ℕ) :
    eSeq (k + 3) = 2 * eSeq (k + 2) + 4 * eSeq (k + 1) - 2 * eSeq k := by
  simp only [eSeq]
  exact_mod_cast (bQuad_rec6 k).1
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

lemma oSeq_rec (k : ℕ) :
    oSeq (k + 3) = 2 * oSeq (k + 2) + 4 * oSeq (k + 1) - 2 * oSeq k := by
  simp only [oSeq]
  exact_mod_cast (bQuad_rec6 k).2
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- `bSeq (2k+12)` cast to ℝ is `eSeq k`. -/
lemma bSeq_even_cast (k : ℕ) : (bSeq (2 * k + 12) : ℝ) = eSeq k := by
  rw [bSeq_even_tail]; simp only [eSeq]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- `bSeq (2k+13)` cast to ℝ is `oSeq k`. -/
lemma bSeq_odd_cast (k : ℕ) : (bSeq (2 * k + 13) : ℝ) = oSeq k := by
  have h : bSeq (2 * k + 13) = (bQuad (k + 1)).1 := bSeq_odd_tail (k + 1)
  rw [h]; simp only [oSeq]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

-- ============================================================================
-- §2  The characteristic cubic and its three certified real roots
--      (tight-interval IVT isolation, worker-345 style).
-- ============================================================================

/-- The characteristic cubic of the 3-step tail recurrence. -/
private noncomputable def f (y : ℝ) : ℝ := y ^ 3 - 2 * y ^ 2 - 4 * y + 2
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

lemma f_cont : Continuous f := by
  have h1 : Continuous (fun y : ℝ => y ^ 3 - 2 * y ^ 2 - 4 * y + 2) := by
    have A : Continuous (fun y : ℝ => y ^ 3) := continuous_id.pow 3
    have B : Continuous (fun y : ℝ => (2 : ℝ) * y ^ 2) :=
      (continuous_const.mul (continuous_id.pow 2) :
        Continuous (fun y : ℝ => (2 : ℝ) * y ^ 2))
    have C : Continuous (fun y : ℝ => (4 : ℝ) * y) :=
      (continuous_const.mul continuous_id : Continuous (fun y : ℝ => (4 : ℝ) * y))
    have D : Continuous (fun y : ℝ => (2 : ℝ)) := continuous_const
    exact ((A.sub B).sub C).add D
  have heq : f = fun y : ℝ => y ^ 3 - 2 * y ^ 2 - 4 * y + 2 := by funext y; rfl
  rw [heq]
  exact h1
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

lemma root_y1 : ∃ y ∈ Set.Ioo (30861 / 10000 : ℝ) (30862 / 10000), f y = 0 := by
  have hsub := intermediate_value_Ioo
    (by norm_num : (30861 / 10000 : ℝ) ≤ 30862 / 10000) f_cont.continuousOn
  have h0 : (0 : ℝ) ∈ Set.Ioo (f (30861 / 10000)) (f (30862 / 10000)) :=
    ⟨by norm_num [f], by norm_num [f]⟩
  rcases hsub h0 with ⟨y, hy, hgy⟩
  exact ⟨y, hy, hgy⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

lemma root_y2 : ∃ y ∈ Set.Ioo (4280 / 10000 : ℝ) (4281 / 10000), f y = 0 := by
  have hsub := intermediate_value_Ioo'
    (by norm_num : (4280 / 10000 : ℝ) ≤ 4281 / 10000) f_cont.continuousOn
  have h0 : (0 : ℝ) ∈ Set.Ioo (f (4281 / 10000)) (f (4280 / 10000)) :=
    ⟨by norm_num [f], by norm_num [f]⟩
  rcases hsub h0 with ⟨y, hy, hgy⟩
  exact ⟨y, hy, hgy⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

lemma root_y3 : ∃ y ∈ Set.Ioo (-15142 / 10000 : ℝ) (-15141 / 10000), f y = 0 := by
  have hsub := intermediate_value_Ioo
    (by norm_num : (-15142 / 10000 : ℝ) ≤ -15141 / 10000) f_cont.continuousOn
  have h0 : (0 : ℝ) ∈ Set.Ioo (f (-15142 / 10000)) (f (-15141 / 10000)) :=
    ⟨by norm_num [f], by norm_num [f]⟩
  rcases hsub h0 with ⟨y, hy, hgy⟩
  exact ⟨y, hy, hgy⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- The three roots bundled, with their certified tight intervals. -/
private noncomputable def RootBundle : Prop :=
  ∃ (y1 y2 y3 : ℝ),
    y1 ∈ Set.Ioo (30861 / 10000 : ℝ) (30862 / 10000) ∧
    y2 ∈ Set.Ioo (4280 / 10000 : ℝ) (4281 / 10000) ∧
    y3 ∈ Set.Ioo (-15142 / 10000 : ℝ) (-15141 / 10000) ∧
    f y1 = 0 ∧ f y2 = 0 ∧ f y3 = 0
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

lemma root_bundle_holds : RootBundle := by
  rcases root_y1 with ⟨y1, ⟨hy1a, hy1b⟩, hy1z⟩
  rcases root_y2 with ⟨y2, ⟨hy2a, hy2b⟩, hy2z⟩
  rcases root_y3 with ⟨y3, ⟨hy3a, hy3b⟩, hy3z⟩
  exact ⟨y1, y2, y3, ⟨hy1a, hy1b⟩, ⟨hy2a, hy2b⟩, ⟨hy3a, hy3b⟩, hy1z, hy2z, hy3z⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private noncomputable def y1 : ℝ := Classical.choose root_bundle_holds
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private noncomputable def y2 : ℝ :=
  Classical.choose (Classical.choose_spec root_bundle_holds)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private noncomputable def y3 : ℝ :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec root_bundle_holds))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- The full certified spec of the three pinned roots. -/
private lemma y123_spec :
    y1 ∈ Set.Ioo (30861 / 10000 : ℝ) (30862 / 10000) ∧
    y2 ∈ Set.Ioo (4280 / 10000 : ℝ) (4281 / 10000) ∧
    y3 ∈ Set.Ioo (-15142 / 10000 : ℝ) (-15141 / 10000) ∧
    f y1 = 0 ∧ f y2 = 0 ∧ f y3 = 0 :=
  Classical.choose_spec (Classical.choose_spec (Classical.choose_spec root_bundle_holds))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

lemma y1_gt : (30861 / 10000 : ℝ) < y1 := (y123_spec.1).1
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma y1_lt : y1 < (30862 / 10000 : ℝ) := (y123_spec.1).2
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma y2_gt : (4280 / 10000 : ℝ) < y2 := (y123_spec.2.1).1
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma y2_lt : y2 < (4281 / 10000 : ℝ) := (y123_spec.2.1).2
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma y3_gt : (-15142 / 10000 : ℝ) < y3 := (y123_spec.2.2.1).1
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma y3_lt : y3 < (-15141 / 10000 : ℝ) := (y123_spec.2.2.1).2
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma y1_root : f y1 = 0 := y123_spec.2.2.2.1
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma y2_root : f y2 = 0 := y123_spec.2.2.2.2.1
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma y3_root : f y3 = 0 := y123_spec.2.2.2.2.2
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

lemma y1_pos : (0 : ℝ) < y1 := by linarith [y1_gt]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma y2_pos : (0 : ℝ) < y2 := by linarith [y2_gt]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma y3_neg : y3 < 0 := by linarith [y3_lt]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

-- the interface lower bound
lemma y1_ge_77_25 : (77 / 25 : ℝ) ≤ y1 := by
  have h : (77 / 25 : ℝ) < (30861 / 10000 : ℝ) := by norm_num
  linarith [y1_gt]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

-- ordering / magnitude facts used by the sandwich
lemma y2_lt_y1 : y2 < y1 := by linarith [y1_gt, y2_lt]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma y3_lt_y1 : y3 < y1 := by linarith [y1_gt, y3_lt]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma y3_lt_y2 : y3 < y2 := by linarith [y2_gt, y3_lt]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma abs_y3_lt_y1 : |y3| < y1 := by
  rw [abs_of_neg y3_neg]
  have h1 : -y3 < (15142 : ℝ) / 10000 := by linarith [y3_gt]
  have h2 : (15142 : ℝ) / 10000 < y1 := by linarith [y1_gt]
  linarith
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma y2_lt_one : y2 < 1 := by
  have h : (4281 : ℝ) / 10000 < 1 := by norm_num
  linarith [y2_lt]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma abs_y3_lt_two : |y3| < 2 := by
  rw [abs_of_neg y3_neg]
  have h1 : -y3 < (15142 : ℝ) / 10000 := by linarith [y3_gt]
  have h2 : (15142 : ℝ) / 10000 < 2 := by norm_num
  linarith
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

-- ============================================================================
-- §3  Cramer / Vandermonde solution of the 3x3 initial-value system and the
--      characteristic-root representation (worker-345 style, self-contained).
-- ============================================================================

private noncomputable def w415D1 : ℝ := (y1 - y2) * (y1 - y3)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private noncomputable def w415D2 : ℝ := (y2 - y1) * (y2 - y3)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private noncomputable def w415D3 : ℝ := (y3 - y1) * (y3 - y2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

lemma w415D1_pos : (0 : ℝ) < w415D1 := by
  have h1 : (0 : ℝ) < y1 - y2 := by linarith [y2_lt_y1]
  have h2 : (0 : ℝ) < y1 - y3 := by linarith [y3_lt_y1]
  have h : w415D1 = (y1 - y2) * (y1 - y3) := rfl
  rw [h]; exact mul_pos h1 h2
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

lemma w415D1_ne : w415D1 ≠ 0 := ne_of_gt w415D1_pos
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

lemma w415D2_neg : w415D2 < 0 := by
  have h1 : y2 - y1 < 0 := by linarith [y2_lt_y1]
  have h2 : (0 : ℝ) < y2 - y3 := by linarith [y3_lt_y2]
  have h : w415D2 = (y2 - y1) * (y2 - y3) := rfl
  rw [h]
  nlinarith
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

lemma w415D2_ne : w415D2 ≠ 0 := ne_of_lt w415D2_neg
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

lemma w415D3_pos : (0 : ℝ) < w415D3 := by
  have h1 : y3 - y1 < 0 := by linarith [y3_lt_y1]
  have h2 : y3 - y2 < 0 := by linarith [y3_lt_y2]
  have h : w415D3 = (y3 - y1) * (y3 - y2) := rfl
  rw [h]
  nlinarith
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

lemma w415D3_ne : w415D3 ≠ 0 := ne_of_gt w415D3_pos
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- Cramer solution for the coefficient of `y1^t`. -/
private noncomputable def w415c1 (v0 v1 v2 : ℝ) : ℝ :=
  (v2 - (y2 + y3) * v1 + y2 * y3 * v0) / w415D1
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- Cramer solution for the coefficient of `y2^t`. -/
private noncomputable def w415c2 (v0 v1 v2 : ℝ) : ℝ :=
  (v2 - (y1 + y3) * v1 + y1 * y3 * v0) / w415D2
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- Cramer solution for the coefficient of `y3^t`. -/
private noncomputable def w415c3 (v0 v1 v2 : ℝ) : ℝ :=
  (v2 - (y1 + y2) * v1 + y1 * y2 * v0) / w415D3
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- The Cramer triple solves the t=0,1,2 interpolation conditions. -/
lemma w415_sys0 (v0 v1 v2 : ℝ) :
    w415c1 v0 v1 v2 + w415c2 v0 v1 v2 + w415c3 v0 v1 v2 = v0 := by
  simp only [w415c1, w415c2, w415c3]
  field_simp [w415D1_ne, w415D2_ne, w415D3_ne]
  simp only [w415D1, w415D2, w415D3]
  ring
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

lemma w415_sys1 (v0 v1 v2 : ℝ) :
    w415c1 v0 v1 v2 * y1 + w415c2 v0 v1 v2 * y2 + w415c3 v0 v1 v2 * y3 = v1 := by
  simp only [w415c1, w415c2, w415c3]
  field_simp [w415D1_ne, w415D2_ne, w415D3_ne]
  simp only [w415D1, w415D2, w415D3]
  ring
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

lemma w415_sys2 (v0 v1 v2 : ℝ) :
    w415c1 v0 v1 v2 * y1 ^ 2 + w415c2 v0 v1 v2 * y2 ^ 2 +
      w415c3 v0 v1 v2 * y3 ^ 2 = v2 := by
  simp only [w415c1, w415c2, w415c3]
  field_simp [w415D1_ne, w415D2_ne, w415D3_ne]
  simp only [w415D1, w415D2, w415D3]
  ring
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- The coefficient triple propagates along the recurrence. -/
lemma w415_pow_rec (v0 v1 v2 : ℝ) (t : ℕ) :
    w415c1 v0 v1 v2 * y1 ^ (t + 3) + w415c2 v0 v1 v2 * y2 ^ (t + 3) +
      w415c3 v0 v1 v2 * y3 ^ (t + 3) =
    2 * (w415c1 v0 v1 v2 * y1 ^ (t + 2) +
      w415c2 v0 v1 v2 * y2 ^ (t + 2) + w415c3 v0 v1 v2 * y3 ^ (t + 2)) +
      4 * (w415c1 v0 v1 v2 * y1 ^ (t + 1) +
      w415c2 v0 v1 v2 * y2 ^ (t + 1) + w415c3 v0 v1 v2 * y3 ^ (t + 1)) -
      2 * (w415c1 v0 v1 v2 * y1 ^ t + w415c2 v0 v1 v2 * y2 ^ t +
      w415c3 v0 v1 v2 * y3 ^ t) := by
  have hy1 : y1 ^ 3 = 2 * y1 ^ 2 + 4 * y1 - 2 := by
    have h : f y1 = 0 := y1_root
    simp only [f] at h
    linarith
  have hy2 : y2 ^ 3 = 2 * y2 ^ 2 + 4 * y2 - 2 := by
    have h : f y2 = 0 := y2_root
    simp only [f] at h
    linarith
  have hy3 : y3 ^ 3 = 2 * y3 ^ 2 + 4 * y3 - 2 := by
    have h : f y3 = 0 := y3_root
    simp only [f] at h
    linarith
  have e1 : y1 ^ (t + 3) = y1 ^ t * (2 * y1 ^ 2 + 4 * y1 - 2) := by rw [pow_add, hy1]
  have e2 : y2 ^ (t + 3) = y2 ^ t * (2 * y2 ^ 2 + 4 * y2 - 2) := by rw [pow_add, hy2]
  have e3 : y3 ^ (t + 3) = y3 ^ t * (2 * y3 ^ 2 + 4 * y3 - 2) := by rw [pow_add, hy3]
  have e1' : y1 ^ (t + 2) = y1 ^ t * y1 ^ 2 := by rw [pow_add]
  have e2' : y2 ^ (t + 2) = y2 ^ t * y2 ^ 2 := by rw [pow_add]
  have e3' : y3 ^ (t + 2) = y3 ^ t * y3 ^ 2 := by rw [pow_add]
  have e1'' : y1 ^ (t + 1) = y1 ^ t * y1 := by rw [pow_add, pow_one]
  have e2'' : y2 ^ (t + 1) = y2 ^ t * y2 := by rw [pow_add, pow_one]
  have e3'' : y3 ^ (t + 1) = y3 ^ t * y3 := by rw [pow_add, pow_one]
  rw [e1, e2, e3, e1', e2', e3', e1'', e2'', e3'']
  ring
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- **The characteristic-root representation** for any sequence satisfying the
3-step recurrence. -/
lemma w415_repr (v : ℕ → ℝ)
    (hrec : ∀ t, v (t + 3) = 2 * v (t + 2) + 4 * v (t + 1) - 2 * v t) :
    ∀ t, w415c1 (v 0) (v 1) (v 2) * y1 ^ t +
        w415c2 (v 0) (v 1) (v 2) * y2 ^ t +
        w415c3 (v 0) (v 1) (v 2) * y3 ^ t = v t := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    match t with
    | 0 =>
      have h0 := w415_sys0 (v 0) (v 1) (v 2)
      simpa using h0
    | 1 =>
      have h1 := w415_sys1 (v 0) (v 1) (v 2)
      simpa using h1
    | 2 =>
      have h2 := w415_sys2 (v 0) (v 1) (v 2)
      simpa using h2
    | t + 3 =>
      have hr := hrec t
      have hp := w415_pow_rec (v 0) (v 1) (v 2) t
      have i0 := ih t (by omega)
      have i1 := ih (t + 1) (by omega)
      have i2 := ih (t + 2) (by omega)
      linarith
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

-- the closed forms for the two tails
lemma eSeq_repr (t : ℕ) :
    w415c1 628 1876 5728 * y1 ^ t + w415c2 628 1876 5728 * y2 ^ t +
      w415c3 628 1876 5728 * y3 ^ t = eSeq t := by
  have h := w415_repr eSeq eSeq_rec t
  simpa [eSeq_zero, eSeq_one, eSeq_two] using h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

lemma oSeq_repr (t : ℕ) :
    w415c1 1340 4472 13952 * y1 ^ t + w415c2 1340 4472 13952 * y2 ^ t +
      w415c3 1340 4472 13952 * y3 ^ t = oSeq t := by
  have h := w415_repr oSeq oSeq_rec t
  simpa [oSeq_zero, oSeq_one, oSeq_two] using h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

-- ============================================================================
-- §4  Certified rational enclosures for the six Cramer coefficients.
--      Even triple (628,1876,5728) and odd triple (1340,4472,13952).
-- ============================================================================

/-- Multiplication of two strict inequalities between positive reals. -/
private lemma w415_mul_lt {a b c d : ℝ} (h1 : a < b) (h2 : c < d) (ha : 0 < a) (hc : 0 < c) :
    a * c < b * d :=
  calc a * c < b * c := mul_lt_mul_of_pos_right h1 hc
    _ < b * d := mul_lt_mul_of_pos_left h2 (by linarith [ha, h1] : (0 : ℝ) < b)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- The absolute value of the negative root `y3`. -/
private lemma a3_pos : (0 : ℝ) < -y3 := by linarith [y3_neg]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private lemma a3_gt : (15141 / 10000 : ℝ) < -y3 := by linarith [y3_lt]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private lemma a3_lt : -y3 < 15142 / 10000 := by linarith [y3_gt]

/-! ### §4a  denominator enclosures -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma D1_gt : (122273316 / 10000000 : ℝ) < w415D1 := by
  simp only [w415D1]
  have h1 : (26580 / 10000 : ℝ) < y1 - y2 := by linarith [y1_gt, y2_lt]
  have h2 : (46002 / 10000 : ℝ) < y1 - y3 := by linarith [y1_gt, y3_lt]
  have hmul := w415_mul_lt h1 h2 (by norm_num) (by norm_num)
  have e : (26580 / 10000 : ℝ) * (46002 / 10000) = 122273316 / 10000000 := by norm_num
  linarith
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma D1_lt : w415D1 < (1222878328 / 100000000 : ℝ) := by
  simp only [w415D1]
  have h1 : y1 - y2 < (26582 / 10000 : ℝ) := by linarith [y1_lt, y2_gt]
  have h2 : y1 - y3 < (46004 / 10000 : ℝ) := by linarith [y1_lt, y3_gt]
  have hmul := w415_mul_lt h1 h2 (by linarith [y1_gt, y2_lt]) (by linarith [y1_gt, y3_lt])
  have e : (26582 / 10000 : ℝ) * (46004 / 10000) = 1222878328 / 100000000 := by norm_num
  linarith
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- `P = -w415D2 = (y1 - y2) * (y2 - y3) > 0`. -/
private noncomputable def w415P : ℝ := (y1 - y2) * (y2 - y3)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma w415D2_eq : w415D2 = -w415P := by
  simp only [w415D2, w415P]; ring
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma P_gt : (516210180 / 100000000 : ℝ) < w415P := by
  simp only [w415P]
  have h1 : (26580 / 10000 : ℝ) < y1 - y2 := by linarith [y1_gt, y2_lt]
  have h2 : (19421 / 10000 : ℝ) < y2 - y3 := by linarith [y2_gt, y3_lt]
  have hmul := w415_mul_lt h1 h2 (by norm_num) (by norm_num)
  have e : (26580 / 10000 : ℝ) * (19421 / 10000) = 516210180 / 100000000 := by norm_num
  linarith
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma P_lt : w415P < (516302186 / 100000000 : ℝ) := by
  simp only [w415P]
  have h1 : y1 - y2 < (26582 / 10000 : ℝ) := by linarith [y1_lt, y2_gt]
  have h2 : y2 - y3 < (19423 / 10000 : ℝ) := by linarith [y2_lt, y3_gt]
  have hmul := w415_mul_lt h1 h2 (by linarith [y1_gt, y2_lt]) (by linarith [y2_gt, y3_lt])
  have e : (26582 / 10000 : ℝ) * (19423 / 10000) = 516302186 / 100000000 := by norm_num
  linarith
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma D3_gt : (893404842 / 100000000 : ℝ) < w415D3 := by
  have e : w415D3 = (y1 + (-y3)) * (y2 + (-y3)) := by
    simp only [w415D3]; ring
  rw [e]
  have h1 : (46002 / 10000 : ℝ) < y1 + (-y3) := by linarith [y1_gt, a3_gt]
  have h2 : (19421 / 10000 : ℝ) < y2 + (-y3) := by linarith [y2_gt, a3_gt]
  have hmul := w415_mul_lt h1 h2 (by norm_num) (by norm_num)
  have e2 : (46002 / 10000 : ℝ) * (19421 / 10000) = 893404842 / 100000000 := by norm_num
  linarith
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma D3_lt : w415D3 < (893535692 / 100000000 : ℝ) := by
  have e : w415D3 = (y1 + (-y3)) * (y2 + (-y3)) := by
    simp only [w415D3]; ring
  rw [e]
  have h1 : y1 + (-y3) < (46004 / 10000 : ℝ) := by linarith [y1_lt, a3_lt]
  have h2 : y2 + (-y3) < (19423 / 10000 : ℝ) := by linarith [y2_lt, a3_lt]
  have hmul := w415_mul_lt h1 h2 (by linarith [y1_gt, a3_gt]) (by linarith [y2_gt, a3_gt])
  have e2 : (46004 / 10000 : ℝ) * (19423 / 10000) = 893535692 / 100000000 := by norm_num
  linarith

/-! ### §4b  pair-sum / pair-product enclosures (shared by both classes) -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma s23_gt : (10860 / 10000 : ℝ) < -(y2 + y3) := by linarith [y2_lt, y3_lt]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private lemma s23_lt : -(y2 + y3) < (10862 / 10000 : ℝ) := by linarith [y2_gt, y3_gt]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private lemma p23_gt : (64803480 / 100000000 : ℝ) < y2 * (-y3) := by
  have := w415_mul_lt y2_gt a3_gt (by norm_num) (by norm_num)
  have e : (4280 / 10000 : ℝ) * (15141 / 10000) = 64803480 / 100000000 := by norm_num
  linarith
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private lemma p23_lt : y2 * (-y3) < (64822902 / 100000000 : ℝ) := by
  have := w415_mul_lt y2_lt a3_lt (by linarith [y2_gt]) (by linarith [a3_gt])
  have e : (4281 / 10000 : ℝ) * (15142 / 10000) = 64822902 / 100000000 := by norm_num
  linarith
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma s13_gt : (15719 / 10000 : ℝ) < y1 + y3 := by linarith [y1_gt, y3_gt]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private lemma s13_lt : y1 + y3 < (15721 / 10000 : ℝ) := by linarith [y1_lt, y3_lt]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private lemma p13_gt : (467266401 / 100000000 : ℝ) < y1 * (-y3) := by
  have := w415_mul_lt y1_gt a3_gt (by norm_num) (by norm_num)
  have e : (30861 / 10000 : ℝ) * (15141 / 10000) = 467266401 / 100000000 := by norm_num
  linarith
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private lemma p13_lt : y1 * (-y3) < (467312404 / 100000000 : ℝ) := by
  have := w415_mul_lt y1_lt a3_lt (by linarith [y1_gt]) (by linarith [a3_gt])
  have e : (30862 / 10000 : ℝ) * (15142 / 10000) = 467312404 / 100000000 := by norm_num
  linarith
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma s12_gt : (35141 / 10000 : ℝ) < y1 + y2 := by linarith [y1_gt, y2_gt]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private lemma s12_lt : y1 + y2 < (35143 / 10000 : ℝ) := by linarith [y1_lt, y2_lt]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private lemma p12_gt : (132085080 / 100000000 : ℝ) < y1 * y2 := by
  have := w415_mul_lt y1_gt y2_gt (by norm_num) (by norm_num)
  have e : (30861 / 10000 : ℝ) * (4280 / 10000) = 132085080 / 100000000 := by norm_num
  linarith
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private lemma p12_lt : y1 * y2 < (132120222 / 100000000 : ℝ) := by
  have := w415_mul_lt y1_lt y2_lt (by linarith [y1_gt]) (by linarith [y2_gt])
  have e : (30862 / 10000 : ℝ) * (4281 / 10000) = 132120222 / 100000000 := by norm_num
  linarith

/-! ### §4c  ODD-class numerator enclosures (seeds 1340, 4472, 13952) -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma oddN1_gt : (17939 : ℝ) < 13952 - (y2 + y3) * 4472 + y2 * y3 * 1340 := by
  have e : (13952 : ℝ) - (y2 + y3) * 4472 + y2 * y3 * 1340 =
      13952 + 4472 * (-(y2 + y3)) - 1340 * (y2 * (-y3)) := by ring
  rw [e]
  have hA : (48565920 / 10000 : ℝ) < 4472 * (-(y2 + y3)) := by
    have := mul_lt_mul_of_pos_left s23_gt (by norm_num : (0 : ℝ) < 4472)
    have e2 : (4472 : ℝ) * (10860 / 10000) = 48565920 / 10000 := by norm_num
    linarith
  have hB : (1340 : ℝ) * (y2 * (-y3)) < 86862688680 / 100000000 := by
    have := mul_lt_mul_of_pos_left p23_lt (by norm_num : (0 : ℝ) < 1340)
    have e2 : (1340 : ℝ) * (64822902 / 100000000) = 86862688680 / 100000000 := by norm_num
    linarith
  have hnum : (17939 : ℝ) < 13952 + 48565920 / 10000 - 86862688680 / 100000000 := by norm_num
  linarith
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma oddN1_lt : 13952 - (y2 + y3) * 4472 + y2 * y3 * 1340 < (17942 : ℝ) := by
  have e : (13952 : ℝ) - (y2 + y3) * 4472 + y2 * y3 * 1340 =
      13952 + 4472 * (-(y2 + y3)) - 1340 * (y2 * (-y3)) := by ring
  rw [e]
  have hA : 4472 * (-(y2 + y3)) < 4472 * (10862 / 10000) :=
    mul_lt_mul_of_pos_left s23_lt (by norm_num)
  have eA : (4472 : ℝ) * (10862 / 10000) = 48574864 / 10000 := by norm_num
  have hB : (1340 : ℝ) * (64803480 / 100000000) < 1340 * (y2 * (-y3)) :=
    mul_lt_mul_of_pos_left p23_gt (by norm_num)
  have eB : (1340 : ℝ) * (64803480 / 100000000) = 86836663200 / 100000000 := by norm_num
  have hnum : (13952 : ℝ) + 48574864 / 10000 - 86836663200 / 100000000 < 17942 := by norm_num
  linarith
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma oddN2_gt : (65958 / 100 : ℝ) < 13952 - (y1 + y3) * 4472 + y1 * y3 * 1340 := by
  have e : (13952 : ℝ) - (y1 + y3) * 4472 + y1 * y3 * 1340 =
      13952 - 4472 * (y1 + y3) - 1340 * (y1 * (-y3)) := by ring
  rw [e]
  have hA : 4472 * (y1 + y3) < 4472 * (15721 / 10000) :=
    mul_lt_mul_of_pos_left s13_lt (by norm_num)
  have eA : (4472 : ℝ) * (15721 / 10000) = 70304312 / 10000 := by norm_num
  have hB : (1340 : ℝ) * (y1 * (-y3)) < 626198621360 / 100000000 := by
    have := mul_lt_mul_of_pos_left p13_lt (by norm_num : (0 : ℝ) < 1340)
    have e2 : (1340 : ℝ) * (467312404 / 100000000) = 626198621360 / 100000000 := by norm_num
    linarith
  have hnum : (65958 / 100 : ℝ) < 13952 - 70304312 / 10000 - 626198621360 / 100000000 := by norm_num
  linarith
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma oddN2_lt : 13952 - (y1 + y3) * 4472 + y1 * y3 * 1340 < (6611 / 10 : ℝ) := by
  have e : (13952 : ℝ) - (y1 + y3) * 4472 + y1 * y3 * 1340 =
      13952 - 4472 * (y1 + y3) - 1340 * (y1 * (-y3)) := by ring
  rw [e]
  have hA : 4472 * (15719 / 10000) < 4472 * (y1 + y3) :=
    mul_lt_mul_of_pos_left s13_gt (by norm_num)
  have eA : (4472 : ℝ) * (15719 / 10000) = 70295368 / 10000 := by norm_num
  have hB : (626136977340 / 100000000 : ℝ) < 1340 * (y1 * (-y3)) := by
    have := mul_lt_mul_of_pos_left p13_gt (by norm_num : (0 : ℝ) < 1340)
    have e2 : (1340 : ℝ) * (467266401 / 100000000) = 626136977340 / 100000000 := by norm_num
    linarith
  have hnum : (13952 : ℝ) - 70295368 / 10000 - 626136977340 / 100000000 < 6611 / 10 := by norm_num
  linarith
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma oddN3_gt : (599 / 100 : ℝ) < 13952 - (y1 + y2) * 4472 + y1 * y2 * 1340 := by
  have e : (13952 : ℝ) - (y1 + y2) * 4472 + y1 * y2 * 1340 =
      13952 - 4472 * (y1 + y2) + 1340 * (y1 * y2) := by ring
  rw [e]
  have hA : 4472 * (y1 + y2) < 4472 * (35143 / 10000) :=
    mul_lt_mul_of_pos_left s12_lt (by norm_num)
  have eA : (4472 : ℝ) * (35143 / 10000) = 157159496 / 10000 := by norm_num
  have hB : (176994007200 / 100000000 : ℝ) < 1340 * (y1 * y2) := by
    have := mul_lt_mul_of_pos_left p12_gt (by norm_num : (0 : ℝ) < 1340)
    have e2 : (1340 : ℝ) * (132085080 / 100000000) = 176994007200 / 100000000 := by norm_num
    linarith
  have hnum : (599 / 100 : ℝ) < 13952 - 157159496 / 10000 + 176994007200 / 100000000 := by norm_num
  linarith
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma oddN3_lt : 13952 - (y1 + y2) * 4472 + y1 * y2 * 1340 < (736 / 100 : ℝ) := by
  have e : (13952 : ℝ) - (y1 + y2) * 4472 + y1 * y2 * 1340 =
      13952 - 4472 * (y1 + y2) + 1340 * (y1 * y2) := by ring
  rw [e]
  have hA : 4472 * (35141 / 10000) < 4472 * (y1 + y2) :=
    mul_lt_mul_of_pos_left s12_gt (by norm_num)
  have eA : (4472 : ℝ) * (35141 / 10000) = 157150552 / 10000 := by norm_num
  have hB : (1340 : ℝ) * (y1 * y2) < 177041097480 / 100000000 := by
    have := mul_lt_mul_of_pos_left p12_lt (by norm_num : (0 : ℝ) < 1340)
    have e2 : (1340 : ℝ) * (132120222 / 100000000) = 177041097480 / 100000000 := by norm_num
    linarith
  have hnum : (13952 : ℝ) - 157150552 / 10000 + 177041097480 / 100000000 < 736 / 100 := by norm_num
  linarith

/-! ### §4d  EVEN-class numerator enclosures (seeds 628, 1876, 5728) -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma evenN1_gt : (7358 : ℝ) < 5728 - (y2 + y3) * 1876 + y2 * y3 * 628 := by
  have e : (5728 : ℝ) - (y2 + y3) * 1876 + y2 * y3 * 628 =
      5728 + 1876 * (-(y2 + y3)) - 628 * (y2 * (-y3)) := by ring
  rw [e]
  have hA : (20373360 / 10000 : ℝ) < 1876 * (-(y2 + y3)) := by
    have := mul_lt_mul_of_pos_left s23_gt (by norm_num : (0 : ℝ) < 1876)
    have e2 : (1876 : ℝ) * (10860 / 10000) = 20373360 / 10000 := by norm_num
    linarith
  have hB : (628 : ℝ) * (y2 * (-y3)) < 40708782456 / 100000000 := by
    have := mul_lt_mul_of_pos_left p23_lt (by norm_num : (0 : ℝ) < 628)
    have e2 : (628 : ℝ) * (64822902 / 100000000) = 40708782456 / 100000000 := by norm_num
    linarith
  have hnum : (7358 : ℝ) < 5728 + 20373360 / 10000 - 40708782456 / 100000000 := by norm_num
  linarith
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma evenN1_lt : 5728 - (y2 + y3) * 1876 + y2 * y3 * 628 < (7359 : ℝ) := by
  have e : (5728 : ℝ) - (y2 + y3) * 1876 + y2 * y3 * 628 =
      5728 + 1876 * (-(y2 + y3)) - 628 * (y2 * (-y3)) := by ring
  rw [e]
  have hA : 1876 * (-(y2 + y3)) < 1876 * (10862 / 10000) :=
    mul_lt_mul_of_pos_left s23_lt (by norm_num)
  have eA : (1876 : ℝ) * (10862 / 10000) = 20377112 / 10000 := by norm_num
  have hB : (40696585440 / 100000000 : ℝ) < 628 * (y2 * (-y3)) := by
    have := mul_lt_mul_of_pos_left p23_gt (by norm_num : (0 : ℝ) < 628)
    have e2 : (628 : ℝ) * (64803480 / 100000000) = 40696585440 / 100000000 := by norm_num
    linarith
  have hnum : (5728 : ℝ) + 20377112 / 10000 - 40696585440 / 100000000 < 7359 := by norm_num
  linarith
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma evenN2_gt : (-156 : ℝ) < 5728 - (y1 + y3) * 1876 + y1 * y3 * 628 := by
  have e : (5728 : ℝ) - (y1 + y3) * 1876 + y1 * y3 * 628 =
      5728 - 1876 * (y1 + y3) - 628 * (y1 * (-y3)) := by ring
  rw [e]
  have hA : 1876 * (y1 + y3) < 1876 * (15721 / 10000) :=
    mul_lt_mul_of_pos_left s13_lt (by norm_num)
  have eA : (1876 : ℝ) * (15721 / 10000) = 29492596 / 10000 := by norm_num
  have hB : (628 : ℝ) * (y1 * (-y3)) < 293472189712 / 100000000 := by
    have := mul_lt_mul_of_pos_left p13_lt (by norm_num : (0 : ℝ) < 628)
    have e2 : (628 : ℝ) * (467312404 / 100000000) = 293472189712 / 100000000 := by norm_num
    linarith
  have hnum : (-156 : ℝ) < 5728 - 29492596 / 10000 - 293472189712 / 100000000 := by norm_num
  linarith
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma evenN2_lt : 5728 - (y1 + y3) * 1876 + y1 * y3 * 628 < (-155 : ℝ) := by
  have e : (5728 : ℝ) - (y1 + y3) * 1876 + y1 * y3 * 628 =
      5728 - 1876 * (y1 + y3) - 628 * (y1 * (-y3)) := by ring
  rw [e]
  have hA : 1876 * (15719 / 10000) < 1876 * (y1 + y3) :=
    mul_lt_mul_of_pos_left s13_gt (by norm_num)
  have eA : (1876 : ℝ) * (15719 / 10000) = 29488844 / 10000 := by norm_num
  have hB : (293443299828 / 100000000 : ℝ) < 628 * (y1 * (-y3)) := by
    have := mul_lt_mul_of_pos_left p13_gt (by norm_num : (0 : ℝ) < 628)
    have e2 : (628 : ℝ) * (467266401 / 100000000) = 293443299828 / 100000000 := by norm_num
    linarith
  have hnum : (5728 : ℝ) - 29488844 / 10000 - 293443299828 / 100000000 < -155 := by norm_num
  linarith
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma evenN3_gt : (-36 : ℝ) < 5728 - (y1 + y2) * 1876 + y1 * y2 * 628 := by
  have e : (5728 : ℝ) - (y1 + y2) * 1876 + y1 * y2 * 628 =
      5728 - 1876 * (y1 + y2) + 628 * (y1 * y2) := by ring
  rw [e]
  have hA : 1876 * (y1 + y2) < 1876 * (35143 / 10000) :=
    mul_lt_mul_of_pos_left s12_lt (by norm_num)
  have eA : (1876 : ℝ) * (35143 / 10000) = 65928268 / 10000 := by norm_num
  have hB : (82949430240 / 100000000 : ℝ) < 628 * (y1 * y2) := by
    have := mul_lt_mul_of_pos_left p12_gt (by norm_num : (0 : ℝ) < 628)
    have e2 : (628 : ℝ) * (132085080 / 100000000) = 82949430240 / 100000000 := by norm_num
    linarith
  have hnum : (-36 : ℝ) < 5728 - 65928268 / 10000 + 82949430240 / 100000000 := by norm_num
  linarith
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma evenN3_lt : 5728 - (y1 + y2) * 1876 + y1 * y2 * 628 < (-34 : ℝ) := by
  have e : (5728 : ℝ) - (y1 + y2) * 1876 + y1 * y2 * 628 =
      5728 - 1876 * (y1 + y2) + 628 * (y1 * y2) := by ring
  rw [e]
  have hA : 1876 * (35141 / 10000) < 1876 * (y1 + y2) :=
    mul_lt_mul_of_pos_left s12_gt (by norm_num)
  have eA : (1876 : ℝ) * (35141 / 10000) = 65924516 / 10000 := by norm_num
  have hB : (628 : ℝ) * (y1 * y2) < 82971499416 / 100000000 := by
    have := mul_lt_mul_of_pos_left p12_lt (by norm_num : (0 : ℝ) < 628)
    have e2 : (628 : ℝ) * (132120222 / 100000000) = 82971499416 / 100000000 := by norm_num
    linarith
  have hnum : (5728 : ℝ) - 65924516 / 10000 + 82971499416 / 100000000 < -34 := by norm_num
  linarith

/-! ### §4e  EVEN-class coefficient enclosures (ce1, ce2, ce3) -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma ce1_gt : (601 : ℝ) < w415c1 628 1876 5728 := by
  simp only [w415c1]
  rw [lt_div_iff₀ w415D1_pos]
  have h1 : (601 : ℝ) * (1222878328 / 100000000) < 7358 := by norm_num
  have h2 : (601 : ℝ) * w415D1 < 601 * (1222878328 / 100000000) :=
    mul_lt_mul_of_pos_left D1_lt (by norm_num)
  linarith [evenN1_gt]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma ce1_lt : w415c1 628 1876 5728 < (602 : ℝ) := by
  simp only [w415c1]
  rw [div_lt_iff₀ w415D1_pos]
  have h1 : (7359 : ℝ) < 602 * (122273316 / 10000000) := by norm_num
  have h2 : (602 : ℝ) * (122273316 / 10000000) < 602 * w415D1 :=
    mul_lt_mul_of_pos_left D1_gt (by norm_num)
  linarith [evenN1_lt]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma ce2_pos : (0 : ℝ) < w415c2 628 1876 5728 := by
  simp only [w415c2]
  have hN : (5728 : ℝ) - (y1 + y3) * 1876 + y1 * y3 * 628 < 0 := by linarith [evenN2_lt]
  exact div_pos_of_neg_of_neg hN w415D2_neg
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma ce2_lt : w415c2 628 1876 5728 < (31 : ℝ) := by
  simp only [w415c2]
  rw [div_lt_iff_of_neg w415D2_neg]
  have hD2 : w415D2 < -(516210180 / 100000000) := by rw [w415D2_eq]; linarith [P_gt]
  have h1 : (31 : ℝ) * (-(516210180 / 100000000)) < -156 := by norm_num
  have h2 : (31 : ℝ) * w415D2 < 31 * (-(516210180 / 100000000)) :=
    mul_lt_mul_of_pos_left hD2 (by norm_num)
  linarith [evenN2_gt]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma ce3_neg : w415c3 628 1876 5728 < 0 := by
  simp only [w415c3]
  have hN : (5728 : ℝ) - (y1 + y2) * 1876 + y1 * y2 * 628 < 0 := by linarith [evenN3_lt]
  exact div_neg_of_neg_of_pos hN w415D3_pos
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma ce3_lt : (-5 : ℝ) < w415c3 628 1876 5728 := by
  simp only [w415c3]
  rw [lt_div_iff₀ w415D3_pos]
  have h1 : (-5 : ℝ) * (893404842 / 100000000) < -36 := by norm_num
  have h2 : (-5 : ℝ) * w415D3 < (-5 : ℝ) * (893404842 / 100000000) :=
    mul_lt_mul_of_neg_left D3_gt (by norm_num)
  linarith [evenN3_gt]

/-! ### §4f  ODD-class coefficient enclosures (do1, do2, do3) -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma do1_gt : (1466 : ℝ) < w415c1 1340 4472 13952 := by
  simp only [w415c1]
  rw [lt_div_iff₀ w415D1_pos]
  have h1 : (1466 : ℝ) * (1222878328 / 100000000) < 17939 := by norm_num
  have h2 : (1466 : ℝ) * w415D1 < 1466 * (1222878328 / 100000000) :=
    mul_lt_mul_of_pos_left D1_lt (by norm_num)
  linarith [oddN1_gt]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma do1_lt : w415c1 1340 4472 13952 < (1468 : ℝ) := by
  simp only [w415c1]
  rw [div_lt_iff₀ w415D1_pos]
  have h1 : (17942 : ℝ) < 1468 * (122273316 / 10000000) := by norm_num
  have h2 : (1468 : ℝ) * (122273316 / 10000000) < 1468 * w415D1 :=
    mul_lt_mul_of_pos_left D1_gt (by norm_num)
  linarith [oddN1_lt]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma do2_neg : w415c2 1340 4472 13952 < 0 := by
  simp only [w415c2]
  have hN : (0 : ℝ) < 13952 - (y1 + y3) * 4472 + y1 * y3 * 1340 := by linarith [oddN2_gt]
  exact div_neg_of_pos_of_neg hN w415D2_neg
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma do2_lt : (-129 : ℝ) < w415c2 1340 4472 13952 := by
  simp only [w415c2]
  rw [lt_div_iff_of_neg w415D2_neg]
  have hrel : (-129 : ℝ) * w415D2 = 129 * w415P := by rw [w415D2_eq]; ring
  have hgoal : (13952 - (y1 + y3) * 4472 + y1 * y3 * 1340) < (-129 : ℝ) * w415D2 := by
    rw [hrel]
    have h1 : (6611 / 10 : ℝ) < 129 * (516210180 / 100000000) := by norm_num
    have h2 : (129 : ℝ) * (516210180 / 100000000) < 129 * w415P :=
      mul_lt_mul_of_pos_left P_gt (by norm_num)
    linarith [oddN2_lt]
  exact hgoal
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma do3_pos : (0 : ℝ) < w415c3 1340 4472 13952 := by
  simp only [w415c3]
  have hN : (0 : ℝ) < 13952 - (y1 + y2) * 4472 + y1 * y2 * 1340 := by linarith [oddN3_gt]
  exact div_pos hN w415D3_pos
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma do3_lt : w415c3 1340 4472 13952 < 1 := by
  simp only [w415c3]
  rw [div_lt_iff₀ w415D3_pos, one_mul]
  have h1 : (736 / 100 : ℝ) < 893404842 / 100000000 := by norm_num
  linarith [oddN3_lt, D3_gt]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

-- ============================================================================
-- §5  The growth sandwich:  (2/3) * y1^(m/2) < bSeq m < y1^(m/2)  for m ≥ 18.
--      Closed-form route: even tail normalised by y1^(k+6), odd tail by
--      y1^(k+6.5) = y1^k * (y1^6 * sqrt y1).  Error budget from the sub-unit
--      roots y2, y3 via geometric decay (k ≥ 3).
-- ============================================================================

/-- Even-class Cramer coefficients for seeds (628, 1876, 5728). -/
private noncomputable def ce1 : ℝ := w415c1 628 1876 5728
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private noncomputable def ce2 : ℝ := w415c2 628 1876 5728
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private noncomputable def ce3 : ℝ := w415c3 628 1876 5728
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- Odd-class Cramer coefficients for seeds (1340, 4472, 13952). -/
private noncomputable def do1 : ℝ := w415c1 1340 4472 13952
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private noncomputable def do2 : ℝ := w415c2 1340 4472 13952
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private noncomputable def do3 : ℝ := w415c3 1340 4472 13952
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

-- restatements of the §4e/§4f enclosures in terms of the abbreviations
lemma ce1_gt' : (601 : ℝ) < ce1 := ce1_gt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma ce1_lt' : ce1 < (602 : ℝ) := ce1_lt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma ce2_pos' : (0 : ℝ) < ce2 := ce2_pos
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma ce2_lt' : ce2 < (31 : ℝ) := ce2_lt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma ce3_neg' : ce3 < 0 := ce3_neg
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma ce3_lt' : (-5 : ℝ) < ce3 := ce3_lt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma do1_gt' : (1466 : ℝ) < do1 := do1_gt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma do1_lt' : do1 < (1468 : ℝ) := do1_lt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma do2_neg' : do2 < 0 := do2_neg
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma do2_lt' : (-129 : ℝ) < do2 := do2_lt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma do3_pos' : (0 : ℝ) < do3 := do3_pos
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
lemma do3_lt' : do3 < 1 := do3_lt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- Closed forms in terms of the abbreviations. -/
private lemma eSeq_repr' (t : ℕ) :
    ce1 * y1 ^ t + ce2 * y2 ^ t + ce3 * y3 ^ t = eSeq t := eSeq_repr t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private lemma oSeq_repr' (t : ℕ) :
    do1 * y1 ^ t + do2 * y2 ^ t + do3 * y3 ^ t = oSeq t := oSeq_repr t

/-! ### §5a  root-ratio and magnitude bounds -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma y2_lt_ratio : y2 < (7 / 50 : ℝ) * y1 := by
  have h3 : (4281 / 10000 : ℝ) < (7 / 50) * (30861 / 10000) := by norm_num
  have h2 : (7 / 50 : ℝ) * (30861 / 10000) < (7 / 50) * y1 :=
    mul_lt_mul_of_pos_left y1_gt (by norm_num)
  linarith [y2_lt]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma a3_lt_half : -y3 < (1 / 2 : ℝ) * y1 := by
  have h1 : -y3 < 15142 / 10000 := by linarith [y3_gt]
  have h3 : (15142 / 10000 : ℝ) < (1 / 2) * (30861 / 10000) := by norm_num
  have h2 : (1 / 2 : ℝ) * (30861 / 10000) < (1 / 2) * y1 :=
    mul_lt_mul_of_pos_left y1_gt (by norm_num)
  linarith
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma sqrt_y1_gt : (7 / 4 : ℝ) < Real.sqrt y1 :=
  Real.lt_sqrt_of_sq_lt (by
    have h : (7 / 4 : ℝ) ^ 2 < (30861 / 10000 : ℝ) := by norm_num
    linarith [y1_gt])
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma sqrt_y1_lt : Real.sqrt y1 < (44 / 25 : ℝ) :=
  (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 44 / 25)).mpr (by
    have h : (30862 / 10000 : ℝ) < (44 / 25 : ℝ) ^ 2 := by norm_num
    linarith [y1_lt])
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma y1_six_gt : (840 : ℝ) < y1 ^ 6 := by
  have h1 : (840 : ℝ) < (30861 / 10000 : ℝ) ^ 6 := by norm_num
  have h2 : (30861 / 10000 : ℝ) ^ 6 < y1 ^ 6 :=
    pow_lt_pow_left₀ y1_gt (by norm_num) (by norm_num)
  linarith
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma y1_six_lt : y1 ^ 6 < (900 : ℝ) := by
  have h1 : y1 ^ 6 < (30862 / 10000 : ℝ) ^ 6 :=
    pow_lt_pow_left₀ y1_lt (by linarith [y1_gt]) (by norm_num)
  have h2 : (30862 / 10000 : ℝ) ^ 6 < (900 : ℝ) := by norm_num
  linarith
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- The odd normalisation factor `y1^6.5 = y1^6 * sqrt y1`, lower bound. -/
private lemma w415Y65_gt : (2937 / 2 : ℝ) < y1 ^ 6 * Real.sqrt y1 := by
  have h1 : (2937 / 2 : ℝ) < (840 : ℝ) * (7 / 4) := by norm_num
  have h2 : (840 : ℝ) * (7 / 4) < y1 ^ 6 * (7 / 4) :=
    mul_lt_mul_of_pos_right y1_six_gt (by norm_num)
  have h3 : y1 ^ 6 * (7 / 4) < y1 ^ 6 * Real.sqrt y1 :=
    mul_lt_mul_of_pos_left sqrt_y1_gt (by linarith [y1_six_gt])
  linarith
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- The odd normalisation factor `y1^6.5 = y1^6 * sqrt y1`, upper bound. -/
private lemma w415Y65_lt : y1 ^ 6 * Real.sqrt y1 < (8793 / 4 : ℝ) := by
  have h1 : y1 ^ 6 * Real.sqrt y1 < (900 : ℝ) * Real.sqrt y1 :=
    mul_lt_mul_of_pos_right y1_six_lt (by linarith [sqrt_y1_gt])
  have h2 : (900 : ℝ) * Real.sqrt y1 < (900 : ℝ) * (44 / 25) :=
    mul_lt_mul_of_pos_left sqrt_y1_lt (by norm_num)
  have h3 : (900 : ℝ) * (44 / 25) < (8793 / 4 : ℝ) := by norm_num
  linarith

/-! ### §5b  geometric error budgets for the sub-unit roots (k ≥ 3) -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma err_even (k : ℕ) (hk : 3 ≤ k) :
    |ce2 * y2 ^ k + ce3 * y3 ^ k| < (18 / 25 : ℝ) * y1 ^ k := by
  have hk0 : k ≠ 0 := by omega
  have hy2 : y2 ^ k < (7 / 50 : ℝ) ^ k * y1 ^ k := by
    have h := pow_lt_pow_left₀ y2_lt_ratio (le_of_lt y2_pos) hk0
    rwa [mul_pow] at h
  have hy3 : (-y3) ^ k < (1 / 2 : ℝ) ^ k * y1 ^ k := by
    have h := pow_lt_pow_left₀ a3_lt_half (by linarith [y3_neg]) hk0
    rwa [mul_pow] at h
  have h75 : (7 / 50 : ℝ) ^ k ≤ (7 / 50 : ℝ) ^ 3 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h12 : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ 3 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hce2 : |ce2| < 31 := by rw [abs_of_pos ce2_pos']; linarith [ce2_lt']
  have hce3 : |ce3| < 5 := by rw [abs_of_neg ce3_neg']; linarith [ce3_lt']
  have hy2k : (0 : ℝ) < y2 ^ k := pow_pos y2_pos k
  have hy3k : (0 : ℝ) < (-y3) ^ k := pow_pos (by linarith [y3_neg]) k
  have hy1k : (0 : ℝ) < y1 ^ k := pow_pos y1_pos k
  have hterm1 : |ce2| * y2 ^ k < 31 * ((7 / 50 : ℝ) ^ k * y1 ^ k) :=
    calc |ce2| * y2 ^ k < 31 * y2 ^ k := mul_lt_mul_of_pos_right hce2 hy2k
      _ < 31 * ((7 / 50 : ℝ) ^ k * y1 ^ k) := mul_lt_mul_of_pos_left hy2 (by norm_num)
  have hterm2 : |ce3| * (-y3) ^ k < 5 * ((1 / 2 : ℝ) ^ k * y1 ^ k) :=
    calc |ce3| * (-y3) ^ k < 5 * (-y3) ^ k := mul_lt_mul_of_pos_right hce3 hy3k
      _ < 5 * ((1 / 2 : ℝ) ^ k * y1 ^ k) := mul_lt_mul_of_pos_left hy3 (by norm_num)
  have hsum : 31 * (7 / 50 : ℝ) ^ k + 5 * (1 / 2 : ℝ) ^ k ≤
      31 * (7 / 50 : ℝ) ^ 3 + 5 * (1 / 2 : ℝ) ^ 3 :=
    add_le_add (mul_le_mul_of_nonneg_left h75 (by norm_num))
      (mul_le_mul_of_nonneg_left h12 (by norm_num))
  have hb : (31 * (7 / 50 : ℝ) ^ 3 + 5 * (1 / 2 : ℝ) ^ 3) < (18 / 25 : ℝ) := by
    norm_num
  calc |ce2 * y2 ^ k + ce3 * y3 ^ k|
      ≤ |ce2 * y2 ^ k| + |ce3 * y3 ^ k| := abs_add_le _ _
    _ = |ce2| * |y2 ^ k| + |ce3| * |y3 ^ k| := by rw [abs_mul, abs_mul]
    _ = |ce2| * y2 ^ k + |ce3| * (-y3) ^ k := by
        rw [abs_of_pos hy2k, abs_pow, abs_of_neg y3_neg]
    _ < 31 * ((7 / 50 : ℝ) ^ k * y1 ^ k) + 5 * ((1 / 2 : ℝ) ^ k * y1 ^ k) :=
        add_lt_add hterm1 hterm2
    _ = (31 * (7 / 50 : ℝ) ^ k + 5 * (1 / 2 : ℝ) ^ k) * y1 ^ k := by ring
    _ ≤ (31 * (7 / 50 : ℝ) ^ 3 + 5 * (1 / 2 : ℝ) ^ 3) * y1 ^ k :=
        mul_le_mul_of_nonneg_right hsum (le_of_lt hy1k)
    _ < (18 / 25 : ℝ) * y1 ^ k := mul_lt_mul_of_pos_right hb hy1k
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma err_odd (k : ℕ) (hk : 3 ≤ k) :
    |do2 * y2 ^ k + do3 * y3 ^ k| < (1 / 2 : ℝ) * y1 ^ k := by
  have hk0 : k ≠ 0 := by omega
  have hy2 : y2 ^ k < (7 / 50 : ℝ) ^ k * y1 ^ k := by
    have h := pow_lt_pow_left₀ y2_lt_ratio (le_of_lt y2_pos) hk0
    rwa [mul_pow] at h
  have hy3 : (-y3) ^ k < (1 / 2 : ℝ) ^ k * y1 ^ k := by
    have h := pow_lt_pow_left₀ a3_lt_half (by linarith [y3_neg]) hk0
    rwa [mul_pow] at h
  have h75 : (7 / 50 : ℝ) ^ k ≤ (7 / 50 : ℝ) ^ 3 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h12 : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ 3 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hdo2 : |do2| < 129 := by rw [abs_of_neg do2_neg']; linarith [do2_lt']
  have hdo3 : |do3| < 1 := by rw [abs_of_pos do3_pos']; linarith [do3_lt']
  have hy2k : (0 : ℝ) < y2 ^ k := pow_pos y2_pos k
  have hy3k : (0 : ℝ) < (-y3) ^ k := pow_pos (by linarith [y3_neg]) k
  have hy1k : (0 : ℝ) < y1 ^ k := pow_pos y1_pos k
  have hterm1 : |do2| * y2 ^ k < 129 * ((7 / 50 : ℝ) ^ k * y1 ^ k) :=
    calc |do2| * y2 ^ k < 129 * y2 ^ k := mul_lt_mul_of_pos_right hdo2 hy2k
      _ < 129 * ((7 / 50 : ℝ) ^ k * y1 ^ k) := mul_lt_mul_of_pos_left hy2 (by norm_num)
  have hterm2 : |do3| * (-y3) ^ k < 1 * ((1 / 2 : ℝ) ^ k * y1 ^ k) :=
    calc |do3| * (-y3) ^ k < 1 * (-y3) ^ k := mul_lt_mul_of_pos_right hdo3 hy3k
      _ < 1 * ((1 / 2 : ℝ) ^ k * y1 ^ k) := mul_lt_mul_of_pos_left hy3 (by norm_num)
  have hsum : 129 * (7 / 50 : ℝ) ^ k + 1 * (1 / 2 : ℝ) ^ k ≤
      129 * (7 / 50 : ℝ) ^ 3 + 1 * (1 / 2 : ℝ) ^ 3 :=
    add_le_add (mul_le_mul_of_nonneg_left h75 (by norm_num))
      (mul_le_mul_of_nonneg_left h12 (by norm_num))
  have hb : (129 * (7 / 50 : ℝ) ^ 3 + 1 * (1 / 2 : ℝ) ^ 3) < (1 / 2 : ℝ) := by
    norm_num
  calc |do2 * y2 ^ k + do3 * y3 ^ k|
      ≤ |do2 * y2 ^ k| + |do3 * y3 ^ k| := abs_add_le _ _
    _ = |do2| * |y2 ^ k| + |do3| * |y3 ^ k| := by rw [abs_mul, abs_mul]
    _ = |do2| * y2 ^ k + |do3| * (-y3) ^ k := by
        rw [abs_of_pos hy2k, abs_pow, abs_of_neg y3_neg]
    _ < 129 * ((7 / 50 : ℝ) ^ k * y1 ^ k) + 1 * ((1 / 2 : ℝ) ^ k * y1 ^ k) :=
        add_lt_add hterm1 hterm2
    _ = (129 * (7 / 50 : ℝ) ^ k + 1 * (1 / 2 : ℝ) ^ k) * y1 ^ k := by ring
    _ ≤ (129 * (7 / 50 : ℝ) ^ 3 + 1 * (1 / 2 : ℝ) ^ 3) * y1 ^ k :=
        mul_le_mul_of_nonneg_right hsum (le_of_lt hy1k)
    _ < (1 / 2 : ℝ) * y1 ^ k := mul_lt_mul_of_pos_right hb hy1k

/-! ### §5c  the even-tail sandwich (normalised by `y1^(k+6)`) -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma even_up (k : ℕ) (hk : 3 ≤ k) : eSeq k < y1 ^ (k + 6) := by
  have hrepr := eSeq_repr' k
  have hE := (abs_lt.mp (err_even k hk)).2
  have hpos : (0 : ℝ) < y1 ^ k := pow_pos y1_pos k
  have h1 : eSeq k < ce1 * y1 ^ k + (18 / 25) * y1 ^ k := by linarith
  have h2 : ce1 * y1 ^ k + (18 / 25) * y1 ^ k < y1 ^ (k + 6) := by
    have hce : ce1 + 18 / 25 < (840 : ℝ) := by linarith [ce1_lt']
    calc ce1 * y1 ^ k + (18 / 25) * y1 ^ k
        = (ce1 + 18 / 25) * y1 ^ k := by ring
      _ < (840 : ℝ) * y1 ^ k := mul_lt_mul_of_pos_right hce hpos
      _ < y1 ^ 6 * y1 ^ k := mul_lt_mul_of_pos_right y1_six_gt hpos
      _ = y1 ^ (k + 6) := by rw [pow_add]; ring
  linarith
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma even_lo (k : ℕ) (hk : 3 ≤ k) :
    (2 / 3 : ℝ) * y1 ^ (k + 6) < eSeq k := by
  have hrepr := eSeq_repr' k
  have hE := (abs_lt.mp (err_even k hk)).1
  have hpos : (0 : ℝ) < y1 ^ k := pow_pos y1_pos k
  have h1 : ce1 * y1 ^ k - (18 / 25) * y1 ^ k < eSeq k := by linarith
  have h2 : (2 / 3 : ℝ) * y1 ^ (k + 6) < ce1 * y1 ^ k - (18 / 25) * y1 ^ k := by
    have hstep1 : ((2 / 3 : ℝ) * y1 ^ 6) < ((2 / 3 : ℝ) * (900 : ℝ)) :=
      mul_lt_mul_of_pos_left y1_six_lt (by norm_num)
    have hstep2 : (600 : ℝ) < (601 : ℝ) - 18 / 25 := by norm_num
    have hstep3 : (601 : ℝ) - 18 / 25 < ce1 - 18 / 25 := by linarith [ce1_gt']
    calc (2 / 3 : ℝ) * y1 ^ (k + 6)
        = ((2 / 3 : ℝ) * y1 ^ 6) * y1 ^ k := by rw [pow_add]; ring
      _ < ((2 / 3 : ℝ) * (900 : ℝ)) * y1 ^ k :=
          mul_lt_mul_of_pos_right hstep1 hpos
      _ = (600 : ℝ) * y1 ^ k := by ring
      _ < ((601 : ℝ) - 18 / 25) * y1 ^ k :=
          mul_lt_mul_of_pos_right hstep2 hpos
      _ = (601 : ℝ) * y1 ^ k - (18 / 25) * y1 ^ k := by ring
      _ < ce1 * y1 ^ k - (18 / 25) * y1 ^ k := by
          have h601 : (601 : ℝ) * y1 ^ k < ce1 * y1 ^ k :=
            mul_lt_mul_of_pos_right ce1_gt' hpos
          linarith
  linarith

/-! ### §5d  the odd-tail sandwich (normalised by `y1^(k+6.5)`) -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma odd_up (k : ℕ) (hk : 3 ≤ k) :
    oSeq k < y1 ^ k * (y1 ^ 6 * Real.sqrt y1) := by
  have hrepr := oSeq_repr' k
  have hE := (abs_lt.mp (err_odd k hk)).2
  have hpos : (0 : ℝ) < y1 ^ k := pow_pos y1_pos k
  have h1 : oSeq k < do1 * y1 ^ k + (1 / 2) * y1 ^ k := by linarith
  have h2 : do1 * y1 ^ k + (1 / 2) * y1 ^ k < y1 ^ k * (y1 ^ 6 * Real.sqrt y1) := by
    have hdo : do1 + 1 / 2 < (2937 / 2 : ℝ) := by linarith [do1_lt']
    calc do1 * y1 ^ k + (1 / 2) * y1 ^ k
        = (do1 + 1 / 2) * y1 ^ k := by ring
      _ < (2937 / 2 : ℝ) * y1 ^ k := mul_lt_mul_of_pos_right hdo hpos
      _ < (y1 ^ 6 * Real.sqrt y1) * y1 ^ k :=
          mul_lt_mul_of_pos_right w415Y65_gt hpos
      _ = y1 ^ k * (y1 ^ 6 * Real.sqrt y1) := by ring
  linarith
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma odd_lo (k : ℕ) (hk : 3 ≤ k) :
    (2 / 3 : ℝ) * y1 ^ k * (y1 ^ 6 * Real.sqrt y1) < oSeq k := by
  have hrepr := oSeq_repr' k
  have hE := (abs_lt.mp (err_odd k hk)).1
  have hpos : (0 : ℝ) < y1 ^ k := pow_pos y1_pos k
  have hY : (2 / 3 : ℝ) * (y1 ^ 6 * Real.sqrt y1) < (2931 / 2 : ℝ) := by
    calc (2 / 3 : ℝ) * (y1 ^ 6 * Real.sqrt y1)
        < (2 / 3 : ℝ) * (8793 / 4 : ℝ) :=
          mul_lt_mul_of_pos_left w415Y65_lt (by norm_num)
      _ = (2931 / 2 : ℝ) := by norm_num
  have hdo : (2931 / 2 : ℝ) < do1 - 1 / 2 := by linarith [do1_gt']
  have hlast : (do1 - 1 / 2) * y1 ^ k < do1 * y1 ^ k + do2 * y2 ^ k + do3 * y3 ^ k := by
    have hexpand : (do1 - 1 / 2) * y1 ^ k = do1 * y1 ^ k - (1 / 2) * y1 ^ k := by ring
    rw [hexpand]
    linarith
  calc (2 / 3 : ℝ) * y1 ^ k * (y1 ^ 6 * Real.sqrt y1)
      = ((2 / 3 : ℝ) * (y1 ^ 6 * Real.sqrt y1)) * y1 ^ k := by ring
    _ < (2931 / 2 : ℝ) * y1 ^ k := mul_lt_mul_of_pos_right hY hpos
    _ < (do1 - 1 / 2) * y1 ^ k := mul_lt_mul_of_pos_right hdo hpos
    _ < do1 * y1 ^ k + do2 * y2 ^ k + do3 * y3 ^ k := hlast
    _ = oSeq k := oSeq_repr' k

/-! ### §5e  rpow reindexing: `y1^((m:ℝ)/2)` in tail coordinates -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma rpow_even (k : ℕ) :
    y1 ^ (((2 * k + 12 : ℕ) : ℝ) / 2) = y1 ^ (k + 6) := by
  have hcast : ((2 * k + 12 : ℕ) : ℝ) / 2 = ((k + 6 : ℕ) : ℝ) := by
    push_cast; ring
  rw [hcast, Real.rpow_natCast]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

private lemma rpow_odd (k : ℕ) :
    y1 ^ (((2 * k + 13 : ℕ) : ℝ) / 2) = y1 ^ k * (y1 ^ 6 * Real.sqrt y1) := by
  have hcast : ((2 * k + 13 : ℕ) : ℝ) / 2 = ((k + 6 : ℕ) : ℝ) + (1 / 2 : ℝ) := by
    push_cast; ring
  rw [hcast, Real.rpow_add y1_pos, Real.rpow_natCast, pow_add,
    (Real.sqrt_eq_rpow y1).symm]
  ring

/-! ### §5f  the final growth sandwich, matching worker-404's interface -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- Upper bound: `bSeq m < y1^(m/2)` for all `m ≥ 18`. -/
lemma growth_up : ∀ (m : ℕ), 18 ≤ m → (bSeq m : ℝ) < y1 ^ ((m : ℝ) / 2) := by
  intro m hm
  have h2 : m % 2 = 0 ∨ m % 2 = 1 := Nat.mod_two_eq_zero_or_one m
  rcases h2 with h2 | h2
  · obtain ⟨k, hk, hk3⟩ : ∃ k, m = 2 * k + 12 ∧ 3 ≤ k := by
      refine ⟨(m - 12) / 2, ?_, ?_⟩
      · have hdiv : 2 * ((m - 12) / 2) = m - 12 := by
          have hmod : (m - 12) % 2 = 0 := by omega
          omega
        omega
      · omega
    calc (bSeq m : ℝ) = (bSeq (2 * k + 12) : ℝ) := by rw [hk]
      _ = eSeq k := bSeq_even_cast k
      _ < y1 ^ (k + 6) := even_up k hk3
      _ = y1 ^ (((2 * k + 12 : ℕ) : ℝ) / 2) := (rpow_even k).symm
      _ = y1 ^ ((m : ℝ) / 2) := by rw [hk]
  · obtain ⟨k, hk, hk3⟩ : ∃ k, m = 2 * k + 13 ∧ 3 ≤ k := by
      refine ⟨(m - 13) / 2, ?_, ?_⟩
      · have hdiv : 2 * ((m - 13) / 2) = m - 13 := by
          have hmod : (m - 13) % 2 = 0 := by omega
          omega
        omega
      · omega
    calc (bSeq m : ℝ) = (bSeq (2 * k + 13) : ℝ) := by rw [hk]
      _ = oSeq k := bSeq_odd_cast k
      _ < y1 ^ k * (y1 ^ 6 * Real.sqrt y1) := odd_up k hk3
      _ = y1 ^ (((2 * k + 13 : ℕ) : ℝ) / 2) := (rpow_odd k).symm
      _ = y1 ^ ((m : ℝ) / 2) := by rw [hk]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- Lower bound: `y1^(m/2)/(3/2) < bSeq m` for all `m ≥ 18`. -/
lemma growth_lo : ∀ (m : ℕ), 18 ≤ m → y1 ^ ((m : ℝ) / 2) / (3 / 2) < (bSeq m : ℝ) := by
  intro m hm
  have h2 : m % 2 = 0 ∨ m % 2 = 1 := Nat.mod_two_eq_zero_or_one m
  rcases h2 with h2 | h2
  · obtain ⟨k, hk, hk3⟩ : ∃ k, m = 2 * k + 12 ∧ 3 ≤ k := by
      refine ⟨(m - 12) / 2, ?_, ?_⟩
      · have hdiv : 2 * ((m - 12) / 2) = m - 12 := by
          have hmod : (m - 12) % 2 = 0 := by omega
          omega
        omega
      · omega
    calc y1 ^ ((m : ℝ) / 2) / (3 / 2)
        = (2 / 3 : ℝ) * y1 ^ ((m : ℝ) / 2) := by ring
      _ = (2 / 3 : ℝ) * y1 ^ (((2 * k + 12 : ℕ) : ℝ) / 2) := by rw [hk]
      _ = (2 / 3 : ℝ) * y1 ^ (k + 6) := by rw [rpow_even k]
      _ < eSeq k := even_lo k hk3
      _ = (bSeq (2 * k + 12) : ℝ) := (bSeq_even_cast k).symm
      _ = (bSeq m : ℝ) := by rw [hk]
  · obtain ⟨k, hk, hk3⟩ : ∃ k, m = 2 * k + 13 ∧ 3 ≤ k := by
      refine ⟨(m - 13) / 2, ?_, ?_⟩
      · have hdiv : 2 * ((m - 13) / 2) = m - 13 := by
          have hmod : (m - 13) % 2 = 0 := by omega
          omega
        omega
      · omega
    calc y1 ^ ((m : ℝ) / 2) / (3 / 2)
        = (2 / 3 : ℝ) * y1 ^ ((m : ℝ) / 2) := by ring
      _ = (2 / 3 : ℝ) * y1 ^ (((2 * k + 13 : ℕ) : ℝ) / 2) := by rw [hk]
      _ = (2 / 3 : ℝ) * (y1 ^ k * (y1 ^ 6 * Real.sqrt y1)) := by rw [rpow_odd k]
      _ = (2 / 3 : ℝ) * y1 ^ k * (y1 ^ 6 * Real.sqrt y1) := by ring
      _ < oSeq k := odd_lo k hk3
      _ = (bSeq (2 * k + 13) : ℝ) := (bSeq_odd_cast k).symm
      _ = (bSeq m : ℝ) := by rw [hk]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- rpow→npow bridge for the dominant root: `(Real.sqrt y1) ^ m` is exactly the
worker-415 half-power `y1 ^ ((m : ℝ) / 2)`. -/
lemma sqrt_y1_rpow (m : ℕ) : (Real.sqrt y1) ^ m = y1 ^ ((m : ℝ) / 2) := by
  have hy1' : 0 ≤ y1 := le_of_lt y1_pos
  calc (Real.sqrt y1) ^ m
      = (Real.sqrt y1) ^ (m : ℝ) := (Real.rpow_natCast (Real.sqrt y1) m).symm
    _ = (y1 ^ ((1 : ℝ) / 2)) ^ (m : ℝ) := by rw [Real.sqrt_eq_rpow]
    _ = y1 ^ (((1 : ℝ) / 2) * (m : ℝ)) := (Real.rpow_mul hy1' _ _).symm
    _ = y1 ^ ((m : ℝ) / 2) := by congr 1; ring
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- Growth UPPER bound at the dominant root, in natural powers:
`(bSeq m : ℝ) ≤ (Real.sqrt y1) ^ m` for `m ≥ 18` (strict `<` from worker-415). -/
lemma hub_dominantRoot : ∀ m, 18 ≤ m → (bSeq m : ℝ) ≤ (Real.sqrt y1) ^ m := by
  intro m hm
  have h := growth_up m hm
  rw [← sqrt_y1_rpow] at h
  exact le_of_lt h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- Growth LOWER bound at the dominant root, in natural powers:
`(Real.sqrt y1) ^ m < (3/2) * (bSeq m : ℝ)` for `m ≥ 18` (worker-415's
`(2/3) * y1^(m/2) < bSeq m`, cleared of denominators). -/
lemma hlow_dominantRoot : ∀ m, 18 ≤ m → (Real.sqrt y1) ^ m < (3 / 2 : ℝ) * (bSeq m : ℝ) := by
  intro m hm
  have h := growth_lo m hm
  rw [← sqrt_y1_rpow] at h
  have h2 : (Real.sqrt y1) ^ m < (bSeq m : ℝ) * (3 / 2 : ℝ) :=
    (div_lt_iff₀ (by norm_num : (0 : ℝ) < 3 / 2)).mp h
  rwa [mul_comm] at h2
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- Worker-415's pinned largest root IS worker-467's dominant root (both are
the unique root of `y ^ 3 - 2 y ^ 2 - 4 y + 2` that is ≥ 1). -/
theorem y1_eq_dominantRoot : y1 = dominantRoot :=
  dominant_root_unique y1 dominantRoot (by simpa [f] using y1_root)
    dominantRoot_isRoot (by linarith [y1_gt]) (by linarith [dominantRoot_ge_77_25])
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- Growth upper bound at `Real.sqrt dominantRoot` (worker-467's growth bound). -/
lemma hub_dominantRoot' : ∀ m, 18 ≤ m → (bSeq m : ℝ) ≤ (Real.sqrt dominantRoot) ^ m := by
  intro m hm
  have h := hub_dominantRoot m hm
  rwa [y1_eq_dominantRoot] at h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- Growth lower bound at `Real.sqrt dominantRoot` (worker-467's growth bound). -/
lemma hlow_dominantRoot' : ∀ m, 18 ≤ m →
    (Real.sqrt dominantRoot) ^ m < (3 / 2 : ℝ) * (bSeq m : ℝ) := by
  intro m hm
  have h := hlow_dominantRoot m hm
  rwa [y1_eq_dominantRoot] at h

/-! ============================================================================
    Part R (worker 485, NEW).  THE RUNG-5 LAYER AND THE ROUTE-(a) CORE,
    copied verbatim from worker-475.lean (re-namespaced `Worker485`):
    `D_sum`, the rung-5 divisor-sum bound `D_sum_le_sub_of_rung5`
    (worker-461), the rung-5 union product bound
    `prod_union_growth_bSeq_of_rung5` (worker-461), and the minimal
    route-(a) CORE `CORE_route_a_of_rung5` (worker-475).  The shared
    building blocks (`bSeq`, `Dset`, `mem_Dset`, `PairSumLe`, `termDivisors`,
    `divIdx`, `seedProd_real`, `prod_Dset_le`, `prod_divIdx_eq`,
    `divIdx_subset`, `prod_termDivisors_le_union`, `prod_union_growth_lt_bSeq`,
    `hsq2_sqrt`, `hs_sqrt`, `hnum_of_sq`, `CORE_from`) are the copies in
    Parts 0-5 above; every statement is textually identical across the
    worker-448/475/476 lineages (verified by diff before copying).
============================================================================ -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

-- Part 11 (worker 468, NEW). The rung-5 layer, copied verbatim from
-- worker-461.lean (re-namespaced `Worker475`).  Worker-461 proved these
-- against textually identical copies of `bSeq`/`Dset`/`mem_Dset`/
-- `PairSumLe` (Parts 0/1 of this file), so every proof typechecks
-- unchanged; `D_sum` is included for the divisor-index-sum route.
/-- The section-3 divisor-index sum (verbatim). -/
private def D_sum (b : ℕ → ℕ) (n : ℕ) : ℕ := ∑ m ∈ Dset b n, m
/-! ## Part C. The rung-5 sum-bound layer (verbatim copies of worker-427
Part 3 / worker-419 Part 1) -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem rung5_alg_big (s : ℕ) (h : 18 ≤ s) : (s - 17) * (s + 1) ≤ s * s - 150 := by
  have h1 : (s - 17) * (s + 1) = (s - 17) * s + (s - 17) := by
    rw [Nat.mul_add, Nat.mul_one]
  have h2 : (s - 17) * s = s * s - 17 * s := Nat.sub_mul s 17 s
  have h3 : s + 133 ≤ 17 * s := by
    have h4 : 16 * s ≥ 133 := by
      have : 16 * 9 ≤ 16 * s := Nat.mul_le_mul_left 16 (by omega : 9 ≤ s)
      omega
    omega
  have hcore : (s - 17) * (s + 1) + 150 ≤ s * s := by
    have h5 : s * s - 17 * s + (s + 133) ≤ s * s - 17 * s + 17 * s :=
      Nat.add_le_add_left h3 _
    have h6 : s * s - 17 * s + 17 * s = s * s := by
      have : 17 * s ≤ s * s := Nat.mul_le_mul_right s (by omega : 17 ≤ s)
      omega
    calc (s - 17) * (s + 1) + 150
        = (s - 17) * s + (s - 17) + 150 := by rw [h1]
      _ = (s * s - 17 * s) + (s + 133) := by rw [h2]; omega
      _ ≤ s * s - 17 * s + 17 * s := h5
      _ = s * s := h6
  omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem rung5_sum_bound (n : ℕ) (D : Finset ℕ)
    (hD : D ⊆ Finset.Ico 18 n)
    (hrung : ∀ m ∈ D, m ^ 2 ≤ n) :
    D.sum id ≤ n - 150 := by
  set s := Nat.sqrt n with hs
  have hle : ∀ m ∈ D, m ≤ s := by
    intro m hm
    rw [hs, Nat.le_sqrt, ← Nat.pow_two]
    exact hrung m hm
  have hsub : D ⊆ Finset.Ico 18 (s + 1) := by
    intro m hm
    rw [Finset.mem_Ico]
    exact ⟨(Finset.mem_Ico.mp (hD hm)).1, Nat.lt_succ_of_le (hle m hm)⟩
  have h1 : D.sum id ≤ ∑ m ∈ Finset.Ico 18 (s + 1), m :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => Nat.zero_le i)
  have h2 : ∑ m ∈ Finset.Ico 18 (s + 1), m =
      ∑ k ∈ Finset.range (s + 1 - 18), (18 + k) :=
    Finset.sum_Ico_eq_sum_range id 18 (s + 1)
  have h3 : ∑ k ∈ Finset.range (s + 1 - 18), (18 + k)
      ≤ ∑ _k ∈ Finset.range (s + 1 - 18), (s + 1) :=
    Finset.sum_le_sum (fun k hk => by
      have hk' : k < s + 1 - 18 := Finset.mem_range.mp hk
      omega)
  have h4 : ∑ _k ∈ Finset.range (s + 1 - 18), (s + 1) = (s + 1 - 18) * (s + 1) := by
    rw [Finset.sum_const_nat (fun _ _ => rfl), Finset.card_range]
  have h5 : D.sum id ≤ (s + 1 - 18) * (s + 1) :=
    calc D.sum id ≤ ∑ m ∈ Finset.Ico 18 (s + 1), m := h1
      _ = ∑ k ∈ Finset.range (s + 1 - 18), (18 + k) := h2
      _ ≤ ∑ _k ∈ Finset.range (s + 1 - 18), (s + 1) := h3
      _ = (s + 1 - 18) * (s + 1) := h4
  by_cases h18 : 18 ≤ s
  · have hsq : s * s ≤ n := by
      rw [hs, ← Nat.pow_two]
      exact Nat.sqrt_le' n
    have h6 : (s + 1 - 18) * (s + 1) ≤ n - 150 := by
      have h7 : s + 1 - 18 = s - 17 := by omega
      rw [h7]
      exact (rung5_alg_big s h18).trans (Nat.sub_le_sub_right hsq 150)
    exact h5.trans h6
  · have h6 : (s + 1 - 18) * (s + 1) = 0 := by
      have : s + 1 - 18 = 0 := by omega
      rw [this, Nat.zero_mul]
    have h7 : D.sum id ≤ 0 := h5.trans (le_of_eq h6)
    exact Nat.le_trans h7 (Nat.zero_le (n - 150))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem D_sum_le_sub_of_rung5 (b : ℕ → ℕ) (n : ℕ)
    (hrung5 : ∀ m ∈ Dset b n, m ^ 2 ≤ n) :
    D_sum b n ≤ n - 150 :=
  rung5_sum_bound n (Dset b n) (Finset.filter_subset _ _) hrung5
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- **The seed-plus-divisor real product bound, from rung 5 alone**
(worker-461's `prod_union_growth_bSeq_of_rung5`, copied verbatim,
re-namespaced; route (a) of OWNER_PLAN section 3, without the
cardinality/pair-sum/per-member/triple-product slots): under the growth
sandwich at `s`, the R4d slack `hnum`, `1 < s`, the threshold `150 <= n`,
and rung 5

    hrung5 : ∀ m ∈ Dset bSeq n, m ^ 2 <= n,

    `∏ m ∈ Icc 1 17 ∪ Dset bSeq n, (bSeq m : ℝ) < (bSeq n : ℝ)`.

The divisor-sum bound `∑ m ∈ Dset bSeq n, m <= n - 150` comes from
`D_sum_le_sub_of_rung5` (Part 11), which needs NO cardinality and NO
pair-sum hypothesis. -/
theorem prod_union_growth_bSeq_of_rung5 (s : ℝ) (n : ℕ)
    (hn : 150 ≤ n)
    (hub : ∀ m, 18 ≤ m → (bSeq m : ℝ) ≤ s ^ m)
    (hlow : (s : ℝ) ^ n < (3 / 2 : ℝ) * (bSeq n : ℝ))
    (hnum : (2 : ℝ) ^ 121 * (3 / 2 : ℝ) ≤ s ^ 150)
    (hs : 1 < s)
    (hrung5 : ∀ m ∈ Dset bSeq n, m ^ 2 ≤ n) :
    ∏ m ∈ Finset.Icc 1 17 ∪ Dset bSeq n, (bSeq m : ℝ) < (bSeq n : ℝ) := by
  have hsum : ∑ m ∈ Dset bSeq n, m ≤ n - 150 :=
    D_sum_le_sub_of_rung5 bSeq n hrung5
  have hs0 : 0 < s := by linarith
  have hdisj : Disjoint (Finset.Icc 1 17) (Dset bSeq n) :=
    Finset.disjoint_left.mpr (by
      intro m hm1 hm2
      have h1 : m ≤ 17 := (Finset.mem_Icc.mp hm1).2
      have h2 : 18 ≤ m := (mem_Dset.mp hm2).1
      omega)
  have hnum' : (2 : ℝ) ^ 121 ≤ (2 / 3 : ℝ) * s ^ 150 := by linarith
  have hpow : s ^ 150 * s ^ (n - 150) = s ^ n := by
    rw [← pow_add, Nat.add_sub_of_le hn]
  calc ∏ m ∈ Finset.Icc 1 17 ∪ Dset bSeq n, (bSeq m : ℝ)
      = (∏ m ∈ Finset.Icc 1 17, (bSeq m : ℝ)) * ∏ m ∈ Dset bSeq n, (bSeq m : ℝ) :=
        Finset.prod_union hdisj
    _ ≤ (2 : ℝ) ^ 121 * ∏ m ∈ Dset bSeq n, (bSeq m : ℝ) :=
        mul_le_mul_of_nonneg_right seedProd_real
          (Finset.prod_nonneg (fun m _ => by exact_mod_cast Nat.zero_le (bSeq m)))
    _ ≤ (2 : ℝ) ^ 121 * s ^ (n - 150) :=
        mul_le_mul_of_nonneg_left (prod_Dset_le s n hs.le hub hsum)
          (pow_nonneg (by norm_num) 121)
    _ ≤ (2 / 3 : ℝ) * s ^ 150 * s ^ (n - 150) :=
        mul_le_mul_of_nonneg_right hnum' (pow_nonneg hs0.le _)
    _ = (2 / 3 : ℝ) * s ^ n := by rw [mul_assoc, hpow]
    _ < (bSeq n : ℝ) := by linarith
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- **THE ROUTE-(a) CORE, minimal interface and minimal threshold
(worker 475, NEW).**  At a free real growth base `y1 >= 77/25`, under the
thresholded growth sandwich `hub`/`hlow` and rung 5 alone,

    `CORE_from 150`, i.e. `∀ n, 150 ≤ n → (∏ d ∈ termDivisors n, d) < bSeq n`.

NO `hSame`/`hCross` (no rung 2), NO `hcard` (R1), NO `hpair` (R2), NO
`htrip`, NO `hprod`: the rung-5 divisor-sum bound feeds the union product
bound, which bridges to the value product over `termDivisors n`.  The
tying facts `hsq2`/`hs` and R4d `hnum` are discharged internally (Parts
0c/0d copies), R4a by `seedProd_real`.  CONDITIONAL: `hub`/`hlow`/`hrung5`
stay OPEN. -/
theorem CORE_route_a_of_rung5 (y1 : ℝ) (hy1 : (77 : ℝ) / 25 ≤ y1)
    (hub : ∀ m, 18 ≤ m → (bSeq m : ℝ) ≤ (Real.sqrt y1) ^ m)
    (hlow : ∀ m, 18 ≤ m → (Real.sqrt y1) ^ m < (3 / 2 : ℝ) * (bSeq m : ℝ))
    (hrung5 : ∀ n : ℕ, ∀ m ∈ Dset bSeq n, m ^ 2 ≤ n) :
    CORE_from 150 := by
  intro n hn
  -- the threshold index `n` (with `150 <= n`) is in the `hlow` range
  have hn18 : 18 ≤ n := by omega
  -- the instantiation `s := Real.sqrt y1` discharges the tying facts and R4d
  have hsq2 : (Real.sqrt y1) ^ 2 = y1 := hsq2_sqrt y1 hy1
  have hs : 1 < Real.sqrt y1 := hs_sqrt y1 hy1
  have hnum : (2 : ℝ) ^ 121 * (3 / 2 : ℝ) ≤ (Real.sqrt y1) ^ 150 :=
    hnum_of_sq y1 (Real.sqrt y1) hsq2 hy1
  -- route (a): the seed-plus-divisor union product bound from rung 5 alone
  have hR : ∏ m ∈ Finset.Icc 1 17 ∪ Dset bSeq n, (bSeq m : ℝ) < (bSeq n : ℝ) :=
    prod_union_growth_bSeq_of_rung5 (Real.sqrt y1) n hn hub (hlow n hn18) hnum hs
      (hrung5 n)
  -- cast down to ℕ, then bridge the value product over termDivisors n
  have hNat : ∏ m ∈ Finset.Icc 1 17 ∪ Dset bSeq n, bSeq m < bSeq n :=
    prod_union_growth_lt_bSeq n hR
  exact (prod_termDivisors_le_union n).trans_lt hNat


/-! ============================================================================
    Part B (worker 485, NEW).  THE BAND PREDICATE, verbatim from
    worker-462.lean: the finite cofactor-witness band obligations, spoken on
    the one `bSeq`/`bList` of this file.  `BandWitnesses N` is EXACTLY the
    first hypothesis shape of `Band.BSeqNoSubProd_of_band_and_CORE_from`
    above, so the two glue definitionally.
============================================================================ -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in


/-- **(Per-index band-witness obligation, bounded/decidable form).** A
cofactor witness for index `n`: a number `R` with `2 ≤ R ≤ bSeq n`, `R ∣ bSeq n`
and `R` coprime to every earlier term `bSeq 1, …, bSeq (n-1)`. -/
private def BandWitnessAt (n : ℕ) : Prop :=
  ∃ R ∈ Finset.Icc 2 (bSeq n),
    R ∣ bSeq n ∧ ∀ x ∈ (bList (n - 1)).toFinset, Nat.Coprime R x
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- **The band-witness hypothesis `hwit`, verbatim** (the exact shape of the
first hypothesis of `Worker485.H1_of_band_and_thresholded_CORE_from` and
`Worker423.BSeqNoSubProd_of_band_and_CORE_from`, with `N` in place of
`915 + 2 * C`): every index `27 ≤ n < N` has a cofactor witness. -/
private def BandWitnesses (N : ℕ) : Prop :=
  ∀ n : ℕ, 27 ≤ n → n < N →
    ∃ R : ℕ, R ∣ bSeq n ∧ 1 < R ∧
      ∀ x ∈ (bList (n - 1)).toFinset, Nat.Coprime R x

/-! ============================================================================
    Part H (worker 485, NEW).  THE H1 ASSEMBLY WITH EXACTLY TWO EXPLICIT
    HYPOTHESES:

      1. the FINITE BAND `BandWitnesses 150` -- the cofactor witnesses for
         every index `27 <= n < 150` -- kept EXPLICIT (never computed here,
         per brief);
      2. RUNG 5 `∀ n m, m ∈ Dset bSeq n → m ^ 2 ≤ n` -- kept EXPLICIT.

    Everything else is DISCHARGED inside this file:

      * growth (`hub`/`hlow` at `Real.sqrt dominantRoot`): Part G
        (worker-476 / worker-415 machinery + root identification);
      * the tying facts and R4d slack: Parts 0c/0d (worker-430/439);
      * the route-(a) CORE `CORE_from 150`: Part R (worker-475), which
        needs NO rung 2, NO `hcard`, NO `hpair`, NO `htrip`, NO `hprod`;
      * band + CORE -> `BSeqNoSubProd`: the `Band` namespace (worker-423/418
        via worker-448);
      * `BSeqNoSubProd` -> repository H1: the `W25` bridge (worker-25,
        copied via worker-448).

    CONDITIONAL: neither hypothesis is proved or computed here.  Out of
    scope per brief: all-`n` primitive divisors, rung 2, numerical sweeps.
============================================================================ -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- **H1 assembly, step 1: rung 5 ⇒ `CORE_from 150`** at the actual dominant
root.  The growth sandwich is discharged by Part G
(`hub_dominantRoot'`/`hlow_dominantRoot'`, via worker-476's
`growth_up`/`growth_lo` and `y1_eq_dominantRoot`); the only explicit
hypothesis is rung 5. -/
theorem core150_of_rung5 (hrung5 : ∀ n m, m ∈ Dset bSeq n → m ^ 2 ≤ n) :
    CORE_from 150 :=
  CORE_route_a_of_rung5 dominantRoot dominantRoot_ge_77_25
    hub_dominantRoot' hlow_dominantRoot' hrung5
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- **H1 assembly, step 2: band + rung 5 ⇒ `BSeqNoSubProd`.** The band
covers `18 ≤ n < 150` (with `18 ≤ n ≤ 26` unconditional via worker-25's
`BSeqNoSubProd_18_26`), and `CORE_from 150` covers `150 ≤ n`. -/
theorem BSeqNoSubProd_of_band150_and_rung5 (hwit : BandWitnesses 150)
    (hrung5 : ∀ n m, m ∈ Dset bSeq n → m ^ 2 ≤ n) : BSeqNoSubProd :=
  Band.BSeqNoSubProd_of_band_and_CORE_from 150 hwit (core150_of_rung5 hrung5)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- **THE MAIN DELIVERABLE (worker 485): the repository H1, from exactly two
explicit hypotheses.** Under the finite band `BandWitnesses 150` and rung 5,

    `OMA.R_oeis_a065026_R3.H1`.

No witness is computed; rung 2, `hcard`, `hpair`, `htrip`, `hprod`, and the
all-`n` primitive-divisor route are NOT used (OWNER_PLAN §6 F5 route stays
untouched). -/
theorem H1_of_band150_and_rung5 (hwit : BandWitnesses 150)
    (hrung5 : ∀ n m, m ∈ Dset bSeq n → m ^ 2 ≤ n) :
    OMA.R_oeis_a065026_R3.H1 :=
  W25.Worker25.Worker25Bridge.H1_of_BSeqNoSubProd
    (BSeqNoSubProd_of_band150_and_rung5 hwit hrung5)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

-- Part H (worker 485): the two-hypothesis H1 assembly


-- Section 27..46 (20 indices). Witness provenance: worker-559.py
--   REQ-559-BAND-150-B run (worker-559.log); re-certified here by `decide`.
theorem bw27 : ∃ R : ℕ, R ∣ bSeq 27 ∧ 1 < R ∧
    ∀ x ∈ (bList (27 - 1)).toFinset, Nat.Coprime R x :=
  ⟨23, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw28 : ∃ R : ℕ, R ∣ bSeq 28 ∧ 1 < R ∧
    ∀ x ∈ (bList (28 - 1)).toFinset, Nat.Coprime R x :=
  ⟨509, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw29 : ∃ R : ℕ, R ∣ bSeq 29 ∧ 1 < R ∧
    ∀ x ∈ (bList (29 - 1)).toFinset, Nat.Coprime R x :=
  ⟨188633, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw30 : ∃ R : ℕ, R ∣ bSeq 30 ∧ 1 < R ∧
    ∀ x ∈ (bList (30 - 1)).toFinset, Nat.Coprime R x :=
  ⟨477551, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw31 : ∃ R : ℕ, R ∣ bSeq 31 ∧ 1 < R ∧
    ∀ x ∈ (bList (31 - 1)).toFinset, Nat.Coprime R x :=
  ⟨23761, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw32 : ∃ R : ℕ, R ∣ bSeq 32 ∧ 1 < R ∧
    ∀ x ∈ (bList (32 - 1)).toFinset, Nat.Coprime R x :=
  ⟨24979, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw33 : ∃ R : ℕ, R ∣ bSeq 33 ∧ 1 < R ∧
    ∀ x ∈ (bList (33 - 1)).toFinset, Nat.Coprime R x :=
  ⟨2441, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw34 : ∃ R : ℕ, R ∣ bSeq 34 ∧ 1 < R ∧
    ∀ x ∈ (bList (34 - 1)).toFinset, Nat.Coprime R x :=
  ⟨2274127, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw35 : ∃ R : ℕ, R ∣ bSeq 35 ∧ 1 < R ∧
    ∀ x ∈ (bList (35 - 1)).toFinset, Nat.Coprime R x :=
  ⟨346529, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw36 : ∃ R : ℕ, R ∣ bSeq 36 ∧ 1 < R ∧
    ∀ x ∈ (bList (36 - 1)).toFinset, Nat.Coprime R x :=
  ⟨280729, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw37 : ∃ R : ℕ, R ∣ bSeq 37 ∧ 1 < R ∧
    ∀ x ∈ (bList (37 - 1)).toFinset, Nat.Coprime R x :=
  ⟨389, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw38 : ∃ R : ℕ, R ∣ bSeq 38 ∧ 1 < R ∧
    ∀ x ∈ (bList (38 - 1)).toFinset, Nat.Coprime R x :=
  ⟨1277, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw39 : ∃ R : ℕ, R ∣ bSeq 39 ∧ 1 < R ∧
    ∀ x ∈ (bList (39 - 1)).toFinset, Nat.Coprime R x :=
  ⟨310627, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw40 : ∃ R : ℕ, R ∣ bSeq 40 ∧ 1 < R ∧
    ∀ x ∈ (bList (40 - 1)).toFinset, Nat.Coprime R x :=
  ⟨163, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw41 : ∃ R : ℕ, R ∣ bSeq 41 ∧ 1 < R ∧
    ∀ x ∈ (bList (41 - 1)).toFinset, Nat.Coprime R x :=
  ⟨2389, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw42 : ∃ R : ℕ, R ∣ bSeq 42 ∧ 1 < R ∧
    ∀ x ∈ (bList (42 - 1)).toFinset, Nat.Coprime R x :=
  ⟨7934093, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw43 : ∃ R : ℕ, R ∣ bSeq 43 ∧ 1 < R ∧
    ∀ x ∈ (bList (43 - 1)).toFinset, Nat.Coprime R x :=
  ⟨41, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw44 : ∃ R : ℕ, R ∣ bSeq 44 ∧ 1 < R ∧
    ∀ x ∈ (bList (44 - 1)).toFinset, Nat.Coprime R x :=
  ⟨10268171, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw45 : ∃ R : ℕ, R ∣ bSeq 45 ∧ 1 < R ∧
    ∀ x ∈ (bList (45 - 1)).toFinset, Nat.Coprime R x :=
  ⟨103, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw46 : ∃ R : ℕ, R ∣ bSeq 46 ∧ 1 < R ∧
    ∀ x ∈ (bList (46 - 1)).toFinset, Nat.Coprime R x :=
  ⟨491178199, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

-- Section 47..66 (20 indices). Witness provenance: worker-559.py
--   REQ-559-BAND-150-B run (worker-559.log); re-certified here by `decide`.
theorem bw47 : ∃ R : ℕ, R ∣ bSeq 47 ∧ 1 < R ∧
    ∀ x ∈ (bList (47 - 1)).toFinset, Nat.Coprime R x :=
  ⟨83, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw48 : ∃ R : ℕ, R ∣ bSeq 48 ∧ 1 < R ∧
    ∀ x ∈ (bList (48 - 1)).toFinset, Nat.Coprime R x :=
  ⟨37, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw49 : ∃ R : ℕ, R ∣ bSeq 49 ∧ 1 < R ∧
    ∀ x ∈ (bList (49 - 1)).toFinset, Nat.Coprime R x :=
  ⟨13687, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw50 : ∃ R : ℕ, R ∣ bSeq 50 ∧ 1 < R ∧
    ∀ x ∈ (bList (50 - 1)).toFinset, Nat.Coprime R x :=
  ⟨757, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw51 : ∃ R : ℕ, R ∣ bSeq 51 ∧ 1 < R ∧
    ∀ x ∈ (bList (51 - 1)).toFinset, Nat.Coprime R x :=
  ⟨5702740669, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw52 : ∃ R : ℕ, R ∣ bSeq 52 ∧ 1 < R ∧
    ∀ x ∈ (bList (52 - 1)).toFinset, Nat.Coprime R x :=
  ⟨233309, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw53 : ∃ R : ℕ, R ∣ bSeq 53 ∧ 1 < R ∧
    ∀ x ∈ (bList (53 - 1)).toFinset, Nat.Coprime R x :=
  ⟨8799700103, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw54 : ∃ R : ℕ, R ∣ bSeq 54 ∧ 1 < R ∧
    ∀ x ∈ (bList (54 - 1)).toFinset, Nat.Coprime R x :=
  ⟨22277479283, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw55 : ∃ R : ℕ, R ∣ bSeq 55 ∧ 1 < R ∧
    ∀ x ∈ (bList (55 - 1)).toFinset, Nat.Coprime R x :=
  ⟨54314040409, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw56 : ∃ R : ℕ, R ∣ bSeq 56 ∧ 1 < R ∧
    ∀ x ∈ (bList (56 - 1)).toFinset, Nat.Coprime R x :=
  ⟨1676858569, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw57 : ∃ R : ℕ, R ∣ bSeq 57 ∧ 1 < R ∧
    ∀ x ∈ (bList (57 - 1)).toFinset, Nat.Coprime R x :=
  ⟨10476262519, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw58 : ∃ R : ℕ, R ∣ bSeq 58 ∧ 1 < R ∧
    ∀ x ∈ (bList (58 - 1)).toFinset, Nat.Coprime R x :=
  ⟨21217515887, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw59 : ∃ R : ℕ, R ∣ bSeq 59 ∧ 1 < R ∧
    ∀ x ∈ (bList (59 - 1)).toFinset, Nat.Coprime R x :=
  ⟨64662220229, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw60 : ∃ R : ℕ, R ∣ bSeq 60 ∧ 1 < R ∧
    ∀ x ∈ (bList (60 - 1)).toFinset, Nat.Coprime R x :=
  ⟨65480016449, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw61 : ∃ R : ℕ, R ∣ bSeq 61 ∧ 1 < R ∧
    ∀ x ∈ (bList (61 - 1)).toFinset, Nat.Coprime R x :=
  ⟨114032017433, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw62 : ∃ R : ℕ, R ∣ bSeq 62 ∧ 1 < R ∧
    ∀ x ∈ (bList (62 - 1)).toFinset, Nat.Coprime R x :=
  ⟨27308088673, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw63 : ∃ R : ℕ, R ∣ bSeq 63 ∧ 1 < R ∧
    ∀ x ∈ (bList (63 - 1)).toFinset, Nat.Coprime R x :=
  ⟨1231711783711, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw64 : ∃ R : ℕ, R ∣ bSeq 64 ∧ 1 < R ∧
    ∀ x ∈ (bList (64 - 1)).toFinset, Nat.Coprime R x :=
  ⟨389777966489, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw65 : ∃ R : ℕ, R ∣ bSeq 65 ∧ 1 < R ∧
    ∀ x ∈ (bList (65 - 1)).toFinset, Nat.Coprime R x :=
  ⟨67878980903, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw66 : ∃ R : ℕ, R ∣ bSeq 66 ∧ 1 < R ∧
    ∀ x ∈ (bList (66 - 1)).toFinset, Nat.Coprime R x :=
  ⟨44143323041, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

-- Section 67..86 (20 indices). Witness provenance: worker-559.py
--   REQ-559-BAND-150-B run (worker-559.log); re-certified here by `decide`.
theorem bw67 : ∃ R : ℕ, R ∣ bSeq 67 ∧ 1 < R ∧
    ∀ x ∈ (bList (67 - 1)).toFinset, Nat.Coprime R x :=
  ⟨378421576579, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw68 : ∃ R : ℕ, R ∣ bSeq 68 ∧ 1 < R ∧
    ∀ x ∈ (bList (68 - 1)).toFinset, Nat.Coprime R x :=
  ⟨2121327515123, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw69 : ∃ R : ℕ, R ∣ bSeq 69 ∧ 1 < R ∧
    ∀ x ∈ (bList (69 - 1)).toFinset, Nat.Coprime R x :=
  ⟨9050901475687, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw70 : ∃ R : ℕ, R ∣ bSeq 70 ∧ 1 < R ∧
    ∀ x ∈ (bList (70 - 1)).toFinset, Nat.Coprime R x :=
  ⟨22913425162843, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw71 : ∃ R : ℕ, R ∣ bSeq 71 ∧ 1 < R ∧
    ∀ x ∈ (bList (71 - 1)).toFinset, Nat.Coprime R x :=
  ⟨26425979527, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw72 : ∃ R : ℕ, R ∣ bSeq 72 ∧ 1 < R ∧
    ∀ x ∈ (bList (72 - 1)).toFinset, Nat.Coprime R x :=
  ⟨10101973332277, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw73 : ∃ R : ℕ, R ∣ bSeq 73 ∧ 1 < R ∧
    ∀ x ∈ (bList (73 - 1)).toFinset, Nat.Coprime R x :=
  ⟨172405184371703, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw74 : ∃ R : ℕ, R ∣ bSeq 74 ∧ 1 < R ∧
    ∀ x ∈ (bList (74 - 1)).toFinset, Nat.Coprime R x :=
  ⟨218232034697389, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw75 : ∃ R : ℕ, R ∣ bSeq 75 ∧ 1 < R ∧
    ∀ x ∈ (bList (75 - 1)).toFinset, Nat.Coprime R x :=
  ⟨53206484572097, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw76 : ∃ R : ℕ, R ∣ bSeq 76 ∧ 1 < R ∧
    ∀ x ∈ (bList (76 - 1)).toFinset, Nat.Coprime R x :=
  ⟨42093279523303, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw77 : ∃ R : ℕ, R ∣ bSeq 77 ∧ 1 < R ∧
    ∀ x ∈ (bList (77 - 1)).toFinset, Nat.Coprime R x :=
  ⟨17839, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw78 : ∃ R : ℕ, R ∣ bSeq 78 ∧ 1 < R ∧
    ∀ x ∈ (bList (78 - 1)).toFinset, Nat.Coprime R x :=
  ⟨1217, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw79 : ∃ R : ℕ, R ∣ bSeq 79 ∧ 1 < R ∧
    ∀ x ∈ (bList (79 - 1)).toFinset, Nat.Coprime R x :=
  ⟨3964297, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw80 : ∃ R : ℕ, R ∣ bSeq 80 ∧ 1 < R ∧
    ∀ x ∈ (bList (80 - 1)).toFinset, Nat.Coprime R x :=
  ⟨61, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw81 : ∃ R : ℕ, R ∣ bSeq 81 ∧ 1 < R ∧
    ∀ x ∈ (bList (81 - 1)).toFinset, Nat.Coprime R x :=
  ⟨803810620721, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw82 : ∃ R : ℕ, R ∣ bSeq 82 ∧ 1 < R ∧
    ∀ x ∈ (bList (82 - 1)).toFinset, Nat.Coprime R x :=
  ⟨1409, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw83 : ∃ R : ℕ, R ∣ bSeq 83 ∧ 1 < R ∧
    ∀ x ∈ (bList (83 - 1)).toFinset, Nat.Coprime R x :=
  ⟨860311, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw84 : ∃ R : ℕ, R ∣ bSeq 84 ∧ 1 < R ∧
    ∀ x ∈ (bList (84 - 1)).toFinset, Nat.Coprime R x :=
  ⟨3089, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw85 : ∃ R : ℕ, R ∣ bSeq 85 ∧ 1 < R ∧
    ∀ x ∈ (bList (85 - 1)).toFinset, Nat.Coprime R x :=
  ⟨311, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw86 : ∃ R : ℕ, R ∣ bSeq 86 ∧ 1 < R ∧
    ∀ x ∈ (bList (86 - 1)).toFinset, Nat.Coprime R x :=
  ⟨251, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

-- Section 87..106 (20 indices). Witness provenance: worker-559.py
--   REQ-559-BAND-150-B run (worker-559.log); re-certified here by `decide`.
theorem bw87 : ∃ R : ℕ, R ∣ bSeq 87 ∧ 1 < R ∧
    ∀ x ∈ (bList (87 - 1)).toFinset, Nat.Coprime R x :=
  ⟨5223569267090093, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw88 : ∃ R : ℕ, R ∣ bSeq 88 ∧ 1 < R ∧
    ∀ x ∈ (bList (88 - 1)).toFinset, Nat.Coprime R x :=
  ⟨1818311277966749, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw89 : ∃ R : ℕ, R ∣ bSeq 89 ∧ 1 < R ∧
    ∀ x ∈ (bList (89 - 1)).toFinset, Nat.Coprime R x :=
  ⟨41238782186419, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw90 : ∃ R : ℕ, R ∣ bSeq 90 ∧ 1 < R ∧
    ∀ x ∈ (bList (90 - 1)).toFinset, Nat.Coprime R x :=
  ⟨293, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw91 : ∃ R : ℕ, R ∣ bSeq 91 ∧ 1 < R ∧
    ∀ x ∈ (bList (91 - 1)).toFinset, Nat.Coprime R x :=
  ⟨127, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw92 : ∃ R : ℕ, R ∣ bSeq 92 ∧ 1 < R ∧
    ∀ x ∈ (bList (92 - 1)).toFinset, Nat.Coprime R x :=
  ⟨22345754245897547, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw93 : ∃ R : ℕ, R ∣ bSeq 93 ∧ 1 < R ∧
    ∀ x ∈ (bList (93 - 1)).toFinset, Nat.Coprime R x :=
  ⟨71, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw94 : ∃ R : ℕ, R ∣ bSeq 94 ∧ 1 < R ∧
    ∀ x ∈ (bList (94 - 1)).toFinset, Nat.Coprime R x :=
  ⟨313, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw95 : ∃ R : ℕ, R ∣ bSeq 95 ∧ 1 < R ∧
    ∀ x ∈ (bList (95 - 1)).toFinset, Nat.Coprime R x :=
  ⟨2238589, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw96 : ∃ R : ℕ, R ∣ bSeq 96 ∧ 1 < R ∧
    ∀ x ∈ (bList (96 - 1)).toFinset, Nat.Coprime R x :=
  ⟨3298794065493583159, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw97 : ∃ R : ℕ, R ∣ bSeq 97 ∧ 1 < R ∧
    ∀ x ∈ (bList (97 - 1)).toFinset, Nat.Coprime R x :=
  ⟨467, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw98 : ∃ R : ℕ, R ∣ bSeq 98 ∧ 1 < R ∧
    ∀ x ∈ (bList (98 - 1)).toFinset, Nat.Coprime R x :=
  ⟨29, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw99 : ∃ R : ℕ, R ∣ bSeq 99 ∧ 1 < R ∧
    ∀ x ∈ (bList (99 - 1)).toFinset, Nat.Coprime R x :=
  ⟨28118093, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw100 : ∃ R : ℕ, R ∣ bSeq 100 ∧ 1 < R ∧
    ∀ x ∈ (bList (100 - 1)).toFinset, Nat.Coprime R x :=
  ⟨135424022020200217, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw101 : ∃ R : ℕ, R ∣ bSeq 101 ∧ 1 < R ∧
    ∀ x ∈ (bList (101 - 1)).toFinset, Nat.Coprime R x :=
  ⟨47, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw102 : ∃ R : ℕ, R ∣ bSeq 102 ∧ 1 < R ∧
    ∀ x ∈ (bList (102 - 1)).toFinset, Nat.Coprime R x :=
  ⟨9696119001179892511, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw103 : ∃ R : ℕ, R ∣ bSeq 103 ∧ 1 < R ∧
    ∀ x ∈ (bList (103 - 1)).toFinset, Nat.Coprime R x :=
  ⟨283534631, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw104 : ∃ R : ℕ, R ∣ bSeq 104 ∧ 1 < R ∧
    ∀ x ∈ (bList (104 - 1)).toFinset, Nat.Coprime R x :=
  ⟨23567, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw105 : ∃ R : ℕ, R ∣ bSeq 105 ∧ 1 < R ∧
    ∀ x ∈ (bList (105 - 1)).toFinset, Nat.Coprime R x :=
  ⟨22798604587421845687, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw106 : ∃ R : ℕ, R ∣ bSeq 106 ∧ 1 < R ∧
    ∀ x ∈ (bList (106 - 1)).toFinset, Nat.Coprime R x :=
  ⟨12710609, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

-- Section 107..126 (20 indices). Witness provenance: worker-559.py
--   REQ-559-BAND-150-B run (worker-559.log); re-certified here by `decide`.
theorem bw107 : ∃ R : ℕ, R ∣ bSeq 107 ∧ 1 < R ∧
    ∀ x ∈ (bList (107 - 1)).toFinset, Nat.Coprime R x :=
  ⟨6359, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw108 : ∃ R : ℕ, R ∣ bSeq 108 ∧ 1 < R ∧
    ∀ x ∈ (bList (108 - 1)).toFinset, Nat.Coprime R x :=
  ⟨1889, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw109 : ∃ R : ℕ, R ∣ bSeq 109 ∧ 1 < R ∧
    ∀ x ∈ (bList (109 - 1)).toFinset, Nat.Coprime R x :=
  ⟨33577, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw110 : ∃ R : ℕ, R ∣ bSeq 110 ∧ 1 < R ∧
    ∀ x ∈ (bList (110 - 1)).toFinset, Nat.Coprime R x :=
  ⟨476269459, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw111 : ∃ R : ℕ, R ∣ bSeq 111 ∧ 1 < R ∧
    ∀ x ∈ (bList (111 - 1)).toFinset, Nat.Coprime R x :=
  ⟨523, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw112 : ∃ R : ℕ, R ∣ bSeq 112 ∧ 1 < R ∧
    ∀ x ∈ (bList (112 - 1)).toFinset, Nat.Coprime R x :=
  ⟨46769, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw113 : ∃ R : ℕ, R ∣ bSeq 113 ∧ 1 < R ∧
    ∀ x ∈ (bList (113 - 1)).toFinset, Nat.Coprime R x :=
  ⟨376834919661619039, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw114 : ∃ R : ℕ, R ∣ bSeq 114 ∧ 1 < R ∧
    ∀ x ∈ (bList (114 - 1)).toFinset, Nat.Coprime R x :=
  ⟨101, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw115 : ∃ R : ℕ, R ∣ bSeq 115 ∧ 1 < R ∧
    ∀ x ∈ (bList (115 - 1)).toFinset, Nat.Coprime R x :=
  ⟨25529333594135869482157, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw116 : ∃ R : ℕ, R ∣ bSeq 116 ∧ 1 < R ∧
    ∀ x ∈ (bList (116 - 1)).toFinset, Nat.Coprime R x :=
  ⟨7549, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw117 : ∃ R : ℕ, R ∣ bSeq 117 ∧ 1 < R ∧
    ∀ x ∈ (bList (117 - 1)).toFinset, Nat.Coprime R x :=
  ⟨2207, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw118 : ∃ R : ℕ, R ∣ bSeq 118 ∧ 1 < R ∧
    ∀ x ∈ (bList (118 - 1)).toFinset, Nat.Coprime R x :=
  ⟨2267, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw119 : ∃ R : ℕ, R ∣ bSeq 119 ∧ 1 < R ∧
    ∀ x ∈ (bList (119 - 1)).toFinset, Nat.Coprime R x :=
  ⟨41341, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw120 : ∃ R : ℕ, R ∣ bSeq 120 ∧ 1 < R ∧
    ∀ x ∈ (bList (120 - 1)).toFinset, Nat.Coprime R x :=
  ⟨197, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw121 : ∃ R : ℕ, R ∣ bSeq 121 ∧ 1 < R ∧
    ∀ x ∈ (bList (121 - 1)).toFinset, Nat.Coprime R x :=
  ⟨773, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw122 : ∃ R : ℕ, R ∣ bSeq 122 ∧ 1 < R ∧
    ∀ x ∈ (bList (122 - 1)).toFinset, Nat.Coprime R x :=
  ⟨637228619, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw123 : ∃ R : ℕ, R ∣ bSeq 123 ∧ 1 < R ∧
    ∀ x ∈ (bList (123 - 1)).toFinset, Nat.Coprime R x :=
  ⟨14120582313478089412541, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw124 : ∃ R : ℕ, R ∣ bSeq 124 ∧ 1 < R ∧
    ∀ x ∈ (bList (124 - 1)).toFinset, Nat.Coprime R x :=
  ⟨387577, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw125 : ∃ R : ℕ, R ∣ bSeq 125 ∧ 1 < R ∧
    ∀ x ∈ (bList (125 - 1)).toFinset, Nat.Coprime R x :=
  ⟨379, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw126 : ∃ R : ℕ, R ∣ bSeq 126 ∧ 1 < R ∧
    ∀ x ∈ (bList (126 - 1)).toFinset, Nat.Coprime R x :=
  ⟨2515702008299270348053, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

-- Section 127..146 (20 indices). Witness provenance: worker-559.py
--   REQ-559-BAND-150-B run (worker-559.log); re-certified here by `decide`.
theorem bw127 : ∃ R : ℕ, R ∣ bSeq 127 ∧ 1 < R ∧
    ∀ x ∈ (bList (127 - 1)).toFinset, Nat.Coprime R x :=
  ⟨30203, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw128 : ∃ R : ℕ, R ∣ bSeq 128 ∧ 1 < R ∧
    ∀ x ∈ (bList (128 - 1)).toFinset, Nat.Coprime R x :=
  ⟨1399, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw129 : ∃ R : ℕ, R ∣ bSeq 129 ∧ 1 < R ∧
    ∀ x ∈ (bList (129 - 1)).toFinset, Nat.Coprime R x :=
  ⟨294546619, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw130 : ∃ R : ℕ, R ∣ bSeq 130 ∧ 1 < R ∧
    ∀ x ∈ (bList (130 - 1)).toFinset, Nat.Coprime R x :=
  ⟨34123, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw131 : ∃ R : ℕ, R ∣ bSeq 131 ∧ 1 < R ∧
    ∀ x ∈ (bList (131 - 1)).toFinset, Nat.Coprime R x :=
  ⟨54541, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw132 : ∃ R : ℕ, R ∣ bSeq 132 ∧ 1 < R ∧
    ∀ x ∈ (bList (132 - 1)).toFinset, Nat.Coprime R x :=
  ⟨977, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw133 : ∃ R : ℕ, R ∣ bSeq 133 ∧ 1 < R ∧
    ∀ x ∈ (bList (133 - 1)).toFinset, Nat.Coprime R x :=
  ⟨25031, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw134 : ∃ R : ℕ, R ∣ bSeq 134 ∧ 1 < R ∧
    ∀ x ∈ (bList (134 - 1)).toFinset, Nat.Coprime R x :=
  ⟨599, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw135 : ∃ R : ℕ, R ∣ bSeq 135 ∧ 1 < R ∧
    ∀ x ∈ (bList (135 - 1)).toFinset, Nat.Coprime R x :=
  ⟨34141, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw136 : ∃ R : ℕ, R ∣ bSeq 136 ∧ 1 < R ∧
    ∀ x ∈ (bList (136 - 1)).toFinset, Nat.Coprime R x :=
  ⟨1879477, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw137 : ∃ R : ℕ, R ∣ bSeq 137 ∧ 1 < R ∧
    ∀ x ∈ (bList (137 - 1)).toFinset, Nat.Coprime R x :=
  ⟨1800091, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw138 : ∃ R : ℕ, R ∣ bSeq 138 ∧ 1 < R ∧
    ∀ x ∈ (bList (138 - 1)).toFinset, Nat.Coprime R x :=
  ⟨37575174776288319463446941, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw139 : ∃ R : ℕ, R ∣ bSeq 139 ∧ 1 < R ∧
    ∀ x ∈ (bList (139 - 1)).toFinset, Nat.Coprime R x :=
  ⟨391370847615512385329767, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw140 : ∃ R : ℕ, R ∣ bSeq 140 ∧ 1 < R ∧
    ∀ x ∈ (bList (140 - 1)).toFinset, Nat.Coprime R x :=
  ⟨1027391, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw141 : ∃ R : ℕ, R ∣ bSeq 141 ∧ 1 < R ∧
    ∀ x ∈ (bList (141 - 1)).toFinset, Nat.Coprime R x :=
  ⟨72431, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw142 : ∃ R : ℕ, R ∣ bSeq 142 ∧ 1 < R ∧
    ∀ x ∈ (bList (142 - 1)).toFinset, Nat.Coprime R x :=
  ⟨666113663, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw143 : ∃ R : ℕ, R ∣ bSeq 143 ∧ 1 < R ∧
    ∀ x ∈ (bList (143 - 1)).toFinset, Nat.Coprime R x :=
  ⟨10663, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw144 : ∃ R : ℕ, R ∣ bSeq 144 ∧ 1 < R ∧
    ∀ x ∈ (bList (144 - 1)).toFinset, Nat.Coprime R x :=
  ⟨1156327, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw145 : ∃ R : ℕ, R ∣ bSeq 145 ∧ 1 < R ∧
    ∀ x ∈ (bList (145 - 1)).toFinset, Nat.Coprime R x :=
  ⟨53, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw146 : ∃ R : ℕ, R ∣ bSeq 146 ∧ 1 < R ∧
    ∀ x ∈ (bList (146 - 1)).toFinset, Nat.Coprime R x :=
  ⟨60887, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

-- Section 147..149 (3 indices). Witness provenance: worker-559.py
--   REQ-559-BAND-150-B run (worker-559.log); re-certified here by `decide`.
theorem bw147 : ∃ R : ℕ, R ∣ bSeq 147 ∧ 1 < R ∧
    ∀ x ∈ (bList (147 - 1)).toFinset, Nat.Coprime R x :=
  ⟨37210463, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw148 : ∃ R : ℕ, R ∣ bSeq 148 ∧ 1 < R ∧
    ∀ x ∈ (bList (148 - 1)).toFinset, Nat.Coprime R x :=
  ⟨491, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

theorem bw149 : ∃ R : ℕ, R ∣ bSeq 149 ∧ 1 < R ∧
    ∀ x ∈ (bList (149 - 1)).toFinset, Nat.Coprime R x :=
  ⟨10728349, by decide, by decide, by decide⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- Composition of the seven sections into the exact scoped predicate
     `BandWitnesses 150`. -/
theorem band150 : BandWitnesses 150 := by
  intro n h27 h150
  interval_cases n
  · exact bw27
  · exact bw28
  · exact bw29
  · exact bw30
  · exact bw31
  · exact bw32
  · exact bw33
  · exact bw34
  · exact bw35
  · exact bw36
  · exact bw37
  · exact bw38
  · exact bw39
  · exact bw40
  · exact bw41
  · exact bw42
  · exact bw43
  · exact bw44
  · exact bw45
  · exact bw46
  · exact bw47
  · exact bw48
  · exact bw49
  · exact bw50
  · exact bw51
  · exact bw52
  · exact bw53
  · exact bw54
  · exact bw55
  · exact bw56
  · exact bw57
  · exact bw58
  · exact bw59
  · exact bw60
  · exact bw61
  · exact bw62
  · exact bw63
  · exact bw64
  · exact bw65
  · exact bw66
  · exact bw67
  · exact bw68
  · exact bw69
  · exact bw70
  · exact bw71
  · exact bw72
  · exact bw73
  · exact bw74
  · exact bw75
  · exact bw76
  · exact bw77
  · exact bw78
  · exact bw79
  · exact bw80
  · exact bw81
  · exact bw82
  · exact bw83
  · exact bw84
  · exact bw85
  · exact bw86
  · exact bw87
  · exact bw88
  · exact bw89
  · exact bw90
  · exact bw91
  · exact bw92
  · exact bw93
  · exact bw94
  · exact bw95
  · exact bw96
  · exact bw97
  · exact bw98
  · exact bw99
  · exact bw100
  · exact bw101
  · exact bw102
  · exact bw103
  · exact bw104
  · exact bw105
  · exact bw106
  · exact bw107
  · exact bw108
  · exact bw109
  · exact bw110
  · exact bw111
  · exact bw112
  · exact bw113
  · exact bw114
  · exact bw115
  · exact bw116
  · exact bw117
  · exact bw118
  · exact bw119
  · exact bw120
  · exact bw121
  · exact bw122
  · exact bw123
  · exact bw124
  · exact bw125
  · exact bw126
  · exact bw127
  · exact bw128
  · exact bw129
  · exact bw130
  · exact bw131
  · exact bw132
  · exact bw133
  · exact bw134
  · exact bw135
  · exact bw136
  · exact bw137
  · exact bw138
  · exact bw139
  · exact bw140
  · exact bw141
  · exact bw142
  · exact bw143
  · exact bw144
  · exact bw145
  · exact bw146
  · exact bw147
  · exact bw148
  · exact bw149


end Worker485
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in

/-- **main.** The near hypothesis `H1` and the far hypothesis `H2` together
imply the repository proposition `OMA.R_oeis_a065026_R3.H1`.

Proof chain: instantiate `H1`/`H2` at the concrete sequence `Worker485.bSeq`
(recurrence: `Worker485.W25.bSeq_rec6`; seeds:
`Worker485.W25.Worker25.Worker25Bridge.bSeq_seed_getD_int`), giving the near
and far divisibility statements for `bSeq`; `rung5_of_near_far` converts them
into rung 5 for `bSeq` (`m ∈ Dset bSeq n → m^2 ≤ n`); finally
`Worker485.H1_of_band150_and_rung5 Worker485.band150` composes rung 5 with the
band witnesses for `27 ≤ n < 150` into the repository H1. -/
theorem main : H1 → H2 → OMA.R_oeis_a065026_R3.H1 := by
  intro hnear hfar
  -- the value-side recurrence and the 17 seed values, as lemmas about `bSeq`
  have hbrec := Worker485.W25.bSeq_rec6
  have hbseed := Worker485.W25.Worker25.Worker25Bridge.bSeq_seed_getD_int
  -- near + far, instantiated at `bSeq`
  have hnearB : ∀ m j : ℕ, 18 ≤ m → m < j → j ≤ m + m / 2 → ¬ Worker485.bSeq m ∣ Worker485.bSeq j :=
    hnear Worker485.bSeq ⟨hbrec, hbseed⟩
  have hfarB : ∀ m j : ℕ, 18 ≤ m → m + m / 2 < j → j < m ^ 2 → ¬ Worker485.bSeq m ∣ Worker485.bSeq j :=
    hfar Worker485.bSeq ⟨hbrec, hbseed⟩
  -- rung 5 for `bSeq`, in the `Dset` shape expected by the assembly
  have hrung5 : ∀ n m : ℕ, m ∈ Worker485.Dset Worker485.bSeq n → m ^ 2 ≤ n := by
    intro n m hm
    have hm' : 18 ≤ m ∧ m < n ∧ Worker485.bSeq m ∣ Worker485.bSeq n :=
      Worker485.mem_Dset.mp hm
    exact rung5_of_near_far Worker485.bSeq hnearB hfarB n m hm'.1 hm'.2.1 hm'.2.2
  -- band witnesses (n = 27..149) + rung 5 ⇒ repository H1 (worker-25 bridge)
  exact Worker485.H1_of_band150_and_rung5 Worker485.band150 hrung5

end OMA.R_oeis_a065026_R3_H1_R1
