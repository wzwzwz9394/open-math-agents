import OMAReductions.R_Erdos1062_erdos_1062_parts_ii_R1_H2_R1_H2_R1
import Mathlib

-- Reduction Erdos1062.erdos_1062.parts.ii.R1.H2.R1.H2.R1.H1.R1 of Erdős Problem 1062 (Part ii)
-- Credit: @wojcik-kacper
-- Proof architecture: Liam Kruer and Jensen Kohlmeyer, hexagon:2611.00774v1 (CC BY 4.0)
-- Lean 4 formalization source: miraleung/formal-conjectures-proofs/erdos-1062 (Apache-2.0)

/-
# Lower-Bound Split for Erdős Problem 1062 (Part ii)

Splits `OMA.R_Erdos1062_erdos_1062_parts_ii_R1_H2_R1_H2_R1.H1`
(`∀ n : ℕ, 1 ≤ n → U n ≤ topCount 8 n`) into three self-contained components
mirroring Section 4 of Kruer–Kohlmeyer (Lemmas 4.2 and 4.3):

1. `H1`: **Conditional lower bound (Lemma 4.2)** — if the cutoff recursion admits a
   total state assignment `s : Bool → ℚ → Bool × ℚ` on `u ≥ 1`, then for every `n ≥ 1`,
   the parity-restricted `{2, 3}`-grid construction yields a fork-free subset of
   `(n / 8, n]` of size at least `U n`.
2. `H2`: **Finite base range (`1 ≤ u < 2 * 7 ^ 7`)** — existence of a valid cutoff state
   assignment on `[1, 2 * 7 ^ 7)`.
3. `H3`: **Scale-invariant depth-5 closure (Lemma 4.3)** — for all `eps : Bool` and
   `(x, y) ∈ (1 / 4, 1] × (1 / 3, 1]`, the normalized 21-node depth-5 cutoff system
   (obtained by setting `x = 4 ^ k4 / u`, `y = 3 ^ k3 / u`, and `w = z / u`) has no
   solution failing at the root `(0, 0)`.

This cleanly decouples the `3.62 MiB` rational-box closure certificate (`H3`, which no
longer mentions `Erdos1062`, `ForkFree`, `U`, `topCount`, `u`, `k4`, `k3`, `T0`, or any
checker implementation) from the number-theoretic lower bound (`H1`) and the finite base
certificate (`H2`). In `main`, strong induction on `⌊u⌋₊` glues `H2` and the scaled
contrapositive of `H3` into a total assignment `s` for `H1`.
-/

namespace OMA.R_Erdos1062_erdos_1062_parts_ii_R1_H2_R1_H2_R1_H1_R1

open Erdos1062
open scoped Classical

/-- Conditional lower bound (Lemma 4.2): a valid cutoff state assignment on `u ≥ 1`
implies `U n ≤ topCount 8 n` for all `n ≥ 1`. -/
def H1 : Prop :=
  let topCount (d n : ℕ) : ℕ :=
    Nat.findGreatest (fun k => ∃ A ⊆ Set.Ioc (n / d) n, ForkFree A ∧ A.ncard = k) n
  let U (n : ℕ) : ℕ :=
    ((Finset.Icc 1 n).filter (fun m => Nat.Coprime m 6)).sum fun m =>
      let q := n / m; let j := Nat.log 4 q; let b := Nat.log 3 q; let c := Nat.log 3 (q / 10)
      1 + j + b + (if 2 * 4 ^ j ≤ q ∧ 2 * 3 ^ b ≤ q then 1 else 0) -
        (if 10 ≤ q ∧ 10 * 3 ^ c ≤ q ∧ q < 12 * 3 ^ c ∧ 4 * q < 5 * 4 ^ j then 1 else 0)
  let hp (p : Bool) (z : ℚ) : ℕ :=
    if p then if z < 2 then 0 else Nat.log 4 ⌊z / 2⌋₊ + Nat.log 3 ⌊z / 2⌋₊ + 2
    else if z < 1 then 0 else Nat.log 4 ⌊z⌋₊ + Nat.log 3 ⌊z⌋₊ + 1
  let kE (e : Bool) (u : ℚ) : ℕ :=
    let j := Nat.log 4 ⌊u⌋₊; let b := Nat.log 3 ⌊u⌋₊; let c := Nat.log 3 ⌊u / 2⌋₊
    1 + j + b + (if 2 * (4 ^ j : ℚ) ≤ u ∧ 2 * (3 ^ b : ℚ) ≤ u then 1 else 0) -
      (if e = true ∧ 2 ≤ u ∧ 2 * (3 ^ c : ℚ) ≤ u ∧ 5 * u < 12 * (3 ^ c : ℚ) ∧
        4 * u < (4 ^ Nat.log 4 ⌊5 * u⌋₊ : ℚ) then 1 else 0)
  let ok (e : Bool) (u : ℚ) (a b : Bool × ℚ) (q : Bool) (z : ℚ) : Prop :=
    let m := max (3 / 4 * u) (max ((if q = a.1 then 4 else 6) * a.2) ((if q = b.1 then 4 else 6) * b.2))
    hp q z = kE e u ∧ m ≤ z ∧ z ≤ u ∧ ∀ w, m ≤ w → hp q w = kE e u → z ≤ w
  let st (e : Bool) (u : ℚ) (a b r : Bool × ℚ) : Prop :=
    let pr := Nat.log 2 ⌊u⌋₊ % 2 == 1
    (r.1 = pr ∧ ok e u a b pr r.2) ∨ (r.1 = !pr ∧ ok e u a b (!pr) r.2 ∧ ∀ w, ¬ ok e u a b pr w)
  (∃ s : Bool → ℚ → Bool × ℚ, ∀ e u, 1 ≤ u →
    st e u (if u < 5 then (false, 0) else s true (u / 5))
      (if u < 7 then (false, 0) else s e (u / 7)) (s e u)) →
  ∀ n : ℕ, 1 ≤ n → U n ≤ topCount 8 n

/-- Finite base range: the cutoff state assignment exists on `1 ≤ u < 2 * 7 ^ 7`. -/
def H2 : Prop :=
  let hp (p : Bool) (z : ℚ) : ℕ :=
    if p then if z < 2 then 0 else Nat.log 4 ⌊z / 2⌋₊ + Nat.log 3 ⌊z / 2⌋₊ + 2
    else if z < 1 then 0 else Nat.log 4 ⌊z⌋₊ + Nat.log 3 ⌊z⌋₊ + 1
  let kE (e : Bool) (u : ℚ) : ℕ :=
    let j := Nat.log 4 ⌊u⌋₊; let b := Nat.log 3 ⌊u⌋₊; let c := Nat.log 3 ⌊u / 2⌋₊
    1 + j + b + (if 2 * (4 ^ j : ℚ) ≤ u ∧ 2 * (3 ^ b : ℚ) ≤ u then 1 else 0) -
      (if e = true ∧ 2 ≤ u ∧ 2 * (3 ^ c : ℚ) ≤ u ∧ 5 * u < 12 * (3 ^ c : ℚ) ∧
        4 * u < (4 ^ Nat.log 4 ⌊5 * u⌋₊ : ℚ) then 1 else 0)
  let ok (e : Bool) (u : ℚ) (a b : Bool × ℚ) (q : Bool) (z : ℚ) : Prop :=
    let m := max (3 / 4 * u) (max ((if q = a.1 then 4 else 6) * a.2) ((if q = b.1 then 4 else 6) * b.2))
    hp q z = kE e u ∧ m ≤ z ∧ z ≤ u ∧ ∀ w, m ≤ w → hp q w = kE e u → z ≤ w
  let st (e : Bool) (u : ℚ) (a b r : Bool × ℚ) : Prop :=
    let pr := Nat.log 2 ⌊u⌋₊ % 2 == 1
    (r.1 = pr ∧ ok e u a b pr r.2) ∨ (r.1 = !pr ∧ ok e u a b (!pr) r.2 ∧ ∀ w, ¬ ok e u a b pr w)
  ∃ s : Bool → ℚ → Bool × ℚ, ∀ e u, 1 ≤ u → u < 2 * 7 ^ 7 →
    st e u (if u < 5 then (false, 0) else s true (u / 5))
      (if u < 7 then (false, 0) else s e (u / 7)) (s e u)

/-- Scale-invariant depth-5 closure (Lemma 4.3): for all `e : Bool`, `x ∈ (1 / 4, 1]`,
and `y ∈ (1 / 3, 1]`, the normalized 21-node cutoff system has no solution failing at
the root `(0, 0)`. -/
def H3 : Prop :=
  let sc (x y : ℚ) (p : Bool) (d : ℤ) (w : ℚ) : Prop :=
    ∃ a b : ℤ, a + b + (if p then 1 else 0) = d ∧
      let t := if p then w / 2 else w
      4 ^ a * x ≤ t ∧ t < 4 ^ (a + 1) * x ∧ 3 ^ b * y ≤ t ∧ t < 3 ^ (b + 1) * y
  let tg (x y : ℚ) (e : Bool) (v : ℚ) (d : ℤ) (p4 : Bool) : Prop :=
    ∃ a b : ℤ, 4 ^ a * x ≤ v ∧ v < 4 ^ (a + 1) * x ∧ 3 ^ b * y ≤ v ∧ v < 3 ^ (b + 1) * y ∧
      p4 = decide (2 * 4 ^ a * x ≤ v) ∧
      d = a + b + (if 2 * 4 ^ a * x ≤ v ∧ 2 * 3 ^ b * y ≤ v then 1 else 0) -
        (if e = true ∧ (∃ i : ℤ, 4 ^ i * x ≤ 5 * v ∧ 4 * v < 4 ^ i * x) ∧
          (∃ j : ℤ, 2 * 3 ^ j * y ≤ v ∧ 5 * v < 12 * 3 ^ j * y) then 1 else 0)
  let lb (v : ℚ) (q : Bool) (a b : Bool × ℚ) : ℚ :=
    max (3 / 4 * v) (max ((if q = a.1 then 4 else 6) * a.2) ((if q = b.1 then 4 else 6) * b.2))
  let sol (e : Bool) (x y : ℚ) : Prop :=
    ∃ s : ℕ × ℕ → Bool × ℚ,
      (∀ i j, 1 ≤ i + j → i + j ≤ 5 →
        let v : ℚ := 1 / (5 ^ i * 7 ^ j); ∃ d p4, tg x y (if i = 0 then e else true) v d p4 ∧
        3 / 4 * v ≤ (s (i, j)).2 ∧ (s (i, j)).2 ≤ v ∧ sc x y (s (i, j)).1 d (s (i, j)).2 ∧
        (i + j < 5 → let a := s (i + 1, j); let b := s (i, j + 1); let r := s (i, j)
          lb v r.1 a b ≤ r.2 ∧ (∀ w, lb v r.1 a b ≤ w → sc x y r.1 d w → r.2 ≤ w) ∧
          (r.1 ≠ p4 → ∀ w, lb v p4 a b ≤ w → w ≤ v → ¬ sc x y p4 d w))) ∧
      ∃ d p4, tg x y e 1 d p4 ∧ ∀ q w, lb 1 q (s (1, 0)) (s (0, 1)) ≤ w → w ≤ 1 → ¬ sc x y q d w
  ∀ e x y, 1 / 4 < x → x ≤ 1 → 1 / 3 < y → y ≤ 1 → ¬ sol e x y

lemma floor_div_lt_floor {u c : ℚ} (hu : 1 ≤ u) (hc : 2 ≤ c) :
    ⌊u / c⌋₊ < ⌊u⌋₊ := by
  have hu_pos : 0 ≤ u := by linarith
  have hc_pos : 0 < c := by linarith
  have hfl_pos : 1 ≤ ⌊u⌋₊ := Nat.floor_pos.mpr hu
  rw [Nat.floor_lt (div_nonneg hu_pos hc_pos.le)]
  have hlt : u < (⌊u⌋₊ : ℚ) + 1 := Nat.lt_floor_add_one u
  have : u / c < (⌊u⌋₊ : ℚ) := by
    rw [div_lt_iff₀ hc_pos]
    have hfl_q : (1 : ℚ) ≤ (⌊u⌋₊ : ℚ) := by exact_mod_cast hfl_pos
    nlinarith
  exact this

lemma zpow_interval_nat_log {b : ℕ} (hb : 1 < b) {x : ℚ} (hx : 1 ≤ x) :
    (b : ℚ) ^ (Nat.log b ⌊x⌋₊ : ℤ) ≤ x ∧ x < (b : ℚ) ^ ((Nat.log b ⌊x⌋₊ : ℤ) + 1) := by
  have hfl_pos : 0 < ⌊x⌋₊ := Nat.floor_pos.mpr hx
  have hlo : b ^ Nat.log b ⌊x⌋₊ ≤ ⌊x⌋₊ := Nat.pow_log_le_self b hfl_pos.ne'
  have hhi : ⌊x⌋₊ < b ^ (Nat.log b ⌊x⌋₊ + 1) := Nat.lt_pow_succ_log_self hb _
  constructor
  · rw [zpow_natCast]
    exact le_trans (by exact_mod_cast hlo) (Nat.floor_le (by linarith))
  · rw [show (Nat.log b ⌊x⌋₊ : ℤ) + 1 = ((Nat.log b ⌊x⌋₊ + 1 : ℕ) : ℤ) by omega, zpow_natCast]
    exact lt_of_lt_of_le (Nat.lt_floor_add_one x) (by exact_mod_cast hhi)

lemma zpow_unique_eq_nat_log {b : ℕ} (hb : 1 < b) {x : ℚ} (hx : 1 ≤ x) {n : ℤ}
    (hlo : (b : ℚ) ^ n ≤ x) (hhi : x < (b : ℚ) ^ (n + 1)) :
    n = (Nat.log b ⌊x⌋₊ : ℤ) := by
  have hb1 : (1 : ℚ) < (b : ℚ) := by exact_mod_cast hb
  have hpos : (0 : ℚ) < (b : ℚ) := by linarith
  have hnat := zpow_interval_nat_log hb hx
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : n + 1 ≤ (Nat.log b ⌊x⌋₊ : ℤ) := by omega
    have hpow : (b : ℚ) ^ (n + 1) ≤ (b : ℚ) ^ (Nat.log b ⌊x⌋₊ : ℤ) := zpow_le_zpow_right₀ hb1.le hle
    linarith
  · have hle : (Nat.log b ⌊x⌋₊ : ℤ) + 1 ≤ n := by omega
    have hpow : (b : ℚ) ^ ((Nat.log b ⌊x⌋₊ : ℤ) + 1) ≤ (b : ℚ) ^ n := zpow_le_zpow_right₀ hb1.le hle
    linarith

lemma aStar_iff_two_mul_pow4 {u : ℚ} (hu : 1 ≤ u) :
    (Nat.log 2 ⌊u⌋₊ % 2 == 1) = decide (2 * (4 : ℚ) ^ Nat.log 4 ⌊u⌋₊ ≤ u) := by
  set j := Nat.log 4 ⌊u⌋₊
  set m := Nat.log 2 ⌊u⌋₊
  have hfl_pos : 0 < ⌊u⌋₊ := Nat.floor_pos.mpr hu
  have hj_lo : (4 : ℚ) ^ j ≤ u := by
    simpa [zpow_natCast] using (zpow_interval_nat_log (b := 4) (by norm_num) hu).1
  have hj_hi : u < (4 : ℚ) ^ (j + 1) := by
    have h := (zpow_interval_nat_log (b := 4) (by norm_num) hu).2
    rwa [show (j : ℤ) + 1 = ((j + 1 : ℕ) : ℤ) by omega, zpow_natCast] at h
  have hm_lo : 2 ^ m ≤ ⌊u⌋₊ := Nat.pow_log_le_self 2 hfl_pos.ne'
  have hm_hi : ⌊u⌋₊ < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have h4j : 4 ^ j = 2 ^ (2 * j) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  have h2j_le : 2 * j ≤ m := by
    refine Nat.le_log_of_pow_le (by norm_num) ?_
    rw [← h4j]
    exact Nat.pow_log_le_self 4 hfl_pos.ne'
  have hm_lt : m < 2 * j + 2 := by
    refine Nat.log_lt_of_lt_pow hfl_pos.ne' ?_
    have : 2 ^ (2 * j + 2) = 4 ^ (j + 1) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]; ring_nf
    rw [this]
    exact Nat.lt_pow_succ_log_self (by norm_num) _
  have hcases : m = 2 * j ∨ m = 2 * j + 1 := by omega
  have h24 : (2 * (4 : ℚ) ^ j ≤ u) ↔ 2 ^ (2 * j + 1) ≤ ⌊u⌋₊ := by
    rw [Nat.le_floor_iff (by linarith)]
    have hq : ((2 ^ (2 * j + 1) : ℕ) : ℚ) = 2 * (4 : ℚ) ^ j := by
      rw [pow_succ', ← h4j]; push_cast; rfl
    rw [hq]
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq, decide_eq_true_eq, h24]
  rcases hcases with hm | hm
  · rw [hm]
    constructor
    · intro h; omega
    · intro h
      have hlt : ⌊u⌋₊ < 2 ^ (2 * j + 1) := by rwa [hm] at hm_hi
      omega
  · rw [hm]
    constructor
    · intro _; rwa [hm] at hm_lo
    · intro _; omega

lemma hp_mono {q : Bool} {z₁ z₂ : ℚ} (_h1 : 0 ≤ z₁) (hle : z₁ ≤ z₂) :
    (if q then if z₁ < 2 then 0 else Nat.log 4 ⌊z₁ / 2⌋₊ + Nat.log 3 ⌊z₁ / 2⌋₊ + 2
     else if z₁ < 1 then 0 else Nat.log 4 ⌊z₁⌋₊ + Nat.log 3 ⌊z₁⌋₊ + 1) ≤
    (if q then if z₂ < 2 then 0 else Nat.log 4 ⌊z₂ / 2⌋₊ + Nat.log 3 ⌊z₂ / 2⌋₊ + 2
     else if z₂ < 1 then 0 else Nat.log 4 ⌊z₂⌋₊ + Nat.log 3 ⌊z₂⌋₊ + 1) := by
  cases q
  · simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs with h₁ h₂
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · linarith
    · exact Nat.add_le_add
        (Nat.add_le_add (Nat.log_mono_right (Nat.floor_mono hle))
          (Nat.log_mono_right (Nat.floor_mono hle))) le_rfl
  · simp only [↓reduceIte]
    split_ifs with h₁ h₂
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · linarith
    · have hhalf : z₁ / 2 ≤ z₂ / 2 := by linarith
      exact Nat.add_le_add
        (Nat.add_le_add (Nat.log_mono_right (Nat.floor_mono hhalf))
          (Nat.log_mono_right (Nat.floor_mono hhalf))) le_rfl

lemma exists_min_hp {q : Bool} {m u : ℚ} {k : ℕ} (hm : 0 ≤ m)
    (hw : ∃ w, m ≤ w ∧ w ≤ u ∧
      (if q then if w < 2 then 0 else Nat.log 4 ⌊w / 2⌋₊ + Nat.log 3 ⌊w / 2⌋₊ + 2
       else if w < 1 then 0 else Nat.log 4 ⌊w⌋₊ + Nat.log 3 ⌊w⌋₊ + 1) = k) :
    ∃ z, (if q then if z < 2 then 0 else Nat.log 4 ⌊z / 2⌋₊ + Nat.log 3 ⌊z / 2⌋₊ + 2
          else if z < 1 then 0 else Nat.log 4 ⌊z⌋₊ + Nat.log 3 ⌊z⌋₊ + 1) = k ∧
      m ≤ z ∧ z ≤ u ∧
      ∀ w, m ≤ w →
        (if q then if w < 2 then 0 else Nat.log 4 ⌊w / 2⌋₊ + Nat.log 3 ⌊w / 2⌋₊ + 2
         else if w < 1 then 0 else Nat.log 4 ⌊w⌋₊ + Nat.log 3 ⌊w⌋₊ + 1) = k → z ≤ w := by
  let f (z : ℚ) : ℕ :=
    if q then if z < 2 then 0 else Nat.log 4 ⌊z / 2⌋₊ + Nat.log 3 ⌊z / 2⌋₊ + 2
    else if z < 1 then 0 else Nat.log 4 ⌊z⌋₊ + Nat.log 3 ⌊z⌋₊ + 1
  rcases hw with ⟨w0, hm0, hwu0, hfw0⟩
  change f w0 = k at hfw0
  by_cases hfm : f m = k
  · exact ⟨m, hfm, le_rfl, le_trans hm0 hwu0, fun w hmw _ => hmw⟩
  · have hfm_lt : f m < k := by
      have hle : f m ≤ f w0 := hp_mono hm hm0
      rw [hfw0] at hle
      exact lt_of_le_of_ne hle hfm
    have hex_nat : ∃ n : ℕ, f (n : ℚ) = k := ⟨⌊w0⌋₊, by
      have hfl_ge : 0 ≤ (⌊w0⌋₊ : ℚ) := by positivity
      have hfl_le : (⌊w0⌋₊ : ℚ) ≤ w0 := Nat.floor_le (by linarith)
      have hf_ge : f w0 ≤ f (⌊w0⌋₊ : ℚ) := by
        cases q
        · dsimp only [f]
          have hw0_1 : ¬ w0 < 1 := by
            intro hlt
            have h0 : f w0 = 0 := by simp [f, hlt]
            have hfm0 : f m = 0 := by
              have hle : f m ≤ f w0 := hp_mono hm hm0
              omega
            exact hfm (hfm0.trans (h0.symm.trans hfw0))
          have hfl_1 : ¬ (⌊w0⌋₊ : ℚ) < 1 := by
            have : 1 ≤ ⌊w0⌋₊ := Nat.floor_pos.mpr (not_lt.mp hw0_1)
            exact not_lt.mpr (by exact_mod_cast this)
          simp only [hw0_1, hfl_1, ↓reduceIte, Nat.floor_natCast]
          exact le_rfl
        · dsimp only [f]
          have hw0_2 : ¬ w0 < 2 := by
            intro hlt
            have h0 : f w0 = 0 := by simp [f, hlt]
            have hfm0 : f m = 0 := by
              have hle : f m ≤ f w0 := hp_mono hm hm0
              omega
            exact hfm (hfm0.trans (h0.symm.trans hfw0))
          have hfl_2 : ¬ (⌊w0⌋₊ : ℚ) < 2 := by
            have : 2 ≤ ⌊w0⌋₊ := Nat.le_floor (not_lt.mp hw0_2)
            exact not_lt.mpr (by exact_mod_cast this)
          simp only [hw0_2, hfl_2, ↓reduceIte]
          have hfloor_half : ⌊(⌊w0⌋₊ : ℚ) / 2⌋₊ = ⌊w0 / 2⌋₊ := by
            apply le_antisymm
            · exact Nat.floor_mono (by linarith)
            · rw [Nat.le_floor_iff (by positivity)]
              have h1 : 2 * ⌊w0 / 2⌋₊ ≤ ⌊w0⌋₊ := Nat.le_floor (by
                have h2 : (⌊w0 / 2⌋₊ : ℚ) ≤ w0 / 2 := Nat.floor_le (by linarith)
                push_cast; linarith)
              have h1q : ((2 * ⌊w0 / 2⌋₊ : ℕ) : ℚ) ≤ (⌊w0⌋₊ : ℚ) := by exact_mod_cast h1
              push_cast at h1q; linarith
          rw [hfloor_half]
      have hf_le : f (⌊w0⌋₊ : ℚ) ≤ f w0 := hp_mono hfl_ge hfl_le
      rw [hfw0] at hf_le hf_ge
      exact le_antisymm hf_le hf_ge⟩
    let n0 := Nat.find hex_nat
    have hfn0 : f (n0 : ℚ) = k := Nat.find_spec hex_nat
    have hmin_n0 : ∀ w : ℚ, 0 ≤ w → f w = k → (n0 : ℚ) ≤ w := by
      intro w hw0 hfw
      have hfn : f (⌊w⌋₊ : ℚ) = k := by
        have hfl_ge : 0 ≤ (⌊w⌋₊ : ℚ) := by positivity
        have hfl_le : (⌊w⌋₊ : ℚ) ≤ w := Nat.floor_le hw0
        have hf_ge : f w ≤ f (⌊w⌋₊ : ℚ) := by
          cases q
          · dsimp only [f]
            by_cases hw1 : w < 1
            · have : ⌊w⌋₊ = 0 := Nat.floor_eq_zero.mpr hw1
              simp [hw1, this]
            · have hfl_1 : ¬ (⌊w⌋₊ : ℚ) < 1 := by
                have : 1 ≤ ⌊w⌋₊ := Nat.floor_pos.mpr (not_lt.mp hw1)
                exact not_lt.mpr (by exact_mod_cast this)
              simp only [hw1, hfl_1, ↓reduceIte, Nat.floor_natCast]
              exact le_rfl
          · dsimp only [f]
            by_cases hw2 : w < 2
            · have hlt : ⌊w⌋₊ < 2 := (Nat.floor_lt hw0).mpr (by exact_mod_cast hw2)
              have hltq : (⌊w⌋₊ : ℚ) < 2 := by exact_mod_cast hlt
              simp [hw2, hltq]
            · have hfl_2 : ¬ (⌊w⌋₊ : ℚ) < 2 := by
                have : 2 ≤ ⌊w⌋₊ := Nat.le_floor (not_lt.mp hw2)
                exact not_lt.mpr (by exact_mod_cast this)
              simp only [hw2, hfl_2, ↓reduceIte]
              have hfloor_half : ⌊(⌊w⌋₊ : ℚ) / 2⌋₊ = ⌊w / 2⌋₊ := by
                apply le_antisymm
                · exact Nat.floor_mono (by linarith)
                · rw [Nat.le_floor_iff (by positivity)]
                  have h1 : 2 * ⌊w / 2⌋₊ ≤ ⌊w⌋₊ := Nat.le_floor (by
                    have h2 : (⌊w / 2⌋₊ : ℚ) ≤ w / 2 := Nat.floor_le (by linarith)
                    push_cast; linarith)
                  have h1q : ((2 * ⌊w / 2⌋₊ : ℕ) : ℚ) ≤ (⌊w⌋₊ : ℚ) := by exact_mod_cast h1
                  push_cast at h1q; linarith
              rw [hfloor_half]
        have hf_le : f (⌊w⌋₊ : ℚ) ≤ f w := hp_mono hfl_ge hfl_le
        rw [hfw] at hf_le hf_ge
        exact le_antisymm hf_le hf_ge
      have hle_n : n0 ≤ ⌊w⌋₊ := Nat.find_min' hex_nat hfn
      exact le_trans (by exact_mod_cast hle_n) (Nat.floor_le hw0)
    have hn0_le_w0 : (n0 : ℚ) ≤ w0 := hmin_n0 w0 (by linarith) hfw0
    have hm_le_n0 : m ≤ (n0 : ℚ) := by
      by_contra hlt
      push Not at hlt
      have hle' : f (n0 : ℚ) ≤ f m := hp_mono (q := q) (by positivity : 0 ≤ (n0 : ℚ)) hlt.le
      rw [hfn0] at hle'
      omega
    exact ⟨(n0 : ℚ), hfn0, hm_le_n0, le_trans hn0_le_w0 hwu0,
      fun w hmw hfw => hmin_n0 w (le_trans hm hmw) hfw⟩

lemma zpow_sc_le {b u v c : ℚ} (hb : b ≠ 0) (hu : 0 < u) (k : ℕ) (a : ℤ) :
    c * b ^ a * (b ^ k / u) ≤ v ↔ c * b ^ (a + (k : ℤ)) ≤ u * v := by
  have heq : c * b ^ a * (b ^ k / u) = c * b ^ (a + (k : ℤ)) / u := by
    rw [zpow_add₀ hb, zpow_natCast]; ring
  rw [heq, div_le_iff₀ hu, mul_comm v u]

lemma zpow_sc_lt {b u v c : ℚ} (hb : b ≠ 0) (hu : 0 < u) (k : ℕ) (a : ℤ) :
    c * b ^ a * (b ^ k / u) < v ↔ c * b ^ (a + (k : ℤ)) < u * v := by
  have heq : c * b ^ a * (b ^ k / u) = c * b ^ (a + (k : ℤ)) / u := by
    rw [zpow_add₀ hb, zpow_natCast]; ring
  rw [heq, div_lt_iff₀ hu, mul_comm v u]

lemma zpow_sc_le' {b u v c : ℚ} (hb : b ≠ 0) (hu : 0 < u) (k : ℕ) (a : ℤ) :
    v ≤ c * b ^ a * (b ^ k / u) ↔ u * v ≤ c * b ^ (a + (k : ℤ)) := by
  have heq : c * b ^ a * (b ^ k / u) = c * b ^ (a + (k : ℤ)) / u := by
    rw [zpow_add₀ hb, zpow_natCast]; ring
  rw [heq, le_div_iff₀ hu, mul_comm v u]

lemma zpow_sc_lt' {b u v c : ℚ} (hb : b ≠ 0) (hu : 0 < u) (k : ℕ) (a : ℤ) :
    v < c * b ^ a * (b ^ k / u) ↔ u * v < c * b ^ (a + (k : ℤ)) := by
  have heq : c * b ^ a * (b ^ k / u) = c * b ^ (a + (k : ℤ)) / u := by
    rw [zpow_add₀ hb, zpow_natCast]; ring
  rw [heq, lt_div_iff₀ hu, mul_comm v u]

theorem main : H1 → H2 → H3 → OMA.R_Erdos1062_erdos_1062_parts_ii_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3
  let hp (p : Bool) (z : ℚ) : ℕ :=
    if p then if z < 2 then 0 else Nat.log 4 ⌊z / 2⌋₊ + Nat.log 3 ⌊z / 2⌋₊ + 2
    else if z < 1 then 0 else Nat.log 4 ⌊z⌋₊ + Nat.log 3 ⌊z⌋₊ + 1
  let kE (e : Bool) (u : ℚ) : ℕ :=
    let j := Nat.log 4 ⌊u⌋₊; let b := Nat.log 3 ⌊u⌋₊; let c := Nat.log 3 ⌊u / 2⌋₊
    1 + j + b + (if 2 * (4 ^ j : ℚ) ≤ u ∧ 2 * (3 ^ b : ℚ) ≤ u then 1 else 0) -
      (if e = true ∧ 2 ≤ u ∧ 2 * (3 ^ c : ℚ) ≤ u ∧ 5 * u < 12 * (3 ^ c : ℚ) ∧
        4 * u < (4 ^ Nat.log 4 ⌊5 * u⌋₊ : ℚ) then 1 else 0)
  let ok (e : Bool) (u : ℚ) (a b : Bool × ℚ) (q : Bool) (z : ℚ) : Prop :=
    let m := max (3 / 4 * u) (max ((if q = a.1 then 4 else 6) * a.2) ((if q = b.1 then 4 else 6) * b.2))
    hp q z = kE e u ∧ m ≤ z ∧ z ≤ u ∧ ∀ w, m ≤ w → hp q w = kE e u → z ≤ w
  let st (e : Bool) (u : ℚ) (a b r : Bool × ℚ) : Prop :=
    let pr := Nat.log 2 ⌊u⌋₊ % 2 == 1
    (r.1 = pr ∧ ok e u a b pr r.2) ∨ (r.1 = !pr ∧ ok e u a b (!pr) r.2 ∧ ∀ w, ¬ ok e u a b pr w)
  let sc (x y : ℚ) (p : Bool) (d : ℤ) (w : ℚ) : Prop :=
    ∃ a b : ℤ, a + b + (if p then 1 else 0) = d ∧
      let t := if p then w / 2 else w
      4 ^ a * x ≤ t ∧ t < 4 ^ (a + 1) * x ∧ 3 ^ b * y ≤ t ∧ t < 3 ^ (b + 1) * y
  let tg (x y : ℚ) (e : Bool) (v : ℚ) (d : ℤ) (p4 : Bool) : Prop :=
    ∃ a b : ℤ, 4 ^ a * x ≤ v ∧ v < 4 ^ (a + 1) * x ∧ 3 ^ b * y ≤ v ∧ v < 3 ^ (b + 1) * y ∧
      p4 = decide (2 * 4 ^ a * x ≤ v) ∧
      d = a + b + (if 2 * 4 ^ a * x ≤ v ∧ 2 * 3 ^ b * y ≤ v then 1 else 0) -
        (if e = true ∧ (∃ i : ℤ, 4 ^ i * x ≤ 5 * v ∧ 4 * v < 4 ^ i * x) ∧
          (∃ j : ℤ, 2 * 3 ^ j * y ≤ v ∧ 5 * v < 12 * 3 ^ j * y) then 1 else 0)
  let lb (v : ℚ) (q : Bool) (a b : Bool × ℚ) : ℚ :=
    max (3 / 4 * v) (max ((if q = a.1 then 4 else 6) * a.2) ((if q = b.1 then 4 else 6) * b.2))
  let sol (e : Bool) (x y : ℚ) : Prop :=
    ∃ s : ℕ × ℕ → Bool × ℚ,
      (∀ i j, 1 ≤ i + j → i + j ≤ 5 →
        let v : ℚ := 1 / (5 ^ i * 7 ^ j); ∃ d p4, tg x y (if i = 0 then e else true) v d p4 ∧
        3 / 4 * v ≤ (s (i, j)).2 ∧ (s (i, j)).2 ≤ v ∧ sc x y (s (i, j)).1 d (s (i, j)).2 ∧
        (i + j < 5 → let a := s (i + 1, j); let b := s (i, j + 1); let r := s (i, j)
          lb v r.1 a b ≤ r.2 ∧ (∀ w, lb v r.1 a b ≤ w → sc x y r.1 d w → r.2 ≤ w) ∧
          (r.1 ≠ p4 → ∀ w, lb v p4 a b ≤ w → w ≤ v → ¬ sc x y p4 d w))) ∧
      ∃ d p4, tg x y e 1 d p4 ∧ ∀ q w, lb 1 q (s (1, 0)) (s (0, 1)) ≤ w → w ≤ 1 → ¬ sc x y q d w
  change ∃ s : Bool → ℚ → Bool × ℚ, ∀ e u, 1 ≤ u → u < 2 * 7 ^ 7 →
    st e u (if u < 5 then (false, 0) else s true (u / 5))
      (if u < 7 then (false, 0) else s e (u / 7)) (s e u) at h2
  change ∀ e x y, 1 / 4 < x → x ≤ 1 → 1 / 3 < y → y ≤ 1 → ¬ sol e x y at h3
  have hst_uniq : ∀ {e u a b r₁ r₂}, st e u a b r₁ → st e u a b r₂ → r₁ = r₂ := by
    intro e u a b r₁ r₂ hr₁ hr₂
    have hok_uniq : ∀ {q z₁ z₂}, ok e u a b q z₁ → ok e u a b q z₂ → z₁ = z₂ := by
      intro q z₁ z₂ hz₁ hz₂
      exact le_antisymm (hz₁.2.2.2 z₂ hz₂.2.1 hz₂.1) (hz₂.2.2.2 z₁ hz₁.2.1 hz₁.1)
    rcases hr₁ with ⟨hp₁, ho₁⟩ | ⟨hp₁, ho₁, hn₁⟩ <;>
    rcases hr₂ with ⟨hp₂, ho₂⟩ | ⟨hp₂, ho₂, hn₂⟩
    · exact Prod.ext (hp₁.trans hp₂.symm) (hok_uniq ho₁ ho₂)
    · exact absurd ho₁ (hn₂ r₁.2)
    · exact absurd ho₂ (hn₁ r₂.2)
    · exact Prod.ext (hp₁.trans hp₂.symm) (hok_uniq ho₁ ho₂)
  have h_scale_tg : ∀ {e : Bool} {u v : ℚ} {k4 k3 : ℕ}, 2 ≤ u * v →
      let x := (4 : ℚ) ^ k4 / u
      let y := (3 : ℚ) ^ k3 / u
      0 < u →
      let d : ℤ := (kE e (u * v) : ℤ) - 1 - (k4 : ℤ) - (k3 : ℤ)
      let p4 : Bool := Nat.log 2 ⌊u * v⌋₊ % 2 == 1
      tg x y e v d p4 := by
    intro e u v k4 k3 huv2 x y hu_pos d p4
    have huv1 : 1 ≤ u * v := by linarith
    have hj_nat := zpow_interval_nat_log (b := 4) (by norm_num) huv1
    have hb_nat := zpow_interval_nat_log (b := 3) (by norm_num) huv1
    set j := Nat.log 4 ⌊u * v⌋₊
    set b := Nat.log 3 ⌊u * v⌋₊
    set a0 : ℤ := (j : ℤ) - (k4 : ℤ)
    set b0 : ℤ := (b : ℤ) - (k3 : ℤ)
    refine ⟨a0, b0, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h := (zpow_sc_le (b := 4) (u := u) (v := v) (c := 1) (by norm_num) hu_pos k4 a0).mpr
        (by rw [one_mul, show a0 + (k4 : ℤ) = (j : ℤ) by omega]; exact hj_nat.1)
      simpa only [one_mul] using h
    · have h := (zpow_sc_lt' (b := 4) (u := u) (v := v) (c := 1) (by norm_num) hu_pos k4 (a0 + 1)).mpr
        (by rw [one_mul, show a0 + 1 + (k4 : ℤ) = (j : ℤ) + 1 by omega]; exact hj_nat.2)
      simpa only [one_mul] using h
    · have h := (zpow_sc_le (b := 3) (u := u) (v := v) (c := 1) (by norm_num) hu_pos k3 b0).mpr
        (by rw [one_mul, show b0 + (k3 : ℤ) = (b : ℤ) by omega]; exact hb_nat.1)
      simpa only [one_mul] using h
    · have h := (zpow_sc_lt' (b := 3) (u := u) (v := v) (c := 1) (by norm_num) hu_pos k3 (b0 + 1)).mpr
        (by rw [one_mul, show b0 + 1 + (k3 : ℤ) = (b : ℤ) + 1 by omega]; exact hb_nat.2)
      simpa only [one_mul] using h
    · show (Nat.log 2 ⌊u * v⌋₊ % 2 == 1) = decide (2 * (4 : ℚ) ^ a0 * ((4 : ℚ) ^ k4 / u) ≤ v)
      rw [aStar_iff_two_mul_pow4 huv1]
      have h4 := zpow_sc_le (b := 4) (u := u) (v := v) (c := 2) (by norm_num) hu_pos k4 a0
      rw [show a0 + (k4 : ℤ) = (j : ℤ) by omega, zpow_natCast] at h4
      rw [show decide (2 * (4 : ℚ) ^ j ≤ u * v) = decide (2 * (4 : ℚ) ^ a0 * ((4 : ℚ) ^ k4 / u) ≤ v) from
        decide_eq_decide.mpr h4.symm]
    · have h4eq := zpow_sc_le (b := 4) (u := u) (v := v) (c := 2) (by norm_num) hu_pos k4 a0
      rw [show a0 + (k4 : ℤ) = (j : ℤ) by omega, zpow_natCast] at h4eq
      have h3eq := zpow_sc_le (b := 3) (u := u) (v := v) (c := 2) (by norm_num) hu_pos k3 b0
      rw [show b0 + (k3 : ℤ) = (b : ℤ) by omega, zpow_natCast] at h3eq
      have he1 : (2 * (4 : ℚ) ^ a0 * x ≤ v ∧ 2 * (3 : ℚ) ^ b0 * y ≤ v) ↔
          (2 * (4 : ℚ) ^ j ≤ u * v ∧ 2 * (3 : ℚ) ^ b ≤ u * v) := and_congr h4eq h3eq
      have he4B : (∃ i : ℤ, (4 : ℚ) ^ i * x ≤ 5 * v ∧ 4 * v < (4 : ℚ) ^ i * x) ↔
          4 * (u * v) < (4 : ℚ) ^ Nat.log 4 ⌊5 * (u * v)⌋₊ := by
        have h5_ge1 : 1 ≤ 5 * (u * v) := by linarith
        have h5n := zpow_interval_nat_log (b := 4) (by norm_num) h5_ge1
        set jB := Nat.log 4 ⌊5 * (u * v)⌋₊
        constructor
        · rintro ⟨i, hi1, hi2⟩
          have h1 : (4 : ℚ) ^ (i + (k4 : ℤ)) ≤ 5 * (u * v) := by
            have := (zpow_sc_le (b := 4) (u := u) (v := 5 * v) (c := 1) (by norm_num) hu_pos k4 i).mp
              (by simpa only [one_mul] using hi1)
            linarith
          have h2 : 4 * (u * v) < (4 : ℚ) ^ (i + (k4 : ℤ)) := by
            have := (zpow_sc_lt' (b := 4) (u := u) (v := 4 * v) (c := 1) (by norm_num) hu_pos k4 i).mp
              (by simpa only [one_mul] using hi2)
            linarith
          have h3 : 5 * (u * v) < (4 : ℚ) ^ ((i + (k4 : ℤ)) + 1) := by
            rw [zpow_add_one₀ (by norm_num : (4 : ℚ) ≠ 0)]
            have : (0 : ℚ) < (4 : ℚ) ^ (i + (k4 : ℤ)) := by positivity
            linarith
          have heq : i + (k4 : ℤ) = (jB : ℤ) := zpow_unique_eq_nat_log (by norm_num) h5_ge1 h1 h3
          rw [heq, zpow_natCast] at h2; exact h2
        · intro hlt
          refine ⟨(jB : ℤ) - (k4 : ℤ), ?_, ?_⟩
          · have h := (zpow_sc_le (b := 4) (u := u) (v := 5 * v) (c := 1) (by norm_num) hu_pos k4
              ((jB : ℤ) - (k4 : ℤ))).mpr (by
                rw [one_mul, show (jB : ℤ) - (k4 : ℤ) + (k4 : ℤ) = (jB : ℤ) by omega]
                linarith [show (4 : ℚ) ^ (jB : ℤ) ≤ 5 * (u * v) from h5n.1])
            simpa only [one_mul] using h
          · have h := (zpow_sc_lt' (b := 4) (u := u) (v := 4 * v) (c := 1) (by norm_num) hu_pos k4
              ((jB : ℤ) - (k4 : ℤ))).mpr (by
                rw [one_mul, show (jB : ℤ) - (k4 : ℤ) + (k4 : ℤ) = (jB : ℤ) by omega, zpow_natCast]; linarith)
            simpa only [one_mul] using h
      have he3B : (∃ j' : ℤ, 2 * (3 : ℚ) ^ j' * y ≤ v ∧ 5 * v < 12 * (3 : ℚ) ^ j' * y) ↔
          (2 * (3 : ℚ) ^ Nat.log 3 ⌊u * v / 2⌋₊ ≤ u * v ∧
           5 * (u * v) < 12 * (3 : ℚ) ^ Nat.log 3 ⌊u * v / 2⌋₊) := by
        have hh_ge1 : 1 ≤ u * v / 2 := by linarith
        have hhn := zpow_interval_nat_log (b := 3) (by norm_num) hh_ge1
        set c := Nat.log 3 ⌊u * v / 2⌋₊
        constructor
        · rintro ⟨j', hj1, hj2⟩
          have h1 := (zpow_sc_le (b := 3) (u := u) (v := v) (c := 2) (by norm_num) hu_pos k3 j').mp hj1
          have h2 : 5 * (u * v) < 12 * (3 : ℚ) ^ (j' + (k3 : ℤ)) := by
            have := (zpow_sc_lt' (b := 3) (u := u) (v := 5 * v) (c := 12) (by norm_num) hu_pos k3 j').mp hj2
            linarith
          have hlo : (3 : ℚ) ^ (j' + (k3 : ℤ)) ≤ u * v / 2 := by linarith
          have hhi : u * v / 2 < (3 : ℚ) ^ ((j' + (k3 : ℤ)) + 1) := by
            rw [zpow_add_one₀ (by norm_num : (3 : ℚ) ≠ 0)]
            have : (0 : ℚ) < (3 : ℚ) ^ (j' + (k3 : ℤ)) := by positivity
            linarith
          have heq : j' + (k3 : ℤ) = (c : ℤ) := zpow_unique_eq_nat_log (by norm_num) hh_ge1 hlo hhi
          rw [heq, zpow_natCast] at h1 h2; exact ⟨h1, h2⟩
        · rintro ⟨hc1, hc2⟩
          refine ⟨(c : ℤ) - (k3 : ℤ), ?_, ?_⟩
          · exact (zpow_sc_le (b := 3) (u := u) (v := v) (c := 2) (by norm_num) hu_pos k3
              ((c : ℤ) - (k3 : ℤ))).mpr (by
                rw [show (c : ℤ) - (k3 : ℤ) + (k3 : ℤ) = (c : ℤ) by omega, zpow_natCast]; exact hc1)
          · exact (zpow_sc_lt' (b := 3) (u := u) (v := 5 * v) (c := 12) (by norm_num) hu_pos k3
              ((c : ℤ) - (k3 : ℤ))).mpr (by
                rw [show (c : ℤ) - (k3 : ℤ) + (k3 : ℤ) = (c : ℤ) by omega, zpow_natCast]; linarith)
      have hB_iff : (e = true ∧ (∃ i : ℤ, (4 : ℚ) ^ i * x ≤ 5 * v ∧ 4 * v < (4 : ℚ) ^ i * x) ∧
            (∃ j' : ℤ, 2 * (3 : ℚ) ^ j' * y ≤ v ∧ 5 * v < 12 * (3 : ℚ) ^ j' * y)) ↔
          (e = true ∧ 2 ≤ u * v ∧ 2 * (3 : ℚ) ^ Nat.log 3 ⌊u * v / 2⌋₊ ≤ u * v ∧
            5 * (u * v) < 12 * (3 : ℚ) ^ Nat.log 3 ⌊u * v / 2⌋₊ ∧
            4 * (u * v) < (4 : ℚ) ^ Nat.log 4 ⌊5 * (u * v)⌋₊) := by
        rw [he4B, he3B]
        constructor
        · rintro ⟨he, h4, h3a, h3b⟩; exact ⟨he, huv2, h3a, h3b, h4⟩
        · rintro ⟨he, _, h3a, h3b, h4⟩; exact ⟨he, h4, h3a, h3b⟩
      simp only [d, kE]
      have hsub_ge : (if e = true ∧ 2 ≤ u * v ∧ 2 * (3 : ℚ) ^ Nat.log 3 ⌊u * v / 2⌋₊ ≤ u * v ∧
          5 * (u * v) < 12 * (3 : ℚ) ^ Nat.log 3 ⌊u * v / 2⌋₊ ∧
          4 * (u * v) < (4 : ℚ) ^ Nat.log 4 ⌊5 * (u * v)⌋₊ then (1 : ℕ) else 0) ≤
          1 + j + b + (if 2 * (4 : ℚ) ^ j ≤ u * v ∧ 2 * (3 : ℚ) ^ b ≤ u * v then 1 else 0) := by
        split_ifs <;> omega
      rw [Nat.cast_sub hsub_ge]
      have hite1 : (if 2 * (4 : ℚ) ^ a0 * x ≤ v ∧ 2 * (3 : ℚ) ^ b0 * y ≤ v then (1 : ℤ) else 0) =
          (if 2 * (4 : ℚ) ^ j ≤ u * v ∧ 2 * (3 : ℚ) ^ b ≤ u * v then (1 : ℤ) else 0) := by
        by_cases h : 2 * (4 : ℚ) ^ j ≤ u * v ∧ 2 * (3 : ℚ) ^ b ≤ u * v
        · rw [if_pos (he1.mpr h), if_pos h]
        · rw [if_neg (fun h' => h (he1.mp h')), if_neg h]
      have hite2 : (if e = true ∧ (∃ i : ℤ, (4 : ℚ) ^ i * x ≤ 5 * v ∧ 4 * v < (4 : ℚ) ^ i * x) ∧
          (∃ j' : ℤ, 2 * (3 : ℚ) ^ j' * y ≤ v ∧ 5 * v < 12 * (3 : ℚ) ^ j' * y) then (1 : ℤ) else 0) =
          (if e = true ∧ 2 ≤ u * v ∧ 2 * (3 : ℚ) ^ Nat.log 3 ⌊u * v / 2⌋₊ ≤ u * v ∧
            5 * (u * v) < 12 * (3 : ℚ) ^ Nat.log 3 ⌊u * v / 2⌋₊ ∧
            4 * (u * v) < (4 : ℚ) ^ Nat.log 4 ⌊5 * (u * v)⌋₊ then (1 : ℤ) else 0) := by
        by_cases h : e = true ∧ 2 ≤ u * v ∧ 2 * (3 : ℚ) ^ Nat.log 3 ⌊u * v / 2⌋₊ ≤ u * v ∧
            5 * (u * v) < 12 * (3 : ℚ) ^ Nat.log 3 ⌊u * v / 2⌋₊ ∧
            4 * (u * v) < (4 : ℚ) ^ Nat.log 4 ⌊5 * (u * v)⌋₊
        · rw [if_pos (hB_iff.mpr h), if_pos h]
        · rw [if_neg (fun h' => h (hB_iff.mp h')), if_neg h]
      rw [hite1, hite2]
      push_cast
      omega
  have h_scale_sc : ∀ {e : Bool} {u v w : ℚ} {k4 k3 : ℕ} {q : Bool}, 2 ≤ u * v → 2 ≤ u * w →
      0 < u →
      (sc ((4 : ℚ) ^ k4 / u) ((3 : ℚ) ^ k3 / u) q ((kE e (u * v) : ℤ) - 1 - (k4 : ℤ) - (k3 : ℤ)) w ↔
      hp q (u * w) = kE e (u * v)) := by
    intro e u v w k4 k3 q huv2 huw2 hu_pos
    cases q
    · have huw1 : 1 ≤ u * w := by linarith
      have h4 := zpow_interval_nat_log (b := 4) (by norm_num) huw1
      have h3 := zpow_interval_nat_log (b := 3) (by norm_num) huw1
      have hhp : hp false (u * w) = Nat.log 4 ⌊u * w⌋₊ + Nat.log 3 ⌊u * w⌋₊ + 1 := by
        simp only [hp, Bool.false_eq_true, ↓reduceIte, not_lt.mpr huw1]
      rw [hhp]
      constructor
      · rintro ⟨a, b, hab, ha1, ha2, hb1, hb2⟩
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hab ha1 ha2 hb1 hb2
        have h4a := (zpow_sc_le (b := 4) (u := u) (v := w) (c := 1) (by norm_num) hu_pos k4 a).mp
          (by simpa only [one_mul] using ha1)
        have h4b := (zpow_sc_lt' (b := 4) (u := u) (v := w) (c := 1) (by norm_num) hu_pos k4 (a + 1)).mp
          (by simpa only [one_mul] using ha2)
        have h3a := (zpow_sc_le (b := 3) (u := u) (v := w) (c := 1) (by norm_num) hu_pos k3 b).mp
          (by simpa only [one_mul] using hb1)
        have h3b := (zpow_sc_lt' (b := 3) (u := u) (v := w) (c := 1) (by norm_num) hu_pos k3 (b + 1)).mp
          (by simpa only [one_mul] using hb2)
        rw [one_mul] at h4a h4b h3a h3b
        have haeq : a + (k4 : ℤ) = (Nat.log 4 ⌊u * w⌋₊ : ℤ) :=
          zpow_unique_eq_nat_log (b := 4) (by norm_num) huw1 h4a (by rwa [add_right_comm])
        have hbeq : b + (k3 : ℤ) = (Nat.log 3 ⌊u * w⌋₊ : ℤ) :=
          zpow_unique_eq_nat_log (b := 3) (by norm_num) huw1 h3a (by rwa [add_right_comm])
        have hsum : (Nat.log 4 ⌊u * w⌋₊ : ℤ) + (Nat.log 3 ⌊u * w⌋₊ : ℤ) = (kE e (u * v) : ℤ) - 1 := by
          linarith
        have hnat : Nat.log 4 ⌊u * w⌋₊ + Nat.log 3 ⌊u * w⌋₊ + 1 = kE e (u * v) := by omega
        convert hnat
      · intro heq
        have hnat : (Nat.log 4 ⌊u * w⌋₊ : ℤ) + (Nat.log 3 ⌊u * w⌋₊ : ℤ) + 1 = (kE e (u * v) : ℤ) := by
          convert congrArg (fun n : ℕ => (n : ℤ)) heq using 1 <;> push_cast <;> ring
        refine ⟨(Nat.log 4 ⌊u * w⌋₊ : ℤ) - (k4 : ℤ), (Nat.log 3 ⌊u * w⌋₊ : ℤ) - (k3 : ℤ),
          by simp only [Bool.false_eq_true, ↓reduceIte, add_zero]; linarith, ?_, ?_, ?_, ?_⟩
        · simpa only [Bool.false_eq_true, ↓reduceIte, one_mul] using
            (zpow_sc_le (b := 4) (u := u) (v := w) (c := 1) (by norm_num) hu_pos k4
              ((Nat.log 4 ⌊u * w⌋₊ : ℤ) - (k4 : ℤ))).mpr (by
              rw [one_mul, show (Nat.log 4 ⌊u * w⌋₊ : ℤ) - (k4 : ℤ) + (k4 : ℤ) =
                (Nat.log 4 ⌊u * w⌋₊ : ℤ) by omega]; exact h4.1)
        · simpa only [Bool.false_eq_true, ↓reduceIte, one_mul] using
            (zpow_sc_lt' (b := 4) (u := u) (v := w) (c := 1) (by norm_num) hu_pos k4
              ((Nat.log 4 ⌊u * w⌋₊ : ℤ) - (k4 : ℤ) + 1)).mpr (by
              rw [one_mul, show (Nat.log 4 ⌊u * w⌋₊ : ℤ) - (k4 : ℤ) + 1 + (k4 : ℤ) =
                (Nat.log 4 ⌊u * w⌋₊ : ℤ) + 1 by omega]; exact h4.2)
        · simpa only [Bool.false_eq_true, ↓reduceIte, one_mul] using
            (zpow_sc_le (b := 3) (u := u) (v := w) (c := 1) (by norm_num) hu_pos k3
              ((Nat.log 3 ⌊u * w⌋₊ : ℤ) - (k3 : ℤ))).mpr (by
              rw [one_mul, show (Nat.log 3 ⌊u * w⌋₊ : ℤ) - (k3 : ℤ) + (k3 : ℤ) =
                (Nat.log 3 ⌊u * w⌋₊ : ℤ) by omega]; exact h3.1)
        · simpa only [Bool.false_eq_true, ↓reduceIte, one_mul] using
            (zpow_sc_lt' (b := 3) (u := u) (v := w) (c := 1) (by norm_num) hu_pos k3
              ((Nat.log 3 ⌊u * w⌋₊ : ℤ) - (k3 : ℤ) + 1)).mpr (by
              rw [one_mul, show (Nat.log 3 ⌊u * w⌋₊ : ℤ) - (k3 : ℤ) + 1 + (k3 : ℤ) =
                (Nat.log 3 ⌊u * w⌋₊ : ℤ) + 1 by omega]; exact h3.2)
    · have hh1 : 1 ≤ u * w / 2 := by linarith
      have h4 := zpow_interval_nat_log (b := 4) (by norm_num) hh1
      have h3 := zpow_interval_nat_log (b := 3) (by norm_num) hh1
      have hhp : hp true (u * w) = Nat.log 4 ⌊u * w / 2⌋₊ + Nat.log 3 ⌊u * w / 2⌋₊ + 2 := by
        simp only [hp, ↓reduceIte, not_lt.mpr huw2]
      rw [hhp]
      constructor
      · rintro ⟨a, b, hab, ha1, ha2, hb1, hb2⟩
        simp only [↓reduceIte] at hab ha1 ha2 hb1 hb2
        have h4a := (zpow_sc_le (b := 4) (u := u) (v := w / 2) (c := 1) (by norm_num) hu_pos k4 a).mp
          (by simpa only [one_mul] using ha1)
        have h4b := (zpow_sc_lt' (b := 4) (u := u) (v := w / 2) (c := 1) (by norm_num) hu_pos k4 (a + 1)).mp
          (by simpa only [one_mul] using ha2)
        have h3a := (zpow_sc_le (b := 3) (u := u) (v := w / 2) (c := 1) (by norm_num) hu_pos k3 b).mp
          (by simpa only [one_mul] using hb1)
        have h3b := (zpow_sc_lt' (b := 3) (u := u) (v := w / 2) (c := 1) (by norm_num) hu_pos k3 (b + 1)).mp
          (by simpa only [one_mul] using hb2)
        rw [one_mul, ← mul_div_assoc] at h4a h4b h3a h3b
        have haeq : a + (k4 : ℤ) = (Nat.log 4 ⌊u * w / 2⌋₊ : ℤ) :=
          zpow_unique_eq_nat_log (b := 4) (by norm_num) hh1 h4a (by rwa [add_right_comm])
        have hbeq : b + (k3 : ℤ) = (Nat.log 3 ⌊u * w / 2⌋₊ : ℤ) :=
          zpow_unique_eq_nat_log (b := 3) (by norm_num) hh1 h3a (by rwa [add_right_comm])
        have hsum : (Nat.log 4 ⌊u * w / 2⌋₊ : ℤ) + (Nat.log 3 ⌊u * w / 2⌋₊ : ℤ) + 1 =
            (kE e (u * v) : ℤ) - 1 := by linarith
        have hnat : Nat.log 4 ⌊u * w / 2⌋₊ + Nat.log 3 ⌊u * w / 2⌋₊ + 2 = kE e (u * v) := by omega
        convert hnat
      · intro heq
        have hnat : (Nat.log 4 ⌊u * w / 2⌋₊ : ℤ) + (Nat.log 3 ⌊u * w / 2⌋₊ : ℤ) + 2 =
            (kE e (u * v) : ℤ) := by
          convert congrArg (fun n : ℕ => (n : ℤ)) heq using 1 <;> push_cast <;> ring
        refine ⟨(Nat.log 4 ⌊u * w / 2⌋₊ : ℤ) - (k4 : ℤ), (Nat.log 3 ⌊u * w / 2⌋₊ : ℤ) - (k3 : ℤ),
          by simp only [↓reduceIte]; linarith, ?_, ?_, ?_, ?_⟩
        · simpa only [↓reduceIte, one_mul] using
            (zpow_sc_le (b := 4) (u := u) (v := w / 2) (c := 1) (by norm_num) hu_pos k4
              ((Nat.log 4 ⌊u * w / 2⌋₊ : ℤ) - (k4 : ℤ))).mpr (by
              rw [one_mul, ← mul_div_assoc, show (Nat.log 4 ⌊u * w / 2⌋₊ : ℤ) - (k4 : ℤ) + (k4 : ℤ) =
                (Nat.log 4 ⌊u * w / 2⌋₊ : ℤ) by omega]; exact h4.1)
        · simpa only [↓reduceIte, one_mul] using
            (zpow_sc_lt' (b := 4) (u := u) (v := w / 2) (c := 1) (by norm_num) hu_pos k4
              ((Nat.log 4 ⌊u * w / 2⌋₊ : ℤ) - (k4 : ℤ) + 1)).mpr (by
              rw [one_mul, ← mul_div_assoc, show (Nat.log 4 ⌊u * w / 2⌋₊ : ℤ) - (k4 : ℤ) + 1 + (k4 : ℤ) =
                (Nat.log 4 ⌊u * w / 2⌋₊ : ℤ) + 1 by omega]; exact h4.2)
        · simpa only [↓reduceIte, one_mul] using
            (zpow_sc_le (b := 3) (u := u) (v := w / 2) (c := 1) (by norm_num) hu_pos k3
              ((Nat.log 3 ⌊u * w / 2⌋₊ : ℤ) - (k3 : ℤ))).mpr (by
              rw [one_mul, ← mul_div_assoc, show (Nat.log 3 ⌊u * w / 2⌋₊ : ℤ) - (k3 : ℤ) + (k3 : ℤ) =
                (Nat.log 3 ⌊u * w / 2⌋₊ : ℤ) by omega]; exact h3.1)
        · simpa only [↓reduceIte, one_mul] using
            (zpow_sc_lt' (b := 3) (u := u) (v := w / 2) (c := 1) (by norm_num) hu_pos k3
              ((Nat.log 3 ⌊u * w / 2⌋₊ : ℤ) - (k3 : ℤ) + 1)).mpr (by
              rw [one_mul, ← mul_div_assoc, show (Nat.log 3 ⌊u * w / 2⌋₊ : ℤ) - (k3 : ℤ) + 1 + (k3 : ℤ) =
                (Nat.log 3 ⌊u * w / 2⌋₊ : ℤ) + 1 by omega]; exact h3.2)
  have h_exists_on : ∀ N : ℕ, ∃ s : Bool → ℚ → Bool × ℚ,
      ∀ e u, 1 ≤ u → ⌊u⌋₊ ≤ N →
        st e u (if u < 5 then (false, 0) else s true (u / 5))
          (if u < 7 then (false, 0) else s e (u / 7)) (s e u) := by
    intro N
    induction N using Nat.strong_induction_on with
    | h N ih =>
      rcases h2 with ⟨s0, hs0⟩
      by_cases hN : N < 2 * 7 ^ 7
      · refine ⟨s0, fun e u hu1 huN => hs0 e u hu1 ?_⟩
        have hlt : u < (⌊u⌋₊ : ℚ) + 1 := Nat.lt_floor_add_one u
        have : (⌊u⌋₊ : ℚ) + 1 ≤ (2 * 7 ^ 7 : ℚ) := by exact_mod_cast (by omega : ⌊u⌋₊ + 1 ≤ 2 * 7 ^ 7)
        linarith
      · rcases ih (N - 1) (by omega) with ⟨sprev, hsprev⟩
        have hsprev_st : ∀ e u, 1 ≤ u → ⌊u⌋₊ < N →
            st e u (if u < 5 then (false, 0) else sprev true (u / 5))
              (if u < 7 then (false, 0) else sprev e (u / 7)) (sprev e u) :=
          fun e u hu1 huN => hsprev e u hu1 (by omega)
        have hstep_ex : ∀ e u, 1 ≤ u → ⌊u⌋₊ = N →
            ∃ r : Bool × ℚ,
              st e u (if u < 5 then (false, 0) else sprev true (u / 5))
                (if u < 7 then (false, 0) else sprev e (u / 7)) r := by
          intro e u hu1 huN
          by_cases huT : u < 2 * 7 ^ 7
          · have hagree : ∀ e' u', 1 ≤ u' → ⌊u'⌋₊ < N → ⌊u'⌋₊ < 2 * 7 ^ 7 → sprev e' u' = s0 e' u' := by
              intro e' u' hu1' huN' huT'
              have hind : ∀ M : ℕ, ∀ e'' u'', ⌊u''⌋₊ = M → 1 ≤ u'' → M < N → M < 2 * 7 ^ 7 →
                  sprev e'' u'' = s0 e'' u'' := by
                intro M
                induction M using Nat.strong_induction_on with
                | h M ihm =>
                  intro e'' u'' huM hu1'' hMN hMT
                  have hT'' : u'' < 2 * 7 ^ 7 := by
                    have hlt : u'' < (⌊u''⌋₊ : ℚ) + 1 := Nat.lt_floor_add_one u''
                    have hle : (⌊u''⌋₊ : ℚ) + 1 ≤ (2 * 7 ^ 7 : ℚ) := by
                      exact_mod_cast (by omega : ⌊u''⌋₊ + 1 ≤ 2 * 7 ^ 7)
                    linarith
                  have ha_eq : (if u'' < 5 then (false, 0) else sprev true (u'' / 5)) =
                      (if u'' < 5 then (false, 0) else s0 true (u'' / 5)) := by
                    split_ifs with h5
                    · rfl
                    · have hfl5 : ⌊u'' / 5⌋₊ < M := by
                        rw [← huM]; exact floor_div_lt_floor hu1'' (by norm_num)
                      exact ihm _ hfl5 true (u'' / 5) rfl (by linarith) (by omega) (by omega)
                  have hb_eq : (if u'' < 7 then (false, 0) else sprev e'' (u'' / 7)) =
                      (if u'' < 7 then (false, 0) else s0 e'' (u'' / 7)) := by
                    split_ifs with h7
                    · rfl
                    · have hfl7 : ⌊u'' / 7⌋₊ < M := by
                        rw [← huM]; exact floor_div_lt_floor hu1'' (by norm_num)
                      exact ihm _ hfl7 e'' (u'' / 7) rfl (by linarith) (by omega) (by omega)
                  have h1' := hsprev_st e'' u'' hu1'' (by omega)
                  rw [ha_eq, hb_eq] at h1'
                  exact hst_uniq h1' (hs0 e'' u'' hu1'' hT'')
              exact hind ⌊u'⌋₊ e' u' rfl hu1' huN' huT'
            have hu_fl_T : ⌊u⌋₊ < 2 * 7 ^ 7 := by
              exact (Nat.floor_lt (by linarith)).mpr (by exact_mod_cast huT)
            have ha_eq : (if u < 5 then (false, 0) else sprev true (u / 5)) =
                (if u < 5 then (false, 0) else s0 true (u / 5)) := by
              split_ifs with h5
              · rfl
              · have hfl5 : ⌊u / 5⌋₊ < ⌊u⌋₊ := floor_div_lt_floor hu1 (by norm_num)
                exact hagree true (u / 5) (by linarith) (by omega) (by omega)
            have hb_eq : (if u < 7 then (false, 0) else sprev e (u / 7)) =
                (if u < 7 then (false, 0) else s0 e (u / 7)) := by
              split_ifs with h7
              · rfl
              · have hfl7 : ⌊u / 7⌋₊ < ⌊u⌋₊ := floor_div_lt_floor hu1 (by norm_num)
                exact hagree e (u / 7) (by linarith) (by omega) (by omega)
            refine ⟨s0 e u, ?_⟩
            rw [ha_eq, hb_eq]
            exact hs0 e u hu1 huT
          · have huT_le : (2 * 7 ^ 7 : ℚ) ≤ u := not_lt.mp huT
            have hu_pos : 0 < u := by linarith
            by_contra hnone
            set pr := Nat.log 2 ⌊u⌋₊ % 2 == 1
            have hfail : ∀ q : Bool, ∀ z : ℚ,
                max (3 / 4 * u) (max ((if q = (sprev true (u / 5)).1 then 4 else 6) *
                  (sprev true (u / 5)).2)
                  ((if q = (sprev e (u / 7)).1 then 4 else 6) * (sprev e (u / 7)).2)) ≤ z →
                z ≤ u → hp q z ≠ kE e u := by
              intro q z hmz hzu heq
              have hm_nn : 0 ≤ max (3 / 4 * u) (max ((if q = (sprev true (u / 5)).1 then 4 else 6) *
                  (sprev true (u / 5)).2)
                  ((if q = (sprev e (u / 7)).1 then 4 else 6) * (sprev e (u / 7)).2)) :=
                le_trans (by linarith) (le_max_left _ _)
              have hmin := exists_min_hp hm_nn ⟨z, hmz, hzu, heq⟩
              rcases hmin with ⟨z0, hok_hp, hok_m, hok_u, hok_min⟩
              have hok_q : ok e u (if u < 5 then (false, 0) else sprev true (u / 5))
                  (if u < 7 then (false, 0) else sprev e (u / 7)) q z0 := by
                rw [if_neg (by linarith), if_neg (by linarith)]
                exact ⟨hok_hp, hok_m, hok_u, hok_min⟩
              by_cases hqp : q = pr
              · subst hqp
                exact hnone ⟨(pr, z0), Or.inl ⟨rfl, hok_q⟩⟩
              · have hqn : q = !pr := by
                  cases hq' : q <;> cases hp' : pr
                  · exfalso; exact hqp (hq'.trans hp'.symm)
                  · rfl
                  · rfl
                  · exfalso; exact hqp (hq'.trans hp'.symm)
                subst hqn
                by_cases hpr_ex : ∃ w, ok e u (if u < 5 then (false, 0) else sprev true (u / 5))
                    (if u < 7 then (false, 0) else sprev e (u / 7)) pr w
                · rcases hpr_ex with ⟨w, hw⟩
                  exact hnone ⟨(pr, w), Or.inl ⟨rfl, hw⟩⟩
                · push Not at hpr_ex
                  exact hnone ⟨(!pr, z0), Or.inr ⟨rfl, hok_q, hpr_ex⟩⟩
            set k4 := Nat.log 4 ⌊u⌋₊
            set k3 := Nat.log 3 ⌊u⌋₊
            set x : ℚ := (4 : ℚ) ^ k4 / u
            set y : ℚ := (3 : ℚ) ^ k3 / u
            have hx_bounds := zpow_interval_nat_log (b := 4) (by norm_num) hu1
            have hy_bounds := zpow_interval_nat_log (b := 3) (by norm_num) hu1
            have hx_lo : 1 / 4 < x := by
              rw [show x = (4 : ℚ) ^ k4 / u from rfl, div_lt_div_iff₀ (by norm_num) hu_pos]
              have hhi : u < (4 : ℚ) ^ ((k4 : ℤ) + 1) := hx_bounds.2
              rw [zpow_add_one₀ (by norm_num : (4 : ℚ) ≠ 0), zpow_natCast] at hhi
              linarith
            have hx_hi : x ≤ 1 := by
              rw [show x = (4 : ℚ) ^ k4 / u from rfl, div_le_one hu_pos]
              simpa [zpow_natCast] using hx_bounds.1
            have hy_lo : 1 / 3 < y := by
              rw [show y = (3 : ℚ) ^ k3 / u from rfl, div_lt_div_iff₀ (by norm_num) hu_pos]
              have hhi : u < (3 : ℚ) ^ ((k3 : ℤ) + 1) := hy_bounds.2
              rw [zpow_add_one₀ (by norm_num : (3 : ℚ) ≠ 0), zpow_natCast] at hhi
              linarith
            have hy_hi : y ≤ 1 := by
              rw [show y = (3 : ℚ) ^ k3 / u from rfl, div_le_one hu_pos]
              simpa [zpow_natCast] using hy_bounds.1
            apply h3 e x y hx_lo hx_hi hy_lo hy_hi
            refine ⟨fun p =>
              let s' := sprev (if p.1 = 0 then e else true) (u / (5 ^ p.1 * 7 ^ p.2))
              (s'.1, s'.2 / u), ?_, ?_⟩
            · intro i j hge1 hle5
              set v : ℚ := 1 / (5 ^ i * 7 ^ j)
              set eij : Bool := if i = 0 then e else true
              have huv_eq : u / (5 ^ i * 7 ^ j) = u * v := by simp [v, div_eq_mul_inv]
              have hden_le : (5 : ℚ) ^ i * (7 : ℚ) ^ j ≤ 7 ^ 5 := by
                have h57 : (5 : ℕ) ^ i * 7 ^ j ≤ 7 ^ (i + j) := by
                  rw [pow_add]
                  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by norm_num) _)
                exact_mod_cast le_trans h57 (Nat.pow_le_pow_right (by norm_num) hle5)
              have hden_ge2 : (2 : ℚ) ≤ (5 : ℚ) ^ i * (7 : ℚ) ^ j := by
                have hnat : 2 ≤ 5 ^ i * 7 ^ j := by
                  cases i with
                  | zero =>
                    have : 7 ≤ 7 ^ j := Nat.le_self_pow (by omega) 7
                    simp; omega
                  | succ i' =>
                    have : 5 ≤ 5 ^ (i' + 1) := Nat.le_self_pow (by omega) 5
                    have : 1 ≤ 7 ^ j := Nat.one_le_pow _ _ (by norm_num)
                    nlinarith
                exact_mod_cast hnat
              have huv_ge2 : 2 ≤ u * v := by
                rw [← huv_eq, le_div_iff₀ (by positivity)]
                linarith
              have huv_ge7 : 7 ≤ u * v := by
                rw [← huv_eq, le_div_iff₀ (by positivity)]
                have : (7 : ℚ) * ((5 : ℚ) ^ i * (7 : ℚ) ^ j) ≤ 7 * 7 ^ 5 := by linarith
                linarith
              have huv_fl_lt : ⌊u * v⌋₊ < N := by
                rw [← huN, ← huv_eq]
                exact floor_div_lt_floor hu1 hden_ge2
              have hst_ij := hsprev_st eij (u * v) (by linarith) huv_fl_lt
              rw [if_neg (by linarith), if_neg (by linarith)] at hst_ij
              set r := sprev eij (u * v)
              set d : ℤ := (kE eij (u * v) : ℤ) - 1 - (k4 : ℤ) - (k3 : ℤ)
              set p4 : Bool := Nat.log 2 ⌊u * v⌋₊ % 2 == 1
              have htg := h_scale_tg (e := eij) (k4 := k4) (k3 := k3) huv_ge2 hu_pos
              have hok_r : ok eij (u * v) (sprev true (u * v / 5)) (sprev eij (u * v / 7))
                  r.1 r.2 := by
                rcases hst_ij with ⟨hp_eq, hok'⟩ | ⟨hp_eq, hok', _⟩ <;> rwa [hp_eq]
              have hr_lo : 3 / 4 * (u * v) ≤ r.2 := le_trans (le_max_left _ _) hok_r.2.1
              have hr_hi : r.2 ≤ u * v := hok_r.2.2.1
              have hsc_r : sc x y r.1 d (r.2 / u) := by
                apply (h_scale_sc huv_ge2 (by
                  rw [mul_div_cancel₀ _ hu_pos.ne']; linarith) hu_pos).mpr
                rw [mul_div_cancel₀ _ hu_pos.ne']; exact hok_r.1
              refine ⟨d, p4, htg, ?_, ?_, ?_, ?_⟩
              · dsimp only; rw [huv_eq, le_div_iff₀ hu_pos]; linarith
              · dsimp only; rw [huv_eq, div_le_iff₀ hu_pos]; linarith
              · dsimp only; rw [huv_eq]; exact hsc_r
              · intro _
                have h5_eq : u * v / 5 = u / (5 ^ (i + 1) * 7 ^ j) := by
                  simp only [v, pow_succ']; field_simp
                have h7_eq : u * v / 7 = u / (5 ^ i * 7 ^ (j + 1)) := by
                  simp only [v, pow_succ']; field_simp
                have he5 : (if i + 1 = 0 then e else true) = true := by simp
                have he7 : (if i = 0 then e else true) = eij := rfl
                set a := (sprev true (u * v / 5)).1
                set za := (sprev true (u * v / 5)).2
                set b := (sprev eij (u * v / 7)).1
                set zb := (sprev eij (u * v / 7)).2
                have hlb_eq : ∀ q : Bool,
                    lb v q (a, za / u) (b, zb / u) =
                    max (3 / 4 * (u * v))
                      (max ((if q = a then 4 else 6) * za) ((if q = b then 4 else 6) * zb)) / u := by
                  intro q
                  have h1' : max (3 / 4 * (u * v))
                      (max ((if q = a then 4 else 6) * za) ((if q = b then 4 else 6) * zb)) / u =
                      max (3 / 4 * (u * v) / u)
                        (max ((if q = a then 4 else 6) * za / u) ((if q = b then 4 else 6) * zb / u)) := by
                    simp only [max_div_div_right hu_pos.le]
                  rw [h1']
                  simp only [lb, mul_div_assoc, mul_div_cancel_left₀ _ hu_pos.ne']
                simp only [he5, he7, ← h5_eq, ← h7_eq, huv_eq]
                refine ⟨?_, ?_, ?_⟩
                · rw [hlb_eq r.1]
                  exact div_le_div_of_nonneg_right hok_r.2.1 hu_pos.le
                · intro w hw_lb hw_sc
                  have hw_u : max (3 / 4 * (u * v))
                      (max ((if r.1 = a then 4 else 6) * za) ((if r.1 = b then 4 else 6) * zb)) ≤
                      u * w := by
                    rw [hlb_eq r.1, div_le_iff₀ hu_pos] at hw_lb
                    linarith
                  have huw_ge2 : 2 ≤ u * w := by
                    have := le_trans (le_max_left _ _) hw_u
                    linarith
                  have hw_hp := (h_scale_sc huv_ge2 huw_ge2 hu_pos).mp hw_sc
                  have hle := hok_r.2.2.2 (u * w) hw_u hw_hp
                  rw [div_le_iff₀ hu_pos]; linarith
                · intro hne w hw_lb hw_v hw_sc
                  rcases hst_ij with ⟨hp_eq, _⟩ | ⟨_, _, hfail_p4⟩
                  · exact hne hp_eq
                  · have hw_u : max (3 / 4 * (u * v))
                        (max ((if p4 = a then 4 else 6) * za) ((if p4 = b then 4 else 6) * zb)) ≤
                        u * w := by
                      rw [hlb_eq p4, div_le_iff₀ hu_pos] at hw_lb
                      linarith
                    have huw_ge2 : 2 ≤ u * w := by
                      have := le_trans (le_max_left _ _) hw_u
                      linarith
                    have hw_hp := (h_scale_sc huv_ge2 huw_ge2 hu_pos).mp hw_sc
                    have hmin := exists_min_hp (u := u * v) (le_trans (by linarith) (le_max_left _ _))
                      ⟨u * w, hw_u, by nlinarith, hw_hp⟩
                    rcases hmin with ⟨z0, h0, h1', h2', h3'⟩
                    exact hfail_p4 z0 ⟨h0, h1', h2', h3'⟩
            · have htg0 := h_scale_tg (e := e) (u := u) (v := 1) (k4 := k4) (k3 := k3)
                (by linarith) hu_pos
              refine ⟨(kE e u : ℤ) - 1 - (k4 : ℤ) - (k3 : ℤ), Nat.log 2 ⌊u⌋₊ % 2 == 1,
                by simpa [mul_one] using htg0, ?_⟩
              intro q w hw_lb hw_1 hw_sc
              have h5_eq : u / (5 ^ 1 * 7 ^ 0) = u / 5 := by norm_num
              have h7_eq : u / (5 ^ 0 * 7 ^ 1) = u / 7 := by norm_num
              have hlb_eq : lb 1 q ((sprev true (u / 5)).1, (sprev true (u / 5)).2 / u)
                  ((sprev e (u / 7)).1, (sprev e (u / 7)).2 / u) =
                  max (3 / 4 * u)
                    (max ((if q = (sprev true (u / 5)).1 then 4 else 6) * (sprev true (u / 5)).2)
                      ((if q = (sprev e (u / 7)).1 then 4 else 6) * (sprev e (u / 7)).2)) / u := by
                have h1' : max (3 / 4 * u)
                    (max ((if q = (sprev true (u / 5)).1 then 4 else 6) * (sprev true (u / 5)).2)
                      ((if q = (sprev e (u / 7)).1 then 4 else 6) * (sprev e (u / 7)).2)) / u =
                    max (3 / 4 * u / u)
                      (max ((if q = (sprev true (u / 5)).1 then 4 else 6) * (sprev true (u / 5)).2 / u)
                        ((if q = (sprev e (u / 7)).1 then 4 else 6) * (sprev e (u / 7)).2 / u)) := by
                  simp only [max_div_div_right hu_pos.le]
                rw [h1']
                simp only [lb, mul_div_assoc, mul_div_cancel_right₀ _ hu_pos.ne', mul_one]
              simp only [h5_eq, h7_eq, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte] at hw_lb
              rw [hlb_eq, div_le_iff₀ hu_pos] at hw_lb
              have hw_u : max (3 / 4 * u)
                  (max ((if q = (sprev true (u / 5)).1 then 4 else 6) * (sprev true (u / 5)).2)
                    ((if q = (sprev e (u / 7)).1 then 4 else 6) * (sprev e (u / 7)).2)) ≤
                  u * w := by linarith
              have huw_ge2 : 2 ≤ u * w := by
                have := le_trans (le_max_left _ _) hw_u
                linarith
              have hw_hp : hp q (u * w) = kE e u := by
                have hsc1 : sc ((4 : ℚ) ^ k4 / u) ((3 : ℚ) ^ k3 / u) q
                    ((kE e (u * 1) : ℤ) - 1 - (k4 : ℤ) - (k3 : ℤ)) w := by
                  rwa [mul_one]
                have hres := (h_scale_sc (e := e) (u := u) (v := 1) (w := w) (k4 := k4) (k3 := k3)
                  (q := q) (by linarith) huw_ge2 hu_pos).mp hsc1
                rwa [mul_one] at hres
              exact hfail q (u * w) hw_u (by nlinarith) hw_hp
        let snew (e : Bool) (u : ℚ) : Bool × ℚ :=
          if h : 1 ≤ u ∧ ⌊u⌋₊ = N then (hstep_ex e u h.1 h.2).choose
          else sprev e u
        refine ⟨snew, fun e u hu1 huN => ?_⟩
        by_cases hEq : ⌊u⌋₊ = N
        · have ha_eq : (if u < 5 then (false, 0) else snew true (u / 5)) =
              (if u < 5 then (false, 0) else sprev true (u / 5)) := by
            split_ifs with h5
            · rfl
            · have hfl5 : ⌊u / 5⌋₊ < N := by
                rw [← hEq]; exact floor_div_lt_floor hu1 (by norm_num)
              simp [snew, hfl5.ne]
          have hb_eq : (if u < 7 then (false, 0) else snew e (u / 7)) =
              (if u < 7 then (false, 0) else sprev e (u / 7)) := by
            split_ifs with h7
            · rfl
            · have hfl7 : ⌊u / 7⌋₊ < N := by
                rw [← hEq]; exact floor_div_lt_floor hu1 (by norm_num)
              simp [snew, hfl7.ne]
          rw [ha_eq, hb_eq]
          simp only [snew, hu1, hEq, and_self, ↓reduceDIte]
          exact (hstep_ex e u hu1 hEq).choose_spec
        · have hlt : ⌊u⌋₊ < N := by omega
          have ha_eq : (if u < 5 then (false, 0) else snew true (u / 5)) =
              (if u < 5 then (false, 0) else sprev true (u / 5)) := by
            split_ifs with h5
            · rfl
            · have hfl5 : ⌊u / 5⌋₊ < N :=
                lt_trans (floor_div_lt_floor hu1 (by norm_num)) hlt
              simp [snew, hfl5.ne]
          have hb_eq : (if u < 7 then (false, 0) else snew e (u / 7)) =
              (if u < 7 then (false, 0) else sprev e (u / 7)) := by
            split_ifs with h7
            · rfl
            · have hfl7 : ⌊u / 7⌋₊ < N :=
                lt_trans (floor_div_lt_floor hu1 (by norm_num)) hlt
              simp [snew, hfl7.ne]
          rw [ha_eq, hb_eq]
          simp only [snew, hEq, and_false, ↓reduceDIte]
          exact hsprev_st e u hu1 hlt
  have h_agree : ∀ {N₁ N₂ : ℕ} {s₁ s₂ : Bool → ℚ → Bool × ℚ},
      (∀ e u, 1 ≤ u → ⌊u⌋₊ ≤ N₁ →
        st e u (if u < 5 then (false, 0) else s₁ true (u / 5))
          (if u < 7 then (false, 0) else s₁ e (u / 7)) (s₁ e u)) →
      (∀ e u, 1 ≤ u → ⌊u⌋₊ ≤ N₂ →
        st e u (if u < 5 then (false, 0) else s₂ true (u / 5))
          (if u < 7 then (false, 0) else s₂ e (u / 7)) (s₂ e u)) →
      ∀ e u, 1 ≤ u → ⌊u⌋₊ ≤ N₁ → ⌊u⌋₊ ≤ N₂ → s₁ e u = s₂ e u := by
    intro N₁ N₂ s₁ s₂ hs₁ hs₂ e u hu1 hle1 hle2
    have hind : ∀ M : ℕ, ∀ e' u', ⌊u'⌋₊ = M → 1 ≤ u' → M ≤ N₁ → M ≤ N₂ → s₁ e' u' = s₂ e' u' := by
      intro M
      induction M using Nat.strong_induction_on with
      | h M ihm =>
        intro e' u' huM hu1' hM1 hM2
        have ha : (if u' < 5 then (false, 0) else s₁ true (u' / 5)) =
            (if u' < 5 then (false, 0) else s₂ true (u' / 5)) := by
          split_ifs with h5
          · rfl
          · have hfl5 : ⌊u' / 5⌋₊ < M := by
              rw [← huM]; exact floor_div_lt_floor hu1' (by norm_num)
            exact ihm _ hfl5 true (u' / 5) rfl (by linarith) (by omega) (by omega)
        have hb : (if u' < 7 then (false, 0) else s₁ e' (u' / 7)) =
            (if u' < 7 then (false, 0) else s₂ e' (u' / 7)) := by
          split_ifs with h7
          · rfl
          · have hfl7 : ⌊u' / 7⌋₊ < M := by
              rw [← huM]; exact floor_div_lt_floor hu1' (by norm_num)
            exact ihm _ hfl7 e' (u' / 7) rfl (by linarith) (by omega) (by omega)
        have h1' := hs₁ e' u' hu1' (by omega)
        rw [ha, hb] at h1'
        exact hst_uniq h1' (hs₂ e' u' hu1' (by omega))
    exact hind ⌊u⌋₊ e u rfl hu1 hle1 hle2
  let sGlob (e : Bool) (u : ℚ) : Bool × ℚ := (h_exists_on ⌊u⌋₊).choose e u
  apply h1
  refine ⟨sGlob, fun e u hu1 => ?_⟩
  have ha : (if u < 5 then (false, 0) else sGlob true (u / 5)) =
      (if u < 5 then (false, 0) else (h_exists_on ⌊u⌋₊).choose true (u / 5)) := by
    split_ifs with h5
    · rfl
    · exact h_agree (h_exists_on ⌊u / 5⌋₊).choose_spec (h_exists_on ⌊u⌋₊).choose_spec
        true (u / 5) (by linarith) le_rfl (floor_div_lt_floor hu1 (by norm_num)).le
  have hb : (if u < 7 then (false, 0) else sGlob e (u / 7)) =
      (if u < 7 then (false, 0) else (h_exists_on ⌊u⌋₊).choose e (u / 7)) := by
    split_ifs with h7
    · rfl
    · exact h_agree (h_exists_on ⌊u / 7⌋₊).choose_spec (h_exists_on ⌊u⌋₊).choose_spec
        e (u / 7) (by linarith) le_rfl (floor_div_lt_floor hu1 (by norm_num)).le
  rw [ha, hb]
  exact (h_exists_on ⌊u⌋₊).choose_spec e u hu1 le_rfl

end OMA.R_Erdos1062_erdos_1062_parts_ii_R1_H2_R1_H2_R1_H1_R1
