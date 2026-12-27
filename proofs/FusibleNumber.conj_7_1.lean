import FormalConjectures.Paper.FusibleNumber

/-!
Self-contained proof of `FusibleNumber.conj_7_1` via the binary-digit gap-rule
characterization of fusible numbers (Alon Amit, "On Fusible Numbers", 2026).

Structure:
  Section 1: Dyadic rationals, `nu`, `lam`, `L`, `IsPow2`, strictly decreasing bit lists & `Dom`
  Section 2: Gap rule definition `Mk` / `M`, Walls, Dichotomy, Well-ordering & Structure
  Section 3: Digit test & Nested rows (monotonicity under `Dom`)
  Section 4: Block data `x, U, m, w, C, A`, Block lemma, `M ⊆ F`
  Section 5: Least missing fusion, Cutoff, Exchange lemma
  Section 6: Cell map `ψ`, Left endpoints, Support, Projection, Transfer, Spacing
  Section 7: Descent invariant, Doubling step, Last cell, Closure `M = F`, `conj_7_1`
-/

namespace FusibleProof

open FusibleNumber

/- Section 1: Powers of 2, dyadic rationals, grid alignment, and bit lists -/

/-- `IsPow2 q` means `q = 2^e` for some `e : ℤ`. -/
def IsPow2 (q : ℚ) : Prop := ∃ e : ℤ, q = (2 : ℚ) ^ e

lemma IsPow2.pos {q : ℚ} (h : IsPow2 q) : 0 < q := by
  rcases h with ⟨e, rfl⟩; positivity

lemma IsPow2.ne_zero {q : ℚ} (h : IsPow2 q) : q ≠ 0 := h.pos.ne'

lemma IsPow2.mul {p q : ℚ} (hp : IsPow2 p) (hq : IsPow2 q) : IsPow2 (p * q) := by
  rcases hp with ⟨e1, rfl⟩; rcases hq with ⟨e2, rfl⟩
  exact ⟨e1 + e2, by rw [zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]⟩

lemma IsPow2.div {p q : ℚ} (hp : IsPow2 p) (hq : IsPow2 q) : IsPow2 (p / q) := by
  rcases hp with ⟨e1, rfl⟩; rcases hq with ⟨e2, rfl⟩
  exact ⟨e1 - e2, by rw [zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0)]⟩

lemma IsPow2.mul_two {q : ℚ} (h : IsPow2 q) : IsPow2 (2 * q) := by
  rcases h with ⟨e, rfl⟩
  exact ⟨e + 1, by rw [zpow_add_one₀ (by norm_num : (2 : ℚ) ≠ 0), mul_comm]⟩

lemma IsPow2.div_two {q : ℚ} (h : IsPow2 q) : IsPow2 (q / 2) := by
  rcases h with ⟨e, rfl⟩
  exact ⟨e - 1, by rw [zpow_sub_one₀ (by norm_num : (2 : ℚ) ≠ 0), div_eq_mul_inv]⟩

lemma IsPow2.one : IsPow2 1 := ⟨0, by norm_num⟩
lemma IsPow2.inv_two : IsPow2 (1 / 2) := ⟨-1, by norm_num⟩

lemma zpow_two_strictMono : StrictMono (fun e : ℤ => (2 : ℚ) ^ e) := by
  intro a b hab
  have h : (2 : ℚ) ^ a < (2 : ℚ) ^ b := zpow_lt_zpow_right₀ (by norm_num : (1 : ℚ) < 2) hab
  exact h

lemma IsPow2.eq_of_lt_two_mul {p q : ℚ} (hp : IsPow2 p) (hq : IsPow2 q)
    (h1 : p ≤ q) (h2 : q < 2 * p) : p = q := by
  rcases hp with ⟨e1, rfl⟩; rcases hq with ⟨e2, rfl⟩
  have he1 : e1 ≤ e2 := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℚ) < 2)).mp h1
  have h2' : (2 : ℚ) ^ e2 < (2 : ℚ) ^ (e1 + 1) := by
    rw [zpow_add_one₀ (by norm_num : (2 : ℚ) ≠ 0), mul_comm]; exact h2
  have he2 : e2 < e1 + 1 := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℚ) < 2)).mp h2'
  have : e1 = e2 := by omega
  rw [this]

lemma IsPow2.two_mul_le_of_lt {p q : ℚ} (hp : IsPow2 p) (hq : IsPow2 q) (h : p < q) :
    2 * p ≤ q := by
  rcases hp with ⟨e1, rfl⟩; rcases hq with ⟨e2, rfl⟩
  have he : e1 < e2 := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℚ) < 2)).mp h
  have : (2 : ℚ) ^ (e1 + 1) ≤ (2 : ℚ) ^ e2 :=
    zpow_le_zpow_right₀ (by norm_num : (1 : ℚ) ≤ 2) (by omega)
  rwa [zpow_add_one₀ (by norm_num : (2 : ℚ) ≠ 0), mul_comm] at this

lemma IsPow2.le_or_le {p q : ℚ} (hp : IsPow2 p) (hq : IsPow2 q) : p ≤ q ∨ 2 * q ≤ p := by
  rcases le_or_gt p q with h | h
  · exact Or.inl h
  · exact Or.inr (hq.two_mul_le_of_lt hp h)

lemma IsPow2.inv_natPow {k : ℕ} : IsPow2 ((1 : ℚ) / (2 : ℚ) ^ k) :=
  ⟨-(k : ℤ), by rw [zpow_neg, zpow_natCast, one_div]⟩

lemma IsPow2.le_one_iff {q : ℚ} (hq : IsPow2 q) : q ≤ 1 ↔ ∃ k : ℕ, q = (1 : ℚ) / (2 : ℚ) ^ k := by
  constructor
  · intro h
    rcases hq with ⟨e, rfl⟩
    have he : e ≤ 0 := by
      have : (2 : ℚ) ^ e ≤ (2 : ℚ) ^ (0 : ℤ) := by simpa using h
      exact (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℚ) < 2)).mp this
    refine ⟨(-e).toNat, ?_⟩
    have : (-( (-e).toNat : ℤ)) = e := by omega
    conv_lhs => rw [← this]
    rw [zpow_neg, zpow_natCast, one_div]
  · rintro ⟨k, rfl⟩
    have : (1 : ℚ) ≤ (2 : ℚ) ^ k := one_le_pow₀ (by norm_num : (1 : ℚ) ≤ 2)
    exact div_le_one_of_le₀ this (by positivity)

/-- `t` is an integer multiple of `p`: `∃ a : ℤ, t = a * p`. -/
def OnGrid (p t : ℚ) : Prop := ∃ a : ℤ, t = (a : ℚ) * p

/-- `t` is a nonnegative integer multiple of `1 / 2^k` (the grid `Γ_k`). -/
def Gamma (k : ℕ) (t : ℚ) : Prop := ∃ a : ℕ, t = (a : ℚ) / (2 : ℚ) ^ k

/-- `t` is a nonnegative dyadic rational (`∃ k, Gamma k t`). -/
def IsDyadic (t : ℚ) : Prop := ∃ k : ℕ, Gamma k t

/-- Any dyadic rational `t` (possibly negative) satisfies `∃ k : ℕ, OnGrid (1/2^k) t`. -/
def IsSDyadic (t : ℚ) : Prop := ∃ k : ℕ, OnGrid ((1 : ℚ) / (2 : ℚ) ^ k) t

lemma OnGrid.add {p t u : ℚ} (ht : OnGrid p t) (hu : OnGrid p u) : OnGrid p (t + u) := by
  rcases ht with ⟨a, rfl⟩; rcases hu with ⟨b, rfl⟩
  exact ⟨a + b, by push_cast; ring⟩

lemma OnGrid.sub {p t u : ℚ} (ht : OnGrid p t) (hu : OnGrid p u) : OnGrid p (t - u) := by
  rcases ht with ⟨a, rfl⟩; rcases hu with ⟨b, rfl⟩
  exact ⟨a - b, by push_cast; ring⟩

lemma OnGrid.neg {p t : ℚ} (ht : OnGrid p t) : OnGrid p (-t) := by
  rcases ht with ⟨a, rfl⟩; exact ⟨-a, by push_cast; ring⟩

lemma OnGrid.self (p : ℚ) : OnGrid p p := ⟨1, by simp⟩
lemma OnGrid.zero (p : ℚ) : OnGrid p 0 := ⟨0, by simp⟩

lemma OnGrid.of_le_pow {p q t : ℚ} (hp : IsPow2 p) (hq : IsPow2 q) (hpq : p ≤ q)
    (ht : OnGrid q t) : OnGrid p t := by
  rcases hp with ⟨e1, rfl⟩; rcases hq with ⟨e2, rfl⟩; rcases ht with ⟨a, rfl⟩
  have he : e1 ≤ e2 := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℚ) < 2)).mp hpq
  refine ⟨a * (2 ^ (e2 - e1).toNat : ℕ), ?_⟩
  push_cast
  have hcast : ((e2 - e1).toNat : ℤ) = e2 - e1 := by omega
  have hpow : ((2 : ℚ) ^ (e2 - e1).toNat) = (2 : ℚ) ^ (e2 - e1) := by
    rw [← zpow_natCast, hcast]
  rw [mul_assoc, hpow, ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
  congr 2; omega

lemma OnGrid.one_of_le_one {p : ℚ} (hp : IsPow2 p) (hp1 : p ≤ 1) : OnGrid p 1 :=
  OnGrid.of_le_pow hp IsPow2.one hp1 (OnGrid.self 1)

lemma OnGrid.int_of_le_one {p : ℚ} (hp : IsPow2 p) (hp1 : p ≤ 1) (n : ℤ) : OnGrid p n := by
  rcases OnGrid.one_of_le_one hp hp1 with ⟨a, ha⟩
  exact ⟨n * a, by push_cast; linear_combination n * ha⟩

lemma OnGrid.add_lt_le {p t u : ℚ} (hp : 0 < p) (ht : OnGrid p t) (hu : OnGrid p u)
    (h : t < u) : t + p ≤ u := by
  rcases ht with ⟨a, rfl⟩; rcases hu with ⟨b, rfl⟩
  have hab : (a : ℚ) < (b : ℚ) := lt_of_mul_lt_mul_right h hp.le
  have hab' : a + 1 ≤ b := by
    have : a < b := by exact_mod_cast hab
    omega
  have : (a : ℚ) + 1 ≤ (b : ℚ) := by exact_mod_cast hab'
  nlinarith

lemma OnGrid.mul_two {p t : ℚ} (ht : OnGrid p t) : OnGrid (2 * p) (2 * t) := by
  rcases ht with ⟨a, rfl⟩; exact ⟨a, by ring⟩

lemma OnGrid.div_two {p t : ℚ} (ht : OnGrid (2 * p) t) : OnGrid p (t / 2) := by
  rcases ht with ⟨a, rfl⟩; exact ⟨a, by ring⟩

lemma Gamma.nonneg {k : ℕ} {t : ℚ} (h : Gamma k t) : 0 ≤ t := by
  rcases h with ⟨a, rfl⟩; positivity

lemma Gamma.to_onGrid {k : ℕ} {t : ℚ} (h : Gamma k t) : OnGrid ((1 : ℚ) / (2 : ℚ) ^ k) t := by
  rcases h with ⟨a, rfl⟩; exact ⟨a, by push_cast; ring⟩

lemma Gamma.of_onGrid_nonneg {k : ℕ} {t : ℚ} (ht : 0 ≤ t)
    (hg : OnGrid ((1 : ℚ) / (2 : ℚ) ^ k) t) : Gamma k t := by
  rcases hg with ⟨a, rfl⟩
  have ha : 0 ≤ (a : ℚ) := nonneg_of_mul_nonneg_left ht (by positivity)
  have ha' : 0 ≤ a := by exact_mod_cast ha
  exact ⟨a.toNat, by rw [show (a.toNat : ℚ) = (a : ℚ) by exact_mod_cast Int.toNat_of_nonneg ha']; ring⟩

lemma Gamma.mono {j k : ℕ} {t : ℚ} (hjk : j ≤ k) (h : Gamma j t) : Gamma k t :=
  Gamma.of_onGrid_nonneg h.nonneg
    (OnGrid.of_le_pow IsPow2.inv_natPow IsPow2.inv_natPow
      (by
        apply one_div_le_one_div_of_le (by positivity)
        exact pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) hjk)
      h.to_onGrid)

lemma Gamma.zero (k : ℕ) : Gamma k 0 := ⟨0, by simp⟩
lemma Gamma.nat (k n : ℕ) : Gamma k n :=
  ⟨n * 2 ^ k, by push_cast; field_simp⟩

lemma Gamma.add {k : ℕ} {t u : ℚ} (ht : Gamma k t) (hu : Gamma k u) : Gamma k (t + u) := by
  rcases ht with ⟨a, rfl⟩; rcases hu with ⟨b, rfl⟩
  exact ⟨a + b, by push_cast; ring⟩

lemma Gamma.sub {k : ℕ} {t u : ℚ} (ht : Gamma k t) (hu : Gamma k u) (hle : u ≤ t) :
    Gamma k (t - u) :=
  Gamma.of_onGrid_nonneg (sub_nonneg.mpr hle) (ht.to_onGrid.sub hu.to_onGrid)

lemma IsDyadic.add {t u : ℚ} (ht : IsDyadic t) (hu : IsDyadic u) : IsDyadic (t + u) := by
  rcases ht with ⟨j, hj⟩; rcases hu with ⟨k, hk⟩
  exact ⟨max j k, (hj.mono (le_max_left _ _)).add (hk.mono (le_max_right _ _))⟩

lemma IsDyadic.sub {t u : ℚ} (ht : IsDyadic t) (hu : IsDyadic u) (hle : u ≤ t) :
    IsDyadic (t - u) := by
  rcases ht with ⟨j, hj⟩; rcases hu with ⟨k, hk⟩
  exact ⟨max j k, (hj.mono (le_max_left _ _)).sub (hk.mono (le_max_right _ _)) hle⟩

lemma IsDyadic.nonneg {t : ℚ} (ht : IsDyadic t) : 0 ≤ t := by
  rcases ht with ⟨k, hk⟩; exact hk.nonneg

lemma IsDyadic.of_nat (n : ℕ) : IsDyadic n := ⟨0, Gamma.nat 0 n⟩

lemma IsDyadic.mul_two {t : ℚ} (ht : IsDyadic t) : IsDyadic (2 * t) := by
  rcases ht with ⟨k, a, rfl⟩
  exact ⟨k, 2 * a, by push_cast; ring⟩

lemma IsDyadic.div_two {t : ℚ} (ht : IsDyadic t) : IsDyadic (t / 2) := by
  rcases ht with ⟨k, a, rfl⟩
  exact ⟨k + 1, a, by rw [pow_succ]; ring⟩

lemma IsDyadic.fuse {a b : ℚ} (ha : IsDyadic a) (hb : IsDyadic b) :
    IsDyadic ((a + b + 1) / 2) :=
  ((ha.add hb).add (IsDyadic.of_nat 1)).div_two

lemma isFusible_isDyadic {t : ℚ} (h : IsFusible t) : IsDyadic t := by
  induction h with
  | zero => exact IsDyadic.of_nat 0
  | fuse a b _ _ _ iha ihb => exact iha.fuse ihb

lemma isFusible_nonneg {t : ℚ} (h : IsFusible t) : 0 ≤ t := (isFusible_isDyadic h).nonneg

/-- `nu t`: least `k : ℕ` such that `t ∈ Γ_k` (for nonnegative dyadic `t`, `0` otherwise). -/
noncomputable def nu (t : ℚ) : ℕ :=
  @dite _ (IsDyadic t) (Classical.propDecidable _)
    (fun h => @Nat.find (fun k => Gamma k t) (Classical.decPred _) h) (fun _ => 0)

lemma gamma_nu {t : ℚ} (h : IsDyadic t) : Gamma (nu t) t := by
  unfold nu; rw [dif_pos h]
  exact @Nat.find_spec (fun k => Gamma k t) (Classical.decPred _) h

lemma nu_le_of_gamma {k : ℕ} {t : ℚ} (h : Gamma k t) : nu t ≤ k := by
  have hd : IsDyadic t := ⟨k, h⟩
  unfold nu; rw [dif_pos hd]
  exact @Nat.find_min' (fun j => Gamma j t) (Classical.decPred _) hd k h

lemma gamma_iff_nu_le {k : ℕ} {t : ℚ} (hd : IsDyadic t) : Gamma k t ↔ nu t ≤ k :=
  ⟨nu_le_of_gamma, fun h => (gamma_nu hd).mono h⟩

lemma nu_eq_zero_iff_nat {t : ℚ} (hd : IsDyadic t) : nu t = 0 ↔ ∃ n : ℕ, t = n := by
  constructor
  · intro h
    have hg := gamma_nu hd; rw [h] at hg
    rcases hg with ⟨a, ha⟩
    exact ⟨a, by simpa using ha⟩
  · rintro ⟨n, rfl⟩
    exact Nat.eq_zero_of_le_zero (nu_le_of_gamma (Gamma.nat 0 n))

lemma nu_pos_iff {t : ℚ} (hd : IsDyadic t) : 0 < nu t ↔ ¬ ∃ n : ℕ, t = n := by
  rw [Nat.pos_iff_ne_zero, ne_eq, nu_eq_zero_iff_nat hd]

lemma nu_add_one {t : ℚ} (hd : IsDyadic t) : nu (t + 1) = nu t := by
  apply le_antisymm
  · exact nu_le_of_gamma ((gamma_nu hd).add (Gamma.nat _ 1))
  · have hd1 : IsDyadic (t + 1) := hd.add (IsDyadic.of_nat 1)
    apply nu_le_of_gamma
    have h := (gamma_nu hd1).sub (Gamma.nat _ 1) (by push_cast; linarith [hd.nonneg])
    simpa using h

lemma nu_sub_one {t : ℚ} (hd : IsDyadic t) (ht : 1 ≤ t) : nu (t - 1) = nu t := by
  have hd' : IsDyadic (t - 1) := hd.sub (IsDyadic.of_nat 1) ht
  have := nu_add_one hd'
  simpa using this.symm

/-- `lam t = 2^(-nu t) = min 1 (L(t))` for nonnegative dyadic `t`. -/
noncomputable def lam (t : ℚ) : ℚ := (1 : ℚ) / (2 : ℚ) ^ nu t

lemma isPow2_lam (t : ℚ) : IsPow2 (lam t) := IsPow2.inv_natPow

lemma lam_pos (t : ℚ) : 0 < lam t := (isPow2_lam t).pos

lemma lam_le_one (t : ℚ) : lam t ≤ 1 :=
  div_le_one_of_le₀ (one_le_pow₀ (by norm_num : (1 : ℚ) ≤ 2)) (by positivity)

lemma onGrid_lam {t : ℚ} (hd : IsDyadic t) : OnGrid (lam t) t :=
  (gamma_nu hd).to_onGrid

lemma lam_le_of_onGrid {p t : ℚ} (hp : IsPow2 p) (hp1 : p ≤ 1) (hd : IsDyadic t)
    (hg : OnGrid p t) : p ≤ lam t := by
  rcases (hp.le_one_iff.mp hp1) with ⟨k, rfl⟩
  have hgk : Gamma k t := Gamma.of_onGrid_nonneg hd.nonneg hg
  have hnu : nu t ≤ k := nu_le_of_gamma hgk
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) hnu)

lemma onGrid_iff_le_lam {p t : ℚ} (hp : IsPow2 p) (hp1 : p ≤ 1) (hd : IsDyadic t) :
    OnGrid p t ↔ p ≤ lam t :=
  ⟨lam_le_of_onGrid hp hp1 hd, fun h => OnGrid.of_le_pow hp (isPow2_lam t) h (onGrid_lam hd)⟩

lemma lam_add_one {t : ℚ} (hd : IsDyadic t) : lam (t + 1) = lam t := by
  simp [lam, nu_add_one hd]

lemma lam_sub_one {t : ℚ} (hd : IsDyadic t) (ht : 1 ≤ t) : lam (t - 1) = lam t := by
  simp [lam, nu_sub_one hd ht]

lemma lam_le_self {t : ℚ} (hd : IsDyadic t) (ht : 0 < t) : lam t ≤ t := by
  have := OnGrid.add_lt_le (lam_pos t) (OnGrid.zero (lam t)) (onGrid_lam hd) ht
  linarith

lemma nu_odd_repr {t : ℚ} (hd : IsDyadic t) (hk : 0 < nu t) :
    ∃ a : ℕ, Odd a ∧ t = (a : ℚ) / (2 : ℚ) ^ nu t := by
  rcases gamma_nu hd with ⟨a, ha⟩
  refine ⟨a, ?_, ha⟩
  by_contra hnot
  rw [Nat.not_odd_iff_even] at hnot
  rcases hnot with ⟨b, rfl⟩
  have hg : Gamma (nu t - 1) t := by
    refine ⟨b, ?_⟩
    have hk' : nu t = (nu t - 1) + 1 := by omega
    calc t = ((b + b : ℕ) : ℚ) / (2 : ℚ) ^ nu t := ha
      _ = ((b + b : ℕ) : ℚ) / (2 : ℚ) ^ ((nu t - 1) + 1) := by rw [← hk']
      _ = (b : ℚ) / (2 : ℚ) ^ (nu t - 1) := by rw [pow_succ]; push_cast; field_simp; ring
  have hle := nu_le_of_gamma hg
  omega

lemma nu_eq_of_odd {k a : ℕ} (ha : Odd a) : nu ((a : ℚ) / (2 : ℚ) ^ k) = k := by
  have hgk : Gamma k ((a : ℚ) / (2 : ℚ) ^ k) := ⟨a, rfl⟩
  have hd : IsDyadic _ := ⟨k, hgk⟩
  apply le_antisymm (nu_le_of_gamma hgk)
  by_contra hlt
  push Not at hlt
  have hg : Gamma (k - 1) ((a : ℚ) / (2 : ℚ) ^ k) := (gamma_nu hd).mono (by omega)
  rcases hg with ⟨b, hb⟩
  have hk' : k = (k - 1) + 1 := by omega
  have heq : (a : ℚ) = 2 * (b : ℚ) := by
    rw [hk', pow_succ] at hb
    have hp : (2 : ℚ) ^ (k - 1) ≠ 0 := by positivity
    have hmul : (a : ℚ) / ((2 : ℚ) ^ (k - 1) * 2) = (b : ℚ) / (2 : ℚ) ^ (k - 1) := by
      simpa [← hk'] using hb
    field_simp [hp] at hmul
    linarith
  have : a = 2 * b := by exact_mod_cast heq
  rcases ha with ⟨c, hc⟩
  omega

/- Bit lists and domination `D ⊑ E` -/

/-- Strictly decreasing list of integer exponents. -/
def StrictDesc : List ℤ → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => b < a ∧ StrictDesc (b :: rest)

/-- Value of a list of bit exponents: `∑_{e ∈ l} 2^e`. -/
def bitsVal : List ℤ → ℚ
  | [] => 0
  | e :: rest => (2 : ℚ) ^ e + bitsVal rest

lemma bitsVal_nonneg (l : List ℤ) : 0 ≤ bitsVal l := by
  induction l with
  | nil => simp [bitsVal]
  | cons e rest ih => simp only [bitsVal]; positivity

lemma bitsVal_pos_of_ne_nil {l : List ℤ} (h : l ≠ []) : 0 < bitsVal l := by
  cases l with
  | nil => contradiction
  | cons e rest =>
    simp only [bitsVal]
    have : 0 < (2 : ℚ) ^ e := by positivity
    linarith [bitsVal_nonneg rest]

lemma bitsVal_lt_two_pow_of_lt : ∀ {l : List ℤ} {M : ℤ},
    StrictDesc l → (∀ e ∈ l, e < M) → bitsVal l < (2 : ℚ) ^ M
  | [], M, _, _ => by simp [bitsVal]; positivity
  | [e], M, _, hM => by
    simp only [bitsVal, add_zero]
    exact zpow_lt_zpow_right₀ (by norm_num : (1 : ℚ) < 2) (hM e (by simp))
  | e :: f :: rest, M, ⟨hfe, hsd⟩, hM => by
    simp only [bitsVal]
    have htail : bitsVal (f :: rest) < (2 : ℚ) ^ e :=
      bitsVal_lt_two_pow_of_lt hsd (fun x hx => by
        cases hx with
        | head => exact hfe
        | tail _ hxt =>
          -- StrictDesc implies all elements < head
          have : ∀ {xs : List ℤ} {y : ℤ}, StrictDesc (y :: xs) → ∀ z ∈ xs, z < y := by
            intro xs
            induction xs with
            | nil => intro y _ z hz; cases hz
            | cons a as ih =>
              intro y ⟨hay, hsd'⟩ z hz
              cases hz with
              | head => exact hay
              | tail _ hzt => exact lt_trans (ih hsd' z hzt) hay
          exact lt_trans (this hsd x hxt) hfe)
    have heM : e ≤ M - 1 := by have := hM e (by simp); omega
    have h1 : (2 : ℚ) ^ e + (2 : ℚ) ^ e = (2 : ℚ) ^ (e + 1) := by
      rw [zpow_add_one₀ (by norm_num : (2 : ℚ) ≠ 0)]; ring
    have h2 : (2 : ℚ) ^ (e + 1) ≤ (2 : ℚ) ^ M :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℚ) ≤ 2) (by omega)
    simp only [bitsVal] at htail
    linarith

lemma bitsVal_tail_lt_head {e : ℤ} {rest : List ℤ} (hsd : StrictDesc (e :: rest)) :
    bitsVal rest < (2 : ℚ) ^ e := by
  cases rest with
  | nil => simp [bitsVal]; positivity
  | cons f fs =>
    rcases hsd with ⟨hfe, hsd'⟩
    apply bitsVal_lt_two_pow_of_lt hsd'
    intro x hx
    cases hx with
    | head => exact hfe
    | tail _ hxt =>
      have aux : ∀ {xs : List ℤ} {y : ℤ}, StrictDesc (y :: xs) → ∀ z ∈ xs, z < y := by
        intro xs
        induction xs with
        | nil => intro y _ z hz; cases hz
        | cons a as ih =>
          intro y ⟨hay, hsd''⟩ z hz
          cases hz with
          | head => exact hay
          | tail _ hzt => exact lt_trans (ih hsd'' z hzt) hay
      exact lt_trans (aux hsd' x hxt) hfe

lemma bitsVal_map_add (l : List ℤ) (k : ℤ) :
    bitsVal (l.map (· + k)) = (2 : ℚ) ^ k * bitsVal l := by
  induction l with
  | nil => simp [bitsVal]
  | cons e rest ih =>
    simp only [List.map_cons, bitsVal, ih, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
    ring

lemma StrictDesc.map_add {l : List ℤ} {k : ℤ} (h : StrictDesc l) :
    StrictDesc (l.map (· + k)) := by
  induction l with
  | nil => trivial
  | cons a rest ih =>
    cases rest with
    | nil => trivial
    | cons b bs =>
      rcases h with ⟨hba, hsd⟩
      exact ⟨by dsimp only; omega, ih hsd⟩

/-- Prefix-wise domination on strictly decreasing bit exponent lists: `D ⊑ E`. -/
inductive Dom : List ℤ → List ℤ → Prop
  | nil (ys : List ℤ) : Dom [] ys
  | cons {x y : ℤ} {xs ys : List ℤ} : x ≤ y → Dom xs ys → Dom (x :: xs) (y :: ys)

lemma Dom.refl : ∀ xs : List ℤ, Dom xs xs
  | [] => Dom.nil []
  | _ :: xs => Dom.cons le_rfl (Dom.refl xs)

lemma Dom.trans {xs ys zs : List ℤ} (h1 : Dom xs ys) (h2 : Dom ys zs) : Dom xs zs := by
  induction h1 generalizing zs with
  | nil => exact Dom.nil zs
  | cons hxy _ ih =>
    cases h2 with
    | cons hyz h2' => exact Dom.cons (le_trans hxy hyz) (ih h2')

lemma Dom.map_add_left {xs : List ℤ} {k : ℤ} (hk : k ≤ 0) : Dom (xs.map (· + k)) xs := by
  induction xs with
  | nil => exact Dom.nil []
  | cons x rest ih => exact Dom.cons (by dsimp only; omega) ih

/-- `2(D - d_1) ⊑ D` for any strictly decreasing bit list. -/
lemma Dom.tail_shift_one : ∀ {xs : List ℤ}, StrictDesc xs → Dom (xs.tail.map (· + 1)) xs
  | [], _ => Dom.nil []
  | [_], _ => Dom.nil _
  | a :: b :: rest, ⟨hba, hsd⟩ => Dom.cons (by dsimp only; omega) (Dom.tail_shift_one hsd)

/-- Prepending larger exponents dominates the tail: `xs ⊑ hi ++ xs`. -/
lemma Dom.append_left_of_strictDesc : ∀ {hi xs : List ℤ},
    StrictDesc (hi ++ xs) → Dom xs (hi ++ xs)
  | [], xs, _ => Dom.refl xs
  | h :: hs, xs, hsd => by
    have htail : StrictDesc (hs ++ xs) := by
      cases hhs : hs ++ xs with
      | nil => trivial
      | cons a as =>
        rw [List.cons_append] at hsd
        rw [hhs] at hsd
        exact hsd.2
    have ih := Dom.append_left_of_strictDesc htail
    exact Dom.trans ih (by
      -- hs ++ xs ⊑ (h :: hs ++ xs)
      have aux : ∀ {l : List ℤ} {y : ℤ}, StrictDesc (y :: l) → Dom l (y :: l) := by
        intro l
        induction l with
        | nil => intro y _; exact Dom.nil _
        | cons a as iha =>
          intro y ⟨hay, hsd'⟩
          exact Dom.cons (le_of_lt hay) (iha hsd')
      exact aux hsd)

/-- Lemma 6.2 bit-domination lemma: adding a power `2^b` to `g` (where `f = 2^b + g` is
    strictly decreasing with all bits `< w`) produces a list dominating `f`. -/
lemma Dom.carry_add_bit : ∀ {g : List ℤ} {b w : ℤ},
    StrictDesc g → (∀ e ∈ g, e < b) → b < w →
    ∃ out : List ℤ, StrictDesc out ∧ bitsVal out = (2 : ℚ) ^ w + bitsVal g ∧
      Dom (b :: g) out := by
  intro g b w hg hgb hbw
  refine ⟨w :: g, ?_, ?_, Dom.cons (le_of_lt hbw) (Dom.refl g)⟩
  · cases g with
    | nil => trivial
    | cons a as =>
      refine ⟨lt_trans (hgb a (by simp)) hbw, hg⟩
  · simp [bitsVal]

/-- Binary representation of any `n : ℕ` as a strictly decreasing list of nonnegative exponents. -/
def natBits : ℕ → List ℤ
  | 0 => []
  | n + 1 =>
    let k := Nat.log 2 (n + 1)
    (k : ℤ) :: natBits (n + 1 - 2 ^ k)
termination_by n => n
decreasing_by
  have hk : 2 ^ Nat.log 2 (n + 1) ≤ n + 1 := Nat.pow_log_le_self 2 (by omega)
  have hpos : 0 < 2 ^ Nat.log 2 (n + 1) := by positivity
  omega

lemma natBits_val (n : ℕ) : bitsVal (natBits n) = (n : ℚ) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [natBits, bitsVal]
    | succ m =>
      unfold natBits
      set k := Nat.log 2 (m + 1)
      have hk : 2 ^ k ≤ m + 1 := Nat.pow_log_le_self 2 (by omega)
      have hpos : 0 < 2 ^ k := by positivity
      have hlt : m + 1 - 2 ^ k < m + 1 := by omega
      simp only [bitsVal, ih _ hlt, zpow_natCast]
      have : ((m + 1 - 2 ^ k : ℕ) : ℚ) = ((m + 1 : ℕ) : ℚ) - (2 : ℚ) ^ k := by
        rw [Nat.cast_sub hk]; push_cast; rfl
      rw [this]; ring

lemma natBits_lt : ∀ (n : ℕ) {e : ℤ}, e ∈ natBits n → e < (Nat.log 2 n : ℤ) + 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [natBits]
    | succ m =>
      intro e he
      unfold natBits at he
      set k := Nat.log 2 (m + 1)
      simp only [List.mem_cons] at he
      rcases he with rfl | htail
      · omega
      · have hk : 2 ^ k ≤ m + 1 := Nat.pow_log_le_self 2 (by omega)
        have hlt2 : m + 1 < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (m + 1)
        have hrem : m + 1 - 2 ^ k < 2 ^ k := by rw [pow_succ] at hlt2; omega
        have hrem_lt : m + 1 - 2 ^ k < m + 1 := by omega
        have hlog : Nat.log 2 (m + 1 - 2 ^ k) < k := by
          by_cases hz : m + 1 - 2 ^ k = 0
          · rw [hz] at htail; simp [natBits] at htail
          · exact Nat.log_lt_of_lt_pow hz hrem
        have := ih _ hrem_lt htail
        omega

lemma natBits_strictDesc : ∀ (n : ℕ), StrictDesc (natBits n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [natBits, StrictDesc]
    | succ m =>
      unfold natBits; dsimp only
      set k := Nat.log 2 (m + 1)
      have hk : 2 ^ k ≤ m + 1 := Nat.pow_log_le_self 2 (by omega)
      have hlt2 : m + 1 < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (m + 1)
      have hrem : m + 1 - 2 ^ k < 2 ^ k := by rw [pow_succ] at hlt2; omega
      have hrem_lt : m + 1 - 2 ^ k < m + 1 := by omega
      have htail_sd := ih _ hrem_lt
      cases htb : natBits (m + 1 - 2 ^ k) with
      | nil => trivial
      | cons f fs =>
        have hmem : f ∈ natBits (m + 1 - 2 ^ k) := by rw [htb]; simp
        have hlog : Nat.log 2 (m + 1 - 2 ^ k) < k := by
          by_cases hz : m + 1 - 2 ^ k = 0
          · rw [hz] at hmem; simp [natBits] at hmem
          · exact Nat.log_lt_of_lt_pow hz hrem
        have hf := natBits_lt (m + 1 - 2 ^ k) hmem
        exact ⟨by omega, by rwa [← htb]⟩

/-- Every nonnegative dyadic rational has a strictly decreasing bit exponent list. -/
lemma IsDyadic.exists_bits {t : ℚ} (ht : IsDyadic t) :
    ∃ l : List ℤ, StrictDesc l ∧ bitsVal l = t := by
  rcases ht with ⟨k, a, rfl⟩
  refine ⟨(natBits a).map (· + -(k : ℤ)), (natBits_strictDesc a).map_add, ?_⟩
  rw [bitsVal_map_add, natBits_val, zpow_neg, zpow_natCast, inv_mul_eq_div]

/-- Uniqueness of strictly decreasing bit exponent lists representing the same rational. -/
lemma StrictDesc.eq_of_bitsVal_eq : ∀ {l1 l2 : List ℤ},
    StrictDesc l1 → StrictDesc l2 → bitsVal l1 = bitsVal l2 → l1 = l2
  | [], [], _, _, _ => rfl
  | [], b :: bs, _, _, h => by
    exfalso; have := bitsVal_pos_of_ne_nil (List.cons_ne_nil b bs); simp only [bitsVal] at h this; linarith
  | a :: as, [], _, _, h => by
    exfalso; have := bitsVal_pos_of_ne_nil (List.cons_ne_nil a as); simp only [bitsVal] at h this; linarith
  | a :: as, b :: bs, h1, h2, h => by
    have hab : a = b := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hta := bitsVal_tail_lt_head h1
        have hle : (2 : ℚ) ^ (a + 1) ≤ (2 : ℚ) ^ b :=
          zpow_le_zpow_right₀ (by norm_num : (1 : ℚ) ≤ 2) (by omega)
        have hpow : (2 : ℚ) ^ a + (2 : ℚ) ^ a = (2 : ℚ) ^ (a + 1) := by
          rw [zpow_add_one₀ (by norm_num : (2 : ℚ) ≠ 0)]; ring
        simp only [bitsVal] at h
        linarith [bitsVal_nonneg bs]
      · have htb := bitsVal_tail_lt_head h2
        have hle : (2 : ℚ) ^ (b + 1) ≤ (2 : ℚ) ^ a :=
          zpow_le_zpow_right₀ (by norm_num : (1 : ℚ) ≤ 2) (by omega)
        have hpow : (2 : ℚ) ^ b + (2 : ℚ) ^ b = (2 : ℚ) ^ (b + 1) := by
          rw [zpow_add_one₀ (by norm_num : (2 : ℚ) ≠ 0)]; ring
        simp only [bitsVal] at h
        linarith [bitsVal_nonneg as]
    subst hab
    have hsd1 : StrictDesc as := by cases as with | nil => trivial | cons _ _ => exact h1.2
    have hsd2 : StrictDesc bs := by cases bs with | nil => trivial | cons _ _ => exact h2.2
    simp only [bitsVal] at h
    exact congrArg (a :: ·) (StrictDesc.eq_of_bitsVal_eq hsd1 hsd2 (by linarith))

/-- Canonical bit representation of a nonnegative dyadic rational (returns `[]` if not dyadic). -/
noncomputable def bits (t : ℚ) : List ℤ :=
  @dite _ (IsDyadic t) (Classical.propDecidable _) (fun h => Classical.choose h.exists_bits) (fun _ => [])

lemma bits_strictDesc (t : ℚ) : StrictDesc (bits t) := by
  by_cases h : IsDyadic t
  · unfold bits; rw [dif_pos h]; exact (Classical.choose_spec h.exists_bits).1
  · unfold bits; rw [dif_neg h]; trivial

lemma bits_val {t : ℚ} (h : IsDyadic t) : bitsVal (bits t) = t := by
  unfold bits; rw [dif_pos h]; exact (Classical.choose_spec h.exists_bits).2

lemma bits_eq_of_repr {t : ℚ} {l : List ℤ} (h : IsDyadic t) (hsd : StrictDesc l)
    (hv : bitsVal l = t) : bits t = l :=
  StrictDesc.eq_of_bitsVal_eq (bits_strictDesc t) hsd (by rw [bits_val h, hv])

lemma bits_zero : bits 0 = [] :=
  bits_eq_of_repr (IsDyadic.of_nat 0) trivial (by simp [bitsVal])

lemma bits_two_zpow (e : ℤ) : bits ((2 : ℚ) ^ e) = [e] := by
  have hd : IsDyadic ((2 : ℚ) ^ e) := by
    by_cases he : 0 ≤ e
    · refine ⟨0, 2 ^ e.toNat, ?_⟩
      simp [← zpow_natCast, Int.toNat_of_nonneg he]
    · refine ⟨(-e).toNat, 1, ?_⟩
      have hcast : (-((-e).toNat : ℤ)) = e := by omega
      conv_lhs => rw [← hcast]
      rw [zpow_neg, zpow_natCast]; norm_num
  exact bits_eq_of_repr hd trivial (by simp [bitsVal])

lemma bits_head_is_lead {t : ℚ} (h : IsDyadic t) (ht : 0 < t) :
    ∃ e rest, bits t = e :: rest ∧ t = (2 : ℚ) ^ e + bitsVal rest ∧
      (2 : ℚ) ^ e ≤ t ∧ t < 2 * (2 : ℚ) ^ e := by
  cases hb : bits t with
  | nil =>
    have := bits_val h; rw [hb, bitsVal] at this; linarith
  | cons e rest =>
    have hv : t = (2 : ℚ) ^ e + bitsVal rest := by
      have := bits_val h; rw [hb, bitsVal] at this; exact this.symm
    have hsd : StrictDesc (e :: rest) := by rw [← hb]; exact bits_strictDesc t
    exact ⟨e, rest, rfl, hv, by linarith [bitsVal_nonneg rest],
      by linarith [bitsVal_tail_lt_head hsd]⟩

lemma bits_tail_eq {t : ℚ} {e : ℤ} {rest : List ℤ} (h : IsDyadic t)
    (hb : bits t = e :: rest) : bits (t - (2 : ℚ) ^ e) = rest := by
  have hv : bitsVal rest = t - (2 : ℚ) ^ e := by
    have := bits_val h; rw [hb, bitsVal] at this; linarith
  have hsd : StrictDesc rest := by
    have := bits_strictDesc t; rw [hb] at this
    cases rest with | nil => trivial | cons _ _ => exact this.2
  have hdy : IsDyadic (t - (2 : ℚ) ^ e) := by
    rw [← hv]
    have : ∀ l : List ℤ, IsDyadic (bitsVal l) := by
      intro l; induction l with
      | nil => exact IsDyadic.of_nat 0
      | cons a as ih =>
        refine IsDyadic.add ?_ ih
        by_cases ha : 0 ≤ a
        · refine ⟨0, 2 ^ a.toNat, ?_⟩
          simp [← zpow_natCast, Int.toNat_of_nonneg ha]
        · refine ⟨(-a).toNat, 1, ?_⟩
          have hcast : (-((-a).toNat : ℤ)) = a := by omega
          conv_lhs => rw [← hcast]
          rw [zpow_neg, zpow_natCast]; norm_num
    exact this rest
  exact bits_eq_of_repr hdy hsd hv

lemma bits_isDyadic_of_list : ∀ l : List ℤ, IsDyadic (bitsVal l)
  | [] => IsDyadic.of_nat 0
  | a :: as => by
    refine IsDyadic.add ?_ (bits_isDyadic_of_list as)
    by_cases ha : 0 ≤ a
    · refine ⟨0, 2 ^ a.toNat, ?_⟩
      simp [← zpow_natCast, Int.toNat_of_nonneg ha]
    · refine ⟨(-a).toNat, 1, ?_⟩
      have hcast : (-((-a).toNat : ℤ)) = a := by omega
      conv_lhs => rw [← hcast]
      rw [zpow_neg, zpow_natCast]; norm_num

lemma bits_two_mul {t : ℚ} (h : IsDyadic t) : bits (2 * t) = (bits t).map (· + 1) := by
  apply bits_eq_of_repr h.mul_two (bits_strictDesc t).map_add
  rw [bitsVal_map_add, bits_val h]; norm_num

lemma bits_div_two {t : ℚ} (h : IsDyadic t) : bits (t / 2) = (bits t).map (· + (-1)) := by
  apply bits_eq_of_repr h.div_two (bits_strictDesc t).map_add
  rw [bitsVal_map_add, bits_val h, zpow_neg_one]; ring

/-- Semantic domination `D ⊑ E` on nonnegative dyadic rationals. -/
def DyadDom (D E : ℚ) : Prop := Dom (bits D) (bits E)

lemma DyadDom.refl (D : ℚ) : DyadDom D D := Dom.refl _
lemma DyadDom.trans {D E F : ℚ} (h1 : DyadDom D E) (h2 : DyadDom E F) : DyadDom D F :=
  Dom.trans h1 h2

lemma DyadDom.div_two_self {D : ℚ} (h : IsDyadic D) : DyadDom (D / 2) D := by
  unfold DyadDom; rw [bits_div_two h]
  exact Dom.map_add_left (by omega)

lemma DyadDom.two_rem_self {D : ℚ} {e : ℤ} {rest : List ℤ} (h : IsDyadic D)
    (hb : bits D = e :: rest) : DyadDom (2 * (D - (2 : ℚ) ^ e)) D := by
  unfold DyadDom
  have hsub : IsDyadic (D - (2 : ℚ) ^ e) := by
    have hval : D - (2 : ℚ) ^ e = bitsVal rest := by
      have := bits_val h; rw [hb, bitsVal] at this; linarith
    rw [hval]; exact bits_isDyadic_of_list rest
  rw [bits_two_mul hsub, bits_tail_eq h hb, hb]
  exact Dom.tail_shift_one (hb ▸ bits_strictDesc D)

lemma DyadDom.add_grid_right {K D p : ℚ} (hK : IsDyadic K) (hD : IsDyadic D)
    (hp : IsPow2 p) (hg : OnGrid p K) (hlt : D < p) : DyadDom D (K + D) := by
  rcases hp with ⟨M, rfl⟩
  have hKbits : ∀ e ∈ bits K, M ≤ e := by
    have aux : ∀ {l : List ℤ}, StrictDesc l → OnGrid ((2 : ℚ) ^ M) (bitsVal l) →
        ∀ e ∈ l, M ≤ e := by
      intro l
      induction l with
      | nil => intro _ _ e he; cases he
      | cons a as ih =>
        intro hsd hgr e he
        have hsmall : bitsVal as < (2 : ℚ) ^ a := bitsVal_tail_lt_head hsd
        have hge : M ≤ a := by
          by_contra hlt'
          push Not at hlt'
          have hpos : 0 < bitsVal (a :: as) := bitsVal_pos_of_ne_nil (by simp)
          have hlt2 : bitsVal (a :: as) < (2 : ℚ) ^ M := by
            have := bitsVal_lt_two_pow_of_lt hsd (fun x hx => by
              cases hx with
              | head => exact hlt'
              | tail _ hxt =>
                have : ∀ {xs : List ℤ} {y : ℤ}, StrictDesc (y :: xs) → ∀ z ∈ xs, z < y := by
                  intro xs; induction xs with
                  | nil => intro y _ z hz; cases hz
                  | cons u us ihu =>
                    intro y ⟨huy, hsdu⟩ z hz
                    cases hz with
                    | head => exact huy
                    | tail _ hzt => exact lt_trans (ihu hsdu z hzt) huy
                have hsd_as : StrictDesc (a :: as) := hsd
                exact lt_trans (this hsd_as x hxt) hlt')
            exact this
          have := OnGrid.add_lt_le (by positivity) (OnGrid.zero _) hgr hpos
          linarith
        cases he with
        | head => exact hge
        | tail _ het =>
          have hsd' : StrictDesc as := by cases as with | nil => trivial | cons _ _ => exact hsd.2
          have hgr' : OnGrid ((2 : ℚ) ^ M) (bitsVal as) := by
            have ha_gr : OnGrid ((2 : ℚ) ^ M) ((2 : ℚ) ^ a) :=
              OnGrid.of_le_pow ⟨M, rfl⟩ ⟨a, rfl⟩
                (zpow_le_zpow_right₀ (by norm_num : (1 : ℚ) ≤ 2) hge) (OnGrid.self _)
            have := hgr.sub ha_gr
            simpa [bitsVal] using this
          exact ih hsd' hgr' e het
    exact aux (bits_strictDesc K) (by rwa [bits_val hK])
  have hDbits : ∀ e ∈ bits D, e < M := by
    intro e he
    by_contra hge
    push Not at hge
    have : (2 : ℚ) ^ M ≤ bitsVal (bits D) := by
      have aux : ∀ {l : List ℤ}, e ∈ l → (2 : ℚ) ^ e ≤ bitsVal l := by
        intro l hm; induction l with
        | nil => cases hm
        | cons u us ih =>
          simp only [bitsVal]
          cases hm with
          | head => linarith [bitsVal_nonneg us]
          | tail _ hmt => linarith [ih hmt, (show 0 < (2 : ℚ) ^ u by positivity)]
      have h1 : (2 : ℚ) ^ M ≤ (2 : ℚ) ^ e :=
        zpow_le_zpow_right₀ (by norm_num : (1 : ℚ) ≤ 2) hge
      linarith [aux he]
    rw [bits_val hD] at this
    linarith
  have hsd_app : StrictDesc (bits K ++ bits D) := by
    have aux : ∀ {l1 l2 : List ℤ}, StrictDesc l1 → StrictDesc l2 →
        (∀ x ∈ l1, ∀ y ∈ l2, y < x) → StrictDesc (l1 ++ l2) := by
      intro l1 l2
      induction l1 with
      | nil => intro _ h2 _; exact h2
      | cons a as ih =>
        intro h1 h2 hlt_all
        cases as with
        | nil =>
          cases l2 with
          | nil => trivial
          | cons b bs => exact ⟨hlt_all a (by simp) b (by simp), h2⟩
        | cons c cs =>
          exact ⟨h1.1, ih h1.2 h2 (fun x hx y hy => hlt_all x (by simp [hx]) y hy)⟩
    exact aux (bits_strictDesc K) (bits_strictDesc D)
      (fun x hx y hy => lt_of_lt_of_le (hDbits y hy) (hKbits x hx))
  have hval_app : bitsVal (bits K ++ bits D) = K + D := by
    have aux : ∀ l1 l2 : List ℤ, bitsVal (l1 ++ l2) = bitsVal l1 + bitsVal l2 := by
      intro l1 l2; induction l1 with
      | nil => simp [bitsVal]
      | cons a as ih => simp [bitsVal, ih]; ring
    rw [aux, bits_val hK, bits_val hD]
  unfold DyadDom
  rw [bits_eq_of_repr (hK.add hD) hsd_app hval_app]
  exact Dom.append_left_of_strictDesc hsd_app

/-- Adding `w` to `g` when `f = b + g` with `b` a power and `b < w` and `g < b`: `f ⊑ w + g`. -/
lemma DyadDom.carry_add {b g w : ℚ} (hb : IsPow2 b) (hg : IsDyadic g) (hw : IsPow2 w)
    (hgb : g < b) (hbw : b < w) : DyadDom (b + g) (w + g) := by
  rcases hb with ⟨eb, rfl⟩; rcases hw with ⟨ew, rfl⟩
  have he : eb < ew := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℚ) < 2)).mp hbw
  have hgb_bits : ∀ e ∈ bits g, e < eb := by
    intro e hm
    by_contra hge; push Not at hge
    have aux : ∀ {l : List ℤ}, e ∈ l → (2 : ℚ) ^ e ≤ bitsVal l := by
      intro l hl; induction l with
      | nil => cases hl
      | cons u us ih =>
        simp only [bitsVal]
        cases hl with
        | head => linarith [bitsVal_nonneg us]
        | tail _ ht => linarith [ih ht, (show 0 < (2 : ℚ) ^ u by positivity)]
    have h1 : (2 : ℚ) ^ eb ≤ (2 : ℚ) ^ e :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℚ) ≤ 2) hge
    linarith [aux hm, bits_val hg]
  have hsd1 : StrictDesc (eb :: bits g) := by
    cases h : bits g with
    | nil => trivial
    | cons a as =>
      have hm : a ∈ bits g := by rw [h]; simp
      exact ⟨hgb_bits a hm, by rw [← h]; exact bits_strictDesc g⟩
  have hsd2 : StrictDesc (ew :: bits g) := by
    cases h : bits g with
    | nil => trivial
    | cons a as =>
      have hm : a ∈ bits g := by rw [h]; simp
      exact ⟨lt_trans (hgb_bits a hm) he, by rw [← h]; exact bits_strictDesc g⟩
  have hd_bg : IsDyadic (2 ^ eb + g) := by
    have hpow : IsDyadic ((2 : ℚ) ^ eb) := by simpa [bitsVal] using bits_isDyadic_of_list [eb]
    exact hpow.add hg
  have hd_wg : IsDyadic (2 ^ ew + g) := by
    have hpow : IsDyadic ((2 : ℚ) ^ ew) := by simpa [bitsVal] using bits_isDyadic_of_list [ew]
    exact hpow.add hg
  unfold DyadDom
  rw [bits_eq_of_repr hd_bg hsd1 (by simp [bitsVal, bits_val hg]),
      bits_eq_of_repr hd_wg hsd2 (by simp [bitsVal, bits_val hg])]
  exact Dom.cons (le_of_lt he) (Dom.refl _)

-- Section 2 (complete, complete): Gap rule MkAux/Mk/M, Walls, Dichotomy,
-- Well-ordering, Structure (Theorem 3.5), Gaps (Cor 3.6), Rounding (Cor 3.7).
-- Assumes part1_dyadic.lean above in namespace FusibleProof.

/- ### Section 2: The gap-rule set `M` -/

/-- Largest `p ≤ q` satisfying `P`, defaulting to `0`. -/
noncomputable def prevTrue (P : ℕ → Prop) : ℕ → ℕ
  | 0 => 0
  | q + 1 => @ite _ (P (q + 1)) (Classical.propDecidable _) (q + 1) (prevTrue P q)

lemma prevTrue_le (P : ℕ → Prop) (q : ℕ) : prevTrue P q ≤ q := by
  induction q with
  | zero => exact le_rfl
  | succ q ih => unfold prevTrue; split_ifs <;> omega

lemma prevTrue_spec (P : ℕ → Prop) (h0 : P 0) (q : ℕ) : P (prevTrue P q) := by
  induction q with
  | zero => exact h0
  | succ q ih => unfold prevTrue; split_ifs with h; exact h; exact ih

lemma prevTrue_max (P : ℕ → Prop) {q j : ℕ}
    (h1 : prevTrue P q < j) (h2 : j ≤ q) : ¬ P j := by
  induction q with
  | zero => omega
  | succ q ih =>
    unfold prevTrue at h1; split_ifs at h1 with h
    · omega
    · rcases eq_or_lt_of_le h2 with rfl | hlt
      · exact h
      · exact ih h1 (by omega)

lemma prevTrue_eq_of_spec (P : ℕ → Prop) {q p : ℕ}
    (hp : P p) (hle : p ≤ q) (hmax : ∀ j, p < j → j ≤ q → ¬ P j) :
    prevTrue P q = p := by
  induction q with
  | zero =>
    have : p = 0 := by omega
    subst this
    rfl
  | succ q ih =>
    unfold prevTrue; split_ifs with h
    · rcases eq_or_lt_of_le hle with rfl | hlt
      · rfl
      · exact absurd h (hmax (q + 1) hlt le_rfl)
    · rcases eq_or_lt_of_le hle with rfl | hlt
      · exact absurd hp h
      · exact ih (by omega) (fun j h1 h2 => hmax j h1 (by omega))

/-- Smallest `a > q` satisfying `P`, defaulting to `q + 1`. -/
noncomputable def nextTrueOr (P : ℕ → Prop) (q : ℕ) : ℕ :=
  @dite _ (∃ a, q < a ∧ P a) (Classical.propDecidable _)
    (fun h => @Nat.find (fun a => q < a ∧ P a) (Classical.decPred _) h)
    (fun _ => q + 1)

lemma nextTrueOr_gt (P : ℕ → Prop) (q : ℕ) (hex : ∃ a, q < a ∧ P a) :
    q < nextTrueOr P q := by
  rw [nextTrueOr, dif_pos hex]
  exact (@Nat.find_spec (fun a => q < a ∧ P a) (Classical.decPred _) hex).1

lemma nextTrueOr_spec (P : ℕ → Prop) (q : ℕ) (hex : ∃ a, q < a ∧ P a) :
    P (nextTrueOr P q) := by
  rw [nextTrueOr, dif_pos hex]
  exact (@Nat.find_spec (fun a => q < a ∧ P a) (Classical.decPred _) hex).2

lemma nextTrueOr_min (P : ℕ → Prop) (q : ℕ) (hex : ∃ a, q < a ∧ P a) {j : ℕ}
    (h1 : q < j) (h2 : j < nextTrueOr P q) : ¬ P j := by
  intro hj
  rw [nextTrueOr, dif_pos hex] at h2
  have hle := @Nat.find_min' (fun a => q < a ∧ P a) (Classical.decPred _) hex j ⟨h1, hj⟩
  omega

lemma nextTrueOr_eq_of_spec (P : ℕ → Prop) {q a : ℕ} (hex : ∃ b, q < b ∧ P b)
    (ha : P a) (hgt : q < a) (hmin : ∀ j, q < j → j < a → ¬ P j) :
    nextTrueOr P q = a := by
  apply le_antisymm
  · rw [nextTrueOr, dif_pos hex]
    exact @Nat.find_min' (fun b => q < b ∧ P b) (Classical.decPred _) hex a ⟨hgt, ha⟩
  · by_contra hlt; push Not at hlt
    exact hmin _ (nextTrueOr_gt P q hex) hlt (nextTrueOr_spec P q hex)

/-- Integer-scaled definition of `M_k`: `MkAux k num ↔ (num / 2^k) ∈ M_k`. -/
noncomputable def MkAux : ℕ → ℕ → Prop
  | 0, _ => True
  | k + 1, num =>
    if num % 2 = 0 then
      MkAux k (num / 2)
    else if num < 2 ^ (k + 1) then
      num = 2 ^ (k + 1) - 1
    else
      @ite _ (MkAux (k + 1) (num - 2 ^ (k + 1))) (Classical.propDecidable _)
        True
        (let q := (num - 2 ^ (k + 1)) / 2
         let p := prevTrue (MkAux k) q
         let a := nextTrueOr (MkAux k) q
         let E := 2 * (a + 2 ^ k) - num
         let S := E - 2 ^ Nat.log 2 E
         MkAux k (p + 2 ^ k - S))
termination_by k num => (k, num)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; exact Nat.sub_lt (by omega) (by positivity))

lemma mkAux_even (k m : ℕ) : MkAux (k + 1) (2 * m) ↔ MkAux k m := by
  rw [MkAux]
  have h1 : (2 * m) % 2 = 0 := by omega
  have h2 : (2 * m) / 2 = m := by omega
  simp [h1, h2]

lemma mkAux_mul_pow : ∀ k m : ℕ, MkAux k (m * 2 ^ k)
  | 0, _ => by rw [MkAux]; trivial
  | k + 1, m => by
    have : m * 2 ^ (k + 1) = 2 * (m * 2 ^ k) := by rw [pow_succ]; ring
    rw [this, mkAux_even]
    exact mkAux_mul_pow k m

lemma mkAux_zero (k : ℕ) : MkAux k 0 := by
  simpa using mkAux_mul_pow k 0

lemma mkAux_exists_gt (k q : ℕ) : ∃ a, q < a ∧ MkAux k a := by
  refine ⟨(q / 2 ^ k + 1) * 2 ^ k, ?_, mkAux_mul_pow k _⟩
  have hpos : 0 < 2 ^ k := by positivity
  have := Nat.div_add_mod q (2 ^ k)
  have := Nat.mod_lt q hpos
  nlinarith

lemma mkAux_next_le_prev_add_pow (k q : ℕ) :
    nextTrueOr (MkAux k) q ≤ prevTrue (MkAux k) q + 2 ^ k := by
  set p := prevTrue (MkAux k) q
  set m := q / 2 ^ k
  have hpos : 0 < 2 ^ k := by positivity
  have h1 : m * 2 ^ k ≤ q := Nat.div_mul_le_self q (2 ^ k)
  have h2 : q < (m + 1) * 2 ^ k := by
    have hdm : 2 ^ k * m + q % 2 ^ k = q := Nat.div_add_mod q (2 ^ k)
    have hml : q % 2 ^ k < 2 ^ k := Nat.mod_lt q hpos
    have : (m + 1) * 2 ^ k = 2 ^ k * m + 2 ^ k := by ring
    omega
  have hp_ge : m * 2 ^ k ≤ p := by
    by_contra hlt; push Not at hlt
    exact prevTrue_max (MkAux k) hlt h1 (mkAux_mul_pow k m)
  have ha_le : nextTrueOr (MkAux k) q ≤ (m + 1) * 2 ^ k := by
    by_contra hgt; push Not at hgt
    exact nextTrueOr_min (MkAux k) q (mkAux_exists_gt k q) h2 hgt (mkAux_mul_pow k (m + 1))
  have hm_eq : (m + 1) * 2 ^ k = m * 2 ^ k + 2 ^ k := by ring
  omega

lemma mkAux_add_pow (k num : ℕ) (h : MkAux k num) : MkAux k (num + 2 ^ k) := by
  induction k generalizing num with
  | zero => rw [MkAux]; trivial
  | succ k ih =>
    by_cases he : num % 2 = 0
    · have hnum : num = 2 * (num / 2) := by omega
      have hadd : num + 2 ^ (k + 1) = 2 * (num / 2 + 2 ^ k) := by rw [pow_succ]; omega
      rw [hnum, mkAux_even] at h
      rw [hadd, mkAux_even]
      exact ih (num / 2) h
    · have hgt : ¬ (num + 2 ^ (k + 1) < 2 ^ (k + 1)) := by omega
      have hodd : (num + 2 ^ (k + 1)) % 2 ≠ 0 := by
        have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
        omega
      rw [MkAux]; simp only [hodd, ↓reduceIte, hgt]
      have hsub : num + 2 ^ (k + 1) - 2 ^ (k + 1) = num := by omega
      rw [hsub]; simp only [h, ↓reduceIte]

lemma mkAux_odd_lt {k num : ℕ} (hodd : num % 2 = 1) (hlt : num < 2 ^ (k + 1)) :
    MkAux (k + 1) num ↔ num = 2 ^ (k + 1) - 1 := by
  rw [MkAux]; have hne : num % 2 ≠ 0 := by omega
  simp [hne, hlt]

lemma mkAux_odd_gt_false {k num : ℕ} (hodd : num % 2 = 1) (hge : 2 ^ (k + 1) ≤ num)
    (hprev : ¬ MkAux (k + 1) (num - 2 ^ (k + 1))) :
    MkAux (k + 1) num ↔
      let q := (num - 2 ^ (k + 1)) / 2
      let p := prevTrue (MkAux k) q
      let a := nextTrueOr (MkAux k) q
      let E := 2 * (a + 2 ^ k) - num
      let S := E - 2 ^ Nat.log 2 E
      MkAux k (p + 2 ^ k - S) := by
  rw [MkAux]; have hne : num % 2 ≠ 0 := by omega
  have hlt : ¬ num < 2 ^ (k + 1) := by omega
  simp only [hne, ↓reduceIte, hlt, hprev]

lemma mkAux_scale (j k num : ℕ) (hjk : j ≤ k) :
    MkAux k (num * 2 ^ (k - j)) ↔ MkAux j num := by
  induction k with
  | zero =>
    have : j = 0 := by omega
    subst this
    simp
  | succ k ih =>
    rcases eq_or_lt_of_le hjk with rfl | hlt
    · simp
    · have : num * 2 ^ (k + 1 - j) = 2 * (num * 2 ^ (k - j)) := by
        have hsub : k + 1 - j = (k - j) + 1 := by omega
        rw [hsub, pow_succ]; ring
      rw [this, mkAux_even]; exact ih (by omega)

/-- `Mk k t`: `t ∈ M_k`. -/
def Mk (k : ℕ) (t : ℚ) : Prop :=
  ∃ num : ℕ, t = (num : ℚ) / (2 : ℚ) ^ k ∧ MkAux k num

/-- The gap-rule set `M = ⋃_k M_k`. -/
def M (t : ℚ) : Prop := ∃ k : ℕ, Mk k t

lemma Mk.gamma {k : ℕ} {t : ℚ} (h : Mk k t) : Gamma k t := by
  rcases h with ⟨num, rfl, _⟩; exact ⟨num, rfl⟩
lemma Mk.isDyadic {k : ℕ} {t : ℚ} (h : Mk k t) : IsDyadic t := ⟨k, h.gamma⟩
lemma M.isDyadic {t : ℚ} (h : M t) : IsDyadic t := by rcases h with ⟨k, hk⟩; exact hk.isDyadic
lemma M.nonneg {t : ℚ} (h : M t) : 0 ≤ t := h.isDyadic.nonneg

lemma Mk.of_m_gamma {k : ℕ} {t : ℚ} (hm : M t) (hg : Gamma k t) : Mk k t := by
  rcases hm with ⟨j, num_j, htj, hmj⟩
  rcases hg with ⟨num_k, htk⟩
  refine ⟨num_k, htk, ?_⟩
  rcases le_total j k with hjk | hkj
  · have heq : num_k = num_j * 2 ^ (k - j) := by
      have h1 : (num_k : ℚ) / (2 : ℚ) ^ k = (num_j : ℚ) / (2 : ℚ) ^ j := by rw [← htk, htj]
      have h2 : (2 : ℚ) ^ k = (2 : ℚ) ^ j * (2 : ℚ) ^ (k - j) := by rw [← pow_add]; congr 1; omega
      have h3 : (num_k : ℚ) = ((num_j * 2 ^ (k - j) : ℕ) : ℚ) := by
        rw [h2] at h1; push_cast; field_simp at h1 ⊢; linarith
      exact_mod_cast h3
    rw [heq, mkAux_scale j k num_j hjk]; exact hmj
  · have heq : num_j = num_k * 2 ^ (j - k) := by
      have h1 : (num_j : ℚ) / (2 : ℚ) ^ j = (num_k : ℚ) / (2 : ℚ) ^ k := by rw [← htj, htk]
      have h2 : (2 : ℚ) ^ j = (2 : ℚ) ^ k * (2 : ℚ) ^ (j - k) := by rw [← pow_add]; congr 1; omega
      have h3 : (num_j : ℚ) = ((num_k * 2 ^ (j - k) : ℕ) : ℚ) := by
        rw [h2] at h1; push_cast; field_simp at h1 ⊢; linarith
      exact_mod_cast h3
    rw [heq, mkAux_scale k j num_k hkj] at hmj; exact hmj

lemma M_iff_mk_of_gamma {k : ℕ} {t : ℚ} (hg : Gamma k t) : M t ↔ Mk k t :=
  ⟨fun h => Mk.of_m_gamma h hg, fun h => ⟨k, h⟩⟩

lemma M_iff_mkAux {k num : ℕ} : M ((num : ℚ) / (2 : ℚ) ^ k) ↔ MkAux k num := by
  constructor
  · intro h
    rcases Mk.of_m_gamma h ⟨num, rfl⟩ with ⟨num', heq, hm⟩
    have hp : (2 : ℚ) ^ k ≠ 0 := by positivity
    have : (num : ℚ) = (num' : ℚ) := by field_simp [hp] at heq; linarith
    have : num = num' := by exact_mod_cast this
    rwa [this]
  · intro h; exact ⟨k, num, rfl, h⟩

lemma M_nat (n : ℕ) : M n := ⟨0, n, by simp, by rw [MkAux]; trivial⟩
lemma M_zero : M 0 := by simpa using M_nat 0
lemma M_one : M 1 := by simpa using M_nat 1

lemma M_add_one {t : ℚ} (h : M t) : M (t + 1) := by
  rcases h with ⟨k, num, rfl, hm⟩
  exact ⟨k, num + 2 ^ k, by push_cast; field_simp, mkAux_add_pow k num hm⟩

lemma M_below_one_iff {t : ℚ} (ht : t < 1) :
    M t ↔ t = 0 ∨ ∃ k : ℕ, 1 ≤ k ∧ t = 1 - (1 : ℚ) / (2 : ℚ) ^ k := by
  constructor
  · intro hm
    by_cases h0 : t = 0
    · exact Or.inl h0
    · right
      have hd := hm.isDyadic
      have hnu_pos : 0 < nu t := by
        rw [nu_pos_iff hd]; rintro ⟨n, rfl⟩
        have hn : n < 1 := by exact_mod_cast ht
        have : n = 0 := by omega
        simp [this] at h0
      rcases nu_odd_repr hd hnu_pos with ⟨num, hodd, hrepr⟩
      have hk1 : nu t = (nu t - 1) + 1 := by omega
      have hlt : num < 2 ^ nu t := by
        rw [hrepr] at ht
        have : (num : ℚ) < (2 : ℚ) ^ nu t := by rwa [div_lt_one (by positivity)] at ht
        exact_mod_cast this
      have hm' : MkAux (nu t) num := M_iff_mkAux.mp (by rwa [← hrepr])
      rw [hk1] at hm' hlt
      have heq := (mkAux_odd_lt (Nat.odd_iff.mp hodd) hlt).mp hm'
      refine ⟨nu t, hnu_pos, ?_⟩
      calc t = (num : ℚ) / (2 : ℚ) ^ nu t := hrepr
        _ = ((2 ^ (nu t - 1 + 1) - 1 : ℕ) : ℚ) / (2 : ℚ) ^ (nu t - 1 + 1) := by
              rw [heq]; congr 2
        _ = 1 - 1 / (2 : ℚ) ^ (nu t - 1 + 1) := by
              rw [Nat.cast_sub (Nat.one_le_two_pow : 1 ≤ 2 ^ (nu t - 1 + 1))]
              push_cast; field_simp
        _ = 1 - 1 / (2 : ℚ) ^ nu t := by rw [← hk1]
  · rintro (rfl | ⟨k, hk, rfl⟩)
    · exact M_zero
    · have hk1 : k = (k - 1) + 1 := by omega
      rw [hk1]
      have heq : (1 : ℚ) - 1 / (2 : ℚ) ^ (k - 1 + 1) =
          ((2 ^ (k - 1 + 1) - 1 : ℕ) : ℚ) / (2 : ℚ) ^ (k - 1 + 1) := by
        rw [Nat.cast_sub (Nat.one_le_two_pow : 1 ≤ 2 ^ (k - 1 + 1))]; push_cast; field_simp
      rw [heq, M_iff_mkAux]
      have hodd : (2 ^ (k - 1 + 1) - 1) % 2 = 1 := by
        have : 2 ^ (k - 1 + 1) = 2 * 2 ^ (k - 1) := by rw [pow_succ]; ring
        have : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
        omega
      exact (mkAux_odd_lt hodd (by omega)).mpr rfl

lemma lead_bit_nat {k e : ℕ} (he : 0 < e) :
    let d : ℚ := ((2 ^ Nat.log 2 e : ℕ) : ℚ) / (2 : ℚ) ^ k
    IsPow2 d ∧ d ≤ (e : ℚ) / (2 : ℚ) ^ k ∧ (e : ℚ) / (2 : ℚ) ^ k < 2 * d := by
  refine ⟨⟨(Nat.log 2 e : ℤ) - (k : ℤ), by
      rw [zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_natCast, zpow_natCast]; push_cast; rfl⟩,
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.pow_log_le_self 2 he.ne') (by positivity), ?_⟩
  have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) e
  have hlt' : (e : ℚ) < 2 * ((2 ^ Nat.log 2 e : ℕ) : ℚ) := by
    rw [pow_succ] at hlt; exact_mod_cast (by linarith : e < 2 * 2 ^ Nat.log 2 e)
  rw [show 2 * (((2 ^ Nat.log 2 e : ℕ) : ℚ) / (2 : ℚ) ^ k) =
    (2 * ((2 ^ Nat.log 2 e : ℕ) : ℚ)) / (2 : ℚ) ^ k by ring]
  exact div_lt_div_of_pos_right hlt' (by positivity)

lemma M2_iff_rat {k : ℕ} {t p a d S : ℚ} (hk : 1 ≤ k) (ht_gt : 1 < t)
    (ht_dy : IsDyadic t) (hnu : nu t = k) (hnot : ¬ M (t - 1))
    (hpM : Mk (k - 1) p) (haM : Mk (k - 1) a)
    (hpa1 : p < t - 1) (hpa2 : t - 1 < a)
    (hgap : ∀ z, Mk (k - 1) z → ¬ (p < z ∧ z < a))
    (hd : IsPow2 d) (hd1 : d ≤ a + 1 - t) (hd2 : a + 1 - t < 2 * d)
    (hS : S = a + 1 - t - d) :
    M t ↔ Mk (k - 1) (p + 1 - 2 * S) := by
  have hk' : k = (k - 1) + 1 := by omega
  rcases nu_odd_repr ht_dy (by omega) with ⟨num, hodd, hrepr⟩
  rw [hnu] at hrepr
  have hodd' : num % 2 = 1 := Nat.odd_iff.mp hodd
  have hge : 2 ^ k ≤ num := by
    rw [hrepr] at ht_gt
    have : (2 : ℚ) ^ k < (num : ℚ) := by rwa [one_lt_div (by positivity)] at ht_gt
    exact le_of_lt (by exact_mod_cast this)
  have hprev_eq : t - 1 = ((num - 2 ^ k : ℕ) : ℚ) / (2 : ℚ) ^ k := by
    rw [hrepr, Nat.cast_sub hge]; push_cast; field_simp
  have hprev_not : ¬ MkAux k (num - 2 ^ k) := by
    rw [← M_iff_mkAux, ← hprev_eq]; exact hnot
  set q := (num - 2 ^ k) / 2
  have hpow_nat : 2 ^ k = 2 * 2 ^ (k - 1) := by (conv_lhs => rw [hk', pow_succ]); ring
  have hq_repr : num - 2 ^ k = 2 * q + 1 := by omega
  rcases hpM with ⟨p_n, hp_eq, hp_mk⟩
  rcases haM with ⟨a_n, ha_eq, ha_mk⟩
  have hpow_q : (2 : ℚ) ^ k = 2 * (2 : ℚ) ^ (k - 1) := by (conv_lhs => rw [hk', pow_succ]); ring
  have hp_le_q : p_n ≤ q := by
    have h1 : (p_n : ℚ) / (2 : ℚ) ^ (k - 1) < ((2 * q + 1 : ℕ) : ℚ) / (2 : ℚ) ^ k := by
      rw [← hp_eq, ← hq_repr, ← hprev_eq]; exact hpa1
    rw [hpow_q] at h1
    have hpos : (0 : ℚ) < (2 : ℚ) ^ (k - 1) := by positivity
    have : 2 * (p_n : ℚ) < 2 * (q : ℚ) + 1 := by field_simp [hpos] at h1; push_cast at h1; linarith
    have : 2 * p_n < 2 * q + 1 := by exact_mod_cast this
    omega
  have hq_lt_a : q < a_n := by
    have h1 : ((2 * q + 1 : ℕ) : ℚ) / (2 : ℚ) ^ k < (a_n : ℚ) / (2 : ℚ) ^ (k - 1) := by
      rw [← ha_eq, ← hq_repr, ← hprev_eq]; exact hpa2
    rw [hpow_q] at h1
    have hpos : (0 : ℚ) < (2 : ℚ) ^ (k - 1) := by positivity
    have : 2 * (q : ℚ) + 1 < 2 * (a_n : ℚ) := by field_simp [hpos] at h1; push_cast at h1; linarith
    have : 2 * q + 1 < 2 * a_n := by exact_mod_cast this
    omega
  have hp_prev : prevTrue (MkAux (k - 1)) q = p_n := by
    apply prevTrue_eq_of_spec (MkAux (k - 1)) hp_mk hp_le_q
    intro j hj1 hj2 hjm
    apply hgap ((j : ℚ) / (2 : ℚ) ^ (k - 1)) ⟨j, rfl, hjm⟩
    exact ⟨by rw [hp_eq]; exact div_lt_div_of_pos_right (by exact_mod_cast hj1) (by positivity),
           by rw [ha_eq]; exact div_lt_div_of_pos_right (by exact_mod_cast (lt_of_le_of_lt hj2 hq_lt_a)) (by positivity)⟩
  have ha_next : nextTrueOr (MkAux (k - 1)) q = a_n := by
    apply nextTrueOr_eq_of_spec (MkAux (k - 1)) (mkAux_exists_gt (k - 1) q) ha_mk hq_lt_a
    intro j hj1 hj2 hjm
    apply hgap ((j : ℚ) / (2 : ℚ) ^ (k - 1)) ⟨j, rfl, hjm⟩
    exact ⟨by rw [hp_eq]; exact div_lt_div_of_pos_right (by exact_mod_cast (lt_of_le_of_lt hp_le_q hj1)) (by positivity),
           by rw [ha_eq]; exact div_lt_div_of_pos_right (by exact_mod_cast hj2) (by positivity)⟩
  have hnum_lt : num < 2 * (a_n + 2 ^ (k - 1)) := by omega
  set E_n := 2 * (a_n + 2 ^ (k - 1)) - num
  have hEn_pos : 0 < E_n := by omega
  have hE_eq : a + 1 - t = (E_n : ℚ) / (2 : ℚ) ^ k := by
    rw [ha_eq, hrepr, Nat.cast_sub (le_of_lt hnum_lt), hpow_q]; push_cast; field_simp
  have ⟨hdp, hdl1, hdl2⟩ := lead_bit_nat (k := k) hEn_pos
  have hd_eq : d = ((2 ^ Nat.log 2 E_n : ℕ) : ℚ) / (2 : ℚ) ^ k := by
    rcases le_or_gt d (((2 ^ Nat.log 2 E_n : ℕ) : ℚ) / (2 : ℚ) ^ k) with hle | hgt
    · exact hd.eq_of_lt_two_mul hdp hle (by linarith [hE_eq])
    · exact (hdp.eq_of_lt_two_mul hd (le_of_lt hgt) (by linarith [hE_eq])).symm
  set S_n := E_n - 2 ^ Nat.log 2 E_n
  have hS_eq : 2 * S = (S_n : ℚ) / (2 : ℚ) ^ (k - 1) := by
    rw [hS, hE_eq, hd_eq, Nat.cast_sub (Nat.pow_log_le_self 2 hEn_pos.ne'), hpow_q]
    push_cast; field_simp
  have hSn_le : S_n ≤ p_n + 2 ^ (k - 1) := by
    have hEn_lt : E_n < 2 * (a_n - p_n) := by omega
    have hgap_le : a_n - p_n ≤ 2 ^ (k - 1) := by
      have := mkAux_next_le_prev_add_pow (k - 1) q
      rw [ha_next, hp_prev] at this; omega
    have hlead : 2 ^ Nat.log 2 E_n ≤ E_n := Nat.pow_log_le_self 2 hEn_pos.ne'
    have hlt2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) E_n
    rw [pow_succ] at hlt2
    omega
  have hrhs_eq : p + 1 - 2 * S = ((p_n + 2 ^ (k - 1) - S_n : ℕ) : ℚ) / (2 : ℚ) ^ (k - 1) := by
    rw [hp_eq, hS_eq, Nat.cast_sub hSn_le]; push_cast; field_simp
  rw [hrepr, M_iff_mkAux]
  conv_lhs => rw [hk']
  rw [mkAux_odd_gt_false (k := k - 1) (num := num) hodd' (by rwa [← hk']) (by rwa [← hk'])]
  dsimp only
  have hq_eq' : (num - 2 ^ (k - 1 + 1)) / 2 = q := by rw [← hk']
  rw [hq_eq', hp_prev, ha_next, hrhs_eq, ← M_iff_mkAux, M_iff_mk_of_gamma ⟨_, rfl⟩]

/-- Lemma 3.3 (Walls): If `b ∈ M` and `q < lam b` is a power of 2, then `b + 1 - q ∈ M`. -/
lemma M_wall_sub {b q : ℚ} (hb : M b) (hq : IsPow2 q) (hql : q < lam b) :
    M (b + 1 - q) := by
  have hd_b := hb.isDyadic
  have hq1 : q < 1 := lt_of_lt_of_le hql (lam_le_one b)
  rcases (hq.le_one_iff.mp hq1.le) with ⟨j, rfl⟩
  have hnu_b_lt_j : nu b < j := by
    rw [lam] at hql
    have hpow : (2 : ℚ) ^ nu b < (2 : ℚ) ^ j :=
      (one_div_lt_one_div (by positivity) (by positivity)).mp hql
    exact (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℚ) < 2)).mp hpow
  have hj1 : 1 ≤ j := by omega
  by_cases hb0 : b = 0
  · subst hb0; rw [M_below_one_iff (by linarith [show (0 : ℚ) < 1 / 2 ^ j by positivity])]
    exact Or.inr ⟨j, hj1, by ring⟩
  · have hb_pos : 0 < b := lt_of_le_of_ne hd_b.nonneg (Ne.symm hb0)
    have hq_lt_b : (1 : ℚ) / (2 : ℚ) ^ j < b := lt_of_lt_of_le hql (lam_le_self hd_b hb_pos)
    have ht_gt : 1 < b + 1 - (1 : ℚ) / (2 : ℚ) ^ j := by linarith
    have hg_b : Gamma (j - 1) b := (gamma_nu hd_b).mono (by omega)
    have ht_dy : IsDyadic (b + 1 - (1 : ℚ) / (2 : ℚ) ^ j) :=
      ⟨j, ((hg_b.mono (by omega)).add (Gamma.nat j 1)).sub ⟨1, rfl⟩ (by linarith)⟩
    rcases hg_b with ⟨bn, hbn⟩
    have hj' : j = (j - 1) + 1 := by omega
    have hpow_j : (2 : ℚ) ^ j = 2 * (2 : ℚ) ^ (j - 1) := by (conv_lhs => rw [hj', pow_succ]); ring
    have hsub_eq : b + 1 - (1 : ℚ) / (2 : ℚ) ^ j =
        ((2 * (bn + 2 ^ (j - 1)) - 1 : ℕ) : ℚ) / (2 : ℚ) ^ j := by
      have hpos : 1 ≤ 2 * (bn + 2 ^ (j - 1)) := by have : 1 ≤ 2 ^ (j - 1) := Nat.one_le_two_pow; omega
      rw [hbn, Nat.cast_sub hpos, hpow_j]; push_cast; field_simp
    have hnu_t : nu (b + 1 - (1 : ℚ) / (2 : ℚ) ^ j) = j := by
      rw [hsub_eq]; apply nu_eq_of_odd
      have : 1 ≤ 2 ^ (j - 1) := Nat.one_le_two_pow
      exact ⟨bn + 2 ^ (j - 1) - 1, by omega⟩
    by_cases hprev : M (b + 1 - (1 : ℚ) / (2 : ℚ) ^ j - 1)
    · simpa using M_add_one hprev
    · have hb_mk : Mk (j - 1) b := Mk.of_m_gamma hb ⟨bn, hbn⟩
      have hbn_pos : 1 ≤ bn := by
        by_contra h0; push Not at h0; have : bn = 0 := by omega
        subst this; simp at hbn; exact hb0 hbn
      set pn := prevTrue (MkAux (j - 1)) (bn - 1)
      set p := (pn : ℚ) / (2 : ℚ) ^ (j - 1)
      have hp_mk : Mk (j - 1) p := ⟨pn, rfl, prevTrue_spec (MkAux (j - 1)) (mkAux_zero _) _⟩
      have hp_lt : p < b + 1 - (1 : ℚ) / (2 : ℚ) ^ j - 1 := by
        have hle : (pn : ℚ) + 1 ≤ (bn : ℚ) := by
          exact_mod_cast (by have := prevTrue_le (MkAux (j - 1)) (bn - 1); omega : pn + 1 ≤ bn)
        rw [show p = (pn : ℚ) / (2 : ℚ) ^ (j - 1) from rfl, hbn, hpow_j]
        have hpos : (0 : ℚ) < (2 : ℚ) ^ (j - 1) := by positivity
        field_simp [hpos]; linarith
      have hgap : ∀ z, Mk (j - 1) z → ¬ (p < z ∧ z < b) := by
        rintro z ⟨zn, rfl, hzm⟩ ⟨h1, h2⟩
        have h1' : pn < zn := by
          exact_mod_cast (div_lt_div_iff_of_pos_right (by positivity : (0 : ℚ) < (2 : ℚ) ^ (j - 1))).mp h1
        have h2' : zn < bn := by
          rw [hbn] at h2
          exact_mod_cast (div_lt_div_iff_of_pos_right (by positivity : (0 : ℚ) < (2 : ℚ) ^ (j - 1))).mp h2
        exact prevTrue_max (MkAux (j - 1)) h1' (by omega) hzm
      have hiff := M2_iff_rat (k := j) (t := b + 1 - (1 : ℚ) / (2 : ℚ) ^ j)
        (p := p) (a := b) (d := (1 : ℚ) / (2 : ℚ) ^ j) (S := 0)
        hj1 ht_gt ht_dy hnu_t hprev hp_mk hb_mk hp_lt
        (by linarith [show (0 : ℚ) < 1 / 2 ^ j by positivity])
        hgap IsPow2.inv_natPow (by linarith) (by linarith [show (0 : ℚ) < 1 / 2 ^ j by positivity])
        (by ring)
      rw [hiff]; simp only [mul_zero, sub_zero]
      exact Mk.of_m_gamma (M_add_one ⟨j - 1, hp_mk⟩) (hp_mk.gamma.add (Gamma.nat (j - 1) 1))

/-- Proposition 3.4(d) stated cleanly given (a) and the second alternative of (b). -/
lemma M_dichotomy_d {u : ℚ} (hu : M u) (hpos : 0 < u)
    (hpred : M (u - lam u)) (hempty : ∀ z, M z → ¬ (u - lam u < z ∧ z < u))
    {t d S : ℚ} (ht_dy : IsDyadic t) (ht1 : u - lam u + 1 < t) (ht2 : t < u + 1)
    (hd : IsPow2 d) (hd1 : d ≤ u + 1 - t) (hd2 : u + 1 - t < 2 * d)
    (hS : S = u + 1 - t - d) :
    M t ↔ M (u - lam u + 1 - 2 * S) := by
  have hd_u := hu.isDyadic
  have hnu_lt : nu u < nu t := by
    by_contra hle; push Not at hle
    have h1 : OnGrid (lam u) t := OnGrid.of_le_pow (isPow2_lam u) (isPow2_lam t)
      (by
        rw [lam, lam]
        exact one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) hle))
      (onGrid_lam ht_dy)
    have h2 : OnGrid (lam u) (u - lam u + 1) :=
      ((onGrid_lam hd_u).sub (OnGrid.self _)).add (OnGrid.one_of_le_one (isPow2_lam u) (lam_le_one u))
    have hlt1 := OnGrid.add_lt_le (lam_pos u) h2 h1 ht1
    linarith
  have hk1 : 1 ≤ nu t := by omega
  have ht_gt : 1 < t := by linarith [lam_le_self hd_u hpos]
  have hnot_prev : ¬ M (t - 1) := fun h => hempty (t - 1) h ⟨by linarith, by linarith⟩
  have hgu : Gamma (nu t - 1) u := (gamma_nu hd_u).mono (by omega)
  have hgp : Gamma (nu t - 1) (u - lam u) :=
    hgu.sub ((show Gamma (nu u) (lam u) from ⟨1, rfl⟩).mono (by omega)) (lam_le_self hd_u hpos)
  have hgap : ∀ z, Mk (nu t - 1) z → ¬ (u - lam u < z ∧ z < u) :=
    fun z hz => hempty z ⟨nu t - 1, hz⟩
  rw [M2_iff_rat hk1 ht_gt ht_dy rfl hnot_prev (Mk.of_m_gamma hpred hgp) (Mk.of_m_gamma hu hgu)
    (by linarith) (by linarith) hgap hd hd1 hd2 hS]
  have h_dy_rhs : Gamma (nu t - 1) (u - lam u + 1 - 2 * S) := by
    apply Gamma.of_onGrid_nonneg
    · have : 2 * S < lam u := by linarith
      linarith [lam_le_one u, lam_le_self hd_u hpos]
    · have ht_g : OnGrid ((1 : ℚ) / (2 : ℚ) ^ nu t) t := (gamma_nu ht_dy).to_onGrid
      have hu1_g : OnGrid ((1 : ℚ) / (2 : ℚ) ^ nu t) (u + 1) :=
        ((hgu.mono (by omega : nu t - 1 ≤ nu t)).add (Gamma.nat _ 1)).to_onGrid
      have hE_g : OnGrid ((1 : ℚ) / (2 : ℚ) ^ nu t) (u + 1 - t) := hu1_g.sub ht_g
      have hd_ge : (1 : ℚ) / (2 : ℚ) ^ nu t ≤ d := by
        by_contra hlt; push Not at hlt
        have h2d : 2 * d ≤ (1 : ℚ) / (2 : ℚ) ^ nu t := hd.two_mul_le_of_lt IsPow2.inv_natPow hlt
        have := OnGrid.add_lt_le (by positivity) (OnGrid.zero _) hE_g (by linarith)
        linarith
      have hS_g : OnGrid ((1 : ℚ) / (2 : ℚ) ^ nu t) S := by
        rw [hS]; exact hE_g.sub (OnGrid.of_le_pow IsPow2.inv_natPow hd hd_ge (OnGrid.self d))
      have h2S_g : OnGrid ((1 : ℚ) / (2 : ℚ) ^ (nu t - 1)) (2 * S) := by
        have hk' : nu t = (nu t - 1) + 1 := by omega
        have h := hS_g.mul_two
        have heq : 2 * ((1 : ℚ) / (2 : ℚ) ^ nu t) = (1 : ℚ) / (2 : ℚ) ^ (nu t - 1) := by
          (conv_lhs => rw [hk', pow_succ]); field_simp
        rwa [heq] at h
      exact (hgp.add (Gamma.nat _ 1)).to_onGrid.sub h2S_g
  exact (M_iff_mk_of_gamma h_dy_rhs).symm

/-- Predicate of Proposition 3.4(a)-(c). -/
def Dichotomy (u : ℚ) : Prop :=
  M (u - lam u) ∧
  ((∀ q, IsPow2 q → q ≤ lam u → M (u - q)) ∨
   ((∀ z, M z → ¬ (u - lam u < z ∧ z < u)) ∧
    M (u + lam u / 2) ∧
    (∀ z, M z → ¬ (u < z ∧ z < u + lam u / 2))))

set_option maxHeartbeats 600000 in
/-- Proposition 3.4 (Dichotomy) by well-founded recursion on `(nu u, num)`. -/
private lemma M_dichotomy_aux : ∀ (p : ℕ × ℕ),
    0 < p.2 → M ((p.2 : ℚ) / (2 : ℚ) ^ p.1) → nu ((p.2 : ℚ) / (2 : ℚ) ^ p.1) = p.1 →
    Dichotomy ((p.2 : ℚ) / (2 : ℚ) ^ p.1) := by
  intro p
  induction p using (WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf).induction with
  | h p ih =>
    rcases p with ⟨k, num⟩
    intro hnum_pos hu hnu
    set u := (num : ℚ) / (2 : ℚ) ^ k with hu_def
    have hd_u : IsDyadic u := ⟨k, num, rfl⟩
    have hlam_eq : lam u = (1 : ℚ) / (2 : ℚ) ^ k := by simp [lam, hnu]
    have hu_pos : 0 < u := div_pos (by exact_mod_cast hnum_pos) (by positivity)
    -- Case 1: u < 1
    by_cases hlt1 : u < 1
    · rcases (M_below_one_iff hlt1).mp hu with h0 | ⟨j, hj1, hu_eq⟩
      · linarith
      · have hjk : j = k := by
          have hj' : j = (j - 1) + 1 := by omega
          have hodd : Odd (2 ^ j - 1) := by
            have : 2 ^ j = 2 * 2 ^ (j - 1) := by (conv_lhs => rw [hj', pow_succ]); ring
            have : 1 ≤ 2 ^ (j - 1) := Nat.one_le_two_pow
            exact ⟨2 ^ (j - 1) - 1, by omega⟩
          have hconv : u = ((2 ^ j - 1 : ℕ) : ℚ) / (2 : ℚ) ^ j := by
            rw [hu_eq, Nat.cast_sub Nat.one_le_two_pow]; push_cast; field_simp
          have := nu_eq_of_odd (k := j) hodd
          rw [← hconv, hnu] at this; exact this.symm
        subst j
        have hsub : u - lam u = 1 - (1 : ℚ) / (2 : ℚ) ^ (k - 1) := by
          rw [hlam_eq, hu_eq]
          have hpk : (2 : ℚ) ^ k = 2 * (2 : ℚ) ^ (k - 1) := by
            (conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]); ring
          rw [hpk]; field_simp; ring
        have hpred : M (u - lam u) := by
          rw [hsub]
          by_cases hk1 : k = 1
          · subst hk1; norm_num; exact M_zero
          · exact (M_below_one_iff (by linarith [show (0 : ℚ) < 1 / 2 ^ (k - 1) by positivity])).mpr
              (Or.inr ⟨k - 1, by omega, rfl⟩)
        refine ⟨hpred, Or.inr ⟨?_, ?_, ?_⟩⟩
        · intro z hz ⟨h1, h2⟩
          rcases (M_below_one_iff (lt_trans h2 hlt1)).mp hz with rfl | ⟨i, hi1, rfl⟩
          · rw [hsub] at h1
            have : (1 : ℚ) / (2 : ℚ) ^ (k - 1) ≤ 1 :=
              div_le_one_of_le₀ (one_le_pow₀ (by norm_num : (1 : ℚ) ≤ 2)) (by positivity)
            linarith
          · rw [hsub] at h1; rw [hu_eq] at h2
            have hi_gt : k - 1 < i := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℚ) < 2)).mp
              ((one_div_lt_one_div (by positivity) (by positivity)).mp (by linarith))
            have hi_lt : i < k := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℚ) < 2)).mp
              ((one_div_lt_one_div (by positivity) (by positivity)).mp (by linarith))
            omega
        · have hadd : u + lam u / 2 = 1 - (1 : ℚ) / (2 : ℚ) ^ (k + 1) := by
            rw [hlam_eq, hu_eq, pow_succ]; field_simp; ring
          rw [hadd]
          exact (M_below_one_iff (by linarith [show (0 : ℚ) < 1 / 2 ^ (k + 1) by positivity])).mpr
            (Or.inr ⟨k + 1, by omega, rfl⟩)
        · intro z hz ⟨h1, h2⟩
          have hadd : u + lam u / 2 = 1 - (1 : ℚ) / (2 : ℚ) ^ (k + 1) := by
            rw [hlam_eq, hu_eq, pow_succ]; field_simp; ring
          rw [hadd] at h2
          rcases (M_below_one_iff (lt_trans h2 (by linarith [show (0 : ℚ) < 1 / 2 ^ (k + 1) by positivity]))).mp hz with
            rfl | ⟨i, hi1, rfl⟩
          · linarith
          · rw [hu_eq] at h1
            have hk_lt : k < i := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℚ) < 2)).mp
              ((one_div_lt_one_div (by positivity) (by positivity)).mp (by linarith))
            have hi_lt : i < k + 1 := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℚ) < 2)).mp
              ((one_div_lt_one_div (by positivity) (by positivity)).mp (by linarith))
            omega
    -- Case 2: u ≥ 1 and u - 1 ∈ M (Walls!)
    by_cases hwall : M (u - 1)
    · have hpred : M (u - lam u) := by
        by_cases hu1 : u = 1
        · rw [hlam_eq, hu1]
          have hk0 : k = 0 := by
            have h1 := (nu_eq_zero_iff_nat (IsDyadic.of_nat 1)).mpr ⟨1, by norm_num⟩
            simp only [Nat.cast_one] at h1
            rw [hu1] at hnu
            dsimp only at hnu
            omega
          subst hk0; norm_num; exact M_zero
        · have hu_gt1' : 1 < u := lt_of_le_of_ne (not_lt.mp hlt1) (Ne.symm hu1)
          have hu1_gt : 0 < u - 1 := by linarith
          have hd_u1 : IsDyadic (u - 1) := hd_u.sub (IsDyadic.of_nat 1) (by push_cast; linarith)
          have hnu1 : nu (u - 1) = k := by rw [nu_sub_one hd_u (by linarith), hnu]
          have hge : 2 ^ k ≤ num := by
            have h1u : (1 : ℚ) ≤ (num : ℚ) / (2 : ℚ) ^ k := by rw [← hu_def]; linarith
            have : (2 : ℚ) ^ k ≤ (num : ℚ) := by rwa [le_div_iff₀ (by positivity), one_mul] at h1u
            exact_mod_cast this
          have hu1_eq : u - 1 = ((num - 2 ^ k : ℕ) : ℚ) / (2 : ℚ) ^ k := by
            rw [hu_def, Nat.cast_sub hge]; push_cast; field_simp
          have hm_pos : 0 < num - 2 ^ k := by
            by_contra h0; push Not at h0
            have : num - 2 ^ k = 0 := by omega
            rw [this] at hu1_eq; simp at hu1_eq; linarith
          have hlt_lex : Prod.Lex (· < ·) (· < ·) (k, num - 2 ^ k) (k, num) := by
            apply Prod.Lex.right
            have : 0 < 2 ^ k := by positivity
            omega
          have hdih := ih (k, num - 2 ^ k) hlt_lex hm_pos (by rwa [← hu1_eq]) (by rwa [← hu1_eq])
          have hlam1 : lam (u - 1) = lam u := lam_sub_one hd_u (by linarith)
          have h1 := hdih.1
          rw [← hu1_eq, hlam1] at h1
          have := M_add_one h1
          have heq : u - 1 - lam u + 1 = u - lam u := by ring
          rwa [heq] at this
      refine ⟨hpred, Or.inl ?_⟩
      intro q hq hql
      rcases eq_or_lt_of_le hql with rfl | hlt
      · exact hpred
      · have := M_wall_sub hwall hq (by rwa [lam_sub_one hd_u (by linarith)])
        simpa [sub_add_cancel] using this
    -- Case 3: u > 1 and u - 1 ∉ M
    have hu_gt1 : 1 < u := by
      rcases eq_or_lt_of_le (not_lt.mp hlt1) with h1 | hgt
      · exfalso; apply hwall; rw [← h1]; simpa using M_zero
      · exact hgt
    have hk_pos : 0 < k := by
      by_contra h0; push Not at h0; have : k = 0 := by omega
      subst this; rw [hu_def] at hwall; simp at hwall
      have h1 : (num : ℚ) - 1 = ((num - 1 : ℕ) : ℚ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ num)]; push_cast; ring
      exact hwall (by rw [h1]; exact M_nat (num - 1))
    have hpow_nat_k : 2 ^ k = 2 * 2 ^ (k - 1) := by
      (conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]); ring
    have hpow_k : (2 : ℚ) ^ k = 2 * (2 : ℚ) ^ (k - 1) := by
      (conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]); ring
    have hodd : num % 2 = 1 := by
      by_contra hne
      have hev : num = 2 * (num / 2) := by omega
      have hev_q : (num : ℚ) = 2 * ((num / 2 : ℕ) : ℚ) := by exact_mod_cast hev
      have hgk : Gamma (k - 1) u := ⟨num / 2, by rw [hu_def, hev_q, hpow_k]; field_simp⟩
      have := nu_le_of_gamma hgk; omega
    have hge : 2 ^ k ≤ num := by
      have : (2 : ℚ) ^ k < (num : ℚ) := by rw [hu_def] at hu_gt1; rwa [one_lt_div (by positivity)] at hu_gt1
      exact le_of_lt (by exact_mod_cast this)
    set q := (num - 2 ^ k) / 2
    set p_n := prevTrue (MkAux (k - 1)) q
    set a_n := nextTrueOr (MkAux (k - 1)) q
    set p_val : ℚ := (p_n : ℚ) / (2 : ℚ) ^ (k - 1)
    set a_val : ℚ := (a_n : ℚ) / (2 : ℚ) ^ (k - 1)
    have hp_mk : Mk (k - 1) p_val := ⟨p_n, rfl, prevTrue_spec (MkAux (k - 1)) (mkAux_zero _) _⟩
    have ha_mk : Mk (k - 1) a_val := ⟨a_n, rfl, nextTrueOr_spec (MkAux (k - 1)) _ (mkAux_exists_gt _ _)⟩
    have hq_repr : num - 2 ^ k = 2 * q + 1 := by omega
    have hpa1 : p_val < u - 1 := by
      have hp_le := prevTrue_le (MkAux (k - 1)) q
      have h1 : (p_n : ℚ) ≤ (q : ℚ) := by exact_mod_cast hp_le
      have h2 : u - 1 = ((2 * q + 1 : ℕ) : ℚ) / (2 : ℚ) ^ k := by
        rw [hu_def, ← hq_repr, Nat.cast_sub hge]; push_cast; field_simp
      rw [h2, hpow_k]; show (p_n : ℚ) / _ < _; field_simp [show (0:ℚ) < 2^(k-1) by positivity]; push_cast; linarith
    have hpa2 : u - 1 < a_val := by
      have hq_lt := nextTrueOr_gt (MkAux (k - 1)) q (mkAux_exists_gt _ _)
      have h1 : (q : ℚ) + 1 ≤ (a_n : ℚ) := by exact_mod_cast hq_lt
      have h2 : u - 1 = ((2 * q + 1 : ℕ) : ℚ) / (2 : ℚ) ^ k := by
        rw [hu_def, ← hq_repr, Nat.cast_sub hge]; push_cast; field_simp
      rw [h2, hpow_k]; show _ < (a_n : ℚ) / _; field_simp [show (0:ℚ) < 2^(k-1) by positivity]; push_cast; linarith
    have hgap_k : ∀ z, Mk (k - 1) z → ¬ (p_val < z ∧ z < a_val) := by
      rintro z ⟨zn, rfl, hzm⟩ ⟨h1, h2⟩
      have hpos : (0 : ℚ) < (2 : ℚ) ^ (k - 1) := by positivity
      have h1' : p_n < zn := by exact_mod_cast (div_lt_div_iff_of_pos_right hpos).mp h1
      have h2' : zn < a_n := by exact_mod_cast (div_lt_div_iff_of_pos_right hpos).mp h2
      rcases le_or_gt zn q with hzq | hzq
      · exact prevTrue_max (MkAux (k - 1)) h1' hzq hzm
      · exact nextTrueOr_min (MkAux (k - 1)) q (mkAux_exists_gt _ _) hzq h2' hzm
    clear_value p_val a_val
    clear hq_repr p_n a_n q hge hodd
    -- Apply IH to `a_val` (since `nu a_val ≤ k - 1 < k`!)
    have hnu_a_le : nu a_val ≤ k - 1 := nu_le_of_gamma ha_mk.gamma
    have ha_pos : 0 < a_val := lt_of_le_of_lt (by linarith [hd_u.nonneg]) hpa2
    have hdih_a : Dichotomy a_val := by
      rcases gamma_nu ha_mk.isDyadic with ⟨an_r, han_r⟩
      have han_pos : 0 < an_r := by
        by_contra h0; push Not at h0; have : an_r = 0 := by omega
        subst this; simp at han_r; linarith
      have hlt_lex : Prod.Lex (· < ·) (· < ·) (nu a_val, an_r) (k, num) :=
        Prod.Lex.left _ _ (by omega)
      have := ih (nu a_val, an_r) hlt_lex han_pos (by rw [← han_r]; exact ⟨k - 1, ha_mk⟩) (by rw [← han_r])
      rwa [← han_r] at this
    set m := lam a_val
    have hm_ge : 2 * lam u ≤ m := by
      rw [hlam_eq, show m = (1 : ℚ) / (2 : ℚ) ^ nu a_val from rfl]
      have : (2 : ℚ) ^ nu a_val * 2 ≤ (2 : ℚ) ^ k := by
        have := pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) (by omega : nu a_val + 1 ≤ k)
        rwa [pow_succ] at this
      have hp1 : (0 : ℚ) < (2 : ℚ) ^ nu a_val := by positivity
      have hp2 : (0 : ℚ) < (2 : ℚ) ^ k := by positivity
      rw [show 2 * ((1 : ℚ) / (2 : ℚ) ^ k) = 2 / (2 : ℚ) ^ k by ring, div_le_div_iff₀ hp2 hp1]
      linarith
    have hp_le_am : a_val - m ≤ p_val := by
      have ham_mk : Mk (k - 1) (a_val - m) := Mk.of_m_gamma hdih_a.1 (ha_mk.gamma.sub ((show Gamma (nu a_val) m from ⟨1, rfl⟩).mono hnu_a_le) (lam_le_self ha_mk.isDyadic ha_pos))
      by_contra hlt; push Not at hlt
      exact hgap_k (a_val - m) ham_mk ⟨hlt, by linarith [lam_pos a_val]⟩
    -- Rule out the first alternative of Dichotomy at a_val!
    have hempty_a : ∀ z, M z → ¬ (a_val - m < z ∧ z < a_val) := by
      rcases hdih_a.2 with hall | ⟨hemp, _, _⟩
      · exfalso
        have hmem := hall (2 * lam u) ((isPow2_lam u).mul_two) hm_ge
        have hle_p : a_val - 2 * lam u ≤ p_val := by
          have hg2 : Gamma (k - 1) (a_val - 2 * lam u) := by
            apply ha_mk.gamma.sub
            · refine ⟨1, ?_⟩
              rw [hlam_eq, hpow_k]; push_cast; field_simp
            · linarith [lam_le_self ha_mk.isDyadic ha_pos]
          by_contra hlt; push Not at hlt
          exact hgap_k (a_val - 2 * lam u) (Mk.of_m_gamma hmem hg2) ⟨hlt, by linarith [lam_pos u]⟩
        have hmem1 := hall (lam u) (isPow2_lam u) (by linarith [lam_pos u])
        -- a_val - 2*lam u ≤ p_val < u - 1 < a_val forces u - 1 = a_val - lam u!
        have hg_u1 : OnGrid (lam u) (u - 1) :=
          (onGrid_lam hd_u).sub (OnGrid.one_of_le_one (isPow2_lam u) (lam_le_one u))
        have hg_am : OnGrid (lam u) (a_val - 2 * lam u) :=
          (OnGrid.of_le_pow (isPow2_lam u) (isPow2_lam a_val) (by linarith [lam_pos u]) (onGrid_lam ha_mk.isDyadic)).sub (⟨2, by push_cast; ring⟩ : OnGrid (lam u) (2 * lam u))
        have hg_a : OnGrid (lam u) a_val :=
          OnGrid.of_le_pow (isPow2_lam u) (isPow2_lam a_val) (by linarith [lam_pos u]) (onGrid_lam ha_mk.isDyadic)
        have h1 : a_val - 2 * lam u + lam u ≤ u - 1 := OnGrid.add_lt_le (lam_pos u) hg_am hg_u1 (by linarith)
        have h2 : u - 1 + lam u ≤ a_val := OnGrid.add_lt_le (lam_pos u) hg_u1 hg_a (by linarith)
        have heq : u - 1 = a_val - lam u := by linarith
        exact hwall (by rwa [heq])
      · exact hemp
    have hp_eq_am : p_val = a_val - m := by
      have ham_mk : Mk (k - 1) (a_val - m) := Mk.of_m_gamma hdih_a.1 (ha_mk.gamma.sub ((show Gamma (nu a_val) m from ⟨1, rfl⟩).mono hnu_a_le) (lam_le_self ha_mk.isDyadic ha_pos))
      rcases eq_or_lt_of_le hp_le_am with h | h
      · exact h.symm
      · exact absurd ⟨h, by linarith⟩ (hempty_a p_val ⟨k - 1, hp_mk⟩)
    -- Also m ≤ 1/2 (every positive integer is a wall, so first alternative holds at integers!)
    have hm_le_half : m ≤ 1 / 2 := by
      by_contra hgt; push Not at hgt
      have h1_le : m = 1 := by
        have hle1 : m ≤ 1 := lam_le_one a_val
        rcases eq_or_lt_of_le hle1 with h | h
        · exact h
        · exfalso; have := (isPow2_lam a_val).two_mul_le_of_lt IsPow2.one h; linarith
      have ha_nat : ∃ n : ℕ, a_val = n := by
        rw [← nu_eq_zero_iff_nat ha_mk.isDyadic]
        have : (1 : ℚ) / (2 : ℚ) ^ nu a_val = 1 := h1_le
        have : (2 : ℚ) ^ nu a_val = 1 := by field_simp at this; linarith
        have : nu a_val = 0 := by
          by_contra hne; have : (1 : ℚ) < (2 : ℚ) ^ nu a_val := one_lt_pow₀ (by norm_num) hne; linarith
        exact this
      rcases ha_nat with ⟨na, hna⟩
      have hna_pos : 1 ≤ na := by exact_mod_cast (by linarith : (0 : ℚ) < na)
      have := M_wall_sub (M_nat (na - 1)) IsPow2.inv_two (by
        have hlam_n : lam (na - 1 : ℕ) = 1 := by
          simp [lam, (nu_eq_zero_iff_nat (IsDyadic.of_nat _)).mpr ⟨na - 1, rfl⟩]
        rw [hlam_n]; norm_num)
      have hhalf : M (a_val - 1 / 2) := by
        convert this using 1; rw [hna]; rw [Nat.cast_sub hna_pos]; push_cast; ring
      exact hempty_a (a_val - 1 / 2) hhalf ⟨by linarith, by linarith⟩
    -- lam p_val ≥ 2 * m (since a_val is an odd multiple of m, so p_val = a_val - m is even!)
    have hlam_p_ge : 2 * m ≤ lam p_val := by
      have hnu_a_pos : 0 < nu a_val := by
        by_contra h0; push Not at h0; have : nu a_val = 0 := by omega
        have : m = 1 := by simp [m, lam, this]
        linarith
      rcases nu_odd_repr ha_mk.isDyadic hnu_a_pos with ⟨ao, hao, ha_repr⟩
      rcases hao with ⟨c, hc⟩
      have hgp2 : OnGrid (2 * m) p_val := by
        refine ⟨(c : ℤ), ?_⟩
        rw [hp_eq_am, ha_repr, hc, show m = (1 : ℚ) / (2 : ℚ) ^ nu a_val from rfl]
        push_cast; field_simp; ring
      exact lam_le_of_onGrid ((isPow2_lam a_val).mul_two) (by linarith) hp_mk.isDyadic hgp2
    -- Apply M_dichotomy_d at a_val!
    set V := p_val + 1 with hV_def
    set W := a_val + 1 with hW_def
    have hE_pos : 0 < W - u := by linarith
    have hE_lt_m : W - u < m := by linarith [hp_eq_am]
    have hE_dy : IsDyadic (W - u) :=
      (ha_mk.isDyadic.add (IsDyadic.of_nat 1)).sub hd_u (by push_cast; linarith)
    rcases bits_head_is_lead hE_dy hE_pos with ⟨ed, rest, hbre, hE_val, hdl1, hdl2⟩
    set d : ℚ := (2 : ℚ) ^ ed
    set S : ℚ := W - u - d with hS_def
    have hd_pow : IsPow2 d := ⟨ed, rfl⟩
    have hS_dy : IsDyadic S := by
      have : S = bitsVal rest := by linarith
      rw [this]; exact bits_isDyadic_of_list rest
    have hS_lt_d : S < d := by linarith
    have hd_le_m2 : 2 * d ≤ m := by
      have : d < m := by linarith
      exact hd_pow.two_mul_le_of_lt (isPow2_lam a_val) this
    have hS_ge_zero : 0 ≤ S := hS_dy.nonneg
    have hd_ge_c : lam u ≤ d := by
      have hEg : OnGrid (lam u) (W - u) :=
        ((OnGrid.of_le_pow (isPow2_lam u) (isPow2_lam a_val) (by linarith [lam_pos u])
          (onGrid_lam ha_mk.isDyadic)).add (OnGrid.one_of_le_one (isPow2_lam u) (lam_le_one u))).sub
          (onGrid_lam hd_u)
      by_contra hlt; push Not at hlt
      have := hd_pow.two_mul_le_of_lt (isPow2_lam u) hlt
      have := OnGrid.add_lt_le (lam_pos u) (OnGrid.zero _) hEg hE_pos
      linarith
    have hS_grid : OnGrid (lam u) S := by
      have hEg : OnGrid (lam u) (W - u) :=
        ((OnGrid.of_le_pow (isPow2_lam u) (isPow2_lam a_val) (by linarith [lam_pos u])
          (onGrid_lam ha_mk.isDyadic)).add (OnGrid.one_of_le_one (isPow2_lam u) (lam_le_one u))).sub
          (onGrid_lam hd_u)
      exact hEg.sub (OnGrid.of_le_pow (isPow2_lam u) hd_pow hd_ge_c (OnGrid.self d))
    have hbridge : ∀ {t' d' S' : ℚ}, IsDyadic t' → V < t' → t' < W →
        IsPow2 d' → d' ≤ W - t' → W - t' < 2 * d' → S' = W - t' - d' →
        (M t' ↔ M (V - 2 * S')) := by
      intro t' d' S' htd ht1 ht2 hdp hd1 hd2 hS'
      simpa [V, hp_eq_am, m] using M_dichotomy_d ⟨k - 1, ha_mk⟩ ha_pos
        (by rw [← hp_eq_am]; exact ⟨k - 1, hp_mk⟩)
        hempty_a htd (by simpa [V, hp_eq_am] using ht1) ht2 hdp hd1 hd2 hS'
    -- Helper: if S = 0, then d = lam u and first alternative holds!
    by_cases hS0 : S = 0
    · have hd_eq_c : d = lam u := by
        have hWg : OnGrid (2 * lam u) W :=
          (OnGrid.of_le_pow ((isPow2_lam u).mul_two) (isPow2_lam a_val) hm_ge (onGrid_lam ha_mk.isDyadic)).add
            (OnGrid.one_of_le_one ((isPow2_lam u).mul_two) (by linarith))
        have hW_u : W - u = d := by linarith
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact absurd (lt_of_lt_of_le hlt hd_ge_c) (lt_irrefl _)
        · have h2c : 2 * lam u ≤ d := (isPow2_lam u).two_mul_le_of_lt hd_pow hgt
          have hd_g : OnGrid (2 * lam u) d := OnGrid.of_le_pow ((isPow2_lam u).mul_two) hd_pow h2c (OnGrid.self d)
          have hu_g : OnGrid (2 * lam u) u := by simpa [show W - d = u by linarith] using hWg.sub hd_g
          have := lam_le_of_onGrid ((isPow2_lam u).mul_two) (by linarith) hd_u hu_g
          linarith [lam_pos u]
      have hu_eq_W : u = W - lam u := by linarith
      have hpred : M (u - lam u) := by
        by_cases h2cm : 2 * lam u = m
        · have : u - lam u = V := by linarith [hp_eq_am]
          rw [this]; exact M_add_one ⟨k - 1, hp_mk⟩
        · have h2cm_lt : 2 * lam u < m := lt_of_le_of_ne hm_ge h2cm
          have ht_dy : IsDyadic (u - lam u) := hd_u.sub ⟨k, by rw [hlam_eq]; exact ⟨1, rfl⟩⟩ (lam_le_self hd_u hu_pos)
          have hW_sub : W - (u - lam u) = 2 * lam u := by linarith
          have hM := (hbridge ht_dy (by linarith [hp_eq_am]) (by linarith)
            ((isPow2_lam u).mul_two) (by linarith) (by linarith [lam_pos u]) (by linarith : (0 : ℚ) = W - (u - lam u) - 2 * lam u)).mpr
            (by simpa using M_add_one ⟨k - 1, hp_mk⟩)
          exact hM
      refine ⟨hpred, Or.inl ?_⟩
      intro q hq hql
      rcases eq_or_lt_of_le hql with rfl | hlt
      · exact hpred
      · have hq_dy : IsDyadic q := by
          rcases hq.le_one_iff.mp (le_trans hlt.le (lam_le_one u)) with ⟨j, rfl⟩
          exact ⟨j, 1, rfl⟩
        have ht_dy : IsDyadic (u - q) := hd_u.sub hq_dy (le_trans hlt.le (lam_le_self hd_u hu_pos))
        have hW_sub : W - (u - q) = lam u + q := by linarith
        have hM := (hbridge ht_dy (by linarith [hp_eq_am]) (by linarith [hq.pos])
          (isPow2_lam u) (by linarith [hq.pos]) (by linarith) (by linarith : q = W - (u - q) - lam u)).mpr
          (M_wall_sub ⟨k - 1, hp_mk⟩ (hq.mul_two) (by linarith))
        exact hM
    -- Subcase S ≠ 0: transfer to u' = V - 2 * S with nu u' = k - 1!
    have hS_pos : 0 < S := lt_of_le_of_ne hS_ge_zero (Ne.symm hS0)
    have hS_ge_c : lam u ≤ S := by
      have := OnGrid.add_lt_le (lam_pos u) (OnGrid.zero _) hS_grid hS_pos; linarith
    have hS_le_dc : S + lam u ≤ d := by
      have := OnGrid.add_lt_le (lam_pos u) hS_grid (OnGrid.of_le_pow (isPow2_lam u) hd_pow hd_ge_c (OnGrid.self d)) hS_lt_d
      linarith
    set u' := V - 2 * S with hu'_def
    have hu'_eq_M : M u' :=
      (hbridge hd_u (by linarith [hp_eq_am]) (by linarith) hd_pow (by linarith) (by linarith) rfl).mp hu
    have hu'_pos : 0 < u' := by
      have : 2 * S < m := by linarith
      linarith [hp_mk.isDyadic.nonneg, hm_le_half]
    have hnu_u' : nu u' = k - 1 := by
      have hV_g : OnGrid (2 * m) V :=
        (onGrid_lam hp_mk.isDyadic |> OnGrid.of_le_pow ((isPow2_lam a_val).mul_two) (isPow2_lam p_val) hlam_p_ge).add
          (OnGrid.one_of_le_one ((isPow2_lam a_val).mul_two) (by linarith))
      have h2S_g : OnGrid (2 * lam u) (2 * S) := hS_grid.mul_two
      have hV_g' : OnGrid (2 * lam u) V := OnGrid.of_le_pow ((isPow2_lam u).mul_two) ((isPow2_lam a_val).mul_two) (by linarith) hV_g
      have h2c_eq : 2 * lam u = (1 : ℚ) / (2 : ℚ) ^ (k - 1) := by rw [hlam_eq, hpow_k]; field_simp
      have hu'_g : Gamma (k - 1) u' := Gamma.of_onGrid_nonneg hu'_pos.le (by rw [← h2c_eq]; exact hV_g'.sub h2S_g)
      apply le_antisymm (nu_le_of_gamma hu'_g)
      by_contra hlt; push Not at hlt
      have h4c_eq : 4 * lam u = (1 : ℚ) / (2 : ℚ) ^ (k - 2) := by
        have hk2 : k ≥ 2 := by omega
        rw [hlam_eq]
        have : (2 : ℚ) ^ k = 4 * (2 : ℚ) ^ (k - 2) := by
          have : k = (k - 2) + 2 := by omega
          (conv_lhs => rw [this, pow_add]); norm_num; ring
        rw [this]; field_simp
      have hu'_g2 : OnGrid (4 * lam u) u' := by
        rw [h4c_eq]; exact ((gamma_nu hu'_eq_M.isDyadic).mono (by omega : nu u' ≤ k - 2)).to_onGrid
      have hV_g2 : OnGrid (4 * lam u) V := by
        have h4p : IsPow2 (4 * lam u) := by
          have h := ((isPow2_lam u).mul_two).mul_two
          rwa [← mul_assoc, show (2 : ℚ) * 2 = 4 by norm_num] at h
        exact OnGrid.of_le_pow h4p ((isPow2_lam a_val).mul_two) (by linarith [hm_ge]) hV_g
      have h2S_g2 : OnGrid (4 * lam u) (2 * S) := by
        have h := hV_g2.sub hu'_g2
        have heq : V - u' = 2 * S := by linarith [hu'_def]
        rwa [heq] at h
      have hS_g2 : OnGrid (2 * lam u) S := by
        have h1 : OnGrid (2 * (2 * lam u)) (2 * S) := by
          have heq : 4 * lam u = 2 * (2 * lam u) := by ring
          rwa [heq] at h2S_g2
        have h2 := h1.div_two
        have heq : 2 * S / 2 = S := by ring
        rwa [heq] at h2
      have hW_g2 : OnGrid (2 * lam u) W :=
        (OnGrid.of_le_pow ((isPow2_lam u).mul_two) (isPow2_lam a_val) hm_ge (onGrid_lam ha_mk.isDyadic)).add
          (OnGrid.one_of_le_one ((isPow2_lam u).mul_two) (by linarith [hm_le_half, hm_ge]))
      have hd_g2 : OnGrid (2 * lam u) d :=
        OnGrid.of_le_pow ((isPow2_lam u).mul_two) hd_pow
          ((isPow2_lam u).two_mul_le_of_lt hd_pow (by linarith [hS_ge_c, hS_lt_d])) (OnGrid.self d)
      have hu_g2 : OnGrid (2 * lam u) u := by
        have heq : u = W - (d + S) := by linarith [hS_def]
        have h := hW_g2.sub (hd_g2.add hS_g2)
        rwa [← heq] at h
      have := lam_le_of_onGrid ((isPow2_lam u).mul_two) (by linarith [hm_le_half, hm_ge]) hd_u hu_g2
      linarith [lam_pos u]
    have hlam_u' : lam u' = 2 * lam u := by rw [lam, hnu_u', hlam_eq, hpow_k]; field_simp
    -- Apply IH to u'
    have hdih_u' : Dichotomy u' := by
      rcases gamma_nu hu'_eq_M.isDyadic with ⟨un', hun'⟩
      have hun'_pos : 0 < un' := by
        by_contra h0; push Not at h0
        have h0' : un' = 0 := by omega
        rw [h0', Nat.cast_zero, zero_div] at hun'
        linarith [hu'_pos]
      have h1 : M ((un' : ℚ) / (2 : ℚ) ^ nu u') := by rw [← hun']; exact hu'_eq_M
      have h2 : nu ((un' : ℚ) / (2 : ℚ) ^ nu u') = nu u' := by rw [← hun']
      have h3 := ih (nu u', un') (Prod.Lex.left _ _ (by omega : nu u' < k)) hun'_pos h1 h2
      rwa [← hun'] at h3
    -- Transfer helper for |h| < lam u
    have htrans : ∀ {h : ℚ}, IsDyadic (u + h) → -lam u < h → h < lam u →
        (M (u + h) ↔ M (u' + 2 * h)) := by
      intro h ht_dy h1 h2
      have hb := hbridge ht_dy (by linarith [hp_eq_am]) (by linarith) hd_pow (by linarith) (by linarith)
        (by linarith [hS_def] : S - h = W - (u + h) - d)
      have heq : V - 2 * (S - h) = u' + 2 * h := by linarith [hu'_def]
      rwa [heq] at hb
    -- Prove (a): M (u - lam u)
    have hpred : M (u - lam u) := by
      have ht_dy : IsDyadic (u - lam u) := hd_u.sub ⟨k, by rw [hlam_eq]; exact ⟨1, rfl⟩⟩ (lam_le_self hd_u hu_pos)
      by_cases hlt_d : S + lam u < d
      · have hb := (hbridge ht_dy (by linarith [hp_eq_am]) (by linarith [hE_pos, lam_pos u]) hd_pow
          (by linarith [hdl1, lam_pos u]) (by linarith [hS_def])
          (by linarith [hS_def] : S + lam u = W - (u - lam u) - d)).mpr
        apply hb
        have heq : V - 2 * (S + lam u) = u' - lam u' := by linarith [hu'_def, hlam_u']
        rw [heq]; exact hdih_u'.1
      · have heq_d : S + lam u = d := le_antisymm hS_le_dc (not_lt.mp hlt_d)
        have hW_sub : W - (u - lam u) = 2 * d := by linarith [hS_def]
        rcases eq_or_lt_of_le hd_le_m2 with h2dm | h2dm
        · have heqV : u - lam u = V := by linarith [hp_eq_am]
          rw [heqV]; exact M_add_one ⟨k - 1, hp_mk⟩
        · exact (hbridge ht_dy (by linarith [hp_eq_am]) (by linarith [hE_pos, lam_pos u]) (hd_pow.mul_two)
            (by linarith) (by linarith [hd_pow.pos]) (by linarith : (0 : ℚ) = W - (u - lam u) - 2 * d)).mpr
            (by simpa using M_add_one ⟨k - 1, hp_mk⟩)
    refine ⟨hpred, ?_⟩
    rcases hdih_u'.2 with hall_u' | ⟨hemp_u', hnext_u', hemp2_u'⟩
    · left
      intro q hq hql
      rcases eq_or_lt_of_le hql with rfl | hlt
      · exact hpred
      · have hq_dy : IsDyadic q := by
          rcases hq.le_one_iff.mp (le_trans hlt.le (lam_le_one u)) with ⟨j, rfl⟩; exact ⟨j, 1, rfl⟩
        have ht_dy : IsDyadic (u - q) := hd_u.sub hq_dy (le_trans hlt.le (lam_le_self hd_u hu_pos))
        rw [sub_eq_add_neg]
        exact (htrans (h := -q) (by simpa [sub_eq_add_neg] using ht_dy) (by linarith) (by linarith [hq.pos])).mpr
          (by have h1 := hall_u' (2 * q) (hq.mul_two) (by linarith [hlam_u'])
              have heq : u' + 2 * -q = u' - 2 * q := by ring
              rwa [heq])
    · right
      refine ⟨?_, ?_, ?_⟩
      · intro z hz ⟨h1, h2⟩
        have hz_M := (htrans (h := z - u) (by simpa using hz.isDyadic) (by linarith) (by linarith)).mp (by simpa using hz)
        exact hemp_u' (u' + 2 * (z - u)) hz_M ⟨by linarith [hlam_u'], by linarith⟩
      · have ht_dy : IsDyadic (u + lam u / 2) := hd_u.add ⟨k + 1, 1, by rw [hlam_eq, pow_succ]; push_cast; field_simp⟩
        exact (htrans (h := lam u / 2) ht_dy (by linarith [lam_pos u]) (by linarith [lam_pos u])).mpr
          (by have heq : u' + 2 * (lam u / 2) = u' + lam u' / 2 := by linarith [hlam_u']
              rw [heq]; exact hnext_u')
      · intro z hz ⟨h1, h2⟩
        have hz_M := (htrans (h := z - u) (by simpa using hz.isDyadic) (by linarith [lam_pos u]) (by linarith [lam_pos u])).mp (by simpa using hz)
        exact hemp2_u' (u' + 2 * (z - u)) hz_M ⟨by linarith, by linarith [hlam_u']⟩

theorem M_dichotomy {u : ℚ} (hu : M u) (hpos : 0 < u) : Dichotomy u := by
  rcases gamma_nu hu.isDyadic with ⟨num, hnum⟩
  have hnum_pos : 0 < num := by
    by_contra h0; push Not at h0; have : num = 0 := by omega
    subst this; simp at hnum; linarith
  have := M_dichotomy_aux (nu u, num) hnum_pos (by rw [← hnum]; exact hu) (by rw [← hnum])
  rwa [← hnum] at this

-- Section 2b: Limits, Isolated, Well-ordering (Theorem 3.5), Gaps (Cor 3.6), Rounding (Cor 3.7).
-- Appended after part2_structure.lean (inside namespace FusibleProof).

/- ### Section 2b: Structure of `M` (Theorem 3.5, Corollaries 3.6 & 3.7) -/

/-- `IsLimitM u`: `u ∈ M`, `u > 0`, and `u - q ∈ M` for every power `q ≤ lam u`. -/
def IsLimitM (u : ℚ) : Prop :=
  M u ∧ 0 < u ∧ ∀ q, IsPow2 q → q ≤ lam u → M (u - q)

/-- `IsIsolM u`: `u ∈ M`, `u > 0`, and `M ∩ (u - lam u, u) = ∅`. -/
def IsIsolM (u : ℚ) : Prop :=
  M u ∧ 0 < u ∧ ∀ z, M z → ¬ (u - lam u < z ∧ z < u)

lemma M_limit_or_isol {u : ℚ} (hu : M u) (hpos : 0 < u) : IsLimitM u ∨ IsIsolM u := by
  rcases (M_dichotomy hu hpos).2 with hall | ⟨hemp, _, _⟩
  · exact Or.inl ⟨hu, hpos, hall⟩
  · exact Or.inr ⟨hu, hpos, hemp⟩

lemma IsLimitM.not_isol {u : ℚ} (hl : IsLimitM u) : ¬ IsIsolM u := by
  intro hi
  have h1 : M (u - lam u / 2) := hl.2.2 (lam u / 2) (isPow2_lam u |>.div_two) (by linarith [lam_pos u])
  exact hi.2.2 (u - lam u / 2) h1 ⟨by linarith [lam_pos u], by linarith [lam_pos u]⟩

lemma IsIsolM.not_limit {u : ℚ} (hi : IsIsolM u) : ¬ IsLimitM u :=
  fun hl => hl.not_isol hi

lemma IsIsolM.pred_mem {u : ℚ} (hi : IsIsolM u) : M (u - lam u) :=
  (M_dichotomy hi.1 hi.2.1).1

lemma IsIsolM.succ_mem {u : ℚ} (hi : IsIsolM u) : M (u + lam u / 2) := by
  rcases (M_dichotomy hi.1 hi.2.1).2 with hall | ⟨_, hnext, _⟩
  · exact absurd ⟨hi.1, hi.2.1, hall⟩ hi.not_limit
  · exact hnext

lemma IsIsolM.succ_empty {u : ℚ} (hi : IsIsolM u) :
    ∀ z, M z → ¬ (u < z ∧ z < u + lam u / 2) := by
  rcases (M_dichotomy hi.1 hi.2.1).2 with hall | ⟨_, _, hemp⟩
  · exact absurd ⟨hi.1, hi.2.1, hall⟩ hi.not_limit
  · exact hemp

lemma IsIsolM.gap_rule {u : ℚ} (hi : IsIsolM u) {t d S : ℚ}
    (ht_dy : IsDyadic t) (ht1 : u - lam u + 1 < t) (ht2 : t < u + 1)
    (hd : IsPow2 d) (hd1 : d ≤ u + 1 - t) (hd2 : u + 1 - t < 2 * d)
    (hS : S = u + 1 - t - d) :
    M t ↔ M (u - lam u + 1 - 2 * S) :=
  M_dichotomy_d hi.1 hi.2.1 hi.pred_mem hi.2.2 ht_dy ht1 ht2 hd hd1 hd2 hS

lemma M_wall_isLimit {b : ℚ} (hb : M b) : IsLimitM (b + 1) := by
  refine ⟨M_add_one hb, by linarith [hb.nonneg], ?_⟩
  intro q hq hql
  have hlam : lam (b + 1) = lam b := lam_add_one hb.isDyadic
  rw [hlam] at hql
  rcases eq_or_lt_of_le hql with rfl | hlt
  · by_cases hb0 : b = 0
    · subst hb0
      have hnu0 : nu 0 = 0 := (nu_eq_zero_iff_nat (by simpa using IsDyadic.of_nat 0)).mpr ⟨0, by norm_num⟩
      have : lam 0 = 1 := by simp [lam, hnu0]
      rw [this]; simpa using M_zero
    · have hb_pos : 0 < b := lt_of_le_of_ne hb.nonneg (Ne.symm hb0)
      have := M_add_one (M_dichotomy hb hb_pos).1
      simpa [add_sub_right_comm] using this
  · exact M_wall_sub hb hq hlt

lemma M_nat_succ_isLimit (n : ℕ) : IsLimitM ((n + 1 : ℕ) : ℚ) := by
  simpa [Nat.cast_add] using M_wall_isLimit (M_nat n)

lemma IsIsolM.not_nat {u : ℚ} (hi : IsIsolM u) : ¬ ∃ n : ℕ, u = n := by
  rintro ⟨n, rfl⟩
  cases n with
  | zero => exact lt_irrefl (0 : ℚ) (by simpa using hi.2.1)
  | succ m => exact (M_nat_succ_isLimit m).not_isol hi

lemma IsIsolM.lam_le_half {u : ℚ} (hi : IsIsolM u) : lam u ≤ 1 / 2 := by
  have hnu_pos : 0 < nu u := (nu_pos_iff hi.1.isDyadic).mpr hi.not_nat
  rw [lam]
  have : (2 : ℚ) ^ 1 ≤ (2 : ℚ) ^ nu u := pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) hnu_pos
  exact one_div_le_one_div_of_le (by norm_num) (by simpa using this)

lemma IsIsolM.nu_pos {u : ℚ} (hi : IsIsolM u) : 0 < nu u :=
  (nu_pos_iff hi.1.isDyadic).mpr hi.not_nat

lemma IsIsolM.two_mul_lam_le_lam_pred {u : ℚ} (hi : IsIsolM u) :
    2 * lam u ≤ lam (u - lam u) := by
  rcases nu_odd_repr hi.1.isDyadic hi.nu_pos with ⟨a, ⟨c, hc⟩, ha⟩
  have hgp : OnGrid (2 * lam u) (u - lam u) := by
    refine ⟨(c : ℤ), ?_⟩
    have h1 : u - lam u = (a : ℚ) / (2 : ℚ) ^ nu u - (1 : ℚ) / (2 : ℚ) ^ nu u := by
      rw [lam]; congr 1
    rw [h1, show lam u = (1 : ℚ) / (2 : ℚ) ^ nu u from rfl, hc]
    push_cast; field_simp; ring
  exact lam_le_of_onGrid ((isPow2_lam u).mul_two) (by linarith [hi.lam_le_half]) hi.pred_mem.isDyadic hgp

lemma IsIsolM.lam_succ {u : ℚ} (hi : IsIsolM u) : lam (u + lam u / 2) = lam u / 2 := by
  rcases nu_odd_repr hi.1.isDyadic hi.nu_pos with ⟨a, ha, hrepr⟩
  have heq : u + lam u / 2 = ((2 * a + 1 : ℕ) : ℚ) / (2 : ℚ) ^ (nu u + 1) := by
    have h1 : u + lam u / 2 = (a : ℚ) / (2 : ℚ) ^ nu u + (1 : ℚ) / (2 : ℚ) ^ nu u / 2 := by
      rw [lam]; congr 1
    rw [h1, pow_succ]; push_cast; field_simp
  have hnu : nu (u + lam u / 2) = nu u + 1 := by
    rw [heq]; exact nu_eq_of_odd ⟨a, rfl⟩
  rw [lam, hnu, lam, pow_succ]; field_simp

lemma IsIsolM.succ_isIsol {u : ℚ} (hi : IsIsolM u) : IsIsolM (u + lam u / 2) := by
  refine ⟨hi.succ_mem, by linarith [hi.2.1, lam_pos u], ?_⟩
  rw [hi.lam_succ]
  intro z hz ⟨h1, h2⟩
  exact hi.succ_empty z hz ⟨by linarith, h2⟩

/-- Well-ordering of `M`: NO strictly decreasing sequence in `M` exists!
    (Theorem 3.5(S1), proved verbatim from Alon Amit Section 3.3.) -/
theorem M_no_strictAnti : ¬ ∃ f : ℕ → ℚ, (∀ n, M (f n)) ∧ ∀ n, f (n + 1) < f n := by
  intro hex
  -- Existence of least N : ℕ such that M ∩ [0, N + 1] contains a strictly decreasing sequence
  have hN_ex : ∃ N : ℕ, ∃ f : ℕ → ℚ,
      (∀ n, M (f n) ∧ f n ≤ (N + 1 : ℕ)) ∧ ∀ n, f (n + 1) < f n := by
    rcases hex with ⟨f, hfM, hfA⟩
    refine ⟨⌈f 0⌉₊, f, fun n => ⟨hfM n, ?_⟩, hfA⟩
    have hle : f n ≤ f 0 := by
      induction n with
      | zero => exact le_rfl
      | succ n ih => exact le_trans (hfA n).le ih
    have hceil : f 0 ≤ (⌈f 0⌉₊ : ℚ) := Nat.le_ceil _
    push_cast; linarith
  classical
  set N := Nat.find hN_ex
  have hN_spec := Nat.find_spec hN_ex
  -- Everything in M ∩ [0, N] is well-ordered (no strictly decreasing sequence)!
  have hwo_N : ∀ g : ℕ → ℚ, (∀ n, M (g n) ∧ g n ≤ (N : ℚ)) → ¬ ∀ n, g (n + 1) < g n := by
    intro g hg hga
    cases hN : N with
    | zero =>
      have hg0 : g 0 ≤ 0 := by have := (hg 0).2; rw [hN] at this; simpa using this
      have : g 0 = 0 := le_antisymm hg0 (hg 0).1.nonneg
      have : g 1 < 0 := by linarith [hga 0]
      linarith [(hg 1).1.nonneg]
    | succ N' =>
      exact Nat.find_min hN_ex (by omega : N' < Nat.find hN_ex)
        ⟨g, fun n => ⟨(hg n).1, by have := (hg n).2; rw [hN] at this; exact_mod_cast this⟩, hga⟩
  -- Helper: any nonempty subset of M ∩ [0, N] has a minimum!
  have hmin_sub : ∀ (S : ℚ → Prop), (∃ x, S x ∧ M x ∧ x ≤ (N : ℚ)) →
      ∃ m, S m ∧ M m ∧ m ≤ (N : ℚ) ∧ ∀ x, S x → M x → x ≤ (N : ℚ) → m ≤ x := by
    intro S hne
    by_contra hno
    push Not at hno
    rcases hne with ⟨x0, hx0⟩
    have hstep : ∀ x, S x ∧ M x ∧ x ≤ (N : ℚ) → ∃ y, (S y ∧ M y ∧ y ≤ (N : ℚ)) ∧ y < x := by
      intro x hx
      rcases hno x hx.1 hx.2.1 hx.2.2 with ⟨y, hy1, hy2, hy3, hlt⟩
      exact ⟨y, ⟨hy1, hy2, hy3⟩, hlt⟩
    let seq : ℕ → {x : ℚ // S x ∧ M x ∧ x ≤ (N : ℚ)} :=
      Nat.rec ⟨x0, hx0⟩ (fun _ prev =>
        ⟨Classical.choose (hstep prev.1 prev.2), (Classical.choose_spec (hstep prev.1 prev.2)).1⟩)
    exact hwo_N (fun n => (seq n).1) (fun n => ⟨(seq n).2.2.1, (seq n).2.2.2⟩)
      (fun n => (Classical.choose_spec (hstep (seq n).1 (seq n).2)).2)
  -- For any strictly decreasing sequence f in M ∩ [0, N + 1], f is eventually > N!
  have hgt_N : ∀ f : ℕ → ℚ, (∀ n, M (f n) ∧ f n ≤ (N + 1 : ℕ)) → (∀ n, f (n + 1) < f n) →
      ∀ n, (N : ℚ) < f n := by
    intro f hf hfa n
    by_contra hle; push Not at hle
    refine hwo_N (fun k => f (n + k)) (fun k => ⟨(hf (n + k)).1, ?_⟩) (fun k => ?_)
    · induction k with
      | zero => simpa using hle
      | succ k ih => exact le_trans (hfa (n + k)).le ih
    · simpa [Nat.add_assoc] using hfa (n + k)
  -- N ≥ 1 (otherwise f in [0, 1] would contradict M_below_one_iff!)
  have hN_pos : 1 ≤ N := by
    by_contra h0; push Not at h0
    have hN0 : N = 0 := by omega
    rcases hN_spec with ⟨f, hf, hfa⟩
    have hlt1 : ∀ n, f (n + 1) < 1 := by
      intro n
      have h1 : f n ≤ 1 := by
        have hN0' : Nat.find hN_ex = 0 := hN0
        have := (hf n).2; rw [hN0'] at this; norm_num at this; exact this
      linarith [hfa n]
    have hpos : ∀ n, 0 < f (n + 1) := by
      intro n; have := hgt_N f hf hfa (n + 1); rw [hN0] at this; simpa using this
    -- f (n+1) = 1 - 1/2^(k_n) strictly decreasing means k_n strictly decreasing in ℕ!
    have hk_ex : ∀ n, ∃ k : ℕ, 1 ≤ k ∧ f (n + 1) = 1 - (1 : ℚ) / (2 : ℚ) ^ k := fun n => by
      rcases (M_below_one_iff (hlt1 n)).mp (hf (n + 1)).1 with h0' | hk
      · linarith [hpos n]
      · exact hk
    let ks : ℕ → ℕ := fun n => Classical.choose (hk_ex n)
    have hks_dec : ∀ n, ks (n + 1) < ks n := by
      intro n
      have h1 := (Classical.choose_spec (hk_ex n)).2
      have h2 := (Classical.choose_spec (hk_ex (n + 1))).2
      have hlt := hfa (n + 1)
      rw [h1, h2] at hlt
      have : (2 : ℚ) ^ ks (n + 1) < (2 : ℚ) ^ ks n :=
        (one_div_lt_one_div (by positivity) (by positivity)).mp (by linarith)
      exact (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℚ) < 2)).mp this
    exact Nat.lt_irrefl 0 (by
      have : ∀ n, ks n + n ≤ ks 0 := by
        intro n; induction n with
        | zero => omega
        | succ n ih => have := hks_dec n; omega
      have := this (ks 0 + 1); omega)
  -- For y ∈ M ∩ (N, N+1], γ(y) = min(M ∩ [y-1, N]) exists!
  have hgamma_ex : ∀ y : ℚ, M y → (N : ℚ) < y → y ≤ (N + 1 : ℕ) →
      ∃ b, (y - 1 ≤ b) ∧ M b ∧ b ≤ (N : ℚ) ∧ ∀ x, y - 1 ≤ x → M x → x ≤ (N : ℚ) → b ≤ x := by
    intro y _ _ hy2
    apply hmin_sub (fun x => y - 1 ≤ x)
    exact ⟨(N : ℚ), by push_cast at hy2; linarith, M_nat N, le_rfl⟩
  -- For any strictly decreasing sequence f in M ∩ (N, N+1], γ(f n) is eventually constant!
  have hevent_const : ∀ (f : ℕ → ℚ) (hf : ∀ n, M (f n) ∧ f n ≤ (N + 1 : ℕ))
      (hfa : ∀ n, f (n + 1) < f n),
      ∃ b : ℚ, M b ∧ b ≤ (N : ℚ) ∧ ∃ n0 : ℕ, ∀ n ≥ n0,
        (f n - 1 ≤ b) ∧ ∀ x, f n - 1 ≤ x → M x → x ≤ (N : ℚ) → b ≤ x := by
    intro f hf hfa
    let γ : ℕ → ℚ := fun n =>
      Classical.choose (hgamma_ex (f n) (hf n).1 (hgt_N f hf hfa n) (hf n).2)
    have hγ_spec : ∀ n, f n - 1 ≤ γ n ∧ M (γ n) ∧ γ n ≤ (N : ℚ) ∧
        ∀ x, f n - 1 ≤ x → M x → x ≤ (N : ℚ) → γ n ≤ x :=
      fun n => Classical.choose_spec (hgamma_ex (f n) (hf n).1 (hgt_N f hf hfa n) (hf n).2)
    have hγ_anti : ∀ n, γ (n + 1) ≤ γ n := fun n =>
      (hγ_spec (n + 1)).2.2.2 (γ n) (by linarith [hfa n, (hγ_spec n).1])
        (hγ_spec n).2.1 (hγ_spec n).2.2.1
    have hγ_mono_idx : ∀ {i j}, i ≤ j → γ j ≤ γ i := by
      intro i j hij; induction hij with
      | refl => exact le_rfl
      | step _ ih => exact le_trans (hγ_anti _) ih
    -- γ attains a minimum b (else strictly decreasing subsequence in M ∩ [0, N]!)
    rcases hmin_sub (fun x => ∃ n, γ n = x) ⟨γ 0, ⟨0, rfl⟩, (hγ_spec 0).2.1, (hγ_spec 0).2.2.1⟩ with
      ⟨b, ⟨n0, hb0⟩, hbM, hbN, hbmin⟩
    refine ⟨b, hbM, hbN, n0, fun n hn => ?_⟩
    have heq : γ n = b := le_antisymm (by rw [← hb0]; exact hγ_mono_idx hn)
      (hbmin (γ n) ⟨n, rfl⟩ (hγ_spec n).2.1 (hγ_spec n).2.2.1)
    rw [← heq]
    exact ⟨(hγ_spec n).1, (hγ_spec n).2.2.2⟩
  -- Pick the minimum possible b across all strictly decreasing sequences in M ∩ [0, N+1]!
  have hS_ne : ∃ b, (∃ f : ℕ → ℚ, (∀ n, M (f n) ∧ f n ≤ (N + 1 : ℕ)) ∧ (∀ n, f (n + 1) < f n) ∧
      ∃ n0 : ℕ, ∀ n ≥ n0, (f n - 1 ≤ b) ∧ ∀ x, f n - 1 ≤ x → M x → x ≤ (N : ℚ) → b ≤ x) ∧
      M b ∧ b ≤ (N : ℚ) := by
    rcases hN_spec with ⟨f, hf, hfa⟩
    rcases hevent_const f hf hfa with ⟨b, hbM, hbN, n0, hspec⟩
    exact ⟨b, ⟨f, hf, hfa, n0, hspec⟩, hbM, hbN⟩
  rcases hmin_sub _ hS_ne with ⟨b, ⟨f, hf, hfa, n0, hbf⟩, hbM, hbN, hb_least⟩
  -- Discard terms so ∀ n, f n - 1 ≤ b ∧ f n < b + 1 (since b ≤ N < f n, wait: f n < b + 1?
  -- f n is strictly decreasing, and f (n0) - 1 ≤ b, so for n ≥ n0 + 1, f n < f n0 ≤ b + 1!)
  set y : ℕ → ℚ := fun n => f (n0 + 1 + n)
  have hyM : ∀ n, M (y n) := fun n => (hf _).1
  have hy_gtN : ∀ n, (N : ℚ) < y n := fun n => hgt_N f hf hfa _
  have hy_le : ∀ n, y n ≤ (N + 1 : ℕ) := fun n => (hf _).2
  have hy_anti : ∀ n, y (n + 1) < y n := fun n => by simpa [y, Nat.add_assoc] using hfa (n0 + 1 + n)
  have hy_lo : ∀ n, y n - 1 ≤ b := fun n => (hbf _ (by omega)).1
  have hy_hi : ∀ n, y n < b + 1 := fun n => by
    have h1 : f (n0 + 1 + n) < f n0 := by
      have : ∀ k, f (n0 + 1 + k) < f n0 := by
        intro k; induction k with
        | zero => exact hfa n0
        | succ k ih => exact lt_trans (by simpa [Nat.add_assoc] using hfa (n0 + 1 + k)) ih
      exact this n
    linarith [(hbf n0 le_rfl).1]
  have hy_emp : ∀ n x, M x → ¬ (y n - 1 ≤ x ∧ x < b) := by
    intro n x hx ⟨h1, h2⟩
    have hle := (hbf (n0 + 1 + n) (by omega)).2 x h1 hx (le_trans h2.le hbN)
    linarith
  have hb_pos : 0 < b := by
    have hN_q : (1 : ℚ) ≤ (N : ℚ) := by exact_mod_cast hN_pos
    linarith [hy_gtN 0, hy_lo 0, hN_q]
  -- So b is isolated! (Otherwise b - q ∈ [y 0 - 1, b) for small power q ≤ lam b!)
  have hb_isol : IsIsolM b := by
    rcases M_limit_or_isol hbM hb_pos with hl | hi
    · exfalso
      have hgap_pos : 0 < b - (y 0 - 1) := by linarith [hy_hi 0]
      -- Pick k large enough so 1/2^k ≤ lam b and 1/2^k < b - (y 0 - 1)
      have hpow_ex : ∃ k : ℕ, (1 : ℚ) / (2 : ℚ) ^ k ≤ lam b ∧ (1 : ℚ) / (2 : ℚ) ^ k < b - (y 0 - 1) := by
        obtain ⟨k1, hk1⟩ := exists_pow_lt_of_lt_one hgap_pos (by norm_num : (1 / 2 : ℚ) < 1)
        refine ⟨max k1 (nu b), ?_, ?_⟩
        · rw [lam]; exact one_div_le_one_div_of_le (by positivity)
            (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) (le_max_right _ _))
        · calc (1 : ℚ) / (2 : ℚ) ^ max k1 (nu b)
              ≤ (1 : ℚ) / (2 : ℚ) ^ k1 := one_div_le_one_div_of_le (by positivity)
                  (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) (le_max_left _ _))
            _ = (1 / 2 : ℚ) ^ k1 := by rw [one_div_pow]
            _ < b - (y 0 - 1) := hk1
      rcases hpow_ex with ⟨k, hk1, hk2⟩
      have hmem := hl.2.2 _ IsPow2.inv_natPow hk1
      exact hy_emp 0 _ hmem ⟨by linarith, by linarith [show (0 : ℚ) < 1 / 2 ^ k by positivity]⟩
    · exact hi
  set p := b - lam b
  have hpM : M p := hb_isol.pred_mem
  have hp_lt : ∀ n, p < y n - 1 := by
    intro n
    by_contra hle; push Not at hle
    -- p < y n - 1 is guaranteed by M_dichotomy? Wait: y n - 1 ≥ p, and y n - 1 = p contradicts y n < b+1?
    -- Wait: if y n - 1 = p, then y n = p + 1 ∈ M, so we could have y n - 1 = p!
    -- Discard n = 0? If y 0 - 1 = p, then for n ≥ 1, y n < y 0 = p + 1, so y n - 1 < p!
    -- Actually y n ∈ M and y n > p + 1? No, y n - 1 < b and y n - 1 ≥ p!
    -- If y n - 1 = p for some n, then since y n - 1 ≤ b - lam b, wait: y (n+1) - 1 < p, so y (n+1) - 1 ∈ ...
    -- OH: p ∈ M and p < b ≤ N, so by minimality of b, y n - 1 > p!
    rcases eq_or_lt_of_le hle with heq | hlt
    · have := (hbf (n0 + 1 + n) (by omega)).2 p (by linarith) hpM (by linarith [lam_pos b, hbN])
      linarith [lam_pos b]
    · have := (hbf (n0 + 1 + n) (by omega)).2 p (by linarith) hpM (by linarith [lam_pos b, hbN])
      linarith [lam_pos b]
  -- Wait: `p < b`, so if `y n - 1 ≤ p`, then `p` is in `[y n - 1, N]` and `p < b`, contradicting `hb` minimal!
  have hd_le_1 : ∀ n, b + 1 - y n < lam b := fun n => by linarith [hp_lt n]
  -- Leading bit of `b + 1 - y n` is nondecreasing in n and bounded above by `lam b` (so takes finitely many values!)
  have hlead_ex : ∀ n, ∃ e : ℤ, (2 : ℚ) ^ e ≤ b + 1 - y n ∧ b + 1 - y n < 2 * (2 : ℚ) ^ e := by
    intro n
    have hpos : 0 < b + 1 - y n := by linarith [hy_hi n]
    have hdy : IsDyadic (b + 1 - y n) :=
      (hbM.isDyadic.add (IsDyadic.of_nat 1)).sub (hyM n).isDyadic (by push_cast; linarith [hy_hi n])
    rcases bits_head_is_lead hdy hpos with ⟨e, _, _, _, h1, h2⟩
    exact ⟨e, h1, h2⟩
  let es : ℕ → ℤ := fun n => Classical.choose (hlead_ex n)
  have hes_spec : ∀ n, (2 : ℚ) ^ es n ≤ b + 1 - y n ∧ b + 1 - y n < 2 * (2 : ℚ) ^ es n :=
    fun n => Classical.choose_spec (hlead_ex n)
  have hes_mono : ∀ n, es n ≤ es (n + 1) := by
    intro n
    have hlt : b + 1 - y n < b + 1 - y (n + 1) := by linarith [hy_anti n]
    have : (2 : ℚ) ^ es n < 2 * (2 : ℚ) ^ es (n + 1) := by linarith [(hes_spec n).1, (hes_spec (n + 1)).2]
    have hpow : (2 : ℚ) ^ es n < (2 : ℚ) ^ (es (n + 1) + 1) := by
      rw [zpow_add_one₀ (by norm_num : (2 : ℚ) ≠ 0), mul_comm]; exact this
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℚ) < 2)).mp hpow
    omega
  have hes_bdd : ∀ n, es n ≤ 0 := by
    intro n
    have : (2 : ℚ) ^ es n ≤ (2 : ℚ) ^ (0 : ℤ) := by
      simp only [zpow_zero]; linarith [(hes_spec n).1, hd_le_1 n, lam_le_one b]
    exact (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℚ) < 2)).mp this
  -- A nondecreasing sequence of integers bounded above by 0 is eventually constant!
  have hes_const : ∃ d_e : ℤ, ∃ m0 : ℕ, ∀ n ≥ m0, es n = d_e := by
    have hne : ∃ v : ℤ, (∃ n, es n = v) ∧ ∀ n, es n ≤ v := by
      -- Take max via Nat.find on `(-es n).toNat`!
      have hnat_ex : ∃ m : ℕ, ∃ n, (-es n).toNat = m := ⟨(-es 0).toNat, 0, rfl⟩
      let m_min := Nat.find hnat_ex
      rcases Nat.find_spec hnat_ex with ⟨n_max, hn_max⟩
      refine ⟨es n_max, ⟨n_max, rfl⟩, fun n => ?_⟩
      have hge := Nat.find_min' hnat_ex ⟨n, rfl⟩
      have h1 := hes_bdd n
      have h2 := hes_bdd n_max
      omega
    rcases hne with ⟨d_e, ⟨m0, hm0⟩, hmax⟩
    refine ⟨d_e, m0, fun n hn => le_antisymm (hmax n) ?_⟩
    rw [← hm0]
    induction hn with
    | refl => exact le_rfl
    | step _ ih => exact le_trans ih (hes_mono _)
  rcases hes_const with ⟨d_e, m0, hd_const⟩
  set d : ℚ := (2 : ℚ) ^ d_e
  -- Define `z n = p + 1 - 2 * (b + 1 - y (m0 + n) - d)`!
  set z : ℕ → ℚ := fun n => p + 1 - 2 * (b + 1 - y (m0 + n) - d)
  have hzM : ∀ n, M (z n) := fun n => by
    have h1 := (hes_spec (m0 + n)).1
    have h2 := (hes_spec (m0 + n)).2
    rw [hd_const (m0 + n) (by omega)] at h1 h2
    exact (hb_isol.gap_rule (hyM (m0 + n)).isDyadic (by linarith [hp_lt (m0 + n)])
      (by linarith [hy_hi (m0 + n)]) ⟨d_e, rfl⟩ h1 h2 rfl).mp (hyM (m0 + n))
  have hz_le : ∀ n, z n ≤ (N + 1 : ℕ) := fun n => by
    have h1 := (hes_spec (m0 + n)).1
    rw [hd_const (m0 + n) (by omega)] at h1
    have hp_le : p ≤ (N : ℚ) := by linarith [hbN, lam_pos b]
    push_cast; linarith
  have hz_anti : ∀ n, z (n + 1) < z n := fun n => by
    have := hy_anti (m0 + n)
    have hidx : m0 + (n + 1) = m0 + n + 1 := by omega
    simp only [z, hidx]; linarith
  -- By minimality of b, γ(z) ≥ b! But z n - 1 ≤ p < b and p ∈ M ∩ [0, N]! Contradiction!
  rcases hevent_const z (fun n => ⟨hzM n, hz_le n⟩) hz_anti with ⟨b', hb'M, hb'N, k0, hb'spec⟩
  have hle_b : b ≤ b' := hb_least b' ⟨z, fun n => ⟨hzM n, hz_le n⟩, hz_anti, k0, hb'spec⟩ hb'M hb'N
  have hb'_le_p : b' ≤ p := by
    have h1 := (hes_spec (m0 + k0)).1
    rw [hd_const (m0 + k0) (by omega)] at h1
    have hzk0 : z k0 - 1 ≤ p := by simp only [z]; linarith
    exact (hb'spec k0 le_rfl).2 p hzk0 hpM (by linarith [hbN, lam_pos b])
  linarith [lam_pos b]

/-- Well-foundedness of `<` on `{t : ℚ // M t}`. -/
lemma M_wellFounded : WellFounded (fun a b : {t : ℚ // M t} => a.1 < b.1) := by
  refine ⟨fun x => ?_⟩
  by_contra hnot
  have hstep : ∀ a : {t : ℚ // M t}, ¬ Acc (fun u v : {t : ℚ // M t} => u.1 < v.1) a →
      ∃ b : {t : ℚ // M t}, b.1 < a.1 ∧ ¬ Acc (fun u v : {t : ℚ // M t} => u.1 < v.1) b := by
    intro a ha
    by_contra hall; push Not at hall
    exact ha (Acc.intro a fun b hba => hall b hba)
  let seq : ℕ → {a : {t : ℚ // M t} // ¬ Acc (fun u v : {t : ℚ // M t} => u.1 < v.1) a} :=
    Nat.rec ⟨x, hnot⟩ (fun _ prev =>
      ⟨Classical.choose (hstep prev.1 prev.2), (Classical.choose_spec (hstep prev.1 prev.2)).2⟩)
  exact M_no_strictAnti ⟨fun n => (seq n).1.1, fun n => (seq n).1.2,
    fun n => (Classical.choose_spec (hstep (seq n).1 (seq n).2)).1⟩

/-- Every nonempty subset of `M` has a minimum element! -/
lemma M_exists_min {S : ℚ → Prop} (hne : ∃ x, M x ∧ S x) :
    ∃ m, M m ∧ S m ∧ ∀ x, M x → S x → m ≤ x := by
  rcases hne with ⟨x0, hx0M, hx0S⟩
  let A : Set {t : ℚ // M t} := {a | S a.1}
  have hAne : A.Nonempty := ⟨⟨x0, hx0M⟩, hx0S⟩
  let m := M_wellFounded.min A hAne
  refine ⟨m.1, m.2, M_wellFounded.min_mem A hAne, fun x hxM hxS => ?_⟩
  by_contra hlt; push Not at hlt
  exact M_wellFounded.not_lt_min A (show (⟨x, hxM⟩ : {t : ℚ // M t}) ∈ A from hxS) hlt

/-- Closedness (Theorem 3.5(S1)): every `x ≥ 0` outside `M` lies strictly between
    an isolated point `a ∈ M` and its predecessor `a - lam a ∈ M`. -/
lemma M_gap_of_not_mem {x : ℚ} (hx0 : 0 ≤ x) (hxnot : ¬ M x) :
    ∃ a : ℚ, IsIsolM a ∧ a - lam a < x ∧ x < a := by
  have hne : ∃ u, M u ∧ x < u := ⟨((⌈x⌉₊ + 1 : ℕ) : ℚ), M_nat _, by push_cast; linarith [Nat.le_ceil x]⟩
  rcases M_exists_min hne with ⟨a, haM, hxa, hmin⟩
  have ha_pos : 0 < a := lt_of_le_of_lt hx0 hxa
  rcases M_limit_or_isol haM ha_pos with hl | hi
  · exfalso
    obtain ⟨k1, hk1⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hxa) (by norm_num : (1 / 2 : ℚ) < 1)
    have hq_le : (1 : ℚ) / (2 : ℚ) ^ max k1 (nu a) ≤ lam a := by
      rw [lam]; exact one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) (le_max_right _ _))
    have hq_lt : (1 : ℚ) / (2 : ℚ) ^ max k1 (nu a) < a - x := by
      calc (1 : ℚ) / (2 : ℚ) ^ max k1 (nu a)
        _ ≤ (1 : ℚ) / (2 : ℚ) ^ k1 := one_div_le_one_div_of_le (by positivity)
              (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) (le_max_left _ _))
        _ = (1 / 2 : ℚ) ^ k1 := by rw [one_div_pow]
        _ < a - x := hk1
    have hmem := hl.2.2 _ IsPow2.inv_natPow hq_le
    have hle := hmin _ hmem (by linarith)
    linarith [show (0 : ℚ) < 1 / 2 ^ max k1 (nu a) by positivity]
  · refine ⟨a, hi, ?_, hxa⟩
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact hxnot hi.pred_mem
    · have := hmin (a - lam a) hi.pred_mem hlt
      linarith [lam_pos a]

/-- Every `t ∈ M` has an immediate successor `s(t) ∈ M` with `m(t) = s(t) - t = lam (s(t))`. -/
lemma M_exists_succ {t : ℚ} (ht : M t) :
    ∃ a : ℚ, IsIsolM a ∧ t < a ∧ a - lam a = t ∧
      (∀ z, M z → ¬ (t < z ∧ z < a)) ∧
      2 * (a - t) ≤ lam t ∧ lam (a) = a - t := by
  have hne : ∃ u, M u ∧ t < u := ⟨t + 1, M_add_one ht, by linarith⟩
  rcases M_exists_min hne with ⟨a, haM, hta, hmin⟩
  have ha_pos : 0 < a := lt_of_le_of_lt ht.nonneg hta
  rcases M_limit_or_isol haM ha_pos with hl | hi
  · exfalso
    obtain ⟨k1, hk1⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hta) (by norm_num : (1 / 2 : ℚ) < 1)
    have hq_le : (1 : ℚ) / (2 : ℚ) ^ max k1 (nu a) ≤ lam a := by
      rw [lam]; exact one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) (le_max_right _ _))
    have hq_lt : (1 : ℚ) / (2 : ℚ) ^ max k1 (nu a) < a - t := by
      calc (1 : ℚ) / (2 : ℚ) ^ max k1 (nu a)
        _ ≤ (1 : ℚ) / (2 : ℚ) ^ k1 := one_div_le_one_div_of_le (by positivity)
              (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) (le_max_left _ _))
        _ = (1 / 2 : ℚ) ^ k1 := by rw [one_div_pow]
        _ < a - t := hk1
    have hmem := hl.2.2 _ IsPow2.inv_natPow hq_le
    linarith [hmin _ hmem (by linarith), show (0 : ℚ) < 1 / 2 ^ max k1 (nu a) by positivity]
  · have hpred_eq : a - lam a = t := by
      apply le_antisymm
      · by_contra hgt; push Not at hgt
        exact absurd (hmin _ hi.pred_mem hgt) (by linarith [lam_pos a])
      · by_contra hlt; push Not at hlt
        exact hi.2.2 t ht ⟨hlt, hta⟩
    have h2m : 2 * (a - t) ≤ lam t := by
      have := hi.two_mul_lam_le_lam_pred
      rwa [hpred_eq, show lam a = a - t by linarith] at this
    exact ⟨a, hi, hta, hpred_eq, fun z hz ⟨h1, h2⟩ => absurd (hmin z hz h1) (by linarith),
      h2m, by linarith⟩

/-- Corollary 3.6 (Gaps): the successor `s` and gap length `m` of `t ∈ M`. -/
noncomputable def mGap (t : ℚ) : ℚ :=
  @dite _ (M t) (Classical.propDecidable _) (fun h => Classical.choose (M_exists_succ h) - t) (fun _ => 1 / 2)

noncomputable def sNext (t : ℚ) : ℚ := t + mGap t

lemma sNext_spec {t : ℚ} (ht : M t) :
    IsIsolM (sNext t) ∧ t < sNext t ∧ sNext t - lam (sNext t) = t ∧
    (∀ z, M z → ¬ (t < z ∧ z < sNext t)) ∧
    2 * mGap t ≤ lam t ∧ lam (sNext t) = mGap t ∧ IsPow2 (mGap t) ∧ 0 < mGap t ∧
    mGap t ≤ 1 / 2 := by
  have hspec := Classical.choose_spec (M_exists_succ ht)
  have hm_eq : mGap t = Classical.choose (M_exists_succ ht) - t := by simp [mGap, dif_pos ht]
  have heq : sNext t = Classical.choose (M_exists_succ ht) := by
    simp [sNext, hm_eq]
  rw [heq]
  have hlam : lam (Classical.choose (M_exists_succ ht)) = mGap t := by rw [hm_eq]; exact hspec.2.2.2.2.2
  refine ⟨hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1,
    by rw [hm_eq]; exact hspec.2.2.2.2.1, hlam,
    by rw [← hlam]; exact isPow2_lam _, by rw [← hlam]; exact lam_pos _,
    by rw [← hlam]; exact hspec.1.lam_le_half⟩

lemma sNext_unique {t a : ℚ} (ht : M t) (ha : M a) (hgt : t < a)
    (hgap : ∀ z, M z → ¬ (t < z ∧ z < a)) : a = sNext t ∧ a - t = mGap t := by
  have hs := sNext_spec ht
  have heq : a = sNext t := by
    rcases lt_trichotomy a (sNext t) with h | h | h
    · exact absurd ⟨hgt, h⟩ (hs.2.2.2.1 a ha)
    · exact h
    · exact absurd ⟨hs.2.1, h⟩ (hgap (sNext t) hs.1.1)
  exact ⟨heq, by simp [sNext, heq]⟩

lemma IsIsolM.mGap_eq {u : ℚ} (hi : IsIsolM u) : mGap u = lam u / 2 := by
  have h := sNext_unique hi.1 hi.succ_mem (by linarith [lam_pos u]) hi.succ_empty
  linarith [h.2]

lemma mGap_sNext {t : ℚ} (ht : M t) : mGap (sNext t) = mGap t / 2 := by
  have hs := sNext_spec ht
  rw [hs.1.mGap_eq, hs.2.2.2.2.2.1]

lemma M_succ_iter {t : ℚ} (ht : M t) (j : ℕ) :
    let u := t + 2 * mGap t - mGap t / (2 : ℚ) ^ j
    M u ∧ mGap u = mGap t / (2 : ℚ) ^ (j + 1) ∧ IsIsolM u := by
  induction j with
  | zero =>
    have hs := sNext_spec ht
    have heq : t + 2 * mGap t - mGap t / (2 : ℚ) ^ 0 = sNext t := by simp [sNext]; ring
    rw [heq]
    exact ⟨hs.1.1, by rw [mGap_sNext ht]; simp, hs.1⟩
  | succ j ih =>
    rcases ih with ⟨hM, hm, hi⟩
    have hlam : lam (t + 2 * mGap t - mGap t / (2 : ℚ) ^ j) = mGap t / (2 : ℚ) ^ j := by
      have h1 := hi.mGap_eq
      rw [hm, pow_succ] at h1
      have hpos : (0 : ℚ) < (2 : ℚ) ^ j := by positivity
      field_simp at h1 ⊢; linarith
    have hnext_eq : t + 2 * mGap t - mGap t / (2 : ℚ) ^ (j + 1) =
        (t + 2 * mGap t - mGap t / (2 : ℚ) ^ j) + lam (t + 2 * mGap t - mGap t / (2 : ℚ) ^ j) / 2 := by
      rw [hlam, pow_succ]; field_simp; ring
    rw [hnext_eq]
    have hsucc := hi.succ_isIsol
    refine ⟨hsucc.1, ?_, hsucc⟩
    rw [hsucc.mGap_eq, hi.lam_succ, hlam, pow_succ, pow_succ]; field_simp

lemma M_add_two_mGap_isLimit {t : ℚ} (ht : M t) : IsLimitM (t + 2 * mGap t) := by
  -- Use `M_gap_of_not_mem`: if `t + 2*m ∉ M`, it lies in an open gap `(p, a)` containing `u_j` for large `j`!
  have hs := sNext_spec ht
  have hM : M (t + 2 * mGap t) := by
    by_contra hnot
    rcases M_gap_of_not_mem (by linarith [ht.nonneg, hs.2.2.2.2.2.2.2.1]) hnot with ⟨a, hi, h1, h2⟩
    obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr h1) (by norm_num : (1 / 2 : ℚ) < 1)
    have hpos_m := hs.2.2.2.2.2.2.2.1
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos (sub_pos.mpr h1) hpos_m) (by norm_num : (1 / 2 : ℚ) < 1)
    have huj := (M_succ_iter ht k).1
    have hdiv : mGap t / (2 : ℚ) ^ k < t + 2 * mGap t - (a - lam a) := by
      rw [show mGap t / (2 : ℚ) ^ k = mGap t * (1 / 2 : ℚ) ^ k by rw [one_div_pow]; ring]
      calc mGap t * (1 / 2 : ℚ) ^ k < mGap t * ((t + 2 * mGap t - (a - lam a)) / mGap t) :=
            mul_lt_mul_of_pos_left hk hpos_m
        _ = t + 2 * mGap t - (a - lam a) := by field_simp
    exact hi.2.2 _ huj ⟨by linarith, by linarith [div_pos hpos_m (by positivity : (0 : ℚ) < 2 ^ k)]⟩
  have hlam_ge : 2 * mGap t ≤ lam (t + 2 * mGap t) := by
    have h1 : OnGrid (2 * mGap t) t := OnGrid.of_le_pow (hs.2.2.2.2.2.2.1.mul_two) (isPow2_lam t) hs.2.2.2.2.1 (onGrid_lam ht.isDyadic)
    have h2 : OnGrid (2 * mGap t) (2 * mGap t) := OnGrid.self _
    exact lam_le_of_onGrid (hs.2.2.2.2.2.2.1.mul_two) (by linarith [hs.2.2.2.2.2.2.2.2])
      hM.isDyadic (h1.add h2)
  rcases M_limit_or_isol hM (by linarith [ht.nonneg, hs.2.2.2.2.2.2.2.1]) with hl | hi
  · exact hl
  · exfalso
    have hpos_m := hs.2.2.2.2.2.2.2.1
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos (lam_pos (t + 2 * mGap t)) hpos_m) (by norm_num : (1 / 2 : ℚ) < 1)
    have huj := (M_succ_iter ht k).1
    have hdiv : mGap t / (2 : ℚ) ^ k < lam (t + 2 * mGap t) := by
      rw [show mGap t / (2 : ℚ) ^ k = mGap t * (1 / 2 : ℚ) ^ k by rw [one_div_pow]; ring]
      calc mGap t * (1 / 2 : ℚ) ^ k < mGap t * (lam (t + 2 * mGap t) / mGap t) :=
            mul_lt_mul_of_pos_left hk hpos_m
        _ = lam (t + 2 * mGap t) := by field_simp
    exact hi.2.2 _ huj ⟨by linarith, by linarith [div_pos hpos_m (by positivity : (0 : ℚ) < 2 ^ k)]⟩

/-- Corollary 3.6 exact form: every `z ∈ M ∩ (t, t + 2*mGap t)` is `t + 2*m - m/2^j` (clean `Nat.find` proof!). -/
lemma M_between_two_mGap_clean {t z : ℚ} (ht : M t) (hz : M z)
    (h1 : t < z) (h2 : z < t + 2 * mGap t) :
    ∃ j : ℕ, z = t + 2 * mGap t - mGap t / (2 : ℚ) ^ j := by
  have hpos_m := (sNext_spec ht).2.2.2.2.2.2.2.1
  have hex : ∃ j : ℕ, z ≤ t + 2 * mGap t - mGap t / (2 : ℚ) ^ j := by
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (div_pos (sub_pos.mpr h2) hpos_m) (by norm_num : (1 / 2 : ℚ) < 1)
    refine ⟨K, ?_⟩
    have : mGap t / (2 : ℚ) ^ K < t + 2 * mGap t - z := by
      rw [show mGap t / (2 : ℚ) ^ K = mGap t * (1 / 2 : ℚ) ^ K by rw [one_div_pow]; ring]
      calc mGap t * (1 / 2 : ℚ) ^ K < mGap t * ((t + 2 * mGap t - z) / mGap t) :=
            mul_lt_mul_of_pos_left hK hpos_m
        _ = t + 2 * mGap t - z := by field_simp
    linarith
  classical
  set j := Nat.find hex
  have hj_le : z ≤ t + 2 * mGap t - mGap t / (2 : ℚ) ^ j := Nat.find_spec hex
  cases hj : j with
  | zero =>
    rw [hj] at hj_le
    have : z ≤ sNext t := by
      simp only [pow_zero, div_one] at hj_le
      rw [sNext]; linarith
    rcases eq_or_lt_of_le this with heq | hlt
    · exact ⟨0, by simp only [pow_zero, div_one]; rw [sNext] at heq; linarith⟩
    · exact absurd ⟨h1, hlt⟩ ((sNext_spec ht).2.2.2.1 z hz)
  | succ j' =>
    rw [hj] at hj_le
    have hgt : t + 2 * mGap t - mGap t / (2 : ℚ) ^ j' < z := by
      have := Nat.find_min hex (by omega : j' < Nat.find hex); linarith
    rcases eq_or_lt_of_le hj_le with heq | hlt
    · exact ⟨j' + 1, heq⟩
    · exfalso
      have hu := M_succ_iter ht j'
      have hlam : lam (t + 2 * mGap t - mGap t / (2 : ℚ) ^ j') = mGap t / (2 : ℚ) ^ j' := by
        have h1 := hu.2.2.mGap_eq
        rw [hu.2.1, pow_succ] at h1
        have hpos : (0 : ℚ) < (2 : ℚ) ^ j' := by positivity
        field_simp at h1 ⊢; linarith
      have hnext : (t + 2 * mGap t - mGap t / (2 : ℚ) ^ j') + lam (t + 2 * mGap t - mGap t / (2 : ℚ) ^ j') / 2 =
          t + 2 * mGap t - mGap t / (2 : ℚ) ^ (j' + 1) := by
        rw [hlam, pow_succ]; field_simp; ring
      exact hu.2.2.succ_empty z hz ⟨hgt, by rwa [hnext]⟩

/-- No limit of `M` lies strictly between `t` and `t + 2 * mGap t`. -/
lemma M_no_limit_between_two_mGap {t z : ℚ} (ht : M t) (hl : IsLimitM z)
    (h1 : t < z) : t + 2 * mGap t ≤ z := by
  by_contra hlt; push Not at hlt
  rcases M_between_two_mGap_clean ht hl.1 h1 hlt with ⟨j, rfl⟩
  exact hl.not_isol (M_succ_iter ht j).2.2

/-- Corollary 3.7 (Rounding): rounding a point of `M` up or down to a multiple of a power `p ≤ 1`
    stays in `M`, and a strict upward rounding is a limit! -/
lemma M_round_up {t H p : ℚ} (ht : M t) (hp : IsPow2 p) (hp1 : p ≤ 1)
    (hH_grid : OnGrid p H) (h1 : t ≤ H) (h2 : H < t + p) :
    M H ∧ (t < H → IsLimitM H) := by
  rcases eq_or_lt_of_le h1 with rfl | hlt
  · exact ⟨ht, fun h => absurd h (lt_irrefl _)⟩
  · have hM : M H := by
      by_contra hnot
      rcases M_gap_of_not_mem (le_trans ht.nonneg h1) hnot with ⟨a, hi, hga1, hga2⟩
      have hm_gt : p < lam a := by
        by_contra hle; push Not at hle
        have h1g : OnGrid (lam a) H := OnGrid.of_le_pow (isPow2_lam a) hp (by
          rcases (isPow2_lam a).le_or_le hp with h | h; exact h; linarith) hH_grid
        have := OnGrid.add_lt_le (lam_pos a) h1g (onGrid_lam hi.1.isDyadic) hga2
        linarith
      have hpg_a : OnGrid p a := OnGrid.of_le_pow hp (isPow2_lam a) hm_gt.le (onGrid_lam hi.1.isDyadic)
      have hpg_pred : OnGrid p (a - lam a) :=
        hpg_a.sub (OnGrid.of_le_pow hp (isPow2_lam a) hm_gt.le (OnGrid.self _))
      have hle_t : t ≤ a - lam a := by
        by_contra hgt; push Not at hgt; exact hi.2.2 t ht ⟨hgt, lt_trans hlt hga2⟩
      have := OnGrid.add_lt_le hp.pos hpg_pred hH_grid hga1
      linarith
    have hl : IsLimitM H := by
      rcases M_limit_or_isol hM (lt_of_le_of_lt ht.nonneg hlt) with hl | hi
      · exact hl
      · exfalso
        have hlam_ge : p ≤ lam H := lam_le_of_onGrid hp hp1 hM.isDyadic hH_grid
        exact hi.2.2 t ht ⟨by linarith, hlt⟩
    exact ⟨hM, fun _ => hl⟩

lemma M_round_down {t H p : ℚ} (ht : M t) (hp : IsPow2 p) (_hp1 : p ≤ 1)
    (hH_grid : OnGrid p H) (h1 : H ≤ t) (h2 : t < H + p) : M H := by
  rcases eq_or_lt_of_le h1 with rfl | hlt
  · exact ht
  · by_contra hnot
    rcases M_gap_of_not_mem (by
      by_contra hneg; push Not at hneg
      have := OnGrid.add_lt_le hp.pos hH_grid (OnGrid.zero p) hneg
      linarith [ht.nonneg]) hnot with ⟨a, hi, hga1, hga2⟩
    have hlam_le_or : p < lam a := by
      by_contra hle; push Not at hle
      have h1g : OnGrid (lam a) H := OnGrid.of_le_pow (isPow2_lam a) hp hle hH_grid
      have := OnGrid.add_lt_le (lam_pos a) h1g (onGrid_lam hi.1.isDyadic) hga2
      have h2t : t < a := by
        by_contra hge; push Not at hge
        have h3 := OnGrid.add_lt_le (lam_pos a) h1g (onGrid_lam hi.1.isDyadic) hga2
        exact absurd (lt_of_le_of_lt hge h2) (by linarith)
      exact hi.2.2 t ht ⟨by linarith, h2t⟩
    have hpg_a : OnGrid p a := OnGrid.of_le_pow hp (isPow2_lam a) hlam_le_or.le (onGrid_lam hi.1.isDyadic)
    have hstep := OnGrid.add_lt_le hp.pos hH_grid hpg_a hga2
    exact hi.2.2 t ht ⟨by linarith, by linarith⟩

-- Section 3: Digit test (Prop 4.1) & Nested rows (Lemma 4.2)
-- Section 4: Block data (xOf, UOf, mOf, wOf, COf, AOf), Block lemma (Lemma 5.1), M ⊆ F (Cor 5.2).
-- Appended after part2b_wellorder.lean (inside namespace FusibleProof).

/- ### Section 3: Digit test and nested rows (Proposition 4.1 & Lemma 4.2) -/

/-- `(a, D)` is admissible: `a ∈ M`, `D` dyadic, `D ≤ lam a`. -/
def Admissible (a D : ℚ) : Prop := M a ∧ IsDyadic D ∧ D ≤ lam a

lemma Admissible.wall_step {a D d S : ℚ} (hadm : Admissible a D)
    (hl : IsLimitM a) (hd : IsPow2 d) (hD : D = d + S) (hS_dy : IsDyadic S) (hS_lt : S < d) :
    Admissible (a - d) S ∧ (a - d) + 1 - S = a + 1 - D := by
  have hd_le : d ≤ lam a := by linarith [hS_dy.nonneg, hadm.2.2]
  have ham : M (a - d) := hl.2.2 d hd hd_le
  have ha_g : OnGrid d a := OnGrid.of_le_pow hd (isPow2_lam a) hd_le (onGrid_lam hadm.1.isDyadic)
  have had_g : OnGrid d (a - d) := ha_g.sub (OnGrid.self d)
  have hd_le_lam : d ≤ lam (a - d) :=
    lam_le_of_onGrid hd (le_trans hd_le (lam_le_one a)) ham.isDyadic had_g
  exact ⟨⟨ham, hS_dy, le_trans hS_lt.le hd_le_lam⟩, by linarith⟩

lemma Admissible.isol_step {a D d S : ℚ} (hadm : Admissible a D)
    (hi : IsIsolM a) (hd : IsPow2 d) (hd1 : d ≤ D) (hd2 : D < 2 * d)
    (hS : S = D - d) (hS_dy : IsDyadic S) :
    Admissible (a - lam a) (2 * S) ∧ (M (a + 1 - D) ↔ M ((a - lam a) + 1 - 2 * S)) := by
  have hd_le : d ≤ lam a := le_trans hd1 hadm.2.2
  have hS_lt_d : S < d := by linarith
  have h2S_le : 2 * S ≤ lam (a - lam a) := by
    have := hi.two_mul_lam_le_lam_pred; linarith
  refine ⟨⟨hi.pred_mem, hS_dy.mul_two, h2S_le⟩, ?_⟩
  rcases eq_or_lt_of_le hadm.2.2 with hEq | hLt
  · -- D = lam a, so d = lam a, S = 0, both sides are the wall `a - lam a + 1`!
    have hd_eq : d = lam a := hd.eq_of_lt_two_mul (isPow2_lam a) hd_le (by linarith)
    have hS0 : S = 0 := by linarith
    rw [hEq, hS0, mul_zero, sub_zero, show a + 1 - lam a = a - lam a + 1 by ring]
  · have ht_dy : IsDyadic (a + 1 - D) :=
      (hadm.1.isDyadic.add (IsDyadic.of_nat 1)).sub hadm.2.1
        (by push_cast; linarith [hadm.1.nonneg, lam_le_one a])
    exact hi.gap_rule ht_dy (by linarith) (by linarith [hd.pos]) hd (by linarith) (by linarith)
      (by linarith)

/-- Helper: if `D` is a positive power of 2 (single bit) and `Admissible y D`, then `M (y + 1 - D)`. -/
lemma M_of_admissible_single_bit {y D : ℚ} (hadm : Admissible y D) (hD : IsPow2 D) :
    M (y + 1 - D) := by
  rcases eq_or_lt_of_le hadm.2.2 with rfl | hlt
  · by_cases hy0 : y = 0
    · subst hy0
      have hnu0 : nu 0 = 0 := (nu_eq_zero_iff_nat (by simpa using IsDyadic.of_nat 0)).mpr ⟨0, by norm_num⟩
      have : lam 0 = 1 := by simp [lam, hnu0]
      rw [this]; simpa using M_zero
    · have hy_pos : 0 < y := lt_of_le_of_ne hadm.1.nonneg (Ne.symm hy0)
      have := M_add_one (M_dichotomy hadm.1 hy_pos).1
      simpa [add_sub_right_comm] using this
  · exact M_wall_sub hadm.1 hD hlt

/-- Helper: `Dom xs ys` length comparison. -/
lemma Dom.length_le {xs ys : List ℤ} (h : Dom xs ys) : xs.length ≤ ys.length := by
  induction h with
  | nil => exact Nat.zero_le _
  | cons _ _ ih => simp; omega

/-- Helper: `Dom` on head and tail. -/
lemma Dom.head_le {x y : ℤ} {xs ys : List ℤ} (h : Dom (x :: xs) (y :: ys)) : x ≤ y := by
  cases h with | cons hxy _ => exact hxy

lemma Dom.tail {x y : ℤ} {xs ys : List ℤ} (h : Dom (x :: xs) (y :: ys)) : Dom xs ys := by
  cases h with | cons _ h' => exact h'

/-- Helper: for any `e` in `xs`, `bitsVal xs ≥ 2^e`, and `bitsVal (a :: as) = 2^a + bitsVal as`. -/
lemma Dom.nil_iff {xs : List ℤ} : Dom xs [] ↔ xs = [] := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact Dom.nil []

/-- Clean helper: `as ⊑ y :: as` when `StrictDesc (y :: as)`. -/
lemma Dom.tail_le_self {y : ℤ} : ∀ {as : List ℤ}, StrictDesc (y :: as) → Dom as (y :: as)
  | [], _ => Dom.nil _
  | a :: rest, ⟨hay, hsd⟩ => Dom.cons (le_of_lt hay) (Dom.tail_le_self hsd)

lemma Dom.tail_dom_of_dom {xs ys : List ℤ} (h : Dom xs ys) (hsd_y : StrictDesc ys) :
    Dom xs.tail ys := by
  cases xs with
  | nil => exact Dom.nil _
  | cons _ as =>
    cases ys with
    | nil => rw [Dom.nil_iff] at h; cases h
    | cons _ _ => exact Dom.trans h.tail (Dom.tail_le_self hsd_y)

/-- Clean version of `nested_rows_aux` handling all 4 cases cleanly! -/
theorem nested_rows {x y D E : ℚ} (hx : Admissible x E) (hy : Admissible y D)
    (hxy : x ≤ y) (hdom : DyadDom D E) (hxM : M (x + 1 - E)) : M (y + 1 - D) := by
  have aux : ∀ (N : ℕ) {x y D E : ℚ},
      (bits D).length + (bits E).length ≤ N →
      Admissible x E → Admissible y D → x ≤ y → DyadDom D E →
      M (x + 1 - E) → M (y + 1 - D) := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro x y D E hN hx hy hxy hdom hxM
      cases hbD : bits D with
      | nil =>
        have hD0 : D = 0 := by have := bits_val hy.2.1; rw [hbD, bitsVal] at this; exact this.symm
        rw [hD0, sub_zero]; exact M_add_one hy.1
      | cons ed restD =>
        cases restD with
        | nil =>
          exact M_of_admissible_single_bit hy
            ⟨ed, by have := bits_val hy.2.1; rw [hbD, bitsVal, bitsVal] at this; linarith⟩
        | cons ed2 restD2 =>
          have hE_len : 2 ≤ (bits E).length := by
            have := (show Dom (bits D) (bits E) from hdom).length_le
            rw [hbD] at this; simp at this; omega
          cases hbE : bits E with
          | nil => rw [hbE] at hE_len; simp at hE_len
          | cons ee restE =>
            have hx_pos : 0 < x := by
              by_contra hx0; push Not at hx0
              have hxe : x = 0 := le_antisymm hx0 hx.1.nonneg
              subst hxe
              have hE_pos : 0 < E := by
                have := bits_val hx.2.1; rw [hbE] at this
                linarith [bitsVal_pos_of_ne_nil (List.cons_ne_nil ee restE)]
              rcases (M_below_one_iff (by linarith)).mp hxM with h0 | ⟨k, _, hk⟩
              · have : E = 1 := by linarith
                have h1 : bits E = [0] := by rw [this]; simpa using bits_two_zpow 0
                rw [h1] at hE_len; simp at hE_len
              · have : E = (2 : ℚ) ^ (-(k : ℤ)) := by
                  rw [zpow_neg, zpow_natCast, ← one_div]; linarith
                have h1 : bits E = [-(k : ℤ)] := by rw [this]; exact bits_two_zpow _
                rw [h1] at hE_len; simp at hE_len
            have hy_pos : 0 < y := lt_of_lt_of_le hx_pos hxy
            set d : ℚ := (2 : ℚ) ^ ed
            set T : ℚ := bitsVal (ed2 :: restD2)
            set e : ℚ := (2 : ℚ) ^ ee
            set S : ℚ := bitsVal restE
            have hD_eq : D = d + T := by have := bits_val hy.2.1; rw [hbD, bitsVal] at this; exact this.symm
            have hE_eq : E = e + S := by have := bits_val hx.2.1; rw [hbE, bitsVal] at this; exact this.symm
            have hT_dy : IsDyadic T := bits_isDyadic_of_list _
            have hS_dy : IsDyadic S := bits_isDyadic_of_list _
            have hT_lt : T < d := bitsVal_tail_lt_head (by rw [← hbD]; exact bits_strictDesc D)
            have hS_lt : S < e := bitsVal_tail_lt_head (by rw [← hbE]; exact bits_strictDesc E)
            have hd_pow : IsPow2 d := ⟨ed, rfl⟩
            have he_pow : IsPow2 e := ⟨ee, rfl⟩
            have hde_q : d ≤ e := zpow_le_zpow_right₀ (by norm_num : (1 : ℚ) ≤ 2)
              (by have := (show Dom (bits D) (bits E) from hdom); rw [hbD, hbE] at this; exact this.head_le)
            have hT_bits : bits T = ed2 :: restD2 := by
              rw [show T = D - d by linarith]; exact bits_tail_eq hy.2.1 hbD
            have hS_bits : bits S = restE := by
              rw [show S = E - e by linarith]; exact bits_tail_eq hx.2.1 hbE
            have hTS_dom : DyadDom T S := by
              unfold DyadDom; rw [hT_bits, hS_bits]
              have := (show Dom (bits D) (bits E) from hdom); rw [hbD, hbE] at this; exact this.tail
            have hS_dom_2S : DyadDom S (2 * S) := by
              unfold DyadDom; rw [bits_two_mul hS_dy]
              have aux_l : ∀ l : List ℤ, Dom l (l.map (· + 1)) := fun l => by
                induction l with
                | nil => exact Dom.nil _
                | cons a as iha => exact Dom.cons (by dsimp only; omega) iha
              exact aux_l _
            rcases M_limit_or_isol hx.1 hx_pos with hxL | hxI
            · rcases M_limit_or_isol hy.1 hy_pos with hyL | hyI
              · -- (limit, limit)
                have ⟨hx', hxeq⟩ := hx.wall_step hxL he_pow hE_eq hS_dy hS_lt
                have ⟨hy', hyeq⟩ := hy.wall_step hyL hd_pow hD_eq hT_dy hT_lt
                rw [← hyeq]
                exact ih ((bits T).length + (bits S).length)
                  (by rw [hT_bits, hS_bits]; rw [hbD, hbE] at hN; simp at hN ⊢; omega)
                  le_rfl hx' hy' (by linarith) hTS_dom (by rwa [hxeq])
              · -- (limit, isol): advance only y!
                have hx_lt_y : x < y := by
                  rcases eq_or_lt_of_le hxy with rfl | h; exact absurd hxL hyI.not_limit; exact h
                have hxy' : x ≤ y - lam y := by
                  by_contra hgt; push Not at hgt; exact hyI.2.2 x hx.1 ⟨hgt, hx_lt_y⟩
                have ⟨hy', hym⟩ := hy.isol_step hyI hd_pow (by linarith [hT_dy.nonneg]) (by linarith) (by linarith) hT_dy
                have h2T_dom : DyadDom (2 * T) E :=
                  DyadDom.trans (by
                    have := DyadDom.two_rem_self hy.2.1 hbD
                    simpa [show D - (2 : ℚ) ^ ed = T by linarith] using this) hdom
                exact hym.mpr (ih ((bits (2 * T)).length + (bits E).length)
                  (by rw [bits_two_mul hT_dy, hT_bits]; rw [hbD] at hN; simp at hN ⊢; omega)
                  le_rfl hx hy' hxy' h2T_dom hxM)
            · rcases M_limit_or_isol hy.1 hy_pos with hyL | hyI
              · -- (isol, limit): since d ≤ e ≤ E ≤ lam x, both x and y are on dℤ!
                have hx_lt_y : x < y := by
                  rcases eq_or_lt_of_le hxy with rfl | h; exact absurd hyL hxI.not_limit; exact h
                have hdx : d ≤ lam x := by linarith [hde_q, hE_eq, hS_dy.nonneg, hx.2.2]
                have hxy' : x - lam x ≤ y - d := by
                  have h1 := OnGrid.of_le_pow hd_pow (isPow2_lam x) hdx (onGrid_lam hx.1.isDyadic)
                  have h2 := OnGrid.of_le_pow hd_pow (isPow2_lam y) (by linarith [hT_dy.nonneg, hy.2.2]) (onGrid_lam hy.1.isDyadic)
                  have := OnGrid.add_lt_le hd_pow.pos h1 h2 hx_lt_y
                  linarith [lam_pos x]
                have ⟨hx', hxm⟩ := hx.isol_step hxI he_pow (by linarith [hS_dy.nonneg]) (by linarith) (by linarith) hS_dy
                have ⟨hy', hyeq⟩ := hy.wall_step hyL hd_pow hD_eq hT_dy hT_lt
                rw [← hyeq]
                exact ih ((bits T).length + (bits (2 * S)).length)
                  (by rw [hT_bits, bits_two_mul hS_dy, hS_bits]; rw [hbD, hbE] at hN; simp at hN ⊢; omega)
                  le_rfl hx' hy' hxy' (DyadDom.trans hTS_dom hS_dom_2S) (hxm.mp hxM)
              · -- (isol, isol)
                have hxy' : x - lam x ≤ y - lam y := by
                  rcases eq_or_lt_of_le hxy with rfl | hlt
                  · exact le_rfl
                  · by_contra hgt; push Not at hgt
                    exact hyI.2.2 x hx.1 ⟨by linarith [lam_pos x], hlt⟩
                have ⟨hx', hxm⟩ := hx.isol_step hxI he_pow (by linarith [hS_dy.nonneg]) (by linarith) (by linarith) hS_dy
                have ⟨hy', hym⟩ := hy.isol_step hyI hd_pow (by linarith [hT_dy.nonneg]) (by linarith) (by linarith) hT_dy
                have h2dom : DyadDom (2 * T) (2 * S) := by
                  unfold DyadDom; rw [bits_two_mul hT_dy, bits_two_mul hS_dy]
                  have aux_m : ∀ {l1 l2 : List ℤ}, Dom l1 l2 → Dom (l1.map (· + 1)) (l2.map (· + 1)) := by
                    intro l1 l2 hd'; induction hd' with
                    | nil => exact Dom.nil _
                    | cons hle _ iha => exact Dom.cons (by dsimp only; omega) iha
                  exact aux_m hTS_dom
                exact hym.mpr (ih ((bits (2 * T)).length + (bits (2 * S)).length)
                  (by rw [bits_two_mul hT_dy, bits_two_mul hS_dy, hT_bits, hS_bits]; rw [hbD, hbE] at hN; simp at hN ⊢; omega)
                  le_rfl hx' hy' hxy' h2dom (hxm.mp hxM))
  exact aux ((bits D).length + (bits E).length) le_rfl hx hy hxy hdom hxM

/-- Convenient specialization: same state `x`, `D ⊑ E`. -/
lemma nested_rows_same {x D E : ℚ} (hE : Admissible x E) (hD : Admissible x D)
    (hdom : DyadDom D E) (hM : M (x + 1 - E)) : M (x + 1 - D) :=
  nested_rows hE hD le_rfl hdom hM

/- ### Section 4: Block data, Block lemma (Lemma 5.1), and `M ⊆ IsFusible` (Corollary 5.2) -/

/-- For `r ≥ 1`, `xOf r = max(M ∩ [0, r - 1])`. -/
lemma M_exists_max_le {t : ℚ} (ht : 0 ≤ t) :
    ∃ x : ℚ, M x ∧ x ≤ t ∧ ∀ z, M z → z ≤ t → z ≤ x := by
  -- Use `M_gap_of_not_mem` if `t ∉ M`, else `t` itself!
  by_cases hM : M t
  · exact ⟨t, hM, le_rfl, fun _ _ h => h⟩
  · rcases M_gap_of_not_mem ht hM with ⟨a, hi, h1, h2⟩
    refine ⟨a - lam a, hi.pred_mem, h1.le, fun z hz hzt => ?_⟩
    by_contra hgt; push Not at hgt
    exact hi.2.2 z hz ⟨hgt, lt_of_le_of_lt hzt h2⟩

noncomputable def xOf (r : ℚ) : ℚ :=
  if h : 1 ≤ r then Classical.choose (M_exists_max_le (sub_nonneg.mpr h)) else 0

lemma xOf_spec {r : ℚ} (hr : 1 ≤ r) :
    let x := xOf r
    M x ∧ x + 1 ≤ r ∧ r < x + 1 + mGap x ∧ ∀ z, M z → z ≤ r - 1 → z ≤ x := by
  have hspec := Classical.choose_spec (M_exists_max_le (sub_nonneg.mpr hr))
  have hx_eq : xOf r = Classical.choose (M_exists_max_le (sub_nonneg.mpr hr)) := by
    simp [xOf, dif_pos hr]
  rw [hx_eq]
  refine ⟨hspec.1, by linarith [hspec.2.1], ?_, hspec.2.2⟩
  by_contra hge; push Not at hge
  have hs := sNext_spec hspec.1
  have := hspec.2.2 (sNext (Classical.choose (M_exists_max_le (sub_nonneg.mpr hr)))) hs.1.1 (by simp [sNext]; linarith)
  linarith [hs.2.1]

/-- For `r ≥ 1`, there is a unique power `w ≤ mGap (xOf r)` such that
    `xOf r + 1 + mGap (xOf r) - w ≤ r < xOf r + 1 + mGap (xOf r) - w / 2`. -/
lemma exists_block_param {r : ℚ} (hr : 1 ≤ r) :
    let x := xOf r
    let m := mGap x
    ∃ w : ℚ, IsPow2 w ∧ w ≤ m ∧ x + 1 + m - w ≤ r ∧ r < x + 1 + m - w / 2 := by
  have hx := xOf_spec hr
  set x := xOf r
  set m := mGap x
  have hm_pos : 0 < m := (sNext_spec hx.1).2.2.2.2.2.2.2.1
  have hm_pow : IsPow2 m := (sNext_spec hx.1).2.2.2.2.2.2.1
  have hrem_pos : 0 < x + 1 + m - r := by linarith [hx.2.2.1]
  have hrem_le : x + 1 + m - r ≤ m := by linarith [hx.2.1]
  have hex : ∃ n : ℕ, m / (2 : ℚ) ^ n < x + 1 + m - r := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hrem_pos hm_pow.pos) (by norm_num : (1 / 2 : ℚ) < 1)
    refine ⟨n, ?_⟩
    rw [show m / (2 : ℚ) ^ n = m * (1 / 2 : ℚ) ^ n by rw [one_div_pow]; ring]
    exact calc m * (1 / 2 : ℚ) ^ n < m * ((x + 1 + m - r) / m) := mul_lt_mul_of_pos_left hn hm_pos
      _ = x + 1 + m - r := by field_simp
  classical
  set n := Nat.find hex
  have h1 : m / (2 : ℚ) ^ n < x + 1 + m - r := Nat.find_spec hex
  cases hn : n with
  | zero =>
    rw [hn, pow_zero, div_one] at h1
    linarith
  | succ n' =>
    have hge := Nat.find_min hex (by omega : n' < Nat.find hex)
    push Not at hge
    have hw'_pow : IsPow2 (m / (2 : ℚ) ^ n') := hm_pow.div ⟨(n' : ℤ), by rw [zpow_natCast]⟩
    have hw'_le : m / (2 : ℚ) ^ n' ≤ m := div_le_self hm_pos.le (one_le_pow₀ (by norm_num : (1 : ℚ) ≤ 2))
    refine ⟨m / (2 : ℚ) ^ n', hw'_pow, hw'_le, by linarith, ?_⟩
    have hhalf : m / (2 : ℚ) ^ n' / 2 = m / (2 : ℚ) ^ n := by rw [hn, pow_succ]; field_simp
    linarith

noncomputable def wOf (r : ℚ) : ℚ :=
  if h : 1 ≤ r then Classical.choose (exists_block_param h) else 1

noncomputable def COf (r : ℚ) : ℚ :=
  if 1 ≤ r then xOf r + 2 * mGap (xOf r) - wOf r else 0

noncomputable def AOf (r : ℚ) : ℚ :=
  if 1 ≤ r then 2 * r - 1 - COf r else if 0 < r then 2 * r - 1 else 0

lemma block_spec {r : ℚ} (hr : 1 ≤ r) :
    let x := xOf r; let U := x + 1; let m := mGap x; let w := wOf r
    let C := COf r; let A := AOf r
    M x ∧ U ≤ r ∧ r < U + m ∧ IsPow2 w ∧ w ≤ m ∧
    U + m - w ≤ r ∧ r < U + m - w / 2 ∧
    C = x + 2 * m - w ∧ A = 2 * r - 1 - C ∧
    C ≤ U - w ∧ U - w ≤ A ∧ A < U ∧ U ≤ r ∧
    A - C < 1 - m ∧ (r = (C + A + 1) / 2) ∧ |C - A| < 1 := by
  have hx := xOf_spec hr
  have hw := Classical.choose_spec (exists_block_param hr)
  have hw_eq : wOf r = Classical.choose (exists_block_param hr) := by rw [wOf, dif_pos hr]
  have hm := sNext_spec hx.1
  have hC : COf r = xOf r + 2 * mGap (xOf r) - wOf r := by rw [COf, if_pos hr]
  have hA : AOf r = 2 * r - 1 - COf r := by rw [AOf, if_pos hr]
  have hw1 : IsPow2 (wOf r) := by rw [hw_eq]; exact hw.1
  have hw2 : wOf r ≤ mGap (xOf r) := by rw [hw_eq]; exact hw.2.1
  have hw3 : xOf r + 1 + mGap (xOf r) - wOf r ≤ r := by rw [hw_eq]; exact hw.2.2.1
  have hw4 : r < xOf r + 1 + mGap (xOf r) - wOf r / 2 := by rw [hw_eq]; exact hw.2.2.2
  have h2m : 2 * mGap (xOf r) ≤ 1 := le_trans hm.2.2.2.2.1 (lam_le_one (xOf r))
  have hm_pos : 0 < mGap (xOf r) := hm.2.2.2.2.2.2.2.1
  have hCU : COf r ≤ xOf r + 1 - wOf r := by linarith only [hC, h2m]
  have hUA : xOf r + 1 - wOf r ≤ AOf r := by linarith only [hC, hA, hw3]
  have hAU : AOf r < xOf r + 1 := by linarith only [hC, hA, hw4]
  have hAC : AOf r - COf r < 1 - mGap (xOf r) := by linarith only [hC, hA, hw4, hw2, h2m]
  have hfuse : r = (COf r + AOf r + 1) / 2 := by linarith only [hA]
  have hleg : |COf r - AOf r| < 1 := by
    rw [abs_lt]; constructor <;> linarith only [hCU, hUA, hAU, hAC, hm_pos]
  exact ⟨hx.1, hx.2.1, hx.2.2.1, hw1, hw2, hw3, hw4, hC, hA, hCU, hUA, hAU, hx.2.1, hAC, hfuse, hleg⟩

/-- Lemma 5.1 (Block lemma) (a):
    For any `x ∈ M`, power `w ≤ mGap x`, `l = x + 1 + mGap x - w` is a limit of `M`. -/
lemma block_left_limit {x w : ℚ} (hx : M x) (hw : IsPow2 w) (hwm : w ≤ mGap x) :
    IsLimitM (x + 1 + mGap x - w) := by
  set m := mGap x
  set l := x + 1 + m - w
  have hs := sNext_spec hx
  have hlam_s : lam (sNext x) = m := hs.2.2.2.2.2.1
  have hl_wall := M_wall_isLimit hs.1.1
  have hlam_w : lam (sNext x + 1) = m := by rw [lam_add_one hs.1.1.isDyadic, hlam_s]
  have hlM : M l := by
    have : l = (sNext x + 1) - w := by simp [sNext, l]; ring
    rw [this]; exact hl_wall.2.2 w hw (by rwa [hlam_w])
  rcases eq_or_lt_of_le hwm with rfl | hlt
  · have : l = x + 1 := by simp [l]
    rw [this]; exact M_wall_isLimit hx
  · have h2w_m : 2 * w ≤ m := hw.two_mul_le_of_lt hs.2.2.2.2.2.2.1 hlt
    rcases M_limit_or_isol hlM (by linarith [hx.nonneg]) with hl | hi
    · exact hl
    · exfalso
      -- Take ε = min(w, lam l) / 2! Both w and lam l are powers of 2, so min is one of them!
      set eps : ℚ := min w (lam l) / 2 with heps_def
      have heps_pow : IsPow2 eps := by
        dsimp only [eps]
        rcases le_total w (lam l) with h | h
        · rw [min_eq_left h]; exact hw.div_two
        · rw [min_eq_right h]; exact (isPow2_lam l).div_two
      have heps_pos : 0 < eps := heps_pow.pos
      have heps_lt_w : eps < w := by
        have := min_le_left w (lam l); linarith [heps_def, hw.pos]
      have heps_lt_l : eps < lam l := by
        have := min_le_right w (lam l); linarith [heps_def, lam_pos l]
      have heps_dy : IsDyadic eps := by
        rcases heps_pow.le_one_iff.mp (by linarith [lam_le_one l]) with ⟨j, hj⟩
        exact ⟨j, 1, by simpa using hj⟩
      have hdy : IsDyadic (l - eps) := hlM.isDyadic.sub heps_dy (le_trans heps_lt_l.le (lam_le_self hlM.isDyadic (by linarith [hx.nonneg])))
      have hM_sub := (hs.1.gap_rule hdy
        (by rw [hs.2.2.1]; linarith)
        (by simp [sNext, l]; linarith)
        hw (by simp [sNext, l]; linarith)
        (by simp [sNext, l]; linarith)
        (by simp [sNext, l]; ring : eps = sNext x + 1 - (l - eps) - w)).mpr
        (by rw [hs.2.2.1]; exact M_wall_sub hx (heps_pow.mul_two) (by linarith [hs.2.2.2.2.1]))
      exact hi.2.2 (l - eps) hM_sub ⟨by linarith, by linarith⟩

/-- Lemma 5.1(b): on the block `[l, l + w/2)`, `M t ↔ M (2*t - 1 - (x + 2*m - w))`. -/
lemma block_iff {x w t : ℚ} (hx : M x) (hw : IsPow2 w) (hwm : w ≤ mGap x)
    (ht1 : x + 1 + mGap x - w ≤ t) (ht2 : t < x + 1 + mGap x - w / 2) :
    M t ↔ M (2 * t - 1 - (x + 2 * mGap x - w)) := by
  set m := mGap x
  set A := 2 * t - 1 - (x + 2 * m - w)
  have hs := sNext_spec hx
  have h2m : 2 * m ≤ lam x := hs.2.2.2.2.1
  rcases eq_or_lt_of_le ht1 with rfl | hlt
  · have hl : M (x + 1 + m - w) := (block_left_limit hx hw hwm).1
    have hA_eq : A = x + 1 - w := by dsimp only [A]; ring
    rw [hA_eq]
    have hAr : M (x + 1 - w) := M_wall_sub hx hw (by linarith [hs.2.2.2.2.2.2.2.1])
    exact ⟨fun _ => hAr, fun _ => hl⟩
  · -- Interior: use `gap_rule` at `sNext x`!
    have hdelta_pos : 0 < t - (x + 1 + m - w) := by linarith
    have hdelta_lt : t - (x + 1 + m - w) < w / 2 := by linarith
    have hA_eq : A = x + 1 - 2 * (sNext x + 1 - t - w / 2) := by
      simp [A, sNext]; ring
    have hiff_dy : IsDyadic t → (M t ↔ M A) := fun htd => by
      have := hs.1.gap_rule htd (by rw [hs.2.2.1]; linarith) (by simp [sNext]; linarith)
        (hw.div_two) (by simp [sNext]; linarith) (by simp [sNext]; linarith)
        (rfl : sNext x + 1 - t - w / 2 = sNext x + 1 - t - w / 2)
      rwa [hs.2.2.1, ← hA_eq] at this
    constructor
    · intro hMt; exact (hiff_dy hMt.isDyadic).mp hMt
    · intro hMA
      have hC_dy : IsDyadic (x + 2 * m - w) := by
        have hx_dy := hx.isDyadic
        have hm_dy : IsDyadic (2 * m) := by
          rcases (hs.2.2.2.2.2.2.1.mul_two).le_one_iff.mp (by linarith [hs.2.2.2.2.2.2.2.2]) with ⟨j, hj⟩
          exact ⟨j, 1, by simpa using hj⟩
        have hw_dy : IsDyadic w := by
          rcases hw.le_one_iff.mp (by linarith [hs.2.2.2.2.2.2.2.2]) with ⟨j, hj⟩
          exact ⟨j, 1, by simpa using hj⟩
        exact (hx_dy.add hm_dy).sub hw_dy (by linarith [hx.nonneg])
      have htd : IsDyadic t := by
        have : t = (A + (x + 2 * m - w) + 1) / 2 := by dsimp only [A]; ring
        rw [this]; exact hMA.isDyadic.fuse hC_dy
      exact (hiff_dy htd).mpr hMA

lemma block_M_iff_AOf {r : ℚ} (hr : 1 ≤ r) : M r ↔ M (AOf r) := by
  have hb := block_spec hr
  have := block_iff hb.1 hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2.1 hb.2.2.2.2.2.2.1
  rwa [← hb.2.2.2.2.2.2.2.1, ← hb.2.2.2.2.2.2.2.2.1] at this

lemma block_COf_mem {r : ℚ} (hr : 1 ≤ r) : M (COf r) := by
  have hb := block_spec hr
  rw [hb.2.2.2.2.2.2.2.1]
  have hs := sNext_spec hb.1
  have h2m_sub_w : mGap (xOf r) ≤ 2 * mGap (xOf r) - wOf r := by linarith [hb.2.2.2.2.1]
  -- `C = x + 2*m - w = s^{(n)}(x)` is in `M` by `M_succ_iter`!
  rcases hb.2.2.2.1.le_one_iff.mp (by linarith [hb.2.2.2.2.1, hs.2.2.2.2.2.2.2.2]) with ⟨kw, hkw⟩
  rcases hs.2.2.2.2.2.2.1.le_one_iff.mp (by linarith [hs.2.2.2.2.2.2.2.2]) with ⟨km, hkm⟩
  have hkm_le : km ≤ kw := by
    have h1 : (1 : ℚ) / (2 : ℚ) ^ kw ≤ (1 : ℚ) / (2 : ℚ) ^ km := by rw [← hkw, ← hkm]; exact hb.2.2.2.2.1
    have h2 : (2 : ℚ) ^ km ≤ (2 : ℚ) ^ kw := (one_div_le_one_div (by positivity) (by positivity)).mp h1
    exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℚ) < 2)).mp h2
  have hw_eq : wOf r = mGap (xOf r) / (2 : ℚ) ^ (kw - km) := by
    rw [hkw, hkm, div_div, ← pow_add, show km + (kw - km) = kw by omega]
  rw [hw_eq]
  exact (M_succ_iter hb.1 (kw - km)).1

/-- Corollary 5.2 (part 1): `M ⊆ IsFusible`! -/
theorem M_subset_IsFusible {t : ℚ} (ht : M t) : IsFusible t := by
  -- Well-founded induction on `M`!
  let P : {u : ℚ // M u} → Prop := fun u => IsFusible u.1
  change P ⟨t, ht⟩
  refine M_wellFounded.induction ⟨t, ht⟩ ?_
  rintro ⟨u, hu⟩ ih
  by_cases h0 : u = 0
  · subst h0; exact IsFusible.zero
  · by_cases hlt1 : u < 1
    · rcases (M_below_one_iff hlt1).mp hu with h0' | ⟨k, hk1, hu_eq⟩
      · exact absurd h0' h0
      · have hpk : (2 : ℚ) ^ k = 2 * (2 : ℚ) ^ (k - 1) := by
          (conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]); ring
        have hprev_eq : 2 * u - 1 = 1 - (1 : ℚ) / (2 : ℚ) ^ (k - 1) := by
          rw [hu_eq, hpk]; field_simp; ring
        have hprev_M : M (2 * u - 1) := by
          rw [hprev_eq]
          by_cases hk : k = 1
          · subst hk; norm_num; exact M_zero
          · exact (M_below_one_iff (by linarith [show (0 : ℚ) < 1 / 2 ^ (k - 1) by positivity])).mpr
              (Or.inr ⟨k - 1, by omega, rfl⟩)
        have hprev_lt : 2 * u - 1 < u := by linarith
        have hf_prev := ih ⟨2 * u - 1, hprev_M⟩ hprev_lt
        have hf := IsFusible.fuse 0 (2 * u - 1) IsFusible.zero hf_prev
          (by rw [abs_lt]; constructor <;> linarith [hprev_M.nonneg])
        have heq : (0 + (2 * u - 1) + 1) / 2 = u := by ring
        rwa [heq] at hf
    · have hge1 : 1 ≤ u := not_lt.mp hlt1
      have hb := block_spec hge1
      have hC_M : M (COf u) := block_COf_mem hge1
      have hA_M : M (AOf u) := (block_M_iff_AOf hge1).mp hu
      have hC_lt : COf u < u := by linarith [hb.2.1, hb.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.1.pos]
      have hA_lt : AOf u < u := by linarith [hb.2.2.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.2.2.1]
      have hf_C := ih ⟨COf u, hC_M⟩ hC_lt
      have hf_A := ih ⟨AOf u, hA_M⟩ hA_lt
      have hf := IsFusible.fuse (COf u) (AOf u) hf_C hf_A hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      rwa [← hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hf

-- Section 5 (Theorem 6.1): Least missing fusion, Cutoff (Lemma 6.2), Exchange (Lemma 7.1),
-- Cell map ψ, Left endpoints (8.1), Support (8.2), Projection (8.3), Transfer (8.4), Spacing (8.5),
-- Descent (9.1-9.3), Closure (M = F, Theorem 10.1), and conj_7_1 (Theorem 1.2)!
-- Appended after part3_digit_block.lean (inside namespace FusibleProof).

/- ### Section 5: Closure of `M` under legal fusion (`M = IsFusible`) -/

/-- Helper: `IsIsolM` and `nu` under `AOf` (Lemma 5.1(c)-(d) & Corollary 5.2). -/
lemma lam_two_mul_of_dyadic {t : ℚ} (hd : IsDyadic t) (_ht : 0 < t) (hnu : 1 ≤ nu t) :
    lam (2 * t) = 2 * lam t := by
  rcases nu_odd_repr hd hnu with ⟨a, ha, hrepr⟩
  have hpow : (2 : ℚ) ^ nu t = 2 * (2 : ℚ) ^ (nu t - 1) := by
    (conv_lhs => rw [show nu t = (nu t - 1) + 1 by omega, pow_succ]); ring
  have heq : 2 * t = (a : ℚ) / (2 : ℚ) ^ (nu t - 1) := by
    calc 2 * t = 2 * ((a : ℚ) / (2 : ℚ) ^ nu t) := congrArg (2 * ·) hrepr
      _ = (a : ℚ) / (2 : ℚ) ^ (nu t - 1) := by rw [hpow]; field_simp
  rw [lam, heq, nu_eq_of_odd ha, lam, hpow]; field_simp

lemma lam_sub_grid_eq {t c : ℚ} (hd : IsDyadic t) (hc : IsDyadic c)
    (hle : c ≤ t) (_ht : 0 < t - c) (hnu : 1 ≤ nu t) (hg : OnGrid (2 * lam t) c) :
    lam (t - c) = lam t := by
  have hlt : lam t < 2 * lam t := by linarith [lam_pos t]
  have h1 : OnGrid (lam t) (t - c) :=
    (onGrid_lam hd).sub (OnGrid.of_le_pow (isPow2_lam t) ((isPow2_lam t).mul_two) hlt.le hg)
  have hle_lam : lam t ≤ lam (t - c) :=
    lam_le_of_onGrid (isPow2_lam t) (lam_le_one t) (hd.sub hc hle) h1
  apply le_antisymm _ hle_lam
  by_contra hgt; push Not at hgt
  have h2 : 2 * lam t ≤ lam (t - c) := (isPow2_lam t).two_mul_le_of_lt (isPow2_lam (t - c)) hgt
  have h3 : OnGrid (2 * lam t) (t - c) :=
    OnGrid.of_le_pow ((isPow2_lam t).mul_two) (isPow2_lam (t - c)) h2 (onGrid_lam (hd.sub hc hle))
  have h4 : OnGrid (2 * lam t) t := by simpa using h3.add hg
  have h2le1 : 2 * lam t ≤ 1 := by
    rw [lam]
    have : (2 : ℚ) ^ 1 ≤ (2 : ℚ) ^ nu t := pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) hnu
    have hpos : (0 : ℚ) < (2 : ℚ) ^ nu t := by positivity
    rw [show 2 * ((1 : ℚ) / (2 : ℚ) ^ nu t) = 2 / (2 : ℚ) ^ nu t by ring, div_le_one hpos]
    simpa using this
  linarith [lam_le_of_onGrid ((isPow2_lam t).mul_two) h2le1 hd h4, lam_pos t]

lemma block_isLimit_iff {x w t : ℚ} (hx : M x) (hw : IsPow2 w) (hwm : w ≤ mGap x)
    (ht1 : x + 1 + mGap x - w < t) (ht2 : t < x + 1 + mGap x - w / 2) :
    IsLimitM t ↔ IsLimitM (2 * t - 1 - (x + 2 * mGap x - w)) := by
  set m := mGap x; set l := x + 1 + m - w; set U := x + 1; set C := x + 2 * m - w
  have hs := sNext_spec hx
  have hiff : ∀ z, l < z → z < l + w / 2 → (M z ↔ M (2 * z - 1 - C)) :=
    fun z h1 h2 => block_iff hx hw hwm h1.le (by linarith)
  have hA_eq : 2 * t - 1 - C = U - w + 2 * (t - l) := by simp [l, U, C]; ring
  have hA_gt : 0 < 2 * t - 1 - C := by linarith [hx.nonneg, hs.2.2.2.2.2.2.2.2, hwm]
  have ht_gt : 0 < t := by linarith [hx.nonneg, hs.2.2.2.2.2.2.2.2, hwm]
  constructor
  · intro hl
    have hMA := (hiff t ht1 (by linarith)).mp hl.1
    rcases M_limit_or_isol hMA hA_gt with hAl | hAi
    · exact hAl
    · exfalso
      set eps := min (lam (2 * t - 1 - C) / 2) (t - l)
      have heps_pos : 0 < eps := lt_min (by linarith [lam_pos (2 * t - 1 - C)]) (by linarith)
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one heps_pos (by norm_num : (1 / 2 : ℚ) < 1)
      have hq_pow : IsPow2 ((1 : ℚ) / (2 : ℚ) ^ max k (nu t)) := IsPow2.inv_natPow
      have hq_lt_eps : (1 : ℚ) / (2 : ℚ) ^ max k (nu t) < eps := by
        calc (1 : ℚ) / (2 : ℚ) ^ max k (nu t)
            ≤ (1 : ℚ) / (2 : ℚ) ^ k := one_div_le_one_div_of_le (by positivity)
                (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) (le_max_left _ _))
          _ = (1 / 2 : ℚ) ^ k := by rw [one_div_pow]
          _ < eps := hk
      have hq_le_lam : (1 : ℚ) / (2 : ℚ) ^ max k (nu t) ≤ lam t := by
        rw [lam]; exact one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) (le_max_right _ _))
      have hMt' := hl.2.2 _ hq_pow hq_le_lam
      have hlt_l : l < t - (1 : ℚ) / (2 : ℚ) ^ max k (nu t) := by linarith [min_le_right (lam (2 * t - 1 - C) / 2) (t - l)]
      have hMA' := (hiff _ hlt_l (by linarith [hq_pow.pos])).mp hMt'
      exact hAi.2.2 _ hMA' ⟨by linarith [min_le_left (lam (2 * t - 1 - C) / 2) (t - l)], by linarith [hq_pow.pos]⟩
  · intro hAl
    have hMt := (hiff t ht1 (by linarith)).mpr hAl.1
    rcases M_limit_or_isol hMt ht_gt with htl | hti
    · exact htl
    · exfalso
      set eps := min (lam t) (2 * (t - l))
      have heps_pos : 0 < eps := lt_min (lam_pos _) (by linarith)
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one heps_pos (by norm_num : (1 / 2 : ℚ) < 1)
      have hq_pow : IsPow2 ((1 : ℚ) / (2 : ℚ) ^ max k (nu (2 * t - 1 - C))) := IsPow2.inv_natPow
      have hq_lt_eps : (1 : ℚ) / (2 : ℚ) ^ max k (nu (2 * t - 1 - C)) < eps := by
        calc (1 : ℚ) / (2 : ℚ) ^ max k (nu (2 * t - 1 - C))
            ≤ (1 : ℚ) / (2 : ℚ) ^ k := one_div_le_one_div_of_le (by positivity)
                (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) (le_max_left _ _))
          _ = (1 / 2 : ℚ) ^ k := by rw [one_div_pow]
          _ < eps := hk
      have hq_le_lam : (1 : ℚ) / (2 : ℚ) ^ max k (nu (2 * t - 1 - C)) ≤ lam (2 * t - 1 - C) := by
        rw [lam]; exact one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) (le_max_right _ _))
      have hMA' := hAl.2.2 _ hq_pow hq_le_lam
      have hMt' := (hiff (t - ((1 : ℚ) / (2 : ℚ) ^ max k (nu (2 * t - 1 - C))) / 2)
        (by linarith [min_le_right (lam t) (2 * (t - l))]) (by linarith [hq_pow.pos])).mpr
        (by convert hMA' using 1; ring)
      exact hti.2.2 _ hMt' ⟨by linarith [min_le_left (lam t) (2 * (t - l))], by linarith [hq_pow.pos]⟩

lemma AOf_isIsol {t : ℚ} (hi : IsIsolM t) :
    (t < 1 → AOf t = 2 * t - 1 ∧ (0 < AOf t → IsIsolM (AOf t) ∧ nu (AOf t) = nu t - 1) ∧
      (AOf t = 0 → nu t = 1)) ∧
    (1 ≤ t → IsIsolM (AOf t) ∧ lam (AOf t) = 2 * lam t ∧ nu (AOf t) = nu t - 1) := by
  constructor
  · intro hlt1
    have hA : AOf t = 2 * t - 1 := by simp [AOf, not_le.mpr hlt1, hi.2.1]
    rcases (M_below_one_iff hlt1).mp hi.1 with h0 | ⟨k, hk1, ht_eq⟩
    · linarith [hi.2.1]
    · have hnu_t : nu t = k := by
        have hconv : t = ((2 ^ k - 1 : ℕ) : ℚ) / (2 : ℚ) ^ k := by
          rw [ht_eq, Nat.cast_sub Nat.one_le_two_pow]; push_cast; field_simp
        rw [hconv]; apply nu_eq_of_odd
        have : 2 ^ k = 2 * 2 ^ (k - 1) := by (conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]); ring
        have : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow; exact ⟨2 ^ (k - 1) - 1, by omega⟩
      have hA_eq : AOf t = 1 - (1 : ℚ) / (2 : ℚ) ^ (k - 1) := by
        have hpk : (2 : ℚ) ^ k = 2 * (2 : ℚ) ^ (k - 1) := by
          (conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]); ring
        rw [hA, ht_eq, hpk]; field_simp; ring
      refine ⟨hA, fun hpos => ?_, fun h0 => ?_⟩
      · have hk2 : 2 ≤ k := by
          by_contra h; push Not at h; have : k = 1 := by omega
          subst this; rw [hA_eq] at hpos; norm_num at hpos
        have hAM : M (AOf t) := (M_below_one_iff (by linarith [show (0 : ℚ) < 1 / 2 ^ (k - 1) by positivity])).mpr
          (Or.inr ⟨k - 1, by omega, hA_eq⟩)
        have hnu_A : nu (AOf t) = k - 1 := by
          have hconv : AOf t = ((2 ^ (k - 1) - 1 : ℕ) : ℚ) / (2 : ℚ) ^ (k - 1) := by
            rw [hA_eq, Nat.cast_sub Nat.one_le_two_pow]; push_cast; field_simp
          rw [hconv]; apply nu_eq_of_odd
          have : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by (conv_lhs => rw [show k - 1 = (k - 2) + 1 by omega, pow_succ]); ring
          have : 1 ≤ 2 ^ (k - 2) := Nat.one_le_two_pow; exact ⟨2 ^ (k - 2) - 1, by omega⟩
        refine ⟨?_, by omega⟩
        rcases M_limit_or_isol hAM hpos with hl | his
        · exfalso
          have hq := hl.2.2 (lam (AOf t) / 2) ((isPow2_lam (AOf t)).div_two) (by linarith [lam_pos (AOf t)])
          have hlt' : AOf t - lam (AOf t) / 2 < 1 := by linarith [lam_pos (AOf t), hA_eq, show (0 : ℚ) < 1 / 2 ^ (k - 1) by positivity]
          rcases (M_below_one_iff hlt').mp hq with h0' | ⟨i, hi1, hieq⟩
          · rw [lam, hnu_A, hA_eq] at h0'
            have : (1 : ℚ) / (2 : ℚ) ^ (k - 1) ≤ 1 / 2 :=
              one_div_le_one_div_of_le (by norm_num) (by simpa using pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) (by omega : 1 ≤ k - 1))
            linarith
          · rw [lam, hnu_A, hA_eq] at hieq
            have h1 : (2 : ℚ) ^ i < (2 : ℚ) ^ (k - 1) :=
              (one_div_lt_one_div (by positivity) (by positivity)).mp (by linarith [show (0:ℚ) < 1 / 2 ^ (k - 1) by positivity])
            have h2 : (2 : ℚ) ^ (k - 2) < (2 : ℚ) ^ i :=
              (one_div_lt_one_div (by positivity) (by positivity)).mp (by
                have hpk1 : (2 : ℚ) ^ (k - 1) = 2 * (2 : ℚ) ^ (k - 2) := by
                  (conv_lhs => rw [show k - 1 = (k - 2) + 1 by omega, pow_succ]); ring
                have hdiv : (1 : ℚ) / (2 : ℚ) ^ (k - 2) = 2 * ((1 : ℚ) / (2 : ℚ) ^ (k - 1)) := by
                  rw [hpk1]; field_simp
                linarith [show (0:ℚ) < 1 / 2 ^ (k - 1) by positivity])
            have := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℚ) < 2)).mp h1
            have := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℚ) < 2)).mp h2
            omega
        · exact his
      · rw [hA_eq] at h0
        have : (1 : ℚ) / (2 : ℚ) ^ (k - 1) = 1 := by linarith
        have : (2 : ℚ) ^ (k - 1) = 1 := by field_simp at this; linarith
        have : k - 1 = 0 := by
          by_contra hne; have : (1 : ℚ) < (2 : ℚ) ^ (k - 1) := one_lt_pow₀ (by norm_num) hne; linarith
        omega
  · intro hge1
    have hb := block_spec hge1
    have ht1 : xOf t + 1 + mGap (xOf t) - wOf t < t := by
      rcases eq_or_lt_of_le hb.2.2.2.2.2.1 with heq | hlt
      · exfalso; rw [← heq] at hi
        exact (block_left_limit hb.1 hb.2.2.2.1 hb.2.2.2.2.1).not_isol hi
      · exact hlt
    have hAM : M (AOf t) := (block_M_iff_AOf hge1).mp hi.1
    have hA_pos : 0 < AOf t := by
      have hs := sNext_spec hb.1
      linarith [hb.2.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.1, hs.2.2.2.2.2.2.2.2, hb.1.nonneg]
    have hA_is : IsIsolM (AOf t) := by
      rcases M_limit_or_isol hAM hA_pos with hAl | hAi
      · exfalso
        have htl := (block_isLimit_iff hb.1 hb.2.2.2.1 hb.2.2.2.2.1 ht1 hb.2.2.2.2.2.2.1).mpr
          (by rwa [← hb.2.2.2.2.2.2.2.1, ← hb.2.2.2.2.2.2.2.2.1])
        exact htl.not_isol hi
      · exact hAi
    -- lam (AOf t) = 2 * lam t (since 1 + C ∈ w*ℤ and 2 * lam t ≤ w/2)
    have hlam_le_w4 : 2 * lam t ≤ wOf t / 2 := by
      have hw2 : IsPow2 (wOf t / 2) := hb.2.2.2.1.div_two
      have hs := sNext_spec hb.1
      have h1 : OnGrid (wOf t / 2) (xOf t + 1 + mGap (xOf t) - wOf t) := by
        have hx_g := OnGrid.of_le_pow hw2 (isPow2_lam _) (by linarith [hs.2.2.2.2.1, hb.2.2.2.2.1]) (onGrid_lam hb.1.isDyadic)
        have h1_g := OnGrid.one_of_le_one hw2 (by linarith [hs.2.2.2.2.2.2.2.2, hb.2.2.2.2.1])
        have hm_g := OnGrid.of_le_pow hw2 hs.2.2.2.2.2.2.1 (by linarith [hb.2.2.2.2.1]) (OnGrid.self _)
        have hw_g := OnGrid.of_le_pow hw2 hb.2.2.2.1 (by linarith [hb.2.2.2.1.pos]) (OnGrid.self _)
        exact ((hx_g.add h1_g).add hm_g).sub hw_g
      have hlt_w2 : lam t < wOf t / 2 := by
        by_contra hge; push Not at hge
        have htg := OnGrid.of_le_pow hw2 (isPow2_lam t) hge (onGrid_lam hi.1.isDyadic)
        linarith [OnGrid.add_lt_le hw2.pos h1 htg ht1, hb.2.2.2.2.2.2.1]
      exact (isPow2_lam t).two_mul_le_of_lt hw2 hlt_w2
    have hlam_A : lam (AOf t) = 2 * lam t := by
      have hs := sNext_spec hb.1
      have hC1_dy : IsDyadic (1 + COf t) := (IsDyadic.of_nat 1).add (block_COf_mem hge1).isDyadic
      have hC1_g : OnGrid (4 * lam t) (1 + COf t) := by
        have h4w : 4 * lam t ≤ wOf t := by linarith
        have h4p : IsPow2 (4 * lam t) := by
          have := ((isPow2_lam t).mul_two).mul_two
          rwa [← mul_assoc, show (2:ℚ)*2=4 by norm_num] at this
        have hx_g := OnGrid.of_le_pow h4p (isPow2_lam _) (by linarith [hs.2.2.2.2.1, hb.2.2.2.2.1]) (onGrid_lam hb.1.isDyadic)
        have h1_g := OnGrid.one_of_le_one h4p (by linarith [hs.2.2.2.2.2.2.2.2, hb.2.2.2.2.1])
        have hm_g := OnGrid.of_le_pow h4p hs.2.2.2.2.2.2.1 (by linarith [hb.2.2.2.2.1]) (OnGrid.self _)
        have hw_g := OnGrid.of_le_pow h4p hb.2.2.2.1 h4w (OnGrid.self _)
        have h2m_g : OnGrid (4 * lam t) (2 * mGap (xOf t)) := by
          have h := hm_g.add hm_g
          have heq : mGap (xOf t) + mGap (xOf t) = 2 * mGap (xOf t) := by ring
          rwa [heq] at h
        rw [hb.2.2.2.2.2.2.2.1]
        exact h1_g.add ((hx_g.add h2m_g).sub hw_g)
      have hlam2 := lam_two_mul_of_dyadic hi.1.isDyadic hi.2.1 hi.nu_pos
      have hA_eq : AOf t = 2 * t - (1 + COf t) := by rw [hb.2.2.2.2.2.2.2.2.1]; ring
      rw [hA_eq, lam_sub_grid_eq hi.1.isDyadic.mul_two hC1_dy (by linarith) (by linarith)
        (by
          have : lam (2 * t) ≤ 1 / 2 := by
            rw [hlam2]; linarith [hb.2.2.2.2.1, hs.2.2.2.2.2.2.2.2]
          by_contra h0; push Not at h0; have : nu (2 * t) = 0 := by omega
          have : lam (2 * t) = 1 := by simp [lam, this]
          linarith)
        (by rwa [hlam2, ← mul_assoc, show (2:ℚ)*2=4 by norm_num]), hlam2]
    have hnu_A : nu (AOf t) = nu t - 1 := by
      have h1 := hlam_A
      rw [lam, lam] at h1
      have hnu_pos := hi.nu_pos
      have h2 : (1 : ℚ) / (2 : ℚ) ^ nu (AOf t) = (1 : ℚ) / (2 : ℚ) ^ (nu t - 1) := by
        rw [h1]; (conv_lhs => rw [show nu t = (nu t - 1) + 1 by omega, pow_succ]); field_simp
      have h3 : (2 : ℚ) ^ nu (AOf t) = (2 : ℚ) ^ (nu t - 1) := by field_simp at h2; linarith
      exact (pow_right_inj₀ (by norm_num : (0 : ℚ) < 2) (by norm_num : (2 : ℚ) ≠ 1)).mp h3
    exact ⟨hA_is, hlam_A, hnu_A⟩

lemma AOf_strict_dec {t : ℚ} (_ht : M t) (hpos : 0 < t) : AOf t < t := by
  by_cases hlt1 : t < 1
  · simp [AOf, not_le.mpr hlt1, hpos]; linarith
  · have hb := block_spec (not_lt.mp hlt1)
    linarith [hb.2.2.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.2.2.1]

lemma AOf_iter_zero {t : ℚ} (hi : IsIsolM t) : AOf^[nu t] t = 0 := by
  have aux : ∀ k t, IsIsolM t → nu t = k → AOf^[k] t = 0 := by
    intro k
    induction k with
    | zero => intro t hi h0; exact absurd h0 (ne_of_gt hi.nu_pos)
    | succ k ih =>
      intro t hi hk
      rw [Function.iterate_succ_apply]
      by_cases hlt1 : t < 1
      · have hA := AOf_isIsol hi |>.1 hlt1
        by_cases h0 : AOf t = 0
        · rw [h0]
          have : k = 0 := by have := hA.2.2 h0; omega
          subst this; rfl
        · have hpos : 0 < AOf t := by
            have hA_eq := hA.1
            rcases (M_below_one_iff hlt1).mp hi.1 with ht0 | ⟨j, hj1, hteq⟩
            · linarith [hi.2.1]
            · rw [hA_eq, hteq] at h0 ⊢
              have : 1 - (1 : ℚ) / (2 : ℚ) ^ (j - 1) = 0 ↔ j = 1 := by
                constructor
                · intro h; have : (2 : ℚ) ^ (j - 1) = 1 := by field_simp at h; linarith
                  by_contra hne; have : (1 : ℚ) < (2 : ℚ) ^ (j - 1) := one_lt_pow₀ (by norm_num) (by omega); linarith
                · rintro rfl; norm_num
              have hpow_j : (2 : ℚ) ^ j = 2 * (2 : ℚ) ^ (j - 1) := by
                (conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ]); ring
              have heq_j : (2 : ℚ) * (1 - 1 / (2 : ℚ) ^ j) - 1 = 1 - 1 / (2 : ℚ) ^ (j - 1) := by
                rw [hpow_j]; field_simp; ring
              have hj2 : 2 ≤ j := by
                by_contra h; push Not at h; apply h0; rw [heq_j]
                exact this.mpr (by omega)
              have : (1 : ℚ) / (2 : ℚ) ^ (j - 1) ≤ 1 / 2 :=
                one_div_le_one_div_of_le (by norm_num) (by simpa using pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) (by omega : 1 ≤ j - 1))
              rw [heq_j]
              linarith
          have ⟨hAi, hnuA⟩ := hA.2.1 hpos
          exact ih (AOf t) hAi (by omega)
      · have ⟨hAi, _, hnuA⟩ := (AOf_isIsol hi).2 (not_lt.mp hlt1)
        exact ih (AOf t) hAi (by omega)
  exact aux (nu t) t hi rfl

lemma AOf_iter_isol_pos {t : ℚ} (hi : IsIsolM t) {i : ℕ} (hi_lt : i < nu t) :
    IsIsolM (AOf^[i] t) ∧ nu (AOf^[i] t) = nu t - i := by
  induction i generalizing t with
  | zero => exact ⟨hi, by simp⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    by_cases hlt1 : t < 1
    · have hA := (AOf_isIsol hi).1 hlt1
      have hpos : 0 < AOf t := by
        by_contra hle; push Not at hle
        have h0 : AOf t = 0 := by
          rcases (M_below_one_iff hlt1).mp hi.1 with ht0 | ⟨j, hj1, hteq⟩
          · linarith [hi.2.1]
          · rw [hA.1, hteq] at hle ⊢
            have : 1 ≤ (2 : ℚ) ^ (j - 1) := one_le_pow₀ (by norm_num : (1:ℚ) ≤ 2)
            have : (1 : ℚ) / (2 : ℚ) ^ (j - 1) ≤ 1 := div_le_one_of_le₀ this (by positivity)
            have hpow_j : (2 : ℚ) ^ j = 2 * (2 : ℚ) ^ (j - 1) := by
              (conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ]); ring
            have heq : (2 : ℚ) * (1 - 1 / (2 : ℚ) ^ j) - 1 = 1 - 1 / (2 : ℚ) ^ (j - 1) := by
              rw [hpow_j]; field_simp; ring
            linarith
        have := hA.2.2 h0; omega
      have ⟨hAi, hnuA⟩ := hA.2.1 hpos
      have := ih hAi (by omega)
      exact ⟨this.1, by omega⟩
    · have ⟨hAi, _, hnuA⟩ := (AOf_isIsol hi).2 (not_lt.mp hlt1)
      have := ih hAi (by omega)
      exact ⟨this.1, by omega⟩

lemma AOf_zero : AOf 0 = 0 := by unfold AOf; norm_num

lemma AOf_iter_nonneg_eq_zero {t : ℚ} (hi : IsIsolM t) {i : ℕ} (hi_ge : nu t ≤ i) :
    AOf^[i] t = 0 := by
  have heq : i = (i - nu t) + nu t := by omega
  rw [heq, Function.iterate_add_apply, AOf_iter_zero hi]
  generalize i - nu t = n
  induction n with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, AOf_zero, ih]

lemma AOf_nonneg {t : ℚ} (ht : M t) : 0 ≤ AOf t := by
  by_cases h0 : t = 0
  · subst h0; rw [AOf_zero]
  · have hpos : 0 < t := lt_of_le_of_ne ht.nonneg (Ne.symm h0)
    by_cases hlt1 : t < 1
    · rcases (M_below_one_iff hlt1).mp ht with h0' | ⟨k, hk1, hteq⟩
      · exact absurd h0' h0
      · simp [AOf, not_le.mpr hlt1, hpos]; rw [hteq]
        have : (1 : ℚ) / (2 : ℚ) ^ k ≤ 1 / 2 :=
          one_div_le_one_div_of_le (by norm_num) (by simpa using pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) hk1)
        linarith
    · have hb := block_spec (not_lt.mp hlt1)
      have hs := sNext_spec hb.1
      linarith [hb.2.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.1, hs.2.2.2.2.2.2.2.2, hb.1.nonneg]

lemma AOf_mem {t : ℚ} (ht : M t) : M (AOf t) := by
  by_cases h0 : t = 0
  · subst h0; rw [AOf_zero]; exact M_zero
  · have hpos : 0 < t := lt_of_le_of_ne ht.nonneg (Ne.symm h0)
    by_cases hlt1 : t < 1
    · rcases (M_below_one_iff hlt1).mp ht with h0' | ⟨k, hk1, hteq⟩
      · exact absurd h0' h0
      · have hpow_k : (2 : ℚ) ^ k = 2 * (2 : ℚ) ^ (k - 1) := by
          (conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]); ring
        have hA_eq : AOf t = 1 - (1 : ℚ) / (2 : ℚ) ^ (k - 1) := by
          rw [AOf, if_neg (not_le.mpr hlt1), if_pos hpos, hteq, hpow_k]; field_simp; ring
        rw [hA_eq]
        by_cases hk : k = 1
        · subst hk; norm_num; exact M_zero
        · exact (M_below_one_iff (by linarith [show (0:ℚ) < 1/2^(k-1) by positivity])).mpr
            (Or.inr ⟨k - 1, by omega, rfl⟩)
    · exact (block_M_iff_AOf (not_lt.mp hlt1)).mp ht

/-- Subsequence monotonicity in a well-ordered set (for Theorem 6.1 least missing fusion). -/
lemma exists_mono_subseq_M (f : ℕ → ℚ) (hf : ∀ n, M (f n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n, f (φ n) ≤ f (φ (n + 1)) := by
  have htail : ∀ N : ℕ, ∃ i ≥ N, ∀ j ≥ N, f i ≤ f j := by
    intro N
    rcases M_exists_min (S := fun x => ∃ i ≥ N, f i = x) ⟨f N, hf N, N, le_rfl, rfl⟩ with
      ⟨m, _, ⟨i, hi, hfi⟩, hmin⟩
    exact ⟨i, hi, fun j hj => by rw [hfi]; exact hmin (f j) (hf j) ⟨j, hj, rfl⟩⟩
  let φ : ℕ → ℕ := Nat.rec (Classical.choose (htail 0))
    (fun _ prev => Classical.choose (htail (prev + 1)))
  have hφ0 : φ 0 = Classical.choose (htail 0) := rfl
  have hφs : ∀ n, φ (n + 1) = Classical.choose (htail (φ n + 1)) := fun _ => rfl
  have hφ_inc : ∀ n, φ n + 1 ≤ φ (n + 1) := fun n => by
    rw [hφs]; exact (Classical.choose_spec (htail (φ n + 1))).1
  refine ⟨φ, strictMono_nat_of_lt_succ fun n => by have := hφ_inc n; omega, fun n => ?_⟩
  cases n with
  | zero =>
    rw [hφ0]
    exact (Classical.choose_spec (htail 0)).2 (φ 1) (Nat.zero_le _)
  | succ m =>
    rw [hφs m]
    exact (Classical.choose_spec (htail (φ m + 1))).2 (φ (m + 1 + 1))
      (by have := hφ_inc m; have := hφ_inc (m + 1); omega)

-- Section 5b: Helper `carry_add_general`, Exchange (Lemma 7.1), Cell map ψ (Section 8.1),
-- Left endpoints (8.1), Support (8.2), Projection (8.3), Transfer (8.4), Spacing (8.5),
-- Descent invariant, Doubling step (9.2), Last cell (9.3), and Final contradiction of Theorem 6.1!

lemma IsDyadic.two_zpow (z : ℤ) : IsDyadic ((2 : ℚ) ^ z) := by
  by_cases h0 : 0 ≤ z
  · exact ⟨0, 2 ^ z.toNat, by simp [← zpow_natCast, Int.toNat_of_nonneg h0]⟩
  · refine ⟨(-z).toNat, 1, ?_⟩
    have hz : (-((-z).toNat : ℤ)) = z := by omega
    conv_lhs => rw [← hz]
    rw [zpow_neg, zpow_natCast]; push_cast; rw [one_div]

/-- Helper: `Dom (bits f).tail (bits (f - 2^eb))` whenever `2^eb ≤ f` (binary borrow!). -/
lemma Dom.tail_sub_pow : ∀ (n : ℕ) {f : ℚ} {eb : ℤ},
    (bits f).length ≤ n → IsDyadic f → (2 : ℚ) ^ eb ≤ f →
    Dom (bits f).tail (bits (f - (2 : ℚ) ^ eb)) := by
  intro n
  induction n with
  | zero =>
    intro f eb hlen hdy hge
    have hnil : bits f = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hf0 : f = 0 := by have := bits_val hdy; rw [hnil, bitsVal] at this; exact this.symm
    linarith [show (0 : ℚ) < (2 : ℚ) ^ eb by positivity]
  | succ n ih =>
    intro f eb hlen hdy hge
    cases hb : bits f with
    | nil =>
      have hf0 : f = 0 := by have := bits_val hdy; rw [hb, bitsVal] at this; exact this.symm
      linarith [show (0 : ℚ) < (2 : ℚ) ^ eb by positivity]
    | cons e rest =>
      have hsd : StrictDesc (e :: rest) := by rw [← hb]; exact bits_strictDesc f
      have hf_eq : f = (2 : ℚ) ^ e + bitsVal rest := by
        have := bits_val hdy; rw [hb, bitsVal] at this; exact this.symm
      have hrest_dy : IsDyadic (bitsVal rest) := bits_isDyadic_of_list rest
      have hrest_bits : bits (bitsVal rest) = rest := by
        rw [show bitsVal rest = f - (2 : ℚ) ^ e by linarith]; exact bits_tail_eq hdy hb
      have hrest_lt : bitsVal rest < (2 : ℚ) ^ e := bitsVal_tail_lt_head hsd
      have heb_le : eb ≤ e := by
        by_contra hlt; push Not at hlt
        have h1 : (2 : ℚ) ^ (e + 1) ≤ (2 : ℚ) ^ eb :=
          zpow_le_zpow_right₀ (by norm_num : (1 : ℚ) ≤ 2) (by omega)
        have h2 : (2 : ℚ) ^ e + (2 : ℚ) ^ e = (2 : ℚ) ^ (e + 1) := by
          rw [zpow_add_one₀ (by norm_num : (2 : ℚ) ≠ 0)]; ring
        linarith
      rcases eq_or_lt_of_le heb_le with rfl | hlt
      · -- e = eb: exact cancellation!
        simp only [List.tail_cons]
        rw [show f - (2 : ℚ) ^ eb = bitsVal rest by linarith, hrest_bits]
        exact Dom.refl rest
      · -- eb < e
        by_cases hsub : (2 : ℚ) ^ eb ≤ bitsVal rest
        · -- borrow stays inside rest!
          have hih := ih (by rw [hrest_bits]; rw [hb] at hlen; simp at hlen; omega) hrest_dy hsub
          rw [hrest_bits] at hih
          have hrem_dy : IsDyadic (bitsVal rest - (2 : ℚ) ^ eb) :=
            hrest_dy.sub (IsDyadic.two_zpow eb) hsub
          have hrem_lt : bitsVal rest - (2 : ℚ) ^ eb < (2 : ℚ) ^ e := by
            linarith [show (0 : ℚ) < (2 : ℚ) ^ eb by positivity]
          have hrem_bits_lt : ∀ x ∈ bits (bitsVal rest - (2 : ℚ) ^ eb), x < e := by
            intro x hx; by_contra hge_x; push Not at hge_x
            have aux : ∀ {l : List ℤ}, x ∈ l → (2 : ℚ) ^ x ≤ bitsVal l := by
              intro l hl; induction l with
              | nil => cases hl
              | cons u us ihu =>
                simp only [bitsVal]
                cases hl with
                | head => linarith [bitsVal_nonneg us]
                | tail _ ht => linarith [ihu ht, (show 0 < (2 : ℚ) ^ u by positivity)]
            linarith [aux hx, bits_val hrem_dy, zpow_le_zpow_right₀ (by norm_num : (1:ℚ) ≤ 2) hge_x]
          have hsd_new : StrictDesc (e :: bits (bitsVal rest - (2 : ℚ) ^ eb)) := by
            cases hr : bits (bitsVal rest - (2 : ℚ) ^ eb) with
            | nil => trivial
            | cons a as => exact ⟨hrem_bits_lt a (by rw [hr]; simp), by rw [← hr]; exact bits_strictDesc _⟩
          have hf_sub_eq : f - (2 : ℚ) ^ eb = (2 : ℚ) ^ e + (bitsVal rest - (2 : ℚ) ^ eb) := by linarith
          have hf_sub_dy : IsDyadic (f - (2 : ℚ) ^ eb) := by
            rw [hf_sub_eq]; exact (IsDyadic.two_zpow e).add hrem_dy
          rw [bits_eq_of_repr hf_sub_dy hsd_new (by simp [bitsVal, bits_val hrem_dy, hf_sub_eq])]
          simp only [List.tail_cons]
          cases rest with
          | nil => exact Dom.nil _
          | cons a as =>
            exact Dom.cons (le_of_lt hsd.1) hih
        · -- bitsVal rest < 2^eb: `f - 2^eb = (2^e - 2^eb) + bitsVal rest`, where `2^e - 2^eb ∈ 2^eb * ℤ`!
          push Not at hsub
          have hK_eq : f - (2 : ℚ) ^ eb = ((2 : ℚ) ^ e - (2 : ℚ) ^ eb) + bitsVal rest := by linarith
          have hK_dy : IsDyadic ((2 : ℚ) ^ e - (2 : ℚ) ^ eb) :=
            (IsDyadic.two_zpow e).sub (IsDyadic.two_zpow eb) (zpow_le_zpow_right₀ (by norm_num : (1:ℚ) ≤ 2) hlt.le)
          have hK_g : OnGrid ((2 : ℚ) ^ eb) ((2 : ℚ) ^ e - (2 : ℚ) ^ eb) :=
            (OnGrid.of_le_pow ⟨eb, rfl⟩ ⟨e, rfl⟩ (zpow_le_zpow_right₀ (by norm_num : (1:ℚ) ≤ 2) hlt.le) (OnGrid.self _)).sub (OnGrid.self _)
          have hdom_r : DyadDom (bitsVal rest) (((2 : ℚ) ^ e - (2 : ℚ) ^ eb) + bitsVal rest) :=
            DyadDom.add_grid_right hK_dy hrest_dy ⟨eb, rfl⟩ hK_g hsub
          simp only [List.tail_cons]
          rw [hK_eq]
          unfold DyadDom at hdom_r; rwa [hrest_bits] at hdom_r

/-- General Lemma 6.2 bit-domination: if `b, w` are powers with `b < w` and `f` is dyadic with
    `b ≤ f < w`, then `f ⊑ w - b + f`! -/
lemma DyadDom.carry_add_general {b w f : ℚ} (hb : IsPow2 b) (hw : IsPow2 w) (hf : IsDyadic f)
    (hbw : b < w) (hbf : b ≤ f) (hfw : f < w) : DyadDom f (w - b + f) := by
  rcases hb with ⟨eb, rfl⟩; rcases hw with ⟨ew, rfl⟩
  cases hb_f : bits f with
  | nil =>
    have hf0 : f = 0 := by have := bits_val hf; rw [hb_f, bitsVal] at this; exact this.symm
    linarith [show (0 : ℚ) < (2 : ℚ) ^ eb by positivity]
  | cons ef rest =>
    have hefw : ef < ew := by
      by_contra hge; push Not at hge
      have h1 : (2 : ℚ) ^ ew ≤ (2 : ℚ) ^ ef := zpow_le_zpow_right₀ (by norm_num : (1:ℚ) ≤ 2) hge
      have h2 := bits_val hf; rw [hb_f, bitsVal] at h2
      linarith [bitsVal_nonneg rest]
    have hrem_lt : f - (2 : ℚ) ^ eb < (2 : ℚ) ^ ew := by
      linarith [show (0 : ℚ) < (2 : ℚ) ^ eb by positivity]
    have hrem_dy : IsDyadic (f - (2 : ℚ) ^ eb) := hf.sub (IsDyadic.two_zpow eb) hbf
    have hrem_bits_lt : ∀ x ∈ bits (f - (2 : ℚ) ^ eb), x < ew := by
      intro x hx; by_contra hge_x; push Not at hge_x
      have aux : ∀ {l : List ℤ}, x ∈ l → (2 : ℚ) ^ x ≤ bitsVal l := by
        intro l hl; induction l with
        | nil => cases hl
        | cons u us ihu =>
          simp only [bitsVal]
          cases hl with
          | head => linarith [bitsVal_nonneg us]
          | tail _ ht => linarith [ihu ht, (show 0 < (2 : ℚ) ^ u by positivity)]
      linarith [aux hx, bits_val hrem_dy, zpow_le_zpow_right₀ (by norm_num : (1:ℚ) ≤ 2) hge_x]
    have hsd_new : StrictDesc (ew :: bits (f - (2 : ℚ) ^ eb)) := by
      cases hr : bits (f - (2 : ℚ) ^ eb) with
      | nil => trivial
      | cons a as => exact ⟨hrem_bits_lt a (by rw [hr]; simp), by rw [← hr]; exact bits_strictDesc _⟩
    have hw_dy : IsDyadic ((2 : ℚ) ^ ew) := IsDyadic.two_zpow ew
    have hsum_eq : (2 : ℚ) ^ ew - (2 : ℚ) ^ eb + f = (2 : ℚ) ^ ew + (f - (2 : ℚ) ^ eb) := by ring
    unfold DyadDom
    rw [hsum_eq, bits_eq_of_repr (hw_dy.add hrem_dy) hsd_new (by simp [bitsVal, bits_val hrem_dy])]
    have htail := Dom.tail_sub_pow (bits f).length le_rfl hf hbf
    rw [hb_f] at htail ⊢
    exact Dom.cons (le_of_lt hefw) htail

/-- Lemma 8.1 (Left endpoints):
    Let `c ∈ M`, power `W ≤ mGap c`, `l = c + 1 + mGap c - W`.
    (a) If `0 ≤ H ≤ W` and `M (c + 1 - 2 * H)`, then `M (l - H)`.
    (b) If `c > 0`, then `IsLimitM (c + 1 - W)`. -/
lemma left_endpoint_mem {c W H : ℚ} (hc : M c) (hW : IsPow2 W) (hWm : W ≤ mGap c)
    (hH0 : 0 ≤ H) (hHW : H ≤ W) (hM : M (c + 1 - 2 * H)) : M (c + 1 + mGap c - W - H) := by
  set m := mGap c; set l := c + 1 + m - W
  have hs := sNext_spec hc
  rcases eq_or_lt_of_le hH0 with rfl | hHpos
  · simpa using (block_left_limit hc hW hWm).1
  · rcases eq_or_lt_of_le hWm with rfl | hWlt
    · -- l = c + 1, deficit H ⊑ 2*H accepted at c!
      have hH_dy : IsDyadic H := by
        have h2H_dy : IsDyadic (2 * H) := by
          have h := (hc.isDyadic.add (IsDyadic.of_nat 1)).sub hM.isDyadic
            (by push_cast; linarith [hs.2.2.2.2.1, lam_le_one c])
          have heq : c + ((1 : ℕ) : ℚ) - (c + 1 - 2 * H) = 2 * H := by push_cast; ring
          rwa [heq] at h
        simpa [show 2 * H / 2 = H by ring] using h2H_dy.div_two
      have hdom : DyadDom H (2 * H) := by
        simpa [show 2 * H / 2 = H by ring] using DyadDom.div_two_self hH_dy.mul_two
      have := nested_rows_same ⟨hc, hH_dy.mul_two, by linarith [hs.2.2.2.2.1]⟩
        ⟨hc, hH_dy, by linarith [hs.2.2.2.2.1]⟩ hdom hM
      simpa [l] using this
    · -- W < m: l is right endpoint of block (c, 2*W)!
      have h2W_m : 2 * W ≤ m := hW.two_mul_le_of_lt hs.2.2.2.2.2.2.1 hWlt
      have hiff := block_iff hc (hW.mul_two) h2W_m (t := l - H) (by simp [l]; linarith) (by simp [l]; linarith)
      have heq : 2 * (l - H) - 1 - (c + 2 * m - 2 * W) = c + 1 - 2 * H := by simp [l]; ring
      rw [heq] at hiff
      exact hiff.mpr hM

lemma left_endpoint_limit {c W : ℚ} (hc : M c) (hc_pos : 0 < c) (hW : IsPow2 W) (hWm : W ≤ mGap c) :
    IsLimitM (c + 1 - W) := by
  have hs := sNext_spec hc
  have hW_lt : W < lam c := by linarith [hs.2.2.2.2.1, hs.2.2.2.2.2.2.2.1]
  rcases M_limit_or_isol hc hc_pos with hcl | hci
  · have hcw := hcl.2.2 W hW hW_lt.le
    simpa [sub_add_eq_add_sub] using M_wall_isLimit hcw
  · set p := c - lam c
    have hpM : M p := hci.pred_mem
    have hmp : mGap p = 2 * mGap c := by
      have h1 := sNext_unique hpM hc (by linarith [lam_pos c]) hci.2.2
      have h2 := mGap_sNext hpM
      rw [← h1.1] at h2
      linarith
    have hblock := block_left_limit hpM hW (by rw [hmp]; linarith [hs.2.2.2.2.2.2.2.1])
    have heq : p + 1 + mGap p - W = c + 1 - W := by
      -- Wait: mGap p = lam c, so p + mGap p = c!
      have h1 := (sNext_unique hpM hc (by linarith [lam_pos c]) hci.2.2).2
      linarith
    rwa [heq] at hblock

/-- Cell data for any non-wall limit `b` of `M` (Section 8.1). -/
lemma cell_of_nonwall_limit {b : ℚ} (hb : IsLimitM b) (hnot : ¬ M (b - 1)) :
    let c := xOf b; let V := c + 1; let m := mGap c
    1 < b ∧ M c ∧ V < b ∧ b < V + m ∧
    ∃ W : ℚ, IsPow2 W ∧ W ≤ m ∧
      let l := V + m - W; let R := l + W / 2
      l < b ∧ b ≤ R ∧
      (∀ t, l ≤ t → t ≤ R → (M t ↔ M (V - W + 2 * (t - l)))) ∧
      (∀ t, l < t → t ≤ R → (IsLimitM t ↔ IsLimitM (V - W + 2 * (t - l)))) := by
  have hb_gt1 : 1 < b := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact hnot (by simpa using M_zero)
    · rcases (M_below_one_iff hlt).mp hb.1 with h0 | ⟨k, hk1, hkeq⟩
      · linarith [hb.2.1]
      · have hnu : nu b = k := by
          have : b = ((2 ^ k - 1 : ℕ) : ℚ) / (2 : ℚ) ^ k := by
            rw [hkeq, Nat.cast_sub Nat.one_le_two_pow]; push_cast; field_simp
          rw [this]; apply nu_eq_of_odd
          have : 2 ^ k = 2 * 2 ^ (k - 1) := by (conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]); ring
          have : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow; exact ⟨2 ^ (k - 1) - 1, by omega⟩
        have hlam_b : lam b = (1 : ℚ) / (2 : ℚ) ^ k := by simp [lam, hnu]
        have hmem := hb.2.2 (lam b / 2) ((isPow2_lam b).div_two) (by linarith [lam_pos b])
        rcases (M_below_one_iff (by linarith [lam_pos b])).mp hmem with h0' | ⟨i, _, hieq⟩
        · rw [hlam_b, hkeq] at h0'
          have : (1 : ℚ) / (2 : ℚ) ^ k ≤ 1 / 2 :=
            one_div_le_one_div_of_le (by norm_num) (by simpa using pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) hk1)
          linarith
        · rw [hlam_b, hkeq] at hieq
          have h1 : (2 : ℚ) ^ i < (2 : ℚ) ^ k :=
            (one_div_lt_one_div (by positivity) (by positivity)).mp (by linarith [show (0:ℚ) < 1 / 2 ^ k by positivity])
          have h2 : (2 : ℚ) ^ (k - 1) < (2 : ℚ) ^ i :=
            (one_div_lt_one_div (by positivity) (by positivity)).mp (by
              have hpk : (2 : ℚ) ^ k = 2 * (2 : ℚ) ^ (k - 1) := by
                (conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]); ring
              have hdiv : (1 : ℚ) / (2 : ℚ) ^ (k - 1) = 2 * ((1 : ℚ) / (2 : ℚ) ^ k) := by
                rw [hpk]; field_simp
              linarith [show (0:ℚ) < 1 / 2 ^ k by positivity])
          have := (pow_lt_pow_iff_right₀ (by norm_num : (1:ℚ) < 2)).mp h1
          have := (pow_lt_pow_iff_right₀ (by norm_num : (1:ℚ) < 2)).mp h2
          omega
  have hx := xOf_spec hb_gt1.le
  set c := xOf b; set V := c + 1; set m := mGap c
  have hVb : V < b := by
    rcases eq_or_lt_of_le hx.2.1 with heq | hlt
    · exfalso; apply hnot
      have heq' : b - 1 = c := by linarith
      rw [heq']; exact hx.1
    · exact hlt
  have hbm : b < V + m := hx.2.2.1
  -- Pick unique power W ≤ m such that V + m - W < b ≤ V + m - W/2!
  have hs := sNext_spec hx.1
  have hm_pos : 0 < m := hs.2.2.2.2.2.2.2.1
  have hex : ∃ n : ℕ, m / (2 : ℚ) ^ n ≤ V + m - b := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos (sub_pos.mpr hbm) hm_pos) (by norm_num : (1/2 : ℚ) < 1)
    refine ⟨n, le_of_lt ?_⟩
    rw [show m / (2 : ℚ) ^ n = m * (1 / 2 : ℚ) ^ n by rw [one_div_pow]; ring]
    calc m * (1 / 2 : ℚ) ^ n < m * ((V + m - b) / m) := mul_lt_mul_of_pos_left hn hm_pos
      _ = V + m - b := by field_simp [hm_pos.ne']
  classical
  set n := Nat.find hex
  have hn_pos : 1 ≤ n := by
    by_contra h0; push Not at h0
    have hn0 : Nat.find hex = 0 := by omega
    have hle := Nat.find_spec hex; rw [hn0, pow_zero, div_one] at hle; linarith
  set W := m / (2 : ℚ) ^ (n - 1)
  have hW_pow : IsPow2 W := hs.2.2.2.2.2.2.1.div ⟨((n - 1 : ℕ) : ℤ), by rw [zpow_natCast]⟩
  have hW_le : W ≤ m := div_le_self hm_pos.le (one_le_pow₀ (by norm_num : (1:ℚ) ≤ 2))
  have hlb : V + m - W < b := by
    have hgt := Nat.find_min hex (show n - 1 < Nat.find hex by omega); push Not at hgt; linarith
  have hbR : b ≤ V + m - W + W / 2 := by
    have hle := Nat.find_spec hex
    have : m / (2 : ℚ) ^ n = W / 2 := by
      simp [W]; (conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]); field_simp
    linarith
  refine ⟨hb_gt1, hx.1, hVb, hbm, W, hW_pow, hW_le, hlb, hbR, ?_, ?_⟩
  · intro t ht1 ht2
    rcases eq_or_lt_of_le ht2 with rfl | hlt
    · have hR_eq : V + m - W + W / 2 = c + 1 + m - W / 2 := by simp [V]; ring
      have hV_eq : V - W + 2 * (V + m - W + W / 2 - (V + m - W)) = V := by ring
      have hRM : M (V + m - W + W / 2) := by
        rw [hR_eq]; exact (block_left_limit hx.1 (hW_pow.div_two) (by linarith [hW_pow.pos])).1
      have hVM : M V := M_add_one hx.1
      rw [hV_eq]; exact ⟨fun _ => hVM, fun _ => hRM⟩
    · have := block_iff hx.1 hW_pow hW_le ht1 (by linarith)
      have heq : 2 * t - 1 - (c + 2 * m - W) = V - W + 2 * (t - (V + m - W)) := by simp [V]; ring
      rwa [heq] at this
  · intro t ht1 ht2
    rcases eq_or_lt_of_le ht2 with rfl | hlt
    · have hR_eq : V + m - W + W / 2 = c + 1 + m - W / 2 := by simp [V]; ring
      have hRL : IsLimitM (V + m - W + W / 2) := by
        rw [hR_eq]; exact block_left_limit hx.1 (hW_pow.div_two) (by linarith [hW_pow.pos])
      have hVL : IsLimitM V := M_wall_isLimit hx.1
      have : V - W + 2 * (V + m - W + W / 2 - (V + m - W)) = V := by ring
      rw [this]; exact ⟨fun _ => hVL, fun _ => hRL⟩
    · have := block_isLimit_iff hx.1 hW_pow hW_le ht1 (by linarith)
      have heq : 2 * t - 1 - (c + 2 * m - W) = V - W + 2 * (t - (V + m - W)) := by simp [V]; ring
      rwa [heq] at this

/-- Lemma 8.2 (Support): Let `d ≤ 1` be a power, `b ∈ dℤ` a limit, `0 < G < d`, `b - G ∈ M`.
    (a) If `b = T + 1` is a wall, then `Admissible T G` and `M (T + 1 - G)`.
    (b) Otherwise, in the cell `[l, R]` of `b` (`c = xOf b`, `V = c + 1`, `W`, `ψ`):
        `2*d ≤ W`, `OnGrid (2*d) l`, `IsLimitM (ψ b)`, `OnGrid (2*d) (ψ b)`,
        `l < b - G`, `b - G < R`, `M (ψ b - 2*G)`, `Admissible c (2*G)`, `M (c + 1 - 2*G)`,
        and if `b < R` then `4*d ≤ W` and `M (c + 1 - (2*d + 2*G))`! -/
lemma support_nonwall {d b G : ℚ} (hd : IsPow2 d) (_hd1 : d ≤ 1)
    (hb : IsLimitM b) (hnot : ¬ M (b - 1)) (hbg : OnGrid d b)
    (hG0 : 0 < G) (hGd : G < d) (hM : M (b - G)) :
    let c := xOf b; let V := c + 1; let m := mGap c
    ∃ W : ℚ, IsPow2 W ∧ W ≤ m ∧
      let l := V + m - W; let R := l + W / 2
      let ψ := fun t => V - W + 2 * (t - l)
      l < b ∧ b ≤ R ∧
      (∀ t, l ≤ t → t ≤ R → (M t ↔ M (ψ t))) ∧
      (∀ t, l < t → t ≤ R → (IsLimitM t ↔ IsLimitM (ψ t))) ∧
      2 * d ≤ W ∧ OnGrid (2 * d) l ∧ IsLimitM (ψ b) ∧ OnGrid (2 * d) (ψ b) ∧
      l < b - G ∧ b - G < R ∧ M (ψ b - 2 * G) ∧
      IsDyadic G ∧ 2 * G ≤ lam c ∧ M (c + 1 - 2 * G) ∧
      (b < R → 4 * d ≤ W ∧ M (c + 1 - (2 * d + 2 * G))) := by
  have hcell := cell_of_nonwall_limit hb hnot
  rcases hcell with ⟨hb_gt1, hcM, hVb, hbm, W, hW_pow, hW_le, hlb, hbR, hMiff, hLiff⟩
  set c := xOf b; set V := c + 1; set m := mGap c
  set l := V + m - W; set R := l + W / 2
  set ψ := fun t => V - W + 2 * (t - l)
  have hs := sNext_spec hcM
  have hl_grid_W : OnGrid W l := by
    have h1 := OnGrid.of_le_pow hW_pow (isPow2_lam c) (by linarith [hs.2.2.2.2.1]) (onGrid_lam hcM.isDyadic)
    have h2 := OnGrid.one_of_le_one hW_pow (by linarith [hs.2.2.2.2.2.2.2.2])
    have h3 := OnGrid.of_le_pow hW_pow hs.2.2.2.2.2.2.1 hW_le (OnGrid.self m)
    exact ((h1.add h2).add h3).sub (OnGrid.self W)
  have hR_grid_W2 : OnGrid (W / 2) R :=
    (OnGrid.of_le_pow (hW_pow.div_two) hW_pow (by linarith [hW_pow.pos]) hl_grid_W).add (OnGrid.self _)
  -- Show 2 * d ≤ W, and if b < R then 4 * d ≤ W!
  have h2d_W : 2 * d ≤ W := by
    rcases eq_or_lt_of_le hbR with heq | hlt
    · -- b = R is an odd multiple of W/2, so if W/2 < d then R is not on d-grid!
      by_contra hgt; push Not at hgt
      have hW_le_d : W ≤ d := by
        rcases hW_pow.le_or_le hd with h | h; exact h; linarith
      have hW2_g : OnGrid W b := by
        rw [heq]; exact OnGrid.of_le_pow hW_pow hd hW_le_d (by rwa [← heq])
      have hW_l : OnGrid W (W / 2) := by
        have h := hW2_g.sub hl_grid_W
        have hsub : b - l = W / 2 := by rw [heq]; simp [R]
        rwa [hsub] at h
      rcases hW_l with ⟨a, ha⟩
      have : (a : ℚ) = 1 / 2 := by field_simp [hW_pow.ne_zero] at ha; linarith
      have : 2 * a = 1 := by exact_mod_cast (by linarith : 2 * (a : ℚ) = 1)
      omega
    · have h4d : 4 * d ≤ W := by
        by_contra hgt; push Not at hgt
        have hW2_lt_2d : W / 2 < 2 * d := by linarith
        have hW2_le_d : W / 2 ≤ d := by
          rcases (hW_pow.div_two).le_or_le hd with h | h; exact h
          linarith
        have hlg := OnGrid.of_le_pow (hW_pow.div_two) hd hW2_le_d hbg
        have h1 := OnGrid.add_lt_le (hW_pow.div_two).pos
          (OnGrid.of_le_pow (hW_pow.div_two) hW_pow (by linarith [hW_pow.pos]) hl_grid_W) hlg hlb
        have h2 := OnGrid.add_lt_le (hW_pow.div_two).pos hlg hR_grid_W2 hlt
        linarith [show R = l + W / 2 from rfl, hW_pow.pos]
      linarith
  have h4d_if_lt : b < R → 4 * d ≤ W := fun hlt => by
    by_contra hgt; push Not at hgt
    have hW2_le_d : W / 2 ≤ d := by
      rcases (hW_pow.div_two).le_or_le hd with h | h; exact h
      have := hd.two_mul_le_of_lt (hW_pow.div_two) (by linarith); linarith
    have hlg := OnGrid.of_le_pow (hW_pow.div_two) hd hW2_le_d hbg
    have h1 := OnGrid.add_lt_le (hW_pow.div_two).pos
      (OnGrid.of_le_pow (hW_pow.div_two) hW_pow (by linarith [hW_pow.pos]) hl_grid_W) hlg hlb
    have h2 := OnGrid.add_lt_le (hW_pow.div_two).pos hlg hR_grid_W2 hlt
    linarith [show R = l + W / 2 from rfl, hW_pow.pos]
  have hl_2d : OnGrid (2 * d) l := OnGrid.of_le_pow (hd.mul_two) hW_pow h2d_W hl_grid_W
  have hl_d : OnGrid d l := OnGrid.of_le_pow hd (hd.mul_two) (by linarith [hd.pos]) hl_2d
  have hl_lt_bG : l < b - G := by
    have := OnGrid.add_lt_le hd.pos hl_d hbg hlb; linarith
  have hψb_lim : IsLimitM (ψ b) := (hLiff b hlb hbR).mp hb
  have hψb_2d : OnGrid (2 * d) (ψ b) := by
    have h1 : OnGrid (2 * d) V :=
      (OnGrid.of_le_pow (hd.mul_two) (isPow2_lam c) (by linarith [hs.2.2.2.2.1]) (onGrid_lam hcM.isDyadic)).add
        (OnGrid.one_of_le_one (hd.mul_two) (by linarith [hs.2.2.2.2.2.2.2.2]))
    have h2 := OnGrid.of_le_pow (hd.mul_two) hW_pow h2d_W (OnGrid.self W)
    have h3 := (hbg.sub hl_d).mul_two
    exact (h1.sub h2).add h3
  have hψ_bG_M : M (ψ b - 2 * G) := by
    have := (hMiff (b - G) hl_lt_bG.le (by linarith)).mp hM
    convert this using 1; simp [ψ]; ring
  have hG_dy : IsDyadic G := by
    have hbd : IsDyadic b := hb.1.isDyadic
    have hbGd : IsDyadic (b - G) := hM.isDyadic
    simpa [sub_sub_cancel] using hbd.sub hbGd (by linarith)
  have h2G_le_lam : 2 * G ≤ lam c := by linarith [hs.2.2.2.2.1]
  -- K = V - ψ b = W - 2*(b - l) ∈ (2*d)ℤ, K ≥ 0!
  set K := V - ψ b
  have hK_nonneg : 0 ≤ K := by simp [K, ψ]; linarith [show R = l + W / 2 from rfl]
  have hK_dy : IsDyadic K := (hcM.isDyadic.add (IsDyadic.of_nat 1)).sub hψb_lim.1.isDyadic (by push_cast; linarith)
  have hK_2d : OnGrid (2 * d) K :=
    ((OnGrid.of_le_pow (hd.mul_two) (isPow2_lam c) (by linarith [hs.2.2.2.2.1]) (onGrid_lam hcM.isDyadic)).add
      (OnGrid.one_of_le_one (hd.mul_two) (by linarith [hs.2.2.2.2.2.2.2.2]))).sub hψb_2d
  have hK2G_adm : Admissible c (K + 2 * G) :=
    ⟨hcM, hK_dy.add hG_dy.mul_two, by simp [K, ψ]; linarith [hs.2.2.2.2.1]⟩
  have h2G_M : M (c + 1 - 2 * G) :=
    nested_rows_same hK2G_adm ⟨hcM, hG_dy.mul_two, h2G_le_lam⟩
      (DyadDom.add_grid_right hK_dy hG_dy.mul_two (hd.mul_two) hK_2d (by linarith))
      (by convert hψ_bG_M using 1; simp [K, V]; ring)
  refine ⟨W, hW_pow, hW_le, hlb, hbR, hMiff, hLiff, h2d_W, hl_2d, hψb_lim, hψb_2d,
    hl_lt_bG, by linarith, hψ_bG_M, hG_dy, h2G_le_lam, h2G_M, fun hlt => ?_⟩
  have h4d := h4d_if_lt hlt
  refine ⟨h4d, ?_⟩
  have hK_pos : 0 < K := by simp [K, ψ]; linarith
  have hK_ge_2d : 2 * d ≤ K := by
    have := OnGrid.add_lt_le (by linarith [hd.pos]) (OnGrid.zero _) hK_2d hK_pos; linarith
  have hK'_dy : IsDyadic (K - 2 * d) := by
    have h2d_dy : IsDyadic (2 * d) := by
      rcases (hd.mul_two).le_one_iff.mp (by linarith [hs.2.2.2.2.2.2.2.2]) with ⟨k, hk⟩
      exact ⟨k, 1, by simpa using hk⟩
    exact hK_dy.sub h2d_dy hK_ge_2d
  have h2d_dy : IsDyadic (2 * d) := by
    rcases (hd.mul_two).le_one_iff.mp (by linarith [hs.2.2.2.2.2.2.2.2]) with ⟨k, hk⟩
    exact ⟨k, 1, by simpa using hk⟩
  have hK'_2d : OnGrid (2 * d) (K - 2 * d) := hK_2d.sub (OnGrid.self _)
  -- Wait: `2*d + 2*G ⊑ K + 2*G`: write `K = K1 + 2*d` with `K1 ∈ 4*d*ℤ`?
  -- Wait: if `K = 2*d`, `2*d + 2*G = K + 2*G`!
  -- If `K ≥ 4*d` and `K ∈ 2*d*ℤ`, write `K + 2*G = (K - 2*d) + (2*d + 2*G)` and apply `carry_add_general`!
  have hdom_2dG : DyadDom (2 * d + 2 * G) (K + 2 * G) := by
    rcases eq_or_lt_of_le hK_ge_2d with heq | hgt
    · rw [← heq]; exact DyadDom.refl _
    · -- Let 2^eW be the smallest power > K? No, let `q` be a power ≥ 4*d with `K + 2*G`:
      -- `K ∈ (2*d)ℤ` and `K ≥ 4*d`. Write `K = (K - 2*d) + 2*d`!
      -- Apply `Dom.tail_sub_pow`? No! Simply write `K - 2*d = K_hi + ...`!
      -- Wait: `bits (2*d + 2*G) = e_{2d} :: bits (2*G)`. And `K ≥ 2*d` is a positive multiple of `2*d`!
      -- So `bits (K + 2*G) = bits K ++ bits (2*G)` where `bits K` is nonempty with ALL elements `≥ e_{2d}`!
      -- Thus `Dom (e_{2d} :: bits (2*G)) (bits K ++ bits (2*G))`!
      rcases (hd.mul_two) with ⟨ed2, hed2⟩
      have hK_bits_ge : ∀ e ∈ bits K, ed2 ≤ e := by
        have aux : ∀ {l : List ℤ}, StrictDesc l → OnGrid ((2 : ℚ) ^ ed2) (bitsVal l) →
            ∀ e ∈ l, ed2 ≤ e := by
          intro l; induction l with
          | nil => intro _ _ e he; cases he
          | cons a as iha =>
            intro hsd hgr e he
            have hge_a : ed2 ≤ a := by
              by_contra hlt'; push Not at hlt'
              have hlt_pow : bitsVal (a :: as) < (2 : ℚ) ^ ed2 :=
                bitsVal_lt_two_pow_of_lt hsd (fun x hx => by
                  cases hx with
                  | head => exact hlt'
                  | tail _ hxt =>
                    have aux2 : ∀ {xs : List ℤ} {y : ℤ}, StrictDesc (y :: xs) → ∀ z ∈ xs, z < y := by
                      intro xs; induction xs with
                      | nil => intro y _ z hz; cases hz
                      | cons u us ihu =>
                        intro y ⟨huy, hsdu⟩ z hz
                        cases hz with | head => exact huy | tail _ hzt => exact lt_trans (ihu hsdu z hzt) huy
                    exact lt_trans (aux2 hsd x hxt) hlt')
              linarith [OnGrid.add_lt_le (by positivity) (OnGrid.zero _) hgr (bitsVal_pos_of_ne_nil (List.cons_ne_nil a as))]
            cases he with
            | head => exact hge_a
            | tail _ htl =>
              have hsd' : StrictDesc as := by cases as with | nil => trivial | cons _ _ => exact hsd.2
              have hgr' : OnGrid ((2 : ℚ) ^ ed2) (bitsVal as) := by
                have := hgr.sub (OnGrid.of_le_pow ⟨ed2, rfl⟩ ⟨a, rfl⟩
                  (zpow_le_zpow_right₀ (by norm_num : (1:ℚ) ≤ 2) hge_a) (OnGrid.self _))
                simpa [bitsVal] using this
              exact iha hsd' hgr' e htl
        exact aux (bits_strictDesc K) (by rwa [bits_val hK_dy, ← hed2])
      have h2G_bits_lt : ∀ e ∈ bits (2 * G), e < ed2 := by
        intro e he; by_contra hge_e; push Not at hge_e
        have aux : ∀ {l : List ℤ}, e ∈ l → (2 : ℚ) ^ e ≤ bitsVal l := by
          intro l hl; induction l with
          | nil => cases hl
          | cons u us ihu =>
            simp only [bitsVal]
            cases hl with | head => linarith [bitsVal_nonneg us] | tail _ ht => linarith [ihu ht, (show 0 < (2:ℚ)^u by positivity)]
        linarith [aux he, bits_val hG_dy.mul_two, zpow_le_zpow_right₀ (by norm_num : (1:ℚ) ≤ 2) hge_e, hed2]
      have hsd1 : StrictDesc (ed2 :: bits (2 * G)) := by
        cases h : bits (2 * G) with
        | nil => trivial
        | cons a as => exact ⟨h2G_bits_lt a (by rw [h]; simp), by rw [← h]; exact bits_strictDesc _⟩
      have hsd2 : StrictDesc (bits K ++ bits (2 * G)) := by
        have aux : ∀ {l1 l2 : List ℤ}, StrictDesc l1 → StrictDesc l2 →
            (∀ x ∈ l1, ∀ y ∈ l2, y < x) → StrictDesc (l1 ++ l2) := by
          intro l1 l2; induction l1 with
          | nil => intro _ h2 _; exact h2
          | cons a as iha =>
            intro h1 h2 hlt'
            cases as with
            | nil => cases l2 with | nil => trivial | cons b bs => exact ⟨hlt' a (by simp) b (by simp), h2⟩
            | cons c cs => exact ⟨h1.1, iha h1.2 h2 (fun x hx y hy => hlt' x (by simp [hx]) y hy)⟩
        exact aux (bits_strictDesc K) (bits_strictDesc _)
          (fun x hx y hy => lt_of_lt_of_le (h2G_bits_lt y hy) (hK_bits_ge x hx))
      have hval2 : bitsVal (bits K ++ bits (2 * G)) = K + 2 * G := by
        have aux : ∀ l1 l2 : List ℤ, bitsVal (l1 ++ l2) = bitsVal l1 + bitsVal l2 := by
          intro l1 l2; induction l1 with | nil => simp [bitsVal] | cons a as iha => simp [bitsVal, iha]; ring
        rw [aux, bits_val hK_dy, bits_val hG_dy.mul_two]
      unfold DyadDom
      rw [bits_eq_of_repr (h2d_dy.add hG_dy.mul_two) hsd1 (by simp [bitsVal, ← hed2, bits_val hG_dy.mul_two]),
          bits_eq_of_repr (hK_dy.add hG_dy.mul_two) hsd2 hval2]
      cases hk : bits K with
      | nil => have := bits_val hK_dy; rw [hk, bitsVal] at this; linarith
      | cons ak aks =>
        rw [List.cons_append]
        exact Dom.cons (hK_bits_ge ak (by rw [hk]; simp))
          (Dom.append_left_of_strictDesc (by
            rw [hk, List.cons_append] at hsd2
            cases htmp : aks ++ bits (2 * G) with
            | nil => trivial
            | cons u us => rw [htmp] at hsd2; exact hsd2.2))
  exact nested_rows_same hK2G_adm ⟨hcM, h2d_dy.add hG_dy.mul_two, by linarith [hs.2.2.2.2.1]⟩
    hdom_2dG (by convert hψ_bG_M using 1; simp [K, V]; ring)

-- Section 5c: Exchange (Lemma 7.1), Projection (8.3), Transfer (8.4), Spacing (8.5),
-- Descent invariant (9.1), No wall upper (9.1), Doubling step (9.2), Last cell (9.3),
-- Complete proof of Theorem 6.1 (M_closed_fuse) and FusibleNumber.conj_7_1!

/-- Every limit of `M` is at least `1`. -/
lemma IsLimitM.one_le {b : ℚ} (hl : IsLimitM b) : 1 ≤ b := by
  by_cases hwall : M (b - 1)
  · linarith [hwall.nonneg]
  · exact (cell_of_nonwall_limit hl hwall).1.le

/-- Lemma 7.1 (Exchange): for a minimizing split `(u, v)` of the least missing fusion `r`,
    with `β = COf v`, `ω = wOf v`:
    `β + ω ≤ x + 2*m < u`, `∀ i, AOf^[i+1] u ≤ AOf^[i] β`, and `ω ≤ lam u`. -/
lemma exchange_lemma {r u v : ℚ} (hr_gt1 : 1 < r) (_hr_not : ¬ M r)
    (hmin : ∀ a b : ℚ, M a → M b → |a - b| < 1 → (a + b + 1) / 2 < r → M ((a + b + 1) / 2))
    (hu_isol : IsIsolM u) (hv_isol : IsIsolM v)
    (huv : u ≤ v) (hvu1 : v - u < 1) (hsum : (u + v + 1) / 2 = r)
    (hu_min : ∀ u' : ℚ, M u' → (∃ v' : ℚ, M v' ∧ u' ≤ v' ∧ v' - u' < 1 ∧ (u' + v' + 1) / 2 = r) → u ≤ u')
    (hu_gt_x2m : xOf r + 2 * mGap (xOf r) < u) :
    let β := COf v; let ω := wOf v
    β + ω ≤ xOf r + 2 * mGap (xOf r) ∧
    (∀ i : ℕ, AOf^[i + 1] u ≤ AOf^[i] β) ∧
    ω ≤ lam u := by
  have hbr := block_spec hr_gt1.le
  set x := xOf r; set U := x + 1; set m := mGap x
  have hx2m_ge1 : 1 ≤ x + 2 * m := (M_add_two_mGap_isLimit hbr.1).one_le
  have hu_gt1 : 1 < u := by linarith
  have hv_gt1 : 1 < v := lt_of_lt_of_le hu_gt1 huv
  have hbv := block_spec hv_gt1.le
  set a := AOf u; set β := COf v; set b := AOf v; set z := xOf v; set ω := wOf v
  have hbu := block_spec hu_gt1.le
  have hCu_M : M (COf u) := block_COf_mem hu_gt1.le
  have ha_M : M a := AOf_mem hu_isol.1
  have hβ_M : M β := block_COf_mem hv_gt1.le
  have hb_M : M b := AOf_mem hv_isol.1
  have hz_le_x : z ≤ x := (xOf_spec hr_gt1.le).2.2.2 z hbv.1 (by linarith [hbv.2.1])
  have hβω_le : β + ω ≤ x + 2 * m := by
    have hβ_eq : β + ω = z + 2 * mGap z := by linarith [hbv.2.2.2.2.2.2.2.1]
    rw [hβ_eq]
    rcases eq_or_lt_of_le hz_le_x with heq | hzx
    · rw [heq]
    · exact M_no_limit_between_two_mGap hbv.1 (M_add_two_mGap_isLimit hbr.1)
        (by linarith [(sNext_spec hbr.1).2.2.2.2.2.2.2.1])
  -- Forbidden shift (12): no 0 < h < 1 with a - h ∈ M, β + h ∈ M, β + h < u!
  have hforb : ∀ h : ℚ, 0 < h → h < 1 → M (a - h) → M (β + h) → β + h < u → False := by
    intro h hh0 hh1 ha' hβ' hlt_u
    set u' := u - h / 2; set v' := v + h / 2
    have hCu_le_a : COf u ≤ a := hbu.2.2.2.2.2.2.2.2.2.2.1 |> fun h1 => le_trans hbu.2.2.2.2.2.2.2.2.2.1 h1
    have hβ_le_b : β ≤ b := le_trans hbv.2.2.2.2.2.2.2.2.2.1 hbv.2.2.2.2.2.2.2.2.2.2.1
    have hleg_u : |COf u - (a - h)| < 1 := by
      rw [abs_lt]; constructor <;> linarith [hbu.2.2.2.2.2.2.2.2.2.2.2.2.2.1, (sNext_spec hbu.1).2.2.2.2.2.2.2.1]
    have hleg_v : |(β + h) - b| < 1 := by
      rw [abs_lt]; constructor <;> linarith [hbv.2.2.2.2.2.2.2.2.2.2.2.2.2.1, (sNext_spec hbv.1).2.2.2.2.2.2.2.1]
    have hu'_eq : (COf u + (a - h) + 1) / 2 = u' := by
      simp [u', a]; linarith [hbu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    have hu'_M : M u' := by
      rw [← hu'_eq]
      exact hmin (COf u) (a - h) hCu_M ha' hleg_u (by rw [hu'_eq]; simp [u']; linarith)
    have hv'_eq : ((β + h) + b + 1) / 2 = v' := by
      simp [v', β, b]; linarith [hbv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    have hv'_M : M v' := by
      rw [← hv'_eq]
      exact hmin (β + h) b hβ' hb_M hleg_v (by rw [hv'_eq]; simp [v']; linarith [hbv.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hbv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, (sNext_spec hbv.1).2.2.2.2.2.2.2.1])
    have hv'_u' : v' - u' < 1 := by
      simp [u', v']
      linarith [hbv.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hbv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, (sNext_spec hbv.1).2.2.2.2.2.2.2.1]
    have hle := hu_min u' hu'_M ⟨v', hv'_M, by simp [u', v']; linarith, hv'_u', by simp [u', v']; linarith⟩
    simp [u'] at hle; linarith
  -- Comparison of paths: ∀ i, AOf^[i] a ≤ AOf^[i] β!
  have hpaths : ∀ i : ℕ, AOf^[i] a ≤ AOf^[i] β := by
    by_contra hnot_p; push Not at hnot_p
    classical
    set j := Nat.find hnot_p
    have hj_gt : AOf^[j] β < AOf^[j] a := Nat.find_spec hnot_p
    have hj_le : ∀ i < j, AOf^[i] a ≤ AOf^[i] β := fun i hi => not_lt.mp (Nat.find_min hnot_p hi)
    have ha_isol : IsIsolM a := ((AOf_isIsol hu_isol).2 hu_gt1.le).1
    have hβ_pos : 0 < β := by
      linarith [hbv.1.nonneg, (sNext_spec hbv.1).2.2.2.2.2.2.2.1, hbv.2.2.2.2.1, hbv.2.2.2.2.2.2.2.1]
    set Δ := AOf^[j] a - AOf^[j] β
    set h := Δ / (2 : ℚ) ^ j
    have hΔ_pos : 0 < Δ := sub_pos.mpr hj_gt
    have hh_pos : 0 < h := div_pos hΔ_pos (by positivity)
    -- j = 0: direct exchange of a and β!
    cases hj : j with
    | zero =>
      rw [hj] at hj_gt
      simp only [Function.iterate_zero_apply] at hj_gt
      have hΔ_lt1 : a - β < 1 := by
        linarith [hbu.2.2.2.2.2.2.2.2.2.2.2.1, hbu.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hbv.2.2.1, hbv.2.2.2.2.1, hbv.2.2.2.2.2.2.2.1]
      exact hforb (a - β) (sub_pos.mpr hj_gt) hΔ_lt1 (by simpa using hβ_M) (by simpa using ha_M)
        (by linarith [hbu.2.2.2.2.2.2.2.2.2.2.2.1, hbu.2.2.2.2.2.2.2.2.2.2.2.2.1])
    | succ j' =>
      rw [hj] at hj_gt
      have hΔ_eq : Δ = AOf^[j' + 1] a - AOf^[j' + 1] β := by simp [Δ, hj]
      have hh_eq : h = Δ / (2 : ℚ) ^ (j' + 1) := by simp [h, hj]
      -- q_{j'} ≥ 1 (otherwise q_j < q_{j'}, contradicting p_j > q_j and p_{j'} ≤ q_{j'}!)
      have hq_prev_ge1 : 1 ≤ AOf^[j'] β := by
        by_contra hlt1; push Not at hlt1
        have hqp_le : AOf^[j'] a ≤ AOf^[j'] β := hj_le j' (by omega)
        have hp_M : M (AOf^[j'] a) := by clear * - ha_M; induction j' with | zero => exact ha_M | succ k ih => rw [Function.iterate_succ_apply']; exact AOf_mem ih
        have hq_M : M (AOf^[j'] β) := by clear * - hβ_M; induction j' with | zero => exact hβ_M | succ k ih => rw [Function.iterate_succ_apply']; exact AOf_mem ih
        have hp_pos : 0 < AOf^[j'] a := by
          by_contra h0; push Not at h0
          have : AOf^[j'] a = 0 := le_antisymm h0 hp_M.nonneg
          rw [Function.iterate_succ_apply' AOf j' a, this, AOf_zero] at hj_gt
          have : 0 ≤ AOf^[j' + 1] β := by
            rw [Function.iterate_succ_apply']; exact AOf_nonneg hq_M
          linarith
        have hmono : AOf (AOf^[j'] a) ≤ AOf (AOf^[j'] β) := by
          have h1 : AOf (AOf^[j'] a) = 2 * AOf^[j'] a - 1 := by simp [AOf, not_le.mpr (lt_of_le_of_lt hqp_le hlt1), hp_pos]
          have h2 : AOf (AOf^[j'] β) = 2 * AOf^[j'] β - 1 := by simp [AOf, not_le.mpr hlt1, lt_of_lt_of_le hp_pos hqp_le]
          linarith
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at hj_gt
        linarith
      -- For all i < j' + 1, AOf^[i] β ≥ 1!
      have hq_ge1 : ∀ i ≤ j', 1 ≤ AOf^[i] β := by
        intro i hi
        by_contra hlt1; push Not at hlt1
        have hdec : ∀ k, i ≤ k → AOf^[k] β < 1 := by
          intro k hk; induction hk with
          | refl => exact hlt1
          | @step k' _ ih =>
            have hqM : M (AOf^[k'] β) := by clear * - hβ_M; induction k' with | zero => exact hβ_M | succ t iht => rw [Function.iterate_succ_apply']; exact AOf_mem iht
            by_cases h0 : AOf^[k'] β = 0
            · rw [Function.iterate_succ_apply', h0, AOf_zero]; norm_num
            · rw [Function.iterate_succ_apply']
              exact lt_trans (AOf_strict_dec hqM (lt_of_le_of_ne hqM.nonneg (Ne.symm h0))) ih
        linarith [hdec j' hi]
      have hΔ_lt1 : Δ < 1 := by
        have h1 : AOf^[j' + 1] a < AOf^[j'] a := by
          rw [Function.iterate_succ_apply']
          have hpM : M (AOf^[j'] a) := by clear * - ha_M; induction j' with | zero => exact ha_M | succ t iht => rw [Function.iterate_succ_apply']; exact AOf_mem iht
          have hp_pos : 0 < AOf^[j'] a := by
            by_contra h0; push Not at h0
            have : AOf^[j'] a = 0 := le_antisymm h0 hpM.nonneg
            rw [Function.iterate_succ_apply' AOf j' a, this, AOf_zero] at hj_gt
            have hqM : M (AOf^[j' + 1] β) := by clear * - hβ_M; induction (j' + 1) with | zero => exact hβ_M | succ t iht => rw [Function.iterate_succ_apply']; exact AOf_mem iht
            linarith [hqM.nonneg]
          exact AOf_strict_dec hpM hp_pos
        have h2 : AOf^[j'] a ≤ AOf^[j'] β := hj_le j' (by omega)
        have h3 : AOf^[j'] β - AOf^[j' + 1] β ≤ 1 / 2 := by
          rw [Function.iterate_succ_apply']
          have hbq := block_spec hq_prev_ge1
          have hs := sNext_spec hbq.1
          linarith [hbq.2.2.2.2.2.1, hbq.2.2.2.2.2.2.2.1, hbq.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2]
        linarith [hΔ_eq]
      have hh_lt1 : h < 1 := lt_of_le_of_lt (div_le_self hΔ_pos.le (one_le_pow₀ (by norm_num : (1:ℚ) ≤ 2))) hΔ_lt1
      -- Backward induction on the β-path: M (AOf^[i] β + Δ/2^(j'+1-i)) AND strictly inside block B_i!
      have hβ_in_block : ∀ k ≤ j' + 1,
          let i := j' + 1 - k
          M (AOf^[i] β + Δ / (2 : ℚ) ^ k) ∧
          (k = 0 ∨ AOf^[i] β + Δ / (2 : ℚ) ^ k < xOf (AOf^[i] β) + 1 + mGap (xOf (AOf^[i] β)) - wOf (AOf^[i] β) / 2) := by
        intro k
        induction k with
        | zero =>
          intro _
          refine ⟨?_, Or.inl rfl⟩
          simp only [Nat.sub_zero, pow_zero, div_one]
          have : AOf^[j' + 1] β + Δ = AOf^[j' + 1] a := by linarith [hΔ_eq]
          rw [this]
          clear * - ha_M
          induction (j' + 1) with | zero => exact ha_M | succ t iht => rw [Function.iterate_succ_apply']; exact AOf_mem iht
        | succ k ih =>
          intro hk
          set i := j' + 1 - (k + 1)
          have hqi_ge1 : 1 ≤ AOf^[i] β := hq_ge1 i (by omega)
          have hbq := block_spec hqi_ge1
          have hidx : j' + 1 - k = i + 1 := by omega
          have ⟨hnext_M, hnext_blk⟩ := ih (by omega)
          rw [hidx, Function.iterate_succ_apply'] at hnext_M hnext_blk
          have hlt_U : AOf (AOf^[i] β) + Δ / (2 : ℚ) ^ k < xOf (AOf^[i] β) + 1 := by
            by_cases hk0 : k = 0
            · subst hk0
              simp only [pow_zero, div_one]
              have heq_a : AOf (AOf^[i] β) + Δ = AOf^[j' + 1] a := by
                have hij : i = j' := by omega
                have h1 : AOf (AOf^[i] β) = AOf^[j' + 1] β := by
                  rw [hij]; exact (Function.iterate_succ_apply' AOf j' β).symm
                linarith [hΔ_eq, h1]
              rw [heq_a]
              have hpM : M (AOf^[j'] a) := by clear * - ha_M; induction j' with | zero => exact ha_M | succ t iht => rw [Function.iterate_succ_apply']; exact AOf_mem iht
              have hp_pos : 0 < AOf^[j'] a := by
                by_contra h0; push Not at h0
                have h0eq : AOf^[j'] a = 0 := le_antisymm h0 hpM.nonneg
                rw [Function.iterate_succ_apply' AOf j' a, h0eq, AOf_zero] at hj_gt
                have hqM : M (AOf^[j' + 1] β) := by clear * - hβ_M; induction (j' + 1) with | zero => exact hβ_M | succ t iht => rw [Function.iterate_succ_apply']; exact AOf_mem iht
                linarith [hqM.nonneg]
              have hi_eq : i = j' := by omega
              rw [hi_eq] at hbq ⊢
              by_cases hp1 : AOf^[j'] a < 1
              · have := AOf_strict_dec hpM hp_pos
                rw [Function.iterate_succ_apply']; linarith [hbq.1.nonneg]
              · have hbp := block_spec (not_lt.mp hp1)
                have hxp_le : xOf (AOf^[j'] a) ≤ xOf (AOf^[j'] β) :=
                  (xOf_spec hq_prev_ge1).2.2.2 _ hbp.1 (by linarith [hbp.2.1, hj_le j' (by omega)])
                rw [Function.iterate_succ_apply']; linarith [hbp.2.2.2.2.2.2.2.2.2.2.2.1]
            · have hblk_next := hnext_blk.resolve_left hk0
              have hqi1_ge1 := hq_ge1 (i + 1) (by omega)
              rw [Function.iterate_succ_apply'] at hqi1_ge1
              have hbq1 := block_spec hqi1_ge1
              have hx1_lt : xOf (AOf (AOf^[i] β)) < xOf (AOf^[i] β) := by
                by_contra hge; push Not at hge
                linarith [hbq1.2.1, hbq.2.2.2.2.2.2.2.2.2.2.2.1]
              have hR_le : xOf (AOf (AOf^[i] β)) + mGap (xOf (AOf (AOf^[i] β))) ≤ xOf (AOf^[i] β) := by
                by_contra hlt'; push Not at hlt'
                exact (sNext_spec hbq1.1).2.2.2.1 _ hbq.1 ⟨hx1_lt, by simpa [sNext] using hlt'⟩
              linarith [hbq1.2.2.2.1.pos]
          have hpow_k1 : Δ / (2 : ℚ) ^ (k + 1) = (Δ / (2 : ℚ) ^ k) / 2 := by rw [pow_succ]; field_simp
          have hblock_in : AOf^[i] β + Δ / (2 : ℚ) ^ (k + 1) <
              xOf (AOf^[i] β) + 1 + mGap (xOf (AOf^[i] β)) - wOf (AOf^[i] β) / 2 := by
            linarith [hbq.2.2.2.2.2.2.2.2.1, hbq.2.2.2.2.2.2.2.1, hpow_k1]
          have hM_out := (block_iff hbq.1 hbq.2.2.2.1 hbq.2.2.2.2.1
            (by linarith [hbq.2.2.2.2.2.1, div_pos hΔ_pos (by positivity : (0:ℚ) < 2^(k+1))]) hblock_in).mpr
            (by convert hnext_M using 1; linarith [hbq.2.2.2.2.2.2.2.2.1, hbq.2.2.2.2.2.2.2.1, hpow_k1])
          exact ⟨hM_out, Or.inr hblock_in⟩
      have hβh_M : M (β + h) := by
        have h1 := (hβ_in_block (j' + 1) le_rfl).1
        simp only [Nat.sub_self, Function.iterate_zero_apply] at h1
        rwa [← hh_eq] at h1
      -- Forward-backward on the a-path: M (a - h)!
      have ha_shift : ∀ k ≤ j' + 1, M (AOf^[j' + 1 - k] a - Δ / (2 : ℚ) ^ k) := by
        intro k
        induction k with
        | zero =>
          intro _; simp only [Nat.sub_zero, pow_zero, div_one]
          have : AOf^[j' + 1] a - Δ = AOf^[j' + 1] β := by linarith [hΔ_eq]
          rw [this]
          clear * - hβ_M
          induction (j' + 1) with | zero => exact hβ_M | succ t iht => rw [Function.iterate_succ_apply']; exact AOf_mem iht
        | succ k ih =>
          intro hk
          set i := j' + 1 - (k + 1)
          have hidx : j' + 1 - k = i + 1 := by omega
          have hnext_M := ih (by omega)
          rw [hidx, Function.iterate_succ_apply'] at hnext_M
          have hp_M : M (AOf^[i] a) := by clear * - ha_M; induction i with | zero => exact ha_M | succ t iht => rw [Function.iterate_succ_apply']; exact AOf_mem iht
          have hp_pos : 0 < AOf^[i] a := by
            by_contra h0; push Not at h0
            have h0eq : AOf^[i] a = 0 := le_antisymm h0 hp_M.nonneg
            have hzero : AOf^[j' + 1] a = 0 := by
              have : j' + 1 = (j' + 1 - i) + i := by omega
              rw [this, Function.iterate_add_apply, h0eq]
              generalize j' + 1 - i = n
              induction n with
              | zero => rfl
              | succ t iht => rw [Function.iterate_succ_apply, AOf_zero, iht]
            have hqM : M (AOf^[j' + 1] β) := by clear * - hβ_M; induction (j' + 1) with | zero => exact hβ_M | succ t iht => rw [Function.iterate_succ_apply']; exact AOf_mem iht
            linarith [hqM.nonneg]
          have hpi_lt_r : AOf^[i] a < r := by
            have h1 : AOf^[i] a ≤ a := by
              clear * - ha_M; induction i with
              | zero => exact le_rfl
              | succ t iht =>
                rw [Function.iterate_succ_apply']
                have hm : M (AOf^[t] a) := by clear * - ha_M; induction t with | zero => exact ha_M | succ s ihs => rw [Function.iterate_succ_apply']; exact AOf_mem ihs
                by_cases h0 : AOf^[t] a = 0
                · rw [h0, AOf_zero]; exact ha_M.nonneg
                · exact le_trans (AOf_strict_dec hm (lt_of_le_of_ne hm.nonneg (Ne.symm h0))).le iht
            linarith [hbu.2.2.2.2.2.2.2.2.2.2.2.1, hbu.2.2.2.2.2.2.2.2.2.2.2.2.1]
          have hCi_M : M (COf (AOf^[i] a)) := by
            by_cases h1 : 1 ≤ AOf^[i] a
            · exact block_COf_mem h1
            · simp [COf, h1]; exact M_zero
          have hpow_k1 : Δ / (2 : ℚ) ^ (k + 1) = (Δ / (2 : ℚ) ^ k) / 2 := by rw [pow_succ]; field_simp
          have hfusion : (COf (AOf^[i] a) + (AOf (AOf^[i] a) - Δ / (2 : ℚ) ^ k) + 1) / 2 =
              AOf^[i] a - Δ / (2 : ℚ) ^ (k + 1) := by
            by_cases h1 : 1 ≤ AOf^[i] a
            · linarith [(block_spec h1).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hpow_k1]
            · simp [COf, AOf, h1, hp_pos, hpow_k1]; ring
          have hleg : |COf (AOf^[i] a) - (AOf (AOf^[i] a) - Δ / (2 : ℚ) ^ k)| < 1 := by
            have hdk_pos : 0 < Δ / (2 : ℚ) ^ k := div_pos hΔ_pos (by positivity)
            have hdk_lt1 : Δ / (2 : ℚ) ^ k < 1 := lt_of_le_of_lt (div_le_self hΔ_pos.le (one_le_pow₀ (by norm_num : (1:ℚ) ≤ 2))) hΔ_lt1
            by_cases h1 : 1 ≤ AOf^[i] a
            · have hbpi := block_spec h1
              rw [abs_lt]; constructor <;> linarith [hbpi.2.2.2.2.2.2.2.2.2.1, hbpi.2.2.2.2.2.2.2.2.2.2.1, hbpi.2.2.2.2.2.2.2.2.2.2.2.2.2.1, (sNext_spec hbpi.1).2.2.2.2.2.2.2.1]
            · simp only [COf, AOf, h1, ↓reduceIte, hp_pos]
              have hA_nonneg := AOf_nonneg hp_M; simp [AOf, h1, hp_pos] at hA_nonneg
              rw [abs_lt]; constructor <;> linarith
          exact hmin _ _ hCi_M hnext_M hleg (by rw [hfusion]; linarith [div_pos hΔ_pos (by positivity : (0:ℚ) < 2^(k+1))]) |>
            fun hm => by rwa [hfusion] at hm
      have hah_M : M (a - h) := by
        have h1 := ha_shift (j' + 1) le_rfl
        simp only [Nat.sub_self, Function.iterate_zero_apply] at h1
        rwa [← hh_eq] at h1
      have hβh_lt_u : β + h < u := by
        by_contra hge; push Not at hge
        have hstep : ∀ i ≤ j' + 1, AOf^[i] β ≤ AOf^[i] u ∧ AOf^[i] u ≤ AOf^[i] β + Δ / (2 : ℚ) ^ (j' + 1 - i) := by
          intro i
          induction i with
          | zero =>
            intro _
            simp only [Function.iterate_zero_apply, Nat.sub_zero]
            exact ⟨by linarith [hβω_le, hbv.2.2.2.1.pos], by linarith [hge, hh_eq]⟩
          | succ i ih =>
            intro hi
            have ⟨hlo, hhi⟩ := ih (by omega)
            have hqi_ge1 := hq_ge1 i (by omega)
            have hbq := block_spec hqi_ge1
            have hblk := (hβ_in_block (j' + 1 - i) (by omega)).2
            have hblk' : AOf^[i] β + Δ / (2 : ℚ) ^ (j' + 1 - i) <
                xOf (AOf^[i] β) + 1 + mGap (xOf (AOf^[i] β)) - wOf (AOf^[i] β) / 2 := by
              rcases hblk with hk0 | hb'
              · omega
              · simpa [show j' + 1 - (j' + 1 - i) = i by omega] using hb'
            have hu_ge1 : 1 ≤ AOf^[i] u := le_trans hqi_ge1 hlo
            have hsame_x : xOf (AOf^[i] u) = xOf (AOf^[i] β) := by
              have hxs := xOf_spec hu_ge1
              apply le_antisymm
              · by_contra hgt; push Not at hgt
                exact (sNext_spec hbq.1).2.2.2.1 _ hxs.1 ⟨hgt, by simp only [sNext]; linarith [hxs.2.1, hblk', hbq.2.2.2.1.pos]⟩
              · exact hxs.2.2.2 _ hbq.1 (by linarith [hbq.2.1])
            have hsame_w : wOf (AOf^[i] u) = wOf (AOf^[i] β) := by
              have hbw := block_spec hu_ge1; rw [hsame_x] at hbw
              rcases hbw.2.2.2.1.le_or_le hbq.2.2.2.1 with h1 | h2
              · exact hbw.2.2.2.1.eq_of_lt_two_mul hbq.2.2.2.1 h1 (by linarith [hbw.2.2.2.2.2.1, hblk'])
              · exfalso; linarith [hbw.2.2.2.2.2.2.1, hbq.2.2.2.2.2.1]
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
                (block_spec hu_ge1).2.2.2.2.2.2.2.2.1, (block_spec hu_ge1).2.2.2.2.2.2.2.1, hsame_x, hsame_w,
                hbq.2.2.2.2.2.2.2.2.1, hbq.2.2.2.2.2.2.2.1]
            have hpow_eq : Δ / (2 : ℚ) ^ (j' + 1 - i) = (Δ / (2 : ℚ) ^ (j' + 1 - (i + 1))) / 2 := by
              rw [show j' + 1 - i = (j' + 1 - (i + 1)) + 1 by omega, pow_succ]; field_simp
            exact ⟨by linarith, by linarith⟩
        have hfin := (hstep (j' + 1) le_rfl).2
        rw [Nat.sub_self, pow_zero, div_one] at hfin
        have hfin2 : AOf^[j' + 1] u ≤ AOf^[j' + 1] a := by linarith [hfin, hΔ_eq]
        have hpM : M (AOf^[j'] a) := by clear * - ha_M; induction j' with | zero => exact ha_M | succ t iht => rw [Function.iterate_succ_apply']; exact AOf_mem iht
        have hp_pos : 0 < AOf^[j'] a := by
          by_contra h0; push Not at h0
          have : AOf^[j'] a = 0 := le_antisymm h0 hpM.nonneg
          rw [Function.iterate_succ_apply' AOf j' a, this, AOf_zero] at hj_gt
          have hqM : M (AOf^[j' + 1] β) := by clear * - hβ_M; induction (j' + 1) with | zero => exact hβ_M | succ t iht => rw [Function.iterate_succ_apply']; exact AOf_mem iht
          linarith [hqM.nonneg]
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply'] at hfin2
        linarith [AOf_strict_dec hpM hp_pos]
      exact hforb h hh_pos hh_lt1 hah_M hβh_M hβh_lt_u
  have hpaths_u : ∀ i : ℕ, AOf^[i + 1] u ≤ AOf^[i] β := fun i => by
    rw [Function.iterate_succ_apply]; exact hpaths i
  -- ω ≤ lam u!
  have hω_le_lamu : ω ≤ lam u := by
    have hωm : ω ≤ mGap z := hbv.2.2.2.2.1
    have h2mz : 2 * mGap z ≤ lam z := (sNext_spec hbv.1).2.2.2.2.1
    have hmz_pos : 0 < mGap z := (sNext_spec hbv.1).2.2.2.2.2.2.2.1
    have hlam_β : lam β = ω := by
      have hz_g := OnGrid.of_le_pow hbv.2.2.2.1 (isPow2_lam z)
        (by linarith) (onGrid_lam hbv.1.isDyadic)
      have h2m_g := OnGrid.of_le_pow hbv.2.2.2.1 ((sNext_spec hbv.1).2.2.2.2.2.2.1.mul_two)
        (by linarith) (OnGrid.self _)
      have hβ_eq := hbv.2.2.2.2.2.2.2.1
      have hβ_g : OnGrid ω β := by rw [hβ_eq]; exact (hz_g.add h2m_g).sub (OnGrid.self ω)
      have hge : ω ≤ lam β := lam_le_of_onGrid hbv.2.2.2.1
        (by linarith [(sNext_spec hbv.1).2.2.2.2.2.2.2.2]) hβ_M.isDyadic hβ_g
      apply le_antisymm _ hge
      by_contra hgt; push Not at hgt
      have h2ω_le : 2 * ω ≤ lam β := hbv.2.2.2.1.two_mul_le_of_lt (isPow2_lam β) hgt
      have hβ_g2 := OnGrid.of_le_pow (hbv.2.2.2.1.mul_two) (isPow2_lam β) h2ω_le (onGrid_lam hβ_M.isDyadic)
      have hz_g2 := OnGrid.of_le_pow (hbv.2.2.2.1.mul_two) (isPow2_lam z)
        (by linarith) (onGrid_lam hbv.1.isDyadic)
      have h2m_g2 := OnGrid.of_le_pow (hbv.2.2.2.1.mul_two) ((sNext_spec hbv.1).2.2.2.2.2.2.1.mul_two)
        (by linarith) (OnGrid.self _)
      have hω_g2 : OnGrid (2 * ω) ω := by
        have := (hz_g2.add h2m_g2).sub hβ_g2; simpa [hβ_eq] using this
      rcases hω_g2 with ⟨k, hk⟩
      have : 2 * k = 1 := by exact_mod_cast (by field_simp [hbv.2.2.2.1.ne_zero] at hk; linarith : (2 * k : ℚ) = 1)
      omega
    have hβ_isol : IsIsolM β := by
      -- β = z + 2*m(z) - ω = s^{(n)}(z) is isolated!
      rcases hbv.2.2.2.1.le_one_iff.mp (by linarith [(sNext_spec hbv.1).2.2.2.2.2.2.2.2]) with ⟨kw, hkw⟩
      rcases (sNext_spec hbv.1).2.2.2.2.2.2.1.le_one_iff.mp (by linarith [(sNext_spec hbv.1).2.2.2.2.2.2.2.2]) with ⟨km, hkm⟩
      have hkm_le : km ≤ kw := (pow_le_pow_iff_right₀ (by norm_num : (1:ℚ) < 2)).mp
        ((one_div_le_one_div (by positivity) (by positivity)).mp (by rw [← hkw, ← hkm]; exact hbv.2.2.2.2.1))
      have hω_eq : ω = mGap z / (2 : ℚ) ^ (kw - km) := by
        rw [hkw, hkm, div_div, ← pow_add, show km + (kw - km) = kw by omega]
      rw [hbv.2.2.2.2.2.2.2.1, hω_eq]
      exact (M_succ_iter hbv.1 (kw - km)).2.2
    have hnu_le : nu a ≤ nu β := by
      by_contra hgt; push Not at hgt
      have hzero : AOf^[nu β] β = 0 := AOf_iter_zero hβ_isol
      have ⟨hpi, _⟩ := AOf_iter_isol_pos ((AOf_isIsol hu_isol).2 hu_gt1.le).1 hgt
      linarith [hpaths (nu β), hpi.2.1]
    have hnu_a : nu a = nu u - 1 := ((AOf_isIsol hu_isol).2 hu_gt1.le).2.2
    have hlam_a : lam a = 2 * lam u := ((AOf_isIsol hu_isol).2 hu_gt1.le).2.1
    have hω_le_la : ω ≤ lam a := by
      rw [← hlam_β, lam, lam]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) hnu_le)
    rcases eq_or_lt_of_le hω_le_la with heq | hlt
    · exfalso
      have ha_isol := ((AOf_isIsol hu_isol).2 hu_gt1.le).1
      have h1 : M (a - ω) := by rw [heq]; exact ha_isol.pred_mem
      have h2 : M (β + ω) := by
        have hβω_eq : β + ω = z + 2 * mGap z := by linarith [hbv.2.2.2.2.2.2.2.1]
        rw [hβω_eq]; exact (M_add_two_mGap_isLimit hbv.1).1
      exact hforb ω hbv.2.2.2.1.pos (by linarith [(sNext_spec hbv.1).2.2.2.2.2.2.2.2]) h1 h2 (by linarith)
    · have := hbv.2.2.2.1.two_mul_le_of_lt (isPow2_lam a) hlt
      linarith
  exact ⟨hβω_le, hpaths_u, hω_le_lamu⟩

/-- Descent invariant (Section 9.1). -/
def DescentInv (r a q d G : ℚ) : Prop :=
  IsPow2 d ∧ d ≤ 1 / 2 ∧
  OnGrid d a ∧ OnGrid d q ∧
  M a ∧ IsLimitM q ∧ q < r ∧
  3 * d ≤ q - a ∧ q - a ≤ 1 ∧
  0 < G ∧ G < d ∧ M (q - G) ∧ IsDyadic G ∧
  -- Spacing (20)
  (∀ t, OnGrid d t → a < t → t < q → M (t - G) →
    ¬ OnGrid (2 * d) (q - t) ∧
    (OnGrid (2 * d) t → a + 3 * d ≤ t)) ∧
  (∀ t1 t2, OnGrid d t1 → a < t1 → t1 < q → M (t1 - G) →
            OnGrid d t2 → a < t2 → t2 < q → M (t2 - G) →
            t1 ≠ t2 → 4 * d ≤ |t1 - t2|) ∧
  -- Midpoint (i) or (ii)
  let Z := (q + a) / 2
  ((¬ M Z) ∨ (IsLimitM a ∧ ¬ IsLimitM Z ∧ ¬ M (Z - d / 2) ∧ ¬ IsPow2 G)) ∧
  -- Paths (21)
  (IsIsolM a → ∃ b, M b ∧ a ≤ b ∧ (∀ z, IsLimitM z → ¬ (a < z ∧ z ≤ b)) ∧
    ∀ i : ℕ, AOf^[i + 1] (q - G) ≤ AOf^[i] b)

/-- Lemma 9.1: the upper point `q` in `DescentInv` cannot be a wall! -/
lemma descent_not_wall {r a q d G : ℚ}
    (hmin : ∀ u v : ℚ, M u → M v → |u - v| < 1 → (u + v + 1) / 2 < r → M ((u + v + 1) / 2))
    (hinv : DescentInv r a q d G) : ¬ M (q - 1) := by
  intro htM
  rcases hinv with ⟨hd, _, _, _, haM, hqL, hqr, h3d, hqa1, _, _, _, _, _, _, hmid, _⟩
  set t := q - 1; set Z := (q + a) / 2
  have hta : t ≤ a := by linarith
  have hat1 : a < t + 1 := by linarith
  have hleg : |t - a| < 1 := by rw [abs_lt]; constructor <;> linarith
  have hZ_eq : (t + a + 1) / 2 = Z := by simp [t, Z]; ring
  have hZM : M Z := hmin t a htM haM hleg (by rw [hZ_eq]; linarith) |> fun h => by rwa [hZ_eq] at h
  rcases hmid with hnotZ | ⟨haL, hnotZL, _, _⟩
  · exact hnotZ hZM
  · exfalso
    -- Approximate `a` strictly from below by `a - eps` ∈ M, giving a limit `Z`!
    rcases M_limit_or_isol hZM (by linarith [haM.nonneg]) with hZL | hZi
    · exact hnotZL hZL
    · have hgap : 0 < min (lam Z) (min (1 - (a - t)) (lam a)) :=
        lt_min (lam_pos Z) (lt_min (by linarith) (lam_pos a))
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hgap (by norm_num : (1/2 : ℚ) < 1)
      have hq_le : (1 : ℚ) / (2 : ℚ) ^ max k (nu a) ≤ lam a := by
        rw [lam]; exact one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) (le_max_right _ _))
      have hq_lt : (1 : ℚ) / (2 : ℚ) ^ max k (nu a) < min (lam Z) (min (1 - (a - t)) (lam a)) :=
        lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) (le_max_left _ _)))
          (by rw [← one_div_pow]; exact hk)
      have ha' := haL.2.2 _ IsPow2.inv_natPow hq_le
      have hq_pos : (0 : ℚ) < 1 / 2 ^ max k (nu a) := by positivity
      have hleg' : |t - (a - 1 / 2 ^ max k (nu a))| < 1 := by
        rw [abs_lt]; constructor <;> linarith [min_le_right (lam Z) (min (1 - (a - t)) (lam a)),
          min_le_left (1 - (a - t)) (lam a)]
      have hZ' := hmin t _ htM ha' hleg' (by linarith)
      have heq' : (t + (a - 1 / 2 ^ max k (nu a)) + 1) / 2 = Z - 1 / 2 ^ max k (nu a) / 2 := by simp [t, Z]; ring
      rw [heq'] at hZ'
      exact hZi.2.2 _ hZ' ⟨by linarith [min_le_left (lam Z) (min (1 - (a - t)) (lam a))], by linarith⟩

/-- Completion of the descent (Sections 9.2 & 9.3): `DescentInv` is impossible! -/
theorem descent_contradiction {r : ℚ}
    (hmin : ∀ u v : ℚ, M u → M v → |u - v| < 1 → (u + v + 1) / 2 < r → M ((u + v + 1) / 2))
    {a q d G : ℚ} (hinv : DescentInv r a q d G) : False := by
  have aux : ∀ (k : ℕ) {a q d G : ℚ}, d = (1 : ℚ) / (2 : ℚ) ^ k → DescentInv r a q d G → False := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro a q d G hdk hinv
      have hnot_wall := descent_not_wall hmin hinv
      rcases hinv with ⟨hd, hd_half, had, hqd, haM, hqL, hqr, h3d, hqa1, hG0, hGd, hqGM, hGdy,
        hsp1, hsp2, hmid, hpaths⟩
      have hsup := support_nonwall hd (by linarith) hqL hnot_wall hqd hG0 hGd hqGM
      set c := xOf q; set V := c + 1; set m := mGap c
      rcases hsup with ⟨W, hW_pow, hW_le, hlq, hqR, hMiff, hLiff, h2d_W, hl_2d, hψq_lim, hψq_2d,
        hl_lt_qG, hqG_lt_R, hψ_qG_M, _, h2G_le_lam, h2G_M, hlt_R_imp⟩
      set l := V + m - W; set R := l + W / 2
      set ψ := fun t => V - W + 2 * (t - l)
      have hs := sNext_spec (xOf_spec (cell_of_nonwall_limit hqL hnot_wall).1.le).1
      have hcM : M c := (xOf_spec (cell_of_nonwall_limit hqL hnot_wall).1.le).1
      by_cases hla : l ≤ a
      · -- Lemma 9.2 (Doubling step): all conditions pass to (ψ a, ψ q, 2d, 2G)!
        have hW_ge_8d : 8 * d ≤ W := by
          have : 3 * d ≤ W / 2 := by linarith [h3d, hla, hqR, show R = l + W / 2 from rfl]
          have h4d_lt_W : 4 * d < W := by linarith [hd.pos]
          have h4d_p : IsPow2 (4 * d) := by
            have := (hd.mul_two).mul_two; rwa [← mul_assoc, show (2:ℚ)*2=4 by norm_num] at this
          have := h4d_p.two_mul_le_of_lt hW_pow h4d_lt_W
          linarith
        have hψ_a : ψ a = 2 * a + (W - V - 2 * m) := by simp [ψ, l]; ring
        have hψ_q : ψ q = 2 * q + (W - V - 2 * m) := by simp [ψ, l]; ring
        have hκ_8d : OnGrid (8 * d) (W - V - 2 * m) := by
          have h8p : IsPow2 (8 * d) := by
            have := ((hd.mul_two).mul_two).mul_two
            rwa [← mul_assoc, ← mul_assoc, show (2:ℚ)*2*2=8 by norm_num] at this
          have h1 := OnGrid.of_le_pow h8p hW_pow hW_ge_8d (OnGrid.self W)
          have h2 : OnGrid (8 * d) V :=
            (OnGrid.of_le_pow h8p (isPow2_lam c) (by linarith [hs.2.2.2.2.1]) (onGrid_lam hcM.isDyadic)).add
              (OnGrid.one_of_le_one h8p (by linarith [hs.2.2.2.2.2.2.2.2]))
          have h3 := OnGrid.of_le_pow h8p (hs.2.2.2.2.2.2.1.mul_two) (by linarith) (OnGrid.self (2 * m))
          exact (h1.sub h2).sub h3
        have hκ_2d := OnGrid.of_le_pow (hd.mul_two) (by
          have := ((hd.mul_two).mul_two).mul_two
          rwa [← mul_assoc, ← mul_assoc, show (2:ℚ)*2*2=8 by norm_num] at this) (by linarith [hd.pos]) hκ_8d
        have hψa_2d : OnGrid (2 * d) (ψ a) := by rw [hψ_a]; exact had.mul_two.add hκ_2d
        have hψa_M : M (ψ a) := (hMiff a hla (by linarith)).mp haM
        have hψq_lt_r : ψ q < r := by
          have : ψ q ≤ q := by simp [ψ]; linarith [hqR, hW_le, show R = l + W / 2 from rfl, show l = V + m - W from rfl]
          linarith
        have h2qa_le_W : 2 * (q - a) ≤ W := by linarith [hla, hqR, show R = l + W / 2 from rfl]
        have hψqa_eq : ψ q - ψ a = 2 * (q - a) := by simp [ψ]; ring
        have hW_le_half : W ≤ 1 / 2 := le_trans hW_le hs.2.2.2.2.2.2.2.2
        have h2d_le_half : 2 * d ≤ 1 / 2 := by linarith
        -- Pull back helper for supports
        have hpull : ∀ t', OnGrid (2 * d) t' → ψ a < t' → t' < ψ q → M (t' - 2 * G) →
            let t := (t' - (W - V - 2 * m)) / 2
            OnGrid d t ∧ a < t ∧ t < q ∧ M (t - G) ∧ (OnGrid (4 * d) t' → OnGrid (2 * d) t) ∧
            ψ t = t' := by
          intro t' ht' h1 h2 hM'
          set t := (t' - (W - V - 2 * m)) / 2
          have hψt : ψ t = t' := by simp [ψ, l, t]; ring
          have ht_d : OnGrid d t := (ht'.sub hκ_2d).div_two
          have hta1 : a < t := by rw [hψ_a] at h1; simp [t]; linarith
          have htq2 : t < q := by rw [hψ_q] at h2; simp [t]; linarith
          have hta_d : a + d ≤ t := OnGrid.add_lt_le hd.pos had ht_d hta1
          have htG_M : M (t - G) := by
            refine (hMiff (t - G) (by linarith) (by linarith)).mpr ?_
            have : ψ (t - G) = t' - 2 * G := by simp [ψ, l, t]; ring
            rwa [this]
          refine ⟨ht_d, hta1, htq2, htG_M, fun ht4' => ?_, hψt⟩
          have h4p : IsPow2 (4 * d) := by
            have h := (hd.mul_two).mul_two; rwa [← mul_assoc, show (2:ℚ)*2=4 by norm_num] at h
          have h8p : IsPow2 (8 * d) := by
            have h := ((hd.mul_two).mul_two).mul_two
            rwa [← mul_assoc, ← mul_assoc, show (2:ℚ)*2*2=8 by norm_num] at h
          have hκ_4d := OnGrid.of_le_pow h4p h8p (by linarith [hd.pos]) hκ_8d
          have hsub := ht4'.sub hκ_4d
          rw [show 4 * d = 2 * (2 * d) by ring] at hsub
          exact hsub.div_two
        -- Build new DescentInv!
        have hc_pos : 0 < c := by
          by_contra hc0; push Not at hc0
          have hc_eq0 : c = 0 := le_antisymm hc0 hcM.nonneg
          have hψq_le1 : ψ q ≤ 1 := by simp [ψ, V, hc_eq0]; linarith [hqR, show R = l + W / 2 from rfl]
          have hψq_1 : ψ q = 1 := by
            by_contra hne
            have hlt1 : ψ q < 1 := lt_of_le_of_ne hψq_le1 hne
            have hcell_0 := cell_of_nonwall_limit hψq_lim (by
              intro h
              have : ψ q - 1 < 0 := by linarith
              linarith [h.nonneg])
            linarith [hcell_0.1]
          rcases hmid with hnotZ | ⟨_, _, _, hnotpow⟩
          · -- Case (i): Z' = (1 + ψ a)/2 = 0 ~ ψ a ∈ M, contradicting hnotZ!
            have hZ_eq : (ψ q + ψ a) / 2 = ψ ((q + a) / 2) := by simp [ψ]; ring
            have hψa_lt1 : ψ a < 1 := by linarith
            have hleg : |(0 : ℚ) - ψ a| < 1 := by rw [abs_lt]; constructor <;> linarith [hψa_M.nonneg]
            have hZ'M : M ((ψ q + ψ a) / 2) := by
              have heq : (0 + ψ a + 1) / 2 = (ψ q + ψ a) / 2 := by rw [hψq_1]; ring
              rw [← heq]; exact hmin 0 (ψ a) M_zero hψa_M hleg (by rw [heq]; linarith)
            exact hnotZ ((hMiff _ (by linarith) (by linarith)).mpr (by rwa [← hZ_eq]))
          · -- Case (ii): 2*G accepted at c = 0 implies 2*G is a power of 2, contradicting hnotpow!
            rw [hc_eq0] at h2G_M
            rcases (M_below_one_iff (by linarith : 0 + 1 - 2 * G < 1)).mp h2G_M with h0 | ⟨k, _, hk⟩
            · have hG2 : G = 1 / 2 := by linarith
              exact hnotpow (by rw [hG2]; exact IsPow2.inv_two)
            · have h2G_eq : 2 * G = (1 : ℚ) / (2 : ℚ) ^ k := by linarith
              have hG_eq : G = (1 : ℚ) / (2 : ℚ) ^ (k + 1) := by
                rw [pow_succ]; field_simp at h2G_eq ⊢; linarith
              exact hnotpow (hG_eq ▸ IsPow2.inv_natPow)
        have hnew_mid :
            let Z' := (ψ q + ψ a) / 2
            ((¬ M Z') ∨ (IsLimitM (ψ a) ∧ ¬ IsLimitM Z' ∧ ¬ M (Z' - (2 * d) / 2) ∧ ¬ IsPow2 (2 * G))) := by
          have hZ_eq : (ψ q + ψ a) / 2 = ψ ((q + a) / 2) := by simp [ψ]; ring
          have hZ_lo : l < (q + a) / 2 := by linarith
          have hZ_hi : (q + a) / 2 < R := by linarith
          rcases hmid with hnotZ | ⟨haL, hnotZL, hnotZ2, hnotpow⟩
          · left; rw [hZ_eq]; exact fun h => hnotZ ((hMiff _ hZ_lo.le hZ_hi.le).mpr h)
          · right
            refine ⟨?_, ?_, ?_, ?_⟩
            · rcases eq_or_lt_of_le hla with rfl | hlt
              · have : ψ l = V - W := by simp [ψ]
                rw [this]; exact left_endpoint_limit hcM hc_pos hW_pow hW_le
              · exact (hLiff a hlt (by linarith)).mp haL
            · rw [hZ_eq]; exact fun h => hnotZL ((hLiff _ hZ_lo hZ_hi.le).mpr h)
            · have : (ψ q + ψ a) / 2 - (2 * d) / 2 = ψ ((q + a) / 2 - d / 2) := by simp [ψ]; ring
              rw [this]; exact fun h => hnotZ2 ((hMiff _ (by linarith) (by linarith)).mpr h)
            · intro hpow; exact hnotpow (by have := hpow.div_two; simpa [show 2 * G / 2 = G by ring] using this)
        have hnew_inv : DescentInv r (ψ a) (ψ q) (2 * d) (2 * G) := by
          refine ⟨hd.mul_two, h2d_le_half, hψa_2d, hψq_2d, hψa_M, hψq_lim, hψq_lt_r,
            by linarith, by linarith, by linarith, by linarith, hψ_qG_M, hGdy.mul_two, ?_, ?_, hnew_mid, ?_⟩
          · intro t' ht' h1 h2 hM'
            rcases hpull t' ht' h1 h2 hM' with ⟨ht_d, hta, htq, htGM, h4, hψt⟩
            have hsp := hsp1 _ ht_d hta htq htGM
            refine ⟨?_, ?_⟩
            · intro hg4; apply hsp.1
              have hdiff_eq : ψ q - t' = 2 * (q - (t' - (W - V - 2 * m)) / 2) := by simp [ψ, l]; ring
              rw [hdiff_eq] at hg4
              have hdiv := hg4.div_two
              have heq_div : 2 * (q - (t' - (W - V - 2 * m)) / 2) / 2 = q - (t' - (W - V - 2 * m)) / 2 := by ring
              rwa [heq_div] at hdiv
            · intro hg4
              have hg4' : OnGrid (4 * d) t' := by rwa [← mul_assoc, show (2:ℚ)*2=4 by norm_num] at hg4
              have hsp2 := hsp.2 (h4 hg4')
              rw [hψ_a, ← hψt]; simp only [ψ, l]; linarith
          · intro t1' t2' h1d h1a h1q h1M h2d h2a h2q h2M hne
            rcases hpull t1' h1d h1a h1q h1M with ⟨t1d, t1a, t1q, t1M, _, hψ1⟩
            rcases hpull t2' h2d h2a h2q h2M with ⟨t2d, t2a, t2q, t2M, _, hψ2⟩
            have hne' : (t1' - (W - V - 2 * m)) / 2 ≠ (t2' - (W - V - 2 * m)) / 2 :=
              fun h => hne (by rw [← hψ1, ← hψ2, h])
            have hsep := hsp2 _ _ t1d t1a t1q t1M t2d t2a t2q t2M hne'
            have hdiff : t1' - t2' = 2 * ((t1' - (W - V - 2 * m)) / 2 - (t2' - (W - V - 2 * m)) / 2) := by ring
            rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0:ℚ) < 2)]; linarith
          · intro hψa_i
            have ha_i : IsIsolM a := by
              rcases eq_or_lt_of_le hla with rfl | hlt
              · exfalso; exact hψa_i.not_limit (by
                  have : ψ l = V - W := by simp [ψ]
                  rw [this]; exact left_endpoint_limit hcM hc_pos hW_pow hW_le)
              · exact (M_limit_or_isol haM (by linarith [hcM.nonneg, hs.2.2.2.2.2.2.2.2, hW_le])).resolve_left
                  (fun h => hψa_i.not_limit ((hLiff a hlt (by linarith)).mp h))
            rcases hpaths ha_i with ⟨b, hbM, hab, hblim, hble⟩
            have hb_lt_R : b < R := by
              by_contra hge; push Not at hge
              exact hblim R (by
                have hReq : R = c + 1 + m - W / 2 := by simp [R, l, V]; ring
                rw [hReq]; exact block_left_limit hcM (hW_pow.div_two) (by linarith [hW_pow.pos])) ⟨by linarith, hge⟩
            refine ⟨ψ b, (hMiff b (by linarith) hb_lt_R.le).mp hbM, by simp [ψ]; linarith, ?_, ?_⟩
            · intro z' hz' ⟨hz1, hz2⟩
              set z := (z' - (W - V - 2 * m)) / 2
              have hψz : ψ z = z' := by simp [ψ, l, z]; ring
              have hzl : IsLimitM z := (hLiff z (by simp [ψ] at hz1; simp [z]; linarith)
                (by simp [ψ] at hz2; simp [z]; linarith)).mpr (by rwa [hψz])
              exact hblim z hzl ⟨by simp [ψ] at hz1; simp [z]; linarith, by simp [ψ] at hz2; simp [z]; linarith⟩
            · intro i
              have hb_A : ψ b = AOf b := by
                have hb_ge1 : 1 ≤ b := by linarith [hcM.nonneg, hs.2.2.2.2.2.2.2.2, hW_le]
                have hxb : xOf b = c := by
                  have hxb_s := xOf_spec hb_ge1
                  have hV_le_b : V ≤ b := by linarith [hcM.nonneg, hs.2.2.2.2.2.2.2.2, hW_le]
                  apply le_antisymm
                  · by_contra hgt; push Not at hgt
                    exact (sNext_spec hcM).2.2.2.1 (xOf b) hxb_s.1 ⟨hgt, by simp only [sNext]; linarith [hxb_s.2.1, hb_lt_R, show R = l + W / 2 from rfl, show l = V + m - W from rfl, hW_pow.pos]⟩
                  · exact hxb_s.2.2.2 c hcM (by linarith)
                have hwb : wOf b = W := by
                  have hbw := block_spec hb_ge1
                  rw [hxb] at hbw
                  rcases hbw.2.2.2.1.le_or_le hW_pow with h1 | h2
                  · exact hbw.2.2.2.1.eq_of_lt_two_mul hW_pow h1 (by linarith [hbw.2.2.2.2.2.1, hb_lt_R, show R = l + W / 2 from rfl, show l = V + m - W from rfl])
                  · exfalso; linarith [hbw.2.2.2.2.2.2.1, hab, hla, show l = V + m - W from rfl]
                rw [(block_spec hb_ge1).2.2.2.2.2.2.2.2.1, (block_spec hb_ge1).2.2.2.2.2.2.2.1, hxb, hwb]
                simp [ψ, l, V]; ring
              have hqG_A : ψ q - 2 * G = AOf (q - G) := by
                have hqG_ge1 : 1 ≤ q - G := by linarith [hcM.nonneg, hs.2.2.2.2.2.2.2.2, hW_le]
                have hxq : xOf (q - G) = c := by
                  have hxs := xOf_spec hqG_ge1
                  apply le_antisymm
                  · by_contra hgt; push Not at hgt
                    exact hs.2.2.2.1 _ hxs.1 ⟨hgt, by simp only [sNext]; linarith [hxs.2.1, hqG_lt_R, show R = l + W / 2 from rfl, show l = V + m - W from rfl, hW_pow.pos]⟩
                  · exact hxs.2.2.2 c hcM (by linarith [hcM.nonneg, hs.2.2.2.2.2.2.2.2, hW_le])
                have hwq : wOf (q - G) = W := by
                  have hbw := block_spec hqG_ge1
                  rw [hxq] at hbw
                  rcases hbw.2.2.2.1.le_or_le hW_pow with h1 | h2
                  · exact hbw.2.2.2.1.eq_of_lt_two_mul hW_pow h1 (by linarith [hbw.2.2.2.2.2.1, hqG_lt_R, show R = l + W / 2 from rfl, show l = V + m - W from rfl])
                  · exfalso; linarith [hbw.2.2.2.2.2.2.1, hl_lt_qG, show l = V + m - W from rfl]
                rw [(block_spec hqG_ge1).2.2.2.2.2.2.2.2.1, (block_spec hqG_ge1).2.2.2.2.2.2.2.1, hxq, hwq]
                simp [ψ, l, V]; ring
              rw [hb_A, hqG_A, ← Function.iterate_succ_apply AOf i b, ← Function.iterate_succ_apply AOf (i + 1) (q - G)]
              exact hble (i + 1)
        have hk_pos : 1 ≤ k := by
          by_contra h0; push Not at h0; have : k = 0 := by omega
          subst this; simp at hdk; linarith
        have h2d_eq : 2 * d = (1 : ℚ) / (2 : ℚ) ^ (k - 1) := by
          rw [hdk]; (conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]); field_simp
        exact ih (k - 1) (by omega) h2d_eq hnew_inv
      · -- Lemma 9.3 (Last cell): a < l!
        push Not at hla
        have hlM : M (l - G) := left_endpoint_mem hcM hW_pow hW_le hG0.le (by linarith) h2G_M
        have hl_d : OnGrid d l := OnGrid.of_le_pow hd (hd.mul_two) (by linarith [hd.pos]) hl_2d
        have hla_3d : a + 3 * d ≤ l := (hsp1 l hl_d hla hlq hlM).2 hl_2d
        have hq_eq_R : q = R := by
          by_contra hne
          have hlt : q < R := lt_of_le_of_ne hqR hne
          have ⟨h4d, h2d2G⟩ := hlt_R_imp hlt
          have hld_M : M (l - d - G) := by
            have := left_endpoint_mem hcM hW_pow hW_le (H := d + G) (by linarith) (by linarith)
              (by convert h2d2G using 1; ring)
            convert this using 1; ring
          have hld_d : OnGrid d (l - d) := hl_d.sub (OnGrid.self d)
          have hsep := hsp2 l (l - d) hl_d hla hlq hlM hld_d (by linarith) (by linarith) hld_M (by linarith [hd.pos])
          rw [show l - (l - d) = d by ring, abs_of_pos hd.pos] at hsep; linarith
        have hW_eq_2d : W = 2 * d := by
          have hno2d := (hsp1 l hl_d hla hlq hlM).1
          rw [hq_eq_R, show R - l = W / 2 by simp [R]] at hno2d
          apply le_antisymm _ h2d_W
          by_contra hgt; push Not at hgt
          have h4d : 4 * d ≤ W := by
            have := (hd.mul_two).two_mul_le_of_lt hW_pow hgt; linarith
          exact hno2d (OnGrid.of_le_pow (hd.mul_two) (hW_pow.div_two) (by linarith) (OnGrid.self _))
        have hm_eq_W : m = W := by
          by_contra hne
          have hW_lt_m : W < m := lt_of_le_of_ne hW_le (Ne.symm hne)
          have h2W_m : 2 * W ≤ m := hW_pow.two_mul_le_of_lt hs.2.2.2.2.2.2.1 hW_lt_m
          have hl2d_M : M (l - 2 * d - G) := by
            have := left_endpoint_mem hcM (hW_pow.mul_two) h2W_m (H := G) hG0.le (by linarith) h2G_M
            convert this using 1; simp [l, hW_eq_2d]; ring
          have hl2d_d : OnGrid d (l - 2 * d) := hl_d.sub (OnGrid.of_le_pow hd (hd.mul_two) (by linarith [hd.pos]) (OnGrid.self _))
          have hsep := hsp2 l (l - 2 * d) hl_d hla hlq hlM hl2d_d (by linarith) (by linarith) hl2d_M (by linarith [hd.pos])
          rw [show l - (l - 2 * d) = 2 * d by ring, abs_of_pos (by linarith [hd.pos])] at hsep; linarith
        have hl_eq_V : l = V := by simp [l, hm_eq_W]
        have hq_eq_Vd : q = V + d := by simp [hq_eq_R, R, hl_eq_V, hW_eq_2d]
        have ha_lo : c + d ≤ a := by linarith
        have ha_hi : a ≤ V - 3 * d := by linarith
        have hc_pos : 0 < c := by
          by_contra hc0; push Not at hc0
          have hc_eq0 : c = 0 := le_antisymm hc0 hcM.nonneg
          have hm0 : m = 1 / 2 := by
            have hm0_s := sNext_unique (a := (1 / 2 : ℚ)) hcM
              ((M_below_one_iff (by norm_num)).mpr (Or.inr ⟨1, le_rfl, by norm_num⟩))
              (by rw [hc_eq0]; norm_num)
              (fun z hz ⟨h1, h2⟩ => by
                rw [hc_eq0] at h1
                rcases (M_below_one_iff (by linarith)).mp hz with rfl | ⟨k, hk1, hkeq⟩
                · linarith
                · rw [hkeq] at h2
                  have : (1 : ℚ) / (2 : ℚ) ^ k ≤ 1 / 2 :=
                    one_div_le_one_div_of_le (by norm_num) (by simpa using pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) hk1)
                  linarith)
            dsimp only [m]; rw [← hm0_s.2, hc_eq0]; norm_num
          have hd_eq : d = 1 / 4 := by linarith
          have ha_eq : a = 1 / 4 := by linarith
          rcases (M_below_one_iff (by rw [ha_eq]; norm_num)).mp haM with h0 | ⟨k, hk1, hkeq⟩
          · rw [ha_eq] at h0; norm_num at h0
          · rw [ha_eq] at hkeq
            have : (1 : ℚ) / (2 : ℚ) ^ k ≤ 1 / 2 :=
              one_div_le_one_div_of_le (by norm_num) (by simpa using pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) hk1)
            linarith
        -- Final contradiction in both midpoint cases!
        rcases hmid with hnotZ | ⟨_, _, hnotZd, _⟩
        · rcases M_limit_or_isol haM (by linarith [hc_pos, hd.pos]) with haL | haI
          · -- a is a limit: s(c) ~ (a - d) = Z ∈ M!
            have had_M : M (a - d) := haL.2.2 d hd (lam_le_of_onGrid hd (by linarith) haM.isDyadic had)
            have hsc_M : M (c + 2 * d) := by
              have : c + 2 * d = sNext c := by simp [sNext, m, hm_eq_W, hW_eq_2d]
              rw [this]; exact hs.1.1
            have hleg : |(c + 2 * d) - (a - d)| < 1 := by rw [abs_lt]; constructor <;> linarith
            have hZ_eq : ((c + 2 * d) + (a - d) + 1) / 2 = (q + a) / 2 := by rw [hq_eq_Vd]; simp [V]; ring
            exact hnotZ (by rw [← hZ_eq]; exact hmin _ _ hsc_M had_M hleg (by rw [hZ_eq]; linarith))
          · -- a is isolated: b < V - 2d < V - 2G = A(q - G), contradicting hpaths at i = 0!
            rcases hpaths haI with ⟨b, _, hab, hblim, hble⟩
            have hV2d_lim : IsLimitM (V - 2 * d) := by
              have := left_endpoint_limit hcM hc_pos (hd.mul_two) (by linarith)
              simpa [V] using this
            have hb_lt : b < V - 2 * d := by
              by_contra hge; push Not at hge; exact hblim _ hV2d_lim ⟨by linarith, hge⟩
            have hAqG : AOf (q - G) = V - 2 * G := by
              have hge1 : 1 ≤ q - G := by linarith
              have hx_eq : xOf (q - G) = c := by
                have hxs := xOf_spec hge1
                apply le_antisymm
                · by_contra hgt; push Not at hgt; exact hs.2.2.2.1 _ hxs.1 ⟨hgt, by linarith [hxs.2.1]⟩
                · exact hxs.2.2.2 c hcM (by linarith)
              have hw_eq : wOf (q - G) = 2 * d := by
                have hbw := block_spec hge1; rw [hx_eq] at hbw
                have h1 : wOf (q - G) ≤ 2 * d := by linarith [hbw.2.2.2.2.1, hm_eq_W, hW_eq_2d]
                exact hbw.2.2.2.1.eq_of_lt_two_mul (hd.mul_two) h1
                  (by linarith [hbw.2.2.2.2.2.1, hm_eq_W, hW_eq_2d, hq_eq_Vd])
              rw [(block_spec hge1).2.2.2.2.2.2.2.2.1, (block_spec hge1).2.2.2.2.2.2.2.1, hx_eq, hw_eq]
              simp [V]; linarith
            have h0 := hble 0
            change AOf (q - G) ≤ b at h0
            rw [hAqG] at h0
            linarith
        · -- Case (ii): c ~ a = Z - d/2 ∈ M!
          have hleg : |c - a| < 1 := by rw [abs_lt]; constructor <;> linarith
          have heq : (c + a + 1) / 2 = (q + a) / 2 - d / 2 := by rw [hq_eq_Vd]; simp [V]; ring
          exact hnotZd (by rw [← heq]; exact hmin c a hcM haM hleg (by rw [heq]; linarith))
  rcases hinv.1.le_one_iff.mp (by linarith [hinv.2.1]) with ⟨k, hk⟩
  exact aux k hk hinv

-- Section 5d: Projection (Lemma 8.3), Transfer (Lemma 8.4), Spacing (Corollary 8.5),
-- and final assembly of `M_closed_fuse` (Theorem 6.1) calling `descent_contradiction`!

/-- Helper: upward rounding of any `t ≥ 0` to a multiple of power `p > 0`. -/
lemma exists_ceil_grid {t p : ℚ} (hp : 0 < p) :
    ∃ H : ℚ, OnGrid p H ∧ t ≤ H ∧ H < t + p := by
  set n : ℤ := ⌈t / p⌉
  refine ⟨(n : ℚ) * p, ⟨n, rfl⟩, ?_, ?_⟩
  · have := Int.le_ceil (t / p); exact (div_le_iff₀ hp).mp this
  · have := Int.ceil_lt_add_one (t / p)
    have : (n : ℚ) * p < (t / p + 1) * p := mul_lt_mul_of_pos_right this hp
    have : (t / p + 1) * p = t + p := by field_simp
    linarith

/-- Helper: `f` is accepted at `x` if `H` is the upward rounding of `t ∈ M` to `wℤ`, `H - 1 ≤ x`,
    and `G = H - t < w`. (First paragraph of Lemma 8.3!) -/
lemma round_deficit_accepted {t H w x : ℚ} (ht : M t) (hw : IsPow2 w) (hw1 : w ≤ 1)
    (hHg : OnGrid w H) (htH : t ≤ H) (hHt : H < t + w) (hHx : H - 1 ≤ x)
    (hxM : M x) (hwx : w ≤ lam x) : M (x + 1 - (H - t)) := by
  set G := H - t
  rcases eq_or_lt_of_le (sub_nonneg.mpr htH) with h0 | hGpos
  · have : G = 0 := h0.symm; rw [this, sub_zero]; exact M_add_one hxM
  · have hH_lim : IsLimitM H := (M_round_up ht hw hw1 hHg htH hHt).2 (by linarith)
    have hG_dy : IsDyadic G := hH_lim.1.isDyadic.sub ht.isDyadic htH
    have hG_adm : Admissible x G := ⟨hxM, hG_dy, by linarith⟩
    by_cases hwall : M (H - 1)
    · -- Wall: G accepted at H - 1 ≤ x!
      have hlam_H : w ≤ lam (H - 1) := by
        rw [lam_sub_one hH_lim.1.isDyadic (by linarith [hwall.nonneg])]
        exact lam_le_of_onGrid hw hw1 hH_lim.1.isDyadic hHg
      have hacc : M ((H - 1) + 1 - G) := by simpa [G] using ht
      exact nested_rows ⟨hwall, hG_dy, by linarith⟩ hG_adm hHx (DyadDom.refl G) hacc
    · -- Non-wall: 2*G accepted at c = xOf H < H - 1 ≤ x!
      have hsup := support_nonwall hw hw1 hH_lim hwall hHg hGpos (by linarith) (by simpa [G] using ht)
      set c := xOf H
      have hc_lt : c ≤ x := by
        have hH_gt1 := (cell_of_nonwall_limit hH_lim hwall).1
        have := (xOf_spec hH_gt1.le).2.1
        linarith
      rcases hsup with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h2G_lam, h2G_M, _⟩
      have hdom : DyadDom G (2 * G) := by
        simpa [show 2 * G / 2 = G by ring] using DyadDom.div_two_self hG_dy.mul_two
      exact nested_rows ⟨(xOf_spec (cell_of_nonwall_limit hH_lim hwall).1.le).1, hG_dy.mul_two, h2G_lam⟩
        hG_adm hc_lt hdom h2G_M

/-- Lemma 8.4 (Transfer): extracted as a standalone lemma with plain variables for fast elaboration. -/
private lemma transfer_lemma {r u v x w f Q y B J ξ : ℚ}
    (hmin : ∀ a b : ℚ, M a → M b → |a - b| < 1 → (a + b + 1) / 2 < r → M ((a + b + 1) / 2))
    (hxM : M x) (hvM : M v)
    (hw_pow : IsPow2 w) (hw_le_m : w ≤ mGap x)
    (hr_lo : x + 1 + mGap x - w ≤ r)
    (hf_pos : 0 < f) (hf_lt_w : f < w) (hf_dy : IsDyadic f) (hUf_not : ¬ M (x + 1 - f))
    (hsum_uv : u + v = 2 * x + 1 + 2 * mGap x - w - f)
    (hQg : OnGrid w Q) (hyg : OnGrid w y)
    (hB_def : B = Q - u) (hJ_def : J = y + 1 - v)
    (hB0 : 0 ≤ B) (hBw : B < w) (hJ0 : 0 ≤ J) (hJw : J < w)
    (hQy_le1 : Q - y ≤ 1)
    (hξg : OnGrid w ξ) (hξ1 : y < ξ) (hξ2 : ξ < Q) (hξM : M (ξ - B)) :
    let ρ := Q - ξ
    let T := x + mGap x - (w + ρ) / 2
    M T ∧ T ≤ x ∧ (∀ t, IsLimitM t → ¬ (T < t ∧ t ≤ x)) ∧
    OnGrid (2 * w) T ∧ ¬ OnGrid (2 * w) ρ ∧
    (B + J = f → ξ + y = 2 * T) ∧ (B + J = f + w → ξ + y = 2 * T + w) := by
  have hsx := sNext_spec hxM
  have h2m_le_lamx : 2 * mGap x ≤ lam x := hsx.2.2.2.2.1
  have hw_le_half : w ≤ 1 / 2 := le_trans hw_le_m hsx.2.2.2.2.2.2.2.2
  set ρ := Q - ξ with hρ_def
  set T := x + mGap x - (w + ρ) / 2 with hT_def
  have hξ_lo : y + w ≤ ξ := OnGrid.add_lt_le hw_pow.pos hyg hξg hξ1
  have hξ_hi : ξ + w ≤ Q := OnGrid.add_lt_le hw_pow.pos hξg hQg hξ2
  have hleg : |(ξ - B) - v| < 1 := by
    rw [abs_lt]; constructor <;> linarith [hJ_def]
  have hfuse_eq : ((ξ - B) + v + 1) / 2 = T + 1 - f / 2 := by
    linarith [hT_def, hρ_def, hB_def, hsum_uv]
  have hTM_f2 : M (T + 1 - f / 2) := by
    have hlt_r : ((ξ - B) + v + 1) / 2 < r := by
      rw [hfuse_eq]; linarith [hT_def, hρ_def, hξ_hi, hr_lo, hf_pos]
    have hM := hmin (ξ - B) v hξM hvM hleg hlt_r
    rwa [hfuse_eq] at hM
  have hT_g : OnGrid (w / 2) T := by
    have h1 := OnGrid.of_le_pow (hw_pow.div_two) (isPow2_lam x) (by linarith) (onGrid_lam hxM.isDyadic)
    have h2 := OnGrid.of_le_pow (hw_pow.div_two) hsx.2.2.2.2.2.2.1 (by linarith) (OnGrid.self (mGap x))
    have h3 : OnGrid (w / 2) ((w + ρ) / 2) := by
      have hwρ : OnGrid (2 * (w / 2)) (w + ρ) := by
        have h := (OnGrid.self w).add (hQg.sub hξg)
        change OnGrid w (w + ρ) at h
        convert h using 1; ring
      exact hwρ.div_two
    exact (h1.add h2).sub h3
  have hP_g : OnGrid (w / 2) (T + 1) :=
    hT_g.add (OnGrid.one_of_le_one (hw_pow.div_two) (by linarith))
  have hP_lim : IsLimitM (T + 1) :=
    (M_round_up hTM_f2 (hw_pow.div_two) (by linarith) hP_g (by linarith) (by linarith)).2 (by linarith)
  have hT_lt_sx : T < sNext x := by simp only [sNext]; linarith [hT_def, hρ_def, hξ_hi, hw_pow.pos]
  have hT_wall : M T := by
    by_contra hnot
    have hnot' : ¬ M (T + 1 - 1) := by simpa using hnot
    have hsup := support_nonwall (hw_pow.div_two) (by linarith) hP_lim hnot' hP_g
      (by linarith) (by linarith) hTM_f2
    rcases hsup with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hflam, hfM, _⟩
    have hcell := cell_of_nonwall_limit hP_lim hnot'
    have hc_le_x : xOf (T + 1) ≤ x := by
      have hc_lt_T : xOf (T + 1) < T := by linarith [hcell.2.2.1]
      by_contra hgt; push Not at hgt
      exact hsx.2.2.2.1 _ hcell.2.1 ⟨hgt, lt_trans hc_lt_T hT_lt_sx⟩
    have h2f : 2 * (f / 2) = f := by ring
    rw [h2f] at hflam hfM
    exact hUf_not (nested_rows ⟨hcell.2.1, hf_dy, hflam⟩ ⟨hxM, hf_dy, by linarith⟩
      hc_le_x (DyadDom.refl f) hfM)
  have hT_le_x : T ≤ x := by
    by_contra hgt; push Not at hgt
    exact hsx.2.2.2.1 T hT_wall ⟨hgt, hT_lt_sx⟩
  have hno_lim : ∀ t, IsLimitM t → ¬ (T < t ∧ t ≤ x) := by
    intro t htl ⟨ht1, ht2⟩
    rcases exists_ceil_grid (t := t) hw_pow.pos with ⟨ζ, hζg, htζ, hζt⟩
    have hζ_lim : IsLimitM ζ := by
      rcases eq_or_lt_of_le htζ with rfl | hlt
      · exact htl
      · exact (M_round_up htl.1 hw_pow (by linarith) hζg htζ hζt).2 hlt
    have hx_g : OnGrid w x := OnGrid.of_le_pow hw_pow (isPow2_lam x) (by linarith) (onGrid_lam hxM.isDyadic)
    have hζ_le_x : ζ ≤ x := by
      by_contra hgt; push Not at hgt
      have := OnGrid.add_lt_le hw_pow.pos hx_g hζg hgt; linarith
    rcases bits_head_is_lead hf_dy hf_pos with ⟨ed1, rest, hbre, hf_eq, hd1_le, hd1_lt⟩
    set d1 : ℚ := (2 : ℚ) ^ ed1; set S := bitsVal rest
    have hd1_pow : IsPow2 d1 := ⟨ed1, rfl⟩
    have hd1_le_w2 : d1 ≤ w / 2 := by
      have hlt_w : d1 < w := by linarith
      have := hd1_pow.two_mul_le_of_lt hw_pow hlt_w; linarith
    have hS_dy : IsDyadic S := bits_isDyadic_of_list rest
    have hζ_lam : w ≤ lam ζ := lam_le_of_onGrid hw_pow (by linarith) hζ_lim.1.isDyadic hζg
    have hζd1_M : M (ζ - d1) := hζ_lim.2.2 d1 hd1_pow (by linarith)
    have hζd1_ge_T : T ≤ ζ - d1 := by
      have hζ_w2 := OnGrid.of_le_pow (hw_pow.div_two) hw_pow (by linarith [hw_pow.pos]) hζg
      have := OnGrid.add_lt_le (hw_pow.div_two).pos hT_g hζ_w2 (by linarith)
      linarith
    have hdom_S : DyadDom S (f / 2) := by
      have h1 : DyadDom (2 * S) f := by
        simpa [show f - (2 : ℚ) ^ ed1 = S by linarith] using DyadDom.two_rem_self hf_dy hbre
      unfold DyadDom at h1 ⊢
      rw [bits_two_mul hS_dy] at h1
      rw [bits_div_two hf_dy]
      have aux_sh : ∀ {l1 l2 : List ℤ}, Dom (l1.map (· + 1)) l2 → Dom l1 (l2.map (· + (-1))) := by
        intro l1 l2; induction l1 generalizing l2 with
        | nil => intro _; exact Dom.nil _
        | cons a as iha =>
          intro hd'; cases l2 with
          | nil => cases hd'
          | cons b bs =>
            cases hd' with
            | cons hab htl => exact Dom.cons (by dsimp only at hab ⊢; omega) (iha htl)
      exact aux_sh h1
    have hS_adm : Admissible (ζ - d1) S := by
      have hζd1_g : OnGrid d1 (ζ - d1) :=
        (OnGrid.of_le_pow hd1_pow hw_pow (by linarith) hζg).sub (OnGrid.self d1)
      exact ⟨hζd1_M, hS_dy, le_trans (by linarith [bitsVal_tail_lt_head (by rw [← hbre]; exact bits_strictDesc f)] : S ≤ d1)
        (lam_le_of_onGrid hd1_pow (by linarith) hζd1_M.isDyadic hζd1_g)⟩
    have hSM : M ((ζ - d1) + 1 - S) :=
      nested_rows ⟨hT_wall, hf_dy.div_two, by
        linarith [lam_le_of_onGrid (hw_pow.div_two) (by linarith) hT_wall.isDyadic hT_g]⟩
        hS_adm hζd1_ge_T hdom_S hTM_f2
    have hζf : M (ζ + 1 - f) := by convert hSM using 1; linarith
    exact hUf_not (nested_rows ⟨hζ_lim.1, hf_dy, by linarith⟩ ⟨hxM, hf_dy, by linarith⟩ hζ_le_x (DyadDom.refl f) hζf)
  -- Deduce T ∈ (2*w)ℤ and ρ/w odd!
  have hT_2w : OnGrid (2 * w) T := by
    rcases eq_or_lt_of_le hT_le_x with heq | hlt
    · rw [heq]; exact OnGrid.of_le_pow (hw_pow.mul_two) (isPow2_lam x) (by linarith) (onGrid_lam hxM.isDyadic)
    · have hx_lt : x < T + 2 * mGap T := by
        by_contra hge; push Not at hge
        exact hno_lim (T + 2 * mGap T) (M_add_two_mGap_isLimit hT_wall)
          ⟨by linarith [(sNext_spec hT_wall).2.2.2.2.2.2.2.1], hge⟩
      rcases M_between_two_mGap_clean hT_wall hxM hlt hx_lt with ⟨k, hkeq⟩
      have hmT_eq : mGap x = mGap T / (2 : ℚ) ^ (k + 1) := by
        have := (M_succ_iter hT_wall k).2.1; rwa [← hkeq] at this
      have h2m_2mT : 2 * mGap x ≤ 2 * mGap T := by
        rw [hmT_eq]
        have : (1 : ℚ) ≤ (2 : ℚ) ^ (k + 1) := one_le_pow₀ (by norm_num : (1:ℚ) ≤ 2)
        have hpos := (sNext_spec hT_wall).2.2.2.2.2.2.2.1
        linarith [div_le_self hpos.le this]
      exact OnGrid.of_le_pow (hw_pow.mul_two) (isPow2_lam T)
        (le_trans (by linarith : 2 * w ≤ 2 * mGap x) (le_trans h2m_2mT (sNext_spec hT_wall).2.2.2.2.1))
        (onGrid_lam hT_wall.isDyadic)
  have hρ_odd : ¬ OnGrid (2 * w) ρ := by
    intro hρ2
    have hρ_eq : ρ = 2 * (x - T) + 2 * mGap x - w := by linarith [hT_def]
    have h2xT : OnGrid (2 * w) (2 * (x - T)) := by
      have hx2 := OnGrid.of_le_pow (hw_pow.mul_two) (isPow2_lam x) (by linarith) (onGrid_lam hxM.isDyadic)
      exact OnGrid.of_le_pow (hw_pow.mul_two) ((hw_pow.mul_two).mul_two) (by linarith [hw_pow.pos]) (hx2.sub hT_2w).mul_two
    have h2m2 := OnGrid.of_le_pow (hw_pow.mul_two) ((hsx.2.2.2.2.2.2.1).mul_two) (by linarith) (OnGrid.self (2 * mGap x))
    have hw2 : OnGrid (2 * w) w := by
      have h := (h2xT.add h2m2).sub hρ2
      have heq : 2 * (x - T) + 2 * mGap x - ρ = w := by linarith [hρ_eq]
      rwa [heq] at h
    rcases hw2 with ⟨k, hk⟩
    have : 2 * k = 1 := by exact_mod_cast (by field_simp [hw_pow.ne_zero] at hk; linarith : (2 * k : ℚ) = 1)
    omega
  refine ⟨hT_wall, hT_le_x, hno_lim, hT_2w, hρ_odd, ?_, ?_⟩
  · intro h0; linarith [hB_def, hJ_def, hT_def, hρ_def, hsum_uv]
  · intro h1; linarith [hB_def, hJ_def, hT_def, hρ_def, hsum_uv]

set_option maxHeartbeats 400000 in
/-- Lemma 8.3 (Projection) + Lemma 8.4 (Transfer) + Corollary 8.5 (Spacing) →
    constructs the initial `DescentInv r y Q w B`! -/
lemma initial_descent_inv {r u v : ℚ} (hr_gt1 : 1 < r) (hr_not : ¬ M r)
    (hmin : ∀ a b : ℚ, M a → M b → |a - b| < 1 → (a + b + 1) / 2 < r → M ((a + b + 1) / 2))
    (hu_isol : IsIsolM u) (hv_isol : IsIsolM v)
    (huv : u ≤ v) (_hvu1 : v - u < 1) (hsum : (u + v + 1) / 2 = r)
    (hu_gt_x2m : xOf r + 2 * mGap (xOf r) < u)
    (_hβω_le : COf v + wOf v ≤ xOf r + 2 * mGap (xOf r))
    (hpaths : ∀ i : ℕ, AOf^[i + 1] u ≤ AOf^[i] (COf v))
    (hω_le_lamu : wOf v ≤ lam u) :
    ∃ y Q : ℚ, DescentInv r y Q (wOf r) (Q - u) := by
  have hbr := block_spec hr_gt1.le
  set x := xOf r; set U := x + 1; set m := mGap x; set w := wOf r
  set f := U - AOf r
  have hxM : M x := hbr.1
  have hsx := sNext_spec hxM
  have hw_pow : IsPow2 w := hbr.2.2.2.1
  have hw_le_m : w ≤ m := hbr.2.2.2.2.1
  have hw_le_half : w ≤ 1 / 2 := le_trans hw_le_m hsx.2.2.2.2.2.2.2.2
  have h2m_le_lamx : 2 * m ≤ lam x := hsx.2.2.2.2.1
  have hAr_not : ¬ M (AOf r) := fun h => hr_not ((block_M_iff_AOf hr_gt1.le).mpr h)
  have hf_pos : 0 < f := by linarith [hbr.2.2.2.2.2.2.2.2.2.2.2.1]
  have hf_lt_w : f < w := by
    rcases eq_or_lt_of_le hbr.2.2.2.2.2.2.2.2.2.2.1 with heq | hlt
    · exfalso; exact hAr_not (by rw [← heq]; exact M_wall_sub hxM hw_pow (by linarith [hsx.2.2.2.2.2.2.2.1]))
    · linarith
  have hf_dy : IsDyadic f := by
    have hr_dy : IsDyadic r := by rw [← hsum]; exact hu_isol.1.isDyadic.fuse hv_isol.1.isDyadic
    have hC_dy := (block_COf_mem hr_gt1.le).isDyadic
    have hA_dy : IsDyadic (AOf r) := by
      have h := hr_dy.mul_two.sub (hC_dy.add (IsDyadic.of_nat 1))
        (by push_cast; linarith [hbr.2.2.2.2.2.2.2.2.1, hbr.2.2.2.2.2.2.2.2.2.2.1, hw_le_m, hsx.2.2.2.2.2.2.2.2, hxM.nonneg])
      have heq : 2 * r - (COf r + ((1 : ℕ) : ℚ)) = AOf r := by push_cast; linarith [hbr.2.2.2.2.2.2.2.2.1]
      rwa [heq] at h
    have h := (hxM.isDyadic.add (IsDyadic.of_nat 1)).sub hA_dy (by push_cast; linarith)
    have heq : x + ((1 : ℕ) : ℚ) - AOf r = f := by push_cast; simp [f, U]
    rwa [heq] at h
  have hUf_not : ¬ M (x + 1 - f) := by simpa [U, f] using hAr_not
  have hsum_uv : u + v = 2 * x + 1 + 2 * m - w - f := by
    have := hbr.2.2.2.2.2.2.2.1; have := hbr.2.2.2.2.2.2.2.2.1; linarith
  have hv_lt_U : v < U := by linarith
  -- Upward roundings Q = w⌈u/w⌉, y = w⌈(v-1)/w⌉
  rcases exists_ceil_grid (t := u) hw_pow.pos with ⟨Q, hQg, huQ, hQu⟩
  rcases exists_ceil_grid (t := v - 1) hw_pow.pos with ⟨y, hyg, hvy, hyv⟩
  set B := Q - u with hB_def; set J := y + 1 - v with hJ_def
  have hB0 : 0 ≤ B := by linarith
  have hBw : B < w := by linarith
  have hJ0 : 0 ≤ J := by linarith
  have hJw : J < w := by linarith
  have hy_le_x : y ≤ x := by
    have hx_g : OnGrid w x := OnGrid.of_le_pow hw_pow (isPow2_lam x) (by linarith) (onGrid_lam hxM.isDyadic)
    by_contra hgt; push Not at hgt
    have := OnGrid.add_lt_le hw_pow.pos hx_g hyg hgt; linarith
  have hQ_le_U : Q ≤ U := by
    have hU_g : OnGrid w U :=
      (OnGrid.of_le_pow hw_pow (isPow2_lam x) (by linarith) (onGrid_lam hxM.isDyadic)).add
        (OnGrid.one_of_le_one hw_pow (by linarith))
    by_contra hgt; push Not at hgt
    have := OnGrid.add_lt_le hw_pow.pos hU_g hQg hgt; linarith
  have hQ_ge : x + 2 * m + w ≤ Q := by
    have hx2m_g : OnGrid w (x + 2 * m) :=
      (OnGrid.of_le_pow hw_pow (isPow2_lam x) (by linarith) (onGrid_lam hxM.isDyadic)).add
        (OnGrid.of_le_pow hw_pow (hsx.2.2.2.2.2.2.1.mul_two) (by linarith) (OnGrid.self _))
    exact OnGrid.add_lt_le hw_pow.pos hx2m_g hQg (lt_of_lt_of_le hu_gt_x2m huQ)
  -- Both B and J are accepted at x!
  have hB_acc : M (x + 1 - B) :=
    round_deficit_accepted hu_isol.1 hw_pow (by linarith) hQg huQ hQu (by linarith) hxM (by linarith)
  have hJ_acc : M (x + 1 - J) :=
    round_deficit_accepted hv_isol.1 hw_pow (by linarith)
      (hyg.add (OnGrid.one_of_le_one hw_pow (by linarith))) (by linarith) (by linarith) (by linarith) hxM (by linarith)
  -- B + J = f + ι * w, Q + y = 2*x + 2*m - (1 - ι)*w
  have hBJ_grid : OnGrid w (B + J - f) := by
    have heq : B + J - f = (Q + y) - (2 * x + 2 * m - w) := by simp [B, J]; linarith
    rw [heq]
    have h1 := hQg.add hyg
    have h2 : OnGrid w (2 * x + 2 * m - w) := by
      have hx_g := OnGrid.of_le_pow hw_pow (isPow2_lam x) (by linarith) (onGrid_lam hxM.isDyadic)
      have h2x_g : OnGrid w (2 * x) := by
        have h := hx_g.add hx_g
        have heq' : x + x = 2 * x := by ring
        rwa [heq'] at h
      exact (h2x_g.add (OnGrid.of_le_pow hw_pow (hsx.2.2.2.2.2.2.1.mul_two) (by linarith) (OnGrid.self _))).sub (OnGrid.self w)
    exact h1.sub h2
  have hiota : B + J = f ∨ B + J = f + w := by
    rcases hBJ_grid with ⟨a_i, ha_i⟩
    have hlo : -w < B + J - f := by linarith
    have hhi : B + J - f < 2 * w := by linarith
    have h1 : (-1 : ℚ) < (a_i : ℚ) := by nlinarith [hw_pow.pos]
    have h2 : (a_i : ℚ) < 2 := by nlinarith [hw_pow.pos]
    have h1' : -1 < a_i := by exact_mod_cast h1
    have h2' : a_i < 2 := by exact_mod_cast h2
    have hcase : a_i = 0 ∨ a_i = 1 := by omega
    rcases hcase with rfl | rfl
    · left; norm_num at ha_i; linarith
    · right; norm_num at ha_i; linarith
  have hB_pos : 0 < B := by
    by_contra h0; push Not at h0; have hB0' : B = 0 := le_antisymm h0 hB0
    rcases hiota with h | h
    · apply hUf_not
      have hJf : J = f := by linarith
      rwa [← hJf]
    · linarith
  have hJ_pos : 0 < J := by
    by_contra h0; push Not at h0; have hJ0' : J = 0 := le_antisymm h0 hJ0
    rcases hiota with h | h
    · apply hUf_not
      have hBf : B = f := by linarith
      rwa [← hBf]
    · linarith
  have hQ_lim : IsLimitM Q := (M_round_up hu_isol.1 hw_pow (by linarith) hQg huQ hQu).2 (by linarith)
  have hQ_sub_y : 3 * w ≤ Q - y ∧ Q - y ≤ 1 := by
    rcases hiota with h | h
    · have hQy : Q + y = 2 * x + 2 * m - w := by simp [B, J] at h; linarith
      constructor
      · have : Q - y = 2 * (Q - (x + 2 * m)) + 2 * m + w := by linarith
        linarith
      · have hQy_g : OnGrid w (Q - y) := hQg.sub hyg
        have h1_g : OnGrid w 1 := OnGrid.one_of_le_one hw_pow (by linarith)
        by_contra hgt; push Not at hgt
        have := OnGrid.add_lt_le hw_pow.pos h1_g hQy_g hgt; linarith
    · have hQy : Q + y = 2 * x + 2 * m := by simp [B, J] at h; linarith
      constructor
      · have : Q - y = 2 * (Q - (x + 2 * m)) + 2 * m := by linarith
        linarith
      · have hQy_g : OnGrid w (Q - y) := hQg.sub hyg
        have h1_g : OnGrid w 1 := OnGrid.one_of_le_one hw_pow (by linarith)
        by_contra hgt; push Not at hgt
        have := OnGrid.add_lt_le hw_pow.pos h1_g hQy_g hgt; linarith
  -- lam u ≤ w / 2 (since B = Q - u > 0 and Q ∈ wℤ)
  have hlamu_le_w2 : lam u ≤ w / 2 := by
    by_contra hgt; push Not at hgt
    have hw_le_u : w ≤ lam u := by
      rcases hw_pow.le_or_le (isPow2_lam u) with h | h; exact h; linarith
    have hug := OnGrid.of_le_pow hw_pow (isPow2_lam u) hw_le_u (onGrid_lam hu_isol.1.isDyadic)
    linarith [OnGrid.add_lt_le hw_pow.pos hug hQg (by linarith : u < Q)]
  have hω_le_w2 : wOf v ≤ w / 2 := le_trans hω_le_lamu hlamu_le_w2
  -- y ∈ M and if isolated then y = sNext (xOf v) and y ≤ COf v with no limit in (y, COf v]!
  have hx2m_ge1 : 1 ≤ x + 2 * m := (M_add_two_mGap_isLimit hxM).one_le
  have hv_gt1 : 1 < v := by linarith [hx2m_ge1, hu_gt_x2m, huv]
  have hbv := block_spec hv_gt1.le
  set z := xOf v; set ω := wOf v; set β := COf v
  have hsz_eq : sNext z = z + mGap z := rfl
  have hsz_dist : ω / 2 < sNext z - (v - 1) ∧ sNext z - (v - 1) ≤ ω := by
    have := hbv.2.2.2.2.2.1; have := hbv.2.2.2.2.2.2.1
    constructor <;> [linarith; linarith]
  have hy_M : M y := by
    have h1 : y - w < sNext z := by linarith
    have h2 : sNext z < y + w := by linarith
    rcases le_or_gt (sNext z) y with hle | hgt
    · exact (M_round_up (sNext_spec hbv.1).1.1 hw_pow (by linarith) hyg hle (by linarith)).1
    · exact M_round_down (sNext_spec hbv.1).1.1 hw_pow (by linarith) hyg hgt.le h2
  have hy_isol_info : IsIsolM y → y ≤ β ∧ ∀ t, IsLimitM t → ¬ (y < t ∧ t ≤ β) := by
    intro hyI
    have hsz_le_y : sNext z ≤ y := by
      have : z ≤ v - 1 := by linarith [hbv.2.1]
      by_contra hgt; push Not at hgt
      exact (sNext_spec hbv.1).2.2.2.1 y hy_M ⟨by linarith, hgt⟩
    have hsz_eq_y : sNext z = y := by
      rcases eq_or_lt_of_le hsz_le_y with h | h
      · exact h
      · exfalso
        have hlt_w : y < sNext z + w := by linarith
        exact hyI.not_limit ((M_round_up (sNext_spec hbv.1).1.1 hw_pow (by linarith) hyg h.le hlt_w).2 h)
    have hlam_y : lam y = mGap z := by rw [← hsz_eq_y]; exact (sNext_spec hbv.1).2.2.2.2.2.1
    have hβ_eq : β = y + lam y - ω := by rw [hbv.2.2.2.2.2.2.2.1, hlam_y, ← hsz_eq_y, hsz_eq]; ring
    refine ⟨by linarith [hbv.2.2.2.2.1, hlam_y], ?_⟩
    intro t htl ⟨ht1, ht2⟩
    have := M_no_limit_between_two_mGap hbv.1 htl (by linarith [hsz_eq_y, (sNext_spec hbv.1).2.1])
    linarith [hβ_eq, hbv.2.2.2.1.pos, hlam_y, hsz_eq_y, hsz_eq]
  -- Transfer (Lemma 8.4) via standalone `transfer_lemma`!
  have htransfer := fun (ξ : ℚ) (hξg : OnGrid w ξ) (hξ1 : y < ξ) (hξ2 : ξ < Q) (hξM : M (ξ - B)) =>
    transfer_lemma hmin hxM hv_isol.1 hw_pow hw_le_m hbr.2.2.2.2.2.1 hf_pos hf_lt_w hf_dy hUf_not
      hsum_uv hQg hyg hB_def hJ_def hB0 hBw hJ0 hJw hQ_sub_y.2 hξg hξ1 hξ2 hξM
  -- Build DescentInv r y Q w B!
  refine ⟨y, Q, hw_pow, hw_le_half, hyg, hQg, hy_M, hQ_lim, by linarith [hbr.2.2.2.2.2.2.2.2.2.2.2.2.1],
    hQ_sub_y.1, hQ_sub_y.2, hB_pos, hBw, by simpa [B] using hu_isol.1,
    hQ_lim.1.isDyadic.sub hu_isol.1.isDyadic huQ, ?_, ?_, ?_, ?_⟩
  · -- Spacing (1)
    intro ξ hξg hξ1 hξ2 hξM
    have ht := htransfer ξ hξg hξ1 hξ2 hξM
    refine ⟨ht.2.2.2.2.1, fun hξ2w => ?_⟩
    have hξT := hξ2w.sub ht.2.2.2.1
    rcases hiota with h0 | h1
    · have heq := ht.2.2.2.2.2.1 h0
      have hpos : 0 < ξ - (x + m - (w + (Q - ξ)) / 2) := by linarith
      have hge := OnGrid.add_lt_le (by linarith [hw_pow.pos]) (OnGrid.zero _) hξT hpos
      linarith
    · have heq := ht.2.2.2.2.2.2 h1
      have hpos : 0 < ξ - (x + m - (w + (Q - ξ)) / 2) := by linarith [hw_pow.pos]
      have hge := OnGrid.add_lt_le (by linarith [hw_pow.pos]) (OnGrid.zero _) hξT hpos
      linarith
  · -- Spacing (2)
    intro t1 t2 h1g h1a h1q h1M h2g h2a h2q h2M hne
    have ht1 := htransfer t1 h1g h1a h1q h1M
    have ht2 := htransfer t2 h2g h2a h2q h2M
    have hdiff : t1 - t2 = 2 * ((x + m - (w + (Q - t1)) / 2) - (x + m - (w + (Q - t2)) / 2)) := by
      rcases hiota with h0 | h1
      · have e1 := ht1.2.2.2.2.2.1 h0; have e2 := ht2.2.2.2.2.2.1 h0; linarith
      · have e1 := ht1.2.2.2.2.2.2 h1; have e2 := ht2.2.2.2.2.2.2 h1; linarith
    have h4g : OnGrid (4 * w) (t1 - t2) := by
      rw [hdiff]
      have := (ht1.2.2.2.1.sub ht2.2.2.2.1).mul_two
      rwa [← mul_assoc, show (2:ℚ)*2=4 by norm_num] at this
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := OnGrid.add_lt_le (by linarith [hw_pow.pos]) h4g (OnGrid.zero _) (by linarith)
      rw [abs_of_neg (by linarith)]; linarith
    · have := OnGrid.add_lt_le (by linarith [hw_pow.pos]) (OnGrid.zero _) h4g (by linarith)
      rw [abs_of_pos (by linarith)]; linarith
  · -- Midpoint (i) or (ii)
    rcases hiota with h | h
    · left
      have hZ_eq : (Q + y) / 2 = x + m - w / 2 := by simp [B, J] at h; linarith
      rw [hZ_eq]
      exact fun hm => hsx.2.2.2.1 _ hm ⟨by linarith [hw_pow.pos], by simp [sNext]; linarith [hw_pow.pos]⟩
    · right
      have hZ_eq : (Q + y) / 2 = sNext x := by simp [B, J] at h; simp [sNext]; linarith
      have hy_lim : IsLimitM y := by
        rcases M_limit_or_isol hy_M (by linarith [hv_gt1, hvy]) with hl | hi
        · exact hl
        · exfalso
          have hsz_eq_y : sNext z = y := by
            have hsz_le_y : sNext z ≤ y := by
              have : z ≤ v - 1 := by linarith [hbv.2.1]
              by_contra hgt; push Not at hgt
              exact (sNext_spec hbv.1).2.2.2.1 y hy_M ⟨by linarith, hgt⟩
            rcases eq_or_lt_of_le hsz_le_y with h' | h'
            · exact h'
            · exact absurd ((M_round_up (sNext_spec hbv.1).1.1 hw_pow (by linarith) hyg h'.le (by linarith)).2 h') hi.not_limit
          have hJ_le_ω : J ≤ ω := by simp [J]; linarith [hsz_eq_y, hsz_dist.2]
          have hB_g : OnGrid (lam u) (w - B) :=
            (OnGrid.of_le_pow (isPow2_lam u) hw_pow (by linarith) (OnGrid.self w)).sub
              ((OnGrid.of_le_pow (isPow2_lam u) hw_pow (by linarith) hQg).sub (onGrid_lam hu_isol.1.isDyadic))
          have hwB_ge : lam u ≤ w - B := by
            have := OnGrid.add_lt_le (lam_pos u) (OnGrid.zero _) hB_g (by linarith)
            linarith
          linarith
      have hB_notpow : ¬ IsPow2 B := by
        intro hBp
        have hf_lt_B : f < B := by linarith
        have hdom_fJ : DyadDom f J := by
          have hwB_g : OnGrid B (w - B) :=
            (OnGrid.of_le_pow hBp hw_pow hBw.le (OnGrid.self w)).sub (OnGrid.self B)
          have hB_dy : IsDyadic B := hQ_lim.1.isDyadic.sub hu_isol.1.isDyadic huQ
          have hw_dy : IsDyadic w := by
            rcases hw_pow.le_one_iff.mp (by linarith) with ⟨kw, hkw⟩
            exact ⟨kw, 1, by simpa using hkw⟩
          have hwB_dy : IsDyadic (w - B) := hw_dy.sub hB_dy hBw.le
          have hJ_eq : J = (w - B) + f := by linarith
          rw [hJ_eq]
          exact DyadDom.add_grid_right hwB_dy hf_dy hBp hwB_g hf_lt_B
        have hJ_dy : IsDyadic J := by
          have h1 := (hy_M.isDyadic.add (IsDyadic.of_nat 1)).sub hv_isol.1.isDyadic (by push_cast; linarith)
          have heq : y + ((1 : ℕ) : ℚ) - v = J := by push_cast; simp [J]
          rwa [heq] at h1
        exact hUf_not (nested_rows_same ⟨hxM, hJ_dy, by linarith⟩
          ⟨hxM, hf_dy, by linarith⟩ hdom_fJ hJ_acc)
      refine ⟨hy_lim, by rw [hZ_eq]; exact fun hl => (sNext_spec hxM).1.not_limit hl, ?_, hB_notpow⟩
      rw [hZ_eq]
      exact fun hm => hsx.2.2.2.1 _ hm ⟨by simp [sNext]; linarith [hw_pow.pos], by simp [sNext]; linarith [hw_pow.pos]⟩
  · -- Paths (21)
    intro hyI
    rcases hy_isol_info hyI with ⟨hyβ, hblim⟩
    exact ⟨β, block_COf_mem hv_gt1.le, hyβ, hblim, by simpa [B] using hpaths⟩

/-- Theorem 6.1: `M` is closed under legal fusion! -/
theorem M_closed_fuse : ∀ u v : ℚ, M u → M v → |u - v| < 1 → M ((u + v + 1) / 2) := by
  by_contra hnot
  push Not at hnot
  -- Existence of least missing fusion `r`!
  have hr_ex : ∃ r : ℚ, (∃ u v : ℚ, M u ∧ M v ∧ |u - v| < 1 ∧ (u + v + 1) / 2 = r) ∧ ¬ M r := by
    rcases hnot with ⟨u, v, hu, hv, hleg, hbad⟩
    exact ⟨(u + v + 1) / 2, ⟨u, v, hu, hv, hleg, rfl⟩, hbad⟩
  have hmin_r : ∃ r : ℚ, (∃ u v : ℚ, M u ∧ M v ∧ |u - v| < 1 ∧ (u + v + 1) / 2 = r) ∧ ¬ M r ∧
      ∀ u v : ℚ, M u → M v → |u - v| < 1 → (u + v + 1) / 2 < r → M ((u + v + 1) / 2) := by
    by_contra hno
    push Not at hno
    rcases hr_ex with ⟨r0, ⟨u0, v0, hu0, hv0, hl0, hr0⟩, hbad0⟩
    have hstep : ∀ x : ℚ × ℚ, (M x.1 ∧ M x.2 ∧ |x.1 - x.2| < 1 ∧ ¬ M ((x.1 + x.2 + 1) / 2)) →
        ∃ y : ℚ × ℚ, (M y.1 ∧ M y.2 ∧ |y.1 - y.2| < 1 ∧ ¬ M ((y.1 + y.2 + 1) / 2)) ∧
          (y.1 + y.2 + 1) / 2 < (x.1 + x.2 + 1) / 2 := by
      rintro ⟨u, v⟩ ⟨hu, hv, hl, hb⟩
      rcases hno ((u + v + 1) / 2) ⟨u, v, hu, hv, hl, rfl⟩ hb with ⟨u', v', hu', hv', hl', hlt, hb'⟩
      exact ⟨(u', v'), ⟨hu', hv', hl', hb'⟩, hlt⟩
    let seq : ℕ → {x : ℚ × ℚ // M x.1 ∧ M x.2 ∧ |x.1 - x.2| < 1 ∧ ¬ M ((x.1 + x.2 + 1) / 2)} :=
      Nat.rec ⟨(u0, v0), hu0, hv0, hl0, by rwa [hr0]⟩ (fun _ prev =>
        ⟨Classical.choose (hstep prev.1 prev.2), (Classical.choose_spec (hstep prev.1 prev.2)).1⟩)
    have hdec : ∀ n, ((seq (n + 1)).1.1 + (seq (n + 1)).1.2 + 1) / 2 <
        ((seq n).1.1 + (seq n).1.2 + 1) / 2 :=
      fun n => (Classical.choose_spec (hstep (seq n).1 (seq n).2)).2
    have hdec_lt : ∀ {i j}, i < j → ((seq j).1.1 + (seq j).1.2 + 1) / 2 <
        ((seq i).1.1 + (seq i).1.2 + 1) / 2 := by
      intro i j hij; induction hij with
      | refl => exact hdec i
      | step _ ih => exact lt_trans (hdec _) ih
    rcases exists_mono_subseq_M (fun n => (seq n).1.1) (fun n => (seq n).2.1) with ⟨φ, hφ_st, hφ_m⟩
    rcases exists_mono_subseq_M (fun n => (seq (φ n)).1.2) (fun n => (seq (φ n)).2.2.1) with ⟨ψ, hψ_st, hψ_m⟩
    have hu_le : (seq (φ (ψ 0))).1.1 ≤ (seq (φ (ψ 1))).1.1 := by
      have hmono : ∀ a b, a ≤ b → (seq (φ a)).1.1 ≤ (seq (φ b)).1.1 := by
        intro a b hab
        induction hab with
        | refl => exact le_rfl
        | step _ ih => exact le_trans ih (hφ_m _)
      exact hmono _ _ (hψ_st (by norm_num : 0 < 1)).le
    have hv_le : (seq (φ (ψ 0))).1.2 ≤ (seq (φ (ψ 1))).1.2 := hψ_m 0
    have hlt_r := hdec_lt (hφ_st (hψ_st (by norm_num : 0 < 1)))
    linarith
  rcases hmin_r with ⟨r, ⟨u0, v0, hu0, hv0, hl0, hr0⟩, hr_not, hmin⟩
  -- r > 1 (below 1 is closed under fusion; 1 ∈ M!)
  have hr_gt1 : 1 < r := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact hr_not M_one
    · have hmin_uv : min u0 v0 < 1 / 2 := by
        linarith [min_le_left u0 v0, min_le_right u0 v0]
      have hmin_0 : min u0 v0 = 0 := by
        have hM : M (min u0 v0) := by rcases min_choice u0 v0 with h | h <;> rw [h] <;> assumption
        rcases (M_below_one_iff (by linarith)).mp hM with h0 | ⟨k, hk1, hkeq⟩
        · exact h0
        · exfalso; rw [hkeq] at hmin_uv
          have : (1 : ℚ) / (2 : ℚ) ^ k ≤ 1 / 2 :=
            one_div_le_one_div_of_le (by norm_num) (by simpa using pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) hk1)
          linarith
      have hmax_lt1 : max u0 v0 < 1 := by
        rcases max_choice u0 v0 with h | h <;> rw [h] <;> linarith [abs_lt.mp hl0, hmin_0, min_le_left u0 v0, min_le_right u0 v0]
      have hmax_M : M (max u0 v0) := by rcases max_choice u0 v0 with h | h <;> rw [h] <;> assumption
      have hr_eq : r = (max u0 v0 + 1) / 2 := by linarith [min_add_max u0 v0, hmin_0, hr0]
      rcases (M_below_one_iff hmax_lt1).mp hmax_M with h0 | ⟨k, hk1, hkeq⟩
      · exact hr_not ((M_below_one_iff hlt).mpr (Or.inr ⟨1, le_rfl, by rw [hr_eq, h0]; norm_num⟩))
      · exact hr_not ((M_below_one_iff hlt).mpr (Or.inr ⟨k + 1, by omega, by rw [hr_eq, hkeq, pow_succ]; field_simp; ring⟩))
  -- Split property: both inputs of any split of r are isolated!
  have hsplit_isol : ∀ u v : ℚ, M u → M v → |u - v| < 1 → (u + v + 1) / 2 = r →
      IsIsolM u ∧ IsIsolM v := by
    intro u v hu hv hleg hsum
    have hu_pos : 0 < u := by linarith [abs_lt.mp hleg, hr_gt1]
    have hv_pos : 0 < v := by linarith [abs_lt.mp hleg, hr_gt1]
    have one_side : ∀ a b : ℚ, M a → M b → |a - b| < 1 → (a + b + 1) / 2 = r → ¬ IsLimitM a := by
      intro a b ha hb hleg' hsum' hlim
      have hgap : 0 < 1 - |a - b| := sub_pos.mpr hleg'
      -- Actually we just need `b - a < 1` so `b - (a - q) < 1`, i.e., `q < 1 - (b - a)`!
      have hba : 0 < 1 - (b - a) := by linarith [(abs_lt.mp hleg').1]
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (lt_min hba (show (0:ℚ) < 1 by norm_num)) (by norm_num : (1 / 2 : ℚ) < 1)
      have hq_pow : IsPow2 ((1 : ℚ) / (2 : ℚ) ^ max k (nu a)) := IsPow2.inv_natPow
      have hq_lt : (1 : ℚ) / (2 : ℚ) ^ max k (nu a) < 1 - (b - a) :=
        lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) (le_max_left _ _)))
          (by rw [← one_div_pow]; exact lt_of_lt_of_le hk (min_le_left _ _))
      have hq_le : (1 : ℚ) / (2 : ℚ) ^ max k (nu a) ≤ lam a := by
        rw [lam]; exact one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) (le_max_right _ _))
      have ha' := hlim.2.2 _ hq_pow hq_le
      have hleg'' : |a - (1 : ℚ) / (2 : ℚ) ^ max k (nu a) - b| < 1 := by
        rw [abs_lt]; constructor <;> linarith [(abs_lt.mp hleg').2, hq_pow.pos]
      have hM_sub := hmin _ b ha' hb hleg'' (by linarith [hq_pow.pos])
      -- Wait: `r - q/2 ∈ M` for ALL sufficiently small `q`, contradicting `M_gap_of_not_mem`!
      rcases M_gap_of_not_mem (by linarith : 0 ≤ r) hr_not with ⟨ga, hgi, hga1, hga2⟩
      obtain ⟨k2, hk2⟩ := exists_pow_lt_of_lt_one (lt_min (sub_pos.mpr hga1) hba) (by norm_num : (1 / 2 : ℚ) < 1)
      have hq2_le : (1 : ℚ) / (2 : ℚ) ^ max k2 (nu a) ≤ lam a := by
        rw [lam]; exact one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) (le_max_right _ _))
      have hq2_lt : (1 : ℚ) / (2 : ℚ) ^ max k2 (nu a) < min (r - (ga - lam ga)) (1 - (b - a)) :=
        lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) (le_max_left _ _)))
          (by rw [← one_div_pow]; exact hk2)
      have ha2 := hlim.2.2 _ IsPow2.inv_natPow hq2_le
      have hleg2 : |a - (1 : ℚ) / (2 : ℚ) ^ max k2 (nu a) - b| < 1 := by
        rw [abs_lt]; constructor <;> linarith [(abs_lt.mp hleg').2, min_le_right (r - (ga - lam ga)) (1 - (b - a)), show (0:ℚ) < 1 / 2 ^ max k2 (nu a) by positivity]
      have hM2 := hmin _ b ha2 hb hleg2 (by linarith [show (0:ℚ) < 1 / 2 ^ max k2 (nu a) by positivity])
      exact hgi.2.2 _ hM2 ⟨by linarith [min_le_left (r - (ga - lam ga)) (1 - (b - a))], by linarith [show (0:ℚ) < 1 / 2 ^ max k2 (nu a) by positivity]⟩
    exact ⟨(M_limit_or_isol hu hu_pos).resolve_left (one_side u v hu hv hleg hsum),
           (M_limit_or_isol hv hv_pos).resolve_left (one_side v u hv hu (by rwa [abs_sub_comm]) (by linarith))⟩
  -- Pick the minimizing split (u, v) with u ≤ v and u least!
  have hS_ne : ∃ u, M u ∧ ∃ v, M v ∧ u ≤ v ∧ v - u < 1 ∧ (u + v + 1) / 2 = r := by
    rcases le_total u0 v0 with h | h
    · exact ⟨u0, hu0, v0, hv0, h, by linarith [(abs_lt.mp hl0).1], hr0⟩
    · exact ⟨v0, hv0, u0, hu0, h, by linarith [(abs_lt.mp hl0).2], by linarith [hr0]⟩
  rcases M_exists_min hS_ne with ⟨u, huM, ⟨v, hvM, huv, hvu1, hsum⟩, hu_min⟩
  have hleg_uv : |u - v| < 1 := by rw [abs_lt]; constructor <;> linarith
  have ⟨hu_isol, hv_isol⟩ := hsplit_isol u v huM hvM hleg_uv hsum
  -- Block data of r: x, U, m, w, f
  have hr1 : 1 ≤ r := hr_gt1.le
  have hbr := block_spec hr1
  set x := xOf r; set U := x + 1; set m := mGap x; set w := wOf r
  have hxM : M x := hbr.1
  have hsx := sNext_spec hxM
  have hAr_not : ¬ M (AOf r) := fun h => hr_not ((block_M_iff_AOf hr1).mpr h)
  set f := U - AOf r
  have hf_pos : 0 < f := by linarith [hbr.2.2.2.2.2.2.2.2.2.2.2.1]
  have hf_lt_w : f < w := by
    rcases eq_or_lt_of_le hbr.2.2.2.2.2.2.2.2.2.2.1 with heq | hlt
    · exfalso; exact hAr_not (by rw [← heq]; exact M_wall_sub hxM hbr.2.2.2.1 (by linarith [hbr.2.2.2.2.1, hsx.2.2.2.2.1, hsx.2.2.2.2.2.2.2.1]))
    · linarith
  have hf_dy : IsDyadic f := by
    have hC_dy := (block_COf_mem hr1).isDyadic
    have hU_dy := hxM.isDyadic.add (IsDyadic.of_nat 1)
    have hA_dy : IsDyadic (AOf r) := by
      have hr_dy : IsDyadic r := by rw [← hsum]; exact huM.isDyadic.fuse hvM.isDyadic
      have h := hr_dy.mul_two.sub (hC_dy.add (IsDyadic.of_nat 1))
        (by push_cast; linarith [hbr.2.2.2.2.2.2.2.2.1, hbr.2.2.2.2.2.2.2.2.2.2.1, hbr.2.2.2.2.1, hsx.2.2.2.2.2.2.2.2, hxM.nonneg])
      have heq : 2 * r - (COf r + ((1 : ℕ) : ℚ)) = AOf r := by push_cast; linarith [hbr.2.2.2.2.2.2.2.2.1]
      rwa [heq] at h
    have h := hU_dy.sub hA_dy (by push_cast; linarith)
    have heq : x + ((1 : ℕ) : ℚ) - AOf r = f := by push_cast; simp [f, U]
    rwa [heq] at h
  have hUf_not : ¬ M (x + 1 - f) := by simpa [U, f] using hAr_not
  have hf_adm : Admissible x f := ⟨hxM, hf_dy, by linarith [hbr.2.2.2.2.1, hsx.2.2.2.2.1]⟩
  have h2m_le_lamx : 2 * m ≤ lam x := hsx.2.2.2.2.1
  -- Lemma 6.2 (Cutoff): u > x + 2 * m!
  have hu_gt_x2m : x + 2 * m < u := by
    have hu_gt_x : x < u := by linarith [hbr.2.1]
    have hne : u ≠ x + 2 * m := fun h => hu_isol.not_limit (by rw [h]; exact M_add_two_mGap_isLimit hxM)
    by_contra hle; push Not at hle
    have hlt : u < x + 2 * m := lt_of_le_of_ne hle hne
    rcases M_between_two_mGap_clean hxM huM hu_gt_x hlt with ⟨j, hu_eq⟩
    set b : ℚ := m / (2 : ℚ) ^ j
    have hb_pow : IsPow2 b := hsx.2.2.2.2.2.2.1.div ⟨(j : ℤ), by rw [zpow_natCast]⟩
    have hb_le_m : b ≤ m := div_le_self hsx.2.2.2.2.2.2.2.1.le (one_le_pow₀ (by norm_num : (1:ℚ) ≤ 2))
    have hv_eq : v = U + b - w - f := by
      have h1 : u + v = 2 * x + 1 + 2 * m - w - f := by
        have := hbr.2.2.2.2.2.2.2.1; have := hbr.2.2.2.2.2.2.2.2.1; linarith
      linarith
    rcases lt_trichotomy b w with hbw | hbw_eq | hwb
    · -- b < w: D = w - b + f accepted at x, f ⊑ D!
      set D := w - b + f
      have hD_lt_m : D < 2 * m := by linarith [hbr.2.2.2.2.1]
      have hD_dy : IsDyadic D := by
        have hw_dy : IsDyadic w := by
          rcases hbr.2.2.2.1.le_one_iff.mp (by linarith [hbr.2.2.2.2.1, hsx.2.2.2.2.2.2.2.2]) with ⟨k, hk⟩
          exact ⟨k, 1, by simpa using hk⟩
        have hb_dy : IsDyadic b := by
          rcases hb_pow.le_one_iff.mp (by linarith [hsx.2.2.2.2.2.2.2.2]) with ⟨k, hk⟩
          exact ⟨k, 1, by simpa using hk⟩
        exact (hw_dy.sub hb_dy hbw.le).add hf_dy
      have hD_M : M (x + 1 - D) := by convert hvM using 1; simp [D]; linarith [hv_eq]
      have hdom : DyadDom f D := by
        rcases lt_or_ge f b with hfb | hbf
        · have hwb_g : OnGrid b (w - b) :=
            (OnGrid.of_le_pow hb_pow hbr.2.2.2.1 hbw.le (OnGrid.self w)).sub (OnGrid.self b)
          have hwb_dy : IsDyadic (w - b) := by
            rcases hbr.2.2.2.1.le_one_iff.mp (by linarith [hbr.2.2.2.2.1, hsx.2.2.2.2.2.2.2.2]) with ⟨kw, hkw⟩
            rcases hb_pow.le_one_iff.mp (by linarith [hsx.2.2.2.2.2.2.2.2]) with ⟨kb, hkb⟩
            have hw_dy' : IsDyadic w := ⟨kw, 1, by simpa using hkw⟩
            have hb_dy' : IsDyadic b := ⟨kb, 1, by simpa using hkb⟩
            exact hw_dy'.sub hb_dy' hbw.le
          exact DyadDom.add_grid_right hwb_dy hf_dy hb_pow hwb_g hfb
        · exact DyadDom.carry_add_general hb_pow hbr.2.2.2.1 hf_dy hbw hbf hf_lt_w
      exact hUf_not (nested_rows_same ⟨hxM, hD_dy, by linarith⟩ hf_adm hdom hD_M)
    · -- b = w: v = AOf r ∉ M!
      apply hAr_not
      have heq : v = AOf r := by linarith [hv_eq, hbw_eq]
      rwa [← heq]
    · -- b > w: b ≥ 2*w, so v ∈ (U + b - 2w, U + b - w)!
      have h2w_b : 2 * w ≤ b := hbr.2.2.2.1.two_mul_le_of_lt hb_pow hwb
      have hv_lo : U + b - 2 * w < v := by linarith
      have hv_hi : v < U + b - w := by linarith
      rcases eq_or_lt_of_le hb_le_m with hbm_eq | hbm
      · -- b = m: v is in block (x, 2w), A(v) = U - 2f ∈ M!
        have h2f_M : M (x + 1 - 2 * f) := by
          have := (block_iff hxM (hbr.2.2.2.1.mul_two) (by linarith [h2w_b, hbm_eq])
            (by linarith [hv_lo, hbm_eq]) (by linarith [hv_hi, hbm_eq])).mp hvM
          have heq : 2 * v - 1 - (x + 2 * m - 2 * w) = x + 1 - 2 * f := by linarith [hv_eq, hbm_eq]
          rwa [heq] at this
        have hdom1 : DyadDom f (2 * f) := by
          have := DyadDom.div_two_self hf_dy.mul_two
          simpa [show 2 * f / 2 = f by ring] using this
        exact hUf_not (nested_rows_same ⟨hxM, hf_dy.mul_two, by linarith⟩ hf_adm hdom1 h2f_M)
      · -- b ≤ m/2: v is in first block (x, m), A(v) = U - (m - 2b + 2w) - 2f ∈ M!
        have h2b_m : 2 * b ≤ m := hb_pow.two_mul_le_of_lt hsx.2.2.2.2.2.2.1 hbm
        set K := m - 2 * b + 2 * w
        have hK_M : M (x + 1 - (K + 2 * f)) := by
          have := (block_iff hxM hsx.2.2.2.2.2.2.1 le_rfl (by linarith) (by linarith)).mp hvM
          have heq : 2 * v - 1 - (x + 2 * m - m) = x + 1 - (K + 2 * f) := by simp [K]; linarith
          rwa [heq] at this
        have hK_dy : IsDyadic K := by
          have hm_dy : IsDyadic m := by
            rcases hsx.2.2.2.2.2.2.1.le_one_iff.mp (by linarith [hsx.2.2.2.2.2.2.2.2]) with ⟨km, hkm⟩
            exact ⟨km, 1, by simpa using hkm⟩
          have hb_dy : IsDyadic (2 * b) := by
            rcases hb_pow.mul_two.le_one_iff.mp (by linarith [hsx.2.2.2.2.2.2.2.2]) with ⟨kb, hkb⟩
            exact ⟨kb, 1, by simpa using hkb⟩
          have hw_dy : IsDyadic (2 * w) := by
            rcases hbr.2.2.2.1.mul_two.le_one_iff.mp (by linarith [hbr.2.2.2.2.1, hsx.2.2.2.2.2.2.2.2]) with ⟨kw, hkw⟩
            exact ⟨kw, 1, by simpa using hkw⟩
          exact (hm_dy.sub hb_dy h2b_m).add hw_dy
        have hK_g : OnGrid (2 * w) K := by
          have g1 := OnGrid.of_le_pow (hbr.2.2.2.1.mul_two) hsx.2.2.2.2.2.2.1 (by linarith) (OnGrid.self m)
          have g2 := OnGrid.of_le_pow (hbr.2.2.2.1.mul_two) (hb_pow.mul_two) (by linarith) (OnGrid.self (2 * b))
          exact (g1.sub g2).add (OnGrid.self (2 * w))
        have hdom_K : DyadDom (2 * f) (K + 2 * f) :=
          DyadDom.add_grid_right hK_dy hf_dy.mul_two (hbr.2.2.2.1.mul_two) hK_g (by linarith)
        have hdom_f : DyadDom f (2 * f) := by
          simpa [show 2 * f / 2 = f by ring] using DyadDom.div_two_self hf_dy.mul_two
        exact hUf_not (nested_rows_same ⟨hxM, hK_dy.add hf_dy.mul_two, by linarith⟩ hf_adm
          (DyadDom.trans hdom_f hdom_K) hK_M)
  rcases exchange_lemma hr_gt1 hr_not hmin hu_isol hv_isol huv hvu1 hsum hu_min hu_gt_x2m with
    ⟨hβω_le, hpaths, hω_le_lamu⟩
  rcases initial_descent_inv hr_gt1 hr_not hmin hu_isol hv_isol huv hvu1 hsum hu_gt_x2m
    hβω_le hpaths hω_le_lamu with ⟨y, Q, hinv⟩
  exact descent_contradiction hmin hinv

/-- Theorem 10.1: `M = IsFusible`! -/
theorem M_eq_IsFusible (t : ℚ) : M t ↔ IsFusible t := by
  constructor
  · exact M_subset_IsFusible
  · intro hf
    induction hf with
    | zero => exact M_zero
    | fuse a b _ _ hleg iha ihb => exact M_closed_fuse a b iha ihb hleg

/-- Main target: `FusibleNumber.conj_7_1`! -/
theorem conj_7_1_of_M_eq (x y q : ℚ) (n : ℕ) (fus_x : IsFusible x) (fus_y : IsFusible y) (lt : x < y)
    (nmem_Ioo : ∀ z, IsFusible z → z ∉ Set.Ioo x y) :
    let m := y - x
    let ℓ (n : ℕ) := y + 1 - m / 2 ^ n
    IsFusible q → q ∈ Set.Ico (ℓ n) (ℓ (n + 1)) → IsFusible (2 * q - 1 - x - (2 - 1 / 2 ^ n) * m) := by
  intro m ℓ fus_q hq
  have hxM : M x := (M_eq_IsFusible x).mpr fus_x
  have hyM : M y := (M_eq_IsFusible y).mpr fus_y
  have hqM : M q := (M_eq_IsFusible q).mpr fus_q
  have hgap : ∀ z, M z → ¬ (x < z ∧ z < y) := fun z hz h =>
    nmem_Ioo z ((M_eq_IsFusible z).mp hz) h
  have hm_eq : m = mGap x := (sNext_unique hxM hyM lt hgap).2
  set w : ℚ := m / (2 : ℚ) ^ n
  have hw_pow : IsPow2 w := by
    dsimp only [w]; rw [hm_eq]; exact (sNext_spec hxM).2.2.2.2.2.2.1.div ⟨(n : ℤ), by rw [zpow_natCast]⟩
  have hw_le : w ≤ mGap x := by
    dsimp only [w]; rw [hm_eq]; exact div_le_self (sNext_spec hxM).2.2.2.2.2.2.2.1.le
      (one_le_pow₀ (by norm_num : (1 : ℚ) ≤ 2))
  have hq1 : x + 1 + mGap x - w ≤ q := by
    have := hq.1; simp only [ℓ, m, w] at this ⊢; linarith
  have hq2 : q < x + 1 + mGap x - w / 2 := by
    have h2 := hq.2; simp only [ℓ, m, w, pow_succ] at h2 ⊢
    rw [← div_div] at h2
    linarith
  have hA_M : M (2 * q - 1 - (x + 2 * mGap x - w)) :=
    (block_iff hxM hw_pow hw_le hq1 hq2).mp hqM
  have heq : 2 * q - 1 - x - (2 - 1 / (2 : ℚ) ^ n) * m = 2 * q - 1 - (x + 2 * mGap x - w) := by
    simp only [w]; rw [hm_eq]; ring
  rw [heq]
  exact (M_eq_IsFusible _).mp hA_M

end FusibleProof

-- Main theorem matching FormalConjectures.Paper.FusibleNumber.conj_7_1

theorem OMA.solution : type_of% @FusibleNumber.conj_7_1 :=

  FusibleProof.conj_7_1_of_M_eq
