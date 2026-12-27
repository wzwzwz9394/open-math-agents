import OMAReductions.R_OeisA63880_unique_primitive_108_R1_H2_R1_H3_R2
import Mathlib

namespace OMA.SolOeisA63880_3Base_H1

private def fN (b e : ℕ) : ℕ := b ^ (e + 1) - 1
private def fD (b e : ℕ) : ℕ := (b - 1) * (b ^ e + 1)

private lemma fN_pos {b e : ℕ} (hb : 2 ≤ b) : 0 < fN b e := by
  unfold fN
  have : 2 ≤ b ^ (e + 1) := by
    calc 2 ≤ b := hb
      _ = b ^ 1 := (pow_one b).symm
      _ ≤ b ^ (e + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

private lemma fD_pos {b e : ℕ} (hb : 2 ≤ b) : 0 < fD b e := by
  unfold fD
  exact Nat.mul_pos (by omega) (by positivity)

private lemma fD_le_fN {b e : ℕ} (hb : 2 ≤ b) (he : 1 ≤ e) : fD b e ≤ fN b e := by
  unfold fN fD
  have h1 : 1 ≤ b ^ (e + 1) := Nat.one_le_pow _ _ (by omega)
  have hb_le : b ≤ b ^ e := by
    calc b = b ^ 1 := (pow_one b).symm
      _ ≤ b ^ e := Nat.pow_le_pow_right (by omega) he
  zify [show 1 ≤ b by omega, h1]
  rw [pow_succ' (b : ℤ) e]
  linarith

private lemma f_lt_top {b e : ℕ} (hb : 2 ≤ b) :
    fN b e * (b - 1) < b * fD b e := by
  unfold fN fD
  have hpow : b ^ (e + 1) = b * b ^ e := pow_succ' b e
  have hsub : b ^ (e + 1) - 1 < b * (b ^ e + 1) := by
    rw [hpow]
    exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by linarith)
  have hmul : (b - 1) * (b ^ (e + 1) - 1) < (b - 1) * (b * (b ^ e + 1)) :=
    Nat.mul_lt_mul_of_pos_left hsub (by omega)
  linarith

private lemma f_le_f_of_le {b e₁ e₂ : ℕ} (hb : 2 ≤ b) (h : e₁ ≤ e₂) :
    fN b e₁ * fD b e₂ ≤ fN b e₂ * fD b e₁ := by
  unfold fN fD
  have h1 : 1 ≤ b ^ (e₁ + 1) := Nat.one_le_pow _ _ (by omega)
  have h2 : 1 ≤ b ^ (e₂ + 1) := Nat.one_le_pow _ _ (by omega)
  have hp : b ^ e₁ ≤ b ^ e₂ := Nat.pow_le_pow_right (by omega) h
  have hcore : (b ^ (e₁ + 1) - 1) * (b ^ e₂ + 1) ≤ (b ^ (e₂ + 1) - 1) * (b ^ e₁ + 1) := by
    zify [h1, h2]
    have hpz : (b : ℤ) ^ e₁ ≤ (b : ℤ) ^ e₂ := by exact_mod_cast hp
    rw [pow_succ' (b : ℤ) e₁, pow_succ' (b : ℤ) e₂]
    nlinarith
  have := Nat.mul_le_mul_left (b - 1) hcore
  linarith

private lemma f3_eq {b : ℕ} (hb : 2 ≤ b) :
    fN b 3 = (b - 1) * (b ^ 3 + b ^ 2 + b + 1) := by
  unfold fN
  zify [show 1 ≤ b by omega, Nat.one_le_pow 4 b (by omega)]
  ring

private lemma f3_antitone {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    fN b 3 * fD a 3 ≤ fN a 3 * fD b 3 := by
  rw [f3_eq (by omega : 2 ≤ b), f3_eq ha]
  unfold fD
  have hcore : (b ^ 3 + b ^ 2 + b + 1) * (a ^ 3 + 1) ≤ (a ^ 3 + a ^ 2 + a + 1) * (b ^ 3 + 1) := by
    zify
    have hab2 : (4 : ℤ) ≤ a * b := by
      have ha2 : (2 : ℤ) ≤ a := by omega
      have hb2 : (2 : ℤ) ≤ b := by omega
      nlinarith
    have hge : (a : ℤ) + b + 1 ≤ a * b * (a * b + a + b) := by nlinarith
    have hba : (0 : ℤ) ≤ b - a := by omega
    have hprod : (0 : ℤ) ≤ (b - a) * (a * b * (a * b + a + b) - (a + b + 1)) :=
      mul_nonneg hba (by linarith)
    linarith
  have h1 := Nat.mul_le_mul_left ((a - 1) * (b - 1)) hcore
  linarith

private lemma prod_lt_of_ub {a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ d₁ d₂ d₃ : ℕ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hb₃ : 0 < b₃)
    (h1 : a₁ * d₁ ≤ c₁ * b₁) (h2 : a₂ * d₂ ≤ c₂ * b₂) (h3 : a₃ * d₃ ≤ c₃ * b₃)
    (hstrict : 7 * c₁ * c₂ * c₃ < 10 * d₁ * d₂ * d₃) :
    7 * a₁ * a₂ * a₃ < 10 * b₁ * b₂ * b₃ := by
  have hm : (a₁ * d₁) * (a₂ * d₂) * (a₃ * d₃) ≤ (c₁ * b₁) * (c₂ * b₂) * (c₃ * b₃) :=
    Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
  have hstep1 : 7 * (a₁ * a₂ * a₃) * (d₁ * d₂ * d₃) ≤ 7 * (c₁ * c₂ * c₃) * (b₁ * b₂ * b₃) := by
    have := Nat.mul_le_mul_left 7 hm; linarith
  have hbb : 0 < b₁ * b₂ * b₃ := Nat.mul_pos (Nat.mul_pos hb₁ hb₂) hb₃
  have hstep2 : 7 * (c₁ * c₂ * c₃) * (b₁ * b₂ * b₃) < 10 * (d₁ * d₂ * d₃) * (b₁ * b₂ * b₃) :=
    Nat.mul_lt_mul_of_pos_right (by linarith) hbb
  have hstep3 : 7 * (a₁ * a₂ * a₃) * (d₁ * d₂ * d₃) < 10 * (b₁ * b₂ * b₃) * (d₁ * d₂ * d₃) := by
    linarith
  have := Nat.lt_of_mul_lt_mul_right hstep3
  linarith

private lemma prod_gt_of_lb {a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ d₁ d₂ d₃ : ℕ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hb₃ : 0 < b₃)
    (h1 : c₁ * b₁ ≤ a₁ * d₁) (h2 : c₂ * b₂ ≤ a₂ * d₂) (h3 : c₃ * b₃ ≤ a₃ * d₃)
    (hstrict : 10 * d₁ * d₂ * d₃ < 7 * c₁ * c₂ * c₃) :
    10 * b₁ * b₂ * b₃ < 7 * a₁ * a₂ * a₃ := by
  have hm : (c₁ * b₁) * (c₂ * b₂) * (c₃ * b₃) ≤ (a₁ * d₁) * (a₂ * d₂) * (a₃ * d₃) :=
    Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
  have hstep1 : 7 * (c₁ * c₂ * c₃) * (b₁ * b₂ * b₃) ≤ 7 * (a₁ * a₂ * a₃) * (d₁ * d₂ * d₃) := by
    have := Nat.mul_le_mul_left 7 hm; linarith
  have hbb : 0 < b₁ * b₂ * b₃ := Nat.mul_pos (Nat.mul_pos hb₁ hb₂) hb₃
  have hstep2 : 10 * (d₁ * d₂ * d₃) * (b₁ * b₂ * b₃) < 7 * (c₁ * c₂ * c₃) * (b₁ * b₂ * b₃) :=
    Nat.mul_lt_mul_of_pos_right (by linarith) hbb
  have hstep3 : 10 * (b₁ * b₂ * b₃) * (d₁ * d₂ * d₃) < 7 * (a₁ * a₂ * a₃) * (d₁ * d₂ * d₃) := by
    linarith
  have := Nat.lt_of_mul_lt_mul_right hstep3
  linarith

private lemma top_antitone {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    b * (a - 1) ≤ a * (b - 1) := by
  zify [show 1 ≤ a by omega, show 1 ≤ b by omega]
  nlinarith

private lemma f_le_top_of_le {b₁ b₂ e : ℕ} (hb₁ : 2 ≤ b₁) (h : b₁ ≤ b₂) :
    fN b₂ e * (b₁ - 1) ≤ b₁ * fD b₂ e := by
  have h1 : fN b₂ e * (b₂ - 1) ≤ b₂ * fD b₂ e := Nat.le_of_lt (f_lt_top (by omega))
  have h2 : b₂ * (b₁ - 1) ≤ b₁ * (b₂ - 1) := top_antitone hb₁ h
  have hd : 0 < b₂ - 1 := by omega
  have hstep : fN b₂ e * (b₁ - 1) * (b₂ - 1) ≤ b₁ * fD b₂ e * (b₂ - 1) := by
    calc fN b₂ e * (b₁ - 1) * (b₂ - 1)
        = fN b₂ e * (b₂ - 1) * (b₁ - 1) := by ring
      _ ≤ b₂ * fD b₂ e * (b₁ - 1) := Nat.mul_le_mul_right _ h1
      _ = b₂ * (b₁ - 1) * fD b₂ e := by ring
      _ ≤ b₁ * (b₂ - 1) * fD b₂ e := Nat.mul_le_mul_right _ h2
      _ = b₁ * fD b₂ e * (b₂ - 1) := by ring
  exact Nat.le_of_mul_le_mul_right hstep hd

private lemma pair_lt_of_ub {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ M N : ℕ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (h1 : a₁ * d₁ ≤ c₁ * b₁) (h2 : a₂ * d₂ ≤ c₂ * b₂)
    (hstrict : M * c₁ * c₂ < N * d₁ * d₂) :
    M * a₁ * a₂ < N * b₁ * b₂ := by
  have hm : (a₁ * d₁) * (a₂ * d₂) ≤ (c₁ * b₁) * (c₂ * b₂) := Nat.mul_le_mul h1 h2
  have hstep1 : M * (a₁ * a₂) * (d₁ * d₂) ≤ M * (c₁ * c₂) * (b₁ * b₂) := by
    have := Nat.mul_le_mul_left M hm; linarith
  have hbb : 0 < b₁ * b₂ := Nat.mul_pos hb₁ hb₂
  have hstep2 : M * (c₁ * c₂) * (b₁ * b₂) < N * (d₁ * d₂) * (b₁ * b₂) :=
    Nat.mul_lt_mul_of_pos_right (by linarith) hbb
  have hstep3 : M * (a₁ * a₂) * (d₁ * d₂) < N * (b₁ * b₂) * (d₁ * d₂) := by linarith
  have := Nat.lt_of_mul_lt_mul_right hstep3
  linarith

private lemma pair_gt_of_lb {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ M N : ℕ}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (h1 : c₁ * b₁ ≤ a₁ * d₁) (h2 : c₂ * b₂ ≤ a₂ * d₂)
    (hstrict : N * d₁ * d₂ < M * c₁ * c₂) :
    N * b₁ * b₂ < M * a₁ * a₂ := by
  have hm : (c₁ * b₁) * (c₂ * b₂) ≤ (a₁ * d₁) * (a₂ * d₂) := Nat.mul_le_mul h1 h2
  have hstep1 : M * (c₁ * c₂) * (b₁ * b₂) ≤ M * (a₁ * a₂) * (d₁ * d₂) := by
    have := Nat.mul_le_mul_left M hm; linarith
  have hbb : 0 < b₁ * b₂ := Nat.mul_pos hb₁ hb₂
  have hstep2 : N * (d₁ * d₂) * (b₁ * b₂) < M * (c₁ * c₂) * (b₁ * b₂) :=
    Nat.mul_lt_mul_of_pos_right (by linarith) hbb
  have hstep3 : N * (b₁ * b₂) * (d₁ * d₂) < M * (a₁ * a₂) * (d₁ * d₂) := by linarith
  have := Nat.lt_of_mul_lt_mul_right hstep3
  linarith

/-! ### Certified interval-splitting proof tree for fixed triples `(p, q, r)` -/

private inductive Tree where
  | ub
  | lb
  | si (l r : Tree)
  | sj (l r : Tree)
  | sk (l r : Tree)

private def hiN (b : ℕ) : Option ℕ → ℕ
  | none => b
  | some e => fN b e

private def hiD (b : ℕ) : Option ℕ → ℕ
  | none => b - 1
  | some e => fD b e

private def check (p q r il : ℕ) (ih : Option ℕ) (jl : ℕ) (jh : Option ℕ)
    (kl : ℕ) (kh : Option ℕ) : Tree → Bool
  | .ub => 7 * hiN p ih * hiN q jh * hiN r kh < 10 * hiD p ih * hiD q jh * hiD r kh
  | .lb => 10 * fD p il * fD q jl * fD r kl < 7 * fN p il * fN q jl * fN r kl
  | .si l t => check p q r il (some il) jl jh kl kh l && check p q r (il + 1) ih jl jh kl kh t
  | .sj l t => check p q r il ih jl (some jl) kl kh l && check p q r il ih (jl + 1) jh kl kh t
  | .sk l t => check p q r il ih jl jh kl (some kl) l && check p q r il ih jl jh (kl + 1) kh t

private lemma le_hi {b e : ℕ} (hb : 2 ≤ b) (h : Option ℕ)
    (he : ∀ u, h = some u → e ≤ u) :
    fN b e * hiD b h ≤ hiN b h * fD b e := by
  cases h with
  | none => exact Nat.le_of_lt (f_lt_top hb)
  | some u => exact f_le_f_of_le hb (he u rfl)

private lemma hiD_pos {b : ℕ} (hb : 2 ≤ b) : ∀ h : Option ℕ, 0 < hiD b h
  | none => by simp [hiD]; omega
  | some u => by simp [hiD]; exact fD_pos hb

private lemma check_sound {p q r : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r)
    (il : ℕ) (ih : Option ℕ) (jl : ℕ) (jh : Option ℕ) (kl : ℕ) (kh : Option ℕ)
    (t : Tree) (hc : check p q r il ih jl jh kl kh t = true)
    (i j k : ℕ)
    (hi1 : il ≤ i) (hi2 : ∀ u, ih = some u → i ≤ u)
    (hj1 : jl ≤ j) (hj2 : ∀ u, jh = some u → j ≤ u)
    (hk1 : kl ≤ k) (hk2 : ∀ u, kh = some u → k ≤ u) :
    7 * fN p i * fN q j * fN r k ≠ 10 * fD p i * fD q j * fD r k := by
  induction t generalizing il ih jl jh kl kh with
  | ub =>
    simp only [check, decide_eq_true_eq] at hc
    exact Nat.ne_of_lt (prod_lt_of_ub
      (fD_pos hp) (fD_pos hq) (fD_pos hr)
      (le_hi hp ih hi2) (le_hi hq jh hj2) (le_hi hr kh hk2) hc)
  | lb =>
    simp only [check, decide_eq_true_eq] at hc
    exact Nat.ne_of_gt (prod_gt_of_lb
      (fD_pos hp) (fD_pos hq) (fD_pos hr)
      (f_le_f_of_le hp hi1) (f_le_f_of_le hq hj1) (f_le_f_of_le hr hk1) hc)
  | si l t ihl ihr =>
    simp only [check, Bool.and_eq_true] at hc
    rcases hi1.eq_or_lt with rfl | hlt
    · exact ihl il (some il) jl jh kl kh hc.1 hi1 (fun u hu => by injection hu with h; omega) hj1 hj2 hk1 hk2
    · exact ihr (il + 1) ih jl jh kl kh hc.2 hlt hi2 hj1 hj2 hk1 hk2
  | sj l t ihl ihr =>
    simp only [check, Bool.and_eq_true] at hc
    rcases hj1.eq_or_lt with rfl | hlt
    · exact ihl il ih jl (some jl) kl kh hc.1 hi1 hi2 hj1 (fun u hu => by injection hu with h; omega) hk1 hk2
    · exact ihr il ih (jl + 1) jh kl kh hc.2 hi1 hi2 hlt hj2 hk1 hk2
  | sk l t ihl ihr =>
    simp only [check, Bool.and_eq_true] at hc
    rcases hk1.eq_or_lt with rfl | hlt
    · exact ihl il ih jl jh kl (some kl) hc.1 hi1 hi2 hj1 hj2 hk1 (fun u hu => by injection hu with h; omega)
    · exact ihr il ih jl jh (kl + 1) kh hc.2 hi1 hi2 hj1 hj2 hlt hk2

private lemma tree_sound (p q r : ℕ) (t : Tree)
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r)
    (hc : check p q r 2 none 2 none 2 none t = true)
    (i j k : ℕ) (hi : 2 ≤ i) (hj : 2 ≤ j) (hk : 2 ≤ k) :
    7 * fN p i * fN q j * fN r k ≠ 10 * fD p i * fD q j * fD r k :=
  check_sound hp hq hr 2 none 2 none 2 none t hc i j k hi (by simp) hj (by simp) hk (by simp)

/-! ### Case 1: `p = 5, q = 7, j = 2` -/

private lemma r_sq_add_r_add_one_not_dvd_5 (r : ℕ) : ¬ 5 ∣ r ^ 2 + r + 1 := by
  have hm : (r ^ 2 + r + 1) % 5 ≠ 0 := by
    have h0 := Nat.mod_lt r (show 0 < 5 by decide)
    have hsq : r ^ 2 % 5 = (r % 5) * (r % 5) % 5 := by
      rw [sq, Nat.mul_mod]
    have hsum : (r ^ 2 + r + 1) % 5 = ((r % 5) * (r % 5) % 5 + r % 5 + 1) % 5 := by
      omega
    rw [hsum]
    set m := r % 5
    interval_cases m <;> decide
  omega

private lemma case1_k2 (r i : ℕ) (hr2 : 2 ≤ r)
    (heq : 399 * fN 5 i * fN r 2 = 500 * fD 5 i * fD r 2) : False := by
  have hfN5 : fN 5 i + 6 = 5 * (5 ^ i + 1) := by
    unfold fN
    have h1 : 1 ≤ 5 ^ (i + 1) := Nat.one_le_pow _ _ (by decide)
    rw [pow_succ' 5 i] at h1 ⊢
    omega
  have hD5 : fD 5 i = 4 * (5 ^ i + 1) := by unfold fD; ring
  have hfNr : fN r 2 = (r - 1) * (r ^ 2 + r + 1) := by
    unfold fN
    zify [show 1 ≤ r by omega, Nat.one_le_pow 3 r (by omega)]; ring
  have hDr : fD r 2 = (r - 1) * (r ^ 2 + 1) := by unfold fD; ring
  rw [hD5, hfNr, hDr] at heq
  have hcancel : 399 * fN 5 i * (r ^ 2 + r + 1) = 2000 * (5 ^ i + 1) * (r ^ 2 + 1) := by
    have h' : 399 * fN 5 i * (r ^ 2 + r + 1) * (r - 1) =
        2000 * (5 ^ i + 1) * (r ^ 2 + 1) * (r - 1) := by linarith
    exact Nat.eq_of_mul_eq_mul_right (by omega) h'
  have hmul : 399 * (5 * (5 ^ i + 1)) * (r ^ 2 + r + 1) =
      2000 * (5 ^ i + 1) * (r ^ 2 + 1) + 2394 * (r ^ 2 + r + 1) := by
    have h1 : 399 * (fN 5 i + 6) * (r ^ 2 + r + 1) =
        399 * fN 5 i * (r ^ 2 + r + 1) + 2394 * (r ^ 2 + r + 1) := by ring
    rw [← hfN5, h1, hcancel]
  have hdvd : 5 ∣ 2394 * (r ^ 2 + r + 1) := by
    have hle : 400 * (5 ^ i + 1) * (r ^ 2 + 1) ≤ 399 * (5 ^ i + 1) * (r ^ 2 + r + 1) := by
      zify at hmul ⊢
      nlinarith
    refine ⟨399 * (5 ^ i + 1) * (r ^ 2 + r + 1) - 400 * (5 ^ i + 1) * (r ^ 2 + 1), ?_⟩
    zify [hle] at hmul ⊢
    linarith
  have h5r : 5 ∣ r ^ 2 + r + 1 :=
    (Nat.Prime.dvd_mul (by decide : Nat.Prime 5)).mp hdvd |>.resolve_left (by decide)
  exact r_sq_add_r_add_one_not_dvd_5 r h5r

private lemma case1_pair_gt {r rmax i i₀ k : ℕ}
    (hr2 : 2 ≤ r) (hrmax : r ≤ rmax) (hi : i₀ ≤ i) (hk : 3 ≤ k)
    (hstrict : 500 * fD 5 i₀ * fD rmax 3 < 399 * fN 5 i₀ * fN rmax 3) :
    500 * fD 5 i * fD r k ≠ 399 * fN 5 i * fN r k := by
  have h1 : fN 5 i₀ * fD 5 i ≤ fN 5 i * fD 5 i₀ := f_le_f_of_le (by decide) hi
  have h2a : fN rmax 3 * fD r 3 ≤ fN r 3 * fD rmax 3 := f3_antitone hr2 hrmax
  have h2b : fN r 3 * fD r k ≤ fN r k * fD r 3 := f_le_f_of_le hr2 hk
  have h2 : fN rmax 3 * fD r k ≤ fN r k * fD rmax 3 := by
    have hd : 0 < fD r 3 := fD_pos hr2
    have hstep : fN rmax 3 * fD r k * fD r 3 ≤ fN r k * fD rmax 3 * fD r 3 := by
      calc fN rmax 3 * fD r k * fD r 3
          = (fN rmax 3 * fD r 3) * fD r k := by ring
        _ ≤ (fN r 3 * fD rmax 3) * fD r k := Nat.mul_le_mul_right _ h2a
        _ = (fN r 3 * fD r k) * fD rmax 3 := by ring
        _ ≤ (fN r k * fD r 3) * fD rmax 3 := Nat.mul_le_mul_right _ h2b
        _ = fN r k * fD rmax 3 * fD r 3 := by ring
    exact Nat.le_of_mul_le_mul_right hstep hd
  exact Nat.ne_of_lt (pair_gt_of_lb
    (fD_pos (by decide)) (fD_pos hr2)
    h1 h2 hstrict)

private lemma case1_rmax {r i k : ℕ} (hr : 2 ≤ r)
    (heq : 399 * fN 5 i * fN r k = 500 * fD 5 i * fD r k)
    (i₀ rmax : ℕ) (hi : i = i₀) (hrmax : 2 ≤ rmax)
    (hstrict : 399 * fN 5 i₀ * rmax ≤ 500 * fD 5 i₀ * (rmax - 1)) :
    r < rmax := by
  by_contra hge
  push Not at hge
  subst i
  have h2 : fN r k * (rmax - 1) < rmax * fD r k := by
    have ha := f_lt_top (b := r) (e := k) hr
    have hb := top_antitone hrmax hge
    have hstep : fN r k * (rmax - 1) * (r - 1) < rmax * fD r k * (r - 1) := by
      calc fN r k * (rmax - 1) * (r - 1)
          = fN r k * (r - 1) * (rmax - 1) := by ring
        _ < r * fD r k * (rmax - 1) := Nat.mul_lt_mul_of_pos_right ha (by omega)
        _ = r * (rmax - 1) * fD r k := by ring
        _ ≤ rmax * (r - 1) * fD r k := Nat.mul_le_mul_right _ hb
        _ = rmax * fD r k * (r - 1) := by ring
    exact Nat.lt_of_mul_lt_mul_right hstep
  have hm' : 399 * fN 5 i₀ * fN r k * (rmax - 1) < 399 * fN 5 i₀ * rmax * fD r k := by
    have hpos : 0 < 399 * fN 5 i₀ := Nat.mul_pos (by decide) (fN_pos (by decide))
    have := Nat.mul_lt_mul_of_pos_left h2 hpos
    linarith
  have hlt : 399 * fN 5 i₀ * rmax * fD r k ≤ 500 * fD 5 i₀ * (rmax - 1) * fD r k :=
    Nat.mul_le_mul_right _ hstrict
  have heq' : 399 * fN 5 i₀ * fN r k * (rmax - 1) = 500 * fD 5 i₀ * (rmax - 1) * fD r k := by
    linarith [congrArg (· * (rmax - 1)) heq]
  linarith

/-! ### Case 2: `p = 5, q = 7, i = 2` -/

private lemma no_dvd_case2_k2 (r : ℕ) (hr2 : 2 ≤ r)
    (hnd : ¬ (1519 * r - 41 * r ^ 2 - 41) ∣ 1736 * (r ^ 2 + r + 1))
    (j : ℕ) (heq : 217 * fN 7 j * fN r 2 = 260 * fD 7 j * fD r 2) : False := by
  have hfN7 : fN 7 j + 8 = 7 * (7 ^ j + 1) := by
    unfold fN
    have h1 : 1 ≤ 7 ^ (j + 1) := Nat.one_le_pow _ _ (by decide)
    rw [pow_succ' 7 j] at h1 ⊢
    omega
  have hD7 : fD 7 j = 6 * (7 ^ j + 1) := by unfold fD; ring
  have hfNr : fN r 2 = (r - 1) * (r ^ 2 + r + 1) := by
    unfold fN
    zify [show 1 ≤ r by omega, Nat.one_le_pow 3 r (by omega)]; ring
  have hDr : fD r 2 = (r - 1) * (r ^ 2 + 1) := by unfold fD; ring
  rw [hD7, hfNr, hDr] at heq
  have hcancel : 217 * fN 7 j * (r ^ 2 + r + 1) = 1560 * (7 ^ j + 1) * (r ^ 2 + 1) := by
    have h' : 217 * fN 7 j * (r ^ 2 + r + 1) * (r - 1) =
        1560 * (7 ^ j + 1) * (r ^ 2 + 1) * (r - 1) := by linarith
    exact Nat.eq_of_mul_eq_mul_right (by omega) h'
  have hmul : 217 * (7 * (7 ^ j + 1)) * (r ^ 2 + r + 1) =
      1560 * (7 ^ j + 1) * (r ^ 2 + 1) + 1736 * (r ^ 2 + r + 1) := by
    have h1' : 217 * (fN 7 j + 8) * (r ^ 2 + r + 1) =
        217 * fN 7 j * (r ^ 2 + r + 1) + 1736 * (r ^ 2 + r + 1) := by ring
    rw [← hfN7, h1', hcancel]
  have hpos : 41 * r ^ 2 + 41 ≤ 1519 * r := by
    have h1 : 1560 * (r ^ 2 + 1) * (7 ^ j + 1) ≤ 1519 * (r ^ 2 + r + 1) * (7 ^ j + 1) := by
      zify at hmul ⊢
      nlinarith
    have h'' := Nat.le_of_mul_le_mul_right h1 (by positivity)
    omega
  have hdiv_eq : (7 ^ j + 1) * (1519 * r - 41 * r ^ 2 - 41) = 1736 * (r ^ 2 + r + 1) := by
    zify [show 41 * r ^ 2 ≤ 1519 * r by omega, show 41 ≤ 1519 * r - 41 * r ^ 2 by omega]
    have hmz : (217 : ℤ) * (7 * ((7 : ℤ) ^ j + 1)) * ((r : ℤ) ^ 2 + r + 1) =
        1560 * ((7 : ℤ) ^ j + 1) * ((r : ℤ) ^ 2 + 1) + 1736 * ((r : ℤ) ^ 2 + r + 1) := by
      exact_mod_cast hmul
    linarith
  exact hnd ⟨7 ^ j + 1, by linarith⟩

private lemma case2_pair_gt {r rmax j j₀ k : ℕ}
    (hr2 : 2 ≤ r) (hrmax : r ≤ rmax) (hj : j₀ ≤ j) (hk : 3 ≤ k)
    (hstrict : 260 * fD 7 j₀ * fD rmax 3 < 217 * fN 7 j₀ * fN rmax 3) :
    260 * fD 7 j * fD r k ≠ 217 * fN 7 j * fN r k := by
  have h1 : fN 7 j₀ * fD 7 j ≤ fN 7 j * fD 7 j₀ := f_le_f_of_le (by decide) hj
  have h2a : fN rmax 3 * fD r 3 ≤ fN r 3 * fD rmax 3 := f3_antitone hr2 hrmax
  have h2b : fN r 3 * fD r k ≤ fN r k * fD r 3 := f_le_f_of_le hr2 hk
  have h2 : fN rmax 3 * fD r k ≤ fN r k * fD rmax 3 := by
    have hd : 0 < fD r 3 := fD_pos hr2
    have hstep : fN rmax 3 * fD r k * fD r 3 ≤ fN r k * fD rmax 3 * fD r 3 := by
      calc fN rmax 3 * fD r k * fD r 3
          = (fN rmax 3 * fD r 3) * fD r k := by ring
        _ ≤ (fN r 3 * fD rmax 3) * fD r k := Nat.mul_le_mul_right _ h2a
        _ = (fN r 3 * fD r k) * fD rmax 3 := by ring
        _ ≤ (fN r k * fD r 3) * fD rmax 3 := Nat.mul_le_mul_right _ h2b
        _ = fN r k * fD rmax 3 * fD r 3 := by ring
    exact Nat.le_of_mul_le_mul_right hstep hd
  exact Nat.ne_of_lt (pair_gt_of_lb
    (fD_pos (by decide)) (fD_pos hr2)
    h1 h2 hstrict)

private lemma case2_rmax {r j k : ℕ} (hr : 2 ≤ r)
    (heq : 217 * fN 7 j * fN r k = 260 * fD 7 j * fD r k)
    (j₀ rmax : ℕ) (hj : j = j₀) (hrmax : 2 ≤ rmax)
    (hstrict : 217 * fN 7 j₀ * rmax ≤ 260 * fD 7 j₀ * (rmax - 1)) :
    r < rmax := by
  by_contra hge
  push Not at hge
  subst j
  have h2 : fN r k * (rmax - 1) < rmax * fD r k := by
    have ha := f_lt_top (b := r) (e := k) hr
    have hb := top_antitone hrmax hge
    have hstep : fN r k * (rmax - 1) * (r - 1) < rmax * fD r k * (r - 1) := by
      calc fN r k * (rmax - 1) * (r - 1)
          = fN r k * (r - 1) * (rmax - 1) := by ring
        _ < r * fD r k * (rmax - 1) := Nat.mul_lt_mul_of_pos_right ha (by omega)
        _ = r * (rmax - 1) * fD r k := by ring
        _ ≤ rmax * (r - 1) * fD r k := Nat.mul_le_mul_right _ hb
        _ = rmax * fD r k * (r - 1) := by ring
    exact Nat.lt_of_mul_lt_mul_right hstep
  have hm' : 217 * fN 7 j₀ * fN r k * (rmax - 1) < 217 * fN 7 j₀ * rmax * fD r k := by
    have hpos : 0 < 217 * fN 7 j₀ := Nat.mul_pos (by decide) (fN_pos (by decide))
    have := Nat.mul_lt_mul_of_pos_left h2 hpos
    linarith
  have hlt : 217 * fN 7 j₀ * rmax * fD r k ≤ 260 * fD 7 j₀ * (rmax - 1) * fD r k :=
    Nat.mul_le_mul_right _ hstrict
  have heq' : 217 * fN 7 j₀ * fN r k * (rmax - 1) = 260 * fD 7 j₀ * (rmax - 1) * fD r k := by
    linarith [congrArg (· * (rmax - 1)) heq]
  linarith

private lemma kill_case_p5_q7_j2 {r i k : ℕ} (hr9 : 9 ≤ r) (hro : Odd r)
    (hi : 2 ≤ i) (hk : 2 ≤ k)
    (heq : 7 * fN 5 i * fN 7 2 * fN r k = 10 * fD 5 i * fD 7 2 * fD r k) : False := by
  have hred : 399 * fN 5 i * fN r k = 500 * fD 5 i * fD r k := by
    have h1 : fN 7 2 = 342 := by decide
    have h2 : fD 7 2 = 300 := by decide
    rw [h1, h2] at heq
    linarith
  have hr_le : r ≤ 399 := by
    by_contra hgt
    have h401 : 401 ≤ r := by obtain ⟨rm, hrm⟩ := hro; omega
    have hlt : 399 * fN 5 i * fN r k < 500 * fD 5 i * fD r k := pair_lt_of_ub
      (fD_pos (by decide : 2 ≤ 5)) (fD_pos (by omega : 2 ≤ r))
      (Nat.le_of_lt (f_lt_top (b := 5) (e := i) (by decide)))
      (f_le_top_of_le (b₁ := 401) (by decide) h401)
      (by decide)
    linarith
  rcases hk.eq_or_lt with rfl | hk3
  · exact case1_k2 r i (by omega) hred
  · obtain ⟨rm, hrm⟩ := hro
    by_cases hi8 : 8 ≤ i
    · exact case1_pair_gt (by omega) hr_le hi8 hk3 (by decide) hred.symm
    · interval_cases i
      · have hlt := case1_rmax (by omega) hred 2 21 rfl (by decide) (by decide)
        exact case1_pair_gt (by omega) (show r ≤ 19 by omega) le_rfl hk3 (by decide) hred.symm
      · have hlt := case1_rmax (by omega) hred 3 84 rfl (by decide) (by decide)
        exact case1_pair_gt (by omega) (show r ≤ 83 by omega) le_rfl hk3 (by decide) hred.symm
      · have hlt := case1_rmax (by omega) hred 4 227 rfl (by decide) (by decide)
        exact case1_pair_gt (by omega) (show r ≤ 225 by omega) le_rfl hk3 (by decide) hred.symm
      · have hlt := case1_rmax (by omega) hred 5 347 rfl (by decide) (by decide)
        exact case1_pair_gt (by omega) (show r ≤ 345 by omega) le_rfl hk3 (by decide) hred.symm
      · have hlt := case1_rmax (by omega) hred 6 389 rfl (by decide) (by decide)
        exact case1_pair_gt (by omega) (show r ≤ 387 by omega) le_rfl hk3 (by decide) hred.symm
      · have hlt := case1_rmax (by omega) hred 7 398 rfl (by decide) (by decide)
        exact case1_pair_gt (by omega) (show r ≤ 397 by omega) le_rfl hk3 (by decide) hred.symm

private lemma kill_case_p5_q7_i2 {r j k : ℕ} (hr9 : 9 ≤ r) (hro : Odd r)
    (hj : 2 ≤ j) (hk : 2 ≤ k)
    (heq : 7 * fN 5 2 * fN 7 j * fN r k = 10 * fD 5 2 * fD 7 j * fD r k) : False := by
  have hred : 217 * fN 7 j * fN r k = 260 * fD 7 j * fD r k := by
    have h1 : fN 5 2 = 124 := by decide
    have h2 : fD 5 2 = 104 := by decide
    rw [h1, h2] at heq
    linarith
  have hr_le : r ≤ 37 := by
    by_contra hgt
    have h39 : 39 ≤ r := by obtain ⟨rm, hrm⟩ := hro; omega
    have hlt : 217 * fN 7 j * fN r k < 260 * fD 7 j * fD r k := pair_lt_of_ub
      (fD_pos (by decide : 2 ≤ 7)) (fD_pos (by omega : 2 ≤ r))
      (Nat.le_of_lt (f_lt_top (b := 7) (e := j) (by decide)))
      (f_le_top_of_le (b₁ := 39) (by decide) h39)
      (by decide)
    linarith
  rcases hk.eq_or_lt with rfl | hk3
  · obtain ⟨rm, hrm⟩ := hro
    have hmem : r ∈ ({9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    fin_cases hmem
    · exact no_dvd_case2_k2 9 (by decide) (by norm_num) j hred
    · exact no_dvd_case2_k2 11 (by decide) (by norm_num) j hred
    · exact no_dvd_case2_k2 13 (by decide) (by norm_num) j hred
    · exact no_dvd_case2_k2 15 (by decide) (by norm_num) j hred
    · exact no_dvd_case2_k2 17 (by decide) (by norm_num) j hred
    · exact no_dvd_case2_k2 19 (by decide) (by norm_num) j hred
    · exact no_dvd_case2_k2 21 (by decide) (by norm_num) j hred
    · exact no_dvd_case2_k2 23 (by decide) (by norm_num) j hred
    · exact no_dvd_case2_k2 25 (by decide) (by norm_num) j hred
    · exact no_dvd_case2_k2 27 (by decide) (by norm_num) j hred
    · exact no_dvd_case2_k2 29 (by decide) (by norm_num) j hred
    · exact no_dvd_case2_k2 31 (by decide) (by norm_num) j hred
    · exact no_dvd_case2_k2 33 (by decide) (by norm_num) j hred
    · exact no_dvd_case2_k2 35 (by decide) (by norm_num) j hred
    · exact no_dvd_case2_k2 37 (by decide) (by norm_num) j hred
  · obtain ⟨rm, hrm⟩ := hro
    by_cases hj4 : 4 ≤ j
    · exact case2_pair_gt (by omega) hr_le hj4 hk3 (by decide) hred.symm
    · interval_cases j
      · have hlt := case2_rmax (by omega) hred 2 21 rfl (by decide) (by decide)
        exact case2_pair_gt (by omega) (show r ≤ 19 by omega) le_rfl hk3 (by decide) hred.symm
      · have hlt := case2_rmax (by omega) hred 3 34 rfl (by decide) (by decide)
        exact case2_pair_gt (by omega) (show r ≤ 33 by omega) le_rfl hk3 (by decide) hred.symm

/-! ### Finite triple dispatchers -/

private lemma kill_p7_q9 (r i j k : ℕ) (hr11 : 11 ≤ r) (hro : Odd r)
    (hi : 2 ≤ i) (hj : 2 ≤ j) (hk : 2 ≤ k) :
    7 * fN 7 i * fN 9 j * fN r k ≠ 10 * fD 7 i * fD 9 j * fD r k := by
  by_cases hgt : 13 ≤ r
  · exact Nat.ne_of_lt (prod_lt_of_ub
      (fD_pos (by decide : 2 ≤ 7)) (fD_pos (by decide : 2 ≤ 9)) (fD_pos (by omega : 2 ≤ r))
      (Nat.le_of_lt (f_lt_top (b := 7) (e := i) (by decide)))
      (Nat.le_of_lt (f_lt_top (b := 9) (e := j) (by decide)))
      (f_le_top_of_le (b₁ := 13) (by decide) hgt)
      (by decide))
  · have hr11_eq : r = 11 := by obtain ⟨m, hm⟩ := hro; omega
    subst r
    exact tree_sound 7 9 11 (.si (.ub) (.sj (.ub) (.sk (.si (.ub) (.sj (.si (.ub) (.si (.ub) (.lb))) (.lb))) (.lb)))) (by decide) (by decide) (by decide) (by decide) i j k hi hj hk

private lemma kill_p5_q9 (r i j k : ℕ) (hr11 : 11 ≤ r) (hro : Odd r)
    (hi : 2 ≤ i) (hj : 2 ≤ j) (hk : 2 ≤ k) :
    7 * fN 5 i * fN 9 j * fN r k ≠ 10 * fD 5 i * fD 9 j * fD r k := by
  by_cases hgt : 65 ≤ r
  · exact Nat.ne_of_lt (prod_lt_of_ub
      (fD_pos (by decide : 2 ≤ 5)) (fD_pos (by decide : 2 ≤ 9)) (fD_pos (by omega : 2 ≤ r))
      (Nat.le_of_lt (f_lt_top (b := 5) (e := i) (by decide)))
      (Nat.le_of_lt (f_lt_top (b := 9) (e := j) (by decide)))
      (f_le_top_of_le (b₁ := 65) (by decide) hgt)
      (by decide))
  · obtain ⟨m, hm⟩ := hro
    have hmem : r ∈ ({11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61, 63} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    fin_cases hmem
    · exact tree_sound 5 9 11 (.lb) (by decide) (by decide) (by decide) (by decide) i j k hi hj hk
    · exact tree_sound 5 9 13 (.si (.sj (.sk (.ub) (.lb)) (.lb)) (.lb)) (by decide) (by decide) (by decide) (by decide) i j k hi hj hk
    · exact tree_sound 5 9 15 (.si (.sj (.ub) (.sk (.sj (.ub) (.lb)) (.lb))) (.lb)) (by decide) (by decide) (by decide) (by decide) i j k hi hj hk
    · exact tree_sound 5 9 17 (.si (.ub) (.lb)) (by decide) (by decide) (by decide) (by decide) i j k hi hj hk
    · exact tree_sound 5 9 19 (.si (.ub) (.lb)) (by decide) (by decide) (by decide) (by decide) i j k hi hj hk
    · exact tree_sound 5 9 21 (.si (.ub) (.lb)) (by decide) (by decide) (by decide) (by decide) i j k hi hj hk
    · exact tree_sound 5 9 23 (.si (.ub) (.lb)) (by decide) (by decide) (by decide) (by decide) i j k hi hj hk
    · exact tree_sound 5 9 25 (.si (.ub) (.lb)) (by decide) (by decide) (by decide) (by decide) i j k hi hj hk
    · exact tree_sound 5 9 27 (.si (.ub) (.sj (.si (.ub) (.lb)) (.lb))) (by decide) (by decide) (by decide) (by decide) i j k hi hj hk
    · exact tree_sound 5 9 29 (.si (.ub) (.sj (.si (.ub) (.lb)) (.lb))) (by decide) (by decide) (by decide) (by decide) i j k hi hj hk
    · exact tree_sound 5 9 31 (.si (.ub) (.sj (.si (.ub) (.lb)) (.lb))) (by decide) (by decide) (by decide) (by decide) i j k hi hj hk
    · exact tree_sound 5 9 33 (.si (.ub) (.sj (.si (.ub) (.si (.ub) (.lb))) (.lb))) (by decide) (by decide) (by decide) (by decide) i j k hi hj hk
    · exact tree_sound 5 9 35 (.si (.ub) (.sj (.ub) (.lb))) (by decide) (by decide) (by decide) (by decide) i j k hi hj hk
    · exact tree_sound 5 9 37 (.si (.ub) (.sj (.ub) (.si (.sj (.sk (.ub) (.lb)) (.lb)) (.lb)))) (by decide) (by decide) (by decide) (by decide) i j k hi hj hk
    · exact tree_sound 5 9 39 (.si (.ub) (.sj (.ub) (.si (.sj (.ub) (.sk (.ub) (.lb))) (.lb)))) (by decide) (by decide) (by decide) (by decide) i j k hi hj hk
    · exact tree_sound 5 9 41 (.si (.ub) (.sj (.ub) (.si (.ub) (.lb)))) (by decide) (by decide) (by decide) (by decide) i j k hi hj hk
    · exact tree_sound 5 9 43 (.si (.ub) (.sj (.ub) (.si (.ub) (.lb)))) (by decide) (by decide) (by decide) (by decide) i j k hi hj hk
    · exact tree_sound 5 9 45 (.si (.ub) (.sj (.ub) (.si (.ub) (.lb)))) (by decide) (by decide) (by decide) (by decide) i j k hi hj hk
    · exact tree_sound 5 9 47 (.si (.ub) (.sj (.ub) (.si (.ub) (.lb)))) (by decide) (by decide) (by decide) (by decide) i j k hi hj hk
    · exact tree_sound 5 9 49 (.si (.ub) (.sj (.ub) (.si (.ub) (.lb)))) (by decide) (by decide) (by decide) (by decide) i j k hi hj hk
    · exact tree_sound 5 9 51 (.si (.ub) (.sj (.ub) (.si (.ub) (.lb)))) (by decide) (by decide) (by decide) (by decide) i j k hi hj hk
    · exact tree_sound 5 9 53 (.si (.ub) (.sj (.ub) (.si (.ub) (.si (.sj (.ub) (.lb)) (.lb))))) (by decide) (by decide) (by decide) (by decide) i j k hi hj hk
    · exact tree_sound 5 9 55 (.si (.ub) (.sj (.ub) (.si (.ub) (.si (.sj (.ub) (.lb)) (.lb))))) (by decide) (by decide) (by decide) (by decide) i j k hi hj hk
    · exact tree_sound 5 9 57 (.si (.ub) (.sj (.ub) (.si (.ub) (.si (.sj (.ub) (.sk (.ub) (.sj (.ub) (.lb)))) (.sj (.si (.sk (.ub) (.lb)) (.lb)) (.lb)))))) (by decide) (by decide) (by decide) (by decide) i j k hi hj hk
    · exact tree_sound 5 9 59 (.si (.ub) (.sj (.ub) (.si (.ub) (.si (.ub) (.sj (.ub) (.lb)))))) (by decide) (by decide) (by decide) (by decide) i j k hi hj hk
    · exact tree_sound 5 9 61 (.si (.ub) (.sj (.ub) (.si (.ub) (.si (.ub) (.sj (.ub) (.si (.sk (.sj (.ub) (.lb)) (.lb)) (.lb))))))) (by decide) (by decide) (by decide) (by decide) i j k hi hj hk
    · exact tree_sound 5 9 63 (.si (.ub) (.sj (.ub) (.si (.ub) (.si (.ub) (.sj (.ub) (.si (.ub) (.sk (.ub) (.lb)))))))) (by decide) (by decide) (by decide) (by decide) i j k hi hj hk

private lemma kill_p5_q11 (r i j k : ℕ) (hr13 : 13 ≤ r) (hro : Odd r)
    (hi : 2 ≤ i) (hj : 2 ≤ j) (hk : 2 ≤ k) :
    7 * fN 5 i * fN 11 j * fN r k ≠ 10 * fD 5 i * fD 11 j * fD r k := by
  by_cases hgt : 27 ≤ r
  · exact Nat.ne_of_lt (prod_lt_of_ub
      (fD_pos (by decide : 2 ≤ 5)) (fD_pos (by decide : 2 ≤ 11)) (fD_pos (by omega : 2 ≤ r))
      (Nat.le_of_lt (f_lt_top (b := 5) (e := i) (by decide)))
      (Nat.le_of_lt (f_lt_top (b := 11) (e := j) (by decide)))
      (f_le_top_of_le (b₁ := 27) (by decide) hgt)
      (by decide))
  · obtain ⟨m, hm⟩ := hro
    have hmem : r ∈ ({13, 15, 17, 19, 21, 23, 25} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    fin_cases hmem
    · exact tree_sound 5 11 13 (.si (.ub) (.lb)) (by decide) (by decide) (by decide) (by decide) i j k hi hj hk
    · exact tree_sound 5 11 15 (.si (.ub) (.lb)) (by decide) (by decide) (by decide) (by decide) i j k hi hj hk
    · exact tree_sound 5 11 17 (.si (.ub) (.lb)) (by decide) (by decide) (by decide) (by decide) i j k hi hj hk
    · exact tree_sound 5 11 19 (.si (.ub) (.si (.sj (.ub) (.lb)) (.lb))) (by decide) (by decide) (by decide) (by decide) i j k hi hj hk
    · exact tree_sound 5 11 21 (.si (.ub) (.si (.sj (.ub) (.sk (.ub) (.lb))) (.sj (.sk (.ub) (.si (.ub) (.lb))) (.lb)))) (by decide) (by decide) (by decide) (by decide) i j k hi hj hk
    · exact tree_sound 5 11 23 (.si (.ub) (.si (.ub) (.sj (.ub) (.lb)))) (by decide) (by decide) (by decide) (by decide) i j k hi hj hk
    · exact tree_sound 5 11 25 (.si (.ub) (.si (.ub) (.sj (.ub) (.si (.sk (.ub) (.sj (.ub) (.lb))) (.sk (.sj (.si (.ub) (.lb)) (.lb)) (.lb)))))) (by decide) (by decide) (by decide) (by decide) i j k hi hj hk

private lemma kill_p5_q13 (r i j k : ℕ) (hr15 : 15 ≤ r) (hro : Odd r)
    (hi : 2 ≤ i) (hj : 2 ≤ j) (hk : 2 ≤ k) :
    7 * fN 5 i * fN 13 j * fN r k ≠ 10 * fD 5 i * fD 13 j * fD r k := by
  by_cases hgt : 21 ≤ r
  · exact Nat.ne_of_lt (prod_lt_of_ub
      (fD_pos (by decide : 2 ≤ 5)) (fD_pos (by decide : 2 ≤ 13)) (fD_pos (by omega : 2 ≤ r))
      (Nat.le_of_lt (f_lt_top (b := 5) (e := i) (by decide)))
      (Nat.le_of_lt (f_lt_top (b := 13) (e := j) (by decide)))
      (f_le_top_of_le (b₁ := 21) (by decide) hgt)
      (by decide))
  · obtain ⟨m, hm⟩ := hro
    have hmem : r ∈ ({15, 17, 19} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    fin_cases hmem
    · exact tree_sound 5 13 15 (.si (.ub) (.si (.sj (.ub) (.lb)) (.lb))) (by decide) (by decide) (by decide) (by decide) i j k hi hj hk
    · exact tree_sound 5 13 17 (.si (.ub) (.si (.ub) (.sj (.sk (.ub) (.si (.ub) (.lb))) (.lb)))) (by decide) (by decide) (by decide) (by decide) i j k hi hj hk
    · exact tree_sound 5 13 19 (.si (.ub) (.si (.ub) (.sj (.ub) (.sk (.ub) (.si (.ub) (.sj (.si (.ub) (.sk (.ub) (.lb))) (.lb))))))) (by decide) (by decide) (by decide) (by decide) i j k hi hj hk

end OMA.SolOeisA63880_3Base_H1

open OMA.SolOeisA63880_3Base_H1 in
theorem OMA.solution : OMA.R_OeisA63880_unique_primitive_108_R1_H2_R1_H3_R2.H1 := by
  intro p q r i j k hp hpq hqr hpo hqo hro hi hj hk heq
  change 7 * fN p i * fN q j * fN r k = 10 * fD p i * fD q j * fD r k at heq
  by_cases hp9 : 9 ≤ p
  · have hlt : 7 * fN p i * fN q j * fN r k < 10 * fD p i * fD q j * fD r k := prod_lt_of_ub
      (fD_pos (by omega : 2 ≤ p)) (fD_pos (by omega : 2 ≤ q)) (fD_pos (by omega : 2 ≤ r))
      (f_le_top_of_le (b₁ := 9) (by decide) hp9)
      (f_le_top_of_le (b₁ := 11) (by decide) (by obtain ⟨a, ha⟩ := hpo; obtain ⟨b, hb⟩ := hqo; omega))
      (f_le_top_of_le (b₁ := 13) (by decide) (by obtain ⟨a, ha⟩ := hpo; obtain ⟨b, hb⟩ := hqo; obtain ⟨c, hc⟩ := hro; omega))
      (by decide)
    omega
  · have hp_cases : p = 5 ∨ p = 7 := by obtain ⟨a, ha⟩ := hpo; omega
    rcases hp_cases with rfl | rfl
    · by_cases hq15 : 15 ≤ q
      · have hlt : 7 * fN 5 i * fN q j * fN r k < 10 * fD 5 i * fD q j * fD r k := prod_lt_of_ub
          (fD_pos (by decide : 2 ≤ 5)) (fD_pos (by omega : 2 ≤ q)) (fD_pos (by omega : 2 ≤ r))
          (Nat.le_of_lt (f_lt_top (b := 5) (e := i) (by decide)))
          (f_le_top_of_le (b₁ := 15) (by decide) hq15)
          (f_le_top_of_le (b₁ := 17) (by decide) (by obtain ⟨b, hb⟩ := hqo; obtain ⟨c, hc⟩ := hro; omega))
          (by decide)
        omega
      · have hq_cases : q = 7 ∨ q = 9 ∨ q = 11 ∨ q = 13 := by obtain ⟨b, hb⟩ := hqo; omega
        rcases hq_cases with rfl | rfl | rfl | rfl
        · have hr9 : 9 ≤ r := by obtain ⟨c, hc⟩ := hro; omega
          rcases hi.eq_or_lt with rfl | hi3
          · exact kill_case_p5_q7_i2 hr9 hro hj hk heq
          · rcases hj.eq_or_lt with rfl | hj3
            · exact kill_case_p5_q7_j2 hr9 hro hi hk heq
            · have hgt : 10 * fD 5 i * fD 7 j * fD r k < 7 * fN 5 i * fN 7 j * fN r k := prod_gt_of_lb
                (fD_pos (by decide : 2 ≤ 5)) (fD_pos (by decide : 2 ≤ 7)) (fD_pos (by omega : 2 ≤ r))
                (f_le_f_of_le (by decide) hi3)
                (f_le_f_of_le (by decide) hj3)
                (by rw [one_mul, mul_one]; exact fD_le_fN (by omega : 2 ≤ r) (by omega : 1 ≤ k))
                (by decide)
              omega
        · exact kill_p5_q9 r i j k (by obtain ⟨c, hc⟩ := hro; omega) hro hi hj hk heq
        · exact kill_p5_q11 r i j k (by obtain ⟨c, hc⟩ := hro; omega) hro hi hj hk heq
        · exact kill_p5_q13 r i j k (by obtain ⟨c, hc⟩ := hro; omega) hro hi hj hk heq
    · by_cases hq11 : 11 ≤ q
      · have hlt : 7 * fN 7 i * fN q j * fN r k < 10 * fD 7 i * fD q j * fD r k := prod_lt_of_ub
          (fD_pos (by decide : 2 ≤ 7)) (fD_pos (by omega : 2 ≤ q)) (fD_pos (by omega : 2 ≤ r))
          (Nat.le_of_lt (f_lt_top (b := 7) (e := i) (by decide)))
          (f_le_top_of_le (b₁ := 11) (by decide) hq11)
          (f_le_top_of_le (b₁ := 13) (by decide) (by obtain ⟨b, hb⟩ := hqo; obtain ⟨c, hc⟩ := hro; omega))
          (by decide)
        omega
      · have hq9 : q = 9 := by obtain ⟨b, hb⟩ := hqo; omega
        subst q
        exact kill_p7_q9 r i j k (by obtain ⟨c, hc⟩ := hro; omega) hro hi hj hk heq
