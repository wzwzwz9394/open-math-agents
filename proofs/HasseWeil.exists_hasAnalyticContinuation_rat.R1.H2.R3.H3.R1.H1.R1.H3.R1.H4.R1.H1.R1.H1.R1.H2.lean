import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1
import Mathlib

namespace OMA.P_HasseWeil_QuadraticTwist

open WeierstrassCurve
open scoped Classical

private lemma card_points_eq_one_add_eq {q : ℕ} [Fact q.Prime]
    (E : WeierstrassCurve (ZMod q)) (hΔ : E.Δ ≠ 0) :
    (Nat.card E.toAffine.Point : ℤ) =
      1 + ((Finset.univ.filter fun xy : ZMod q × ZMod q => E.toAffine.Equation xy.1 xy.2).card : ℤ) := by
  classical
  have hcard1 : Nat.card E.toAffine.Point =
      1 + Nat.card {xy : ZMod q × ZMod q // E.toAffine.Nonsingular xy.1 xy.2} := by
    rw [Nat.card_congr E.toAffine.nonsingularPointEquiv]
    change Nat.card (Option {xy : ZMod q × ZMod q // E.toAffine.Nonsingular xy.1 xy.2}) = _
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_option]
    omega
  have hns : ∀ xy : ZMod q × ZMod q, E.toAffine.Nonsingular xy.1 xy.2 ↔ E.toAffine.Equation xy.1 xy.2 :=
    fun xy => (E.toAffine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).symm
  have hcard2 : Nat.card {xy : ZMod q × ZMod q // E.toAffine.Nonsingular xy.1 xy.2} =
      (Finset.univ.filter fun xy : ZMod q × ZMod q => E.toAffine.Equation xy.1 xy.2).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext xy
    simp [hns]
  rw [hcard1, hcard2]
  push_cast
  ring

private lemma card_sq_eq_legendre {q : ℕ} [Fact q.Prime] (hq2 : q ≠ 2) (a : ℤ) :
    ((Finset.univ.filter fun Y : ZMod q => Y ^ 2 = (a : ZMod q)).card : ℤ) =
      1 + (legendreSym q a : ℤ) := by
  classical
  have hq : q.Prime := Fact.out
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h2
    have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h2
    have hle : q ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    have h2le : 2 ≤ q := hq.two_le
    omega
  by_cases ha0 : (a : ZMod q) = 0
  · have hleg : legendreSym q a = 0 := (legendreSym.eq_zero_iff q a).mpr ha0
    have hfilt : Finset.univ.filter (fun Y : ZMod q => Y ^ 2 = (a : ZMod q)) = {0} := by
      ext Y
      simp [ha0]
    rw [hfilt, Finset.card_singleton, hleg]
    norm_num
  · by_cases hsq : IsSquare (a : ZMod q)
    · have hleg : legendreSym q a = 1 := (legendreSym.eq_one_iff q ha0).mpr hsq
      obtain ⟨y₀, hy₀⟩ := hsq
      have hy₀_ne : y₀ ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hy₀
        exact ha0 hy₀
      have hne_neg : y₀ ≠ -y₀ := by
        intro heq
        have h2y : (2 : ZMod q) * y₀ = 0 := by
          linear_combination heq
        exact (mul_eq_zero.mp h2y).elim h2ne hy₀_ne
      have hfilt : Finset.univ.filter (fun Y : ZMod q => Y ^ 2 = (a : ZMod q)) = {y₀, -y₀} := by
        ext Y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        rw [hy₀, ← sq, sq_eq_sq_iff_eq_or_eq_neg]
      rw [hfilt, Finset.card_pair hne_neg, hleg]
      norm_num
    · have hleg : legendreSym q a = -1 := (legendreSym.eq_neg_one_iff q).mpr hsq
      have hfilt : Finset.univ.filter (fun Y : ZMod q => Y ^ 2 = (a : ZMod q)) = ∅ := by
        ext Y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hY
        exact hsq ⟨Y, by rw [← sq, hY]⟩
      rw [hfilt, Finset.card_empty, hleg]
      norm_num

private lemma card_fibers_odd {q : ℕ} [Fact q.Prime] (hq2 : q ≠ 2)
    (E : WeierstrassCurve (ZMod q)) (x : ZMod q) :
    ((Finset.univ.filter fun y : ZMod q => E.toAffine.Equation x y).card : ℤ) =
      ((Finset.univ.filter fun Y : ZMod q =>
        Y ^ 2 = 4 * x ^ 3 + E.b₂ * x ^ 2 + 2 * E.b₄ * x + E.b₆).card : ℤ) := by
  classical
  have hq : q.Prime := Fact.out
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h2
    have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h2
    have hle : q ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    have h2le : 2 ≤ q := hq.two_le
    omega
  have h4ne : (4 : ZMod q) ≠ 0 := by
    have : (4 : ZMod q) = 2 * 2 := by norm_num
    rw [this]
    exact mul_ne_zero h2ne h2ne
  let e : ZMod q ≃ ZMod q :=
    { toFun := fun y => 2 * y + E.a₁ * x + E.a₃
      invFun := fun Y => (2 : ZMod q)⁻¹ * (Y - E.a₁ * x - E.a₃)
      left_inv := fun y => by
        have h2i : (2 : ZMod q)⁻¹ * 2 = 1 := inv_mul_cancel₀ h2ne
        calc (2 : ZMod q)⁻¹ * (2 * y + E.a₁ * x + E.a₃ - E.a₁ * x - E.a₃)
            = (2 : ZMod q)⁻¹ * 2 * y := by ring
          _ = y := by rw [h2i, one_mul]
      right_inv := fun Y => by
        have h2i : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1 := mul_inv_cancel₀ h2ne
        calc 2 * ((2 : ZMod q)⁻¹ * (Y - E.a₁ * x - E.a₃)) + E.a₁ * x + E.a₃
            = (2 * (2 : ZMod q)⁻¹) * (Y - E.a₁ * x - E.a₃) + E.a₁ * x + E.a₃ := by ring
          _ = Y := by rw [h2i]; ring }
  congr 1
  refine Finset.card_bij (fun y _ => e y) ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    rw [WeierstrassCurve.Affine.equation_iff] at hy
    change y ^ 2 + E.a₁ * x * y + E.a₃ * y = x ^ 3 + E.a₂ * x ^ 2 + E.a₄ * x + E.a₆ at hy
    change (2 * y + E.a₁ * x + E.a₃) ^ 2 =
      4 * x ^ 3 + E.b₂ * x ^ 2 + 2 * E.b₄ * x + E.b₆
    simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
    linear_combination 4 * hy
  · intro y₁ _ y₂ _ h
    exact e.injective h
  · intro Y hY
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hY
    refine ⟨e.symm Y, ?_, e.apply_symm_apply Y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [WeierstrassCurve.Affine.equation_iff]
    change e.symm Y ^ 2 + E.a₁ * x * e.symm Y + E.a₃ * e.symm Y =
      x ^ 3 + E.a₂ * x ^ 2 + E.a₄ * x + E.a₆
    have hsq : (2 * e.symm Y + E.a₁ * x + E.a₃) ^ 2 =
        4 * x ^ 3 + E.b₂ * x ^ 2 + 2 * E.b₄ * x + E.b₆ := by
      have : 2 * e.symm Y + E.a₁ * x + E.a₃ = Y := e.apply_symm_apply Y
      rw [this]
      exact hY
    have h4 : (4 : ZMod q) * (e.symm Y ^ 2 + E.a₁ * x * e.symm Y + E.a₃ * e.symm Y -
        (x ^ 3 + E.a₂ * x ^ 2 + E.a₄ * x + E.a₆)) = 0 := by
      simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆] at hsq
      linear_combination hsq
    have h0 := (mul_eq_zero.mp h4).resolve_left h4ne
    linear_combination h0

private lemma card_eq_sum_fibers {q : ℕ} [Fact q.Prime]
    (E : WeierstrassCurve (ZMod q)) :
    (Finset.univ.filter fun xy : ZMod q × ZMod q => E.toAffine.Equation xy.1 xy.2).card =
      ∑ x : ZMod q, (Finset.univ.filter fun y : ZMod q => E.toAffine.Equation x y).card := by
  classical
  have h1 : (Finset.univ : Finset (ZMod q × ZMod q)) = Finset.univ ×ˢ Finset.univ :=
    Finset.univ_product_univ.symm
  rw [h1, Finset.card_filter, Finset.sum_product]
  congr 1
  ext x
  rw [Finset.card_filter]

private lemma card_fibers_mod2_twist
    (a₁ a₂ a₃ a₄ a₆ : ZMod 2) (x : ZMod 2) :
    (Finset.univ.filter fun y : ZMod 2 =>
      y ^ 2 + a₁ * x * y + a₃ * y = x ^ 3 + (a₂ + a₁ ^ 2) * x ^ 2 + a₄ * x + (a₆ + a₃ ^ 2)).card +
    (Finset.univ.filter fun y : ZMod 2 =>
      y ^ 2 + a₁ * x * y + a₃ * y = x ^ 3 + a₂ * x ^ 2 + a₄ * x + a₆).card = 2 := by
  revert a₁ a₂ a₃ a₄ a₆ x
  decide

private lemma legendreSym_two_eq (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) :
    let d : ℤ := if p % 4 = 1 then (p : ℤ) else -(p : ℤ)
    let k : ℤ := (d - 1) / 4
    legendreSym p 2 = if k % 2 = 0 then 1 else -1 := by
  dsimp only
  have hp : p.Prime := Fact.out
  have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hχ := legendreSym.at_two (p := p) (by omega)
  have hp_mod8 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  rcases hp_mod8 with h | h | h | h
  · have hk0 : ((if p % 4 = 1 then (p : ℤ) else -(p : ℤ)) - 1) / 4 % 2 = 0 := by
      have hp4 : p % 4 = 1 := by omega
      rw [if_pos hp4]; omega
    rw [hχ, if_pos hk0]
    have hcast : (p : ZMod 8) = ((p % 8 : ℕ) : ZMod 8) := (ZMod.natCast_mod p 8).symm
    rw [hcast, h]; decide
  · have hk1 : ((if p % 4 = 1 then (p : ℤ) else -(p : ℤ)) - 1) / 4 % 2 ≠ 0 := by
      have hp4 : ¬ (p % 4 = 1) := by omega
      rw [if_neg hp4]; omega
    rw [hχ, if_neg hk1]
    have hcast : (p : ZMod 8) = ((p % 8 : ℕ) : ZMod 8) := (ZMod.natCast_mod p 8).symm
    rw [hcast, h]; decide
  · have hk1 : ((if p % 4 = 1 then (p : ℤ) else -(p : ℤ)) - 1) / 4 % 2 ≠ 0 := by
      have hp4 : p % 4 = 1 := by omega
      rw [if_pos hp4]; omega
    rw [hχ, if_neg hk1]
    have hcast : (p : ZMod 8) = ((p % 8 : ℕ) : ZMod 8) := (ZMod.natCast_mod p 8).symm
    rw [hcast, h]; decide
  · have hk0 : ((if p % 4 = 1 then (p : ℤ) else -(p : ℤ)) - 1) / 4 % 2 = 0 := by
      have hp4 : ¬ (p % 4 = 1) := by omega
      rw [if_neg hp4]; omega
    rw [hχ, if_pos hk0]
    have hcast : (p : ZMod 8) = ((p % 8 : ℕ) : ZMod 8) := (ZMod.natCast_mod p 8).symm
    rw [hcast, h]; decide

private lemma twist_case_two (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p)
    (W' V : WeierstrassCurve ℤ)
    (ha₁ : W'.a₁ = V.a₁) (ha₃ : W'.a₃ = V.a₃)
    (hW'b₂_eq : W'.b₂ = (if p % 4 = 1 then (p : ℤ) else -(p : ℤ)) * V.b₂)
    (hW'b₄_eq : W'.b₄ = (if p % 4 = 1 then (p : ℤ) else -(p : ℤ)) ^ 2 * V.b₄)
    (hW'b₆_eq : W'.b₆ = (if p % 4 = 1 then (p : ℤ) else -(p : ℤ)) ^ 3 * V.b₆) :
    let φ : ℤ →+* ZMod 2 := Int.castRingHom (ZMod 2)
    ((2 : ℕ) : ℤ) + 1 - (1 + ((Finset.univ.filter fun xy : ZMod 2 × ZMod 2 => (W'.map φ).toAffine.Equation xy.1 xy.2).card : ℤ)) =
      legendreSym p 2 *
        (((2 : ℕ) : ℤ) + 1 - (1 + ((Finset.univ.filter fun xy : ZMod 2 × ZMod 2 => (V.map φ).toAffine.Equation xy.1 xy.2).card : ℤ))) := by
  classical
  have hp : p.Prime := Fact.out
  have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  let φ : ℤ →+* ZMod 2 := Int.castRingHom (ZMod 2)
  let d : ℤ := if p % 4 = 1 then (p : ℤ) else -(p : ℤ)
  have hd_odd : d % 2 = 1 := by dsimp only [d]; split_ifs <;> omega
  have hd_mod4 : d % 4 = 1 := by dsimp only [d]; split_ifs <;> omega
  let k : ℤ := (d - 1) / 4
  have hd_eq_k : d = 1 + 4 * k := by omega
  have ha₂_rel : W'.a₂ = d * V.a₂ + k * V.a₁ ^ 2 := by
    have h1 : V.a₁ ^ 2 + 4 * W'.a₂ = d * (V.a₁ ^ 2 + 4 * V.a₂) := by
      simp only [WeierstrassCurve.b₂] at hW'b₂_eq
      rw [ha₁] at hW'b₂_eq
      exact hW'b₂_eq
    have h4 : 4 * W'.a₂ = 4 * (d * V.a₂ + k * V.a₁ ^ 2) := by
      linear_combination h1 + V.a₁ ^ 2 * hd_eq_k
    omega
  have ha₄_rel : W'.a₄ = d ^ 2 * V.a₄ + 4 * k * (2 * k + 1) * (V.a₁ * V.a₃) := by
    have h1 : 2 * W'.a₄ + V.a₁ * V.a₃ = d ^ 2 * (2 * V.a₄ + V.a₁ * V.a₃) := by
      simp only [WeierstrassCurve.b₄] at hW'b₄_eq
      rw [ha₁, ha₃] at hW'b₄_eq
      exact hW'b₄_eq
    have h2 : 2 * W'.a₄ = 2 * (d ^ 2 * V.a₄ + 4 * k * (2 * k + 1) * (V.a₁ * V.a₃)) := by
      linear_combination h1 + (d + 1 + 4 * k) * (V.a₁ * V.a₃) * hd_eq_k
    omega
  have ha₆_rel : W'.a₆ = d ^ 3 * V.a₆ + k * (d ^ 2 + d + 1) * V.a₃ ^ 2 := by
    have h1 : V.a₃ ^ 2 + 4 * W'.a₆ = d ^ 3 * (V.a₃ ^ 2 + 4 * V.a₆) := by
      simp only [WeierstrassCurve.b₆] at hW'b₆_eq
      rw [ha₃] at hW'b₆_eq
      exact hW'b₆_eq
    have h4 : 4 * W'.a₆ = 4 * (d ^ 3 * V.a₆ + k * (d ^ 2 + d + 1) * V.a₃ ^ 2) := by
      linear_combination h1 + (d ^ 2 + d + 1) * V.a₃ ^ 2 * hd_eq_k
    omega
  have h2z : (2 : ZMod 2) = 0 := by decide
  have hd_mod2 : (d : ZMod 2) = 1 := by
    have h1 : d = 2 * (d / 2) + 1 := by omega
    conv_lhs => rw [h1]
    push_cast
    rw [h2z]; ring
  have hleg2 : legendreSym p 2 = if k % 2 = 0 then 1 else -1 := legendreSym_two_eq p hp5
  dsimp only
  rw [hleg2]
  split_ifs with hk0
  · have hk_mod2 : (k : ZMod 2) = 0 := by
      have h1 : k = 2 * (k / 2) := by omega
      conv_lhs => rw [h1]
      push_cast
      rw [h2z]; ring
    have hmap_eq : W'.map φ = V.map φ := by
      ext
      · simp [WeierstrassCurve.map_a₁, ha₁]
      · simp only [WeierstrassCurve.map_a₂, ha₂_rel, φ, eq_intCast]
        push_cast; rw [hd_mod2, hk_mod2]; ring
      · simp [WeierstrassCurve.map_a₃, ha₃]
      · simp only [WeierstrassCurve.map_a₄, ha₄_rel, φ, eq_intCast]
        push_cast; rw [hd_mod2, hk_mod2]; ring
      · simp only [WeierstrassCurve.map_a₆, ha₆_rel, φ, eq_intCast]
        push_cast; rw [hd_mod2, hk_mod2]; ring
    change ((2 : ℕ) : ℤ) + 1 - (1 + ((Finset.univ.filter fun xy : ZMod 2 × ZMod 2 => (W'.map φ).toAffine.Equation xy.1 xy.2).card : ℤ)) =
      1 * (((2 : ℕ) : ℤ) + 1 - (1 + ((Finset.univ.filter fun xy : ZMod 2 × ZMod 2 => (V.map φ).toAffine.Equation xy.1 xy.2).card : ℤ)))
    rw [hmap_eq]; ring
  · have hk1 : k % 2 = 1 := by omega
    have hk_mod2 : (k : ZMod 2) = 1 := by
      have h1 : k = 2 * (k / 2) + 1 := by omega
      conv_lhs => rw [h1]
      push_cast
      rw [h2z]; ring
    have hsum4 :
        (Finset.univ.filter fun xy : ZMod 2 × ZMod 2 => (W'.map φ).toAffine.Equation xy.1 xy.2).card +
        (Finset.univ.filter fun xy : ZMod 2 × ZMod 2 => (V.map φ).toAffine.Equation xy.1 xy.2).card = 4 := by
      rw [card_eq_sum_fibers, card_eq_sum_fibers, ← Finset.sum_add_distrib]
      have hpt : ∀ x : ZMod 2,
          (Finset.univ.filter fun y : ZMod 2 => (W'.map φ).toAffine.Equation x y).card +
          (Finset.univ.filter fun y : ZMod 2 => (V.map φ).toAffine.Equation x y).card = 2 := by
        intro x
        have hW'eq : ∀ y : ZMod 2, (W'.map φ).toAffine.Equation x y ↔
            y ^ 2 + (V.a₁ : ZMod 2) * x * y + (V.a₃ : ZMod 2) * y =
              x ^ 3 + ((V.a₂ : ZMod 2) + (V.a₁ : ZMod 2) ^ 2) * x ^ 2 +
                (V.a₄ : ZMod 2) * x + ((V.a₆ : ZMod 2) + (V.a₃ : ZMod 2) ^ 2) := by
          intro y
          rw [WeierstrassCurve.Affine.equation_iff]
          simp only [WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
            WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, ha₁, ha₃, ha₂_rel, ha₄_rel, ha₆_rel,
            φ, eq_intCast]
          push_cast
          rw [hd_mod2, hk_mod2]
          have h4z : (4 : ZMod 2) = 0 := by decide
          have h3z : (1 ^ 2 + 1 + 1 : ZMod 2) = 1 := by decide
          rw [h4z, h3z]
          ring_nf
        have hVeq : ∀ y : ZMod 2, (V.map φ).toAffine.Equation x y ↔
            y ^ 2 + (V.a₁ : ZMod 2) * x * y + (V.a₃ : ZMod 2) * y =
              x ^ 3 + (V.a₂ : ZMod 2) * x ^ 2 + (V.a₄ : ZMod 2) * x + (V.a₆ : ZMod 2) := by
          intro y
          rw [WeierstrassCurve.Affine.equation_iff]
          simp only [WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
            WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, φ, eq_intCast]
        simp_rw [hW'eq, hVeq]
        exact card_fibers_mod2_twist (V.a₁ : ZMod 2) (V.a₂ : ZMod 2) (V.a₃ : ZMod 2)
          (V.a₄ : ZMod 2) (V.a₆ : ZMod 2) x
      simp [hpt]
    dsimp only [φ] at hsum4
    omega

private lemma quadratic_twist_lemma
    (W : WeierstrassCurve ℤ) (hWΔ : W.Δ ≠ 0) (p : ℕ) [Fact p.Prime]
    (hp5 : 5 ≤ p) (hc4 : (p : ℤ) ^ 2 ∣ W.c₄) (hc6 : (p : ℤ) ^ 3 ∣ W.c₆) :
    ∃ V : WeierstrassCurve ℤ, V.Δ ≠ 0 ∧ W.Δ = (p : ℤ) ^ 6 * V.Δ ∧
      ∀ q : ℕ, q.Prime → ¬ (q : ℤ) ∣ W.Δ →
        (q : ℤ) + 1 - (Nat.card (W.map (Int.castRingHom (ZMod q))).toAffine.Point : ℤ) =
          legendreSym p q *
            ((q : ℤ) + 1 - (Nat.card (V.map (Int.castRingHom (ZMod q))).toAffine.Point : ℤ)) := by
  classical
  have hp : p.Prime := Fact.out
  have hcop2 : Nat.Coprime 2 p :=
    (hp.coprime_iff_not_dvd.mpr fun h => by have := Nat.le_of_dvd (by norm_num) h; omega).symm
  have hcop3 : Nat.Coprime 3 p :=
    (hp.coprime_iff_not_dvd.mpr fun h => by have := Nat.le_of_dvd (by norm_num) h; omega).symm
  have hp_cop12 : IsCoprime (12 : ℤ) (p : ℤ) := by
    have hcop : Nat.Coprime 12 p := by
      simpa using (hcop2.pow_left 2).mul_left hcop3
    exact_mod_cast hcop.isCoprime
  obtain ⟨u12, v12, huv12⟩ := hp_cop12
  let r : ℤ := -u12 * W.b₂
  let W' : WeierstrassCurve ℤ :=
    { a₁ := W.a₁
      a₂ := W.a₂ + 3 * r
      a₃ := W.a₃ + W.a₁ * r
      a₄ := W.a₄ + 2 * W.a₂ * r + 3 * r ^ 2
      a₆ := W.a₆ + W.a₄ * r + W.a₂ * r ^ 2 + r ^ 3 }
  have hW'b₂ : W'.b₂ = W.b₂ + 12 * r := by
    simp only [W', WeierstrassCurve.b₂]
    ring
  have hW'c₄ : W'.c₄ = W.c₄ := by
    simp only [W', WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    ring
  have hW'c₆ : W'.c₆ = W.c₆ := by
    simp only [W', WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
    ring
  have hW'Δ : W'.Δ = W.Δ := by
    simp only [W', WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  have hp_dvd_b₂ : (p : ℤ) ∣ W'.b₂ := by
    refine ⟨v12 * W.b₂, ?_⟩
    rw [hW'b₂]
    dsimp only [r]
    linear_combination -W.b₂ * huv12
  have hp_cop24 : IsCoprime (24 : ℤ) (p : ℤ) := by
    have hcop : Nat.Coprime 24 p := by
      simpa using (hcop2.pow_left 3).mul_left hcop3
    exact_mod_cast hcop.isCoprime
  have hp_cop216 : IsCoprime (216 : ℤ) (p : ℤ) := by
    have hcop : Nat.Coprime 216 p := by
      simpa using (hcop2.pow_left 3).mul_left (hcop3.pow_left 3)
    exact_mod_cast hcop.isCoprime
  have hp2_dvd_b₄ : (p : ℤ) ^ 2 ∣ W'.b₄ := by
    have h24 : (p : ℤ) ^ 2 ∣ 24 * W'.b₄ := by
      have h1 : (p : ℤ) ^ 2 ∣ W'.b₂ ^ 2 := by
        obtain ⟨k, hk⟩ := hp_dvd_b₂
        exact ⟨k ^ 2, by rw [hk]; ring⟩
      have h2 : (p : ℤ) ^ 2 ∣ W'.c₄ := by rw [hW'c₄]; exact hc4
      have h3 : 24 * W'.b₄ = W'.b₂ ^ 2 - W'.c₄ := by
        simp only [WeierstrassCurve.c₄]; ring
      rw [h3]
      exact dvd_sub h1 h2
    exact (hp_cop24.symm.pow_left).dvd_of_dvd_mul_left h24
  have hp3_dvd_b₆ : (p : ℤ) ^ 3 ∣ W'.b₆ := by
    have h216 : (p : ℤ) ^ 3 ∣ 216 * W'.b₆ := by
      have h1 : (p : ℤ) ^ 3 ∣ W'.b₂ ^ 3 := by
        obtain ⟨k, hk⟩ := hp_dvd_b₂
        exact ⟨k ^ 3, by rw [hk]; ring⟩
      have h2 : (p : ℤ) ^ 3 ∣ 36 * W'.b₂ * W'.b₄ := by
        obtain ⟨k₁, hk₁⟩ := hp_dvd_b₂
        obtain ⟨k₂, hk₂⟩ := hp2_dvd_b₄
        exact ⟨36 * k₁ * k₂, by rw [hk₁, hk₂]; ring⟩
      have h3 : (p : ℤ) ^ 3 ∣ W'.c₆ := by rw [hW'c₆]; exact hc6
      have h4 : 216 * W'.b₆ = -W'.b₂ ^ 3 + 36 * W'.b₂ * W'.b₄ - W'.c₆ := by
        simp only [WeierstrassCurve.c₆]; ring
      rw [h4]
      exact dvd_sub (dvd_add (dvd_neg.mpr h1) h2) h3
    exact (hp_cop216.symm.pow_left).dvd_of_dvd_mul_left h216
  let d : ℤ := if p % 4 = 1 then (p : ℤ) else -(p : ℤ)
  have hd_sq : d ^ 2 = (p : ℤ) ^ 2 := by
    dsimp only [d]; split_ifs <;> ring
  have hd_odd : d % 2 = 1 := by
    have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    dsimp only [d]; split_ifs <;> omega
  have hd_mod4 : d % 4 = 1 := by
    have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    dsimp only [d]; split_ifs <;> omega
  have hd_dvd_b₂ : d ∣ W'.b₂ := by
    obtain ⟨k, hk⟩ := hp_dvd_b₂
    dsimp only [d]; split_ifs
    · exact ⟨k, hk⟩
    · exact ⟨-k, by linarith⟩
  have hd2_dvd_b₄ : d ^ 2 ∣ W'.b₄ := by
    rw [hd_sq]; exact hp2_dvd_b₄
  have hd3_dvd_b₆ : d ^ 3 ∣ W'.b₆ := by
    obtain ⟨k, hk⟩ := hp3_dvd_b₆
    dsimp only [d]; split_ifs
    · exact ⟨k, hk⟩
    · exact ⟨-k, by rw [hk]; ring⟩
  obtain ⟨vb₂, hvb₂⟩ := hd_dvd_b₂
  obtain ⟨vb₄, hvb₄⟩ := hd2_dvd_b₄
  obtain ⟨vb₆, hvb₆⟩ := hd3_dvd_b₆
  have h4_dvd_a₂ : (4 : ℤ) ∣ vb₂ - W'.a₁ ^ 2 := by
    have h1 : d * (vb₂ - W'.a₁ ^ 2) = 4 * W'.a₂ - (d - 1) * W'.a₁ ^ 2 := by
      have : d * vb₂ = W'.a₁ ^ 2 + 4 * W'.a₂ := by rw [← hvb₂, WeierstrassCurve.b₂]
      linarith
    have h4mul : (4 : ℤ) ∣ d * (vb₂ - W'.a₁ ^ 2) := by
      rw [h1]
      have hd1 : (4 : ℤ) ∣ d - 1 := by omega
      exact dvd_sub (dvd_mul_right 4 _) (dvd_mul_of_dvd_left hd1 _)
    have hcop4 : IsCoprime (4 : ℤ) d := by
      have h1' : (d % 4) = 1 := hd_mod4
      exact ⟨-(d / 4), 1, by omega⟩
    exact hcop4.dvd_of_dvd_mul_left h4mul
  have h2_dvd_a₄ : (2 : ℤ) ∣ vb₄ - W'.a₁ * W'.a₃ := by
    have h1 : d ^ 2 * (vb₄ - W'.a₁ * W'.a₃) = 2 * W'.a₄ - (d ^ 2 - 1) * (W'.a₁ * W'.a₃) := by
      have : d ^ 2 * vb₄ = 2 * W'.a₄ + W'.a₁ * W'.a₃ := by rw [← hvb₄, WeierstrassCurve.b₄]
      linarith
    have h2mul : (2 : ℤ) ∣ d ^ 2 * (vb₄ - W'.a₁ * W'.a₃) := by
      rw [h1]
      have hd2 : (2 : ℤ) ∣ d ^ 2 - 1 := by
        have : d ^ 2 - 1 = (d - 1) * (d + 1) := by ring
        rw [this]
        exact dvd_mul_of_dvd_left (by omega : (2 : ℤ) ∣ d - 1) _
      exact dvd_sub (dvd_mul_right 2 _) (dvd_mul_of_dvd_left hd2 _)
    have hcop2 : IsCoprime (2 : ℤ) (d ^ 2) := by
      have hcop2d : IsCoprime (2 : ℤ) d := ⟨-(d / 2), 1, by omega⟩
      exact hcop2d.pow_right
    exact hcop2.dvd_of_dvd_mul_left h2mul
  have h4_dvd_a₆ : (4 : ℤ) ∣ vb₆ - W'.a₃ ^ 2 := by
    have h1 : d ^ 3 * (vb₆ - W'.a₃ ^ 2) = 4 * W'.a₆ - (d ^ 3 - 1) * W'.a₃ ^ 2 := by
      have : d ^ 3 * vb₆ = W'.a₃ ^ 2 + 4 * W'.a₆ := by rw [← hvb₆, WeierstrassCurve.b₆]
      linarith
    have h4mul : (4 : ℤ) ∣ d ^ 3 * (vb₆ - W'.a₃ ^ 2) := by
      rw [h1]
      have hd3 : (4 : ℤ) ∣ d ^ 3 - 1 := by
        have : d ^ 3 - 1 = (d - 1) * (d ^ 2 + d + 1) := by ring
        rw [this]
        exact dvd_mul_of_dvd_left (by omega : (4 : ℤ) ∣ d - 1) _
      exact dvd_sub (dvd_mul_right 4 _) (dvd_mul_of_dvd_left hd3 _)
    have hcop4 : IsCoprime (4 : ℤ) (d ^ 3) := by
      have hcop4d : IsCoprime (4 : ℤ) d := ⟨-(d / 4), 1, by omega⟩
      exact hcop4d.pow_right
    exact hcop4.dvd_of_dvd_mul_left h4mul
  obtain ⟨va₂, hva₂⟩ := h4_dvd_a₂
  obtain ⟨va₄, hva₄⟩ := h2_dvd_a₄
  obtain ⟨va₆, hva₆⟩ := h4_dvd_a₆
  let V : WeierstrassCurve ℤ :=
    { a₁ := W'.a₁
      a₂ := va₂
      a₃ := W'.a₃
      a₄ := va₄
      a₆ := va₆ }
  have hVb₂ : V.b₂ = vb₂ := by
    simp only [V, WeierstrassCurve.b₂]; linarith
  have hVb₄ : V.b₄ = vb₄ := by
    simp only [V, WeierstrassCurve.b₄]; linarith
  have hVb₆ : V.b₆ = vb₆ := by
    simp only [V, WeierstrassCurve.b₆]; linarith
  have hW'b₂_eq : W'.b₂ = d * V.b₂ := by rw [hvb₂, hVb₂]
  have hW'b₄_eq : W'.b₄ = d ^ 2 * V.b₄ := by rw [hvb₄, hVb₄]
  have hW'b₆_eq : W'.b₆ = d ^ 3 * V.b₆ := by rw [hvb₆, hVb₆]
  have hW'b₈_eq : W'.b₈ = d ^ 4 * V.b₈ := by
    have h1 := W'.b_relation
    have h2 := V.b_relation
    rw [hW'b₂_eq, hW'b₄_eq, hW'b₆_eq] at h1
    have h4 : 4 * W'.b₈ = 4 * (d ^ 4 * V.b₈) := by
      linear_combination h1 - d ^ 4 * h2
    omega
  have hΔ_rel : W.Δ = (p : ℤ) ^ 6 * V.Δ := by
    rw [← hW'Δ]
    have h1 : W'.Δ = d ^ 6 * V.Δ := by
      simp only [WeierstrassCurve.Δ, hW'b₂_eq, hW'b₄_eq, hW'b₆_eq, hW'b₈_eq]
      ring
    have hd6 : d ^ 6 = (p : ℤ) ^ 6 := by
      calc d ^ 6 = (d ^ 2) ^ 3 := by ring
        _ = ((p : ℤ) ^ 2) ^ 3 := by rw [hd_sq]
        _ = (p : ℤ) ^ 6 := by ring
    rw [h1, hd6]
  have hVΔ : V.Δ ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hΔ_rel
    exact hWΔ hΔ_rel
  refine ⟨V, hVΔ, hΔ_rel, ?_⟩
  intro q hq hq_ndvd
  have : Fact q.Prime := ⟨hq⟩
  let φ : ℤ →+* ZMod q := Int.castRingHom (ZMod q)
  have hWqΔ : (W.map φ).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]
    intro h0
    exact hq_ndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd W.Δ q).mp h0)
  have hW'qΔ : (W'.map φ).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ, hW'Δ, ← WeierstrassCurve.map_Δ]
    exact hWqΔ
  have hVqΔ : (V.map φ).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]
    intro h0
    have hdvd : (q : ℤ) ∣ V.Δ := (ZMod.intCast_zmod_eq_zero_iff_dvd V.Δ q).mp h0
    exact hq_ndvd (by rw [hΔ_rel]; exact dvd_mul_of_dvd_right hdvd _)
  have hWW'_card : Nat.card (W.map φ).toAffine.Point = Nat.card (W'.map φ).toAffine.Point := by
    have h1 := card_points_eq_one_add_eq (W.map φ) hWqΔ
    have h2 := card_points_eq_one_add_eq (W'.map φ) hW'qΔ
    have heq : (Finset.univ.filter fun xy : ZMod q × ZMod q => (W.map φ).toAffine.Equation xy.1 xy.2).card =
        (Finset.univ.filter fun xy : ZMod q × ZMod q => (W'.map φ).toAffine.Equation xy.1 xy.2).card := by
      refine Finset.card_bij (fun xy _ => (xy.1 - (r : ZMod q), xy.2)) ?_ ?_ ?_
      · intro xy hxy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxy ⊢
        rw [WeierstrassCurve.Affine.equation_iff] at hxy ⊢
        simp only [WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
          WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, W', φ, eq_intCast] at hxy ⊢
        push_cast
        linear_combination hxy
      · intro xy₁ _ xy₂ _ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (by linear_combination h.1) h.2
      · intro xy hxy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxy
        refine ⟨(xy.1 + (r : ZMod q), xy.2), ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [WeierstrassCurve.Affine.equation_iff] at hxy ⊢
        simp only [WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
          WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, W', φ, eq_intCast] at hxy ⊢
        push_cast at hxy
        linear_combination hxy
    omega
  rw [hWW'_card, card_points_eq_one_add_eq (W'.map φ) hW'qΔ, card_points_eq_one_add_eq (V.map φ) hVqΔ]
  by_cases hq2 : q = 2
  · subst hq2
    exact twist_case_two p hp5 W' V rfl rfl hW'b₂_eq hW'b₄_eq hW'b₆_eq
  · -- Odd prime q
    have hqp : q ≠ p := by
      intro hEq
      subst hEq
      exact hq_ndvd (by rw [hΔ_rel]; exact dvd_mul_of_dvd_left (dvd_pow_self _ (by norm_num)) _)
    have hdq_ne : (d : ZMod q) ≠ 0 := by
      intro h0
      have hdvd : (q : ℤ) ∣ d := (ZMod.intCast_zmod_eq_zero_iff_dvd d q).mp h0
      have hdvd_p : (q : ℤ) ∣ (p : ℤ) := by
        dsimp only [d] at hdvd; split_ifs at hdvd
        · exact hdvd
        · exact dvd_neg.mp hdvd
      have hqn : q ∣ p := Int.ofNat_dvd.mp hdvd_p
      exact hqp ((hp.eq_one_or_self_of_dvd q hqn).resolve_left hq.ne_one)
    have hleg_rec : legendreSym q d = legendreSym p q := by
      have hp2 : p ≠ 2 := by omega
      have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
      have hqr_mul : legendreSym q p * legendreSym p q = (-1 : ℤ) ^ (p / 2 * (q / 2)) :=
        legendreSym.quadratic_reciprocity hp2 hq2 hqp.symm
      have hpq_ne : (q : ZMod p) ≠ 0 := by
        intro h0
        have hpn : p ∣ q := (ZMod.natCast_eq_zero_iff q p).mp h0
        exact hqp ((hq.eq_one_or_self_of_dvd p hpn).resolve_left hp.ne_one).symm
      have hsq1 : legendreSym p q * legendreSym p q = 1 := by
        rw [← legendreSym.mul, ← sq]
        have hne2 : (((q : ℤ) ^ 2 : ℤ) : ZMod p) ≠ 0 := by
          push_cast; exact pow_ne_zero 2 hpq_ne
        exact (legendreSym.eq_one_iff p hne2).mpr ⟨(q : ZMod p), by push_cast; ring⟩
      have hqr : legendreSym q p = (-1 : ℤ) ^ (p / 2 * (q / 2)) * legendreSym p q := by
        linear_combination legendreSym p q * hqr_mul - legendreSym q p * hsq1
      dsimp only [d]
      split_ifs with hp4
      · have h1 : p / 2 % 2 = 0 := by omega
        have hpow : (-1 : ℤ) ^ (p / 2 * (q / 2)) = 1 := by
          rw [pow_mul]
          have : (-1 : ℤ) ^ (p / 2) = 1 := (Nat.even_iff.mpr h1).neg_one_pow
          rw [this, one_pow]
        rw [hqr, hpow, one_mul]
      · have h1 : p / 2 % 2 = 1 := by omega
        rw [show -(p : ℤ) = (-1 : ℤ) * (p : ℤ) by ring, legendreSym.mul,
          legendreSym.at_neg_one hq2, hqr]
        have hχ4 : ZMod.χ₄ (q : ZMod 4) = (-1 : ℤ) ^ (q / 2) := by
          have hq_odd : q % 2 = 1 := Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
          have hq4 : q % 4 = 1 ∨ q % 4 = 3 := by omega
          rcases hq4 with h | h
          · have hqdiv : Even (q / 2) := Nat.even_iff.mpr (by omega)
            rw [hqdiv.neg_one_pow]
            have : (q : ZMod 4) = ((q % 4 : ℕ) : ZMod 4) := (ZMod.natCast_mod q 4).symm
            rw [this, h]; decide
          · have hqdiv : Odd (q / 2) := Nat.odd_iff.mpr (by omega)
            rw [hqdiv.neg_one_pow]
            have : (q : ZMod 4) = ((q % 4 : ℕ) : ZMod 4) := (ZMod.natCast_mod q 4).symm
            rw [this, h]; decide
        have hpow1 : (-1 : ℤ) ^ (p / 2 * (q / 2)) = (-1 : ℤ) ^ (q / 2) := by
          rw [pow_mul]
          have : (-1 : ℤ) ^ (p / 2) = -1 := (Nat.odd_iff.mpr h1).neg_one_pow
          rw [this]
        rw [hχ4, hpow1, ← mul_assoc, ← sq, ← pow_mul, mul_comm (q / 2) 2, pow_mul, neg_one_sq,
          one_pow, one_mul]
    let fV : ZMod q → ℤ := fun x =>
      4 * (x.val : ℤ) ^ 3 + V.b₂ * (x.val : ℤ) ^ 2 + 2 * V.b₄ * (x.val : ℤ) + V.b₆
    have hcardV : ((Finset.univ.filter fun xy : ZMod q × ZMod q => (V.map φ).toAffine.Equation xy.1 xy.2).card : ℤ) =
        (q : ℤ) + ∑ x : ZMod q, (legendreSym q (fV x) : ℤ) := by
      rw [card_eq_sum_fibers, Nat.cast_sum]
      have hterm : ∀ x : ZMod q,
          ((Finset.univ.filter fun y : ZMod q => (V.map φ).toAffine.Equation x y).card : ℤ) =
            1 + (legendreSym q (fV x) : ℤ) := by
        intro x
        rw [card_fibers_odd hq2 (V.map φ) x]
        have hfcast : ((fV x : ℤ) : ZMod q) =
            4 * x ^ 3 + (V.map φ).b₂ * x ^ 2 + 2 * (V.map φ).b₄ * x + (V.map φ).b₆ := by
          simp only [fV, WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄,
            WeierstrassCurve.map_b₆, φ, eq_intCast]
          push_cast
          simp
        rw [← hfcast]
        exact card_sq_eq_legendre hq2 (fV x)
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
        nsmul_eq_mul, mul_one]
    have hcardW' : ((Finset.univ.filter fun xy : ZMod q × ZMod q => (W'.map φ).toAffine.Equation xy.1 xy.2).card : ℤ) =
        (q : ℤ) + (legendreSym q d : ℤ) * ∑ x : ZMod q, (legendreSym q (fV x) : ℤ) := by
      rw [card_eq_sum_fibers, Nat.cast_sum]
      let eD : ZMod q ≃ ZMod q := Equiv.mulLeft₀ (d : ZMod q) hdq_ne
      rw [← Equiv.sum_comp eD]
      have hterm : ∀ x : ZMod q,
          ((Finset.univ.filter fun y : ZMod q => (W'.map φ).toAffine.Equation (eD x) y).card : ℤ) =
            1 + (legendreSym q d : ℤ) * (legendreSym q (fV x) : ℤ) := by
        intro x
        rw [card_fibers_odd hq2 (W'.map φ) (eD x)]
        have hfcast : ((d ^ 3 * fV x : ℤ) : ZMod q) =
            4 * (eD x) ^ 3 + (W'.map φ).b₂ * (eD x) ^ 2 + 2 * (W'.map φ).b₄ * (eD x) + (W'.map φ).b₆ := by
          simp only [fV, eD, Equiv.mulLeft₀_apply, WeierstrassCurve.map_b₂,
            WeierstrassCurve.map_b₄, WeierstrassCurve.map_b₆, hW'b₂_eq, hW'b₄_eq, hW'b₆_eq,
            φ, eq_intCast]
          push_cast
          simp only [ZMod.natCast_zmod_val]
          ring
        rw [← hfcast, card_sq_eq_legendre hq2 (d ^ 3 * fV x)]
        have hleg3 : legendreSym q (d ^ 3 * fV x) = legendreSym q d * legendreSym q (fV x) := by
          have hsqd : legendreSym q (d ^ 2) = 1 := by
            have hne2 : ((d ^ 2 : ℤ) : ZMod q) ≠ 0 := by
              push_cast; exact pow_ne_zero 2 hdq_ne
            exact (legendreSym.eq_one_iff q hne2).mpr ⟨(d : ZMod q), by push_cast; ring⟩
          rw [legendreSym.mul, show d ^ 3 = d ^ 2 * d by ring, legendreSym.mul, hsqd, one_mul]
        rw [hleg3]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
        nsmul_eq_mul, mul_one, Finset.mul_sum]
    rw [hcardW', hcardV, ← hleg_rec]
    ring

end OMA.P_HasseWeil_QuadraticTwist

theorem OMA.solution :
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1.H2 :=
  fun W hWΔ p _ hp5 hc4 hc6 =>
    OMA.P_HasseWeil_QuadraticTwist.quadratic_twist_lemma W hWΔ p hp5 hc4 hc6
