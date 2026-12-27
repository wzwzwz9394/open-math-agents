import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib

namespace OMA.P_HasseWeil_RepRigidity

open Matrix
open scoped Classical

private lemma cayley_hamilton_2x2 (A : Matrix (Fin 2) (Fin 2) ℂ) :
    A * A - A.trace • A + A.det • (1 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two] <;> ring

private lemma trace_inv_eq_star_trace {G : Type} [Group G] [Finite G]
    (R : G →* Matrix (Fin 2) (Fin 2) ℂ) (g : G) :
    (R g⁻¹).trace = star (R g).trace := by
  have : Fintype G := Fintype.ofFinite G
  let A := R g
  let B := R g⁻¹
  have hAB : A * B = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have hdet_ne : A.det ≠ 0 := by
    intro h0
    have h1 : (A * B).det = 1 := by rw [hAB, Matrix.det_one]
    rw [Matrix.det_mul, h0, zero_mul] at h1
    exact zero_ne_one h1
  have hB_eq : B = A.det⁻¹ • Matrix.adjugate A := by
    have hadj : A * Matrix.adjugate A = A.det • (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
      Matrix.mul_adjugate A
    calc B = B * (1 : Matrix (Fin 2) (Fin 2) ℂ) := (Matrix.mul_one B).symm
      _ = B * (A.det⁻¹ • (A * Matrix.adjugate A)) := by
        rw [hadj, smul_smul, inv_mul_cancel₀ hdet_ne, one_smul]
      _ = A.det⁻¹ • ((B * A) * Matrix.adjugate A) := by
        rw [Matrix.mul_smul, Matrix.mul_assoc]
      _ = A.det⁻¹ • Matrix.adjugate A := by
        have hBA : B * A = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
        rw [hBA, Matrix.one_mul]
  have htr_B : B.trace = A.det⁻¹ * A.trace := by
    rw [hB_eq, Matrix.trace_smul, smul_eq_mul]
    congr 1
    simp [Matrix.trace, Matrix.adjugate_fin_two, Fin.sum_univ_two, add_comm]
  -- Pick roots λ₁, λ₂ of X^2 - tr(A) X + det(A) = 0
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (A.trace ^ 2 - 4 * A.det) (by norm_num : 0 < 2)
  let l1 : ℂ := (A.trace + s) / 2
  let l2 : ℂ := (A.trace - s) / 2
  have hl_sum : l1 + l2 = A.trace := by dsimp only [l1, l2]; ring
  have hl_mul : l1 * l2 = A.det := by
    dsimp only [l1, l2]
    linear_combination -hs / 4
  have hfact : (A - l1 • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (A - l2 • 1) = 0 := by
    have hch := cayley_hamilton_2x2 A
    rw [← hl_sum, ← hl_mul] at hch
    calc (A - l1 • 1) * (A - l2 • 1)
        = A * A - (l1 + l2) • A + (l1 * l2) • 1 := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.one_mul, Matrix.mul_one, add_smul, smul_sub, smul_smul]
          rw [mul_comm l2 l1]
          abel
      _ = 0 := hch
  have hpow : A ^ (Fintype.card G) = 1 := by
    rw [← map_pow, pow_card_eq_one, map_one]
  have hpos : 0 < Fintype.card G := Fintype.card_pos
  have heig_pow : ∀ l : ℂ, (∃ M : Matrix (Fin 2) (Fin 2) ℂ, M ≠ 0 ∧ A * M = l • M) →
      l ^ (Fintype.card G) = 1 := by
    rintro l ⟨M, hM, hAM⟩
    have hpowM : ∀ k : ℕ, A ^ k * M = l ^ k • M := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', Matrix.mul_assoc, ih, Matrix.mul_smul, hAM, smul_smul, ← pow_succ]
    have h1 := hpowM (Fintype.card G)
    rw [hpow, Matrix.one_mul] at h1
    by_contra hne
    have hsub : (l ^ Fintype.card G - 1) • M = 0 := by
      rw [sub_smul, one_smul, ← h1, sub_self]
    have h0 := (smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)
    exact hM h0
  have hl1_pow : l1 ^ Fintype.card G = 1 := by
    by_cases h2 : A - l2 • 1 = 0
    · have hA : A = l2 • 1 := sub_eq_zero.mp h2
      have htr : A.trace = 2 * l2 := by
        rw [hA, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]; ring
      have heq : l1 = l2 := add_right_cancel (b := l2) (by rw [hl_sum, htr, two_mul])
      rw [heq]
      exact heig_pow l2 ⟨1, one_ne_zero, by rw [hA, Matrix.mul_one]⟩
    · refine heig_pow l1 ⟨A - l2 • 1, h2, ?_⟩
      have h0 : A * (A - l2 • 1) - l1 • (A - l2 • 1) = 0 := by
        simpa [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul] using hfact
      exact sub_eq_zero.mp h0
  have hl2_pow : l2 ^ Fintype.card G = 1 := by
    by_cases h1 : A - l1 • 1 = 0
    · have hA : A = l1 • 1 := sub_eq_zero.mp h1
      have htr : A.trace = 2 * l1 := by
        rw [hA, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]; ring
      have heq : l2 = l1 := add_left_cancel (a := l1) (by rw [hl_sum, htr, two_mul])
      rw [heq]
      exact hl1_pow
    · refine heig_pow l2 ⟨A - l1 • 1, h1, ?_⟩
      have hfact' : (A - l2 • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (A - l1 • 1) = 0 := by
        have hch := cayley_hamilton_2x2 A
        rw [← hl_sum, ← hl_mul] at hch
        calc (A - l2 • 1) * (A - l1 • 1)
            = A * A - (l1 + l2) • A + (l1 * l2) • 1 := by
              simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
                Matrix.one_mul, Matrix.mul_one, add_smul, smul_sub, smul_smul]
              abel
          _ = 0 := hch
      have h0 : A * (A - l1 • 1) - l2 • (A - l1 • 1) = 0 := by
        simpa [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul] using hfact'
      exact sub_eq_zero.mp h0
  have hstar_inv : ∀ l : ℂ, l ^ Fintype.card G = 1 → star l = l⁻¹ := by
    intro l hl
    have hn : ‖l‖ ^ Fintype.card G = 1 := by rw [← norm_pow, hl, norm_one]
    have hnorm : ‖l‖ = 1 := by
      have hnonneg : 0 ≤ ‖l‖ := norm_nonneg l
      nlinarith [pow_eq_one_iff_of_nonneg hnonneg hpos.ne' |>.mp hn]
    have hnsq : Complex.normSq l = 1 := by
      rw [Complex.normSq_eq_norm_sq, hnorm, one_pow]
    have hmul : l * star l = 1 := by
      rw [Complex.star_def, Complex.mul_conj, hnsq, Complex.ofReal_one]
    exact eq_inv_of_mul_eq_one_right hmul
  have hl1_ne : l1 ≠ 0 := by
    intro h0; rw [h0, zero_pow hpos.ne'] at hl1_pow; exact zero_ne_one hl1_pow
  have hl2_ne : l2 ≠ 0 := by
    intro h0; rw [h0, zero_pow hpos.ne'] at hl2_pow; exact zero_ne_one hl2_pow
  change B.trace = star A.trace
  rw [htr_B, ← hl_sum, ← hl_mul, star_add, hstar_inv l1 hl1_pow, hstar_inv l2 hl2_pow]
  field_simp [hl1_ne, hl2_ne]
  ring

private lemma schur_norm_sq {H : Type} [Group H] [Fintype H]
    (R : H →* Matrix (Fin 2) (Fin 2) ℂ)
    (hirr : ∀ X : Matrix (Fin 2) (Fin 2) ℂ, (∀ h : H, X * R h = R h * X) →
      ∃ z : ℂ, X = z • (1 : Matrix (Fin 2) (Fin 2) ℂ)) :
    ∑ h : H, (R h).trace * (R h⁻¹).trace = (Fintype.card H : ℂ) := by
  have havg : ∀ M : Matrix (Fin 2) (Fin 2) ℂ,
      ∑ h : H, R h * M * R h⁻¹ = ((Fintype.card H : ℂ) * M.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    intro M
    let X : Matrix (Fin 2) (Fin 2) ℂ := ∑ h : H, R h * M * R h⁻¹
    have hcomm : ∀ h₀ : H, X * R h₀ = R h₀ * X := by
      intro h₀
      have h1 : X * R h₀ = ∑ h : H, R h * M * R (h⁻¹ * h₀) := by
        simp only [X, Finset.sum_mul, Matrix.mul_assoc, map_mul]
      have h2 : R h₀ * X = ∑ h : H, R (h₀ * h) * M * R h⁻¹ := by
        simp only [X, Finset.mul_sum, Matrix.mul_assoc, map_mul]
      rw [h1, h2]
      refine Fintype.sum_equiv (Equiv.mulLeft h₀⁻¹) _ _ ?_
      intro h
      change R h * M * R (h⁻¹ * h₀) = R (h₀ * (h₀⁻¹ * h)) * M * R (h₀⁻¹ * h)⁻¹
      rw [mul_inv_cancel_left, _root_.mul_inv_rev, inv_inv]
    obtain ⟨z, hz⟩ := hirr X hcomm
    have htrX : X.trace = (Fintype.card H : ℂ) * M.trace := by
      simp only [X, Matrix.trace_sum]
      have hterm : ∀ h : H, (R h * M * R h⁻¹).trace = M.trace := by
        intro h
        rw [Matrix.trace_mul_cycle, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mul]
      simp [hterm]
    have htr_z : X.trace = 2 * z := by
      rw [hz, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]; ring
    have hz_eq : z = (Fintype.card H : ℂ) * M.trace / 2 := by
      linear_combination (htrX - htr_z) / 2
    change X = _
    rw [hz, hz_eq]
  have hsum : ∑ i : Fin 2, ∑ j : Fin 2, (∑ h : H, R h * Matrix.single i j (1 : ℂ) * R h⁻¹) i j =
      ∑ h : H, (R h).trace * (R h⁻¹).trace := by
    calc ∑ i : Fin 2, ∑ j : Fin 2, (∑ h : H, R h * Matrix.single i j (1 : ℂ) * R h⁻¹) i j
        = ∑ h : H, ∑ i : Fin 2, ∑ j : Fin 2, (R h * Matrix.single i j (1 : ℂ) * R h⁻¹) i j := by
          simp_rw [Matrix.sum_apply]
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          congr 1; ext h; rw [Finset.sum_comm]
      _ = ∑ h : H, (R h).trace * (R h⁻¹).trace := by
          congr 1; ext h
          have hentry : ∀ i j : Fin 2,
              (R h * Matrix.single i j (1 : ℂ) * R h⁻¹) i j = R h i i * R h⁻¹ j j := by
            intro i j
            fin_cases i <;> fin_cases j <;>
              simp [Matrix.mul_apply, Matrix.single, Fin.sum_univ_two]
          simp_rw [hentry, ← Finset.mul_sum, ← Finset.sum_mul, Matrix.trace, Matrix.diag]
  rw [← hsum]
  have hrhs : ∀ i j : Fin 2,
      (∑ h : H, R h * Matrix.single i j (1 : ℂ) * R h⁻¹) i j =
        if i = j then (Fintype.card H : ℂ) / 2 else 0 := by
    intro i j
    rw [havg (Matrix.single i j (1 : ℂ))]
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.trace, Matrix.diag,
      Matrix.single]
    fin_cases i <;> fin_cases j <;> simp
  simp_rw [hrhs]
  simp
  ring

private lemma rep_rigidity
    (G : Type) [Group G] [Finite G] (H : Subgroup G) (hH : H.index ∣ 3)
    (R S : G →* Matrix (Fin 2) (Fin 2) ℂ)
    (hirrN : ∀ X : Matrix (Fin 2) (Fin 2) ℂ,
      (∀ g ∈ H.normalCore, X * R g = R g * X) →
      ∃ z : ℂ, X = z • (1 : Matrix (Fin 2) (Fin 2) ℂ))
    (hdet : ∀ g, (R g).det = (S g).det)
    (K : Subgroup H) (hK : K.index ∣ 2) (χ ψ : K →* ℂ)
    (hRK : ∀ k : K, (R k.val.val).trace = χ k + ψ k ∧ (R k.val.val).det = χ k * ψ k)
    (hSH : ∀ g : H, (S g.val).trace = if h : g ∈ K then χ ⟨g, h⟩ + ψ ⟨g, h⟩ else 0) :
    ∀ g, (R g).trace = (S g).trace := by
  classical
  have : Fintype G := Fintype.ofFinite G
  let RH : H →* Matrix (Fin 2) (Fin 2) ℂ := R.comp H.subtype
  let SH : H →* Matrix (Fin 2) (Fin 2) ℂ := S.comp H.subtype
  have hirrH : ∀ X : Matrix (Fin 2) (Fin 2) ℂ, (∀ h : H, X * RH h = RH h * X) →
      ∃ z : ℂ, X = z • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    intro X hX
    exact hirrN X (fun g hg => hX ⟨g, H.normalCore_le hg⟩)
  -- Step 1: Prove tr(R h) = tr(S h) for all h : H
  have htrH : ∀ h : H, (RH h).trace = (SH h).trace := by
    have hK_cases : K.index = 1 ∨ K.index = 2 := by
      have hpos : 0 < K.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
      have hle : K.index ≤ 2 := Nat.le_of_dvd (by norm_num) hK
      omega
    rcases hK_cases with hK1 | hK2
    · have hKtop : K = ⊤ := Subgroup.index_eq_one.mp hK1
      intro h
      have hm : h ∈ K := by rw [hKtop]; trivial
      change (R h.val).trace = (S h.val).trace
      rw [hSH h, dif_pos hm]
      exact (hRK ⟨h, hm⟩).1
    · have hschur : ∑ h : H, (RH h).trace * (RH h⁻¹).trace = (Fintype.card H : ℂ) :=
        schur_norm_sq RH hirrH
      have hschur_re : ∑ h : H, Complex.normSq (RH h).trace = (Fintype.card H : ℝ) := by
        have hre := congrArg Complex.re hschur
        rw [Complex.natCast_re, Complex.re_sum] at hre
        rw [← hre]
        congr 1; ext h
        rw [trace_inv_eq_star_trace RH h, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
      have hcardH : Fintype.card H = 2 * Fintype.card K := by
        have h := Subgroup.index_mul_card K
        rw [hK2, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h
        exact h.symm
      have hchar_inv : ∀ (μ : K →* ℂ) (k : K), μ k⁻¹ = star (μ k) := by
        intro μ k
        have hpow : (μ k) ^ Fintype.card K = 1 := by
          rw [← map_pow, pow_card_eq_one, map_one]
        have hnorm : ‖μ k‖ = 1 := by
          have hn : ‖μ k‖ ^ Fintype.card K = 1 := by rw [← norm_pow, hpow, norm_one]
          exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_pos.ne').mp hn
        have hmul : μ k * star (μ k) = 1 := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm, one_pow, Complex.ofReal_one]
        have hmul2 : μ k * μ k⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
        have hne : μ k ≠ 0 := by intro h0; rw [h0, zero_mul] at hmul; exact zero_ne_one hmul
        exact mul_left_cancel₀ hne (hmul2.trans hmul.symm)
      have hsum_char : ∀ (μ ν : K →* ℂ),
          ∑ k : K, μ k * ν k⁻¹ = if μ = ν then (Fintype.card K : ℂ) else 0 := by
        intro μ ν
        split_ifs with heq
        · subst heq
          simp only [← map_mul, mul_inv_cancel, map_one, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul, mul_one]
        · have hex : ∃ k₀ : K, μ k₀ * ν k₀⁻¹ ≠ 1 := by
            by_contra hall
            push Not at hall
            apply heq
            ext k
            have h1 := hall k
            have h2 : ν k * ν k⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
            have hne : ν k⁻¹ ≠ 0 := by intro h0; rw [h0, mul_zero] at h2; exact zero_ne_one h2
            exact mul_right_cancel₀ hne (h1.trans h2.symm)
          obtain ⟨k₀, hk₀⟩ := hex
          let Ssum := ∑ k : K, μ k * ν k⁻¹
          have hshift : (μ k₀ * ν k₀⁻¹) * Ssum = Ssum := by
            simp only [Ssum, Finset.mul_sum]
            refine Fintype.sum_equiv (Equiv.mulLeft k₀) _ _ ?_
            intro k
            change (μ k₀ * ν k₀⁻¹) * (μ k * ν k⁻¹) = μ (k₀ * k) * ν (k₀ * k)⁻¹
            rw [map_mul, _root_.mul_inv_rev, map_mul]
            ring
          have h0 : (μ k₀ * ν k₀⁻¹ - 1) * Ssum = 0 := by linear_combination hshift
          exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hk₀)
      have hsumK : ∑ k : K, Complex.normSq (RH k.val).trace ≥ (Fintype.card H : ℝ) := by
        have hsumK_c : ∑ k : K, (RH k.val).trace * (RH k.val⁻¹).trace =
            2 * (Fintype.card K : ℂ) + (if χ = ψ then (Fintype.card K : ℂ) else 0) +
              (if ψ = χ then (Fintype.card K : ℂ) else 0) := by
          have hterm : ∀ k : K, (RH k.val).trace * (RH k.val⁻¹).trace =
              1 + 1 + χ k * ψ k⁻¹ + ψ k * χ k⁻¹ := by
            intro k
            have h1 := (hRK k).1
            have h2 := (hRK k⁻¹).1
            have hχ1 : χ k * χ k⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
            have hψ1 : ψ k * ψ k⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
            change (R k.val.val).trace * (R (k⁻¹).val.val).trace = _
            rw [h1, h2]
            linear_combination hχ1 + hψ1
          simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul, mul_one, hsum_char χ ψ, hsum_char ψ χ]
          ring
        have hre := congrArg Complex.re hsumK_c
        rw [Complex.re_sum] at hre
        have hlhs : ∑ k : K, ((RH k.val).trace * (RH k.val⁻¹).trace).re =
            ∑ k : K, Complex.normSq (RH k.val).trace := by
          congr 1; ext k
          rw [trace_inv_eq_star_trace RH k.val, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
        rw [hlhs] at hre
        rw [hre, hcardH]
        split_ifs <;> simp
        linarith
      have hsplit : ∑ h : H, Complex.normSq (RH h).trace =
          (∑ h ∈ Finset.univ.filter (fun h : H => h ∈ K), Complex.normSq (RH h).trace) +
          (∑ h ∈ Finset.univ.filter (fun h : H => h ∉ K), Complex.normSq (RH h).trace) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun h : H => h ∈ K)]
      have hK_filt : (∑ h ∈ Finset.univ.filter (fun h : H => h ∈ K), Complex.normSq (RH h).trace) =
          ∑ k : K, Complex.normSq (RH k.val).trace := by
        refine Finset.sum_bij (fun h hh => ⟨h, (Finset.mem_filter.mp hh).2⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro h₁ _ h₂ _ heq; exact congrArg Subtype.val heq
        · intro k _; exact ⟨k.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, rfl⟩
        · intro _ _; rfl
      have hrest_le : (∑ h ∈ Finset.univ.filter (fun h : H => h ∉ K), Complex.normSq (RH h).trace) ≤ 0 := by
        linarith
      have hrest_nonneg : ∀ h ∈ Finset.univ.filter (fun h : H => h ∉ K), 0 ≤ Complex.normSq (RH h).trace :=
        fun h _ => Complex.normSq_nonneg _
      have hrest_eq : (∑ h ∈ Finset.univ.filter (fun h : H => h ∉ K), Complex.normSq (RH h).trace) = 0 :=
        le_antisymm hrest_le (Finset.sum_nonneg hrest_nonneg)
      have hzero_out : ∀ h : H, h ∉ K → (RH h).trace = 0 := by
        intro h hh
        have hnsq0 : Complex.normSq (RH h).trace = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg hrest_nonneg).mp hrest_eq h
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩)
        exact Complex.normSq_eq_zero.mp hnsq0
      intro h
      change (R h.val).trace = (S h.val).trace
      rw [hSH h]
      split_ifs with hh
      · exact (hRK ⟨h, hh⟩).1
      · exact hzero_out h hh
  -- Step 2: Intertwiner P between RH and SH with P * Q = 1
  let A_op : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ :=
    fun M => ∑ h : H, RH h * M * SH h⁻¹
  let B_op : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ :=
    fun N => ∑ h : H, SH h * N * RH h⁻¹
  have hA_int : ∀ M (h₀ : H), RH h₀ * A_op M = A_op M * SH h₀ := by
    intro M h₀
    simp only [A_op, Finset.mul_sum, Finset.sum_mul, Matrix.mul_assoc, ← map_mul]
    refine Fintype.sum_equiv (Equiv.mulLeft h₀) _ _ ?_
    intro h
    rw [← Matrix.mul_assoc, ← map_mul]
    change RH (h₀ * h) * (M * SH h⁻¹) = RH (h₀ * h) * (M * SH ((h₀ * h)⁻¹ * h₀))
    rw [_root_.mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  have hB_int : ∀ N (h₀ : H), SH h₀ * B_op N = B_op N * RH h₀ := by
    intro N h₀
    simp only [B_op, Finset.mul_sum, Finset.sum_mul, Matrix.mul_assoc, ← map_mul]
    refine Fintype.sum_equiv (Equiv.mulLeft h₀) _ _ ?_
    intro h
    rw [← Matrix.mul_assoc, ← map_mul]
    change SH (h₀ * h) * (N * RH h⁻¹) = SH (h₀ * h) * (N * RH ((h₀ * h)⁻¹ * h₀))
    rw [_root_.mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  have hAB_sum : ∑ i : Fin 2, ∑ j : Fin 2,
      (A_op (Matrix.single i j (1 : ℂ)) * B_op (Matrix.single j i (1 : ℂ))).trace =
      (Fintype.card H : ℂ) ^ 2 := by
    have hinner : ∀ h₁ h₂ : H,
        ∑ i : Fin 2, ∑ j : Fin 2,
          (RH h₁ * Matrix.single i j (1 : ℂ) * SH h₁⁻¹ *
            (SH h₂ * Matrix.single j i (1 : ℂ) * RH h₂⁻¹)).trace =
        (RH (h₂⁻¹ * h₁)).trace * (SH (h₁⁻¹ * h₂)).trace := by
      intro h₁ h₂
      have hterm : ∀ i j : Fin 2,
          (RH h₁ * Matrix.single i j (1 : ℂ) * SH h₁⁻¹ *
            (SH h₂ * Matrix.single j i (1 : ℂ) * RH h₂⁻¹)).trace =
          RH (h₂⁻¹ * h₁) i i * SH (h₁⁻¹ * h₂) j j := by
        intro i j
        have h1 : RH h₁ * Matrix.single i j (1 : ℂ) * SH h₁⁻¹ *
            (SH h₂ * Matrix.single j i (1 : ℂ) * RH h₂⁻¹) =
            (RH h₁ * Matrix.single i j (1 : ℂ) * SH (h₁⁻¹ * h₂) * Matrix.single j i (1 : ℂ)) * RH h₂⁻¹ := by
          simp only [map_mul, Matrix.mul_assoc]
        rw [h1, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
          ← map_mul (f := RH)]
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single, Fin.sum_univ_two]
      simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul, Matrix.trace, Matrix.diag]
    calc ∑ i : Fin 2, ∑ j : Fin 2,
            (A_op (Matrix.single i j (1 : ℂ)) * B_op (Matrix.single j i (1 : ℂ))).trace
        = ∑ i : Fin 2, ∑ j : Fin 2, ∑ h₁ : H, ∑ h₂ : H,
            (RH h₁ * Matrix.single i j (1 : ℂ) * SH h₁⁻¹ *
              (SH h₂ * Matrix.single j i (1 : ℂ) * RH h₂⁻¹)).trace := by
          congr 1; ext i; congr 1; ext j
          simp only [A_op, B_op, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm, Matrix.trace_sum]
          congr 1; ext h₁
          rw [Matrix.trace_sum]
      _ = ∑ h₁ : H, ∑ h₂ : H, ∑ i : Fin 2, ∑ j : Fin 2,
            (RH h₁ * Matrix.single i j (1 : ℂ) * SH h₁⁻¹ *
              (SH h₂ * Matrix.single j i (1 : ℂ) * RH h₂⁻¹)).trace := by
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          congr 1; ext h₁
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
      _ = ∑ h₁ : H, ∑ h₂ : H, (RH (h₂⁻¹ * h₁)).trace * (SH (h₁⁻¹ * h₂)).trace := by
          congr 1; ext h₁; congr 1; ext h₂; exact hinner h₁ h₂
      _ = ∑ h₁ : H, ∑ h : H, (RH h).trace * (RH h⁻¹).trace := by
          congr 1; ext h₁
          refine Fintype.sum_equiv ((Equiv.inv H).trans (Equiv.mulRight h₁)) _ _ ?_
          intro h₂
          have heq1 : ((Equiv.inv H).trans (Equiv.mulRight h₁)) h₂ = h₂⁻¹ * h₁ := rfl
          have heq2 : (h₂⁻¹ * h₁)⁻¹ = h₁⁻¹ * h₂ := by rw [_root_.mul_inv_rev, inv_inv]
          rw [heq1, heq2, htrH, htrH]
      _ = (Fintype.card H : ℂ) ^ 2 := by
          simp_rw [schur_norm_sq RH hirrH, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sq]
  have hex_ij : ∃ i j : Fin 2,
      (A_op (Matrix.single i j (1 : ℂ)) * B_op (Matrix.single j i (1 : ℂ))).trace ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : ∑ i : Fin 2, ∑ j : Fin 2,
        (A_op (Matrix.single i j (1 : ℂ)) * B_op (Matrix.single j i (1 : ℂ))).trace = 0 := by
      simp [hall]
    rw [hAB_sum] at h0
    have hcard_ne : (Fintype.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    exact pow_ne_zero 2 hcard_ne h0
  obtain ⟨i₀, j₀, hij₀⟩ := hex_ij
  let P := A_op (Matrix.single i₀ j₀ (1 : ℂ))
  let B₀ := B_op (Matrix.single j₀ i₀ (1 : ℂ))
  have hPB_comm : ∀ h : H, (P * B₀) * RH h = RH h * (P * B₀) := by
    intro h
    calc (P * B₀) * RH h = P * (B₀ * RH h) := Matrix.mul_assoc _ _ _
      _ = P * (SH h * B₀) := by rw [← hB_int _ h]
      _ = (P * SH h) * B₀ := (Matrix.mul_assoc _ _ _).symm
      _ = (RH h * P) * B₀ := by rw [← hA_int _ h]
      _ = RH h * (P * B₀) := Matrix.mul_assoc _ _ _
  obtain ⟨z, hz⟩ := hirrH (P * B₀) hPB_comm
  have hz_ne : z ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hz
    rw [hz] at hij₀
    exact hij₀ (by simp)
  let Q := z⁻¹ • B₀
  have hPQ : P * Q = 1 := by
    dsimp only [Q]
    rw [Matrix.mul_smul, hz, smul_smul, inv_mul_cancel₀ hz_ne, one_smul]
  have hQP : Q * P = 1 := by
    have hdetP : P.det ≠ 0 := by
      intro h0
      have h1 : (P * Q).det = 1 := by rw [hPQ, Matrix.det_one]
      rw [Matrix.det_mul, h0, zero_mul] at h1
      exact zero_ne_one h1
    have hQ_eq : Q = P.det⁻¹ • Matrix.adjugate P := by
      calc Q = (1 : Matrix (Fin 2) (Fin 2) ℂ) * Q := (Matrix.one_mul Q).symm
        _ = (P.det⁻¹ • (Matrix.adjugate P * P)) * Q := by
          rw [Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hdetP, one_smul]
        _ = P.det⁻¹ • (Matrix.adjugate P * (P * Q)) := by
          rw [Matrix.smul_mul, Matrix.mul_assoc]
        _ = P.det⁻¹ • Matrix.adjugate P := by rw [hPQ, Matrix.mul_one]
    rw [hQ_eq, Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hdetP, one_smul]
  -- Define conjugate representation S'(g) = P * S(g) * Q
  let S' : G →* Matrix (Fin 2) (Fin 2) ℂ :=
    { toFun := fun g => P * S g * Q
      map_one' := by simp [hPQ]
      map_mul' := fun g₁ g₂ => by
        calc P * S (g₁ * g₂) * Q = P * (S g₁ * S g₂) * Q := by rw [map_mul]
          _ = P * S g₁ * (Q * P) * S g₂ * Q := by simp only [hQP, Matrix.mul_one, Matrix.mul_assoc]
          _ = (P * S g₁ * Q) * (P * S g₂ * Q) := by simp only [Matrix.mul_assoc] }
  have hS'_tr : ∀ g, (S' g).trace = (S g).trace := by
    intro g
    change (P * S g * Q).trace = (S g).trace
    rw [Matrix.trace_mul_cycle, hQP, Matrix.one_mul]
  have hS'_det : ∀ g, (S' g).det = (R g).det := by
    intro g
    change (P * S g * Q).det = (R g).det
    rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hPQ, Matrix.det_one,
      one_mul, hdet]
  have hS'_H : ∀ h ∈ H, S' h = R h := by
    intro h hh
    change P * S h * Q = R h
    have hint : RH ⟨h, hh⟩ * P = P * SH ⟨h, hh⟩ := hA_int _ ⟨h, hh⟩
    change R h * P = P * S h at hint
    rw [← hint, Matrix.mul_assoc, hPQ, Matrix.mul_one]
  -- Step 3: For every g ∈ G, S' g * R g⁻¹ commutes with R(H.normalCore)
  have hscale : ∀ g : G, ∃ c : ℂ, S' g = c • R g := by
    intro g
    have hcommN : ∀ n ∈ H.normalCore, (S' g * R g⁻¹) * R n = R n * (S' g * R g⁻¹) := by
      intro n hn
      have hconj_mem : g⁻¹ * n * g ∈ H.normalCore := by
        have hnorm : H.normalCore.Normal := Subgroup.normalCore_normal H
        have := hnorm.conj_mem n hn g⁻¹
        simpa [mul_assoc] using this
      have hconj_H : g⁻¹ * n * g ∈ H := H.normalCore_le hconj_mem
      have hn_H : n ∈ H := H.normalCore_le hn
      have h1 : R g⁻¹ * R n * R g = S' g⁻¹ * R n * S' g := by
        have hL : R g⁻¹ * R n * R g = R (g⁻¹ * n * g) := by simp [map_mul]
        have hR : S' g⁻¹ * R n * S' g = S' (g⁻¹ * n * g) := by
          rw [← hS'_H n hn_H]; simp [map_mul]
        rw [hL, hR, hS'_H _ hconj_H]
      have hSS : S' g * S' g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
      have hRR : R g * R g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
      calc (S' g * R g⁻¹) * R n
          = S' g * (R g⁻¹ * R n * R g) * R g⁻¹ := by
            simp only [Matrix.mul_assoc, hRR, Matrix.mul_one]
        _ = S' g * (S' g⁻¹ * R n * S' g) * R g⁻¹ := by rw [h1]
        _ = (S' g * S' g⁻¹) * R n * (S' g * R g⁻¹) := by simp only [Matrix.mul_assoc]
        _ = R n * (S' g * R g⁻¹) := by rw [hSS, Matrix.one_mul]
    obtain ⟨c, hc⟩ := hirrN (S' g * R g⁻¹) hcommN
    refine ⟨c, ?_⟩
    have hRR : R g⁻¹ * R g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    calc S' g = (S' g * R g⁻¹) * R g := by rw [Matrix.mul_assoc, hRR, Matrix.mul_one]
      _ = (c • 1) * R g := by rw [hc]
      _ = c • R g := by rw [Matrix.smul_mul, Matrix.one_mul]
  let cf : G → ℂ := fun g => Classical.choose (hscale g)
  have hcf : ∀ g, S' g = cf g • R g := fun g => Classical.choose_spec (hscale g)
  have hR_ne : ∀ g, R g ≠ 0 := by
    intro g h0
    have h1 : R g * R g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    rw [h0, Matrix.zero_mul] at h1
    exact zero_ne_one h1
  have hcf_sq : ∀ g, cf g ^ 2 = 1 := by
    intro g
    have hd := hS'_det g
    rw [hcf g, Matrix.det_smul, Fintype.card_fin] at hd
    have hdet_ne : (R g).det ≠ 0 := by
      intro h0
      have h1 : (R g * R g⁻¹).det = 1 := by rw [← map_mul, mul_inv_cancel, map_one, Matrix.det_one]
      rw [Matrix.det_mul, h0, zero_mul] at h1
      exact zero_ne_one h1
    exact mul_right_cancel₀ hdet_ne (by simpa using hd)
  have hcf_ne : ∀ g, cf g ≠ 0 := by
    intro g h0; have := hcf_sq g; rw [h0, zero_pow (by norm_num)] at this; exact zero_ne_one this
  let cHom : G →* ℂˣ :=
    { toFun := fun g => Units.mk0 (cf g) (hcf_ne g)
      map_one' := by
        apply Units.ext
        have h1 := hcf 1
        rw [map_one, map_one] at h1
        have hsub : (cf 1 - 1) • (1 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
          rw [sub_smul, one_smul, ← h1, sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right one_ne_zero)
      map_mul' := fun g₁ g₂ => by
        apply Units.ext
        have h1 := hcf (g₁ * g₂)
        rw [map_mul, map_mul, hcf g₁, hcf g₂, Matrix.smul_mul, Matrix.mul_smul, smul_smul] at h1
        have hsub : (cf (g₁ * g₂) - cf g₁ * cf g₂) • R (g₁ * g₂) = 0 := by
          rw [sub_smul, map_mul, ← h1, sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right (hR_ne (g₁ * g₂))) }
  have hH_le_ker : H ≤ cHom.ker := by
    intro h hh
    rw [MonoidHom.mem_ker]
    apply Units.ext
    have h1 := hcf h
    rw [hS'_H h hh] at h1
    have hsub : (cf h - 1) • R h = 0 := by rw [sub_smul, one_smul, ← h1, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right (hR_ne h))
  have hidx3 : cHom.ker.index ∣ 3 := (Subgroup.index_dvd_of_le hH_le_ker).trans hH
  have hidx2 : cHom.ker.index ∣ 2 := by
    have hcard_range : Nat.card cHom.range = cHom.ker.index := by
      have e := QuotientGroup.quotientKerEquivRange cHom
      rw [← Nat.card_congr e.toEquiv]
      rfl
    rw [← hcard_range]
    have hsub : (Set.range (fun g => cHom g)) ⊆ {1, Units.mk0 (-1 : ℂ) (by norm_num)} := by
      rintro u ⟨g, rfl⟩
      have hsq : cf g ^ 2 = 1 := hcf_sq g
      rcases sq_eq_one_iff.mp hsq with h1 | hm1
      · left; apply Units.ext; exact h1
      · right; apply Units.ext; exact hm1
    have hle2 : Nat.card cHom.range ≤ 2 := by
      have : Fintype cHom.range := Fintype.ofFinite _
      have hcard_le : (Finset.univ.image (fun x : cHom.range => x.1)).card ≤
          ({(1 : ℂˣ), Units.mk0 (-1 : ℂ) (by norm_num)} : Finset ℂˣ).card := by
        refine Finset.card_le_card ?_
        intro u hu
        obtain ⟨⟨u', g, rfl⟩, _, rfl⟩ := Finset.mem_image.mp hu
        have := hsub ⟨g, rfl⟩
        simpa using this
      have himg : (Finset.univ.image (fun x : cHom.range => x.1)).card = Fintype.card cHom.range :=
        Finset.card_image_of_injective _ Subtype.val_injective
      have h2 : ({(1 : ℂˣ), Units.mk0 (-1 : ℂ) (by norm_num)} : Finset ℂˣ).card ≤ 2 :=
        Finset.card_le_two
      rw [Nat.card_eq_fintype_card]
      omega
    have hpos : 0 < Nat.card cHom.range := Nat.card_pos
    have hcases : Nat.card cHom.range = 1 ∨ Nat.card cHom.range = 2 := by omega
    rcases hcases with h1 | h2
    · rw [h1]; exact one_dvd 2
    · rw [h2]
  have hidx1 : cHom.ker.index = 1 := by
    have hcop : Nat.Coprime 3 2 := by norm_num
    exact Nat.dvd_one.mp (Nat.dvd_gcd hidx3 hidx2)
  have hker_top : cHom.ker = ⊤ := Subgroup.index_eq_one.mp hidx1
  intro g
  have hg : g ∈ cHom.ker := by rw [hker_top]; trivial
  have hcg : cf g = 1 := by
    have := congrArg Units.val (MonoidHom.mem_ker.mp hg)
    exact this
  rw [← hS'_tr g, hcf g, hcg, one_smul]

end OMA.P_HasseWeil_RepRigidity

theorem OMA.solution :
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H4 :=
  OMA.P_HasseWeil_RepRigidity.rep_rigidity
