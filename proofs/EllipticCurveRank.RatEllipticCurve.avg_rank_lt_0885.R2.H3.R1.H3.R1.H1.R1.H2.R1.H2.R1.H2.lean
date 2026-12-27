import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-! The positive-discriminant axis has vanishing relative density. -/

-- Credit: @bigdegenenergy

namespace OMA.P_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2

open EllipticCurveRank EllipticCurveRank.RatEllipticCurve Filter

private lemma heightLE_finite (H : ℕ) : (heightLE H).Finite := by
  let f : RatEllipticCurve → ℤ × ℤ := fun E => (E.A, E.B)
  have hinj : Function.Injective f := by
    intro E₁ E₂ h
    cases E₁
    cases E₂
    simp only [f, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
  let S : Set (ℤ × ℤ) := Set.Icc (-(H : ℤ)) H ×ˢ Set.Icc (-(H : ℤ)) H
  have hS : S.Finite := (Set.finite_Icc (-(H : ℤ)) H).prod (Set.finite_Icc (-(H : ℤ)) H)
  have himg : (f '' heightLE H) ⊆ S := by
    rintro _ ⟨E, hE, rfl⟩
    have hA3 : 4 * E.A.natAbs ^ 3 ≤ H := (le_max_left _ _).trans hE
    have hB2 : 27 * E.B.natAbs ^ 2 ≤ H := (le_max_right _ _).trans hE
    have hA : E.A.natAbs ≤ H := by
      have ha1 : E.A.natAbs ≤ E.A.natAbs ^ 3 := by
        rcases Nat.eq_zero_or_pos E.A.natAbs with h0 | hpos
        · simp [h0]
        · exact Nat.le_self_pow (by decide : 3 ≠ 0) _
      omega
    have hB : E.B.natAbs ≤ H := by
      have hb1 : E.B.natAbs ≤ E.B.natAbs ^ 2 := by
        rcases Nat.eq_zero_or_pos E.B.natAbs with h0 | hpos
        · simp [h0]
        · exact Nat.le_self_pow (by decide : 2 ≠ 0) _
      omega
    dsimp [f]
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  exact (hS.subset himg).of_finite_image hinj.injOn

private theorem curve_eq {E F : RatEllipticCurve} (hA : E.A = F.A) (hB : E.B = F.B) :
    E = F := by
  cases E
  cases F
  cases hA
  cases hB
  rfl

private def positiveLocus (H : ℕ) : Set RatEllipticCurve :=
  {E ∈ heightLE H | 4 * E.A ^ 3 + 27 * E.B ^ 2 < 0}

private def genericLocus (H : ℕ) : Set RatEllipticCurve :=
  {E ∈ heightLE H | E.A ≠ 0 ∧ E.B ≠ 0 ∧ 4 * E.A ^ 3 + 27 * E.B ^ 2 < 0}

private def axis (H : ℕ) : Set RatEllipticCurve :=
  {E ∈ positiveLocus H | E.B = 0}

private def largeAxis (H k : ℕ) : Set RatEllipticCurve :=
  {E ∈ axis H | k < E.A.natAbs}

private lemma a_neg (E : RatEllipticCurve) (h : 4 * E.A ^ 3 + 27 * E.B ^ 2 < 0) :
    E.A < 0 := by
  by_contra! ha
  have hn : 0 ≤ 4 * E.A ^ 3 + 27 * E.B ^ 2 := by positivity
  omega

private theorem count_split (H : ℕ) :
    (axis H).ncard + (genericLocus H).ncard = (positiveLocus H).ncard := by
  have hsub : genericLocus H ⊆ positiveLocus H := fun _ hE => ⟨hE.1, hE.2.2.2⟩
  have haxis : positiveLocus H \ genericLocus H = axis H := by
    ext E
    change (E ∈ positiveLocus H ∧ E ∉ genericLocus H) ↔
      (E ∈ positiveLocus H ∧ E.B = 0)
    constructor
    · rintro ⟨hE, hg⟩
      refine ⟨hE, ?_⟩
      by_contra hb
      exact hg ⟨hE.1, (a_neg E hE.2).ne, hb, hE.2⟩
    · rintro ⟨hE, hB⟩
      exact ⟨hE, fun hg => hg.2.2.1 hB⟩
  rw [← haxis]
  exact Set.ncard_sdiff_add_ncard_of_subset hsub
    ((heightLE_finite H).subset fun _ hE => hE.1)

private theorem count_small (H k : ℕ) :
    (axis H).ncard ≤ (largeAxis H k).ncard + (k + 1) := by
  have hsub : largeAxis H k ⊆ axis H := fun _ hE => hE.1
  have hfin : (axis H).Finite := (heightLE_finite H).subset fun _ hE => hE.1.1
  let small := axis H \ largeAxis H k
  have key : ∀ E : small, E.1.A.natAbs ≤ k := by
    intro E
    by_contra! h
    exact E.2.2 ⟨E.2.1, h⟩
  let f : small → Fin (k + 1) := fun E => ⟨E.1.A.natAbs, Nat.lt_succ_of_le (key E)⟩
  have hf : Function.Injective f := by
    intro E F h
    have hA := congrArg Fin.val h
    change E.1.A.natAbs = F.1.A.natAbs at hA
    have hE := a_neg E.1 E.2.1.1.2
    have hF := a_neg F.1 F.2.1.1.2
    have hB : E.1.B = F.1.B := E.2.1.2.trans F.2.1.2.symm
    apply Subtype.ext
    have hAA : E.1.A = F.1.A := by omega
    exact curve_eq hAA hB
  have hs : small.ncard ≤ k + 1 := by
    simpa using Nat.card_le_card_of_injective f hf
  have he := Set.ncard_sdiff_add_ncard_of_subset hsub hfin
  change small.ncard + (largeAxis H k).ncard = (axis H).ncard at he
  omega

private def primeAxis (p : ℕ) (hp : p.Prime) : RatEllipticCurve where
  A := -(p : ℤ)
  B := 0
  reduced q hq hd := by
    have hd' : q ^ 4 ∣ p := by
      exact_mod_cast Int.dvd_neg.mp hd.1
    have hqp := (Nat.prime_dvd_prime_iff_eq hq hp).mp
      ((dvd_pow_self q (by decide : 4 ≠ 0)).trans hd')
    have hle := Nat.le_of_dvd hp.pos hd'
    rw [hqp] at hle
    have hlt : p < p ^ (4 : ℕ) := by
      simpa only [pow_one] using (pow_lt_pow_right₀ hp.one_lt (by decide : 1 < 4))
    exact (not_lt_of_ge hle) hlt
  Δ_ne_zero := by
    have hp' : (0 : ℤ) < p := by exact_mod_cast hp.pos
    simpa using (show 4 * (-(p : ℤ)) ^ 3 ≠ 0 by
      exact mul_ne_zero (by norm_num) (pow_ne_zero 3 (by omega)))

private theorem count_large (k : ℕ) : ∀ᶠ H : ℕ in atTop, k + 1 ≤ (largeAxis H k).ncard := by
  classical
  let p : Fin (k + 1) → ℕ := fun i => Nat.nth Nat.Prime (k + 1 + i.val)
  have hprime (i) : (p i).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  let E (i) := primeAxis (p i) (hprime i)
  let X := Finset.univ.sup fun i => (E i).naiveHeight
  filter_upwards [eventually_ge_atTop X] with H hH
  have he (i) : E i ∈ largeAxis H k := by
    have hp : 0 < (p i : ℤ) := by exact_mod_cast (hprime i).pos
    refine ⟨⟨⟨?_, ?_⟩, rfl⟩, ?_⟩
    · exact (Finset.le_sup (f := fun j => (E j).naiveHeight) (Finset.mem_univ i)).trans hH
    · change 4 * (-(p i : ℤ)) ^ 3 + 27 * (0 : ℤ) ^ 2 < 0
      have hcube : (0 : ℤ) < (p i : ℤ) ^ 3 := by positivity
      linarith only [show (-(p i : ℤ)) ^ 3 = -((p i : ℤ) ^ 3) by ring, hcube]
    · change k < (-(p i : ℤ)).natAbs
      simp only [Int.natAbs_neg, Int.natAbs_natCast]
      exact (show k < k + 1 + i.val by omega).trans_le
        ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).id_le _)
  let f : Fin (k + 1) → largeAxis H k := fun i => ⟨E i, he i⟩
  have hf : Function.Injective f := by
    intro i j h
    have hA := congrArg (fun x : largeAxis H k => x.1.A) h
    change -(p i : ℤ) = -(p j : ℤ) at hA
    have hpij : p i = p j := by omega
    have hij := Nat.nth_injective Nat.infinite_setOfPred_prime hpij
    exact Fin.ext (Nat.add_left_cancel hij)
  have : Finite (largeAxis H k) :=
    ((heightLE_finite H).subset (show largeAxis H k ⊆ heightLE H from fun _ h => h.1.1.1)).to_subtype
  simpa using Nat.card_le_card_of_injective f hf

private lemma moved_disc {H m : ℕ} (E : largeAxis H (m + 7)) (i : Fin m) :
    4 * E.1.A ^ 3 + 27 * ((i.val : ℤ) + 1) ^ 2 < 0 := by
  have ha := a_neg E.1 E.2.1.1.2
  let a : ℤ := E.1.A.natAbs
  have ha_eq : E.1.A = -a := by dsimp [a]; omega
  have hlarge : m + 7 < E.1.A.natAbs := E.2.2
  have hb : (i.val : ℤ) + 1 ≤ a := by dsimp [a]; omega
  have hab : 27 * ((i.val : ℤ) + 1) ^ 2 ≤ 27 * a ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb 2) (by norm_num)
  have hk : 0 < 4 * a - 27 := by dsimp [a]; omega
  have ha0 : 0 < a := by dsimp [a]; omega
  have hh := mul_pos hk (pow_pos ha0 2)
  rw [ha_eq]
  nlinarith only [hab, hh, show (-a) ^ 3 = -(a ^ 3) by ring]

private def moveAxis {H m : ℕ} (E : largeAxis H (m + 7)) (i : Fin m) : RatEllipticCurve where
  A := E.1.A
  B := (i.val : ℤ) + 1
  reduced q hq hd := E.1.reduced q hq ⟨hd.1, by rw [E.2.1.2]; exact dvd_zero _⟩
  Δ_ne_zero := (moved_disc E i).ne

private theorem count_moves (H m : ℕ) :
    m * (largeAxis H (m + 7)).ncard ≤ (genericLocus H).ncard := by
  classical
  have hmem (i : Fin m) (E : largeAxis H (m + 7)) : moveAxis E i ∈ genericLocus H := by
    refine ⟨?_, (a_neg E.1 E.2.1.1.2).ne, by change (i.val : ℤ) + 1 ≠ 0; omega,
      moved_disc E i⟩
    have hH : 4 * E.1.A.natAbs ^ 3 ≤ H := (le_max_left _ _).trans E.2.1.1.1
    have ha := a_neg E.1 E.2.1.1.2
    have hA : E.1.A = -(E.1.A.natAbs : ℤ) := by omega
    have hB : ((i.val : ℤ) + 1).natAbs = i.val + 1 := by omega
    have hd := moved_disc E i
    rw [hA] at hd
    have hd' : (27 * (i.val + 1) ^ 2 : ℕ) ≤ 4 * E.1.A.natAbs ^ 3 := by
      exact_mod_cast
        (show (27 : ℤ) * ((i.val : ℤ) + 1) ^ 2 ≤ 4 * (E.1.A.natAbs : ℤ) ^ 3 by
          linarith only [hd, show (-(E.1.A.natAbs : ℤ)) ^ 3 =
            -((E.1.A.natAbs : ℤ) ^ 3) by ring])
    change max (4 * E.1.A.natAbs ^ 3) (27 * ((i.val : ℤ) + 1).natAbs ^ 2) ≤ H
    rw [hB]
    exact max_le hH (hd'.trans hH)
  let f : Fin m × largeAxis H (m + 7) → genericLocus H :=
    fun (i, E) => ⟨moveAxis E i, hmem i E⟩
  have hf : Function.Injective f := by
    rintro ⟨i, E⟩ ⟨j, F⟩ h
    have hA := congrArg (fun x : genericLocus H => x.1.A) h
    change E.1.A = F.1.A at hA
    have hB := congrArg (fun x : genericLocus H => x.1.B) h
    change (i.val : ℤ) + 1 = (j.val : ℤ) + 1 at hB
    have hi : i = j := Fin.ext (by omega)
    have hE : E = F := Subtype.ext
      (curve_eq hA (E.2.1.2.trans F.2.1.2.symm))
    exact Prod.ext hi hE
  have : Finite (genericLocus H) :=
    ((heightLE_finite H).subset (show genericLocus H ⊆ heightLE H from fun _ h => h.1)).to_subtype
  simpa [Nat.card_prod] using Nat.card_le_card_of_injective f hf

theorem axis_density :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ H : ℕ in atTop,
      ((positiveLocus H).ncard : ℝ) ≤ (1 + δ) * ((genericLocus H).ncard : ℝ) := by
  intro δ hδ
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / δ)
  have hscale : (2 : ℝ) ≤ δ * (m : ℝ) := by
    have h := (div_lt_iff₀ hδ).mp hm
    linarith only [h, mul_comm δ (m : ℝ)]
  filter_upwards [count_large (m + 7)] with H hlarge
  have hsmall := count_small H (m + 7)
  have haxis : ((axis H).ncard : ℝ) ≤ 2 * ((largeAxis H (m + 7)).ncard : ℝ) := by
    exact_mod_cast (show (axis H).ncard ≤ 2 * (largeAxis H (m + 7)).ncard by omega)
  have hmoves : (m : ℝ) * ((largeAxis H (m + 7)).ncard : ℝ) ≤
      ((genericLocus H).ncard : ℝ) := by exact_mod_cast count_moves H m
  have hbound : ((axis H).ncard : ℝ) ≤ δ * ((genericLocus H).ncard : ℝ) :=
    calc
      _ ≤ 2 * ((largeAxis H (m + 7)).ncard : ℝ) := haxis
      _ ≤ (δ * (m : ℝ)) * ((largeAxis H (m + 7)).ncard : ℝ) :=
        mul_le_mul_of_nonneg_right hscale (Nat.cast_nonneg _)
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hmoves hδ.le
  have hsum : ((axis H).ncard : ℝ) + ((genericLocus H).ncard : ℝ) =
      ((positiveLocus H).ncard : ℝ) := by exact_mod_cast count_split H
  linarith only [hsum, hbound]

end OMA.P_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2

theorem OMA.solution : OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 :=
  OMA.P_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2.axis_density
