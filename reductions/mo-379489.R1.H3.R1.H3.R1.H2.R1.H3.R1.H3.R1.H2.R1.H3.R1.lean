import OMAReductions.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1

open OMA.S_mo_379489 MeasureTheory Set Metric
open scoped ENNReal

private theorem ball_subset_tube (δ : ℝ) (p : (Direction 3 × Space 3)) :
    closedBall p.2 δ ⊆ {x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : Space 3)) ≤ δ} := by
  intro x hx
  exact ⟨0, by simp, by simpa using hx⟩

private theorem measurable_tube (δ : ℝ) (p : (Direction 3 × Space 3)) : MeasurableSet ({x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : Space 3)) ≤ δ}) := by
  have heq : {x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : Space 3)) ≤ δ} =
      (fun z : ℝ × Space 3 => p.2 + z.1 • (p.1 : Space 3) + z.2) ''
        (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : Space 3) δ) := by
    ext x
    constructor
    · rintro ⟨t, ht, hd⟩
      refine ⟨(t, x - (p.2 + t • (p.1 : Space 3))), ⟨ht, ?_⟩, add_sub_cancel _ _⟩
      simpa only [mem_closedBall, dist_zero_right, dist_eq_norm, sub_zero] using hd
    · rintro ⟨⟨t, u⟩, ⟨ht, hu⟩, rfl⟩
      refine ⟨t, ht, ?_⟩
      simpa [mem_closedBall, dist_eq_norm] using hu
  rw [heq]
  exact ((isCompact_Icc.prod (isCompact_closedBall _ _)).image (by fun_prop)).isClosed.measurableSet

private theorem tube_bounded (δ : ℝ) (hδ : δ ≤ 1 / 2) (q : (Direction 3 × Space 3)) (hq : ‖q.2‖ ≤ 2) :
    {x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1, dist x (q.2 + t • (q.1 : Space 3)) ≤ δ} ⊆ closedBall (0 : Space 3) 4 := by
  rintro x ⟨t, ht, hdxt⟩
  have huq : ‖(q.1 : Space 3)‖ = 1 := by
    simpa [mem_sphere, dist_zero_right] using q.1.property
  let y := q.2 + t • (q.1 : Space 3)
  have hcent : ‖y‖ ≤ 3 := by
    dsimp [y]
    apply (norm_add_le _ _).trans
    rw [norm_smul, huq, mul_one, Real.norm_eq_abs, abs_of_nonneg ht.1]
    linarith [ht.2]
  rw [mem_closedBall, dist_zero_right]
  have hxy : ‖x - y‖ ≤ δ := by exact (dist_eq_norm x y) ▸ hdxt
  calc
    ‖x‖ = ‖(x - y) + y‖ := by rw [sub_add_cancel]
    _ ≤ ‖x - y‖ + ‖y‖ := norm_add_le (x - y) y
    _ ≤ 4 := by linarith

private theorem compact_convex_test (δ : ℝ) (hδ : δ ≤ 1 / 2)
    (K : Set (Space 3)) (hK : Convex ℝ K) (F : Finset (Direction 3 × Space 3))
    (hbd : ∀ p ∈ F, ‖p.2‖ ≤ 2) (hcontained : ∀ p ∈ F, {x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : Space 3)) ≤ δ} ⊆ K) :
    ∃ C : Set (Space 3), IsCompact C ∧ Convex ℝ C ∧ volume C ≤ volume K ∧
      ∀ p ∈ F, {x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : Space 3)) ≤ δ} ⊆ C := by
  let K₀ := K ∩ closedBall (0 : Space 3) 4
  let C := closure K₀
  have hcompact : IsCompact C :=
    (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
      (closure_minimal inter_subset_right isClosed_closedBall)
  have hconvex : Convex ℝ K₀ := hK.inter (convex_closedBall _ _)
  have hCvol : volume C ≤ volume K := by
    change volume (closure K₀) ≤ volume K
    rw [measure_closure_of_null_frontier (hconvex.addHaar_frontier volume)]
    exact measure_mono inter_subset_left
  have htC (q : (Direction 3 × Space 3)) (hq : q ∈ F) : {x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1, dist x (q.2 + t • (q.1 : Space 3)) ≤ δ} ⊆ C :=
    (Set.subset_inter (hcontained q hq) (tube_bounded δ hδ q (hbd q hq))).trans subset_closure
  exact ⟨C, hcompact, hconvex.closure, hCvol, htC⟩

/-- A compact convex body is contained in a rectangular prism of comparable volume. -/
def H1 : Prop :=
  ∃ L : ℝ, 1 ≤ L ∧ ∀ K : Set (Space 3), IsCompact K → Convex ℝ K →
    (∃ x : Space 3, ∃ r : ℝ, 0 < r ∧ closedBall x r ⊆ K) →
    ∃ (U : Space 3 ≃ₗᵢ[ℝ] Space 3) (x₀ : Space 3) (a₀ a₁ a₂ : ℝ),
      0 < a₀ ∧ 0 < a₁ ∧ 0 < a₂ ∧ K ⊆ ((fun z : Space 3 => U z + x₀) ''
        {z : Space 3 | z 0 ∈ Icc 0 a₀ ∧ z 1 ∈ Icc 0 a₁ ∧ z 2 ∈ Icc 0 a₂}) ∧
      ENNReal.ofReal (a₀ * a₁ * a₂) ≤ ENNReal.ofReal L * volume K

/-- The tubes with large overlap with a given tube fit in one thin prism. -/
def H2 : Prop :=
  let tube : ℝ → (Direction 3 × Space 3) → Set (Space 3) := fun δ p =>
    {x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : Space 3)) ≤ δ}
  let close := fun (δ : ℝ) (p q : Direction 3 × Space 3) =>
    p = q ∨ (1 / 2 : ℝ≥0∞) * max (volume (tube δ p)) (volume (tube δ q)) <
      volume (tube δ p ∩ tube δ q)
  ∃ L : ℝ, 1 ≤ L ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 → ∀ p : (Direction 3 × Space 3),
    ∃ (U : Space 3 ≃ₗᵢ[ℝ] Space 3) (x₀ : Space 3) (a₀ a₁ a₂ : ℝ),
      0 < a₀ ∧ 0 < a₁ ∧ 0 < a₂ ∧ a₀ * a₁ * a₂ ≤ L * δ ^ 2 ∧
      ∀ q : (Direction 3 × Space 3), close δ p q → tube δ q ⊆ ((fun z : Space 3 => U z + x₀) ''
        {z : Space 3 | z 0 ∈ Icc 0 a₀ ∧ z 1 ∈ Icc 0 a₁ ∧ z 2 ∈ Icc 0 a₂})

/-- Greedy extraction from a finite symmetric relation with bounded neighborhoods. -/
def H3 : Prop :=
  ∀ (α : Type) (R : α → α → Prop), (∀ p, R p p) → (∀ ⦃p q⦄, R p q → R q p) →
    ∀ [DecidableRel R] (T : Finset α) (D : ℝ), 0 ≤ D →
      (∀ p ∈ T, ((T.filter (R p)).card : ℝ) ≤ D) →
      ∃ S ⊆ T, (T.card : ℝ) ≤ D * (S.card : ℝ) ∧
        ∀ p ∈ S, ∀ q ∈ S, p ≠ q → ¬ R p q

/-- Wang and Zahl, Corollary 1.10, arXiv:2502.17655, in a fixed bounded region.
The absolute convex count and shading mass are normalized by the squared tube radius. -/
def H4 : Prop :=
  let tube : ℝ → (Direction 3 × Space 3) → Set (Space 3) := fun δ p =>
    {x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : Space 3)) ≤ δ}
  let close := fun (δ : ℝ) (p q : Direction 3 × Space 3) =>
    p = q ∨ (1 / 2 : ℝ≥0∞) * max (volume (tube δ p)) (volume (tube δ q)) <
      volume (tube δ p ∩ tube δ q)
  ∀ a : ℝ, 0 < a → ∃ k : ℝ, 0 < k ∧ ∃ d : ℝ, 0 < d ∧ ∃ A : ℝ, 0 < A ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ d → ∀ density m : ℝ, 0 < density → density ≤ 1 → 1 ≤ m →
      ∀ (S : Finset (Direction 3 × Space 3)) (Y : (Direction 3 × Space 3) → Set (Space 3)), S.Nonempty →
      (∀ p ∈ S, ‖p.2‖ ≤ 2) → (∀ p ∈ S, ∀ q ∈ S, p ≠ q → ¬ close δ p q) →
      (∀ K : Set (Space 3), Convex ℝ K → ∀ F ⊆ S, (∀ p ∈ F, tube δ p ⊆ K) →
        (F.card : ℝ≥0∞) ≤ ENNReal.ofReal (m / δ ^ 2) * volume K) →
      (∀ p ∈ S, MeasurableSet (Y p) ∧ Y p ⊆ tube δ p ∧
        ENNReal.ofReal (density * δ ^ 2) ≤ volume (Y p)) →
      ENNReal.ofReal (A * δ ^ a * density ^ k / m * (δ ^ 2 * (S.card : ℝ))) ≤ volume (⋃ p ∈ S, Y p)

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → H4 →
    OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1.H3 := by
  classical
  let tube : ℝ → (Direction 3 × Space 3) → Set (Space 3) := fun δ p =>
    {x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : Space 3)) ≤ δ}
  let close := fun (δ : ℝ) (p q : Direction 3 × Space 3) =>
    p = q ∨ (1 / 2 : ℝ≥0∞) * max (volume (tube δ p)) (volume (tube δ q)) <
      volume (tube δ p ∩ tube δ q)
  let prism (U : Space 3 ≃ₗᵢ[ℝ] Space 3) (x₀ : Space 3) (a₀ a₁ a₂ : ℝ) :=
    (fun z : Space 3 => U z + x₀) ''
        {z : Space 3 | z 0 ∈ Icc 0 a₀ ∧ z 1 ∈ Icc 0 a₁ ∧ z 2 ∈ Icc 0 a₂}
  intro hbox hoverlap hgreedy hvolume ε hε _ _ _ _ _ _ _ _
  obtain ⟨L, hL, hbox⟩ := hbox
  obtain ⟨B, hB, hoverlap⟩ := hoverlap
  obtain ⟨k, hk, d, hd, A, hA, hvolume⟩ := hvolume (ε / 4) (by positivity)
  let η := ε / (4 * (k + 6))
  have hη : 0 < η := by dsimp [η]; positivity
  have hηε : (k + 6) * η = ε / 4 := by
    have hk6 : k + 6 ≠ 0 := by positivity
    dsimp [η]
    field_simp
  have hLp : 0 < L := by linarith
  have hBp : 0 < B := by linarith
  let d₀ := min d (min (1 / 2) ((1 / L) ^ (1 / η)))
  have hd₀ : 0 < d₀ := by dsimp [d₀]; positivity
  refine ⟨1, ε / 2, by positivity, by linarith, η, hη, d₀, hd₀, A / (8 * B), by positivity, ?_⟩
  intro δ hδ hδle T V hnorm hlower _ _ _
  obtain ⟨hV, hT, hbd, _, hcard, hwolff, hshade⟩ := hnorm
  have hδd : δ ≤ d := hδle.trans (min_le_left _ _)
  have hδh : δ ≤ 1 / 2 := (hδle.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hδL : δ ≤ (1 / L) ^ (1 / η) :=
    (hδle.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hδone : δ ≤ 1 := hδh.trans (by norm_num)
  have mono : ∀ {x y : ℝ}, x ≤ y → δ ^ y ≤ δ ^ x :=
    fun h => Real.rpow_le_rpow_of_exponent_ge hδ hδone h
  have hLsmall : L * δ ^ η ≤ 1 := by
    have hh := Real.rpow_le_rpow hδ.le hδL hη.le
    rw [← Real.rpow_mul (by positivity), show (1 / η) * η = 1 by
      exact one_div_mul_cancel hη.ne', Real.rpow_one] at hh
    simpa [mul_comm] using (le_div_iff₀ hLp).mp hh
  have habs : ∀ U x₀ a₀ a₁ a₂, 0 < a₀ → 0 < a₁ → 0 < a₂ →
      ∀ F ⊆ T, (∀ p ∈ F, tube δ p ⊆ prism U x₀ a₀ a₁ a₂) →
      (F.card : ℝ) ≤ δ ^ (-(2 * η)) / δ ^ 2 * (a₀ * a₁ * a₂) := by
    intro U x₀ a₀ a₁ a₂ ha₀ ha₁ ha₂ F hF hin
    refine (hwolff U x₀ a₀ a₁ a₂ ha₀ ha₁ ha₂ F hF hin).trans ?_
    have hm : 0 ≤ δ ^ (-η) * (a₀ * a₁ * a₂) := by
      exact mul_nonneg (Real.rpow_nonneg hδ.le _) (by positivity)
    calc
      _ ≤ δ ^ (-η) * (a₀ * a₁ * a₂) * (δ ^ (-η) / δ ^ 2) :=
        mul_le_mul_of_nonneg_left hcard hm
      _ = δ ^ (-(2 * η)) / δ ^ 2 * (a₀ * a₁ * a₂) := by
        rw [show -(2 * η) = -η + -η by ring, Real.rpow_add hδ]
        ring
  let D := B * δ ^ (-(2 * η))
  have hD : 0 < D := mul_pos hBp (Real.rpow_pos_of_pos hδ _)
  have hn : ∀ p ∈ T, ((T.filter (close δ p)).card : ℝ) ≤ D := by
    intro p _
    obtain ⟨U, x₀, a₀, a₁, a₂, ha₀, ha₁, ha₂, hprod, hin⟩ := hoverlap δ hδ hδh p
    have hmem : ∀ {q}, q ∈ T.filter (close δ p) → q ∈ T ∧ close δ p q := by
      intro q hq
      simpa using hq
    refine (habs U x₀ a₀ a₁ a₂ ha₀ ha₁ ha₂ _
      (fun _ hq => (hmem hq).1) (fun q hq => hin q (hmem hq).2)).trans ?_
    calc
      _ ≤ δ ^ (-(2 * η)) / δ ^ 2 * (B * δ ^ 2) :=
        mul_le_mul_of_nonneg_left hprod (div_nonneg (Real.rpow_nonneg hδ.le _) (sq_nonneg δ))
      _ = D := by dsimp [D]; field_simp
  obtain ⟨S, hS, hpacking, hdistinct⟩ := hgreedy (Direction 3 × Space 3) (close δ)
    (fun p => Or.inl rfl)
    (by
      intro p q hpq
      rcases hpq with h | h
      · exact Or.inl h.symm
      · apply Or.inr
        rw [max_comm (volume (tube δ q)) (volume (tube δ p)), inter_comm (tube δ q) (tube δ p)]
        exact h)
    T D hD.le hn
  have hSpos : 0 < (S.card : ℝ) := by
    have hTpos : 0 < (T.card : ℝ) := by exact_mod_cast hT.card_pos
    exact pos_of_mul_pos_right (hTpos.trans_le hpacking) hD.le
  have hSnonempty : S.Nonempty := Finset.card_pos.mp (by exact_mod_cast hSpos)
  have hcoeff : δ ^ (-(2 * η)) / δ ^ 2 * L ≤ δ ^ (-(3 * η)) / δ ^ 2 := by
    rw [mul_comm, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (sq_nonneg δ)
    calc
      L * δ ^ (-(2 * η)) = (L * δ ^ η) * δ ^ (-(3 * η)) := by
        rw [mul_assoc, ← Real.rpow_add hδ, show η + -(3 * η) = -(2 * η) by ring]
      _ ≤ δ ^ (-(3 * η)) := by
        simpa using mul_le_mul_of_nonneg_right hLsmall (Real.rpow_nonneg hδ.le (-(3 * η)))
  have hKT : ∀ K : Set (Space 3), Convex ℝ K → ∀ F ⊆ S,
      (∀ p ∈ F, tube δ p ⊆ K) →
      (F.card : ℝ≥0∞) ≤ ENNReal.ofReal (δ ^ (-(3 * η)) / δ ^ 2) * volume K := by
    intro K hK F hF hcontained
    by_cases hnF : F.Nonempty
    · obtain ⟨p, hp⟩ := hnF
      obtain ⟨C, hcompact, hCconvex, hCvol, htC⟩ :=
        compact_convex_test δ hδh K hK F (fun q hq => hbd q (hS (hF hq))) hcontained
      obtain ⟨U, x₀, a₀, a₁, a₂, ha₀, ha₁, ha₂, hbC, hvol⟩ :=
        hbox C hcompact hCconvex ⟨p.2, δ, hδ, (ball_subset_tube δ p).trans (htC p hp)⟩
      have h := habs U x₀ a₀ a₁ a₂ ha₀ ha₁ ha₂ F (hF.trans hS)
        (fun q hq => (htC q hq).trans hbC)
      have hnn : 0 ≤ δ ^ (-(2 * η)) / δ ^ 2 :=
        div_nonneg (Real.rpow_nonneg hδ.le _) (sq_nonneg δ)
      calc
        (F.card : ℝ≥0∞)
            ≤ ENNReal.ofReal (δ ^ (-(2 * η)) / δ ^ 2 * (a₀ * a₁ * a₂)) := by
              simpa using ENNReal.ofReal_le_ofReal h
        _ ≤ ENNReal.ofReal (δ ^ (-(2 * η)) / δ ^ 2) * (ENNReal.ofReal L * volume C) := by
              rw [ENNReal.ofReal_mul hnn]
              gcongr
        _ ≤ ENNReal.ofReal (δ ^ (-(3 * η)) / δ ^ 2) * volume K := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul hnn]
              exact mul_le_mul' (ENNReal.ofReal_le_ofReal hcoeff) hCvol
    · simp [Finset.not_nonempty_iff_eq_empty.mp hnF]
  have hshadeRatio : 0 < δ ^ η := Real.rpow_pos_of_pos hδ _
  have hshadeRatio₁ : δ ^ η ≤ 1 := by simpa using (mono hη.le)
  have hcountLoss : 1 ≤ δ ^ (-(3 * η)) := by
    simpa using (mono (show -(3 * η) ≤ 0 by linarith))
  have hvol := hvolume δ hδ hδd (δ ^ η) (δ ^ (-(3 * η))) hshadeRatio hshadeRatio₁ hcountLoss
    S (fun p => tube δ p ∩ V) hSnonempty (fun p hp => hbd p (hS hp)) hdistinct hKT
    (fun p hp => ⟨(measurable_tube δ p).inter hV, inter_subset_left, hshade p (hS hp)⟩)
  have hpack := mul_le_mul_of_nonneg_left hpacking (sq_nonneg δ)
  have hsize : δ ^ (3 * η) ≤ 8 * B * (δ ^ 2 * (S.card : ℝ)) := by
    have hbase : δ ^ η ≤ δ ^ (-(2 * η)) * (8 * B * (δ ^ 2 * (S.card : ℝ))) := by
      calc
        δ ^ η ≤ 8 * (δ ^ 2 * (D * (S.card : ℝ))) := by nlinarith only [hlower, hpack]
        _ = _ := by dsimp [D]; ring
    have heq : δ ^ (3 * η) = δ ^ (2 * η) * δ ^ η := by
      rw [show 3 * η = 2 * η + η by ring, Real.rpow_add hδ]
    rw [heq]
    calc
      _ ≤ δ ^ (2 * η) * (δ ^ (-(2 * η)) * (8 * B * (δ ^ 2 * (S.card : ℝ)))) :=
        mul_le_mul_of_nonneg_left hbase (Real.rpow_nonneg hδ.le _)
      _ = _ := by rw [← mul_assoc, ← Real.rpow_add hδ, add_neg_cancel, Real.rpow_zero, one_mul]
  have hfactor : A * δ ^ (ε / 4) * (δ ^ η) ^ k / δ ^ (-(3 * η)) =
      A * δ ^ (ε / 4 + η * k + 3 * η) := by
    rw [← Real.rpow_mul hδ.le, mul_assoc A, ← Real.rpow_add hδ,
      mul_div_assoc, ← Real.rpow_sub hδ]
    congr 1
    ring
  rw [hfactor] at hvol
  refine (ENNReal.ofReal_le_ofReal ?_).trans (hvol.trans (measure_mono ?_))
  swap
  · exact iUnion₂_subset (fun _ _ => inter_subset_right)
  have hexp : ε / 2 = (ε / 4 + η * k + 3 * η) + 3 * η := by nlinarith [hηε]
  rw [hexp, Real.rpow_add hδ]
  calc
    A / (8 * B) * (δ ^ (ε / 4 + η * k + 3 * η) * δ ^ (3 * η))
        = A * δ ^ (ε / 4 + η * k + 3 * η) * (δ ^ (3 * η) / (8 * B)) := by ring
    _ ≤ A * δ ^ (ε / 4 + η * k + 3 * η) * (δ ^ 2 * (S.card : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg hA.le (Real.rpow_nonneg hδ.le _))
          apply (div_le_iff₀ (by positivity : 0 < 8 * B)).mpr
          simpa [mul_comm] using hsize

end OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1
