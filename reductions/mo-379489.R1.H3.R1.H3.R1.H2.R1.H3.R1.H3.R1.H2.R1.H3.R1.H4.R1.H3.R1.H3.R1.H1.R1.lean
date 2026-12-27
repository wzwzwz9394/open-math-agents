import OMAReductions.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
-- https://arxiv.org/abs/2601.14411

namespace OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1

open OMA.S_mo_379489 MeasureTheory Set Metric
open scoped ENNReal

private abbrev Param := Direction 3 × Space 3

private def tube (δ : ℝ) (p : Param) : Set (Space 3) :=
  {x | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : Space 3)) ≤ δ}

private def bounded (S : Finset Param) : Prop :=
  ∀ p ∈ S, ‖p.2‖ ≤ 2

private def distinctTubes (δ : ℝ) (S : Finset Param) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, p ≠ q → ¬ (p = q ∨
    (1 / 2 : ℝ≥0∞) * max (volume (tube δ p)) (volume (tube δ q)) <
      volume (tube δ p ∩ tube δ q))

private def katzTao (δ m : ℝ) (S : Finset Param) : Prop :=
  ∀ K : Set (Space 3), Convex ℝ K → ∀ F ⊆ S, (∀ p ∈ F, tube δ p ⊆ K) →
    (F.card : ℝ≥0∞) ≤ ENNReal.ofReal (m / δ ^ 2) * volume K

private def shading (δ density : ℝ) (S : Finset Param) (Y : Param → Set (Space 3)) : Prop :=
  ∀ p ∈ S, MeasurableSet (Y p) ∧ Y p ⊆ tube δ p ∧
    ENNReal.ofReal (density * δ ^ 2) ≤ volume (Y p)

private def convexFrostman (δ l : ℝ) (S : Finset Param) : Prop :=
  ∀ K : Set (Space 3), Convex ℝ K → ∀ F ⊆ S, (∀ p ∈ F, tube δ p ⊆ K) →
    (F.card : ℝ≥0∞) ≤ ENNReal.ofReal (l * (S.card : ℝ)) * volume K

private noncomputable def mass (σ δ m N : ℝ) : ℝ :=
  δ ^ 2 * δ ^ (-σ) * m ^ ((3 / 2) * σ - 1) * N ^ (1 - σ)

private theorem tube_subset_ball {δ : ℝ} (hδ : δ ≤ 1) {p : Param} (hp : ‖p.2‖ ≤ 2) :
    tube δ p ⊆ closedBall (0 : Space 3) 4 := by
  intro x hx
  obtain ⟨t, ht, hxt⟩ := hx
  have hu : ‖(p.1 : Space 3)‖ = 1 := mem_sphere_zero_iff_norm.mp p.1.property
  have hc : ‖p.2 + t • (p.1 : Space 3)‖ ≤ 3 := by
    have h := norm_add_le p.2 (t • (p.1 : Space 3))
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1, hu, mul_one] at h
    linarith [ht.2]
  rw [mem_closedBall, dist_zero_right]
  have h := dist_triangle x (p.2 + t • (p.1 : Space 3)) 0
  rw [dist_zero_right, dist_zero_right] at h
  linarith

private theorem total_count {δ m : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hm : 0 ≤ m) {S : Finset Param} (hb : bounded S) (hk : katzTao δ m S) :
      δ ^ 2 * (S.card : ℝ) ≤ 512 * m := by
  have h := hk (closedBall (0 : Space 3) 4) (convex_closedBall _ _) S (fun _ hp => hp)
    (fun p hp => tube_subset_ball hδ₁ (hb p hp))
  have hv : volume (closedBall (0 : Space 3) 4) ≤ ENNReal.ofReal 512 := by
    rw [EuclideanSpace.volume_closedBall_fin_three, ← ENNReal.ofReal_pow (by norm_num),
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    linarith [Real.pi_lt_four]
  have hr := h.trans (mul_le_mul_right hv (ENNReal.ofReal (m / δ ^ 2)))
  rw [← ENNReal.ofReal_mul (div_nonneg hm (sq_nonneg δ)), ← ENNReal.ofReal_natCast,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hr
  have he : m / δ ^ 2 * 512 = 512 * m / δ ^ 2 := by ring
  rw [he] at hr
  exact (mul_comm _ _).trans_le ((le_div_iff₀ (by positivity)).mp hr)

private def unitBound (δ : ℝ) (S : Finset Param) : Prop :=
  ∀ p ∈ S, tube δ p ⊆ closedBall (0 : Space 3) 1

/-- Factor the mass into the ball count and the four-dimensional tube count. -/
private theorem factor_mass {σ δ m N : ℝ} (hδ : 0 < δ) (hm : 0 < m) (hN : 0 < N) :
    mass σ δ m N =
      (δ ^ 2 * N / m) ^ (1 - (3 / 2 : ℝ) * σ) * (δ ^ 4 * N) ^ (σ / 2) := by
  let r := 1 - (3 / 2 : ℝ) * σ
  let s := σ / 2
  change mass σ δ m N = (δ ^ 2 * N / m) ^ r * (δ ^ 4 * N) ^ s
  symm
  rw [Real.div_rpow (by positivity) hm.le, Real.mul_rpow (by positivity) hN.le,
    Real.mul_rpow (show 0 ≤ δ ^ 4 by positivity) hN.le,
    ← Real.rpow_natCast_mul hδ.le, ← Real.rpow_natCast_mul hδ.le]
  rw [div_eq_mul_inv, ← Real.rpow_neg hm.le]
  calc
    _ = (δ ^ ((2 : ℕ) * r) * δ ^ ((4 : ℕ) * s)) * m ^ (-r) *
        (N ^ r * N ^ s) := by ring
    _ = mass σ δ m N := by
      rw [← Real.rpow_add hδ, ← Real.rpow_add hN, mass,
        ← Real.rpow_natCast δ 2, ← Real.rpow_add hδ]
      have hd : (2 : ℕ) * r + (4 : ℕ) * s = ((2 : ℕ) : ℝ) + -σ := by dsimp [r, s]; ring
      have hr : -r = (3 / 2 : ℝ) * σ - 1 := by dsimp [r]; ring
      have hn : r + s = 1 - σ := by dsimp [r, s]; ring
      rw [hd, hr, hn]

private theorem mass_le_bound {σ δ m N C : ℝ}
    (hs : 0 ≤ σ) (hs' : σ ≤ 1 / 2) (hδ : 0 < δ) (hm : 0 < m) (hN : 0 < N)
    (hC : 1 ≤ C) (hcount : δ ^ 2 * N ≤ 512 * m) (hpack : δ ^ 4 * N ≤ C) :
    mass σ δ m N ≤ 512 * C := by
  rw [factor_mass hδ hm hN]
  have hr : 0 ≤ 1 - (3 / 2 : ℝ) * σ := by linarith
  have hratio : δ ^ 2 * N / m ≤ 512 := (div_le_iff₀ hm).2 hcount
  have ha : (δ ^ 2 * N / m) ^ (1 - (3 / 2 : ℝ) * σ) ≤ 512 := by
    refine (Real.rpow_le_rpow (by positivity) hratio hr).trans ?_
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 512)
        (show 1 - (3 / 2 : ℝ) * σ ≤ 1 by linarith))
  have hb : (δ ^ 4 * N) ^ (σ / 2) ≤ C := by
    refine (Real.rpow_le_rpow (by positivity) hpack (by positivity)).trans ?_
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hC (show σ / 2 ≤ 1 by linarith)
  exact mul_le_mul ha hb (by positivity) (by norm_num)

/-- The endpoint convex Frostman volume estimate, the beta zero case of
Guth, Wang and Zahl, Definition 3.5. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ η : ℝ, 0 < η ∧ ∃ d : ℝ, 0 < d ∧ ∃ A : ℝ, 0 < A ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ d →
        ∀ (S : Finset Param) (Y : Param → Set (Space 3)),
          S.Nonempty → unitBound δ S → distinctTubes δ S →
          convexFrostman δ (δ ^ (-η)) S → shading δ (δ ^ η) S Y →
          ENNReal.ofReal (A * δ ^ ε) ≤ volume (⋃ p ∈ S, Y p)

/-- Packing bound for essentially distinct tubes with bounded initial points. -/
def H2 : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧
    ∀ (δ : ℝ), 0 < δ → δ ≤ 1 →
      ∀ S : Finset Param, bounded S → distinctTubes δ S →
        δ ^ 4 * (S.card : ℝ) ≤ C

/-- A common translation places a subfamily of comparable size in the unit ball. -/
def H3 : Prop :=
  ∃ M : ℝ, 1 ≤ M ∧
    ∀ (δ : ℝ), δ ≤ 1 / 4 → ∀ l density : ℝ, 0 ≤ l →
      ∀ (S : Finset Param) (Y : Param → Set (Space 3)),
        S.Nonempty → bounded S → distinctTubes δ S → convexFrostman δ l S →
        shading δ density S Y →
        ∃ (F : Finset Param) (Z : Param → Set (Space 3)),
          F.Nonempty ∧ unitBound δ F ∧ distinctTubes δ F ∧
          convexFrostman δ (M * l) F ∧ shading δ density F Z ∧
          volume (⋃ p ∈ F, Z p) ≤ volume (⋃ p ∈ S, Y p)

theorem main : H1 → H2 → H3 → OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1.H1 := by
  intro endpoint packing localize σ ω w β hs hs' hw hgap _ _ _
  obtain ⟨C, hC, pack⟩ := packing
  obtain ⟨M, hM, loc⟩ := localize
  obtain ⟨η, hη, d, hd, A, hA, est⟩ := endpoint ω hw
  let a := (w - ω) / 2
  let B := 512 * C
  let γ := η / 2
  let d' := (1 / M) ^ (1 / γ)
  have ha : 0 < a := by dsimp [a]; linarith
  have hB : 0 < B := by dsimp [B]; linarith
  have hγ : 0 < γ := by dsimp [γ]; linarith
  have hMpos : 0 < M := by linarith
  have hd' : 0 < d' := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨γ, hγ, a, ha, le_rfl, γ, hγ, min d (min (1 / 4) d'),
    lt_min hd (lt_min (by norm_num) hd'), A / B, div_pos hA hB, ?_⟩
  intro δ hδ hδd m hm S Y hn hb hx hk _ _ _ hy hf
  have hδd₁ : δ ≤ d := hδd.trans (min_le_left _ _)
  have hδd₂ : δ ≤ min (1 / 4) d' := hδd.trans (min_le_right _ _)
  have hδ₄ : δ ≤ 1 / 4 := hδd₂.trans (min_le_left _ _)
  have hδ₁ : δ ≤ 1 := hδ₄.trans (by norm_num)
  have hmpos : 0 < m := by linarith
  have hN : (0 : ℝ) < S.card := by exact_mod_cast hn.card_pos
  have hmass : mass σ δ m (S.card : ℝ) ≤ B :=
    mass_le_bound hs.le hs' hδ hmpos hN hC
      (total_count hδ hδ₁ hmpos.le hb hk) (pack δ hδ hδ₁ S hb hx)
  have hp : δ ^ (w - a) ≤ δ ^ ω :=
    Real.rpow_le_rpow_of_exponent_ge hδ hδ₁ (by dsimp [a]; linarith)
  obtain ⟨F, Z, hFn, hFu, hFx, hFf, hFy, hV⟩ :=
    loc δ hδ₄ (δ ^ (-γ)) (δ ^ γ) (by positivity) S Y hn hb hx hf hy
  have hsmall : δ ^ γ ≤ 1 / M := by
    refine (Real.rpow_le_rpow hδ.le (hδd₂.trans (min_le_right _ _)) hγ.le).trans_eq ?_
    dsimp [d']
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hγ.ne', Real.rpow_one]
  have hcoeff : M * δ ^ (-γ) ≤ δ ^ (-η) := by
    have hmγ : M * δ ^ γ ≤ 1 := by
      have h := (le_div_iff₀ hMpos).mp hsmall
      simpa [mul_comm] using h
    calc
      _ = δ ^ (-η) * (M * δ ^ γ) := by
        rw [mul_left_comm, ← Real.rpow_add hδ, show -η + γ = -γ by dsimp [γ]; ring]
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left hmγ (Real.rpow_nonneg hδ.le _)
  have hf' : convexFrostman δ (δ ^ (-η)) F := by
    intro K hK G hG hc
    refine (hFf K hK G hG hc).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    exact mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg _)
  have hy' : shading δ (δ ^ η) F Z := by
    intro p hp
    obtain ⟨hmeas, hsub, hv⟩ := hFy p hp
    refine ⟨hmeas, hsub, (ENNReal.ofReal_le_ofReal ?_).trans hv⟩
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge hδ hδ₁ (by dsimp [γ]; linarith)) (sq_nonneg δ)
  have hu := (est δ hδ hδd₁ F Z hFn hFu hFx hf' hy').trans hV
  change ENNReal.ofReal (A / B * δ ^ (w - a) * mass σ δ m (S.card : ℝ)) ≤ _
  refine (ENNReal.ofReal_le_ofReal ?_).trans hu
  have hmass₀ : 0 ≤ mass σ δ m (S.card : ℝ) := by unfold mass; positivity
  calc
    _ ≤ A / B * δ ^ ω * B :=
      mul_le_mul (mul_le_mul_of_nonneg_left hp (by positivity)) hmass hmass₀ (by positivity)
    _ = A * δ ^ ω := by field_simp

end OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1
