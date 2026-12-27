import OMAReductions.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1

open OMA.S_mo_379489 MeasureTheory Set Metric
open scoped ENNReal

noncomputable section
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

private def slab (v : Direction 3) (b t : ℝ) : Set (Space 3) :=
  closedBall (0 : Space 3) 4 ∩ {x | |inner ℝ (v : Space 3) x - b| ≤ t}

private def frostmanSlab (δ l : ℝ) (S : Finset Param) : Prop :=
  ∀ (v : Direction 3) (b t : ℝ), 0 < t →
    ∀ F ⊆ S, (∀ p ∈ F, tube δ p ⊆ slab v b t) →
      (F.card : ℝ≥0∞) ≤ ENNReal.ofReal (l * (S.card : ℝ)) * volume (slab v b t)

private def shading (δ density : ℝ) (S : Finset Param) (Y : Param → Set (Space 3)) : Prop :=
  ∀ p ∈ S, MeasurableSet (Y p) ∧ Y p ⊆ tube δ p ∧
    ENNReal.ofReal (density * δ ^ 2) ≤ volume (Y p)

private def ESmallSlab (σ ω : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ η : ℝ, 0 < η ∧ ∃ d : ℝ, 0 < d ∧ ∃ A : ℝ, 0 < A ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ d → ∀ m : ℝ, 1 ≤ m →
        ∀ (S : Finset Param) (Y : Param → Set (Space 3)),
          S.Nonempty → bounded S → distinctTubes δ S →
          katzTao δ m S → frostmanSlab δ (δ ^ (-η)) S → shading δ (δ ^ η) S Y →
          ENNReal.ofReal (A * δ ^ (ω + ε) * (δ ^ 2 * (S.card : ℝ)) / m *
            (m ^ (-(3 / 2 : ℝ)) * (δ * (S.card : ℝ))) ^ (-σ)) ≤
              volume (⋃ p ∈ S, Y p)

private def mass (δ m n : ℝ) : ℝ := δ ^ 2 * n / m

private def load (δ m l n : ℝ) : ℝ := m ^ (-(3 / 2 : ℝ)) * l * (δ * n)

private def benchmark (σ δ m l n : ℝ) : ℝ :=
  mass δ m n * (load δ m l n) ^ (-σ)

private theorem transfer_volume {b J U : ℝ} {V W : ℝ≥0∞}
    (hJ : 0 ≤ J) (hab : U ≤ J * b)
    (hv : ENNReal.ofReal b ≤ V) (hw : ENNReal.ofReal J * V ≤ W) :
    ENNReal.ofReal U ≤ W := by
  calc
    ENNReal.ofReal U ≤ ENNReal.ofReal (J * b) := ENNReal.ofReal_le_ofReal hab
    _ = ENNReal.ofReal J * ENNReal.ofReal b := ENNReal.ofReal_mul hJ
    _ ≤ _ := (mul_le_mul_right hv (ENNReal.ofReal J)).trans hw

private theorem benchmark_transfer {δ κ σ m l n r M N J : ℝ}
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hκ : 0 < κ) (hs : 0 ≤ σ) (hs' : σ ≤ 1 / 2)
    (hm : 0 < m) (hl : 0 < l) (hn : 0 < n)
    (hr : 0 < r) (hM : 0 < M) (hN : 0 < N) (hJ : 0 < J)
    (hmass : δ ^ κ * mass δ m n ≤ J * mass r M N)
    (hload : load r M 1 N ≤ δ ^ (-(2 * κ)) * load δ m l n) :
    δ ^ (2 * κ) * benchmark σ δ m l n ≤ J * benchmark σ r M 1 N := by
  have hload_pos : 0 < load δ m l n := by unfold load; positivity
  have hload_pos' : 0 < load r M 1 N := by unfold load; positivity
  have hp := Real.rpow_le_rpow_of_nonpos hload_pos' hload (neg_nonpos.mpr hs)
  rw [Real.mul_rpow (Real.rpow_nonneg hδ.le _) hload_pos.le, ← Real.rpow_mul hδ.le,
    show -(2 * κ) * -σ = 2 * κ * σ by ring] at hp
  have hexp : 2 * κ * σ ≤ κ := by nlinarith [mul_nonneg hκ.le (sub_nonneg.mpr hs')]
  have hp' : δ ^ κ * load δ m l n ^ (-σ) ≤ load r M 1 N ^ (-σ) :=
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hδ hδ₁ hexp)
      (Real.rpow_nonneg hload_pos.le _)).trans hp
  have hprod := mul_le_mul hmass hp' (by positivity : 0 ≤ δ ^ κ * load δ m l n ^ (-σ))
    (by unfold mass; positivity : 0 ≤ J * mass r M N)
  unfold benchmark
  calc
    _ = (δ ^ κ * mass δ m n) * (δ ^ κ * load δ m l n ^ (-σ)) := by
      rw [show 2 * κ = κ + κ by ring, Real.rpow_add hδ]
      ring
    _ ≤ _ := hprod.trans_eq (by ring)

private theorem shading_mono {r a b : ℝ} {T : Finset Param} {Z : Param → Set (Space 3)}
    (hab : a ≤ b) (hz : shading r b T Z) : shading r a T Z := by
  intro p hp
  obtain ⟨hm, hs, hv⟩ := hz p hp
  exact ⟨hm, hs, (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hab (sq_nonneg r))).trans hv⟩

private theorem slab_mono {r a b : ℝ} {T : Finset Param}
    (hab : a ≤ b) (ht : frostmanSlab r a T) : frostmanSlab r b T := by
  intro v c t ht' F hF hsub
  refine (ht v c t ht' F hF hsub).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
  exact mul_le_mul_of_nonneg_right hab (by positivity)

/-- Normalize a concentrated family at a coarser radius. The weight J
accounts for the sum of the chart volumes before normalization.
The chart construction is the geometric input from Proposition 5.14,
Steps 1 through 7, in Wang and Zahl, arXiv 2502.17655. -/
def H1 : Prop :=
  ∀ κ : ℝ, 0 < κ →
    ∃ η : ℝ, 0 < η ∧ ∃ d : ℝ, 0 < d ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ d → δ ≤ 1 / 2 → ∀ m l : ℝ, 1 ≤ m → 1 ≤ l →
        ∀ (S : Finset Param) (Y : Param → Set (Space 3)),
          S.Nonempty → bounded S → distinctTubes δ S → katzTao δ m S →
          frostmanSlab δ l S → ¬ frostmanSlab δ (δ ^ (-κ)) S → shading δ (δ ^ η) S Y →
          ∃ (r M J : ℝ) (T : Finset Param) (Z : Param → Set (Space 3)),
            δ ≤ r ∧ r ≤ 1 ∧ 1 ≤ M ∧ 0 < J ∧
            T.Nonempty ∧ bounded T ∧ distinctTubes r T ∧ katzTao r M T ∧
            frostmanSlab r (δ ^ (-κ)) T ∧ shading r (δ ^ κ) T Z ∧
            δ ^ κ * mass δ m S.card ≤ J * mass r M T.card ∧
            load r M 1 T.card ≤ δ ^ (-(2 * κ)) * load δ m l S.card ∧
            ENNReal.ofReal J * volume (⋃ p ∈ T, Z p) ≤ volume (⋃ p ∈ S, Y p)

/-- At a large normalized radius, one shading and a polynomial packing bound
give the required volume estimate. -/
def H2 : Prop :=
  ∃ B : ℝ, 0 < B ∧
    ∀ (σ r M density : ℝ), 0 ≤ σ → σ ≤ 1 / 2 → 0 < r → r ≤ 1 → 1 ≤ M → 0 < density →
      ∀ (T : Finset Param) (Z : Param → Set (Space 3)),
        T.Nonempty → bounded T → distinctTubes r T → shading r density T Z →
        ENNReal.ofReal (B * density * r ^ 7 * benchmark σ r M 1 T.card) ≤
          volume (⋃ p ∈ T, Z p)

theorem main : H1 → H2 → OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1.H2 := by
  intro hcompress hcoarse σ ω hs hs' hw hsmall _ _ ε hε
  have hsmall' : ESmallSlab σ ω := hsmall
  obtain ⟨η₀, hη₀, d₀, hd₀, A, hA, hnear⟩ := hsmall' (ε / 4) (by positivity)
  obtain ⟨B, hB, hfar⟩ := hcoarse
  let α : ℝ := ε / 32
  let κ : ℝ := min (ε / 16) (α * η₀)
  have hα : 0 < α := by dsimp [α]; positivity
  have hκ : 0 < κ := lt_min (by positivity) (mul_pos hα hη₀)
  have hκε : κ ≤ ε / 16 := min_le_left _ _
  have hκη : κ ≤ α * η₀ := min_le_right _ _
  obtain ⟨η, hη, d, hd, hcompress⟩ := hcompress κ hκ
  let η' := min η κ
  have hη' : 0 < η' := lt_min hη hκ
  let d' : ℝ := min d (min (1 / 2) (d₀ ^ α⁻¹))
  have hd' : 0 < d' := lt_min hd (lt_min (by norm_num) (Real.rpow_pos_of_pos hd₀ _))
  let C := min A B
  have hC : 0 < C := lt_min hA hB
  refine ⟨η', hη', d', hd', C, hC, ?_⟩
  intro δ hδ hδd m l hm hl S Y hn hb hx hk hf _ hy
  suffices ENNReal.ofReal (C * δ ^ (ω + ε) * benchmark σ δ m l S.card) ≤
      volume (⋃ p ∈ S, Y p) by
    convert this using 2
    unfold benchmark mass load
    ring
  have hδhalf : δ ≤ 1 / 2 := hδd.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ₁ : δ ≤ 1 := hδhalf.trans (by norm_num)
  have hfamily :
      ∃ (r M J : ℝ) (T : Finset Param) (Z : Param → Set (Space 3)),
        δ ≤ r ∧ r ≤ 1 ∧ 1 ≤ M ∧ 0 < J ∧
        T.Nonempty ∧ bounded T ∧ distinctTubes r T ∧ katzTao r M T ∧
        frostmanSlab r (δ ^ (-κ)) T ∧ shading r (δ ^ κ) T Z ∧
        δ ^ κ * mass δ m S.card ≤ J * mass r M T.card ∧
        load r M 1 T.card ≤ δ ^ (-(2 * κ)) * load δ m l S.card ∧
        ENNReal.ofReal J * volume (⋃ p ∈ T, Z p) ≤ volume (⋃ p ∈ S, Y p) := by
    by_cases hreg : frostmanSlab δ (δ ^ (-κ)) S
    · have hshade : δ ^ κ ≤ δ ^ η' :=
        Real.rpow_le_rpow_of_exponent_ge hδ hδ₁ (min_le_right _ _)
      refine ⟨δ, m, 1, S, Y, le_rfl, hδ₁, hm, one_pos, hn, hb, hx, hk, hreg,
        shading_mono hshade hy, ?_, ?_, by simp⟩
      · have hp : δ ^ κ ≤ 1 := by
          simpa only [Real.rpow_zero] using
            Real.rpow_le_rpow_of_exponent_ge hδ hδ₁ hκ.le
        exact mul_le_mul_of_nonneg_right hp (by unfold mass; positivity)
      · have hp : 1 ≤ δ ^ (-(2 * κ)) := by
          simpa only [Real.rpow_zero] using
            Real.rpow_le_rpow_of_exponent_ge hδ hδ₁ (by linarith : -(2 * κ) ≤ 0)
        have hm' : 0 < m := zero_lt_one.trans_le hm
        calc
          _ ≤ load δ m l S.card := by unfold load; gcongr
          _ ≤ _ := by
            simpa only [one_mul] using mul_le_mul_of_nonneg_right hp
              (by unfold load; positivity : 0 ≤ load δ m l S.card)
    · have hshade : δ ^ η ≤ δ ^ η' :=
        Real.rpow_le_rpow_of_exponent_ge hδ hδ₁ (min_le_left _ _)
      exact hcompress δ hδ (hδd.trans (min_le_left _ _)) hδhalf m l hm hl S Y
        hn hb hx hk hf hreg (shading_mono hshade hy)
  obtain ⟨r, M, J, T, Z, hdr, hr₁, hM, hJ, hn', hb', hx', hk', hf', hy', hmass, hload, hV⟩ :=
    hfamily
  have hr : 0 < r := hδ.trans_le hdr
  have hMpos : 0 < M := zero_lt_one.trans_le hM
  have hmpos : 0 < m := zero_lt_one.trans_le hm
  have hlpos : 0 < l := zero_lt_one.trans_le hl
  have hN : (0 : ℝ) < T.card := by exact_mod_cast hn'.card_pos
  have hnpos : (0 : ℝ) < S.card := by exact_mod_cast hn.card_pos
  have hu : 0 ≤ benchmark σ δ m l S.card := by unfold benchmark mass load; positivity
  have hv : 0 ≤ benchmark σ r M 1 T.card := by unfold benchmark mass load; positivity
  have hstep := benchmark_transfer hδ hδ₁ hκ hs.le hs' hmpos hlpos hnpos hr hMpos hN hJ hmass hload
  have htarget : ENNReal.ofReal (C * δ ^ (ω + ε / 2) * benchmark σ r M 1 T.card) ≤
      volume (⋃ p ∈ T, Z p) := by
    by_cases hcase : r ≤ δ ^ α
    · have hδr : δ ≤ d₀ ^ α⁻¹ :=
        hδd.trans ((min_le_right _ _).trans (min_le_right _ _))
      have hcut : δ ^ α ≤ d₀ := by
        calc
          _ ≤ (d₀ ^ α⁻¹) ^ α := Real.rpow_le_rpow hδ.le hδr hα.le
          _ = d₀ := by rw [← Real.rpow_mul hd₀.le, inv_mul_cancel₀ hα.ne', Real.rpow_one]
      have hshade : r ^ η₀ ≤ δ ^ κ := by
        calc
          _ ≤ (δ ^ α) ^ η₀ := Real.rpow_le_rpow hr.le hcase hη₀.le
          _ = δ ^ (α * η₀) := (Real.rpow_mul hδ.le _ _).symm
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hδ hδ₁ hκη
      have hslab : δ ^ (-κ) ≤ r ^ (-η₀) := by
        rw [Real.rpow_neg hδ.le, Real.rpow_neg hr.le]
        exact (inv_le_inv₀ (Real.rpow_pos_of_pos hδ _) (Real.rpow_pos_of_pos hr _)).mpr hshade
      have hnvol := hnear r hr (hcase.trans hcut) M hM T Z hn' hb' hx' hk'
        (slab_mono hslab hf') (shading_mono hshade hy')
      refine (ENNReal.ofReal_le_ofReal ?_).trans hnvol
      have hp : δ ^ (ω + ε / 2) ≤ r ^ (ω + ε / 4) :=
        (Real.rpow_le_rpow_of_exponent_ge hδ hδ₁ (by linarith : ω + ε / 4 ≤ ω + ε / 2)).trans
          (Real.rpow_le_rpow hδ.le hdr (by positivity))
      calc
        _ ≤ A * r ^ (ω + ε / 4) * benchmark σ r M 1 T.card :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (min_le_left A B) hp (by positivity) hA.le) hv
        _ = _ := by unfold benchmark mass load; rw [mul_one]; ring
    · have hfarvol := hfar σ r M (δ ^ κ) hs.le hs' hr hr₁ hM (by positivity) T Z hn' hb' hx' hy'
      refine (ENNReal.ofReal_le_ofReal ?_).trans hfarvol
      have hp : δ ^ (ω + ε / 2) ≤ δ ^ κ * r ^ 7 := by
        calc
          _ ≤ δ ^ (κ + α * 7) :=
            Real.rpow_le_rpow_of_exponent_ge hδ hδ₁ (by dsimp [α] at *; linarith)
          _ = δ ^ κ * (δ ^ α) ^ 7 := by
            rw [Real.rpow_add hδ, ← Real.rpow_natCast, ← Real.rpow_mul hδ.le]
            norm_num
          _ ≤ _ := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Real.rpow_nonneg hδ.le _) (le_of_not_ge hcase) 7) (by positivity)
      calc
        _ ≤ B * (δ ^ κ * r ^ 7) * benchmark σ r M 1 T.card :=
          mul_le_mul_of_nonneg_right (mul_le_mul (min_le_right A B) hp (by positivity) hB.le) hv
        _ = _ := by ring
  refine transfer_volume hJ.le ?_ htarget hV
  calc
    _ ≤ C * δ ^ (ω + ε / 2 + 2 * κ) * benchmark σ δ m l S.card := by
      have hp := Real.rpow_le_rpow_of_exponent_ge hδ hδ₁
        (show ω + ε / 2 + 2 * κ ≤ ω + ε by linarith)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hC.le) hu
    _ = (C * δ ^ (ω + ε / 2)) * (δ ^ (2 * κ) * benchmark σ δ m l S.card) := by
      rw [Real.rpow_add hδ]
      ring
    _ ≤ _ := by
      calc
        _ ≤ (C * δ ^ (ω + ε / 2)) * (J * benchmark σ r M 1 T.card) :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
        _ = _ := by ring

end

end OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1
