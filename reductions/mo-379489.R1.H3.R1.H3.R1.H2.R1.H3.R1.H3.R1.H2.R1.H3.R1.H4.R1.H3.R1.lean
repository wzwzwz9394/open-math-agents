import OMAReductions.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1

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

private def slab (v : Direction 3) (b t : ℝ) : Set (Space 3) :=
  closedBall (0 : Space 3) 4 ∩ {x | |inner ℝ (v : Space 3) x - b| ≤ t}

private def frostmanSlab (δ l : ℝ) (S : Finset Param) : Prop :=
  ∀ (v : Direction 3) (b t : ℝ), 0 < t →
    ∀ F ⊆ S, (∀ p ∈ F, tube δ p ⊆ slab v b t) →
      (F.card : ℝ≥0∞) ≤ ENNReal.ofReal (l * (S.card : ℝ)) * volume (slab v b t)

private def shading (δ density : ℝ) (S : Finset Param) (Y : Param → Set (Space 3)) : Prop :=
  ∀ p ∈ S, MeasurableSet (Y p) ∧ Y p ⊆ tube δ p ∧
    ENNReal.ofReal (density * δ ^ 2) ≤ volume (Y p)

private def D (σ ω : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ η : ℝ, 0 < η ∧ ∃ d : ℝ, 0 < d ∧ ∃ A : ℝ, 0 < A ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ d →
        ∀ (S : Finset Param) (Y : Param → Set (Space 3)),
          S.Nonempty → bounded S → distinctTubes δ S →
          katzTao δ (δ ^ (-η)) S → frostmanSlab δ (δ ^ (-η)) S →
          shading δ (δ ^ η) S Y →
          ENNReal.ofReal (A * δ ^ (ω + ε) * (δ ^ 2 * (S.card : ℝ)) *
            (δ * (S.card : ℝ)) ^ (-σ)) ≤ volume (⋃ p ∈ S, Y p)

private def E (σ ω : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ η : ℝ, 0 < η ∧ ∃ d : ℝ, 0 < d ∧ ∃ A : ℝ, 0 < A ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ d → ∀ m l : ℝ, 1 ≤ m → 1 ≤ l →
        ∀ (S : Finset Param) (Y : Param → Set (Space 3)),
          S.Nonempty → bounded S → distinctTubes δ S →
          katzTao δ m S → (σ = 0 ∨ frostmanSlab δ l S) →
          shading δ (δ ^ η) S Y →
          ENNReal.ofReal (A * δ ^ (ω + ε) * (δ ^ 2 * (S.card : ℝ)) / m *
            (m ^ (-(3 / 2 : ℝ)) * l * (δ * (S.card : ℝ))) ^ (-σ)) ≤
              volume (⋃ p ∈ S, Y p)
private def ESmallSlab (σ ω : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ η : ℝ, 0 < η ∧ ∃ d : ℝ, 0 < d ∧ ∃ A : ℝ, 0 < A ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ d → ∀ m : ℝ, 1 ≤ m →
        ∀ (S : Finset Param) (Y : Param → Set (Space 3)),
          S.Nonempty → bounded S → distinctTubes δ S →
          katzTao δ m S → frostmanSlab δ (δ ^ (-η)) S →
          shading δ (δ ^ η) S Y →
          ENNReal.ofReal (A * δ ^ (ω + ε) * (δ ^ 2 * (S.card : ℝ)) / m *
            (m ^ (-(3 / 2 : ℝ)) * (δ * (S.card : ℝ))) ^ (-σ)) ≤
              volume (⋃ p ∈ S, Y p)

/-- The general slab estimate in the range where the slab loss exceeds a power cutoff. -/
private def ELargeSlab (σ ω β : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ η : ℝ, 0 < η ∧ ∃ d : ℝ, 0 < d ∧ ∃ A : ℝ, 0 < A ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ d → ∀ m l : ℝ, 1 ≤ m → 1 ≤ l →
        ∀ (S : Finset Param) (Y : Param → Set (Space 3)),
          S.Nonempty → bounded S → distinctTubes δ S →
          katzTao δ m S → frostmanSlab δ l S → ¬ frostmanSlab δ (δ ^ (-β)) S →
          shading δ (δ ^ η) S Y →
          ENNReal.ofReal (A * δ ^ (ω + ε) * (δ ^ 2 * (S.card : ℝ)) / m *
            (m ^ (-(3 / 2 : ℝ)) * l * (δ * (S.card : ℝ))) ^ (-σ)) ≤
              volume (⋃ p ∈ S, Y p)

/-- The small slab estimate in the range where the Katz–Tao loss exceeds a power cutoff. -/
private def ESmallSlabLargeKatzTao (σ ω β : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ η : ℝ, 0 < η ∧ ∃ d : ℝ, 0 < d ∧ ∃ A : ℝ, 0 < A ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ d → ∀ m : ℝ, 1 ≤ m →
        ∀ (S : Finset Param) (Y : Param → Set (Space 3)),
          S.Nonempty → bounded S → distinctTubes δ S →
          katzTao δ m S → ¬ katzTao δ (δ ^ (-β)) S → frostmanSlab δ (δ ^ (-η)) S →
          shading δ (δ ^ η) S Y →
          ENNReal.ofReal (A * δ ^ (ω + ε) * (δ ^ 2 * (S.card : ℝ)) / m *
            (m ^ (-(3 / 2 : ℝ)) * (δ * (S.card : ℝ))) ^ (-σ)) ≤
              volume (⋃ p ∈ S, Y p)

/-- Bounded families of essentially distinct tubes have polynomial size. -/
def H1 : Prop := ∃ B : ℝ, 0 < B ∧
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 → ∀ S : Finset Param,
    bounded S → distinctTubes δ S → (S.card : ℝ) ≤ B / δ ^ 6

/-- The large slab loss case of Wang and Zahl, Proposition 5.14. -/
def H2 : Prop :=
  ∀ σ ω : ℝ, 0 < σ → σ ≤ 1 / 2 → 0 < ω →
    ESmallSlab σ ω → ∀ β > 0, ELargeSlab σ ω β

/-- The large Katz–Tao loss case of Wang and Zahl, Lemma 6.4. -/
def H3 : Prop :=
  ∀ σ ω w β : ℝ, 0 < σ → σ ≤ 1 / 2 → 0 < ω → ω < w → 0 < β →
    D σ ω → E σ w →
    ∃ a : ℝ, 0 < a ∧ a ≤ (w - ω) / 2 ∧ ESmallSlabLargeKatzTao σ (w - a) β

section

private theorem slab_mono {δ l l' : ℝ} {S : Finset Param}
    (hl : l ≤ l') (hf : frostmanSlab δ l S) : frostmanSlab δ l' S := by
  intro v b t ht F hF hsub
  exact (hf v b t ht F hF hsub).trans (mul_le_mul_left
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _))) _)

private theorem shading_mono {δ ρ ρ' : ℝ} {S : Finset Param} {Y : Param → Set (Space 3)}
    (hρ : ρ' ≤ ρ) (hY : shading δ ρ S Y) : shading δ ρ' S Y := by
  intro p hp
  obtain ⟨hYm, hsub, hvol⟩ := hY p hp
  exact ⟨hYm, hsub, (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right hρ (sq_nonneg δ))).trans hvol⟩

private theorem slab_lift (lift : H2) {σ ω : ℝ} (hs : 0 < σ) (hs' : σ ≤ 1 / 2)
    (hw : 0 < ω) (hsmall : ESmallSlab σ ω) : E σ ω := by
  intro ε hε
  obtain ⟨η₁, hη₁, d₁, hd₁, A₁, hA₁, hvol₁⟩ := hsmall ε hε
  obtain ⟨η₂, hη₂, d₂, hd₂, A₂, hA₂, hvol₂⟩ := lift σ ω hs hs' hw hsmall η₁ hη₁ ε hε
  let η := min η₁ η₂
  let d := min 1 (min d₁ d₂)
  let A := min A₁ A₂
  refine ⟨η, lt_min hη₁ hη₂, d, lt_min zero_lt_one (lt_min hd₁ hd₂), A, lt_min hA₁ hA₂, ?_⟩
  intro δ hδ hδd m l hm hl S Y hn hb hx hk hf hy
  have hf' : frostmanSlab δ l S := hf.resolve_left hs.ne'
  have hδ₁ : δ ≤ 1 := hδd.trans (min_le_left _ _)
  have hd₁' : δ ≤ d₁ := (hδd.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hd₂' : δ ≤ d₂ := (hδd.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hm' : 0 < m := by linarith
  have hl' : 0 < l := by linarith
  by_cases h : frostmanSlab δ (δ ^ (-η₁)) S
  · have hρ : δ ^ η₁ ≤ δ ^ η :=
      Real.rpow_le_rpow_of_exponent_ge hδ hδ₁ (min_le_left _ _)
    refine (ENNReal.ofReal_le_ofReal ?_).trans
      (hvol₁ δ hδ hd₁' m hm S Y hn hb hx hk h (shading_mono hρ hy))
    have hp : (m ^ (-(3 / 2 : ℝ)) * l * (δ * (S.card : ℝ))) ^ (-σ) ≤
        (m ^ (-(3 / 2 : ℝ)) * (δ * (S.card : ℝ))) ^ (-σ) := by
      have hN : (0 : ℝ) < S.card := by exact_mod_cast hn.card_pos
      apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (neg_nonpos.mpr hs.le)
      calc
        _ = m ^ (-(3 / 2 : ℝ)) * 1 * (δ * (S.card : ℝ)) := by rw [mul_one]
        _ ≤ _ := by gcongr
    have hA : A ≤ A₁ := min_le_left _ _
    gcongr
  · have hρ : δ ^ η₂ ≤ δ ^ η :=
      Real.rpow_le_rpow_of_exponent_ge hδ hδ₁ (min_le_right _ _)
    refine (ENNReal.ofReal_le_ofReal ?_).trans
      (hvol₂ δ hδ hd₂' m l hm hl S Y hn hb hx hk hf' h (shading_mono hρ hy))
    have hA : A ≤ A₂ := min_le_right _ _
    gcongr

private theorem gain_full (gain : H3) {σ ω w : ℝ} (hs : 0 < σ) (hs' : σ ≤ 1 / 2)
    (hw : 0 < ω) (hgap : ω < w) (hD : D σ ω) (hE : E σ w) :
    ∃ a : ℝ, 0 < a ∧ a ≤ (w - ω) / 2 ∧ ESmallSlab σ (w - a) := by
  let e := (w - ω) / 2
  have he : 0 < e := by dsimp [e]; linarith
  obtain ⟨η₁, hη₁, d₁, hd₁, A₁, hA₁, hvol₁⟩ := hD e he
  obtain ⟨a, ha, hale, hE'⟩ := gain σ ω w η₁ hs hs' hw hgap hη₁ hD hE
  refine ⟨a, ha, hale, ?_⟩
  intro ε hε
  obtain ⟨η₂, hη₂, d₂, hd₂, A₂, hA₂, hvol₂⟩ := hE' ε hε
  let η := min η₁ η₂
  let d := min 1 (min d₁ d₂)
  let A := min A₁ A₂
  refine ⟨η, lt_min hη₁ hη₂, d, lt_min zero_lt_one (lt_min hd₁ hd₂),
    A, lt_min hA₁ hA₂, ?_⟩
  intro δ hδ hδd m hm S Y hn hb hx hk hf hy
  have hδ₁ : δ ≤ 1 := hδd.trans (min_le_left _ _)
  have hd₁' : δ ≤ d₁ := (hδd.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hd₂' : δ ≤ d₂ := (hδd.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hpow : ∀ {x y : ℝ}, x ≤ y → δ ^ y ≤ δ ^ x :=
    fun h => Real.rpow_le_rpow_of_exponent_ge hδ hδ₁ h
  have hm' : 0 < m := by linarith
  by_cases h : katzTao δ (δ ^ (-η₁)) S
  · have hη : η ≤ η₁ := min_le_left _ _
    refine (ENNReal.ofReal_le_ofReal ?_).trans
      (hvol₁ δ hδ hd₁' S Y hn hb hx h
        (slab_mono (hpow (neg_le_neg hη)) hf) (shading_mono (hpow hη) hy))
    have hx' : 0 ≤ δ * (S.card : ℝ) := by positivity
    have hp : m ^ ((3 / 2) * σ - 1) ≤ 1 := by
      simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hm
        (show (3 / 2) * σ - 1 ≤ 0 by linarith)
    have hδpow : δ ^ (w - a + ε) ≤ δ ^ (ω + e) := by
      apply hpow
      dsimp [e]
      linarith
    have hA : A ≤ A₁ := min_le_left _ _
    calc
      _ = A * δ ^ (w - a + ε) * (δ ^ 2 * (S.card : ℝ)) *
          (m ^ ((3 / 2) * σ - 1) * (δ * (S.card : ℝ)) ^ (-σ)) := by
        rw [Real.mul_rpow (by positivity) hx', ← Real.rpow_mul hm'.le,
          show (-(3 / 2 : ℝ)) * -σ = (3 / 2) * σ by ring,
          Real.rpow_sub hm', Real.rpow_one]
        ring
      _ ≤ A₁ * δ ^ (ω + e) * (δ ^ 2 * (S.card : ℝ)) *
          (1 * (δ * (S.card : ℝ)) ^ (-σ)) := by gcongr
      _ = _ := by rw [one_mul]
  · have hη : η ≤ η₂ := min_le_right _ _
    refine (ENNReal.ofReal_le_ofReal ?_).trans
      (hvol₂ δ hδ hd₂' m hm S Y hn hb hx hk h
        (slab_mono (hpow (neg_le_neg hη)) hf) (shading_mono (hpow hη) hy))
    have hA : A ≤ A₂ := min_le_right _ _
    gcongr

private theorem D_mono {σ w w' : ℝ} (hw : w ≤ w') (h : D σ w) : D σ w' := by
  intro ε hε
  obtain ⟨η, hη, d, hd, A, hA, hv⟩ := h ε hε
  refine ⟨η, hη, min d 1, lt_min hd zero_lt_one, A, hA, ?_⟩
  intro δ hδ hδd S Y hn hb hx hk hf hy
  have hp : δ ^ (w' + ε) ≤ δ ^ (w + ε) :=
    Real.rpow_le_rpow_of_exponent_ge hδ (hδd.trans (min_le_right _ _)) (by linarith)
  refine (ENNReal.ofReal_le_ofReal ?_).trans
    (hv δ hδ (hδd.trans (min_le_left _ _)) S Y hn hb hx hk hf hy)
  gcongr

private theorem E_mono {σ w w' : ℝ} (hw : w ≤ w') (h : E σ w) : E σ w' := by
  intro ε hε
  obtain ⟨η, hη, d, hd, A, hA, hv⟩ := h ε hε
  refine ⟨η, hη, min d 1, lt_min hd zero_lt_one, A, hA, ?_⟩
  intro δ hδ hδd m l hm hl S Y hn hb hx hk hf hy
  have hp : δ ^ (w' + ε) ≤ δ ^ (w + ε) :=
    Real.rpow_le_rpow_of_exponent_ge hδ (hδd.trans (min_le_right _ _)) (by linarith)
  have hm' : 0 < m := by linarith
  refine (ENNReal.ofReal_le_ofReal ?_).trans
    (hv δ hδ (hδd.trans (min_le_left _ _)) m l hm hl S Y hn hb hx hk hf hy)
  gcongr

private theorem E_limit {σ w : ℝ} (h : ∀ w' > w, E σ w') : E σ w := by
  intro ε hε
  obtain ⟨η, hη, d, hd, A, hA, hv⟩ :=
    h (w + ε / 2) (by linarith) (ε / 2) (by positivity)
  refine ⟨η, hη, d, hd, A, hA, ?_⟩
  simpa only [show w + ε / 2 + ε / 2 = w + ε by ring] using hv

private theorem base (packing : H1) {σ : ℝ} (hs : 0 ≤ σ) (hs' : σ ≤ 1 / 2) : E σ 7 := by
  obtain ⟨B, hB, hbound⟩ := packing
  intro ε hε
  refine ⟨ε, hε, 1 / 2, by norm_num, 1 / B, by positivity, ?_⟩
  intro δ hδ hhalf m l hm hl S Y hn hb hx hk hf hy
  have hδ₁ : δ ≤ 1 := hhalf.trans (by norm_num)
  have hN : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hn.card_pos
  have hm' : 0 < m := by linarith
  have hl' : 0 < l := by linarith
  have hsize : δ ^ 6 * (S.card : ℝ) ≤ B := by
    have := (le_div_iff₀ (by positivity : 0 < δ ^ 6)).mp (hbound δ hδ hhalf S hb hx)
    simpa only [mul_comm] using this
  have hfactor :
      δ ^ 2 * (S.card : ℝ) / m *
        (m ^ (-(3 / 2 : ℝ)) * l * (δ * (S.card : ℝ))) ^ (-σ) ≤
          δ * (S.card : ℝ) := by
    have hpow : m ^ ((3 / 2) * σ - 1) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_exponent_le hm (show (3 / 2) * σ - 1 ≤ 0 by linarith)
    have hδpow : (l * (δ * (S.card : ℝ))) ^ (-σ) ≤ δ⁻¹ := by
      have hle : δ ≤ l * (δ * (S.card : ℝ)) := by
        calc
          δ = 1 * (δ * 1) := by ring
          _ ≤ _ := by gcongr
      exact (Real.rpow_le_rpow_of_nonpos hδ hle (neg_nonpos.mpr hs)).trans (by
        rw [← Real.rpow_neg_one δ]
        exact Real.rpow_le_rpow_of_exponent_ge hδ hδ₁ (by linarith))
    calc
      _ = δ ^ 2 * (S.card : ℝ) *
          (m ^ ((3 / 2) * σ - 1) * (l * (δ * (S.card : ℝ))) ^ (-σ)) := by
        rw [mul_assoc (m ^ (-(3 / 2 : ℝ))), Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul hm'.le, Real.rpow_sub hm', Real.rpow_one]
        have he : (-(3 / 2 : ℝ)) * -σ = (3 / 2) * σ := by ring
        rw [he]
        ring
      _ ≤ δ ^ 2 * (S.card : ℝ) * (1 * δ⁻¹) := by gcongr
      _ = _ := by field_simp
  obtain ⟨p, hp⟩ := hn
  have hsingle : volume (Y p) ≤ volume (⋃ q ∈ S, Y q) :=
    measure_mono (subset_iUnion_of_subset p (subset_iUnion_of_subset hp Subset.rfl))
  refine (ENNReal.ofReal_le_ofReal ?_).trans ((hy p hp).2.2.trans hsingle)
  calc
    _ = 1 / B * δ ^ ((7 : ℝ) + ε) *
        (δ ^ 2 * (S.card : ℝ) / m *
          (m ^ (-(3 / 2 : ℝ)) * l * (δ * (S.card : ℝ))) ^ (-σ)) := by ring
    _ ≤ 1 / B * δ ^ ((7 : ℝ) + ε) * (δ * (S.card : ℝ)) := by gcongr
    _ = δ ^ ε * δ ^ 2 * ((δ ^ 6 * (S.card : ℝ)) / B) := by
      rw [Real.rpow_add hδ, show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      ring
    _ ≤ δ ^ ε * δ ^ 2 * 1 := by
      gcongr
      exact (div_le_one hB).2 hsize
    _ = _ := mul_one _

private theorem transfer_positive (packing : H1) (lift : H2) (gain : H3)
    {σ ω : ℝ} (hs : 0 < σ) (hs' : σ ≤ 1 / 2) (hw : 0 < ω) (hD : D σ ω) : E σ ω := by
  let G := {w : ℝ | ω ≤ w ∧ E σ w}
  have hG : G.Nonempty := ⟨max ω 7, le_max_left _ _, E_mono (le_max_right _ _) (base packing hs.le hs')⟩
  have hGl : BddBelow G := ⟨ω, fun _ hx => hx.1⟩
  let w := sInf G
  have hww : ω ≤ w := le_csInf hG fun _ hx => hx.1
  have hE : E σ w := by
    apply E_limit
    intro z hz
    obtain ⟨t, ht, htz⟩ := exists_lt_of_csInf_lt hG hz
    exact E_mono htz.le ht.2
  have heq : w = ω := by
    by_contra hn
    have hgap : ω < w := lt_of_le_of_ne hww (Ne.symm hn)
    obtain ⟨a, ha, hale, hstep⟩ := gain_full gain hs hs' hw hgap hD hE
    have hwa : ω ≤ w - a := by linarith
    have hsmall : w - a ∈ G :=
      ⟨hwa, slab_lift lift hs hs' (hw.trans_le hwa) hstep⟩
    have hmin := csInf_le hGl hsmall
    change w ≤ w - a at hmin
    linarith
  simpa only [heq] using hE

private theorem transfer_nonzero (packing : H1) (lift : H2) (gain : H3)
    {σ ω : ℝ} (hs : 0 < σ) (hs' : σ ≤ 1 / 2) (hw : 0 ≤ ω) (hD : D σ ω) : E σ ω := by
  apply E_limit
  intro w hw'
  exact transfer_positive packing lift gain hs hs' (hw.trans_lt hw') (D_mono hw'.le hD)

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

private theorem ball_subset_tube (δ : ℝ) (p : Param) :
    closedBall p.2 δ ⊆ tube δ p := by
  intro x hx
  exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simpa only [zero_smul, add_zero] using mem_closedBall.mp hx⟩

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

private theorem universal_slab {δ : ℝ} (hδ : 0 < δ) (S : Finset Param) :
    frostmanSlab δ (δ ^ 3)⁻¹ S := by
  intro v b t ht F hF hc
  by_cases hF' : F.Nonempty
  · obtain ⟨p, hp⟩ := hF'
    have hv : ENNReal.ofReal (δ ^ 3) ≤ volume (slab v b t) := by
      refine le_trans ?_ (measure_mono ((ball_subset_tube δ p).trans (hc p hp)))
      rw [EuclideanSpace.volume_closedBall_fin_three, ENNReal.ofReal_pow hδ.le]
      have hpi : (1 : ℝ) ≤ Real.pi * 4 / 3 := by linarith [Real.pi_gt_three]
      simpa only [ENNReal.ofReal_one, mul_one] using
        mul_le_mul_right (ENNReal.ofReal_le_ofReal hpi) (ENNReal.ofReal δ ^ 3)
    calc
      (F.card : ℝ≥0∞) ≤ (S.card : ℝ≥0∞) := by exact_mod_cast Finset.card_le_card hF
      _ = ENNReal.ofReal ((δ ^ 3)⁻¹ * (S.card : ℝ)) * ENNReal.ofReal (δ ^ 3) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast]
        congr 1
        field_simp
      _ ≤ _ := mul_le_mul_right hv _
  · simp [Finset.not_nonempty_iff_eq_empty.mp hF']

private theorem D_from_zero {s ω : ℝ} (hs : 0 ≤ s) (hD : D 0 ω) : D s (ω + s) := by
  intro ε hε
  obtain ⟨η, hη, d, hd, A, hA, hv⟩ := hD ε hε
  refine ⟨η, hη, d, hd, A, hA, ?_⟩
  intro δ hδ hδd S Y hn hb hx hk hf hy
  have hh := hv δ hδ hδd S Y hn hb hx hk hf hy
  simp only [neg_zero, Real.rpow_zero, mul_one] at hh
  have hn' : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hn.card_pos
  have hcard : δ ≤ δ * (S.card : ℝ) := by simpa using mul_le_mul_of_nonneg_left hn' hδ.le
  have hp : δ ^ s * (δ * (S.card : ℝ)) ^ (-s) ≤ 1 := by
    calc
      _ ≤ δ ^ s * δ ^ (-s) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hδ hcard (neg_nonpos.mpr hs))
          (by positivity)
      _ = 1 := by rw [← Real.rpow_add hδ, add_neg_cancel, Real.rpow_zero]
  refine (ENNReal.ofReal_le_ofReal ?_).trans hh
  rw [show ω + s + ε = ω + ε + s by ring, Real.rpow_add hδ]
  calc
    _ = (A * δ ^ (ω + ε) * (δ ^ 2 * (S.card : ℝ))) *
        (δ ^ s * (δ * (S.card : ℝ)) ^ (-s)) := by ring
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left hp (by positivity)

private theorem transfer_zero (packing : H1) (lift : H2) (gain : H3)
    {ω : ℝ} (hw : 0 ≤ ω) (hD : D 0 ω) : E 0 ω := by
  intro ε hε
  let s := min (ε / 12) (1 / 2)
  have hs : 0 < s := lt_min (by positivity) (by norm_num)
  have hs' : s ≤ 1 / 2 := min_le_right _ _
  have hsε : 6 * s ≤ ε / 2 := by linarith [min_le_left (ε / 12) (1 / 2 : ℝ)]
  obtain ⟨η, hη, d, hd, A, hA, hv⟩ :=
    transfer_nonzero packing lift gain hs hs' (by linarith) (D_from_zero hs.le hD)
      (ε / 2) (by positivity)
  refine ⟨η, hη, min d (1 / 512), lt_min hd (by norm_num), A, hA, ?_⟩
  intro δ hδ hδd m l hm hl S Y hn hb hx hk hf hy
  have hsmall := hδd.trans (min_le_right d (1 / 512))
  have hδ₁ : δ ≤ 1 := hsmall.trans (by norm_num)
  have hm' : 0 < m := by linarith
  have hl' : (1 : ℝ) ≤ (δ ^ 3)⁻¹ := by
    apply (one_le_inv₀ (by positivity : 0 < δ ^ 3)).2
    exact pow_le_one₀ hδ.le hδ₁
  have hr := hv δ hδ (hδd.trans (min_le_left _ _)) m (δ ^ 3)⁻¹ hm hl'
    S Y hn hb hx hk (Or.inr (universal_slab hδ S)) hy
  have h512 : 512 ≤ δ⁻¹ := by
    apply (le_inv_comm₀ (by norm_num : (0 : ℝ) < 512) hδ).2
    simpa using hsmall
  have hcard : δ * (S.card : ℝ) ≤ δ⁻¹ ^ 2 * m := by
    have hc := total_count hδ hδ₁ hm'.le hb hk
    apply (mul_le_mul_iff_right₀ hδ).mp
    calc
      δ * (δ * (S.card : ℝ)) = δ ^ 2 * (S.card : ℝ) := by ring
      _ ≤ 512 * m := hc
      _ ≤ δ⁻¹ * m := mul_le_mul_of_nonneg_right h512 hm'.le
      _ = δ * (δ⁻¹ ^ 2 * m) := by field_simp
  let x := m ^ (-(3 / 2 : ℝ)) * (δ ^ 3)⁻¹ * (δ * (S.card : ℝ))
  have hxpos : 0 < x := by
    have : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hn.card_pos
    dsimp [x]
    positivity
  have hxb : x ≤ δ ^ (-5 : ℝ) := by
    have hmp : m ^ (-(1 / 2 : ℝ)) ≤ 1 := by
      simpa only [Real.rpow_zero] using
        Real.rpow_le_rpow_of_exponent_le hm (by norm_num : -(1 / 2 : ℝ) ≤ 0)
    calc
      x ≤ m ^ (-(3 / 2 : ℝ)) * (δ ^ 3)⁻¹ * (δ⁻¹ ^ 2 * m) := by
        dsimp only [x]
        gcongr
      _ = m ^ (-(1 / 2 : ℝ)) * (δ ^ 5)⁻¹ := by
        rw [show -(1 / 2 : ℝ) = -(3 / 2 : ℝ) + 1 by ring, Real.rpow_add hm', Real.rpow_one]
        field_simp
      _ ≤ 1 * (δ ^ 5)⁻¹ := by gcongr
      _ = _ := by
        rw [one_mul, show (-5 : ℝ) = -((5 : ℕ) : ℝ) by norm_num, Real.rpow_neg hδ.le,
          Real.rpow_natCast]
  have hp : δ ^ (5 * s) ≤ x ^ (-s) := by
    have hp := Real.rpow_le_rpow_of_nonpos hxpos hxb (neg_nonpos.mpr hs.le)
    rw [← Real.rpow_mul hδ.le, show (-5 : ℝ) * -s = 5 * s by ring] at hp
    exact hp
  refine (ENNReal.ofReal_le_ofReal ?_).trans hr
  simp only [neg_zero, Real.rpow_zero, mul_one]
  change A * δ ^ (ω + ε) * (δ ^ 2 * (S.card : ℝ)) / m ≤
    A * δ ^ (ω + s + ε / 2) * (δ ^ 2 * (S.card : ℝ)) / m * x ^ (-s)
  calc
    _ ≤ A * δ ^ ((ω + s + ε / 2) + 5 * s) * (δ ^ 2 * (S.card : ℝ)) / m := by
      have h := Real.rpow_le_rpow_of_exponent_ge hδ hδ₁
        (show (ω + s + ε / 2) + 5 * s ≤ ω + ε by linarith)
      gcongr
    _ = A * δ ^ (ω + s + ε / 2) * (δ ^ 2 * (S.card : ℝ)) / m * δ ^ (5 * s) := by
      rw [Real.rpow_add hδ]
      ring
    _ ≤ _ := by gcongr

end

theorem main : H1 → H2 → H3 → OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1.H3 := by
  intro packing lift gain
  intro σ ω hs hs' hw hD
  change D σ ω at hD
  change E σ ω
  rcases hs.eq_or_lt with h | h
  · subst σ
    exact transfer_zero packing lift gain hw hD
  · exact transfer_nonzero packing lift gain h hs' hw hD
end OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1
