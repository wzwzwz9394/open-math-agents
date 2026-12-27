import OMAReductions.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1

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

/-- The convex Wolff count in a fixed ball bounds total normalized tube volume. -/
def H1 : Prop :=
  ∃ B : ℝ, 1 ≤ B ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 → ∀ m : ℝ, 0 ≤ m →
    ∀ S : Finset Param, bounded S → katzTao δ m S →
      δ ^ 2 * (S.card : ℝ) ≤ B * m

/-- A two-point incidence bound starts the iteration at loss one. -/
def H2 : Prop := D (1 / 2) 1

/-- Wang and Zahl, Proposition 1.6, the passage from D to E. -/
def H3 : Prop := ∀ σ ω : ℝ, 0 ≤ σ → σ ≤ 1 / 2 → 0 ≤ ω → D σ ω → E σ ω

/-- Wang and Zahl, Proposition 1.7, the positive exponent gain. -/
def H4 : Prop :=
  ∀ σ ω : ℝ, 0 < σ → σ ≤ 1 / 2 → 0 < ω → ω ≤ 1 →
    ∃ g : ℝ, 0 < g ∧ g ≤ ω ∧ (E σ ω → D σ (ω - g))

section
private theorem katzTao_mono {δ m m' : ℝ} {S : Finset Param} (hm : m ≤ m')
    (h : katzTao δ m S) : katzTao δ m' S := by
  intro K hK F hF ht
  exact (h K hK F hF ht).trans (mul_le_mul_left
    (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hm (sq_nonneg δ))) _)

private theorem slab_mono {δ l l' : ℝ} {S : Finset Param} (hl : l ≤ l')
    (h : frostmanSlab δ l S) : frostmanSlab δ l' S := by
  intro v b t ht F hF hcontain
  exact (h v b t ht F hF hcontain).trans (mul_le_mul_left
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _))) _)

private theorem shading_mono {δ ρ ρ' : ℝ} {S : Finset Param} {Y : Param → Set (Space 3)}
    (hρ : ρ' ≤ ρ) (h : shading δ ρ S Y) : shading δ ρ' S Y := by
  intro p hp
  obtain ⟨hY, hsub, hvol⟩ := h p hp
  exact ⟨hY, hsub, (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right hρ (sq_nonneg δ))).trans hvol⟩

private theorem D_trade (hcount : H1) {s σ ω w : ℝ}
    (hs : s ≤ σ) (hw : ω + 3 * (σ - s) ≤ w) (hD : D σ ω) : D s w := by
  obtain ⟨B, hB, hcount⟩ := hcount
  intro ε hε
  obtain ⟨η, hη, d, hd, A, hA, hD⟩ := hD ε hε
  let η' := min η 1
  let d' := min d (min (1 / 2) (1 / B))
  have hBp : 0 < B := by linarith
  refine ⟨η', lt_min hη zero_lt_one, d', lt_min hd (lt_min (by norm_num) (by positivity)),
    A, hA, ?_⟩
  intro δ hδ hδd S Y hS hbounded hdistinct hKT hslab hshade
  have hδhalf : δ ≤ 1 / 2 := (hδd.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hδone : δ ≤ 1 := hδhalf.trans (by norm_num)
  have power_mono : ∀ {x y : ℝ}, x ≤ y → δ ^ y ≤ δ ^ x :=
    fun h => Real.rpow_le_rpow_of_exponent_ge hδ hδone h
  have hη' : η' ≤ η := min_le_left _ _
  have herr : δ ^ (-η') ≤ δ ^ (-η) := power_mono (neg_le_neg hη')
  have hvol := hD δ hδ (hδd.trans (min_le_left _ _)) S Y hS hbounded hdistinct
    (katzTao_mono herr hKT) (slab_mono herr hslab) (shading_mono (power_mono hη') hshade)
  have hsmall : δ ≤ 1 / B := (hδd.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hBδ : B ≤ 1 / δ := by
    apply (le_div_iff₀ hδ).2
    rw [mul_comm]
    exact (le_div_iff₀ hBp).1 hsmall
  have hηδ : δ ^ (-η') ≤ 1 / δ := by
    simpa only [Real.rpow_neg_one, one_div] using
      (power_mono (neg_le_neg (min_le_right η (1 : ℝ))))
  have hN : δ * (S.card : ℝ) ≤ δ ^ (-3 : ℝ) := by
    have hbound := hcount δ hδ hδhalf _ (Real.rpow_nonneg hδ.le _) S hbounded hKT
    have hprod : δ ^ 2 * (S.card : ℝ) ≤ (1 / δ) * (1 / δ) :=
      hbound.trans (mul_le_mul hBδ hηδ (Real.rpow_nonneg hδ.le _) (by positivity))
    apply (mul_le_mul_iff_right₀ hδ).1
    calc
      δ * (δ * (S.card : ℝ)) = δ ^ 2 * (S.card : ℝ) := by ring
      _ ≤ (1 / δ) * (1 / δ) := hprod
      _ = δ * δ ^ (-3 : ℝ) := by
        rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hδ.le,
          Real.rpow_natCast]
        field_simp
  let x := δ * (S.card : ℝ)
  have hcard : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS.card_pos
  have hx : 0 < x := mul_pos hδ hcard
  have hratio : x ^ (σ - s) ≤ δ ^ (-(3 * (σ - s))) := by
    have h := Real.rpow_le_rpow hx.le hN (sub_nonneg.mpr hs)
    rw [← Real.rpow_mul hδ.le] at h
    simpa only [neg_mul] using h
  have hpower : δ ^ (w + ε) * x ^ (σ - s) ≤ δ ^ (ω + ε) := by
    calc
      _ ≤ δ ^ (w + ε) * δ ^ (-(3 * (σ - s))) :=
        mul_le_mul_of_nonneg_left hratio (Real.rpow_nonneg hδ.le _)
      _ = δ ^ ((w + ε) + -(3 * (σ - s))) := (Real.rpow_add hδ _ _).symm
      _ ≤ _ := power_mono (by linarith)
  refine (ENNReal.ofReal_le_ofReal ?_).trans hvol
  change A * δ ^ (w + ε) * (δ ^ 2 * (S.card : ℝ)) * x ^ (-s) ≤ _
  calc
    _ = (A * (δ ^ 2 * (S.card : ℝ))) * x ^ (-σ) *
        (δ ^ (w + ε) * x ^ (σ - s)) := by
          rw [show -s = -σ + (σ - s) by ring, Real.rpow_add hx]
          ring
    _ ≤ (A * (δ ^ 2 * (S.card : ℝ))) * x ^ (-σ) * δ ^ (ω + ε) :=
      mul_le_mul_of_nonneg_left hpower (by positivity)
    _ = _ := by dsimp [x]; ring

private theorem D_limit {σ ω : ℝ} (h : ∀ w > ω, D σ w) : D σ ω := by
  intro ε hε
  obtain ⟨η, hη, d, hd, A, hA, hv⟩ := h (ω + ε / 2) (by linarith) (ε / 2) (by linarith)
  refine ⟨η, hη, d, hd, A, hA, ?_⟩
  simpa only [show ω + ε / 2 + ε / 2 = ω + ε by ring] using hv

private theorem starting_loss (hcount : H1) (hbase : H2) (htransfer : H3) (hgain : H4)
    (ω : ℝ) (hω : 0 < ω) : D (1 / 2) ω := by
  let G := {w : ℝ | w ∈ Icc 0 1 ∧ D (1 / 2) w}
  have hG : G.Nonempty := ⟨1, ⟨zero_le_one, le_rfl⟩, hbase⟩
  have hGl : BddBelow G := ⟨0, fun _ hw => hw.1.1⟩
  let w := sInf G
  have hw0 : 0 ≤ w := le_csInf hG fun _ hz => hz.1.1
  have hw1 : w ≤ 1 := csInf_le hGl ⟨⟨zero_le_one, le_rfl⟩, hbase⟩
  have hD : D (1 / 2) w := by
    apply D_limit
    intro w' hw'
    obtain ⟨z, hz, hzw⟩ := exists_lt_of_csInf_lt hG hw'
    exact D_trade hcount le_rfl (by simpa using hzw.le) hz.2
  have hw : w = 0 := by
    by_contra hne
    have hwpos : 0 < w := lt_of_le_of_ne hw0 (Ne.symm hne)
    obtain ⟨g, hg, hgw, himprove⟩ := hgain (1 / 2) w (by norm_num) le_rfl hwpos hw1
    have hbetter := himprove (htransfer (1 / 2) w (by norm_num) le_rfl hw0 hD)
    have hmem : w - g ∈ G := ⟨⟨sub_nonneg.mpr hgw, by linarith⟩, hbetter⟩
    have hmin := csInf_le hGl hmem
    change w ≤ w - g at hmin
    linarith
  exact D_trade hcount le_rfl (by linarith [hw]) hD

private theorem at_zero (hcount : H1) (hbase : H2) (htransfer : H3) (hgain : H4) :
    E 0 0 := by
  apply htransfer 0 0 (by norm_num) (by norm_num) (by norm_num)
  apply D_limit
  intro w hw
  let ω := min w 1
  have hω : 0 < ω := lt_min hw zero_lt_one
  have hω₁ : ω ≤ 1 := min_le_right _ _
  suffices h : D 0 ω by
    exact D_trade hcount le_rfl (by dsimp [ω]; linarith [min_le_left w (1 : ℝ)]) h
  let G := {s : ℝ | s ∈ Icc 0 (1 / 2 : ℝ) ∧ D s ω}
  have hG : G.Nonempty := ⟨1 / 2, ⟨by norm_num, le_rfl⟩,
    starting_loss hcount hbase htransfer hgain ω hω⟩
  have hGl : BddBelow G := ⟨0, fun _ hs => hs.1.1⟩
  let s := sInf G
  have hs0 : 0 ≤ s := le_csInf hG fun _ hz => hz.1.1
  have hs1 : s ≤ 1 / 2 := by
    obtain ⟨z, hz⟩ := hG
    exact (csInf_le hGl hz).trans hz.1.2
  have hD : D s ω := by
    apply D_limit
    intro w' hw'
    have hb : sInf G < s + (w' - ω) / 3 := by
      change s < s + (w' - ω) / 3
      linarith
    obtain ⟨z, hz, hzb⟩ := exists_lt_of_csInf_lt hG hb
    exact D_trade hcount (csInf_le hGl hz) (by linarith) hz.2
  have hs : s = 0 := by
    by_contra hne
    have hpos := lt_of_le_of_ne hs0 (Ne.symm hne)
    obtain ⟨g, hg, _, himprove⟩ := hgain s ω hpos hs1 hω hω₁
    have hbetter := himprove (htransfer s ω hs0 hs1 hω.le hD)
    let q := min (s / 2) (g / 3)
    have hq : 0 < q := lt_min (by linarith) (by linarith)
    have hq_s : q ≤ s / 2 := min_le_left _ _
    have hq_g : q ≤ g / 3 := min_le_right _ _
    have hsmall : s - q ∈ G := ⟨⟨by linarith, by linarith⟩,
      D_trade hcount (by linarith) (by linarith) hbetter⟩
    have hmin := csInf_le hGl hsmall
    change s ≤ s - q at hmin
    linarith
  simpa only [hs] using hD

private theorem arbitrary_density (hcount : H1) (hE : E 0 0) :
    OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1.H4 := by
  obtain ⟨B, hB, hcount⟩ := hcount
  intro a ha
  obtain ⟨η, hη, d, hd, C, hC, hvol⟩ := hE a ha
  let k := 1 + 2 / η
  have hk : 0 < k := by dsimp [k]; positivity
  have hk₁ : 0 ≤ 2 / η := by positivity
  have hBp : 0 < B := by linarith
  let A := min C (1 / B)
  have hA : 0 < A := lt_min hC (by positivity)
  refine ⟨k, hk, min d (1 / 2), lt_min hd (by norm_num), A, hA, ?_⟩
  intro δ hδ hδd ρ m hρ hρ₁ hm S Y hS hbounded hdistinct hKT hshade
  have hmpos : 0 < m := by linarith
  have hδhalf : δ ≤ 1 / 2 := hδd.trans (min_le_right _ _)
  have hδ₁ : δ ≤ 1 := hδhalf.trans (by norm_num)
  have hδa : δ ^ a ≤ 1 := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hδ hδ₁ ha.le
  by_cases hdense : δ ^ η ≤ ρ
  · have hmain := hvol δ hδ (hδd.trans (min_le_left _ _)) m 1 hm le_rfl S Y hS hbounded
      hdistinct hKT (Or.inl rfl) (shading_mono hdense hshade)
    simp only [zero_add, neg_zero, Real.rpow_zero, mul_one] at hmain
    have hρk : ρ ^ k ≤ 1 := by
      simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hρ hρ₁ hk.le
    have hAρ : A * ρ ^ k ≤ C := by
      simpa only [mul_one] using
        mul_le_mul (min_le_left C (1 / B)) hρk (Real.rpow_nonneg hρ.le _) hC.le
    refine (ENNReal.ofReal_le_ofReal ?_).trans hmain
    calc
      A * δ ^ a * ρ ^ k / m * (δ ^ 2 * (S.card : ℝ))
          = A * ρ ^ k * δ ^ a * (δ ^ 2 * (S.card : ℝ)) / m := by ring
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ hmpos.le
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hAρ (Real.rpow_nonneg hδ.le _)) (by positivity)
  · obtain ⟨p, hp⟩ := hS
    have hsingle : volume (Y p) ≤ volume (⋃ p ∈ S, Y p) :=
      measure_mono (subset_iUnion_of_subset p (subset_iUnion_of_subset hp Subset.rfl))
    refine (ENNReal.ofReal_le_ofReal ?_).trans ((hshade p hp).2.2.trans hsingle)
    have hsize : δ ^ 2 * (S.card : ℝ) / m ≤ B :=
      (div_le_iff₀ hmpos).2 (hcount δ hδ hδhalf m hmpos.le S hbounded hKT)
    have hAB : A * B ≤ 1 := (le_div_iff₀ hBp).1 (min_le_right C (1 / B))
    have hρk : ρ ^ k ≤ ρ * δ ^ 2 := by
      have hp : ρ ^ (2 / η) ≤ (δ ^ η) ^ (2 / η) :=
        Real.rpow_le_rpow hρ.le (le_of_not_ge hdense) hk₁
      rw [← Real.rpow_mul hδ.le, show η * (2 / η) = 2 by field_simp [hη.ne'],
        Real.rpow_two] at hp
      simpa only [k, Real.rpow_add hρ, Real.rpow_one] using
        mul_le_mul_of_nonneg_left hp hρ.le
    calc
      A * δ ^ a * ρ ^ k / m * (δ ^ 2 * (S.card : ℝ))
          = A * (δ ^ 2 * (S.card : ℝ) / m) * δ ^ a * ρ ^ k := by ring
      _ ≤ A * B * δ ^ a * ρ ^ k := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsize hA.le) (Real.rpow_nonneg hδ.le _))
          (Real.rpow_nonneg hρ.le _)
      _ ≤ ρ * δ ^ 2 := by
        have h := mul_le_mul hAB hδa (Real.rpow_nonneg hδ.le _) zero_le_one
        simpa only [one_mul] using mul_le_mul h hρk (Real.rpow_nonneg hρ.le _) (by positivity)

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1.H4 := by
  intro hcount hbase htransfer hgain
  exact arbitrary_density hcount (at_zero hcount hbase htransfer hgain)

end

end OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1
