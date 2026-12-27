import OMAReductions.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

-- The convex Frostman split follows the proof of Wang and Zahl, Lemma 6.4.
-- https://arxiv.org/abs/2502.17655v1

namespace OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1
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

private def convexFrostman (δ l : ℝ) (S : Finset Param) : Prop :=
  ∀ K : Set (Space 3), Convex ℝ K → ∀ F ⊆ S, (∀ p ∈ F, tube δ p ⊆ K) →
    (F.card : ℝ≥0∞) ≤ ENNReal.ofReal (l * (S.card : ℝ)) * volume K

private noncomputable def mass (σ δ m N : ℝ) : ℝ :=
  δ ^ 2 * δ ^ (-σ) * m ^ ((3 / 2) * σ - 1) * N ^ (1 - σ)

private def gainBound (σ a δ m : ℝ) (S : Finset Param) (Y : Param → Set (Space 3)) : Prop :=
  ENNReal.ofReal (a * mass σ δ m (S.card : ℝ)) ≤ volume (⋃ p ∈ S, Y p)

private def strengthenedFamily (δ τ ζ : ℝ) (S : Finset Param) : Prop :=
  ∃ F : Finset Param, F ⊆ S ∧ δ ^ τ * (S.card : ℝ) ≤ (F.card : ℝ) ∧
    convexFrostman δ (δ ^ (-ζ)) F

private theorem mass_nonneg {σ δ m N : ℝ} (hδ : 0 ≤ δ) (hm : 0 ≤ m) (hN : 0 ≤ N) :
    0 ≤ mass σ δ m N := by
  unfold mass
  positivity

private theorem mass_one {σ δ N : ℝ} (hδ : 0 < δ) (hN : 0 < N) :
    mass σ δ 1 N = δ ^ 2 * N * (δ * N) ^ (-σ) := by
  rw [mass, Real.one_rpow, mul_one, Real.mul_rpow hδ.le hN.le,
    Real.rpow_sub hN, Real.rpow_one, Real.rpow_neg hN.le]
  ring

private theorem mass_eq {σ δ m N : ℝ} (hδ : 0 < δ) (hm : 0 < m) (hN : 0 < N) :
    mass σ δ m N = δ ^ 2 * N / m * (m ^ (-(3 / 2 : ℝ)) * (δ * N)) ^ (-σ) := by
  rw [Real.mul_rpow (Real.rpow_nonneg hm.le _) (mul_nonneg hδ.le hN.le),
    ← Real.rpow_mul hm.le, show (-(3 / 2 : ℝ)) * -σ = (3 / 2) * σ by ring,
    Real.mul_rpow hδ.le hN.le, mass, Real.rpow_sub hm, Real.rpow_one,
    Real.rpow_sub hN, Real.rpow_one, Real.rpow_neg hN.le]
  ring

private theorem mass_le_one {σ δ m N : ℝ} (hs : σ ≤ 1 / 2) (hδ : 0 ≤ δ)
    (hm : 1 ≤ m) (hN : 0 ≤ N) :
    mass σ δ m N ≤ mass σ δ 1 N := by
  have hp : m ^ ((3 / 2) * σ - 1) ≤ 1 := by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_le hm (show (3 / 2) * σ - 1 ≤ 0 by linarith)
  unfold mass
  rw [Real.one_rpow]
  gcongr

private theorem mass_subset {σ δ m N N' τ : ℝ}
    (hs : 0 ≤ σ) (hs' : σ ≤ 1 / 2) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hm : 0 ≤ m) (hN : 0 ≤ N) (hτ : 0 ≤ τ) (hsize : δ ^ τ * N ≤ N') :
    δ ^ τ * mass σ δ m N ≤ mass σ δ m N' := by
  have hbase : 0 ≤ δ ^ τ := Real.rpow_nonneg hδ.le _
  have hbase₁ : δ ^ τ ≤ 1 := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow hδ.le hδ₁ hτ
  have hp : δ ^ τ ≤ (δ ^ τ) ^ (1 - σ) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge (Real.rpow_pos_of_pos hδ _) hbase₁
        (show 1 - σ ≤ 1 by linarith)
  have hpn : δ ^ τ * N ^ (1 - σ) ≤ N' ^ (1 - σ) := by
    exact le_trans (mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg hN _))
        (by
          rw [← Real.mul_rpow hbase hN]
          exact Real.rpow_le_rpow (mul_nonneg hbase hN) hsize (by linarith))
  unfold mass
  calc
    _ = (δ ^ 2 * δ ^ (-σ) * m ^ ((3 / 2) * σ - 1)) * (δ ^ τ * N ^ (1 - σ)) := by ring
    _ ≤ _ := by gcongr

private theorem bound_mono {σ δ m a b : ℝ} (hδ : 0 ≤ δ) (hm : 0 ≤ m)
    {S : Finset Param} {Y : Param → Set (Space 3)}
    (hab : a ≤ b) (h : gainBound σ b δ m S Y) : gainBound σ a δ m S Y :=
  (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right hab (mass_nonneg hδ hm (Nat.cast_nonneg _)))).trans h

private def nearOptimalKatzTao (δ m : ℝ) (S : Finset Param) : Prop :=
  ∀ m' : ℝ, 1 ≤ m' → katzTao δ m' S → m ≤ 2 * m'

private theorem choose_katzTao {δ m : ℝ} {S : Finset Param}
    (hm : 1 ≤ m) (hk : katzTao δ m S) :
    ∃ m' : ℝ, 1 ≤ m' ∧ m' ≤ m ∧ katzTao δ m' S ∧ nearOptimalKatzTao δ m' S := by
  let M : Set ℝ := {r | 1 ≤ r ∧ katzTao δ r S}
  have hmM : m ∈ M := ⟨hm, hk⟩
  have hM : M.Nonempty := ⟨m, hmM⟩
  have hMb : BddBelow M := ⟨1, fun _ hr => hr.1⟩
  have hi : 1 ≤ sInf M := le_csInf hM fun _ hr => hr.1
  obtain ⟨r, hr, hrlt⟩ := exists_lt_of_csInf_lt hM (show sInf M < 2 * sInf M by linarith)
  let m' := min r m
  have hm'M : m' ∈ M := by
    rcases le_total r m with h | h
    · simpa [m', min_eq_left h] using hr
    · simpa [m', min_eq_right h] using hmM
  refine ⟨m', hm'M.1, min_le_right _ _, hm'M.2, ?_⟩
  intro x hx hxk
  exact (min_le_left _ _).trans (hrlt.le.trans
    (mul_le_mul_of_nonneg_left (csInf_le hMb (show x ∈ M from ⟨hx, hxk⟩)) (by norm_num)))

private theorem gain_weaken_katzTao {σ δ m m' a : ℝ} {S : Finset Param}
    {Y : Param → Set (Space 3)} (hs : σ ≤ 1 / 2) (hδ : 0 ≤ δ)
    (hm' : 0 < m') (hmm : m' ≤ m) (ha : 0 ≤ a)
    (h : gainBound σ a δ m' S Y) : gainBound σ a δ m S Y := by
  have hm := Real.rpow_le_rpow_of_nonpos hm' hmm
    (show (3 / 2) * σ - 1 ≤ 0 by linarith)
  unfold gainBound mass at h ⊢
  exact (ENNReal.ofReal_le_ofReal (by gcongr)).trans h

private theorem slab_restrict {δ τ η γ : ℝ} {S F : Finset Param}
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (h : η + τ ≤ γ)
    (hF : F ⊆ S) (hsize : δ ^ τ * (S.card : ℝ) ≤ (F.card : ℝ))
    (hf : frostmanSlab δ (δ ^ (-η)) S) :
    frostmanSlab δ (δ ^ (-γ)) F := by
  intro v b t ht G hGF hc
  refine (hf v b t ht G (hGF.trans hF) hc).trans
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
  calc
    δ ^ (-η) * (S.card : ℝ) = δ ^ (-(η + τ)) * (δ ^ τ * (S.card : ℝ)) := by
      rw [← mul_assoc, ← Real.rpow_add hδ, show -(η + τ) + τ = -η by ring]
    _ ≤ δ ^ (-γ) * (F.card : ℝ) := by
      have hpow := Real.rpow_le_rpow_of_exponent_ge hδ hδ₁ (neg_le_neg h)
      gcongr

private theorem shading_restrict {δ η γ : ℝ} {S F : Finset Param}
    {Y : Param → Set (Space 3)} (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (h : η ≤ γ) (hF : F ⊆ S) (hy : shading δ (δ ^ η) S Y) :
    shading δ (δ ^ γ) F Y := by
  intro p hp
  obtain ⟨hm, hsub, hv⟩ := hy p (hF hp)
  exact ⟨hm, hsub, (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hδ hδ₁ h) (sq_nonneg δ))).trans hv⟩

private theorem gain_subset {σ δ m τ a : ℝ} {S F : Finset Param}
    {Y : Param → Set (Space 3)} (hs : 0 ≤ σ) (hs' : σ ≤ 1 / 2)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hm : 0 ≤ m) (hτ : 0 ≤ τ) (ha : 0 ≤ a)
    (hF : F ⊆ S) (hsize : δ ^ τ * (S.card : ℝ) ≤ (F.card : ℝ))
    (h : gainBound σ a δ m F Y) : gainBound σ (a * δ ^ τ) δ m S Y := by
  refine (ENNReal.ofReal_le_ofReal ?_).trans (h.trans (measure_mono ?_))
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mass_subset hs hs' hδ hδ₁ hm (Nat.cast_nonneg _) hτ hsize) ha
  · exact iUnion₂_mono' fun p hp => ⟨p, hF hp, Subset.rfl⟩

/-- The gain for a family which itself obeys a convex Frostman bound. -/
def H1 : Prop :=
  ∀ σ ω w β : ℝ, 0 < σ → σ ≤ 1 / 2 → 0 < ω → ω < w → 0 < β →
    D σ ω → E σ w →
    ∃ ζ : ℝ, 0 < ζ ∧ ∃ a : ℝ, 0 < a ∧ a ≤ (w - ω) / 2 ∧
      ∃ η : ℝ, 0 < η ∧ ∃ d : ℝ, 0 < d ∧ ∃ A : ℝ, 0 < A ∧
        ∀ δ : ℝ, 0 < δ → δ ≤ d → ∀ m : ℝ, 1 ≤ m →
          ∀ (S : Finset Param) (Y : Param → Set (Space 3)),
            S.Nonempty → bounded S → distinctTubes δ S → katzTao δ m S →
            nearOptimalKatzTao δ m S → ¬ katzTao δ (δ ^ (-β)) S → frostmanSlab δ (δ ^ (-η)) S →
            shading δ (δ ^ η) S Y → convexFrostman δ (δ ^ (-ζ)) S →
            gainBound σ (A * δ ^ (w - a)) δ m S Y

/-- The gain when every sufficiently large subfamily fails the convex Frostman bound. -/
def H2 : Prop :=
  ∀ σ ω w β ζ : ℝ, 0 < σ → σ ≤ 1 / 2 → 0 < ω → ω < w → 0 < β → 0 < ζ →
    D σ ω → E σ w →
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
      ∃ a : ℝ, 0 < a ∧ a ≤ (w - ω) / 2 ∧
        ∃ η : ℝ, 0 < η ∧ ∃ d : ℝ, 0 < d ∧ ∃ A : ℝ, 0 < A ∧
          ∀ δ : ℝ, 0 < δ → δ ≤ d → ∀ m : ℝ, 1 ≤ m →
            ∀ (S : Finset Param) (Y : Param → Set (Space 3)),
              S.Nonempty → bounded S → distinctTubes δ S → katzTao δ m S →
              nearOptimalKatzTao δ m S → ¬ katzTao δ (δ ^ (-β)) S → frostmanSlab δ (δ ^ (-η)) S →
              shading δ (δ ^ η) S Y → ¬ strengthenedFamily δ τ ζ S →
              gainBound σ (A * δ ^ (w - a)) δ m S Y

theorem main : H1 → H2 →
    OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1.H3 := by
  intro structured unstructured σ ω w β hs hs' hw hgap hβ hD hE
  let e := (w - ω) / 2
  have he : 0 < e := by dsimp [e]; linarith
  obtain ⟨ηD, hηD, dD, hdD, AD, hAD, estD⟩ := hD e he
  obtain ⟨ζ, hζ, a₁, ha₁, ha₁gap, η₁, hη₁, d₁, hd₁, A₁, hA₁, est₁⟩ :=
    structured σ ω w ηD hs hs' hw hgap hηD hD hE
  obtain ⟨τ₀, hτ₀, est₂⟩ := unstructured σ ω w β ζ hs hs' hw hgap hβ hζ hD hE
  let τ := min τ₀ (min (a₁ / 2) (min (η₁ / 2) (ηD / 2)))
  have hτ : 0 < τ := lt_min hτ₀ (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hτa : τ ≤ a₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hτη : τ ≤ min (η₁ / 2) (ηD / 2) := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨a₂, ha₂, _, η₂, hη₂, d₂, hd₂, A₂, hA₂, est₂⟩ :=
    est₂ τ hτ (min_le_left _ _)
  let a := min (a₁ / 2) a₂
  have ha : 0 < a := lt_min (by positivity) ha₂
  have haa₁ : a ≤ a₁ / 2 := min_le_left _ _
  have haa₂ : a ≤ a₂ := min_le_right _ _
  have haτ : a + τ ≤ a₁ := by linarith
  refine ⟨a, ha, by linarith, ?_⟩
  intro ε hε
  let η := min η₂ (min (η₁ / 2) (ηD / 2))
  have hη : 0 < η := lt_min hη₂ (lt_min (by positivity) (by positivity))
  have hη₂' : η ≤ η₂ := min_le_left _ _
  have hηs : η ≤ min (η₁ / 2) (ηD / 2) := min_le_right _ _
  have hη₁' : η + τ ≤ η₁ := by linarith [hηs.trans (min_le_left _ _), hτη.trans (min_le_left _ _)]
  have hηD' : η + τ ≤ ηD := by linarith [hηs.trans (min_le_right _ _), hτη.trans (min_le_right _ _)]
  let d := min 1 (min dD (min d₁ d₂))
  let A := min AD (min A₁ A₂)
  have hA : 0 < A := lt_min hAD (lt_min hA₁ hA₂)
  refine ⟨η, hη, d, lt_min zero_lt_one (lt_min hdD (lt_min hd₁ hd₂)), A, hA, ?_⟩
  intro δ hδ hδd m hm S Y hn hb hx hk hk_large hf hy
  have hδ₁ : δ ≤ 1 := hδd.trans (min_le_left _ _)
  have hδD : δ ≤ dD := (hδd.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hδ12 : δ ≤ min d₁ d₂ := (hδd.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hmpos : 0 < m := by linarith
  have hNS : (0 : ℝ) < S.card := by exact_mod_cast hn.card_pos
  have hpow : ∀ {x y : ℝ}, x ≤ y → δ ^ y ≤ δ ^ x :=
    fun h => Real.rpow_le_rpow_of_exponent_ge hδ hδ₁ h
  suffices result : gainBound σ (A * δ ^ (w - a + ε)) δ m S Y by
    unfold gainBound at result
    rwa [mass_eq hδ hmpos hNS, ← mul_assoc, ← mul_div_assoc] at result
  by_cases hcase : strengthenedFamily δ τ ζ S
  · obtain ⟨F, hFS, hsize, hcF⟩ := hcase
    have hNF : (0 : ℝ) < F.card := lt_of_lt_of_le (by positivity) hsize
    have hnF : F.Nonempty := Finset.card_pos.mp (by exact_mod_cast hNF)
    have hbF : bounded F := fun p hp => hb p (hFS hp)
    have hxF : distinctTubes δ F := fun p hp q hq => hx p (hFS hp) q (hFS hq)
    have hkF : katzTao δ m F := fun K hK G hG => hk K hK G (hG.trans hFS)
    by_cases hsmall : katzTao δ (δ ^ (-ηD)) F
    · have hg := estD δ hδ hδD F Y hnF hbF hxF hsmall
        (slab_restrict hδ hδ₁ hηD' hFS hsize hf)
        (shading_restrict hδ hδ₁ (by linarith) hFS hy)
      have hg' : gainBound σ (AD * δ ^ (ω + e)) δ 1 F Y := by
        unfold gainBound
        rw [mass_one hδ hNF, ← mul_assoc]
        exact hg
      have hS := gain_subset hs.le hs' hδ hδ₁ zero_le_one hτ.le (by positivity) hFS hsize hg'
      unfold gainBound at hS ⊢
      refine (ENNReal.ofReal_le_ofReal ?_).trans hS
      rw [mul_assoc AD, ← Real.rpow_add hδ]
      have hA' : A ≤ AD := min_le_left _ _
      have hp := hpow (show ω + e + τ ≤ w - a + ε by dsimp [e]; linarith)
      have hmass := mass_le_one hs' hδ.le hm hNS.le
      exact mul_le_mul (mul_le_mul hA' hp (by positivity) hAD.le) hmass
        (mass_nonneg hδ.le hmpos.le hNS.le) (by positivity)
    · obtain ⟨mF, hmF, hmFm, hkF', hopt⟩ := choose_katzTao hm hkF
      have hg := est₁ δ hδ (hδ12.trans (min_le_left _ _)) mF hmF F Y hnF hbF hxF hkF' hopt hsmall
        (slab_restrict hδ hδ₁ hη₁' hFS hsize hf)
        (shading_restrict hδ hδ₁ (by linarith) hFS hy) hcF
      have hgM := gain_weaken_katzTao hs' hδ.le (by linarith) hmFm (by positivity) hg
      have hS := gain_subset hs.le hs' hδ hδ₁ hmpos.le hτ.le (by positivity) hFS hsize hgM
      apply bound_mono hδ.le hmpos.le _ hS
      rw [mul_assoc A₁, ← Real.rpow_add hδ]
      have hA' : A ≤ A₁ := (min_le_right _ _).trans (min_le_left _ _)
      have hp := hpow (show w - a₁ + τ ≤ w - a + ε by linarith)
      gcongr
  · obtain ⟨mS, hmS, hmSm, hkS, hopt⟩ := choose_katzTao hm hk
    have hg := est₂ δ hδ (hδ12.trans (min_le_right _ _)) mS hmS S Y hn hb hx hkS hopt hk_large
      (slab_restrict hδ hδ₁ (show η + 0 ≤ η₂ by simpa only [add_zero] using hη₂') Subset.rfl
        (by simp) hf)
      (shading_restrict hδ hδ₁ hη₂' Subset.rfl hy) hcase
    have hgM := gain_weaken_katzTao hs' hδ.le (by linarith) hmSm (by positivity) hg
    apply bound_mono hδ.le hmpos.le _ hgM
    have hA' : A ≤ A₂ := (min_le_right _ _).trans (min_le_right _ _)
    have hp := hpow (show w - a₂ ≤ w - a + ε by linarith)
    gcongr

end OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1
