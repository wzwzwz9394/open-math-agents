import OMAReductions.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1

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

private def transport (δ r q w : ℝ) (S T : Finset Param) : Prop :=
  ∀ K : Set (Space 3), Convex ℝ K → ∀ F ⊆ T, (∀ p ∈ F, tube r p ⊆ K) →
    ∃ (K' : Set (Space 3)) (G : Finset Param),
      Convex ℝ K' ∧ K' ⊆ closedBall (0 : Space 3) 4 ∧ G ⊆ S ∧
      (q * (F.card : ℝ) ≤ (G.card : ℝ)) ∧ (∀ p ∈ G, tube δ p ⊆ K') ∧
      volume K' ≤ ENNReal.ofReal w * volume K

private theorem real_count {m δ b : ℝ} (hm : 0 ≤ m) (hb : 0 ≤ b)
    {S G : Finset Param} {K : Set (Space 3)} (hKT : katzTao δ m S)
    (hK : Convex ℝ K) (hG : G ⊆ S) (ht : ∀ p ∈ G, tube δ p ⊆ K)
    (hv : volume K ≤ ENNReal.ofReal b) :
    (G.card : ℝ) ≤ (m / δ ^ 2) * b := by
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [ENNReal.ofReal_natCast, ENNReal.ofReal_mul (by positivity : 0 ≤ m / δ ^ 2)]
  exact (hKT K hK G hG ht).trans (mul_le_mul_right hv _)

private theorem load_bound {u δ r c q w n N l m X M : ℝ}
    (hu : 0 < u) (hδ : 0 < δ) (hr : 0 < r) (hc : 0 < c) (hq : 0 < q)
    (hw : 0 < w) (hn : 0 ≤ n) (hN : 0 ≤ N) (hl : 0 < l) (hm : 0 < m)
    (hX : X = w * r ^ 2 / δ ^ 2) (hM : M = m * X / (q * u))
    (hcount : u * (c * q * N) ≤ n)
    (hslab : u ^ 2 ≤ w * (c * l) ^ 2) (hpack : u * q ≤ X ^ 2) :
    u * (M ^ (-(3 / 2 : ℝ)) * (r * N)) ≤ m ^ (-(3 / 2 : ℝ)) * l * (δ * n) := by
  have hXp : 0 < X := by rw [hX]; positivity
  have hMp : 0 < M := by rw [hM]; positivity
  have hbridge : u ^ 5 * N ^ 2 * q ^ 3 ≤ l ^ 2 * n ^ 2 * X ^ 2 * w := by
    have hcount' := pow_le_pow_left₀ (by positivity : 0 ≤ u * (c * q * N)) hcount 2
    have h := mul_le_mul (mul_le_mul hcount' hslab (by positivity) (by positivity))
      hpack (by positivity) (by positivity : 0 ≤ n ^ 2 * (w * (c * l) ^ 2))
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hc)).mp
    convert h using 1 <;> ring
  have hcross : (u * (r * N)) ^ 2 * m ^ 3 ≤ (l * (δ * n)) ^ 2 * M ^ 3 := by
    rw [hM]
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity : 0 < (q * u) ^ 3)]
    have hx : X * δ ^ 2 = w * r ^ 2 := by
      rw [hX]
      field_simp
    calc
      _ = (u ^ 5 * N ^ 2 * q ^ 3) * (r ^ 2 * m ^ 3) := by ring
      _ ≤ (l ^ 2 * n ^ 2 * X ^ 2 * w) * (r ^ 2 * m ^ 3) :=
        mul_le_mul_of_nonneg_right hbridge (by positivity)
      _ = (l * (δ * n)) ^ 2 * (m * X) ^ 3 := by
        calc
          _ = (l ^ 2 * n ^ 2 * X ^ 2 * m ^ 3) * (w * r ^ 2) := by ring
          _ = _ := by rw [← hx]; ring
  have hpower (x : ℝ) (hx : 0 < x) :
      (x ^ (-(3 / 2 : ℝ))) ^ 2 = (x ^ 3)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
    rw [show -(3 / 2 : ℝ) * (2 : ℕ) = -((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg hx.le, Real.rpow_natCast]
  have hsquare (b x : ℝ) (hx : 0 < x) :
      (b * x ^ (-(3 / 2 : ℝ))) ^ 2 = b ^ 2 * (x ^ 3)⁻¹ := by
    rw [mul_pow, hpower x hx]
  apply le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
  rw [show u * (M ^ (-(3 / 2 : ℝ)) * (r * N)) =
      (u * (r * N)) * M ^ (-(3 / 2 : ℝ)) by ring,
    show m ^ (-(3 / 2 : ℝ)) * l * (δ * n) =
      (l * (δ * n)) * m ^ (-(3 / 2 : ℝ)) by ring,
    hsquare _ M hMp, hsquare _ m hm]
  rw [← div_eq_mul_inv, ← div_eq_mul_inv]
  exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr hcross

/-- Extract a balanced chart and keep the volume and count information needed
to transfer the estimates. Here c is the number of charts, w is the volume
factor for one chart, and q is the number of assigned fine tubes per coarse tube. -/
def H1 : Prop :=
  ∀ a : ℝ, 0 < a →
    ∃ η : ℝ, 0 < η ∧ ∃ d : ℝ, 0 < d ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ d → δ ≤ 1 / 2 → ∀ m l : ℝ, 1 ≤ m → 1 ≤ l →
        ∀ (S : Finset Param) (Y : Param → Set (Space 3)),
          S.Nonempty → bounded S → distinctTubes δ S → katzTao δ m S →
          frostmanSlab δ l S → ¬ frostmanSlab δ (δ ^ (-a)) S → shading δ (δ ^ η) S Y →
          ∃ (r c w q : ℝ) (T : Finset Param) (Z : Param → Set (Space 3)),
            δ ≤ r ∧ r ≤ 1 ∧ 0 < c ∧ 0 < w ∧ 0 < q ∧
            T.Nonempty ∧ bounded T ∧ distinctTubes r T ∧
            frostmanSlab r (δ ^ (-a)) T ∧ shading r (δ ^ a) T Z ∧
            transport δ r q w S T ∧
            δ ^ a * (S.card : ℝ) ≤ c * q * (T.card : ℝ) ∧
            δ ^ a * (c * q * (T.card : ℝ)) ≤ (S.card : ℝ) ∧
            (δ ^ a) ^ 2 ≤ w * (c * l) ^ 2 ∧
            ENNReal.ofReal (c * w) * volume (⋃ p ∈ T, Z p) ≤ volume (⋃ p ∈ S, Y p)

/-- Two-point packing for essentially distinct tubes in a bounded convex set. -/
def H2 : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧
    ∀ (δ : ℝ), 0 < δ → δ ≤ 1 / 2 →
      ∀ (G : Finset Param), distinctTubes δ G →
        ∀ (K : Set (Space 3)), Convex ℝ K → K ⊆ closedBall (0 : Space 3) 4 →
          (∀ p ∈ G, tube δ p ⊆ K) →
          ∀ b : ℝ, 0 ≤ b → volume K ≤ ENNReal.ofReal b →
            (G.card : ℝ) ≤ C * (b / δ ^ 2) ^ 2

/-- A unit tube has a convex envelope of volume at most sixteen times its
squared radius. -/
def H3 : Prop :=
  ∀ (r : ℝ), 0 < r → r ≤ 1 → ∀ p : Param,
    ∃ K : Set (Space 3), Convex ℝ K ∧ tube r p ⊆ K ∧
      volume K ≤ ENNReal.ofReal (16 * r ^ 2)

theorem main : H1 → H2 → H3 → OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1.H1 := by
  intro chart pack envelope κ hκ
  let a := κ / 4
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨C, hC, hpack⟩ := pack
  have hC' : 0 < C := zero_lt_one.trans_le hC
  let B := 256 * C
  have hB : 0 < B := by dsimp [B]; positivity
  have hB16 : 16 ≤ B := by dsimp [B]; linarith
  obtain ⟨η, hη, d, hd, hextract⟩ := chart a ha
  let d' := min d ((B⁻¹) ^ (a⁻¹))
  have hd' : 0 < d' := lt_min hd (Real.rpow_pos_of_pos (inv_pos.mpr hB) _)
  refine ⟨η, hη, d', hd', ?_⟩
  intro δ hδ hδd hhalf m l hm hl S Y hS hb hx hk hf hbad hy
  have hδ₁ : δ ≤ 1 := hhalf.trans (by norm_num)
  have hm' : 0 < m := zero_lt_one.trans_le hm
  have hl' : 0 < l := zero_lt_one.trans_le hl
  let u := δ ^ a
  have hu : 0 < u := Real.rpow_pos_of_pos hδ _
  have hua : a ≤ κ := by dsimp [a]; linarith
  have huκ : δ ^ κ ≤ u := Real.rpow_le_rpow_of_exponent_ge hδ hδ₁ hua
  have hu₁ : u ≤ 1 := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hδ hδ₁ ha.le
  have huB : u ≤ B⁻¹ := by
    calc
      _ ≤ ((B⁻¹) ^ (a⁻¹)) ^ a :=
        Real.rpow_le_rpow hδ.le (hδd.trans (min_le_right _ _)) ha.le
      _ = B⁻¹ := by
        rw [← Real.rpow_mul (inv_pos.mpr hB).le, inv_mul_cancel₀ ha.ne', Real.rpow_one]
  have hbad' : ¬ frostmanSlab δ (δ ^ (-a)) S := by
    intro hreg
    apply hbad
    intro v b t ht F hF htube
    refine (hreg v b t ht F hF htube).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge hδ hδ₁ (neg_le_neg hua)) (by positivity)
  obtain ⟨r, c, w, q, T, Z, hdr, hr₁, hc, hw, hq, hT, hbT, hxT, hfT, hyT,
    htr, hcount₁, hcount₂, hslab, hV⟩ :=
    hextract δ hδ (hδd.trans (min_le_left _ _)) hhalf m l hm hl S Y hS hb hx hk hf hbad' hy
  have hr : 0 < r := hδ.trans_le hdr
  let X := w * r ^ 2 / δ ^ 2
  have hX : 0 < X := by dsimp [X]; positivity
  let M := m * X / (q * u)
  have hMpos : 0 < M := by dsimp [M]; positivity
  obtain ⟨p, hp⟩ := hT
  obtain ⟨K, hK, hsub, hv⟩ := envelope r hr hr₁ p
  classical
  obtain ⟨K', G, hK', hK'ball, hG, hcard, hGt, hv'⟩ :=
    htr K hK {p} (Finset.singleton_subset_iff.mpr hp) (by simpa using hsub)
  have hvBound : volume K' ≤ ENNReal.ofReal (16 * w * r ^ 2) := by
    refine hv'.trans ((mul_le_mul_right hv _).trans_eq ?_)
    rw [← ENNReal.ofReal_mul hw.le]
    congr 1
    ring
  have hcardq : q ≤ (G.card : ℝ) := by simpa using hcard
  have hqM : q ≤ 16 * (m * X) := by
    refine hcardq.trans ((real_count hm'.le (by positivity) hk hK' hG hGt hvBound).trans_eq ?_)
    unfold X
    ring
  have hqX : q ≤ B * X ^ 2 := by
    have hxG : distinctTubes δ G := fun p hp q hq hne => hx p (hG hp) q (hG hq) hne
    refine hcardq.trans ((hpack δ hδ hhalf G hxG K' hK' hK'ball hGt _ (by positivity) hvBound).trans_eq ?_)
    unfold B X
    ring
  have huB' : u * B ≤ 1 := by
    calc
      _ ≤ B⁻¹ * B := mul_le_mul_of_nonneg_right huB hB.le
      _ = 1 := inv_mul_cancel₀ hB.ne'
  have hM : 1 ≤ M := by
    apply (le_div_iff₀ (mul_pos hq hu)).mpr
    have h16u : 16 * u ≤ 1 := by
      calc
        _ ≤ B * u := mul_le_mul_of_nonneg_right hB16 hu.le
        _ = u * B := mul_comm _ _
        _ ≤ 1 := huB'
    calc
      1 * (q * u) ≤ (16 * (m * X)) * u := by simpa using mul_le_mul_of_nonneg_right hqM hu.le
      _ = (16 * u) * (m * X) := by ring
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right h16u (by positivity : 0 ≤ m * X)
  have hKT : katzTao r M T := by
    intro L hL F hF hFt
    obtain ⟨L', F', hL', _, hF', hcards, hF't, hvol⟩ := htr L hL F hF hFt
    have hcards' := (ENNReal.ofReal_le_ofReal hcards)
    simp only [ENNReal.ofReal_mul hq.le, ENNReal.ofReal_natCast] at hcards'
    have h :=
      (hcards'.trans (hk L' hL' F' hF' hF't)).trans
        (mul_le_mul_right hvol (ENNReal.ofReal (m / δ ^ 2)))
    have hcoef : m / δ ^ 2 * w ≤ q * (M / r ^ 2) := by
      have hfix : u * (q * (M / r ^ 2)) = m / δ ^ 2 * w := by
        dsimp [M, X]
        field_simp
      rw [← hfix]
      simpa using mul_le_mul_of_nonneg_right hu₁ (by positivity : 0 ≤ q * (M / r ^ 2))
    apply (ENNReal.mul_le_mul_iff_right (ne_of_gt (ENNReal.ofReal_pos.mpr hq)) ENNReal.ofReal_ne_top).mp
    refine h.trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity : 0 ≤ m / δ ^ 2),
      ← mul_assoc, ← ENNReal.ofReal_mul hq.le]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hcoef) _
  have hfT' : frostmanSlab r (δ ^ (-κ)) T := by
    intro v b t ht F hF htube
    refine (hfT v b t ht F hF htube).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge hδ hδ₁ (neg_le_neg hua)) (by positivity)
  have hyT' : shading r (δ ^ κ) T Z := by
    intro p hp
    obtain ⟨hmeas, hsub, hvol⟩ := hyT p hp
    exact ⟨hmeas, hsub, (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right huκ (sq_nonneg r))).trans hvol⟩
  refine ⟨r, M, c * w, T, Z, hdr, hr₁, hM, mul_pos hc hw, ⟨p, hp⟩, hbT, hxT,
    hKT, hfT', hyT', ?_, ?_, hV⟩
  · change δ ^ κ * (δ ^ 2 * (S.card : ℝ) / m) ≤
      (c * w) * (r ^ 2 * (T.card : ℝ) / M)
    have hp : δ ^ κ ≤ u * u := by
      change δ ^ κ ≤ δ ^ a * δ ^ a
      rw [← Real.rpow_add hδ]
      exact Real.rpow_le_rpow_of_exponent_ge hδ hδ₁ (by dsimp [a]; linarith)
    calc
      _ ≤ (u * u) * (δ ^ 2 * (S.card : ℝ) / m) := by gcongr
      _ = (δ ^ 2 * u / m) * (u * (S.card : ℝ)) := by ring
      _ ≤ (δ ^ 2 * u / m) * (c * q * (T.card : ℝ)) := by gcongr
      _ = _ := by dsimp [M, X]; field_simp
  · change M ^ (-(3 / 2 : ℝ)) * 1 * (r * (T.card : ℝ)) ≤
      δ ^ (-(2 * κ)) * (m ^ (-(3 / 2 : ℝ)) * l * (δ * (S.card : ℝ)))
    rw [mul_one]
    have hq' : u * q ≤ X ^ 2 := by
      calc
        _ ≤ u * (B * X ^ 2) := by gcongr
        _ = (u * B) * X ^ 2 := by ring
        _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right huB' (sq_nonneg X)
    have hload := load_bound hu hδ hr hc hq hw (by positivity) (by positivity) hl' hm'
      (show X = _ by rfl) (show M = _ by rfl) hcount₂ hslab hq'
    have hp : u⁻¹ ≤ δ ^ (-(2 * κ)) := by
      change (δ ^ a)⁻¹ ≤ δ ^ (-(2 * κ))
      rw [← Real.rpow_neg hδ.le]
      exact Real.rpow_le_rpow_of_exponent_ge hδ hδ₁ (by dsimp [a]; linarith)
    calc
      _ ≤ u⁻¹ * (m ^ (-(3 / 2 : ℝ)) * l * (δ * (S.card : ℝ))) := by
        rw [← div_eq_inv_mul]
        exact (le_div_iff₀ hu).mpr (by simpa only [mul_comm _ u] using hload)
      _ ≤ _ := mul_le_mul_of_nonneg_right hp (by positivity)

end
end OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1
