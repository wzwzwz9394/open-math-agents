import OMAReductions.R_mo_26799_R1

/-!
# Connectedness of the strict-convex cubic root locus

Step `mo-26799.R1.H1`.
Parametrize the three distinct non-collinear roots of a monic cubic polynomial as
`u, u + v, u + v * w` with `u ∈ ℂ`, `v ∈ ℂ \ {0}`, and `w` in the punctured open
upper half-plane `{w : ℂ | 0 < w.im ∧ w ^ 2 - w + 1 ≠ 0}`. The non-collinearity
condition corresponds to `w.im ≠ 0` (and swapping the first two roots puts `w.im > 0`),
while distinct roots of the derivative correspond to `w ^ 2 - w + 1 ≠ 0`.
Vieta's map sends this connected domain continuously onto `Locus 3`.
-/

namespace OMA.P_mo_26799_R1_H1

open OMA.S_mo_26799 Set Polynomial

private def Locus3 : Set (Fin 3 → ℂ) :=
  {a | ∀ k : ℕ, k + 2 ≤ 3 →
    rootsInStrictConvexPosition ((Polynomial.derivative^[k]) (monicPolynomial 3 a)) (3 - k)}

private def coeffs3 (uvw : ℂ × ℂ × ℂ) (i : Fin 3) : ℂ :=
  let u := uvw.1
  let v := uvw.2.1
  let w := uvw.2.2
  let r0 := u
  let r1 := u + v
  let r2 := u + v * w
  if i = 0 then -(r0 * r1 * r2)
  else if i = 1 then r0 * r1 + r1 * r2 + r2 * r0
  else -(r0 + r1 + r2)

private def U : Set ℂ :=
  {w : ℂ | 0 < w.im ∧ w ^ 2 - w + 1 ≠ 0}

private theorem eval_cubic (a : Fin 3 → ℂ) (z : ℂ) :
    (monicPolynomial 3 a).eval z = z ^ 3 + a 0 + a 1 * z + a 2 * z ^ 2 := by
  simp [monicPolynomial, Fin.sum_univ_three]
  ring

private theorem eval_deriv_cubic (a : Fin 3 → ℂ) (z : ℂ) :
    (Polynomial.derivative (monicPolynomial 3 a)).eval z =
      3 * z ^ 2 + 2 * a 2 * z + a 1 := by
  have hpoly : monicPolynomial 3 a =
      X ^ 3 + C (a 0) + C (a 1) * X + C (a 2) * X ^ 2 := by
    simp [monicPolynomial, Fin.sum_univ_three]
    ring
  rw [hpoly]
  simp [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_pow,
    Polynomial.derivative_C, Polynomial.derivative_X]
  ring

private theorem eval_cubic_coeffs3 (u v w z : ℂ) :
    (monicPolynomial 3 (coeffs3 (u, v, w))).eval z =
      (z - u) * (z - (u + v)) * (z - (u + v * w)) := by
  rw [eval_cubic]
  simp [coeffs3]
  ring

private theorem eval_deriv_coeffs3 (u v w z : ℂ) :
    (Polynomial.derivative (monicPolynomial 3 (coeffs3 (u, v, w)))).eval z =
      3 * (z - u) ^ 2 - 2 * v * (1 + w) * (z - u) + v ^ 2 * w := by
  rw [eval_deriv_cubic]
  simp [coeffs3]
  ring

private theorem roots_of_coeffs3 (u v w : ℂ) :
    {z | (monicPolynomial 3 (coeffs3 (u, v, w))).eval z = 0} = {u, u + v, u + v * w} := by
  ext z
  change (monicPolynomial 3 (coeffs3 (u, v, w))).eval z = 0 ↔ z ∈ ({u, u + v, u + v * w} : Set ℂ)
  rw [eval_cubic_coeffs3]
  simp [mul_eq_zero, sub_eq_zero, or_assoc]

private theorem convex_pair {s₁ s₂ : ℂ} (h : s₁ ≠ s₂) :
    ∀ z ∈ ({s₁, s₂} : Set ℂ), z ∉ convexHull ℝ (({s₁, s₂} : Set ℂ) \ {z}) := by
  intro z hz
  rcases mem_insert_iff.mp hz with hzs | hz
  · subst hzs
    rw [show ({z, s₂} : Set ℂ) \ {z} = {s₂} by
      ext x
      simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
      exact ⟨fun ⟨hx, hn⟩ => hx.resolve_left hn, fun hx => ⟨Or.inr hx, hx ▸ h.symm⟩⟩,
      convexHull_singleton]
    exact fun hmem => h (mem_singleton_iff.mp hmem)
  · have hzs : z = s₂ := mem_singleton_iff.mp hz
    subst hzs
    rw [show ({s₁, z} : Set ℂ) \ {z} = {s₁} by
      ext x
      simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
      exact ⟨fun ⟨hx, hn⟩ => hx.resolve_right hn, fun hx => ⟨Or.inl hx, hx ▸ h⟩⟩,
      convexHull_singleton]
    exact fun hmem => h (mem_singleton_iff.mp hmem).symm

private theorem distinct_of_im_pos {u v w : ℂ} (hv : v ≠ 0) (hw : 0 < w.im) :
    u ≠ u + v ∧ u ≠ u + v * w ∧ u + v ≠ u + v * w := by
  have hw0 : w ≠ 0 := by
    intro h
    rw [h] at hw
    simp at hw
  have hw1 : w ≠ 1 := by
    intro h
    rw [h] at hw
    simp at hw
  refine ⟨?_, ?_, ?_⟩
  · intro h; exact hv (by linear_combination -h)
  · intro h
    have hvw : v * w = 0 := by linear_combination -h
    exact (mul_eq_zero.mp hvw).elim hv hw0
  · intro h
    have hvw : v * (w - 1) = 0 := by linear_combination -h
    exact (mul_eq_zero.mp hvw).elim hv (sub_ne_zero.mpr hw1)

private theorem sdiff_triple_left {a b c : ℂ} (hab : a ≠ b) (hac : a ≠ c) :
    ({a, b, c} : Set ℂ) \ {a} = {b, c} := by
  ext x
  simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨rfl | rfl | rfl, hn⟩
    · exact (hn rfl).elim
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨Or.inr (Or.inl rfl), hab.symm⟩
    · exact ⟨Or.inr (Or.inr rfl), hac.symm⟩

private theorem sdiff_triple_mid {a b c : ℂ} (hab : a ≠ b) (hbc : b ≠ c) :
    ({a, b, c} : Set ℂ) \ {b} = {a, c} := by
  ext x
  simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨rfl | rfl | rfl, hn⟩
    · exact Or.inl rfl
    · exact (hn rfl).elim
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨Or.inl rfl, hab⟩
    · exact ⟨Or.inr (Or.inr rfl), hbc.symm⟩

private theorem sdiff_triple_right {a b c : ℂ} (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Set ℂ) \ {c} = {a, b} := by
  ext x
  simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨rfl | rfl | rfl, hn⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact (hn rfl).elim
  · rintro (rfl | rfl)
    · exact ⟨Or.inl rfl, hac⟩
    · exact ⟨Or.inr (Or.inl rfl), hbc⟩

private theorem convex_triple {u v w : ℂ} (hv : v ≠ 0) (hw : 0 < w.im) :
    ∀ z ∈ ({u, u + v, u + v * w} : Set ℂ),
      z ∉ convexHull ℝ (({u, u + v, u + v * w} : Set ℂ) \ {z}) := by
  obtain ⟨h01, h02, h12⟩ := distinct_of_im_pos (u := u) hv hw
  intro z hz
  rcases hz with hzu | hzv | hz
  · rw [hzu, sdiff_triple_left h01 h02, convexHull_pair]
    rintro ⟨t, s, _, _, hts, heq⟩
    simp only [Complex.real_smul] at heq
    have htsC : (t : ℂ) + (s : ℂ) = 1 := by exact_mod_cast hts
    have hprod : v * ((t : ℂ) + (s : ℂ) * w) = 0 := by
      linear_combination heq - u * htsC
    have hzero : (t : ℂ) + (s : ℂ) * w = 0 := (mul_eq_zero.mp hprod).resolve_left hv
    have him := congrArg Complex.im hzero
    simp at him
    have hs0 : s = 0 := him.resolve_right hw.ne'
    have ht1 : t = 1 := by linarith
    rw [hs0, ht1] at hzero
    simp at hzero
  · rw [hzv, sdiff_triple_mid h01 h12, convexHull_pair]
    rintro ⟨t, s, _, _, hts, heq⟩
    simp only [Complex.real_smul] at heq
    have htsC : (t : ℂ) + (s : ℂ) = 1 := by exact_mod_cast hts
    have hprod : v * ((s : ℂ) * w - 1) = 0 := by
      linear_combination heq - u * htsC
    have hzero : (s : ℂ) * w - 1 = 0 := (mul_eq_zero.mp hprod).resolve_left hv
    have him := congrArg Complex.im hzero
    simp at him
    have hs0 : s = 0 := him.resolve_right hw.ne'
    rw [hs0] at hzero
    simp at hzero
  · have hzeq : z = u + v * w := mem_singleton_iff.mp hz
    rw [hzeq, sdiff_triple_right h02 h12, convexHull_pair]
    rintro ⟨t, s, _, _, hts, heq⟩
    simp only [Complex.real_smul] at heq
    have htsC : (t : ℂ) + (s : ℂ) = 1 := by exact_mod_cast hts
    have hprod : v * ((s : ℂ) - w) = 0 := by
      linear_combination heq - u * htsC
    have hzero : (s : ℂ) - w = 0 := (mul_eq_zero.mp hprod).resolve_left hv
    have him := congrArg Complex.im hzero
    simp at him
    linarith

private theorem roots_deriv_coeffs3 {u v w : ℂ} (hv : v ≠ 0) (hw : w ^ 2 - w + 1 ≠ 0) :
    rootsInStrictConvexPosition
      (Polynomial.derivative (monicPolynomial 3 (coeffs3 (u, v, w)))) 2 := by
  obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq (w ^ 2 - w + 1) (by decide : 0 < 2)
  have hδ0 : δ ≠ 0 := by
    intro h
    rw [h] at hδ
    norm_num at hδ
    exact hw hδ.symm
  let s₁ : ℂ := u + v * (1 + w + δ) / 3
  let s₂ : ℂ := u + v * (1 + w - δ) / 3
  have hsne : s₁ ≠ s₂ := by
    intro h
    have hvd : v * δ = 0 := by
      dsimp [s₁, s₂] at h
      linear_combination (3 / 2 : ℂ) * h
    exact (mul_eq_zero.mp hvd).elim hv hδ0
  have hroots :
      {z | (Polynomial.derivative (monicPolynomial 3 (coeffs3 (u, v, w)))).eval z = 0} =
        {s₁, s₂} := by
    ext z
    change (Polynomial.derivative (monicPolynomial 3 (coeffs3 (u, v, w)))).eval z = 0 ↔
      z ∈ ({s₁, s₂} : Set ℂ)
    rw [eval_deriv_coeffs3]
    have hfac :
        3 * (z - u) ^ 2 - 2 * v * (1 + w) * (z - u) + v ^ 2 * w =
          3 * (z - s₁) * (z - s₂) := by
      dsimp [s₁, s₂]
      linear_combination (1 / 3 : ℂ) * v ^ 2 * hδ
    rw [hfac]
    have h3 : (3 : ℂ) ≠ 0 := by norm_num
    simp [mul_eq_zero, h3, sub_eq_zero]
  unfold rootsInStrictConvexPosition
  rw [hroots]
  exact ⟨ncard_pair hsne, convex_pair hsne⟩

private theorem mem_cubic (a : Fin 3 → ℂ) :
    a ∈ Locus3 ↔
      rootsInStrictConvexPosition (monicPolynomial 3 a) 3 ∧
      rootsInStrictConvexPosition (Polynomial.derivative (monicPolynomial 3 a)) 2 := by
  constructor
  · intro h
    exact ⟨by simpa using h 0 (by decide), by simpa using h 1 (by decide)⟩
  · rintro ⟨h0, h1⟩ k hk
    have hk' : k = 0 ∨ k = 1 := by omega
    rcases hk' with rfl | rfl
    · simpa using h0
    · simpa using h1

private theorem eq_coeffs3_of_roots {a : Fin 3 → ℂ} {z₀ z₁ z₂ : ℂ}
    (h01 : z₀ ≠ z₁) (h02 : z₀ ≠ z₂) (h12 : z₁ ≠ z₂)
    (he0 : (monicPolynomial 3 a).eval z₀ = 0)
    (he1 : (monicPolynomial 3 a).eval z₁ = 0)
    (he2 : (monicPolynomial 3 a).eval z₂ = 0) :
    a = coeffs3 (z₀, z₁ - z₀, (z₂ - z₀) / (z₁ - z₀)) := by
  rw [eval_cubic] at he0 he1 he2
  let c₂ : ℂ := a 2 + (z₀ + z₁ + z₂)
  let c₁ : ℂ := a 1 - (z₀ * z₁ + z₁ * z₂ + z₂ * z₀)
  let c₀ : ℂ := a 0 + z₀ * z₁ * z₂
  have hq0 : c₂ * z₀ ^ 2 + c₁ * z₀ + c₀ = 0 := by
    dsimp [c₂, c₁, c₀]; linear_combination he0
  have hq1 : c₂ * z₁ ^ 2 + c₁ * z₁ + c₀ = 0 := by
    dsimp [c₂, c₁, c₀]; linear_combination he1
  have hq2 : c₂ * z₂ ^ 2 + c₁ * z₂ + c₀ = 0 := by
    dsimp [c₂, c₁, c₀]; linear_combination he2
  have hd10 : (z₁ - z₀) * (c₂ * (z₁ + z₀) + c₁) = 0 := by linear_combination hq1 - hq0
  have hl10 : c₂ * (z₁ + z₀) + c₁ = 0 :=
    (mul_eq_zero.mp hd10).resolve_left (sub_ne_zero.mpr h01.symm)
  have hd20 : (z₂ - z₀) * (c₂ * (z₂ + z₀) + c₁) = 0 := by linear_combination hq2 - hq0
  have hl20 : c₂ * (z₂ + z₀) + c₁ = 0 :=
    (mul_eq_zero.mp hd20).resolve_left (sub_ne_zero.mpr h02.symm)
  have hd21 : (z₂ - z₁) * c₂ = 0 := by linear_combination hl20 - hl10
  have hc2 : c₂ = 0 := (mul_eq_zero.mp hd21).resolve_left (sub_ne_zero.mpr h12.symm)
  have hc1 : c₁ = 0 := by linear_combination hl10 - (z₁ + z₀) * hc2
  have hc0 : c₀ = 0 := by linear_combination hq0 - z₀ ^ 2 * hc2 - z₀ * hc1
  have hv : z₁ - z₀ ≠ 0 := sub_ne_zero.mpr h01.symm
  have hr2 : z₀ + (z₁ - z₀) * ((z₂ - z₀) / (z₁ - z₀)) = z₂ := by
    rw [mul_div_cancel₀ _ hv]; ring
  have ha2 : a 2 = -(z₀ + z₁ + z₂) := by dsimp [c₂] at hc2; linear_combination hc2
  have ha1 : a 1 = z₀ * z₁ + z₁ * z₂ + z₂ * z₀ := by dsimp [c₁] at hc1; linear_combination hc1
  have ha0 : a 0 = -(z₀ * z₁ * z₂) := by dsimp [c₀] at hc0; linear_combination hc0
  funext i
  fin_cases i
  · simp [coeffs3, hr2, ha0]
  · simp [coeffs3, hr2, ha1]
  · simp [coeffs3, hr2, ha2]

private theorem im_ne_zero_of_convex {z₀ z₁ z₂ : ℂ}
    (h01 : z₀ ≠ z₁) (h02 : z₀ ≠ z₂) (h12 : z₁ ≠ z₂)
    (hconv : ∀ z ∈ ({z₀, z₁, z₂} : Set ℂ), z ∉ convexHull ℝ (({z₀, z₁, z₂} : Set ℂ) \ {z})) :
    ((z₂ - z₀) / (z₁ - z₀)).im ≠ 0 := by
  intro him
  set w : ℂ := (z₂ - z₀) / (z₁ - z₀)
  set t : ℝ := w.re
  have hw : w = (t : ℂ) := Complex.ext rfl (by simpa using him)
  have hv : z₁ - z₀ ≠ 0 := sub_ne_zero.mpr h01.symm
  have hrel : z₂ - z₀ = (t : ℂ) * (z₁ - z₀) := by
    have h := mul_div_cancel₀ (z₂ - z₀) hv
    rw [← hw]
    exact (mul_comm _ _).trans h |>.symm
  have ht0 : t ≠ 0 := by
    intro h
    rw [h] at hrel
    simp at hrel
    exact h02 (by linear_combination -hrel)
  have ht1 : t ≠ 1 := by
    intro h
    rw [h] at hrel
    simp at hrel
    exact h12 (by linear_combination -hrel)
  by_cases hlt0 : t < 0
  · apply hconv z₀ (mem_insert _ _)
    rw [sdiff_triple_left h01 h02, convexHull_pair]
    refine ⟨-t / (1 - t), 1 / (1 - t), ?_, ?_, ?_, ?_⟩
    · exact div_nonneg (by linarith) (by linarith)
    · exact div_nonneg (by norm_num) (by linarith)
    · field_simp [show (1 - t : ℝ) ≠ 0 by linarith]; ring
    · simp only [Complex.real_smul]
      have hden : (1 - (t : ℂ)) ≠ 0 := by
        intro h
        have hre := congrArg Complex.re h
        simp at hre
        linarith
      push_cast
      field_simp [hden]
      linear_combination hrel
  · by_cases hlt1 : t < 1
    · apply hconv z₂ (mem_insert_of_mem _ (mem_insert_of_mem _ rfl))
      rw [sdiff_triple_right h02 h12, convexHull_pair]
      refine ⟨1 - t, t, by linarith, by linarith, by ring, ?_⟩
      simp only [Complex.real_smul]
      push_cast
      linear_combination -hrel
    · have hgt1 : 1 < t := lt_of_le_of_ne (not_lt.mp hlt1) ht1.symm
      apply hconv z₁ (mem_insert_of_mem _ (mem_insert _ _))
      rw [sdiff_triple_mid h01 h12, convexHull_pair]
      refine ⟨1 - 1 / t, 1 / t, ?_, ?_, by ring, ?_⟩
      · have h1t : 1 / t ≤ 1 := (div_le_one (by linarith)).mpr hgt1.le
        linarith
      · positivity
      · simp only [Complex.real_smul]
        have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht0
        push_cast
        field_simp [htC]
        linear_combination hrel

private theorem quad_ne_zero_of_deriv {u v w : ℂ}
    (hderiv : rootsInStrictConvexPosition
      (Polynomial.derivative (monicPolynomial 3 (coeffs3 (u, v, w)))) 2) :
    w ^ 2 - w + 1 ≠ 0 := by
  intro hw
  let s : ℂ := u + v * (1 + w) / 3
  have hroots :
      {z | (Polynomial.derivative (monicPolynomial 3 (coeffs3 (u, v, w)))).eval z = 0} = {s} := by
    ext z
    change (Polynomial.derivative (monicPolynomial 3 (coeffs3 (u, v, w)))).eval z = 0 ↔
      z ∈ ({s} : Set ℂ)
    rw [eval_deriv_coeffs3]
    have hfac :
        3 * (z - u) ^ 2 - 2 * v * (1 + w) * (z - u) + v ^ 2 * w =
          3 * (z - s) ^ 2 := by
      dsimp [s]
      linear_combination -(1 / 3 : ℂ) * v ^ 2 * hw
    rw [hfac]
    have h3 : (3 : ℂ) ≠ 0 := by norm_num
    simp [mul_eq_zero, h3, pow_eq_zero_iff, sub_eq_zero]
  have hc := hderiv.1
  rw [hroots, ncard_singleton] at hc
  omega

private theorem cubic_image :
    coeffs3 '' ((univ : Set ℂ) ×ˢ ({0}ᶜ : Set ℂ) ×ˢ U) = Locus3 := by
  ext a
  constructor
  · rintro ⟨⟨u, v, w⟩, ⟨_, hv, hw⟩, rfl⟩
    have hv' : v ≠ 0 := by simpa using hv
    obtain ⟨h01, h02, h12⟩ := distinct_of_im_pos (u := u) hv' hw.1
    apply (mem_cubic _).mpr
    refine ⟨?_, roots_deriv_coeffs3 hv' hw.2⟩
    unfold rootsInStrictConvexPosition
    rw [roots_of_coeffs3]
    have hcard : ({u, u + v, u + v * w} : Set ℂ).ncard = 3 := by
      rw [ncard_insert_of_notMem (by
        simp only [mem_insert_iff, mem_singleton_iff, not_or]
        exact ⟨h01, h02⟩), ncard_pair h12]
    exact ⟨hcard, convex_triple hv' hw.1⟩
  · intro ha
    obtain ⟨h0, h1⟩ := (mem_cubic a).mp ha
    set roots : Set ℂ := {z | (monicPolynomial 3 a).eval z = 0}
    have hfin : roots.Finite := finite_of_ncard_ne_zero (by rw [h0.1]; decide)
    have hfcard : hfin.toFinset.card = 3 := by
      rw [← ncard_eq_toFinset_card roots hfin]
      exact h0.1
    obtain ⟨z₀, z₁, z₂, h01, h02, h12, hfinset⟩ := Finset.card_eq_three.mp hfcard
    have hroots : roots = {z₀, z₁, z₂} := by
      ext z
      rw [← hfin.mem_toFinset, hfinset]
      simp
    have he0 : (monicPolynomial 3 a).eval z₀ = 0 := by
      change z₀ ∈ roots; rw [hroots]; exact mem_insert _ _
    have he1 : (monicPolynomial 3 a).eval z₁ = 0 := by
      change z₁ ∈ roots; rw [hroots]; exact mem_insert_of_mem _ (mem_insert _ _)
    have he2 : (monicPolynomial 3 a).eval z₂ = 0 := by
      change z₂ ∈ roots; rw [hroots]; exact mem_insert_of_mem _ (mem_insert_of_mem _ rfl)
    have hconv : ∀ z ∈ ({z₀, z₁, z₂} : Set ℂ),
        z ∉ convexHull ℝ (({z₀, z₁, z₂} : Set ℂ) \ {z}) := by
      have h02' : ∀ z ∈ roots, z ∉ convexHull ℝ (roots \ {z}) := h0.2
      rwa [hroots] at h02'
    have him := im_ne_zero_of_convex h01 h02 h12 hconv
    rcases lt_or_gt_of_ne him with hneg | hpos
    · have ha' : a = coeffs3 (z₁, z₀ - z₁, (z₂ - z₁) / (z₀ - z₁)) :=
        eq_coeffs3_of_roots h01.symm h12 h02 he1 he0 he2
      have hvw : (z₂ - z₁) / (z₀ - z₁) = 1 - (z₂ - z₀) / (z₁ - z₀) := by
        have hv1 : z₁ - z₀ ≠ 0 := sub_ne_zero.mpr h01.symm
        have hv2 : z₀ - z₁ ≠ 0 := sub_ne_zero.mpr h01
        field_simp [hv1, hv2]
        ring
      have hpos' : 0 < ((z₂ - z₁) / (z₀ - z₁)).im := by
        rw [hvw]
        simp
        linarith
      have hq : ((z₂ - z₁) / (z₀ - z₁)) ^ 2 - (z₂ - z₁) / (z₀ - z₁) + 1 ≠ 0 :=
        quad_ne_zero_of_deriv (ha' ▸ h1)
      exact ⟨(z₁, z₀ - z₁, (z₂ - z₁) / (z₀ - z₁)),
        ⟨mem_univ _, by simpa using sub_ne_zero.mpr h01, hpos', hq⟩, ha'.symm⟩
    · have ha' : a = coeffs3 (z₀, z₁ - z₀, (z₂ - z₀) / (z₁ - z₀)) :=
        eq_coeffs3_of_roots h01 h02 h12 he0 he1 he2
      have hq : ((z₂ - z₀) / (z₁ - z₀)) ^ 2 - (z₂ - z₀) / (z₁ - z₀) + 1 ≠ 0 :=
        quad_ne_zero_of_deriv (ha' ▸ h1)
      exact ⟨(z₀, z₁ - z₀, (z₂ - z₀) / (z₁ - z₀)),
        ⟨mem_univ _, by simpa using sub_ne_zero.mpr h01.symm, hpos, hq⟩, ha'.symm⟩

private theorem quad_eq_zero_iff_in_uhp {w : ℂ} (hw : 0 < w.im) :
    w ^ 2 - w + 1 = 0 ↔ w.re = 1 / 2 ∧ w.im = Real.sqrt 3 / 2 := by
  constructor
  · intro h
    have him := congrArg Complex.im h
    simp [sq] at him
    have hre_eq : w.re = 1 / 2 := by nlinarith
    have hre := congrArg Complex.re h
    simp [sq, hre_eq] at hre
    have him_sq : w.im ^ 2 = 3 / 4 := by linarith
    have hsqrt_sq : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hsqrt_pos : 0 ≤ Real.sqrt 3 / 2 := by positivity
    refine ⟨hre_eq, ?_⟩
    nlinarith
  · rintro ⟨hre, him⟩
    apply Complex.ext
    · simp [sq, hre, him]
      have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      linarith
    · simp [sq, hre, him]
      ring

private theorem combo_gt {c x y a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : c < x) (hy : c < y) : c < a * x + b * y := by
  rcases eq_or_lt_of_le ha with rfl | ha'
  · have hb1 : b = 1 := by linarith
    rw [hb1]; linarith
  · have h1 : a * c < a * x := mul_lt_mul_of_pos_left hx ha'
    have h2 : b * c ≤ b * y := mul_le_mul_of_nonneg_left hy.le hb
    have h3 : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
    linarith

private theorem combo_lt {c x y a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : x < c) (hy : y < c) : a * x + b * y < c := by
  rcases eq_or_lt_of_le ha with rfl | ha'
  · have hb1 : b = 1 := by linarith
    rw [hb1]; linarith
  · have h1 : a * x < a * c := mul_lt_mul_of_pos_left hx ha'
    have h2 : b * y ≤ b * c := mul_le_mul_of_nonneg_left hy.le hb
    have h3 : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
    linarith

private theorem U_connected : IsConnected U := by
  let A₁ : Set ℂ := {w : ℂ | 0 < w.im ∧ w.re < 1 / 2}
  let A₂ : Set ℂ := {w : ℂ | Real.sqrt 3 / 2 < w.im}
  let A₃ : Set ℂ := {w : ℂ | 0 < w.im ∧ 1 / 2 < w.re}
  let A₄ : Set ℂ := {w : ℂ | 0 < w.im ∧ w.im < Real.sqrt 3 / 2}
  have hsqrt_pos : 0 < Real.sqrt 3 / 2 := by positivity
  have hsqrt_gt_half : (1 / 2 : ℝ) < Real.sqrt 3 / 2 := by
    have h : (1 : ℝ) < Real.sqrt 3 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    linarith
  have hsqrt_lt_one : Real.sqrt 3 / 2 < 1 := by
    have h : Real.sqrt 3 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith
  have hU_eq : U = ((A₁ ∪ A₂) ∪ A₃) ∪ A₄ := by
    ext w
    simp only [U, A₁, A₂, A₃, A₄, mem_union]
    change (0 < w.im ∧ w ^ 2 - w + 1 ≠ 0) ↔
      (((0 < w.im ∧ w.re < 1 / 2) ∨ Real.sqrt 3 / 2 < w.im) ∨ (0 < w.im ∧ 1 / 2 < w.re)) ∨
        (0 < w.im ∧ w.im < Real.sqrt 3 / 2)
    constructor
    · rintro ⟨hw, hq⟩
      by_cases hre : w.re < 1 / 2
      · exact Or.inl (Or.inl (Or.inl ⟨hw, hre⟩))
      · by_cases hre2 : 1 / 2 < w.re
        · exact Or.inl (Or.inr ⟨hw, hre2⟩)
        · have hreq : w.re = 1 / 2 := by linarith
          have himne : w.im ≠ Real.sqrt 3 / 2 := fun him =>
            hq ((quad_eq_zero_iff_in_uhp hw).mpr ⟨hreq, him⟩)
          rcases lt_or_gt_of_ne himne with hlt | hgt
          · exact Or.inr ⟨hw, hlt⟩
          · exact Or.inl (Or.inl (Or.inr hgt))
    · rintro (((⟨hw, hre⟩ | hgt) | ⟨hw, hre⟩) | ⟨hw, hlt⟩)
      · exact ⟨hw, fun hq => by linarith [((quad_eq_zero_iff_in_uhp hw).mp hq).1]⟩
      · have hw : 0 < w.im := hsqrt_pos.trans hgt
        exact ⟨hw, fun hq => by linarith [((quad_eq_zero_iff_in_uhp hw).mp hq).2]⟩
      · exact ⟨hw, fun hq => by linarith [((quad_eq_zero_iff_in_uhp hw).mp hq).1]⟩
      · exact ⟨hw, fun hq => by linarith [((quad_eq_zero_iff_in_uhp hw).mp hq).2]⟩
  have hp01_A1 : (⟨0, 1⟩ : ℂ) ∈ A₁ := ⟨by norm_num, by norm_num⟩
  have hp01_A2 : (⟨0, 1⟩ : ℂ) ∈ A₂ := hsqrt_lt_one
  have hp11_A2 : (⟨1, 1⟩ : ℂ) ∈ A₂ := hsqrt_lt_one
  have hp11_A3 : (⟨1, 1⟩ : ℂ) ∈ A₃ := ⟨by norm_num, by norm_num⟩
  have hp0h_A1 : (⟨0, 1 / 2⟩ : ℂ) ∈ A₁ := ⟨by norm_num, by norm_num⟩
  have hp0h_A4 : (⟨0, 1 / 2⟩ : ℂ) ∈ A₄ := ⟨by norm_num, hsqrt_gt_half⟩
  have hC1 : IsConnected A₁ := by
    refine Convex.isConnected ?_ ⟨⟨0, 1⟩, hp01_A1⟩
    intro x hx y hy a b ha hb hab
    change 0 < (a • x + b • y).im ∧ (a • x + b • y).re < 1 / 2
    simp only [Complex.add_im, Complex.add_re, Complex.real_smul,
      Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, sub_zero]
    exact ⟨combo_gt ha hb hab hx.1 hy.1, combo_lt ha hb hab hx.2 hy.2⟩
  have hC2 : IsConnected A₂ := by
    refine Convex.isConnected ?_ ⟨⟨0, 1⟩, hp01_A2⟩
    intro x hx y hy a b ha hb hab
    change Real.sqrt 3 / 2 < (a • x + b • y).im
    simp only [Complex.add_im, Complex.real_smul,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    exact combo_gt ha hb hab hx hy
  have hC3 : IsConnected A₃ := by
    refine Convex.isConnected ?_ ⟨⟨1, 1⟩, hp11_A3⟩
    intro x hx y hy a b ha hb hab
    change 0 < (a • x + b • y).im ∧ 1 / 2 < (a • x + b • y).re
    simp only [Complex.add_im, Complex.add_re, Complex.real_smul,
      Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, sub_zero]
    exact ⟨combo_gt ha hb hab hx.1 hy.1, combo_gt ha hb hab hx.2 hy.2⟩
  have hC4 : IsConnected A₄ := by
    refine Convex.isConnected ?_ ⟨⟨0, 1 / 2⟩, hp0h_A4⟩
    intro x hx y hy a b ha hb hab
    change 0 < (a • x + b • y).im ∧ (a • x + b • y).im < Real.sqrt 3 / 2
    simp only [Complex.add_im, Complex.real_smul,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    exact ⟨combo_gt ha hb hab hx.1 hy.1, combo_lt ha hb hab hx.2 hy.2⟩
  have hC12 : IsConnected (A₁ ∪ A₂) :=
    hC1.union ⟨⟨0, 1⟩, hp01_A1, hp01_A2⟩ hC2
  have hC123 : IsConnected ((A₁ ∪ A₂) ∪ A₃) :=
    hC12.union ⟨⟨1, 1⟩, Or.inr hp11_A2, hp11_A3⟩ hC3
  have hC1234 : IsConnected (((A₁ ∪ A₂) ∪ A₃) ∪ A₄) :=
    hC123.union ⟨⟨0, 1 / 2⟩, Or.inl (Or.inl hp0h_A1), hp0h_A4⟩ hC4
  rwa [hU_eq]

end OMA.P_mo_26799_R1_H1

theorem OMA.solution : OMA.R_mo_26799_R1.H1 := by
  change IsConnected OMA.P_mo_26799_R1_H1.Locus3
  rw [← OMA.P_mo_26799_R1_H1.cubic_image]
  have hpuncture : IsConnected (({0} : Set ℂ)ᶜ) :=
    isConnected_compl_singleton_of_one_lt_rank (by simp) 0
  have hcont : Continuous OMA.P_mo_26799_R1_H1.coeffs3 := by
    apply continuous_pi
    intro i
    fin_cases i <;> dsimp [OMA.P_mo_26799_R1_H1.coeffs3] <;> fun_prop
  exact (isConnected_univ.prod (hpuncture.prod OMA.P_mo_26799_R1_H1.U_connected)).image
    OMA.P_mo_26799_R1_H1.coeffs3 hcont.continuousOn
