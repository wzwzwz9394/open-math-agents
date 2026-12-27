import OMAReductions.R_Erdos509_erdos_509_R1

/-!
# Unconditional Linear & Quadratic Discharges (`3 ≤ f.natDegree`) and Cubic vs. Higher-Degree Split for `Erdos509.erdos_509.R1.H4`

Unconditionally proves that every polynomial `f : ℂ[X]` surviving all three hypotheses of
`OMA.R_Erdos509_erdos_509_R1.H4` must satisfy `3 ≤ f.natDegree`:
1. **`f.natDegree = 1` discharge**: a monic linear polynomial `X - C a` has lemniscate
   `{z : ℂ | ‖z - a‖ ≤ 1} = Metric.closedBall a 1`, which is convex and hence connected,
   contradicting `¬ IsConnected`.
2. **`f.natDegree = 2` discharge**: over `ℂ`, a monic quadratic factors as `(X - C r₁) * (X - C r₂)`.
   - If `5 / 2 ≤ ‖r₁ - r₂‖`, the linear factors `X - C r₁` and `X - C r₂` contradict the
     root-separation hypothesis.
   - If `‖r₁ - r₂‖ < 5 / 2`, both roots lie at distance `‖r₁ - r₂‖ / 2 < 5 / 4 < √3` from their
     centroid `(r₁ + r₂) / 2`, contradicting the centroid-radius hypothesis.

Splits the surviving `3 ≤ f.natDegree` regime cleanly into:
- `H1`: monic cubics (`f.natDegree = 3`);
- `H2`: monic polynomials of degree at least `4` (`4 ≤ f.natDegree`).
-/

namespace OMA.R_Erdos509_erdos_509_R1_H4_R1

open Polynomial

private lemma natDegree_ne_one {f : ℂ[X]} (hmonic : f.Monic)
    (hc : ¬ IsConnected {z : ℂ | ‖f.eval z‖ ≤ 1}) : f.natDegree ≠ 1 := by
  intro hdeg1
  have hnz : f ≠ 0 := hmonic.ne_zero
  have hdeg_le : f.degree ≤ 1 := by
    rw [Polynomial.degree_eq_natDegree hnz, hdeg1]
    exact le_rfl
  have hfeq : f = C (f.coeff 1) * X + C (f.coeff 0) :=
    Polynomial.eq_X_add_C_of_degree_le_one hdeg_le
  have hc1 : f.coeff 1 = 1 := by
    simpa [Polynomial.Monic, Polynomial.leadingCoeff, hdeg1] using hmonic
  have hset : {z : ℂ | ‖f.eval z‖ ≤ 1} = Metric.closedBall (-f.coeff 0) 1 := by
    ext z
    simp only [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_eq_norm, sub_neg_eq_add]
    rw [hfeq, hc1]
    simp
  rw [hset] at hc
  exact hc ((convex_closedBall (-f.coeff 0) (1 : ℝ)).isConnected
    (Metric.nonempty_closedBall.mpr zero_le_one))

private lemma natDegree_ne_two {f : ℂ[X]} (hmonic : f.Monic)
    (ht : ¬ (∀ a ∈ f.roots, ‖a - f.roots.sum / (f.natDegree : ℂ)‖ ≤ Real.sqrt 3))
    (hs : ¬ (∃ g h : ℂ[X], g.Monic ∧ h.Monic ∧
      0 < g.natDegree ∧ g.natDegree < f.natDegree ∧
      0 < h.natDegree ∧ h.natDegree < f.natDegree ∧ f = g * h ∧
      ∀ a ∈ g.roots, ∀ b ∈ h.roots, (5 : ℝ) / 2 ≤ ‖a - b‖)) :
    f.natDegree ≠ 2 := by
  intro hdeg2
  have hsplits : f.Splits := IsAlgClosed.splits f
  have hcard : f.roots.card = 2 := by
    rw [hsplits.natDegree_eq_card_roots.symm, hdeg2]
  obtain ⟨r₁, r₂, hroots⟩ := Multiset.card_eq_two.mp hcard
  have hprod : f = (X - C r₁) * (X - C r₂) := by
    have hp := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (by rw [hcard, hdeg2])
    rw [hmonic.leadingCoeff, map_one, one_mul, hroots] at hp
    simpa [mul_assoc] using hp.symm
  by_cases hsep : (5 : ℝ) / 2 ≤ ‖r₁ - r₂‖
  · apply hs
    refine ⟨X - C r₁, X - C r₂, Polynomial.monic_X_sub_C r₁, Polynomial.monic_X_sub_C r₂,
      by simp, by simp [hdeg2], by simp, by simp [hdeg2], hprod, ?_⟩
    intro a ha b hb
    rw [Polynomial.roots_X_sub_C, Multiset.mem_singleton] at ha hb
    subst ha hb
    exact hsep
  · have hsep' : ‖r₁ - r₂‖ < (5 : ℝ) / 2 := lt_of_not_ge hsep
    apply ht
    intro a ha
    rw [hroots] at ha ⊢
    rw [hdeg2]
    have hsum : ({r₁, r₂} : Multiset ℂ).sum = r₁ + r₂ := by simp
    rw [hsum]
    have hhalf_lt : ‖r₁ - r₂‖ / 2 < Real.sqrt 3 := by
      have h54 : (5 : ℝ) / 4 < Real.sqrt 3 := by
        rw [Real.lt_sqrt (by norm_num)]
        norm_num
      linarith
    have ha_eq : a = r₁ ∨ a = r₂ := by
      simpa [Multiset.mem_cons, Multiset.mem_singleton] using ha
    rcases ha_eq with ha1 | ha2
    · rw [ha1]
      have hdiff : r₁ - (r₁ + r₂) / (2 : ℂ) = (r₁ - r₂) / (2 : ℂ) := by ring
      rw [show ((2 : ℕ) : ℂ) = (2 : ℂ) by norm_num, hdiff, norm_div, Complex.norm_ofNat]
      exact hhalf_lt.le
    · rw [ha2]
      have hdiff : r₂ - (r₁ + r₂) / (2 : ℂ) = -(r₁ - r₂) / (2 : ℂ) := by ring
      rw [show ((2 : ℕ) : ℂ) = (2 : ℂ) by norm_num, hdiff, norm_div, norm_neg, Complex.norm_ofNat]
      exact hhalf_lt.le

/-- Monic cubic polynomials (`f.natDegree = 3`) surviving the connected, centroid-ball, and
root-separation exclusions. -/
def H1 : Prop :=
  ∀ f : ℂ[X], f.Monic → f.natDegree = 3 →
    ¬ IsConnected {z : ℂ | ‖f.eval z‖ ≤ 1} →
    ¬ (∀ a ∈ f.roots, ‖a - f.roots.sum / (f.natDegree : ℂ)‖ ≤ Real.sqrt 3) →
    ¬ (∃ g h : ℂ[X], g.Monic ∧ h.Monic ∧
      0 < g.natDegree ∧ g.natDegree < f.natDegree ∧
      0 < h.natDegree ∧ h.natDegree < f.natDegree ∧ f = g * h ∧
      ∀ a ∈ g.roots, ∀ b ∈ h.roots, (5 : ℝ) / 2 ≤ ‖a - b‖) →
    (∃ ι : Type, Nonempty (Erdos509.BoundedDiscCover {z : ℂ | ‖f.eval z‖ ≤ 1} 2 ι))

/-- Monic polynomials of degree at least `4` (`4 ≤ f.natDegree`) surviving the connected,
centroid-ball, and root-separation exclusions. -/
def H2 : Prop :=
  ∀ f : ℂ[X], f.Monic → 4 ≤ f.natDegree →
    ¬ IsConnected {z : ℂ | ‖f.eval z‖ ≤ 1} →
    ¬ (∀ a ∈ f.roots, ‖a - f.roots.sum / (f.natDegree : ℂ)‖ ≤ Real.sqrt 3) →
    ¬ (∃ g h : ℂ[X], g.Monic ∧ h.Monic ∧
      0 < g.natDegree ∧ g.natDegree < f.natDegree ∧
      0 < h.natDegree ∧ h.natDegree < f.natDegree ∧ f = g * h ∧
      ∀ a ∈ g.roots, ∀ b ∈ h.roots, (5 : ℝ) / 2 ≤ ‖a - b‖) →
    (∃ ι : Type, Nonempty (Erdos509.BoundedDiscCover {z : ℂ | ‖f.eval z‖ ≤ 1} 2 ι))

theorem main : H1 → H2 → OMA.R_Erdos509_erdos_509_R1.H4 := by
  intro h3 h4 f hmonic hnz hc ht hs
  have hne1 : f.natDegree ≠ 1 := natDegree_ne_one hmonic hc
  have hne2 : f.natDegree ≠ 2 := natDegree_ne_two hmonic ht hs
  by_cases hdeg3 : f.natDegree = 3
  · exact h3 f hmonic hdeg3 hc ht hs
  · exact h4 f hmonic (by omega) hc ht hs

end OMA.R_Erdos509_erdos_509_R1_H4_R1
