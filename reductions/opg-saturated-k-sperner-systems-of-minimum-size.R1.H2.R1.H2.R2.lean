import OMAReductions.R_opg_saturated_k_sperner_systems_of_minimum_size_R1_H2_R1

/-!
# Complement-Duality Normalization (`|𝓟| ≤ |𝓠|`), Nonemptiness Discharge, and Tight vs. Strict-Width Split for `opg-saturated-k-sperner-systems-of-minimum-size.R1.H2.R1.H2`

Unconditionally proves for any wide cross-intersecting dual pair `(𝓟, 𝓠)` on `Fin n` with `1 ≤ r`:
1. Complement duality `(𝓟, 𝓠) ↔ (𝓠, 𝓟)` preserves cross-intersection, dual covering (via `T ↦ Tᶜ`,
   since `Q ⊆ Tᶜ ↔ Disjoint Q T` and `Disjoint P Tᶜ ↔ P ⊆ T`), minimum set size `≥ r`, and total
   size `𝓟.card + 𝓠.card`, normalizing WLOG to `𝓟.card ≤ 𝓠.card`.
2. Both families are strictly nonempty (`𝓟.Nonempty` and `𝓠.Nonempty`), since evaluating dual
   covering at `T = ∅` forces some `P ∈ 𝓟` (if `𝓠 = ∅`) with `P ⊆ ∅`, contradicting `1 ≤ r ≤ P.card`,
   and evaluating at `T = Finset.univ` symmetrically rules out `𝓟 = ∅`.

Splits `opg-saturated-k-sperner-systems-of-minimum-size.R1.H2.R1.H2` (`4 * r < n`) cleanly into:
- `H1`: normalized nonempty pairs (`𝓟.card ≤ 𝓠.card`) where `𝓟` attains the minimum width `r`
  (`∃ P ∈ 𝓟, P.card = r`);
- `H2`: normalized nonempty pairs (`𝓟.card ≤ 𝓠.card`) where every set in `𝓟` is strictly wider
  than `r` (`∀ P ∈ 𝓟, r + 1 ≤ P.card`).
-/

namespace OMA.R_opg_saturated_k_sperner_systems_of_minimum_size_R1_H2_R1_H2_R2

private lemma dual_cover_swap {n : ℕ} {𝓟 𝓠 : Finset (Finset (Fin n))}
    (hcov : ∀ T : Finset (Fin n), (∃ P ∈ 𝓟, P ⊆ T) ∨ (∃ Q ∈ 𝓠, Disjoint Q T)) :
    ∀ T : Finset (Fin n), (∃ Q ∈ 𝓠, Q ⊆ T) ∨ (∃ P ∈ 𝓟, Disjoint P T) := by
  intro T
  rcases hcov Tᶜ with ⟨P, hP, hPT⟩ | ⟨Q, hQ, hQT⟩
  · right
    exact ⟨P, hP, Finset.subset_compl_iff_disjoint_right.mp hPT⟩
  · left
    refine ⟨Q, hQ, fun x hx => ?_⟩
    by_contra hxt
    exact Finset.disjoint_left.mp hQT hx (Finset.mem_compl.mpr hxt)

private lemma nonempty_left_of_dual {r n : ℕ} (hr : 1 ≤ r)
    {𝓟 𝓠 : Finset (Finset (Fin n))}
    (hcov : ∀ T : Finset (Fin n), (∃ P ∈ 𝓟, P ⊆ T) ∨ (∃ Q ∈ 𝓠, Disjoint Q T))
    (hQ : ∀ Q ∈ 𝓠, r ≤ Q.card) : 𝓟.Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  subst hemp
  rcases hcov Finset.univ with ⟨P, hP, _⟩ | ⟨Q, hQmem, hdisj⟩
  · simp at hP
  · have hQempty : Q = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun x hx => Finset.disjoint_left.mp hdisj hx (Finset.mem_univ x)
    have hcard := hQ Q hQmem
    rw [hQempty, Finset.card_empty] at hcard
    omega

private lemma nonempty_right_of_dual {r n : ℕ} (hr : 1 ≤ r)
    {𝓟 𝓠 : Finset (Finset (Fin n))}
    (hcov : ∀ T : Finset (Fin n), (∃ P ∈ 𝓟, P ⊆ T) ∨ (∃ Q ∈ 𝓠, Disjoint Q T))
    (hP : ∀ P ∈ 𝓟, r ≤ P.card) : 𝓠.Nonempty :=
  nonempty_left_of_dual hr (dual_cover_swap hcov) hP

/-- Normalized nonempty cross-intersecting dual pairs (`4 * r < n`, `𝓟.card ≤ 𝓠.card`)
where `𝓟` contains a minimum-width set of cardinality `r`. -/
def H1 : Prop :=
  ∃ d : ℝ, 1 < d ∧ ∃ R : ℕ, ∀ r n : ℕ, R ≤ r → 4 * r < n →
    ∀ 𝓟 𝓠 : Finset (Finset (Fin n)),
      𝓟.Nonempty → 𝓠.Nonempty → 𝓟.card ≤ 𝓠.card →
      (∀ P ∈ 𝓟, ∀ Q ∈ 𝓠, (P ∩ Q).Nonempty) →
      (∀ T : Finset (Fin n), (∃ P ∈ 𝓟, P ⊆ T) ∨ (∃ Q ∈ 𝓠, Disjoint Q T)) →
      (∀ P ∈ 𝓟, r ≤ P.card) → (∀ Q ∈ 𝓠, r ≤ Q.card) →
      (∃ P ∈ 𝓟, P.card = r) →
      (2 : ℝ) ^ (d * r) ≤ 𝓟.card + 𝓠.card

/-- Normalized nonempty cross-intersecting dual pairs (`4 * r < n`, `𝓟.card ≤ 𝓠.card`)
where every set in `𝓟` has cardinality strictly greater than `r`. -/
def H2 : Prop :=
  ∃ d : ℝ, 1 < d ∧ ∃ R : ℕ, ∀ r n : ℕ, R ≤ r → 4 * r < n →
    ∀ 𝓟 𝓠 : Finset (Finset (Fin n)),
      𝓟.Nonempty → 𝓠.Nonempty → 𝓟.card ≤ 𝓠.card →
      (∀ P ∈ 𝓟, ∀ Q ∈ 𝓠, (P ∩ Q).Nonempty) →
      (∀ T : Finset (Fin n), (∃ P ∈ 𝓟, P ⊆ T) ∨ (∃ Q ∈ 𝓠, Disjoint Q T)) →
      (∀ P ∈ 𝓟, r + 1 ≤ P.card) → (∀ Q ∈ 𝓠, r ≤ Q.card) →
      (2 : ℝ) ^ (d * r) ≤ 𝓟.card + 𝓠.card

theorem main : H1 → H2 → OMA.R_opg_saturated_k_sperner_systems_of_minimum_size_R1_H2_R1.H2 := by
  rintro ⟨d₁, hd₁, R₁, h₁⟩ ⟨d₂, hd₂, R₂, h₂⟩
  let d : ℝ := min d₁ d₂
  let R : ℕ := max (max R₁ R₂) 1
  have hd_gt1 : 1 < d := lt_min hd₁ hd₂
  have hd_le1 : d ≤ d₁ := min_le_left d₁ d₂
  have hd_le2 : d ≤ d₂ := min_le_right d₁ d₂
  have hnorm : ∀ r n : ℕ, R ≤ r → 4 * r < n →
      ∀ 𝓟 𝓠 : Finset (Finset (Fin n)),
        𝓟.Nonempty → 𝓠.Nonempty → 𝓟.card ≤ 𝓠.card →
        (∀ P ∈ 𝓟, ∀ Q ∈ 𝓠, (P ∩ Q).Nonempty) →
        (∀ T : Finset (Fin n), (∃ P ∈ 𝓟, P ⊆ T) ∨ (∃ Q ∈ 𝓠, Disjoint Q T)) →
        (∀ P ∈ 𝓟, r ≤ P.card) → (∀ Q ∈ 𝓠, r ≤ Q.card) →
        (2 : ℝ) ^ (d * r) ≤ 𝓟.card + 𝓠.card := by
    intro r n hr h4r 𝓟 𝓠 hPne hQne hle hcross hcov hP hQ
    have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    by_cases htight : ∃ P ∈ 𝓟, P.card = r
    · have hbd := h₁ r n (le_trans (le_trans (le_max_left R₁ R₂) (le_max_left _ 1)) hr)
        h4r 𝓟 𝓠 hPne hQne hle hcross hcov hP hQ htight
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_right hd_le1 hr_nn)).trans hbd
    · have hstrict : ∀ P ∈ 𝓟, r + 1 ≤ P.card := by
        intro P hPm
        have := hP P hPm
        have hne : P.card ≠ r := fun heq => htight ⟨P, hPm, heq⟩
        omega
      have hbd := h₂ r n (le_trans (le_trans (le_max_right R₁ R₂) (le_max_left _ 1)) hr)
        h4r 𝓟 𝓠 hPne hQne hle hcross hcov hstrict hQ
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_right hd_le2 hr_nn)).trans hbd
  refine ⟨d, hd_gt1, R, fun r n hr h4r 𝓟 𝓠 hcross hcov hP hQ => ?_⟩
  have hr1 : 1 ≤ r := le_trans (le_max_right _ 1) hr
  have hPne : 𝓟.Nonempty := nonempty_left_of_dual hr1 hcov hQ
  have hQne : 𝓠.Nonempty := nonempty_right_of_dual hr1 hcov hP
  by_cases hle : 𝓟.card ≤ 𝓠.card
  · exact hnorm r n hr h4r 𝓟 𝓠 hPne hQne hle hcross hcov hP hQ
  · have hcross' : ∀ Q ∈ 𝓠, ∀ P ∈ 𝓟, (Q ∩ P).Nonempty := fun Q hQm P hPm => by
      rw [Finset.inter_comm]
      exact hcross P hPm Q hQm
    have hbd := hnorm r n hr h4r 𝓠 𝓟 hQne hPne (by omega) hcross' (dual_cover_swap hcov) hQ hP
    linarith

end OMA.R_opg_saturated_k_sperner_systems_of_minimum_size_R1_H2_R1_H2_R2
