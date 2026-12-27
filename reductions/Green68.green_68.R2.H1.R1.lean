import OMAReductions.R_Green68_green_68_R2

namespace OMA.R_Green68_green_68_R2_H1_R1

open Green68 MvPolynomial
open scoped Classical

/-- Evaluation dependence at a scale depending on the density. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ t : ℕ, 0 < t ∧ ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
      ∀ A : Finset (Fin 2 → ZMod p), MeetsLinesInAtMost 2 A → ε * p ≤ (A.card : ℝ) →
        ∃ w : (Fin 2 → ZMod p) → ZMod p, (∃ a ∈ A, w a ≠ 0) ∧
          ∀ F : MvPolynomial (Fin 2) (ZMod p), F.totalDegree * t ≤ A.card →
            ∑ x ∈ A, w x * eval x F = 0

/-- Local inverse interpolation on a finite set with a specified hard point. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] (A : Finset (Fin 2 → K)) (a : Fin 2 → K), a ∈ A →
    ∀ m : ℕ, 0 < m → 4 * A.card ≤ (m+2)^2 →
      (∀ P : MvPolynomial (Fin 2) K, P.totalDegree < m →
        (∀ b ∈ A, b ≠ a → eval b P = 0) → eval a P = 0) →
      ∃ e L : ℕ, 0 < e ∧ e ≤ L ∧ m+2 = e+L ∧ e*L ≤ A.card ∧
        ∃ F : MvPolynomial (Fin 2) K, Irreducible F ∧ eval a F = 0 ∧
          0 < F.totalDegree ∧ F.totalDegree ≤ e ∧
          ∃ B ⊆ A, a ∈ B ∧ F.totalDegree * L ≤ B.card ∧ ∀ b ∈ B, eval b F = 0

lemma parameter_bound {n t m e L : ℕ} (ht : 0 < t)
    (hm : 4*t+t*t < m) (hi : n < t*m)
    (le : e ≤ L) (eq : m+2 = e+L) (size : e*L ≤ n) :
    e ≤ t ∧ n ≤ (t+1)*L := by
  have cut : e ≤ t := by
    by_contra! h
    have h₁ : t+1 ≤ L := h.trans_le le
    have lower : (t+1)*(e+L) ≤ e*L+(t+1)*(t+1) := by
      obtain ⟨i, hᵢ⟩ := Nat.exists_eq_add_of_le (show t+1 ≤ e from h)
      obtain ⟨j, hⱼ⟩ := Nat.exists_eq_add_of_le h₁
      rw [hᵢ, hⱼ]
      nlinarith
    rw [← eq] at lower
    nlinarith
  refine ⟨cut, ?_⟩
  have grow := Nat.mul_le_mul_left t (show m ≤ t+L by omega)
  nlinarith

lemma inverse_at_scale (inverse : H2) (K : Type) [Field K] (t : ℕ) (ht : 0 < t)
    (A : Finset (Fin 2 → K)) (big : (4*t+t*t)*t ≤ A.card) (a : Fin 2 → K)
    (ha : a ∈ A) (hard : ∀ P : MvPolynomial (Fin 2) K, P.totalDegree * t ≤ A.card →
      (∀ b ∈ A, b ≠ a → eval b P = 0) → eval a P = 0) :
    ∃ F : MvPolynomial (Fin 2) K, Irreducible F ∧ F.totalDegree ≤ t ∧
      ∃ B ⊆ A, A.card ≤ (t+1)*B.card ∧ ∀ b ∈ B, eval b F = 0 := by
  let m := A.card / t + 1
  have hm : 4*t+t*t < m := Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le ht).mpr big)
  have hi : A.card < t*m := Nat.lt_mul_div_succ _ ht
  have small : 4*A.card ≤ (m+2)^2 := by
    have h := Nat.mul_le_mul_right m (show 4*t ≤ m by omega)
    nlinarith
  obtain ⟨e, L, _, le, eq, size, F, hir, _, hp, hd, B, sub, _, many, hz⟩ :=
    inverse K A a ha m (by omega) small
      (fun P h ↦ hard P ((Nat.le_div_iff_mul_le ht).mp (Nat.le_of_lt_succ h)))
  have par := parameter_bound ht hm hi le eq size
  have hl : L ≤ B.card := (Nat.le_mul_of_pos_left L hp).trans many
  exact ⟨F, hir, hd.trans par.1, B, sub, par.2.trans (Nat.mul_le_mul_left _ hl), hz⟩

theorem main : H1 → H2 → OMA.R_Green68_green_68_R2.H1 := by
  intro relation inverse ε hε
  obtain ⟨t, ht, p₁, hp₁⟩ := relation ε hε
  let m := t + 1
  have hm : (0 : ℝ) < m := by unfold m; positivity
  let δ := ε / (m : ℝ)
  have hδ : 0 < δ := div_pos hε hm
  obtain ⟨p₃, hp₃⟩ := exists_nat_gt ((((4*t+t*t)*t : ℕ) : ℝ) / ε)
  refine ⟨t, δ, hδ, max p₁ p₃, ?_⟩
  intro p _ hprime A hA ha
  have hp := (le_max_left _ _).trans hprime
  have h₃ : (p₃ : ℝ) ≤ p := by exact_mod_cast (le_max_right _ _).trans hprime
  have big : (4*t+t*t)*t ≤ A.card := by
    have hlt := (div_lt_iff₀ hε).mp (hp₃.trans_le h₃)
    rw [mul_comm (p : ℝ)] at hlt
    exact_mod_cast (hlt.trans_le ha).le
  obtain ⟨w, ⟨a, hmem, hne⟩, hw⟩ := hp₁ p hp A hA ha
  have hard : ∀ P : MvPolynomial (Fin 2) (ZMod p), P.totalDegree * t ≤ A.card →
      (∀ b ∈ A, b ≠ a → eval b P = 0) → eval a P = 0 := by
    intro P hP hz
    have he := hw P hP
    rw [Finset.sum_eq_single_of_mem a hmem (fun b hb hba ↦ by rw [hz b hb hba, mul_zero])] at he
    exact (mul_eq_zero.mp he).resolve_left hne
  obtain ⟨F, hir, hdeg, B, hBA, hsize, hz⟩ :=
    inverse_at_scale inverse (ZMod p) t ht A big a hmem hard
  have hb : δ * p ≤ (B.card : ℝ) := by
    have h : (A.card : ℝ) ≤ (m : ℝ) * (B.card : ℝ) := by
      change A.card ≤ m * B.card at hsize
      exact_mod_cast hsize
    rw [show δ = ε / (m : ℝ) from rfl, div_mul_eq_mul_div, div_le_iff₀ hm, mul_comm (B.card : ℝ)]
    exact ha.trans h
  exact ⟨F, hir.ne_zero, hdeg, B, hBA, hb, hz⟩

end OMA.R_Green68_green_68_R2_H1_R1
