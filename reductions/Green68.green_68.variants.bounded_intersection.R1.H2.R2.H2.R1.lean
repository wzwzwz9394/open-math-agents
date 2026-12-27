import OMAReductions.R_Green68_green_68_variants_bounded_intersection_R1_H2_R2

namespace OMA.R_Green68_green_68_variants_bounded_intersection_R1_H2_R2_H2_R1

open Green68 MvPolynomial
open scoped Classical

def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ n : ℕ, n = 2 → ∃ M : ℕ, ∀ η : ℝ, 0 < η →
    ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
      ∀ T : Finset (MvPolynomial (Fin 2) (ZMod p)), T.card = M + 1 →
        (T : Set (MvPolynomial (Fin 2) (ZMod p))).Pairwise (fun F G ↦ ¬ Associated F G) →
        (∀ F ∈ T, Irreducible F ∧ F.totalDegree = n) →
        ∀ B : MvPolynomial (Fin 2) (ZMod p) → Finset (Fin 2 → ZMod p),
          (T : Set (MvPolynomial (Fin 2) (ZMod p))).PairwiseDisjoint B →
          (∀ F ∈ T, (B F).card = ⌊η * p⌋₊ ∧ ∀ x ∈ B F, eval x F = 0) →
          ∃ s ⊆ T.biUnion B, s.card = k + 1 ∧ Collinear (ZMod p) (s : Set (Fin 2 → ZMod p))

def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ n : ℕ, 3 ≤ n → ∃ M : ℕ, ∀ η : ℝ, 0 < η →
    ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
      ∀ T : Finset (MvPolynomial (Fin 2) (ZMod p)), T.card = M + 1 →
        (T : Set (MvPolynomial (Fin 2) (ZMod p))).Pairwise (fun F G ↦ ¬ Associated F G) →
        (∀ F ∈ T, Irreducible F ∧ F.totalDegree = n) →
        ∀ B : MvPolynomial (Fin 2) (ZMod p) → Finset (Fin 2 → ZMod p),
          (T : Set (MvPolynomial (Fin 2) (ZMod p))).PairwiseDisjoint B →
          (∀ F ∈ T, (B F).card = ⌊η * p⌋₊ ∧ ∀ x ∈ B F, eval x F = 0) →
          ∃ s ⊆ T.biUnion B, s.card = k + 1 ∧ Collinear (ZMod p) (s : Set (Fin 2 → ZMod p))

variable {p : ℕ} [Fact p.Prime]

/-- The degree-one case, including constant polynomials. -/
lemma affine_form (F : MvPolynomial (Fin 2) (ZMod p)) (hd : F.totalDegree ≤ 1) :
    ∃ a b c : ZMod p, F = C a * X 0 + C b * X 1 + C c := by
  let e (i : Fin 2) := Finsupp.single i (1 : ℕ)
  refine ⟨F.coeff (e 0), F.coeff (e 1), F.coeff 0, ?_⟩
  have he : e 0 ≠ e 1 := by
    intro h
    have := congrArg (fun m : Fin 2 →₀ ℕ ↦ m 0) h
    simp [e] at this
  ext m
  rw [coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, coeff_C, coeff_X, coeff_X]
  change F.coeff m = F.coeff (e 0) * (if e 0 = m then 1 else 0) +
    F.coeff (e 1) * (if e 1 = m then 1 else 0) + (if 0 = m then F.coeff 0 else 0)
  have hz (i : Fin 2) : e i ≠ 0 := by simp [e]
  by_cases h : e 0 = m
  · subst m; simp [he.symm, (hz 0).symm]
  by_cases g : e 1 = m
  · subst m; simp [he, (hz 1).symm]
  by_cases z : 0 = m
  · subst m; simp [hz]
  simp only [if_neg h, if_neg g, if_neg z, mul_zero, add_zero]
  by_contra hm
  have hsum := (le_totalDegree (mem_support_iff.mpr hm)).trans hd
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at hsum
  change m 0 + m 1 ≤ 1 at hsum
  rcases (show (m 0 = 1 ∧ m 1 = 0) ∨ (m 0 = 0 ∧ m 1 = 1) ∨
      (m 0 = 0 ∧ m 1 = 0) by omega) with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩
  · apply h; ext i; fin_cases i <;> simp [e, h₀, h₁]
  · apply g; ext i; fin_cases i <;> simp [e, h₀, h₁]
  · apply z; ext i; fin_cases i <;> simp [h₀, h₁]

lemma linear_collinear (F : MvPolynomial (Fin 2) (ZMod p)) (hn : F ≠ 0)
    (hd : F.totalDegree ≤ 1) (B : Finset (Fin 2 → ZMod p))
    (hz : ∀ x ∈ B, eval x F = 0) : Collinear (ZMod p) (B : Set (Fin 2 → ZMod p)) := by
  obtain ⟨a,b,c,rfl⟩ := affine_form F hd
  simp only [map_add, map_mul, eval_C, eval_X] at hz
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  by_cases hb : b = 0
  · subst b
    refine ⟨![-c/a, 0], ![0, 1], ?_⟩
    intro x hx
    have he := hz x hx
    have ha : a ≠ 0 := by
      intro h
      subst a
      simp at he
      simp [he] at hn
    refine ⟨x 1, ?_⟩
    ext i
    fin_cases i <;> simp
    apply (eq_div_iff ha).mpr
    linear_combination he
  refine ⟨![0, -c/b], ![1, -a/b], ?_⟩
  intro x hx
  refine ⟨x 0, ?_⟩
  ext i
  fin_cases i <;> simp
  field_simp
  linear_combination hz x hx

theorem main : H1 → H2 → OMA.R_Green68_green_68_variants_bounded_intersection_R1_H2_R2.H2 := by
  intro conic higher k hk n
  by_cases hn : 2 ≤ n
  · by_cases he : n = 2
    · exact conic k hk n he
    · exact higher k hk n (by omega)
  refine ⟨0, ?_⟩
  intro η hη
  obtain ⟨q, hq⟩ := exists_nat_ge (((k + 1 : ℕ) : ℝ) / η)
  refine ⟨q, ?_⟩
  intro p _ hp T ht _ hir B _ hB
  obtain ⟨F, hF⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
  obtain ⟨hf, hd⟩ := hir F hF
  obtain ⟨hb, hz⟩ := hB F hF
  have hsize : k + 1 ≤ (B F).card := by
    rw [hb, Nat.le_floor_iff (by positivity), mul_comm, ← div_le_iff₀ hη]
    exact hq.trans (by exact_mod_cast hp)
  obtain ⟨s, hs, hc⟩ := Finset.exists_subset_card_eq hsize
  refine ⟨s, ?_, hc, (linear_collinear F hf.ne_zero (by omega) (B F) hz).subset
    (Finset.coe_subset.mpr hs)⟩
  exact fun x hx ↦ Finset.mem_biUnion.mpr ⟨F, hF, hs hx⟩

end OMA.R_Green68_green_68_variants_bounded_intersection_R1_H2_R2_H2_R1
