import OMAReductions.R_Green68_green_68_R2

namespace OMA.R_Green68_green_68_R2_H2_R1

open Green68 MvPolynomial
open scoped Classical

/-- A finite normal form over a prime field, with a bound on the exceptional points. -/
def H1 : Prop :=
  ∀ (D p : ℕ) [Fact p.Prime], 2 ≤ D → D < p →
    ∀ F : MvPolynomial (Fin 2) (ZMod p), Irreducible F → F.totalDegree = D →
      ∀ A : Finset (Fin 2 → ZMod p), (∀ x ∈ A, eval x F = 0) → D * D < A.card →
        (∀ (L : Type) [Field L] [Algebra (ZMod p) L],
          Irreducible (MvPolynomial.map (algebraMap (ZMod p) L) F)) ∧
        ∃ i : Fin 2, ∃ T ⊆ A, A.card ≤ T.card + D * (D - 1) ∧
          ∀ x ∈ T, eval x (pderiv i F) ≠ 0

/-- Above a constant times p^(5/6), at least half the expected ordered triples
are present on the regular part. The constant may depend on the exact degree. -/
def H2 : Prop :=
  ∀ D : ℕ, 4 ≤ D → ∃ K : ℝ, ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N ≤ p →
    ∀ F : MvPolynomial (Fin 2) (ZMod p), F.totalDegree = D →
      ∀ T : Finset (Fin 2 → ZMod p),
      (2 ≤ F.totalDegree ∧ Irreducible F ∧
          (∀ (L : Type) [Field L] [Algebra (ZMod p) L],
            Irreducible (MvPolynomial.map (algebraMap (ZMod p) L) F)) ∧
          (∀ x ∈ T, eval x F = 0) ∧ ∃ i : Fin 2, ∀ x ∈ T, eval x (pderiv i F) ≠ 0) → K * p ^ 5 < (T.card : ℝ) ^ 6 →
        T.card ^ 3 ≤ 2 * p * (
      {t : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) × (Fin 2 → ZMod p) |
        t.1 ∈ T ∧ t.2.1 ∈ T ∧ t.2.2 ∈ T ∧
        t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
        Collinear (ZMod p) ({t.1, t.2.1, t.2.2} : Set (Fin 2 → ZMod p))}).ncard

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

/-- Remove the exceptional points while retaining half the sample. -/
lemma trim (normal : H1) (d : ℕ) (hp : d < p) (K : ℝ) (F : MvPolynomial (Fin 2) (ZMod p))
    (hir : Irreducible F) (hd : F.totalDegree ≤ d) (B : Finset (Fin 2 → ZMod p))
    (hz : ∀ x ∈ B, eval x F = 0) (harc : MeetsLinesInAtMost 2 B)
    (hB : max ((↑(2 * (d * d) + 2 : ℕ) : ℝ) ^ 6) (2 ^ 6 * K) * p ^ 5 < (B.card : ℝ) ^ 6) :
    ∃ T ⊆ B,
      (2 ≤ F.totalDegree ∧ Irreducible F ∧
          (∀ (L : Type) [Field L] [Algebra (ZMod p) L],
            Irreducible (MvPolynomial.map (algebraMap (ZMod p) L) F)) ∧
          (∀ x ∈ T, eval x F = 0) ∧ ∃ i : Fin 2, ∀ x ∈ T, eval x (pderiv i F) ≠ 0) ∧ K * p ^ 5 < (T.card : ℝ) ^ 6 := by
  have hsize : 2 * (d * d) + 2 < B.card := by
    have hpr : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).pos
    have high : (↑(2 * (d * d) + 2 : ℕ) : ℝ) ^ 6 < (B.card : ℝ) ^ 6 := by
      refine lt_of_le_of_lt ?_ hB
      exact le_trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hpr))
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    exact_mod_cast lt_of_pow_lt_pow_left₀ 6 (by positivity) high
  have hd₂ : 2 ≤ F.totalDegree := by
    by_contra! hlow
    obtain ⟨s, hs, hc⟩ := Finset.exists_subset_card_eq (show 3 ≤ B.card by omega)
    exact harc s hs hc ((linear_collinear F hir.ne_zero (by omega) B hz).subset
      (Finset.coe_subset.mpr hs))
  have hdsq := Nat.mul_le_mul hd hd
  obtain ⟨ha,i,T,ht,hcard,hder⟩ := normal F.totalDegree p hd₂
    (hd.trans_lt hp) F hir rfl B hz (by omega)
  refine ⟨T, ht, ⟨hd₂, hir, ha, fun x hx ↦ hz x (ht hx), i, hder⟩, ?_⟩
  have hhalf : (B.card : ℝ) ≤ 2 * T.card := by
    have := Nat.mul_le_mul_left F.totalDegree (Nat.sub_le F.totalDegree 1)
    exact_mod_cast (show B.card ≤ 2 * T.card by omega)
  have hbound : 2 ^ 6 * K * p ^ 5 < ((2 : ℝ) * T.card) ^ 6 :=
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
      hB).trans_le (pow_le_pow_left₀ (by positivity) hhalf _)
  rw [mul_assoc, mul_pow] at hbound
  exact lt_of_mul_lt_mul_left hbound (by positivity)


lemma threshold (δ K : ℝ) (hδ : 0 < δ) :
    ∃ q : ℕ, ∀ p : ℕ, 0 < p → q ≤ p → ∀ b : ℕ, δ * p ≤ (b : ℝ) →
      K * p ^ 5 < (b : ℝ) ^ 6 := by
  obtain ⟨q, hq⟩ := exists_nat_gt (K / δ ^ 6)
  refine ⟨q, ?_⟩
  intro p hp hqp b hb
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  have hK : K < p * δ ^ 6 :=
    (div_lt_iff₀ (by positivity : 0 < δ ^ 6)).mp (hq.trans_le (by exact_mod_cast hqp))
  calc
    K * p ^ 5 < (p * δ ^ 6) * p ^ 5 := mul_lt_mul_of_pos_right hK (by positivity)
    _ = (δ * p) ^ 6 := by ring
    _ ≤ (b : ℝ) ^ 6 := pow_le_pow_left₀ (by positivity) hb _

theorem main : H1 → H2 → OMA.R_Green68_green_68_R2.H2 := by
  intro normal estimate D hD δ hδ
  obtain ⟨K, N, hN⟩ := estimate D hD
  let L := max ((↑(2 * (D * D) + 2 : ℕ) : ℝ) ^ 6) (2 ^ 6 * max 0 K)
  obtain ⟨q, hq⟩ := threshold δ L hδ
  refine ⟨max (max N (D + 1)) q, ?_⟩
  intro p prime hp F hir hd B hB hz cap
  have big := hq p prime.out.pos ((le_max_right _ _).trans hp) _ hB
  obtain ⟨T, ht, reg, many⟩ :=
    trim normal D (by omega) (max 0 K) F hir hd.le B hz cap big
  have lower := hN p (by omega) F hd T reg
    ((mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans_lt many)
  have pos : 0 < (T.card : ℝ) ^ 6 :=
    lt_of_le_of_lt (mul_nonneg (le_max_left _ _) (by positivity)) many
  have ne : T.card ≠ 0 := by intro he; simp [he] at pos
  have he :
      {t : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) × (Fin 2 → ZMod p) |
        t.1 ∈ T ∧ t.2.1 ∈ T ∧ t.2.2 ∈ T ∧
        t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
        Collinear (ZMod p) ({t.1, t.2.1, t.2.2} : Set (Fin 2 → ZMod p))} = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro ⟨x,y,z⟩ ⟨hx, hy, hz', hxy, hxz, hyz, hcol⟩
    apply cap {x,y,z} _ (Finset.card_eq_three.mpr ⟨x,y,z,hxy,hxz,hyz,rfl⟩)
    · simpa only [Finset.coe_insert, Finset.coe_singleton] using hcol
    · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨ht hx, ht hy, ht hz'⟩
  simp [he, ne] at lower

end OMA.R_Green68_green_68_R2_H2_R1
