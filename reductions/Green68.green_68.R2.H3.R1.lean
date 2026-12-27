import OMAReductions.R_Green68_green_68_R2

namespace OMA.R_Green68_green_68_R2_H3_R1

open Green68 MvPolynomial
open scoped Classical

/-- Mixed incidence lower bound for conic secants. Either the product of the
sizes is small or there are many ordered triples of distinct collinear points. -/
def H1 : Prop :=
  ∃ K N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N ≤ p →
    ∀ F G : MvPolynomial (Fin 2) (ZMod p), Irreducible F → Irreducible G →
      F.totalDegree = 2 → 2 ≤ G.totalDegree → G.totalDegree ≤ 3 → ¬ Associated F G →
        ∀ B C : Finset (Fin 2 → ZMod p), Disjoint B C →
          (∀ x ∈ B, eval x F = 0) → (∀ x ∈ C, eval x G = 0) →
          B.card ^ 4 * C.card ^ 2 ≤ K * p ^ 5 ∨
            B.card ^ 2 * C.card ≤ 2 * p * (((B ×ˢ B) ×ˢ C).filter fun t =>
              t.1.1 ≠ t.1.2 ∧ Collinear (ZMod p) {t.1.1, t.1.2, t.2}).card

/-- Mixed incidence lower bound for cubic secants. Either the product of the
sizes is small or there are many ordered triples of distinct collinear points. -/
def H2 : Prop :=
  ∃ K N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N ≤ p →
    ∀ F G : MvPolynomial (Fin 2) (ZMod p), Irreducible F → Irreducible G →
      F.totalDegree = 3 → 2 ≤ G.totalDegree → G.totalDegree ≤ 3 → ¬ Associated F G →
        ∀ B C : Finset (Fin 2 → ZMod p), Disjoint B C →
          (∀ x ∈ B, eval x F = 0) → (∀ x ∈ C, eval x G = 0) →
          B.card ^ 4 * C.card ^ 2 ≤ K * p ^ 5 ∨
            B.card ^ 2 * C.card ≤ 2 * p * (((B ×ˢ B) ×ˢ C).filter fun t =>
              t.1.1 ≠ t.1.2 ∧ Collinear (ZMod p) {t.1.1, t.1.2, t.2}).card

lemma linear_form {K : Type} [Field K] {F : MvPolynomial (Fin 2) K}
    (h : F.totalDegree ≤ 1) :
    ∃ a b c : K, F = C a + (C b * X 0 + C c * X 1) := by
  let u : Fin 2 →₀ ℕ := Finsupp.single 0 1
  let v : Fin 2 →₀ ℕ := Finsupp.single 1 1
  have hu : 0 ≠ u := Ne.symm (by simp [u])
  have hv : 0 ≠ v := Ne.symm (by simp [v])
  have huv : u ≠ v := by
    intro e
    simpa [u, v] using congrArg (fun i : Fin 2 →₀ ℕ => i 0) e
  have sub : F.support ⊆ {0, u, v} := by
    intro m hm
    have hd := (le_totalDegree hm).trans h
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hd
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases (show m 0 = 0 ∧ m 1 = 0 ∨ m 0 = 1 ∧ m 1 = 0 ∨ m 0 = 0 ∧ m 1 = 1 by omega) with
      h0 | h1 | h2
    · left; ext i; fin_cases i <;> simp [h0]
    · right; left; ext i; fin_cases i <;> simp [h1, u]
    · right; right; ext i; fin_cases i <;> simp [h2, v]
  refine ⟨F.coeff 0, F.coeff u, F.coeff v, ?_⟩
  calc
    F = ∑ m ∈ F.support, monomial m (F.coeff m) := F.as_sum
    _ = ∑ m ∈ ({0, u, v} : Finset _), monomial m (F.coeff m) := by
      apply Finset.sum_subset sub
      intro m _ hm
      rw [mem_support_iff, not_ne_iff] at hm
      rw [hm, monomial_zero]
    _ = _ := by
      simp [hu, hv, huv, C_mul_X_eq_monomial, show Finsupp.single 0 1 = u from rfl,
        show Finsupp.single 1 1 = v from rfl]

lemma degree_lower {p : ℕ} [Fact p.Prime] {F : MvPolynomial (Fin 2) (ZMod p)}
    (hf : F ≠ 0) {B : Finset (Fin 2 → ZMod p)} (hb : MeetsLinesInAtMost 2 B)
    (hs : 3 ≤ B.card) (hz : ∀ x ∈ B, eval x F = 0) : 2 ≤ F.totalDegree := by
  by_contra! hd
  obtain ⟨a, b, c, rfl⟩ := linear_form (Nat.le_of_lt_succ hd)
  obtain ⟨S, hsub, hcard⟩ := Finset.exists_subset_card_eq hs
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  have e (y) (hy : y ∈ S) : a + (b * y 0 + c * y 1) = 0 := by
    simpa using hz y (hsub hy)
  apply hb S hsub hcard
  rw [collinear_iff_of_mem (show x ∈ (S : Set _) from hx)]
  refine ⟨![c, -b], ?_⟩
  intro y hy
  by_cases hc : c = 0
  · subst c
    have hn : b ≠ 0 := by
      intro h; subst b
      have ha : a = 0 := by simpa using e x hx
      exact hf (by simp [ha])
    refine ⟨(x 1 - y 1) / b, ?_⟩
    funext i
    fin_cases i
    · simp [vadd_eq_add]
      apply mul_left_cancel₀ hn
      linear_combination e y hy - e x hx
    · change y 1 = (x 1 - y 1) / b * -b + x 1
      rw [mul_neg, div_mul_cancel₀ _ hn]
      ring
  · refine ⟨(y 0 - x 0) / c, ?_⟩
    funext i
    fin_cases i
    · change y 0 = (y 0 - x 0) / c * c + x 0
      rw [div_mul_cancel₀ _ hc, sub_add_cancel]
    · change y 1 = (y 0 - x 0) / c * -b + x 1
      apply mul_left_cancel₀ hc
      rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hc]
      linear_combination e y hy - e x hx

lemma zero_incidence {p : ℕ} [Fact p.Prime] {B C : Finset (Fin 2 → ZMod p)}
    (hd : Disjoint B C) (ha : MeetsLinesInAtMost 2 (B ∪ C)) :
    (((B ×ˢ B) ×ˢ C).filter fun t =>
      t.1.1 ≠ t.1.2 ∧ Collinear (ZMod p) {t.1.1, t.1.2, t.2}).card = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_of_forall_notMem
  rintro ⟨⟨x, y⟩, z⟩ ht
  simp only [Finset.mem_filter, Finset.mem_product] at ht
  obtain ⟨⟨⟨hx, hy⟩, hz⟩, hxy, hc⟩ := ht
  have hxz : x ≠ z := fun h => Finset.disjoint_left.mp hd hx (h.symm ▸ hz)
  have hyz : y ≠ z := fun h => Finset.disjoint_left.mp hd hy (h.symm ▸ hz)
  apply ha {x, y, z}
  · intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> simp [hx, hy, hz]
  · simp [hxy, hxz, hyz]
  · simpa using hc

theorem main : H1 → H2 → OMA.R_Green68_green_68_R2.H3 := by
  rintro ⟨K, N, conic⟩ ⟨L, M, cubic⟩ δ hδ
  obtain ⟨U, hu⟩ := exists_nat_gt (3 / δ)
  obtain ⟨V, hv⟩ := exists_nat_gt (((max K L : ℕ) : ℝ) / δ ^ 6)
  refine ⟨max (max N M) (max U V), ?_⟩
  intro p _ hp F G hf hg df dg hfg B C hdis hb hc sb sc hz hw ha
  obtain ⟨hnm, huv⟩ := max_le_iff.mp hp
  obtain ⟨hn, hm⟩ := max_le_iff.mp hnm
  obtain ⟨hU, hV⟩ := max_le_iff.mp huv
  have h3 : 3 ≤ δ * p := by
    rw [mul_comm]
    exact ((div_lt_iff₀ hδ).mp (hu.trans_le (Nat.cast_le.mpr hU))).le
  have b : 3 ≤ B.card := by exact_mod_cast h3.trans sb
  have c : 3 ≤ C.card := by exact_mod_cast h3.trans sc
  have df' := degree_lower hf.ne_zero hb b hz
  have dg' := degree_lower hg.ne_zero hc c hw
  have estimate : B.card ^ 4 * C.card ^ 2 ≤ max K L * p ^ 5 := by
    have hpos : 0 < B.card ^ 2 * C.card := Nat.mul_pos (pow_pos (by omega) _) (by omega)
    have no : ¬ B.card ^ 2 * C.card ≤ 2 * p * (((B ×ˢ B) ×ˢ C).filter fun t =>
        t.1.1 ≠ t.1.2 ∧ Collinear (ZMod p) {t.1.1, t.1.2, t.2}).card := by
      rw [zero_incidence hdis ha, mul_zero]
      exact not_le.mpr hpos
    rcases (show F.totalDegree = 2 ∨ F.totalDegree = 3 by omega) with h2 | h3
    · exact ((conic p hn F G hf hg h2 dg' dg hfg B C hdis hz hw).resolve_right no).trans
        (Nat.mul_le_mul_right _ (le_max_left _ _))
    · exact ((cubic p hm F G hf hg h3 dg' dg hfg B C hdis hz hw).resolve_right no).trans
        (Nat.mul_le_mul_right _ (le_max_right _ _))
  have pp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hbound := (div_lt_iff₀ (pow_pos hδ 6)).mp (hv.trans_le (Nat.cast_le.mpr hV))
  apply (lt_irrefl (((max K L : ℕ) : ℝ) * p ^ 5))
  calc
    _ < p * δ ^ 6 * (p : ℝ) ^ 5 := mul_lt_mul_of_pos_right hbound (pow_pos pp 5)
    _ = (δ * p) ^ 4 * (δ * p) ^ 2 := by ring
    _ ≤ (B.card : ℝ) ^ 4 * (C.card : ℝ) ^ 2 := by gcongr
    _ ≤ _ := by exact_mod_cast estimate

end OMA.R_Green68_green_68_R2_H3_R1
