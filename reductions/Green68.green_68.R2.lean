import FormalConjectures.GreensOpenProblems.«68»

namespace OMA.R_Green68_green_68_R2

open Green68 MvPolynomial

/-- At every positive density, capture a positive proportion on some curve.
The degree bound may depend on the density and the polynomial may be reducible. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ D : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ (p : ℕ) [Fact p.Prime], N ≤ p →
      ∀ A : Finset (Fin 2 → ZMod p), MeetsLinesInAtMost 2 A → ε * p ≤ (A.card : ℝ) →
        ∃ F : MvPolynomial (Fin 2) (ZMod p), F ≠ 0 ∧ F.totalDegree ≤ D ∧
          ∃ B ⊆ A, η * p ≤ (B.card : ℝ) ∧ ∀ x ∈ B, eval x F = 0

/-- On one irreducible curve of any fixed degree at least four, a positive-density
point set contains a collinear triple for all sufficiently large primes. -/
def H2 : Prop :=
  ∀ d : ℕ, 4 ≤ d → ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N ≤ p →
    ∀ F : MvPolynomial (Fin 2) (ZMod p), Irreducible F → F.totalDegree = d →
      ∀ B : Finset (Fin 2 → ZMod p), δ * p ≤ (B.card : ℝ) →
        (∀ x ∈ B, eval x F = 0) → ¬ MeetsLinesInAtMost 2 B

/-- Two disjoint positive-density arcs on distinct irreducible curves of degree at
most three have a mixed collinear triple for all sufficiently large primes. -/
def H3 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N ≤ p →
    ∀ F G : MvPolynomial (Fin 2) (ZMod p), Irreducible F → Irreducible G →
      F.totalDegree ≤ 3 → G.totalDegree ≤ 3 → ¬ Associated F G →
        ∀ B C : Finset (Fin 2 → ZMod p), Disjoint B C →
          MeetsLinesInAtMost 2 B → MeetsLinesInAtMost 2 C →
          δ * p ≤ (B.card : ℝ) → δ * p ≤ (C.card : ℝ) →
          (∀ x ∈ B, eval x F = 0) → (∀ x ∈ C, eval x G = 0) →
          ¬ MeetsLinesInAtMost 2 (B ∪ C)

lemma positive_degree {p : ℕ} [Fact p.Prime]
    {F : MvPolynomial (Fin 2) (ZMod p)} (hF : F ≠ 0) (h : ¬ IsUnit F) :
    0 < F.totalDegree := by
  by_contra! hd
  have he := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hd)
  have hc : F.coeff 0 ≠ 0 := fun hz => hF (by rw [he, hz, map_zero])
  exact h (he.symm ▸ (isUnit_iff_ne_zero.mpr hc).map C)

/-- A factor can be selected without losing more than the degree in density.
Split the points at each factorisation and charge each part to the degree of
its factor. At least one part still meets the per-degree threshold. -/
lemma rich_factor {p : ℕ} [Fact p.Prime] {t : ℝ} (ht : 0 < t)
    (F : MvPolynomial (Fin 2) (ZMod p)) (hF : F ≠ 0)
    (A : Finset (Fin 2 → ZMod p)) (ha : t ≤ (A.card : ℝ))
    (hd : (F.totalDegree : ℝ) * t ≤ (A.card : ℝ)) (hv : ∀ x ∈ A, eval x F = 0) :
    ∃ G : MvPolynomial (Fin 2) (ZMod p), Irreducible G ∧ G.totalDegree ≤ F.totalDegree ∧
      ∃ B ⊆ A, t ≤ (B.card : ℝ) ∧ ∀ x ∈ B, eval x G = 0 := by
  induction F using WellFounded.induction (measure totalDegree).wf generalizing A with
  | h F ih =>
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < A.card by exact_mod_cast ht.trans_le ha)
    have hu : ¬ IsUnit F := fun h => (h.map (eval x)).ne_zero (hv x hx)
    rcases irreducible_or_factor hu with hir | ⟨G, H, hG, hH, rfl⟩
    · exact ⟨F, hir, le_rfl, A, Finset.Subset.refl _, ha, hv⟩
    obtain ⟨hg, hh⟩ := mul_ne_zero_iff.mp hF
    have dg := positive_degree hg hG
    have dh := positive_degree hh hH
    have de := totalDegree_mul_of_isDomain hg hh
    have step (P : MvPolynomial (Fin 2) (ZMod p)) (hp : P ≠ 0)
        (dp : 0 < P.totalDegree) (dl : P.totalDegree < (G * H).totalDegree)
        (B : Finset (Fin 2 → ZMod p)) (hb : B ⊆ A)
        (hs : (P.totalDegree : ℝ) * t ≤ (B.card : ℝ)) (hz : ∀ y ∈ B, eval y P = 0) :
        ∃ Q : MvPolynomial (Fin 2) (ZMod p), Irreducible Q ∧
          Q.totalDegree ≤ (G * H).totalDegree ∧
          ∃ C ⊆ A, t ≤ (C.card : ℝ) ∧ ∀ y ∈ C, eval y Q = 0 := by
      have h1 : (1 : ℝ) ≤ P.totalDegree := by exact_mod_cast dp
      obtain ⟨Q, hq, dq, C, hc, ht', hz'⟩ :=
        ih P dl hp B ((le_mul_of_one_le_left ht.le h1).trans hs) hs hz
      exact ⟨Q, hq, dq.trans dl.le, C, hc.trans hb, ht', hz'⟩
    by_cases hlarge : (G.totalDegree : ℝ) * t ≤
        ((A.filter fun y => eval y G = 0).card : ℝ)
    · exact step G hg dg (by omega) _ (Finset.filter_subset _ _) hlarge
        fun _ hy => (Finset.mem_filter.mp hy).2
    · apply step H hh dh (by omega) (A.filter fun y => ¬ eval y G = 0)
        (Finset.filter_subset _ _)
      · rw [de, Nat.cast_add, add_mul] at hd
        have eq := Finset.card_filter_add_card_filter_not (s := A) (fun y => eval y G = 0)
        rw [← eq, Nat.cast_add] at hd
        linarith
      · intro y hy
        obtain ⟨hyA, hyG⟩ := Finset.mem_filter.mp hy
        exact (mul_eq_zero.mp (by rw [← eval_mul, hv y hyA])).resolve_left hyG

/-- Take the largest threshold needed for degrees four through D. -/
lemma bounded_degree (exclude : H2) (δ : ℝ) (hδ : 0 < δ) (D : ℕ) :
    ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N ≤ p →
      ∀ F : MvPolynomial (Fin 2) (ZMod p), Irreducible F → F.totalDegree ≤ D →
        ∀ B : Finset (Fin 2 → ZMod p), MeetsLinesInAtMost 2 B → δ * p ≤ (B.card : ℝ) →
          (∀ x ∈ B, eval x F = 0) → F.totalDegree ≤ 3 := by
  induction D with
  | zero =>
    exact ⟨0, fun _ _ _ _ _ hd _ _ _ _ => hd.trans (by decide)⟩
  | succ d ih =>
    by_cases h : 4 ≤ d + 1
    · obtain ⟨N, hn⟩ := ih
      obtain ⟨M, hm⟩ := exclude (d + 1) h δ hδ
      refine ⟨max N M, ?_⟩
      intro p _ hp F hf hd B hb hs hz
      rcases Nat.eq_or_lt_of_le hd with he | hl
      · exact (hm p ((le_max_right _ _).trans hp) F hf he B hs hz hb).elim
      · exact hn p ((le_max_left _ _).trans hp) F hf (Nat.le_of_lt_succ hl) B hb hs hz
    · exact ⟨0, fun _ _ _ _ _ hd _ _ _ _ => hd.trans (by omega)⟩

lemma subarc {p : ℕ} [Fact p.Prime] {A B : Finset (Fin 2 → ZMod p)}
    (ha : MeetsLinesInAtMost 2 A) (hb : B ⊆ A) : MeetsLinesInAtMost 2 B :=
  fun s hs => ha s (hs.trans hb)

theorem main : H1 → H2 → H3 → type_of% @Green68.green_68 := by
  intro extract exclude pack ε hε
  obtain ⟨D, η, hη, N, hn⟩ := extract ε hε
  let δ := η / (D + 1 : ℝ)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨M, hm⟩ := bounded_degree exclude δ hδ D
  obtain ⟨L, hl⟩ := pack δ hδ
  refine ⟨max N (max M L), ?_⟩
  intro p _ hp A hA
  obtain ⟨hpN, hp'⟩ := max_le_iff.mp hp
  obtain ⟨hpM, hpL⟩ := max_le_iff.mp hp'
  have hpos : 0 < δ * (p : ℝ) := mul_pos hδ (by exact_mod_cast (Fact.out : p.Prime).pos)
  -- The threshold and the degree bound are shared by the arc and its remainder.
  have findCurve (S : Finset (Fin 2 → ZMod p)) (hs : S ⊆ A) (hs' : ε * p ≤ (S.card : ℝ)) :
      ∃ F : MvPolynomial (Fin 2) (ZMod p), Irreducible F ∧ F.totalDegree ≤ 3 ∧
        ∃ B ⊆ S, δ * p ≤ (B.card : ℝ) ∧ ∀ x ∈ B, eval x F = 0 := by
    obtain ⟨P, hP, hd, T, ht, hsize, hz⟩ := hn p hpN S (subarc hA hs) hs'
    have bound : ((D : ℝ) + 1) * (δ * p) ≤ (T.card : ℝ) := by
      rw [← mul_assoc, show ((D : ℝ) + 1) * δ = η by
        exact mul_div_cancel₀ η (by positivity)]
      exact hsize
    have h1 : δ * p ≤ (T.card : ℝ) :=
      (le_mul_of_one_le_left hpos.le (by simp : (1 : ℝ) ≤ D + (1 : ℝ))).trans bound
    have h2 : (P.totalDegree : ℝ) * (δ * p) ≤ (T.card : ℝ) := by
      apply le_trans _ bound
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ_of_le hd) hpos.le
    obtain ⟨F, hf, df, B, hb, hB, hv⟩ := rich_factor hpos P hP T h1 h2 hz
    have hb' := hb.trans ht
    have h3 := hm p hpM F hf (df.trans hd) B (subarc hA (hb'.trans hs)) hB hv
    exact ⟨F, hf, h3, B, hb', hB, hv⟩
  by_cases small : (A.card : ℝ) ≤ ε * p
  · refine ⟨1, one_ne_zero, by simp, ?_⟩
    exact le_trans (Nat.cast_le.mpr (Finset.card_filter_le _ _)) small
  obtain ⟨F, hf, df, B, hb, hB, hv⟩ := findCurve A (Finset.Subset.refl _) (le_of_not_ge small)
  refine ⟨F, hf.ne_zero, df, ?_⟩
  by_contra! hoff
  let R := A.filter fun x => eval x F ≠ 0
  have hr : R ⊆ A := Finset.filter_subset _ _
  obtain ⟨G, hg, dg, C, hc, hC, hw⟩ := findCurve R hr hoff.le
  have fresh : ∀ x ∈ C, eval x F ≠ 0 := fun _ hx => (Finset.mem_filter.mp (hc hx)).2
  have dis : Disjoint B C :=
    Finset.disjoint_left.mpr fun x hx hy => fresh x hy (hv x hx)
  have dist : ¬ Associated F G := by
    intro ha
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < C.card by exact_mod_cast hpos.trans_le hC)
    obtain ⟨Q, hq⟩ := ha.symm.dvd
    exact fresh x hx (by rw [hq, eval_mul, hw x hx, zero_mul])
  have hc' := hc.trans hr
  exact hl p hpL F G hf hg df dg dist B C dis (subarc hA hb) (subarc hA hc') hB hC hv hw
    (subarc hA (Finset.union_subset hb hc'))

end OMA.R_Green68_green_68_R2
