import OMAStatements.S_e_frac_matching_local
import Mathlib

namespace OMA.S_e_frac_matching_local

/-! ### Section 1: Weak LP Duality & 2-Approximation -/

lemma load_nonneg {n : ℕ} {G : SimpleGraph (Fin n)} {x : Fin n → Fin n → ℝ}
    (hx : IsFracMatching G x) (u : Fin n) : 0 ≤ load x u :=
  Finset.sum_nonneg (fun v _ => hx.1 u v)

lemma weak_duality_vertexCover {n : ℕ} (G : SimpleGraph (Fin n))
    (y : Fin n → Fin n → ℝ) (C : Finset (Fin n))
    (hy : IsFracMatching G y) (hC : IsVertexCover G C) :
    matchingSize y ≤ (C.card : ℝ) := by
  -- each edge weight is charged to a covering endpoint
  have h1 : ∑ u, ∑ v, y u v ≤
      ∑ u, ∑ v, ((if u ∈ C then y u v else 0) + if v ∈ C then y v u else 0) :=
    Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => by
      rw [hy.2.1 v u]
      by_cases h : G.Adj u v
      · rcases hC u v h with h | h <;> split_ifs <;> linarith [hy.1 u v]
      · simp [hy.2.2.1 u v h]
  have h2 : ∑ u, ∑ v, (if u ∈ C then y u v else 0) ≤ C.card := by
    calc _ ≤ ∑ u, if u ∈ C then (1 : ℝ) else 0 :=
          Finset.sum_le_sum fun u _ => by split_ifs; exacts [hy.2.2.2 u, by simp]
      _ = C.card := by simp
  have h3 := h2
  rw [Finset.sum_comm] at h3
  simp only [Finset.sum_add_distrib] at h1
  unfold matchingSize load
  linarith

lemma maximal_two_approx {n : ℕ} (G : SimpleGraph (Fin n)) (x y : Fin n → Fin n → ℝ)
    (hx : IsMaximalFracMatching G x) (hy : IsFracMatching G y) :
    matchingSize y ≤ 2 * matchingSize x := by
  -- the saturated vertices form a vertex cover
  have h1 := weak_duality_vertexCover G y (Finset.univ.filter (load x · = 1)) hy
    fun u v h => by simpa using hx.2 u v h
  rw [Finset.natCast_card_filter] at h1
  have h2 : ∑ u, (if load x u = 1 then (1 : ℝ) else 0) ≤ ∑ u, load x u :=
    Finset.sum_le_sum fun u _ => by split_ifs <;> linarith [load_nonneg hx.1 u]
  unfold matchingSize at h1 ⊢
  linarith

/-! ### Section 2: Bipartite proportional proposals -/

lemma mem_nbrList_iff {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) :
    v ∈ nbrList G u ↔ G.Adj u v := by
  simp [nbrList]

lemma prop_zero {n : ℕ} {G : SimpleGraph (Fin n)} {col : Fin n → Bool}
    {x : Fin n → Fin n → ℝ} {t : ℕ} {a b : Fin n} (h : ¬G.Adj a b) :
    bipProp G col x t a b = 0 := by
  unfold bipProp
  split_ifs with hc
  · exact (h ((mem_nbrList_iff G a b).1 (List.mem_of_getElem? hc.2))).elim
  · rfl

lemma scale_spec {n : ℕ} {G : SimpleGraph (Fin n)} (col : Fin n → Bool)
    {x : Fin n → Fin n → ℝ} (hx : IsFracMatching G x) (t : ℕ) (v : Fin n) :
    0 ≤ bipScale G col x t v ∧ bipScale G col x t v ≤ 1 ∧
      bipScale G col x t v * bipInProp G col x t v ≤ 1 - load x v ∧
      (bipScale G col x t v = 1 ∨
        bipScale G col x t v * bipInProp G col x t v = 1 - load x v) := by
  have := hx.2.2.2 v
  unfold bipScale
  split_ifs with h
  · exact ⟨zero_le_one, le_rfl, by linarith, .inl rfl⟩
  · rw [not_le] at h
    have h0 : 0 < bipInProp G col x t v := by linarith
    rw [div_mul_cancel₀ _ h0.ne']
    exact ⟨div_nonneg (by linarith) h0.le, (div_le_one h0).2 h.le, le_rfl, .inr rfl⟩

lemma term_nonneg {n : ℕ} {G : SimpleGraph (Fin n)} (col : Fin n → Bool)
    {x : Fin n → Fin n → ℝ} (hx : IsFracMatching G x) (t : ℕ) (u v : Fin n) :
    0 ≤ bipScale G col x t v * bipProp G col x t u v :=
  mul_nonneg (scale_spec col hx t v).1 (by unfold bipProp; split_ifs <;> linarith [hx.2.2.2 u])

lemma black_sum {n : ℕ} {G : SimpleGraph (Fin n)} {col : Fin n → Bool}
    {x : Fin n → Fin n → ℝ} {t : ℕ} {u v₀ : Fin n} {f : Fin n → ℝ}
    (h : (nbrList G u)[t]? = some v₀) (hu : col u = false) :
    ∑ v, f v * bipProp G col x t u v = f v₀ * (1 - load x u) := by
  simp [bipProp, h, hu, mul_ite]

lemma load_black {n : ℕ} {G : SimpleGraph (Fin n)} {col : Fin n → Bool}
    (hcol : IsBipartiteColoring G col) (t : ℕ) (x : Fin n → Fin n → ℝ) {u : Fin n}
    (hu : col u = false) :
    load (bipStep G col t x) u =
      load x u + ∑ v, bipScale G col x t v * bipProp G col x t u v := by
  unfold load bipStep
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  cases hv : col v
  · simp [hu, prop_zero fun h => hcol u v h (hu.trans hv.symm)]
  · simp [hu]

lemma load_white {n : ℕ} {G : SimpleGraph (Fin n)} {col : Fin n → Bool}
    (t : ℕ) (x : Fin n → Fin n → ℝ) {v : Fin n} (hv : col v = true) :
    load (bipStep G col t x) v =
      load x v + bipScale G col x t v * bipInProp G col x t v := by
  unfold load bipStep bipInProp
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  cases hu : col u <;> simp [hv, hu, bipProp]

lemma bipStep_isFracMatching {n : ℕ} {G : SimpleGraph (Fin n)} {col : Fin n → Bool}
    (hcol : IsBipartiteColoring G col) (t : ℕ) {x : Fin n → Fin n → ℝ}
    (hx : IsFracMatching G x) :
    (∀ u v, x u v ≤ bipStep G col t x u v) ∧ IsFracMatching G (bipStep G col t x) := by
  have hm : ∀ u v, x u v ≤ bipStep G col t x u v := fun u v => by
    unfold bipStep
    split_ifs <;> linarith [term_nonneg col hx t u v, term_nonneg col hx t v u]
  refine ⟨hm, fun u v => (hx.1 u v).trans (hm u v), fun u v => ?_, fun u v h => ?_, fun w => ?_⟩
  · unfold bipStep
    cases col u <;> cases col v <;> simp [hx.2.1 u v]
  · unfold bipStep
    split_ifs <;> simp [hx.2.2.1 u v h, prop_zero h, prop_zero fun h' => h h'.symm]
  · cases hw : col w
    · rw [load_black hcol t x hw]
      rcases h : (nbrList G w)[t]? with _ | v₀
      · simp [bipProp, h, hx.2.2.2 w]
      · rw [black_sum h hw]
        nlinarith [(scale_spec col hx t v₀).2.1, hx.2.2.2 w]
    · rw [load_white t x hw]
      linarith [(scale_spec col hx t w).2.2.1]

lemma bipRun_isFracMatching {n : ℕ} (G : SimpleGraph (Fin n)) (col : Fin n → Bool)
    (hcol : IsBipartiteColoring G col) : ∀ t, IsFracMatching G (bipRun G col t)
  | 0 => by simp [IsFracMatching, bipRun, load]
  | t + 1 => (bipStep_isFracMatching hcol t (bipRun_isFracMatching G col hcol t)).2

lemma bipRun_mono_step {n : ℕ} (G : SimpleGraph (Fin n)) (col : Fin n → Bool)
    (hcol : IsBipartiteColoring G col) (t : ℕ) :
    ∀ u v, bipRun G col t u v ≤ bipRun G col (t + 1) u v :=
  (bipStep_isFracMatching hcol t (bipRun_isFracMatching G col hcol t)).1

lemma bipRun_load_mono {n : ℕ} (G : SimpleGraph (Fin n)) (col : Fin n → Bool)
    (hcol : IsBipartiteColoring G col) {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) (u : Fin n) :
    load (bipRun G col t₁) u ≤ load (bipRun G col t₂) u := by
  induction hle with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (Finset.sum_le_sum fun v _ => bipRun_mono_step G col hcol _ u v)

lemma saturate {n : ℕ} {G : SimpleGraph (Fin n)} {col : Fin n → Bool}
    (hcol : IsBipartiteColoring G col) {t : ℕ} {u v : Fin n} (hu : col u = false)
    (hv : col v = true) (h : (nbrList G u)[t]? = some v) :
    load (bipRun G col (t + 1)) u = 1 ∨ load (bipRun G col (t + 1)) v = 1 := by
  simp only [bipRun]
  rw [load_black hcol t _ hu, black_sum h hu, load_white t _ hv]
  exact (scale_spec col (bipRun_isFracMatching G col hcol t) t v).2.2.2.imp
    (fun h => by rw [h]; ring) fun h => by linarith

lemma bipRun_maximal {n : ℕ} (G : SimpleGraph (Fin n)) (col : Fin n → Bool)
    (hcol : IsBipartiteColoring G col) (Δ : ℕ)
    (hdeg : ∀ u : Fin n, col u = false → vdeg G u ≤ Δ) :
    IsMaximalFracMatching G (bipRun G col Δ) := by
  have hc := (bipRun_isFracMatching G col hcol Δ).2.2.2
  -- an edge from a black vertex is handled at the phase of its port
  have key : ∀ u v, G.Adj u v → col u = false →
      load (bipRun G col Δ) u = 1 ∨ load (bipRun G col Δ) v = 1 := by
    intro u v huv hu
    obtain ⟨t, ht, hv⟩ := List.mem_iff_getElem.1 ((mem_nbrList_iff G u v).2 huv)
    have : (nbrList G u).length = vdeg G u := Finset.length_sort _
    have hm := bipRun_load_mono G col hcol (show t + 1 ≤ Δ by have := hdeg u hu; omega)
    exact (saturate hcol hu (by simpa [hu] using hcol u v huv)
      (List.getElem?_eq_some_iff.2 ⟨ht, hv⟩)).imp
      (fun h => by linarith [hm u, hc u]) fun h => by linarith [hm v, hc v]
  refine ⟨bipRun_isFracMatching G col hcol Δ, fun u v huv => ?_⟩
  cases hu : col u
  · exact key u v huv hu
  · exact (key v u huv.symm (by simpa [hu] using (hcol u v huv).symm)).symm

/-! ### Section 3: Exact `2t`-Hop LOCALity Theorem -/

lemma agree_split {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)} {col₁ col₂ : Fin n → Bool}
    {k : ℕ} {w : Fin n} (h : AgreeUpTo G₁ G₂ col₁ col₂ (k + 1) w) :
    (col₁ w = col₂ w ∧ ∀ z, (G₁.Adj w z ↔ G₂.Adj w z)) ∧
      ∀ z, G₁.Adj w z → AgreeUpTo G₁ G₂ col₁ col₂ k z := by
  rw [AgreeUpTo, AgreeUpTo] at h
  exact h

lemma agree_succ {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)} {col₁ col₂ : Fin n → Bool} :
    ∀ {k : ℕ} {w : Fin n}, AgreeUpTo G₁ G₂ col₁ col₂ (k + 1) w →
      AgreeUpTo G₁ G₂ col₁ col₂ k w
  | 0, _, h => by rw [AgreeUpTo] at h; exact h.1
  | _ + 1, _, h => by
      rw [AgreeUpTo] at h ⊢
      exact ⟨h.1, fun z hz => agree_succ (h.2 z hz)⟩

lemma nbrList_eq {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)} {u : Fin n}
    (h : ∀ z, (G₁.Adj u z ↔ G₂.Adj u z)) : nbrList G₁ u = nbrList G₂ u := by
  unfold nbrList
  congr 1
  ext
  simp [h]

lemma bipRun_local {n : ℕ} (G₁ G₂ : SimpleGraph (Fin n)) (col₁ col₂ : Fin n → Bool)
    (hcol₁ : IsBipartiteColoring G₁ col₁) (hcol₂ : IsBipartiteColoring G₂ col₂) :
    ∀ (t : ℕ) (u v : Fin n),
      AgreeUpTo G₁ G₂ col₁ col₂ (2 * t) u →
      AgreeUpTo G₁ G₂ col₁ col₂ (2 * t) v →
      bipRun G₁ col₁ t u v = bipRun G₂ col₂ t u v
  | 0, _, _, _, _ => rfl
  | t + 1, a, b, ha, hb => by
      have ih := bipRun_local G₁ G₂ col₁ col₂ hcol₁ hcol₂ t
      have hx₁ := bipRun_isFracMatching G₁ col₁ hcol₁ t
      have hx₂ := bipRun_isFracMatching G₂ col₂ hcol₂ t
      rw [mul_add_one] at ha hb
      have hload : ∀ w, AgreeUpTo G₁ G₂ col₁ col₂ (2 * t + 1) w →
          load (bipRun G₁ col₁ t) w = load (bipRun G₂ col₂ t) w := fun w hw =>
        Finset.sum_congr rfl fun z _ => by
          by_cases h : G₁.Adj w z
          · exact ih w z (agree_succ hw) ((agree_split hw).2 z h)
          · rw [hx₁.2.2.1 w z h, hx₂.2.2.1 w z (mt ((agree_split hw).1.2 z).2 h)]
      have hprop : ∀ p q, AgreeUpTo G₁ G₂ col₁ col₂ (2 * t + 1) p →
          bipProp G₁ col₁ (bipRun G₁ col₁ t) t p q =
            bipProp G₂ col₂ (bipRun G₂ col₂ t) t p q := fun p q hp => by
        unfold bipProp
        rw [(agree_split hp).1.1, nbrList_eq (agree_split hp).1.2, hload p hp]
      have hscale : ∀ w, AgreeUpTo G₁ G₂ col₁ col₂ (2 * t + 2) w →
          bipScale G₁ col₁ (bipRun G₁ col₁ t) t w =
            bipScale G₂ col₂ (bipRun G₂ col₂ t) t w := fun w hw => by
        have : bipInProp G₁ col₁ (bipRun G₁ col₁ t) t w =
            bipInProp G₂ col₂ (bipRun G₂ col₂ t) t w :=
          Finset.sum_congr rfl fun z _ => by
            by_cases h : G₁.Adj w z
            · exact hprop z w ((agree_split hw).2 z h)
            · rw [prop_zero fun h' => h h'.symm,
                prop_zero fun h' => h (((agree_split hw).1.2 z).2 h'.symm)]
        unfold bipScale
        rw [this, hload w (agree_succ hw)]
      simp only [bipRun, bipStep]
      rw [(agree_split ha).1.1, (agree_split hb).1.1,
        ih a b (agree_succ (agree_succ ha)) (agree_succ (agree_succ hb)),
        hscale a ha, hscale b hb, hprop a b (agree_succ ha), hprop b a (agree_succ hb)]

/-! ### Section 4: `0`-Round Optimality on `Δ`-Regular Graphs -/

lemma uniformFrac_regular_optimal {n Δ : ℕ} (G : SimpleGraph (Fin n))
    (hΔ : 0 < Δ) (hreg : ∀ u : Fin n, vdeg G u = Δ) :
    IsMaximalFracMatching G (uniformFrac G Δ) ∧
    matchingSize (uniformFrac G Δ) = (n : ℝ) / 2 ∧
    ∀ y : Fin n → Fin n → ℝ, IsFracMatching G y →
      matchingSize y ≤ matchingSize (uniformFrac G Δ) := by
  classical
  have hload : ∀ u, load (uniformFrac G Δ) u = 1 := fun u => by
    have h := hreg u
    unfold vdeg at h
    unfold load uniformFrac
    rw [← Finset.sum_filter, Finset.sum_const, h, nsmul_eq_mul]
    exact mul_one_div_cancel (Nat.cast_ne_zero.2 hΔ.ne')
  have hsize : matchingSize (uniformFrac G Δ) = (n : ℝ) / 2 := by simp [matchingSize, hload]
  refine ⟨⟨⟨fun u v => ?_, fun u v => ?_, fun u v h => by simp [uniformFrac, h],
    fun u => (hload u).le⟩, fun u _ _ => .inl (hload u)⟩, hsize, fun y hy => ?_⟩
  · unfold uniformFrac
    split_ifs <;> positivity
  · unfold uniformFrac
    rw [G.adj_comm]
  · rw [hsize, matchingSize]
    have := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) => hy.2.2.2 u
    simp at this
    linarith

end OMA.S_e_frac_matching_local

theorem OMA.solution :
    type_of% @OMA.S_e_frac_matching_local.main :=
  ⟨fun _ => OMA.S_e_frac_matching_local.weak_duality_vertexCover,
    fun _ => OMA.S_e_frac_matching_local.maximal_two_approx,
    fun _ G col h => ⟨OMA.S_e_frac_matching_local.bipRun_isFracMatching G col h,
      OMA.S_e_frac_matching_local.bipRun_mono_step G col h,
      OMA.S_e_frac_matching_local.bipRun_maximal G col h⟩,
    fun _ => OMA.S_e_frac_matching_local.bipRun_local,
    fun _ _ => OMA.S_e_frac_matching_local.uniformFrac_regular_optimal⟩
