import OMAStatements.S_mo_384591
import Mathlib

-- Credit: @pankajarm

namespace OMA.X384591

open OMA.S_mo_384591

abbrev rem (s : Finset (ℕ × ℕ)) (c : ℕ × ℕ) : Prop := (c.1 + 1, c.2) ∉ s ∧ (c.1, c.2 + 1) ∉ s

def CF : ℕ → Finset (ℕ × ℕ) → ℕ
  | 0, s => if s = ∅ then 1 else 0
  | k + 1, s => ∑ c ∈ s.filter (rem s), CF k (s.erase c)

theorem le_cases (c d : ℕ × ℕ) (h : c ≤ d) (hne : d ≠ c) :
    (c.1 + 1, c.2) ≤ d ∨ (c.1, c.2 + 1) ≤ d := by
  obtain ⟨h1, h2⟩ := h
  rcases Nat.lt_or_ge c.1 d.1 with h3 | h3
  · left; exact ⟨h3, h2⟩
  · right
    refine ⟨h1, ?_⟩
    show c.2 + 1 ≤ d.2
    by_contra h4
    apply hne
    exact Prod.ext (le_antisymm h3 h1) (by omega)

theorem erase_lower (μ : YoungDiagram) (c : ℕ × ℕ) (hc : rem μ.cells c) :
    IsLowerSet ((μ.cells.erase c : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
  refine fun d e hed hd => ?_
  simp only [Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff] at hd ⊢
  refine ⟨μ.isLowerSet hed hd.1, ?_⟩
  rintro rfl
  rcases le_cases e d hed hd.2 with h | h
  · exact hc.1 (μ.isLowerSet h hd.1)
  · exact hc.2 (μ.isLowerSet h hd.1)

def eraseC (μ : YoungDiagram) (c : ℕ × ℕ) (hc : rem μ.cells c) : YoungDiagram :=
  ⟨μ.cells.erase c, erase_lower μ c hc⟩

theorem covby_of_rem (μ : YoungDiagram) (c : ℕ × ℕ) (hm : c ∈ μ.cells) (hc : rem μ.cells c) :
    eraseC μ c hc ⋖ μ := by
  have hlt : eraseC μ c hc < μ := by
    rw [← YoungDiagram.cells_ssubset_iff]
    exact Finset.erase_ssubset hm
  refine ⟨hlt, fun κ h1 h2 => ?_⟩
  rw [← YoungDiagram.cells_ssubset_iff] at h1 h2
  have a1 := Finset.card_lt_card h1
  have a2 := Finset.card_lt_card h2
  have a3 := Finset.card_erase_of_mem hm
  change (μ.cells.erase c).card < κ.cells.card at a1
  have : 0 < μ.cells.card := Finset.card_pos.2 ⟨c, hm⟩
  omega

theorem rem_of_covby (ν μ : YoungDiagram) (h : ν ⋖ μ) :
    ∃ c ∈ μ.cells, ∃ hc : rem μ.cells c, ν = eraseC μ c hc := by
  have hss : ν.cells ⊂ μ.cells := YoungDiagram.cells_ssubset_iff.2 h.lt
  have hne : (μ.cells \ ν.cells).Nonempty := Finset.sdiff_nonempty.2 (fun h' => hss.2 h')
  obtain ⟨c, hc, hmax⟩ := Finset.exists_max_image (μ.cells \ ν.cells) (fun c => c.1 + c.2) hne
  rw [Finset.mem_sdiff] at hc
  have key : ∀ d ∈ μ.cells, c ≤ d → d ≠ c → False := by
    intro d hd hcd hdc
    by_cases hdn : d ∈ ν.cells
    · exact hc.2 (ν.isLowerSet hcd hdn)
    · have := hmax d (Finset.mem_sdiff.2 ⟨hd, hdn⟩)
      obtain ⟨h1, h2⟩ := hcd
      apply hdc
      exact Prod.ext (by change c.1 ≤ d.1 at h1; omega) (by change c.2 ≤ d.2 at h2; omega)
  have hr : rem μ.cells c := by
    refine ⟨fun h' => key _ h' ⟨by simp, le_refl _⟩ (by simp [Prod.ext_iff]), fun h' =>
      key _ h' ⟨le_refl _, by simp⟩ (by simp [Prod.ext_iff])⟩
  refine ⟨c, hc.1, hr, ?_⟩
  have hle : ν ≤ eraseC μ c hr := by
    rw [← YoungDiagram.cells_subset_iff]
    intro d hd
    exact Finset.mem_erase.2 ⟨fun e => hc.2 (e ▸ hd), hss.1 hd⟩
  rcases hle.lt_or_eq with hl | he
  · exact absurd (covby_of_rem μ c hc.1 hr).lt (h.2 hl)
  · exact he


def Ch (k : ℕ) (μ : YoungDiagram) : Type :=
  {c : Fin (k + 1) → YoungDiagram //
    c 0 = ⊥ ∧ c (Fin.last k) = μ ∧ ∀ i : Fin k, c i.castSucc ⋖ c i.succ}

def corners (μ : YoungDiagram) : Finset (ℕ × ℕ) := μ.cells.filter (rem μ.cells)

theorem mem_corners {μ : YoungDiagram} {c : ℕ × ℕ} : c ∈ corners μ ↔ c ∈ μ.cells ∧ rem μ.cells c :=
  Finset.mem_filter

noncomputable def lastCorner {k : ℕ} {μ : YoungDiagram} (c : Ch (k + 1) μ) :
    {c : ℕ × ℕ // c ∈ corners μ} :=
  have h : c.1 (Fin.last k).castSucc ⋖ μ := by
    have := c.2.2.2 (Fin.last k)
    rwa [Fin.succ_last, c.2.2.1] at this
  ⟨Classical.choose (rem_of_covby _ _ h),
    mem_corners.2 ⟨(Classical.choose_spec (rem_of_covby _ _ h)).1,
      (Classical.choose_spec (rem_of_covby _ _ h)).2.1⟩⟩

theorem lastCorner_spec {k : ℕ} {μ : YoungDiagram} (c : Ch (k + 1) μ) :
    c.1 (Fin.last k).castSucc = eraseC μ (lastCorner c).1 (mem_corners.1 (lastCorner c).2).2 := by
  have h : c.1 (Fin.last k).castSucc ⋖ μ := by
    have := c.2.2.2 (Fin.last k)
    rwa [Fin.succ_last, c.2.2.1] at this
  obtain ⟨_, _, h3⟩ := Classical.choose_spec (rem_of_covby _ _ h)
  exact h3

theorem eraseC_inj {μ : YoungDiagram} {c d : ℕ × ℕ} (hc : c ∈ μ.cells) (hd : d ∈ μ.cells)
    (h1 : rem μ.cells c) (h2 : rem μ.cells d) (h : eraseC μ c h1 = eraseC μ d h2) : c = d := by
  have := congrArg YoungDiagram.cells h
  simp only [eraseC] at this
  by_contra hne
  have : d ∈ μ.cells.erase c := Finset.mem_erase.2 ⟨fun e => hne e.symm, hd⟩
  rw [‹μ.cells.erase c = μ.cells.erase d›] at this
  simp at this

noncomputable def chEquiv (k : ℕ) (μ : YoungDiagram) :
    Ch (k + 1) μ ≃ Σ c : {c : ℕ × ℕ // c ∈ corners μ},
      Ch k (eraseC μ c.1 (mem_corners.1 c.2).2) where
  toFun c := ⟨lastCorner c, ⟨Fin.init c.1, by
    refine ⟨?_, ?_, fun i => ?_⟩
    · simpa [Fin.init] using c.2.1
    · rw [← lastCorner_spec c]; rfl
    · have := c.2.2.2 i.castSucc
      simpa [Fin.init] using this⟩⟩
  invFun p := ⟨Fin.snoc p.2.1 μ, by
    refine ⟨?_, ?_, fun i => ?_⟩
    · have := p.2.2.1
      rw [show (0 : Fin (k + 2)) = (0 : Fin (k + 1)).castSucc from rfl, Fin.snoc_castSucc]
      exact this
    · simp
    · by_cases hi : i = Fin.last k
      · subst hi
        rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc, p.2.2.2.1]
        exact covby_of_rem μ _ (mem_corners.1 p.1.2).1 _
      · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hi
        have e : j.castSucc.succ = j.succ.castSucc := by ext; simp
        rw [e, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact p.2.2.2.2 j⟩
  left_inv c := by
    apply Subtype.ext
    simp only
    conv_rhs => rw [← Fin.snoc_init_self c.1]
    rw [c.2.2.1]
  right_inv p := by
    obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := p
    apply Sigma.subtype_ext
    · apply Subtype.ext
      simp only
      symm
      apply eraseC_inj (mem_corners.1 hc).1 (mem_corners.1 (lastCorner _).2).1 (mem_corners.1 hc).2
        (mem_corners.1 (lastCorner _).2).2
      refine Eq.trans ?_ (lastCorner_spec _)
      change _ = Fin.snoc (α := fun _ => YoungDiagram) d μ (Fin.last k).castSucc
      rw [Fin.snoc_castSucc, hd.2.1]
    · simp


theorem ch_count (k : ℕ) : ∀ μ : YoungDiagram, Finite (Ch k μ) ∧ Nat.card (Ch k μ) = CF k μ.cells := by
  induction k with
  | zero =>
    intro μ
    by_cases hμ : μ = ⊥
    · subst hμ
      have : Unique (Ch 0 ⊥) := ⟨⟨⟨fun _ => ⊥, rfl, rfl, fun i => i.elim0⟩⟩, fun c => by
        apply Subtype.ext; funext i; rw [Fin.fin_one_eq_zero i]; exact c.2.1⟩
      refine ⟨inferInstance, ?_⟩
      rw [Nat.card_unique]; simp [CF]
    · have : IsEmpty (Ch 0 μ) := ⟨fun c => hμ (c.2.2.1.symm.trans c.2.1)⟩
      refine ⟨inferInstance, ?_⟩
      rw [Nat.card_of_isEmpty]
      have : μ.cells ≠ ∅ := by
        intro h; apply hμ; ext x; simp [← YoungDiagram.mem_cells, h]
      simp [CF, this]
  | succ k ih =>
    intro μ
    have : ∀ c : {c : ℕ × ℕ // c ∈ corners μ}, Finite (Ch k (eraseC μ c.1 (mem_corners.1 c.2).2)) :=
      fun c => (ih _).1
    refine ⟨Finite.of_equiv _ (chEquiv k μ).symm, ?_⟩
    rw [Nat.card_congr (chEquiv k μ), Nat.card_sigma]
    simp only [fun c : {c : ℕ × ℕ // c ∈ corners μ} => (ih (eraseC μ c.1 (mem_corners.1 c.2).2)).2]
    exact Finset.sum_coe_sort (corners μ) (fun c => CF k (μ.cells.erase c))

theorem dim_eq (μ : YoungDiagram) : dim μ = CF μ.card μ.cells := (ch_count μ.card μ).2


theorem card_cellsOfRowLens (w : List ℕ) : (YoungDiagram.cellsOfRowLens w).card = w.sum := by
  induction w with
  | nil => simp [YoungDiagram.cellsOfRowLens]
  | cons a w ih =>
    rw [YoungDiagram.cellsOfRowLens, Finset.card_union_of_disjoint, Finset.card_map, ih,
      Finset.card_product]
    · simp
    · rw [Finset.disjoint_left]
      rintro ⟨i, j⟩ h1 h2
      simp only [Finset.mem_product, Finset.mem_singleton] at h1
      simp only [Finset.mem_map, Function.Embedding.coe_prodMap] at h2
      obtain ⟨⟨x, y⟩, _, hx⟩ := h2
      simp only [Prod.map, Prod.mk.injEq] at hx
      have : i = 0 := h1.1
      have : x.succ = i := hx.1
      omega

def pl : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, n, _ => if n = 0 then [[]] else []
  | f + 1, n, m => if n = 0 then [[]] else
      (List.range m).flatMap (fun a => if a + 1 ≤ n then (pl f (n - (a + 1)) (a + 1)).map ((a + 1) :: ·) else [])

theorem pl_complete (f : ℕ) : ∀ (n m : ℕ) (l : List ℕ), l.Pairwise (· ≥ ·) → (∀ x ∈ l, 0 < x) →
    l.sum = n → (∀ x ∈ l, x ≤ m) → n ≤ f → l ∈ pl f n m := by
  induction f with
  | zero =>
    intro n m l _ hp hs _ hf
    have hn : n = 0 := by omega
    subst hn
    cases l with
    | nil => simp [pl]
    | cons a t =>
      have := hp a (by simp)
      simp at hs; omega
  | succ f ih =>
    intro n m l hl hp hs hm hf
    cases l with
    | nil => simp at hs; subst hs; simp [pl]
    | cons a t =>
      have ha := hp a (by simp)
      simp only [List.sum_cons] at hs
      have hn : n ≠ 0 := by omega
      simp only [pl, hn, if_false, List.mem_flatMap, List.mem_range]
      refine ⟨a - 1, by have := hm a (by simp); omega, ?_⟩
      rw [if_pos (by omega)]
      rw [List.pairwise_cons] at hl
      refine List.mem_map.2 ⟨t, ih _ _ t hl.2 (fun x hx => hp x (by simp [hx])) (by omega)
        (fun x hx => by have := hl.1 x hx; omega) (by omega), by congr 1; omega⟩


def S : Finset (List ℕ) := (pl 10 10 10).toFinset

theorem S_prop : ∀ l ∈ S, l.Pairwise (· ≥ ·) ∧ (∀ x ∈ l, 0 < x) ∧
    (YoungDiagram.cellsOfRowLens l).card = 10 := by decide

def hookL (s : Finset (ℕ × ℕ)) (b : ℕ × ℕ) : ℕ :=
  (s.filter fun c => (c.1 = b.1 ∧ b.2 ≤ c.2) ∨ (c.2 = b.2 ∧ b.1 ≤ c.1)).card

noncomputable def hookPolyS (s : Finset (ℕ × ℕ)) : Polynomial ℚ :=
  ∏ b ∈ s, (Polynomial.C ((hookL s b : ℚ) ^ 2) - Polynomial.X)

noncomputable def gS (l : List ℕ) : Polynomial ℚ :=
  Polynomial.C (((CF 10 (YoungDiagram.cellsOfRowLens l) : ℚ) ^ 2) / (Nat.factorial 10 : ℚ)) *
    hookPolyS (YoungDiagram.cellsOfRowLens l)

theorem cells_rowLens (μ : YoungDiagram) : μ.cells = YoungDiagram.cellsOfRowLens μ.rowLens :=
  (congrArg YoungDiagram.cells (YoungDiagram.ofRowLens_to_rowLens_eq_self (μ := μ))).symm

theorem rowLens_mem (μ : YoungDiagram) (h : μ.card = 10) : μ.rowLens ∈ S := by
  have hs : μ.rowLens.sum = 10 := by
    rw [← card_cellsOfRowLens, ← cells_rowLens]; exact h
  rw [S, List.mem_toFinset]
  exact pl_complete 10 10 10 _ μ.rowLens_sorted.pairwise μ.pos_of_mem_rowLens hs
    (fun x hx => hs ▸ List.le_sum_of_mem hx) le_rfl

theorem pe_eq : plancherelExpectation 10 = ∑ l ∈ S, gS l := by
  unfold plancherelExpectation
  rw [finsum_eq_of_bijective (fun μ : {μ : YoungDiagram // μ.card = 10} =>
      (⟨μ.1.rowLens, rowLens_mem μ.1 μ.2⟩ : {l // l ∈ S})) ⟨?_, ?_⟩
      (g := fun l : {l // l ∈ S} => gS l.1) ?_, finsum_eq_sum_of_fintype,
    Finset.sum_coe_sort S gS]
  · intro μ ν h
    have := congrArg Subtype.val h
    exact Subtype.ext (YoungDiagram.equivListRowLens.injective (Subtype.ext this))
  · rintro ⟨l, hl⟩
    obtain ⟨h1, h2, h3⟩ := S_prop l hl
    refine ⟨⟨YoungDiagram.ofRowLens l h1.sortedGE, h3⟩, ?_⟩
    exact Subtype.ext (YoungDiagram.rowLens_ofRowLens_eq_self (hw := h1.sortedGE) h2)
  · rintro ⟨μ, hμ⟩
    simp only [gS]
    rw [dim_eq, ← cells_rowLens, hμ]
    rfl


theorem mprod_le (x : ℝ) (z : ℂ) (hz : z.re = x) (s : Multiset ℝ) :
    |(s.map (fun r => x - r)).prod| ≤ ‖(s.map (fun r : ℝ => z - Complex.ofReal r)).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, abs_mul, norm_mul]
    have h1 : |x - a| ≤ ‖z - (a : ℂ)‖ := by
      have := Complex.abs_re_le_norm (z - (a : ℂ))
      simpa [hz] using this
    exact mul_le_mul h1 ih (abs_nonneg _) (norm_nonneg _)

theorem splits_le (f : Polynomial ℝ) (hf : f.Splits) (x : ℝ) (z : ℂ) (hz : z.re = x) :
    |f.eval x| ≤ ‖(f.map Complex.ofRealHom).eval z‖ := by
  rw [hf.eval_eq_prod_roots]
  conv_rhs => rw [hf.eq_prod_roots]
  simp [Polynomial.map_multiset_prod, Polynomial.eval_multiset_prod, Multiset.map_map, abs_mul]
  exact mul_le_mul_of_nonneg_left (mprod_le x z hz _) (abs_nonneg _)

theorem eval_pe (K : Type) [Field K] [CharZero K] (z : K) :
    ((plancherelExpectation 10).map (algebraMap ℚ K)).eval z =
      ∑ l ∈ S, ((CF 10 (YoungDiagram.cellsOfRowLens l) : K) ^ 2 / (Nat.factorial 10 : K)) *
        ∏ b ∈ YoungDiagram.cellsOfRowLens l, ((hookL (YoungDiagram.cellsOfRowLens l) b : K) ^ 2 - z) := by
  rw [pe_eq]
  simp [gS, hookPolyS, Polynomial.map_sum, Polynomial.eval_finset_sum, Polynomial.eval_prod,
    Polynomial.map_prod]

def termG (s : Finset (ℕ × ℕ)) : GaussianInt :=
  ((CF 10 s : ℤ) ^ 2 : GaussianInt) * ∏ b ∈ s, (⟨10 * (hookL s b : ℤ) ^ 2 - 65, -7⟩ : GaussianInt)

def termR (s : Finset (ℕ × ℕ)) : ℤ :=
  (CF 10 s : ℤ) ^ 2 * ∏ b ∈ s, (2 * (hookL s b : ℤ) ^ 2 - 13)

set_option maxRecDepth 100000 in
theorem sumG : ∑ l ∈ S, termG (YoungDiagram.cellsOfRowLens l) =
    ⟨-22424055221206040371200, 129954072410946846720000⟩ := by decide +kernel

set_option maxRecDepth 100000 in
theorem sumR : ∑ l ∈ S, termR (YoungDiagram.cellsOfRowLens l) = 117923245403040000 := by
  decide +kernel


theorem termC (s : Finset (ℕ × ℕ)) (hs : s.card = 10) :
    ((CF 10 s : ℂ) ^ 2 / (Nat.factorial 10 : ℂ)) *
      ∏ b ∈ s, ((hookL s b : ℂ) ^ 2 - (13 / 2 + 7 / 10 * Complex.I)) =
      GaussianInt.toComplex (termG s) / ((Nat.factorial 10 : ℂ) * 10 ^ 10) := by
  have h1 : ∀ b ∈ s, GaussianInt.toComplex (⟨10 * (hookL s b : ℤ) ^ 2 - 65, -7⟩ : GaussianInt) =
      10 * ((hookL s b : ℂ) ^ 2 - (13 / 2 + 7 / 10 * Complex.I)) := by
    intro b _
    rw [GaussianInt.toComplex_def']
    push_cast
    ring
  have e : GaussianInt.toComplex (termG s) = (CF 10 s : ℂ) ^ 2 *
      (10 ^ 10 * ∏ b ∈ s, ((hookL s b : ℂ) ^ 2 - (13 / 2 + 7 / 10 * Complex.I))) := by
    rw [termG, map_mul, map_prod, Finset.prod_congr rfl h1, Finset.prod_mul_distrib,
      Finset.prod_const, hs]
    simp
  rw [e]
  generalize (∏ b ∈ s, ((hookL s b : ℂ) ^ 2 - (13 / 2 + 7 / 10 * Complex.I))) = P
  have : (Nat.factorial 10 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero 10)
  field_simp

theorem termRe (s : Finset (ℕ × ℕ)) (hs : s.card = 10) :
    ((CF 10 s : ℝ) ^ 2 / (Nat.factorial 10 : ℝ)) *
      ∏ b ∈ s, ((hookL s b : ℝ) ^ 2 - 13 / 2) =
      (termR s : ℝ) / ((Nat.factorial 10 : ℝ) * 2 ^ 10) := by
  have h1 : ∀ b ∈ s, (2 * (hookL s b : ℝ) ^ 2 - 13) = 2 * ((hookL s b : ℝ) ^ 2 - 13 / 2) := by
    intro b _; ring
  have e : (termR s : ℝ) = (CF 10 s : ℝ) ^ 2 * (2 ^ 10 * ∏ b ∈ s, ((hookL s b : ℝ) ^ 2 - 13 / 2)) := by
    rw [termR]
    push_cast
    rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_const, hs]
  rw [e]
  generalize (∏ b ∈ s, ((hookL s b : ℝ) ^ 2 - 13 / 2)) = P
  have : (Nat.factorial 10 : ℝ) ≠ 0 := by positivity
  field_simp

theorem disproof' : ¬ ∀ n : ℕ, 1 ≤ n → ((plancherelExpectation n).map (algebraMap ℚ ℝ)).Splits := by
  intro h
  have hs := h 10 (by norm_num)
  have key := splits_le _ hs (13 / 2) (13 / 2 + 7 / 10 * Complex.I) (by simp)
  rw [Polynomial.map_map, show (Complex.ofRealHom.comp (algebraMap ℚ ℝ)) = algebraMap ℚ ℂ from
    Subsingleton.elim _ _] at key
  rw [show ((plancherelExpectation 10).map (algebraMap ℚ ℝ)).eval (13 / 2) =
      ((plancherelExpectation 10).map (algebraMap ℚ ℝ)).eval (13 / 2) from rfl] at key
  rw [eval_pe ℝ, eval_pe ℂ] at key
  rw [Finset.sum_congr rfl (fun l hl => termC _ (S_prop l hl).2.2),
    Finset.sum_congr rfl (fun l hl => termRe _ (S_prop l hl).2.2), ← Finset.sum_div, ← Finset.sum_div,
    ← map_sum, ← Int.cast_sum, sumG, sumR] at key
  rw [GaussianInt.toComplex_def'] at key
  have hsq := sq_le_sq' (abs_le.1 key).1 (abs_le.1 key).2
  rw [← Complex.normSq_eq_norm_sq] at hsq
  simp [Complex.normSq_apply, Nat.factorial] at hsq
  norm_num at hsq

end OMA.X384591

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_384591.main) := OMA.X384591.disproof'
