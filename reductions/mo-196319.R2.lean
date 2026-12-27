import OMAStatements.S_mo_196319

/-!
# A lattice test with a cardinality parameter for Borsuk obstructions

For d ≤ k² use the integer box [0,2R]^d, with the two distance thresholds
R ± (k+1). Call F in the box bad if it obeys the upper bound and every
(d+1)-coloring contains a monochromatic pair at least the lower bound apart.

The theorem grid_iff below is an equivalence for every d and every cardinal
cap, including infinity. It identifies an obstruction of size at most the
cap with a bad F under that same cap at every resolution R > k+1.
The reverse implication only needs arbitrarily fine grids. Hausdorff
compactness preserves the upper cardinal bound and the uniform gap in a
putative cover rules out the limiting obstruction being coverable.

Specializing at d = 9, H1 asks for nonempty searches at every resolution.
H2 asks for the minimum witness size to escape every fixed bound. Both
tests at fixed R and size bound involve only integers and finite types.

Source: https://mathoverflow.net/questions/196319
Credit: @Antimony67
-/

namespace OMA.R_mo_196319_R2

open OMA.S_mo_196319 Set Filter TopologicalSpace
open scoped ENat Topology

variable {d k R : ℕ}

/-- Uniform gaps, including when the diameter is only a supremum. -/
theorem far_pair {S : Set (Space d)} (hfin : Metric.ediam S ≠ ⊤)
    (hbad : ¬ HasBorsukCover S) (c : Space d → Fin (d+1))
    (t : ℝ) (ht : 0 ≤ t) (hD : t < Metric.diam S) :
    ∃ x ∈ S, ∃ y ∈ S, c x = c y ∧ t < dist x y := by
  by_contra! h
  apply hbad
  refine ⟨fun i => {x ∈ S | c x = i}, ?_, ?_⟩
  · ext x
    simp
  · intro i
    refine lt_of_le_of_lt (Metric.ediam_le_of_forall_dist_le (C := t) ?_)
      ((ENNReal.ofReal_lt_iff_lt_toReal ht hfin).2 hD)
    intro x hx y hy
    exact h x hx.1 y hy.1 (hx.2.trans hy.2.symm)

/-- There is one upper bound strictly below the diameter for all the parts of a cover. -/
theorem cover_gap {S : Set (Space d)} (hD : Metric.ediam S ≠ ⊤)
    (h : HasBorsukCover S) :
    ∃ c : Space d → Fin (d+1), ∃ t : ℝ, t < Metric.diam S ∧
      ∀ x ∈ S, ∀ y ∈ S, c x = c y → dist x y ≤ t := by
  classical
  obtain ⟨U, hu, hd⟩ := h
  have hm : ∀ x ∈ S, ∃ i, x ∈ U i := by
    intro x hx
    exact Set.mem_iUnion.mp (hu.symm ▸ hx : x ∈ ⋃ i, U i)
  choose! c hc using hm
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
    (fun j => Metric.diam (U j)) Finset.univ_nonempty
  have hf (j) : Metric.ediam (U j) ≠ ⊤ := ((hd j).trans (lt_top_iff_ne_top.mpr hD)).ne
  refine ⟨c, Metric.diam (U i), ?_, ?_⟩
  · exact (ENNReal.toReal_lt_toReal (hf i) hD).2 (hd i)
  · intro x hx y hy he
    exact (Metric.dist_le_diam_of_mem' (hf (c x)) (hc x hx)
      (he.symm ▸ hc y hy : y ∈ U (c x))).trans (hi (c x) (Finset.mem_univ _))

/-- Restricting a cover of a hull to its generating set preserves the
strict gap. In particular, this handles every finite counterexample. -/
theorem hull_obstruction {S : Set (Space d)} (hs : 0 < Metric.ediam S)
    (hb : ¬ HasBorsukCover S) :
    (convexHull ℝ S).Infinite ∧ Metric.ediam (convexHull ℝ S) = Metric.ediam S ∧
      ¬ HasBorsukCover (convexHull ℝ S) := by
  have hsub := subset_convexHull ℝ S
  have hne := (Metric.ediam_pos_iff.mp hs).mono hsub
  refine ⟨(convex_convexHull ℝ S).isPreconnected.infinite_of_nontrivial hne,
    convexHull_ediam S, ?_⟩
  rintro ⟨U, hu, hd⟩
  apply hb
  refine ⟨fun i => U i ∩ S, ?_, ?_⟩
  · rw [← Set.iUnion_inter, hu, Set.inter_eq_self_of_subset_right hsub]
  · intro i
    exact (Metric.ediam_mono Set.inter_subset_left).trans_lt
      ((hd i).trans_eq (convexHull_ediam S))

set_option maxHeartbeats 600000 in
/-- A uniform-threshold version of finite detection. Each finite test
uses the diameter of the original set to fix its threshold. -/
theorem threshold_iff {S : Set (Space d)} (hs : 0 < Metric.ediam S)
    (hf : Metric.ediam S ≠ ⊤) :
    ¬ HasBorsukCover S ↔
      ∀ t : ℝ, 0 ≤ t → t < Metric.diam S →
        ∃ T ⊆ S, T.Finite ∧ ∀ c : Space d → Fin (d+1),
          ∃ x ∈ T, ∃ y ∈ T, c x = c y ∧ t < dist x y := by
  classical
  constructor
  · intro hb t ht ht'
    let ε := (Metric.diam S - t) / 4
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hbound := Metric.isBounded_iff_ediam_ne_top.mpr hf
    have htb := hbound.isCompact_closure.totallyBounded.subset (subset_closure (s := S))
    obtain ⟨T, hT, htf, hcov⟩ := Metric.finite_approx_of_totallyBounded htb ε hε
    have hnear : ∀ x ∈ S, ∃ a ∈ T, dist x a < ε := by
      intro x hx
      obtain ⟨a, ha, hxa⟩ := Set.mem_iUnion₂.mp (hcov hx)
      exact ⟨a, ha, Metric.mem_ball.mp hxa⟩
    choose! f hmem hdist using hnear
    refine ⟨T, hT, htf, ?_⟩
    intro c
    obtain ⟨x, hx, y, hy, hc, hxy⟩ := far_pair hf hb (c ∘ f)
      (t+2*ε) (by linarith) (by dsimp [ε]; linarith)
    refine ⟨f x, hmem x hx, f y, hmem y hy, hc, ?_⟩
    linarith [dist_triangle4_right x y (f x) (f y), hdist x hx, hdist y hy]
  · intro h hc
    obtain ⟨c, t, ht, hcol⟩ := cover_gap hf hc
    have ht' : max 0 t < Metric.diam S := max_lt (ENNReal.toReal_pos hs.ne' hf) ht
    obtain ⟨T, hT, _, hbad⟩ := h _ (le_max_left _ _) ht'
    obtain ⟨x, hx, y, hy, he, hxy⟩ := hbad c
    exact hxy.not_ge ((hcol x (hT hx) y (hT hy) he).trans (le_max_right _ _))


/-- Integral squared distances in the box. -/
theorem grid_sq (x y : Fin d → Fin (2*R+1)) :
    dist (WithLp.toLp 2 (fun i => ((x i).val : ℝ)) : Space d)
      (WithLp.toLp 2 (fun i => ((y i).val : ℝ))) ^ 2 =
    ((∑ i, (((x i).val : ℤ) - (y i).val)^2 : ℤ) : ℝ) := by
  rw [EuclideanSpace.dist_sq_eq, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  change dist ((x i).val : ℝ) ((y i).val : ℝ) ^ 2 = _
  rw [Real.dist_eq, sq_abs]
  simp only [Int.cast_pow, Int.cast_sub, Int.cast_natCast]

/-- Quantization loses at most k in each pairwise distance, since both
coordinate errors are in [0,1). There is no factor of two here. -/
theorem rounding_dist (hk : d ≤ k^2) (x y a b : Space d)
    (hx : ∀ i, a i ≤ x i ∧ x i < a i + 1)
    (hy : ∀ i, b i ≤ y i ∧ y i < b i + 1) :
    |dist x y - dist a b| ≤ (k : ℝ) := by
  have h : dist (x-a) (y-b) ^ 2 ≤ (k : ℝ)^2 := by
    rw [EuclideanSpace.dist_sq_eq]
    calc
      _ ≤ ∑ _i : Fin d, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        change dist (x i - a i) (y i - b i) ^ 2 ≤ 1
        rw [Real.dist_eq, sq_abs]
        have h₁ : -1 ≤ (x i - a i) - (y i - b i) := by linarith [(hx i).1, (hy i).2]
        have h₂ : (x i - a i) - (y i - b i) ≤ 1 := by linarith [(hx i).2, (hy i).1]
        nlinarith
      _ ≤ (k : ℝ)^2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        exact_mod_cast hk
  have h' : |dist x y - dist a b| ≤ dist (x-a) (y-b) := by
    simpa only [sub_eq_add_neg, dist_neg_neg] using abs_dist_sub_le_dist_add_add x (-a) y (-b)
  exact h'.trans (le_of_sq_le_sq h (Nat.cast_nonneg _))

set_option maxHeartbeats 800000 in
/-- Translate and dilate to a box of side length 2R, then take floors. -/
theorem quantize {S : Set (Space d)} (hs : 0 < Metric.ediam S) (hf : Metric.ediam S ≠ ⊤)
    (hk : d ≤ k^2) (hr : 0 < R) :
    ∃ q : Space d → (Fin d → Fin (2*R+1)), ∃ scale : ℝ, 0 < scale ∧
      scale * Metric.diam S = R ∧ ∀ x ∈ S, ∀ y ∈ S,
      |scale * dist x y -
        dist (WithLp.toLp 2 (fun i => ((q x i).val : ℝ)) : Space d)
          (WithLp.toLp 2 (fun i => ((q y i).val : ℝ)))| ≤ (k : ℝ) := by
  classical
  obtain ⟨a, ha⟩ := (Metric.ediam_pos_iff.mp hs).nonempty
  have hd : 0 < Metric.diam S := ENNReal.toReal_pos hs.ne' hf
  let l := (R : ℝ) / Metric.diam S
  have hl : 0 < l := div_pos (by exact_mod_cast hr) hd
  have hlD : l * Metric.diam S = R := div_mul_cancel₀ _ hd.ne'
  let z : Space d := WithLp.toLp 2 fun _ => (R : ℝ)
  let f : Space d → Space d := fun x => l • (x-a) + z
  have hdist (x y) : dist (f x) (f y) = l * dist x y := by
    simp only [f, dist_add_right, dist_smul₀, dist_sub_right, Real.norm_of_nonneg hl.le]
  have hbox (x) (hx : x ∈ S) (i : Fin d) : 0 ≤ f x i ∧ f x i ≤ (↑(2*R : ℕ) : ℝ) := by
    have hfa : f a = z := by simp [f]
    have hu := (PiLp.dist_apply_le (f x) (f a) i).trans
      ((hdist x a).le.trans ((mul_le_mul_of_nonneg_left
        (Metric.dist_le_diam_of_mem' hf hx ha) hl.le).trans hlD.le))
    rw [hfa, Real.dist_eq] at hu
    change |f x i - (R : ℝ)| ≤ R at hu
    push_cast
    constructor <;> linarith [(abs_le.mp hu).1, (abs_le.mp hu).2]
  have he (x) (hx : x ∈ S) : ∃ g : Fin d → Fin (2*R+1),
      ∀ i, ((g i).val : ℝ) ≤ f x i ∧ f x i < ((g i).val : ℝ) + 1 := by
    refine ⟨fun i => ⟨⌊f x i⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le (hbox x hx i).2)⟩, ?_⟩
    intro i
    exact ⟨Nat.floor_le (hbox x hx i).1, Nat.lt_floor_add_one _⟩
  choose! q hq using he
  refine ⟨q, l, hl, hlD, ?_⟩
  intro x hx y hy
  rw [← hdist]
  exact rounding_dist hk (f x) (f y) _ _ (hq x hx) (hq y hy)

set_option maxHeartbeats 1000000 in
/-- Every bad set survives at every grid resolution, with its size cap. -/
theorem to_grid {B : ℕ∞} {S : Set (Space d)} (hS : S.encard ≤ B)
    (hs : 0 < Metric.ediam S) (hf : Metric.ediam S ≠ ⊤) (hb : ¬ HasBorsukCover S)
    (hk : d ≤ k^2) (hr : k+1 < R) :
    ∃ A : Finset (Fin d → Fin (2*R+1)), (A.card : ℕ∞) ≤ B ∧
      (∀ x ∈ A, ∀ y ∈ A, (∑ i, (((x i).val : ℤ) - (y i).val)^2) ≤ ((R : ℤ) + (k+1))^2) ∧
      (∀ c : (Fin d → Fin (2*R+1)) → Fin (d+1),
        ∃ x ∈ A, ∃ y ∈ A, c x = c y ∧
          ((R : ℤ) - (k+1))^2 ≤ ∑ i, (((x i).val : ℤ) - (y i).val)^2) := by
  classical
  obtain ⟨q, l, hl, hD, hp⟩ := quantize hs hf hk (show 0 < R by omega)
  let g : (Fin d → Fin (2*R+1)) → Space d := fun x => WithLp.toLp 2 fun i => ((x i).val : ℝ)
  have ht : (k : ℝ) + 1 < R := by exact_mod_cast hr
  refine ⟨(q '' S).toFinset, ?_, ?_, ?_⟩
  · rw [← Set.encard_eq_coe_toFinset_card]
    exact (Set.encard_image_le q S).trans hS
  · intro u hu v hv
    obtain ⟨x, hx, rfl⟩ := Set.mem_toFinset.mp hu
    obtain ⟨y, hy, rfl⟩ := Set.mem_toFinset.mp hv
    have h₁ := (abs_le.mp (hp x hx y hy)).1
    have h₂ := (mul_le_mul_of_nonneg_left (Metric.dist_le_diam_of_mem' hf hx hy) hl.le).trans hD.le
    have h₃ : dist (g (q x)) (g (q y)) ≤ (R : ℝ) + (k+1) := by
      change -(k : ℝ) ≤ l * dist x y - dist (g (q x)) (g (q y)) at h₁
      linarith
    have h₄ := pow_le_pow_left₀ dist_nonneg h₃ 2
    dsimp only [g] at h₄
    rw [grid_sq] at h₄
    exact_mod_cast h₄
  · intro c
    have ht₀ : 0 ≤ ((R : ℝ) - 1) / l := div_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k]) hl.le
    have ht₁ : ((R : ℝ) - 1) / l < Metric.diam S :=
      (div_lt_iff₀' hl).2 (by linarith)
    obtain ⟨x, hx, y, hy, hc, hxy⟩ := far_pair hf hb (c ∘ q) _ ht₀ ht₁
    refine ⟨q x, Set.mem_toFinset.mpr ⟨x, hx, rfl⟩,
      q y, Set.mem_toFinset.mpr ⟨y, hy, rfl⟩, hc, ?_⟩
    have h₁ := (abs_le.mp (hp x hx y hy)).2
    change l * dist x y - dist (g (q x)) (g (q y)) ≤ (k : ℝ) at h₁
    have h₂ : (R : ℝ) - (k+1) ≤ dist (g (q x)) (g (q y)) := by
      linarith [(div_lt_iff₀' hl).mp hxy]
    have h₃ := pow_le_pow_left₀ (sub_nonneg.mpr ht.le) h₂ 2
    dsimp only [g] at h₃
    rw [grid_sq] at h₃
    exact_mod_cast h₃

set_option maxHeartbeats 1000000 in
/-- Translate one grid point to zero and normalize by R. -/
theorem from_grid {B : ℕ∞} (hr : k+1 < R) {ε : ℝ} (he : ((k : ℝ)+1) / R ≤ ε)
    (A : Finset (Fin d → Fin (2*R+1))) (ha : (A.card : ℕ∞) ≤ B)
    (hu : ∀ x ∈ A, ∀ y ∈ A, (∑ i, (((x i).val : ℤ) - (y i).val)^2) ≤ ((R : ℤ) + (k+1))^2)
    (hl : ∀ c : (Fin d → Fin (2*R+1)) → Fin (d+1),
      ∃ x ∈ A, ∃ y ∈ A, c x = c y ∧
        ((R : ℤ) - (k+1))^2 ≤ ∑ i, (((x i).val : ℤ) - (y i).val)^2) :
    ∃ T : Set (Space d), T.Finite ∧ T.Nonempty ∧ T.encard ≤ B ∧
      T ⊆ Metric.closedBall 0 2 ∧
      (∀ x ∈ T, ∀ y ∈ T, dist x y ≤ 1 + ε) ∧
      (∀ c : Space d → Fin (d+1), ∃ x ∈ T, ∃ y ∈ T, c x = c y ∧ 1 - ε ≤ dist x y) := by
  classical
  have ht : (k : ℝ) + 1 < R := by exact_mod_cast hr
  have hr₀ : 0 < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  obtain ⟨a, ha', _⟩ := hl (fun _ => 0)
  let g : (Fin d → Fin (2*R+1)) → Space d := fun x => WithLp.toLp 2 fun i => ((x i).val : ℝ)
  let f := fun x => (R : ℝ)⁻¹ • (g x - g a)
  have hd (x y) : dist (f x) (f y) = dist (g x) (g y) / R := by
    simp only [f, dist_smul₀, dist_sub_right, Real.norm_of_nonneg (inv_nonneg.mpr hr₀.le),
      div_eq_inv_mul]
  have hub (x) (hx : x ∈ A) (y) (hy : y ∈ A) :
      dist (f x) (f y) ≤ 1 + ((k : ℝ)+1)/R := by
    have h : dist (g x) (g y) ^ 2 ≤ ((R : ℝ) + (k+1))^2 := by
      dsimp only [g]
      rw [grid_sq]
      exact_mod_cast hu x hx y hy
    have h' := div_le_div_of_nonneg_right (le_of_sq_le_sq h (by positivity)) hr₀.le
    rw [add_div, div_self hr₀.ne'] at h'
    rw [hd]
    exact h'
  refine ⟨f '' (A : Set _), A.finite_toSet.image f, ⟨f a, a, ha', rfl⟩,
    (Set.encard_image_le _ _).trans ?_, ?_, ?_, ?_⟩
  · rw [Set.encard_coe_eq_coe_finsetCard]
    exact ha
  · rintro _ ⟨x, hx, rfl⟩
    have h := hub x hx a ha'
    have hfa : f a = 0 := by simp [f]
    rw [hfa] at h
    exact Metric.mem_closedBall.mpr (by linarith [(div_lt_one hr₀).2 ht])
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (hub x hx y hy).trans (by linarith)
  · intro c
    obtain ⟨x, hx, y, hy, hc, hxy⟩ := hl (c ∘ f)
    refine ⟨f x, ⟨x, hx, rfl⟩, f y, ⟨y, hy, rfl⟩, hc, ?_⟩
    have h : ((R : ℝ) - (k+1))^2 ≤ dist (g x) (g y)^2 := by
      dsimp only [g]
      rw [grid_sq]
      exact_mod_cast hxy
    have h' := div_le_div_of_nonneg_right (le_of_sq_le_sq h dist_nonneg) hr₀.le
    rw [sub_div, div_self hr₀.ne'] at h'
    rw [hd]
    linarith


/-- The same cardinality bound passes to the Hausdorff limit. Take a
separated finite set of one point too many and match it injectively. -/
theorem limit_card {X : Type} [MetricSpace X] [Nonempty X]
    {K : Set X} {B : ℕ∞} (h : ∀ ε : ℝ, 0 < ε →
      ∃ A : Set X, A.Nonempty ∧ A.encard ≤ B ∧ ∀ x ∈ K, ∃ y ∈ A, dist x y < ε) :
    K.encard ≤ B := by
  classical
  by_contra! hlt
  have hb : B ≠ ⊤ := (hlt.trans_le le_top).ne
  obtain ⟨T, ht, hn⟩ := Set.exists_subset_encard_eq ((ENat.add_one_le_iff hb).2 hlt)
  have htfin : T.Finite := Set.encard_ne_top_iff.mp (by rw [hn]; simp [hb])
  have h₁ : 1 ≤ B := by
    obtain ⟨A, ha, hA, _⟩ := h 1 one_pos
    exact (Set.one_le_encard_iff_nonempty.mpr ha).trans hA
  have hp : 0 < T.infsep := by
    rw [htfin.infsep_pos_iff_nontrivial, ← Set.one_lt_encard_iff_nontrivial, hn]
    exact (ENat.lt_add_one_iff hb).2 h₁
  obtain ⟨A, _, ha, he⟩ := h (T.infsep / 2) (half_pos hp)
  choose! f hf he' using he
  have hi : T.InjOn f := by
    intro x hx y hy hxy
    by_contra hne
    have hl := Set.infsep_le_dist_of_mem hx hy hne
    have hu := dist_triangle_right x y (f y)
    have hx' := he' x (ht hx)
    rw [hxy] at hx'
    linarith [he' y (ht hy)]
  have hm : Set.MapsTo f T A := fun x hx => hf x (ht hx)
  have hn' := (Set.encard_le_encard_of_injOn hm hi).trans ha
  rw [hn] at hn'
  exact ((ENat.lt_add_one_iff hb).2 le_rfl).not_ge hn'

/-- A Hausdorff cluster set is simultaneously approximated in both
directions with arbitrarily small error, at arbitrarily late stages. -/
theorem extract_limit (T : ℕ → Set (Space d))
    (hf : ∀ n, (T n).Finite) (hne : ∀ n, (T n).Nonempty)
    (hb : ∀ n, T n ⊆ Metric.closedBall 0 2) :
    ∃ K : Set (Space d), IsCompact K ∧
      ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, 1 / ((n : ℝ)+1) < ε ∧
        (∀ x ∈ T n, ∃ y ∈ K, dist x y < ε) ∧
        (∀ y ∈ K, ∃ x ∈ T n, dist y x < ε) := by
  let F : ℕ → NonemptyCompacts (Space d) := fun n =>
    ⟨⟨T n, (hf n).isCompact⟩, hne n⟩
  have hc := NonemptyCompacts.isCompact_subsets_of_isCompact
    (isCompact_closedBall (0 : Space d) 2)
  obtain ⟨K, _, φ, hφ, ht⟩ := hc.tendsto_subseq (x := F) hb
  refine ⟨K, K.isCompact, ?_⟩
  intro ε hε
  have h₁ : Tendsto (fun n => 1 / ((φ n : ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  obtain ⟨n, hn, hdist⟩ := ((h₁.eventually (gt_mem_nhds hε)).and
    ((Metric.tendsto_nhds.mp ht) ε hε)).exists
  have hfin : Metric.hausdorffEDist (T (φ n)) K ≠ ⊤ := edist_ne_top (F (φ n)) K
  have hd : Metric.hausdorffDist (T (φ n)) K < ε := hdist
  refine ⟨φ n, hn, ?_, ?_⟩
  · exact fun _ hx => Metric.exists_dist_lt_of_hausdorffDist_lt hx hd hfin
  · intro y hy
    obtain ⟨x, hx, hxy⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt' hy hd hfin
    exact ⟨x, hx, (dist_comm y x).trans_lt hxy⟩

set_option maxHeartbeats 1100000 in
/-- Near-obstructions at arbitrarily small tolerances have a compact,
unit-diameter limiting obstruction. The size cap survives even when finite. -/
theorem compact_obstruction {B : ℕ∞} (h : ∀ ε : ℝ, 0 < ε →
    ∃ T : Set (Space d), T.Finite ∧ T.Nonempty ∧ T.encard ≤ B ∧
      T ⊆ Metric.closedBall 0 2 ∧
      (∀ x ∈ T, ∀ y ∈ T, dist x y ≤ 1 + ε) ∧
      (∀ c : Space d → Fin (d+1), ∃ x ∈ T, ∃ y ∈ T, c x = c y ∧ 1 - ε ≤ dist x y)) :
    ∃ K : Set (Space d), IsCompact K ∧ K.encard ≤ B ∧
      Metric.ediam K = 1 ∧ ¬ HasBorsukCover K := by
  classical
  choose T hf hne hcard hb hup hlo using
    fun n : ℕ => h (1 / ((n : ℝ)+1)) (by positivity)
  obtain ⟨K, hk, happ⟩ := extract_limit T hf hne hb
  have hsize : K.encard ≤ B := by
    apply limit_card
    intro ε hε
    obtain ⟨n, _, _, hnear⟩ := happ ε hε
    exact ⟨T n, hne n, hcard n, hnear⟩
  have hd : Metric.ediam K ≤ 1 := by
    suffices h' : Metric.ediam K ≤ ENNReal.ofReal 1 by simpa using h'
    apply Metric.ediam_le_of_forall_dist_le
    intro x hx y hy
    by_contra! hxy
    obtain ⟨n, hn, _, hnear⟩ := happ ((dist x y - 1) / 4) (by linarith)
    obtain ⟨a, ha, hxa⟩ := hnear x hx
    obtain ⟨b, hb', hyb⟩ := hnear y hy
    linarith [dist_triangle4_right x y a b, hup n a ha b hb']
  have hfar : ∀ c : Space d → Fin (d+1), ∀ t : ℝ, t < 1 →
      ∃ x ∈ K, ∃ y ∈ K, c x = c y ∧ t < dist x y := by
    intro c t ht
    obtain ⟨n, hn, hnear, _⟩ := happ ((1-t)/4) (by linarith)
    choose! f hfk hfd using hnear
    obtain ⟨a, ha, b, hb', he, hl⟩ := hlo n (c ∘ f)
    refine ⟨f a, hfk a ha, f b, hfk b hb', he, ?_⟩
    linarith [dist_triangle4_right a b (f a) (f b), hfd a ha, hfd b hb']
  refine ⟨K, hk, hsize, le_antisymm hd ?_, ?_⟩
  · by_contra! ht
    have ht' : Metric.diam K < 1 := by
      simpa only [Metric.diam, ENNReal.toReal_one] using
        (ENNReal.toReal_lt_toReal hk.isBounded.ediam_ne_top ENNReal.one_ne_top).2 ht
    obtain ⟨x, hx, y, hy, _, hxy⟩ := hfar (fun _ => 0) _ ht'
    exact hxy.not_ge (Metric.dist_le_diam_of_mem hk.isBounded hx hy)
  · intro hc
    obtain ⟨c, t, ht, hcol⟩ := cover_gap hk.isBounded.ediam_ne_top hc
    have hle : Metric.diam K ≤ 1 := by
      simpa only [Metric.diam, ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top hd
    obtain ⟨x, hx, y, hy, hxy, hf'⟩ := hfar c t (ht.trans_le hle)
    exact hf'.not_ge (hcol x hx y hy hxy)


set_option maxHeartbeats 1000000 in
/-- At an arbitrary cardinality cap B a real counterexample exists exactly
when arbitrarily fine grids have integer witnesses. B = ⊤ allows all sets. -/
theorem grid_iff (B : ℕ∞) (hk : d ≤ k^2) :
    (∃ S : Set (Space d), S.encard ≤ B ∧ 0 < Metric.ediam S ∧
      Metric.ediam S < ⊤ ∧ ¬ HasBorsukCover S) ↔
    ∀ M : ℕ, ∃ R : ℕ, M < R ∧ k+1 < R ∧
      ∃ A : Finset (Fin d → Fin (2*R+1)), (A.card : ℕ∞) ≤ B ∧
        (∀ x ∈ A, ∀ y ∈ A, (∑ i, (((x i).val : ℤ) - (y i).val)^2) ≤ ((R : ℤ) + (k+1))^2) ∧
        (∀ c : (Fin d → Fin (2*R+1)) → Fin (d+1),
          ∃ x ∈ A, ∃ y ∈ A, c x = c y ∧
            ((R : ℤ) - (k+1))^2 ≤ ∑ i, (((x i).val : ℤ) - (y i).val)^2) := by
  constructor
  · rintro ⟨S, hc, hs, hf, hb⟩ M
    exact ⟨M+k+2, by omega, by omega, to_grid hc hs hf.ne hb hk (by omega)⟩
  · intro h
    have step (ε : ℝ) (hε : 0 < ε) :
        ∃ T : Set (Space d), T.Finite ∧ T.Nonempty ∧ T.encard ≤ B ∧
          T ⊆ Metric.closedBall 0 2 ∧
          (∀ x ∈ T, ∀ y ∈ T, dist x y ≤ 1 + ε) ∧
          (∀ c : Space d → Fin (d+1), ∃ x ∈ T, ∃ y ∈ T, c x = c y ∧ 1 - ε ≤ dist x y) := by
      obtain ⟨M, hM⟩ := exists_nat_gt (((k : ℝ)+1) / ε)
      obtain ⟨R, hR, hr, A, ha, hu, hl⟩ := h M
      have hr₀ : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
      have ht : ((k : ℝ)+1) / R ≤ ε := by
        apply (div_le_iff₀' hr₀).2
        exact ((div_lt_iff₀ hε).mp (hM.trans (by exact_mod_cast hR))).le
      exact from_grid hr ht A ha hu hl
    obtain ⟨K, _, hK, hd, hb⟩ := compact_obstruction step
    exact ⟨K, hK, by rw [hd]; exact zero_lt_one, by rw [hd]; exact ENNReal.one_lt_top, hb⟩

/-- A bad configuration on each grid at dimension nine. -/
def H1 : Prop :=
  ∀ R : ℕ, 4 < R → ∃ A : Finset (Fin 9 → Fin (2*R+1)),
    (∀ x ∈ A, ∀ y ∈ A, (∑ i, (((x i).val : ℤ) - (y i).val)^2) ≤ ((R : ℤ) + 4)^2) ∧
    (∀ c : (Fin 9 → Fin (2*R+1)) → Fin 10,
      ∃ x ∈ A, ∃ y ∈ A, c x = c y ∧
        ((R : ℤ) - 4)^2 ≤ ∑ i, (((x i).val : ℤ) - (y i).val)^2)

/-- Each size cap can be ruled out at some resolution. -/
def H2 : Prop :=
  ∀ N : ℕ, ∃ R : ℕ, 4 < R ∧ ∀ A : Finset (Fin 9 → Fin (2*R+1)), A.card ≤ N →
    (∀ x ∈ A, ∀ y ∈ A, (∑ i, (((x i).val : ℤ) - (y i).val)^2) ≤ ((R : ℤ) + 4)^2) →
    ∃ c : (Fin 9 → Fin (2*R+1)) → Fin 10,
      ∀ x ∈ A, ∀ y ∈ A, c x = c y →
        (∑ i, (((x i).val : ℤ) - (y i).val)^2) < ((R : ℤ) - 4)^2

theorem all_sets_iff : H1 ↔ (∃ S : Set (Space 9),
    0 < Metric.ediam S ∧ Metric.ediam S < ⊤ ∧ ¬ HasBorsukCover S) := by
  constructor
  · intro h
    suffices hx : ∃ S : Set (Space 9), S.encard ≤ ⊤ ∧ 0 < Metric.ediam S ∧
        Metric.ediam S < ⊤ ∧ ¬ HasBorsukCover S by
      obtain ⟨S, _, hS⟩ := hx
      exact ⟨S, hS⟩
    apply (grid_iff ⊤ (show 9 ≤ 3^2 by decide)).2
    intro M
    obtain ⟨A, hu, hl⟩ := h (M+5) (by omega)
    refine ⟨M+5, by omega, by omega, A, le_top, ?_⟩
    norm_num only [Nat.cast_ofNat, show (3 : ℤ) + 1 = 4 by norm_num]
    exact ⟨hu, hl⟩
  · rintro ⟨S, hs, hf, hb⟩ R hr
    obtain ⟨A, _, hu, hl⟩ := to_grid (show S.encard ≤ ⊤ from le_top) hs hf.ne hb
      (show 9 ≤ 3^2 by decide) (R := R) hr
    refine ⟨A, ?_⟩
    norm_num only [Nat.cast_ofNat, show (3 : ℤ) + 1 = 4 by norm_num] at hu hl
    exact ⟨hu, hl⟩

set_option maxHeartbeats 1000000 in
theorem finite_sets_iff : H2 ↔
    ∀ T : Set (Space 9), T.Finite → 0 < Metric.ediam T → HasBorsukCover T := by
  constructor
  · intro h T hf hs
    by_contra hb
    obtain ⟨R, hr, hw⟩ := h T.ncard
    have ht := Set.encard_le_coe_iff_finite_ncard_le.mpr (And.intro hf (le_refl T.ncard))
    obtain ⟨A, ha, hu, hl⟩ := to_grid ht hs hf.isBounded.ediam_ne_top hb
      (show 9 ≤ 3^2 by decide) (R := R) hr
    norm_num only [Nat.cast_ofNat, show (3 : ℤ) + 1 = 4 by norm_num] at hu hl
    obtain ⟨c, hc⟩ := hw A (by exact_mod_cast ha) hu
    obtain ⟨x, hx, y, hy, hxy, hge⟩ := hl c
    exact hge.not_gt (hc x hx y hy hxy)
  · intro hall N
    by_contra! hn
    have hex : ∃ S : Set (Space 9), S.encard ≤ (N : ℕ∞) ∧ 0 < Metric.ediam S ∧
        Metric.ediam S < ⊤ ∧ ¬ HasBorsukCover S := by
      apply (grid_iff N (show 9 ≤ 3^2 by decide)).2
      intro M
      obtain ⟨A, ha, hu, hl⟩ := hn (M+5) (by omega)
      refine ⟨M+5, by omega, by omega, A, by exact_mod_cast ha, ?_⟩
      norm_num only [Nat.cast_ofNat, show (3 : ℤ) + 1 = 4 by norm_num]
      exact ⟨hu, hl⟩
    obtain ⟨S, hc, hs, _, hb⟩ := hex
    exact hb (hall S (Set.finite_of_encard_le_coe hc) hs)

theorem main : H1 → H2 → type_of% @OMA.S_mo_196319.main := by
  intro h₁ h₂
  obtain ⟨S, hs, hf, hb⟩ := all_sets_iff.mp h₁
  obtain ⟨_, hd, hbad⟩ := hull_obstruction hs hb
  exact ⟨9, ⟨convexHull ℝ S, hd.symm ▸ hs, hd.symm ▸ hf, hbad⟩, finite_sets_iff.mp h₂⟩

end OMA.R_mo_196319_R2
