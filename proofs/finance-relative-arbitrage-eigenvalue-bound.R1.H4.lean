-- Credit: @amp2600
-- Credit: @longvvy
import OMAReductions.R_finance_relative_arbitrage_eigenvalue_bound_R1

open Matrix Set
open scoped Matrix.Norms.Elementwise MatrixOrder Topology
open OMA.S_finance_relative_arbitrage_eigenvalue_bound (pdeF pdeFLower pdeFUpper)

noncomputable section
namespace CapTransfer

private abbrev Vec (n : ℕ) := Fin n → ℝ
private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

variable {n k : ℕ} {L : ℝ} {p : Vec n} {M : Mat n}

private def Admissible (k : ℕ) (L : ℝ) (p : Vec n) (a : Mat n) : Prop :=
  aᵀ = a ∧
  (∀ v, 0 ≤ v ⬝ᵥ (a *ᵥ v)) ∧
  a *ᵥ p = 0 ∧
  (∃ W : Submodule ℝ (Vec n), Module.finrank ℝ W = n - k ∧
    ∀ v ∈ W, v ⬝ᵥ v ≤ v ⬝ᵥ (a *ᵥ v)) ∧
  ∀ v, v ⬝ᵥ (a *ᵥ v) ≤ L * (v ⬝ᵥ v)

private lemma sq_nonneg_vec (x : Vec n) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

private lemma symm_dot {a : Mat n} (ha : aᵀ = a) (x y : Vec n) :
    x ⬝ᵥ (a *ᵥ y) = (a *ᵥ x) ⬝ᵥ y := by
  rw [dotProduct_mulVec, ← mulVec_transpose, ha]

/-- Transport the Euclidean projection to the coordinate space used by the PDE. -/
private lemma projection (U : Submodule ℝ (Vec n)) :
    ∃ P : Mat n, Pᵀ = P ∧ (∀ x, P *ᵥ x ∈ U) ∧
      (∀ x ∈ U, P *ᵥ x = x) ∧ (∀ x, x ⬝ᵥ (P *ᵥ x) = (P *ᵥ x) ⬝ᵥ (P *ᵥ x)) := by
  let e := (WithLp.linearEquiv 2 ℝ (Vec n)).symm
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := U.map e.toLinearMap
  let T := e.symm.toLinearMap ∘ₗ V.starProjection.toLinearMap ∘ₗ e.toLinearMap
  let P := LinearMap.toMatrix' T
  have hp (x : Vec n) : e (P *ᵥ x) = V.starProjection (e x) := by
    rw [show P = LinearMap.toMatrix' T from rfl, LinearMap.toMatrix'_mulVec]
    exact e.apply_symm_apply _
  have mem (x : Vec n) : e x ∈ V ↔ x ∈ U := by
    change (∃ y ∈ U, e y = e x) ↔ _
    simp
  have self (x : Vec n) (hx : x ∈ U) : P *ᵥ x = x := by
    apply e.injective
    rw [hp]
    exact Submodule.starProjection_eq_self_iff.mpr ((mem x).mpr hx)
  have pair (x y : Vec n) : (P *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (P *ᵥ y) := by
    have h : inner ℝ (e (P *ᵥ y)) (e x) = inner ℝ (e y) (e (P *ᵥ x)) := by
      rw [hp, hp, Submodule.inner_starProjection_left_eq_right]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
    exact h.symm
  have rangeP (x : Vec n) : P *ᵥ x ∈ U := by
    rw [← mem, hp]
    exact V.starProjection_apply_mem _
  refine ⟨P, ?_, rangeP, self, fun x => ?_⟩
  · ext i j
    simpa [mulVec_single_one, single_dotProduct, dotProduct_single] using
      pair (Pi.single i 1) (Pi.single j 1)
  · rw [pair x (P *ᵥ x), self _ (rangeP x)]

/-- Project onto a(W). For y = Px = aw we have w·y ≤ y·y by the lower
bound on W. Positivity on x-w then gives x·ax ≥ 2 x·y - w·y ≥ x·Px. -/
private lemma compress {a : Mat n} (ha : Admissible k L p a) :
    ∃ P : Mat n, Admissible k 1 p P ∧ ∀ x, x ⬝ᵥ (P *ᵥ x) ≤ x ⬝ᵥ (a *ᵥ x) := by
  obtain ⟨hs, hpos, hker, ⟨W, hdim, hw⟩, -⟩ := ha
  let f := a.toLin'.domRestrict W
  have hf : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro w h
    change a *ᵥ (w : Vec n) = 0 at h
    have hb := hw w w.property
    rw [h, dotProduct_zero] at hb
    exact Subtype.ext (dotProduct_self_eq_zero.mp (le_antisymm hb (sq_nonneg_vec (w : Vec n))))
  let U := LinearMap.range f
  have hdimU : Module.finrank ℝ U = n - k :=
    (LinearEquiv.ofInjective f hf).finrank_eq.symm.trans hdim
  obtain ⟨P, hsym, hr, hi, hp⟩ := projection U
  have hposP (x : Vec n) : 0 ≤ x ⬝ᵥ (P *ᵥ x) := by
    rw [hp]
    exact sq_nonneg_vec _
  have hle (x : Vec n) : x ⬝ᵥ (P *ᵥ x) ≤ x ⬝ᵥ (a *ᵥ x) := by
    obtain ⟨w, h⟩ := hr x
    change a *ᵥ (w : Vec n) = P *ᵥ x at h
    have h₁ := hw w w.property
    rw [h] at h₁
    have h₂ := sq_nonneg_vec ((w : Vec n) - P *ᵥ x)
    have h₃ := hpos (x - w)
    rw [mulVec_sub, h, sub_dotProduct, dotProduct_sub, dotProduct_sub, symm_dot hs w x, h] at h₃
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm (P *ᵥ x) (w : Vec n)] at h₂
    linarith only [hp x, h₁, h₂, h₃, dotProduct_comm x (P *ᵥ x)]
  refine ⟨P, ⟨hsym, hposP, ?_, ⟨U, hdimU, ?_⟩, ?_⟩, hle⟩
  · have h := hle p
    rw [hp, hker, dotProduct_zero] at h
    exact dotProduct_self_eq_zero.mp (le_antisymm h (sq_nonneg_vec _))
  · intro x hx
    rw [hi x hx]
  · intro x
    have h := sq_nonneg_vec (x - P *ᵥ x)
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm (P *ᵥ x) x] at h
    rw [one_mul]
    linarith only [h, hp x]

private def cost (M a : Mat n) : ℝ := -(1 / 2 : ℝ) * (M * a).trace

/-- Factor every capped positive form through a fixed compact ball.
The cap bounds the squared norm of every column of the factor. -/
private lemma factor {a : Mat n} (hs : aᵀ = a)
    (hpos : ∀ v, 0 ≤ v ⬝ᵥ (a *ᵥ v)) (hker : a *ᵥ p = 0)
    (hcap : ∀ v, v ⬝ᵥ (a *ᵥ v) ≤ L * (v ⬝ᵥ v)) :
    ∃ B : Mat n, B ∈ Metric.closedBall (0 : Mat n) (Real.sqrt L) ∧
      B *ᵥ p = 0 ∧ a = Bᵀ * B := by
  have hps : a.PosSemidef := by
    refine posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩
    · exact (conjTranspose_eq_transpose_of_trivial a).trans hs
    · simpa only [star_trivial] using hpos
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hps.nonneg
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at hB
  have h (x : Vec n) : x ⬝ᵥ (a *ᵥ x) = (B *ᵥ x) ⬝ᵥ (B *ᵥ x) := by
    rw [hB, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  refine ⟨B, ?_, ?_, hB⟩
  · rw [Metric.mem_closedBall, dist_zero_right, Matrix.norm_le_iff (Real.sqrt_nonneg _)]
    intro i j
    rw [Real.norm_eq_abs]
    apply Real.abs_le_sqrt
    have hx := hcap (Pi.single j 1)
    rw [h, mulVec_single_one, single_dotProduct, Pi.single_eq_same, one_mul, mul_one] at hx
    rw [sq]
    exact le_trans (Finset.single_le_sum
      (f := fun t => B t j * B t j) (fun t _ => mul_self_nonneg _) (Finset.mem_univ i)) hx
  · rw [← dotProduct_self_eq_zero, ← h, hker, dotProduct_zero]

private lemma cost_continuous :
    Continuous (fun z : Mat n × Mat n => cost z.1 (z.2ᵀ * z.2)) :=
  continuous_const.mul (continuous_fst.matrix_mul
    (continuous_snd.matrix_transpose.matrix_mul continuous_snd)).matrix_trace

private lemma tangent_cost (ht : ∀ v, v ⬝ᵥ p = 0 → v ⬝ᵥ (M *ᵥ v) ≤ 0)
    (B : Mat n) (hB : B *ᵥ p = 0) : 0 ≤ cost M (Bᵀ * B) := by
  unfold cost
  apply mul_nonneg_of_nonpos_of_nonpos (by norm_num)
  rw [trace_mul_cycle', Matrix.trace]
  refine Finset.sum_nonpos fun i _ => ?_
  change B i ⬝ᵥ (M *ᵥ B i) ≤ 0
  exact ht _ (congrFun hB i)

/-- Uniform control as both arguments move. For each factor either the
kernel constraint fails or the cost is strictly above -ε. This is open,
so compactness gives a single neighborhood valid for all the factors. -/
private lemma uniform_cost (L : ℝ) (ht : ∀ v, v ⬝ᵥ p = 0 → v ⬝ᵥ (M *ᵥ v) ≤ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q : Vec n, ∀ N : Mat n,
      (∀ i, |q i - p i| < δ) → (∀ i j, |N i j - M i j| < δ) →
      ∀ a : Mat n, aᵀ = a → (∀ v, 0 ≤ v ⬝ᵥ (a *ᵥ v)) → a *ᵥ q = 0 →
        (∀ v, v ⬝ᵥ (a *ᵥ v) ≤ L * (v ⬝ᵥ v)) → -ε ≤ cost N a := by
  let K := Metric.closedBall (0 : Mat n) (Real.sqrt L)
  let G := {z : (Vec n × Mat n) × Mat n | z.2 *ᵥ z.1.1 ≠ 0} ∪
    {z : (Vec n × Mat n) × Mat n | -ε < cost z.1.2 (z.2ᵀ * z.2)}
  have ho : IsOpen G := by
    apply IsOpen.union
    · exact isOpen_ne_fun (continuous_snd.matrix_mulVec continuous_fst.fst) continuous_const
    · exact isOpen_lt continuous_const
        (cost_continuous.comp (continuous_fst.snd.prodMk continuous_snd))
  have hg : ({(p, M)} : Set (Vec n × Mat n)) ×ˢ K ⊆ G := by
    rintro ⟨x, B⟩ ⟨hx, -⟩
    change x = (p, M) at hx
    subst x
    by_cases h : B *ᵥ p = 0
    · exact Or.inr ((neg_neg_of_pos hε).trans_le (tangent_cost ht B h))
    · exact Or.inl h
  obtain ⟨U, V, hu, -, hp, hk, huv⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_closedBall _ _) ho hg
  obtain ⟨δ, hd, hu'⟩ := Metric.mem_nhds_iff.mp (hu.mem_nhds (hp (mem_singleton _)))
  refine ⟨δ, hd, ?_⟩
  intro q N hq hN a hs hpos hker hcap
  obtain ⟨B, hb, he, rfl⟩ := factor hs hpos hker hcap
  have hx : (q, N) ∈ U := by
    apply hu'
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_eq_norm_sub, dist_eq_norm_sub,
      pi_norm_lt_iff hd, Matrix.norm_lt_iff hd]
    exact ⟨hq, hN⟩
  have h : B *ᵥ q ≠ 0 ∨ -ε < cost N (Bᵀ * B) := huv (show ((q, N), B) ∈ U ×ˢ V from
    ⟨hx, hk hb⟩)
  exact (h.resolve_left (not_not.mpr he)).le

private def costs (k : ℕ) (L : ℝ) (p : Vec n) (M : Mat n) : Set ℝ :=
  {r | ∃ a : Mat n, Admissible k L p a ∧ r = cost M a}

private lemma pdeF_eq : pdeF n k L p M = sInf (costs k L p M) := by
  simp only [pdeF, costs, Admissible, cost, and_assoc]

private lemma cost_bound (M : Mat n) (L d : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : Mat n), dist N M ≤ d →
      ∀ (q : Vec n) (r : ℝ), r ∈ costs k L q N → |r| ≤ C := by
  have hc := (isCompact_closedBall M d).prod
    (isCompact_closedBall (0 : Mat n) (Real.sqrt L))
  obtain ⟨C, hC⟩ := hc.bddAbove_image cost_continuous.abs.continuousOn
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  rintro N hN q r ⟨a, ⟨hs, hpos, hker, -, hcap⟩, rfl⟩
  obtain ⟨B, hb, -, rfl⟩ := factor hs hpos hker hcap
  exact (hC (mem_image_of_mem _ (x := (N, B)) ⟨hN, hb⟩)).trans (le_max_left C 0)

private lemma costs_bdd : BddBelow (costs k L p M) := by
  obtain ⟨C, -, hC⟩ := cost_bound (k := k) M L 0
  exact ⟨-C, fun r hr => (abs_le.mp (hC M (dist_self M).le p r hr)).1⟩

private lemma costs_mono (hL : 1 ≤ L) : costs k 1 p M ⊆ costs k L p M := by
  rintro r ⟨a, ⟨hs, hpos, hker, hw, hcap⟩, he⟩
  exact ⟨a, ⟨hs, hpos, hker, hw, fun x =>
    (hcap x).trans (mul_le_mul_of_nonneg_right hL (sq_nonneg_vec x))⟩, he⟩

private lemma pdeF_mono (hL : 1 ≤ L) : pdeF n k L p M ≤ pdeF n k 1 p M := by
  rw [pdeF_eq, pdeF_eq]
  by_cases h : (costs k L p M).Nonempty
  · obtain ⟨_, a, ha, -⟩ := h
    obtain ⟨P, hP, -⟩ := compress ha
    exact csInf_le_csInf costs_bdd ⟨cost M P, P, hP, rfl⟩ (costs_mono hL)
  · have he := mt (Set.Nonempty.mono (costs_mono hL)) h
    rw [not_nonempty_iff_eq_empty.mp h, not_nonempty_iff_eq_empty.mp he]

private lemma pdeF_near (k : ℕ) (hL : 1 ≤ L)
    (ht : ∀ v, v ⬝ᵥ p = 0 → v ⬝ᵥ (M *ᵥ v) ≤ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q : Vec n, ∀ N : Mat n,
      (∀ i, |q i - p i| < δ) → (∀ i j, |N i j - M i j| < δ) →
        pdeF n k 1 q N ≤ pdeF n k L q N + ε := by
  obtain ⟨δ, hd, hu⟩ := uniform_cost L ht hε
  refine ⟨δ, hd, ?_⟩
  intro q N hq hN
  rw [pdeF_eq, pdeF_eq, ← sub_le_iff_le_add]
  by_cases h : (costs k L q N).Nonempty
  · apply le_csInf h
    rintro r ⟨a, ha, rfl⟩
    obtain ⟨P, hP, hle⟩ := compress ha
    have h₁ : sInf (costs k 1 q N) ≤ cost N P :=
      csInf_le costs_bdd ⟨P, hP, rfl⟩
    obtain ⟨hs, -, hker, -, hcap⟩ := ha
    obtain ⟨hsP, hposP, hkerP, -, -⟩ := hP
    have h₂ : -ε ≤ cost N (a - P) := by
      apply hu q N hq hN
      · rw [transpose_sub, hs, hsP]
      · intro v
        rw [sub_mulVec, dotProduct_sub]
        exact sub_nonneg.mpr (hle v)
      · rw [sub_mulVec, hker, hkerP, sub_zero]
      · intro v
        rw [sub_mulVec, dotProduct_sub]
        exact (sub_le_self _ (hposP v)).trans (hcap v)
    rw [show cost N (a - P) = cost N a - cost N P by
      unfold cost
      rw [Matrix.mul_sub, trace_sub, _root_.mul_sub]] at h₂
    linarith only [h₁, h₂]
  · have he := mt (Set.Nonempty.mono (costs_mono hL)) h
    rw [not_nonempty_iff_eq_empty.mp h, not_nonempty_iff_eq_empty.mp he]
    exact sub_le_self _ hε.le

private def nearby (k : ℕ) (L : ℝ) (p : Vec n) (M : Mat n) (d : ℝ) : Set ℝ :=
  {r | ∃ (q : Vec n) (N : Mat n), Nᵀ = N ∧
    (∀ i, |q i - p i| < d) ∧ (∀ i j, |N i j - M i j| < d) ∧ r = pdeF n k L q N}

private lemma center {d : ℝ} (hs : Mᵀ = M) (hd : 0 < d) :
    pdeF n k L p M ∈ nearby k L p M d :=
  ⟨p, M, hs, fun _ => by simpa using hd, fun _ _ => by simpa using hd, rfl⟩

private lemma nearby_bdd {d : ℝ} (hd : 0 < d) :
    BddBelow (nearby k L p M d) ∧ BddAbove (nearby k L p M d) := by
  obtain ⟨C, hc, hb⟩ := cost_bound (k := k) M L d
  have h : ∀ r ∈ nearby k L p M d, -C ≤ r ∧ r ≤ C := by
    rintro r ⟨q, N, -, -, hN, rfl⟩
    have hdN : dist N M < d := by
      rw [dist_eq_norm_sub, Matrix.norm_lt_iff hd]
      exact hN
    rw [pdeF_eq]
    by_cases he : (costs k L q N).Nonempty
    · have ht (r) (hr : r ∈ costs k L q N) := abs_le.mp (hb N hdN.le q r hr)
      refine ⟨le_csInf he (fun r hr => (ht r hr).1), ?_⟩
      obtain ⟨r, hr⟩ := he
      exact (csInf_le costs_bdd hr).trans (ht r hr).2
    · rw [not_nonempty_iff_eq_empty.mp he, Real.sInf_empty]
      exact ⟨neg_nonpos.mpr hc, hc⟩
  exact ⟨⟨-C, fun r hr => (h r hr).1⟩, ⟨C, fun r hr => (h r hr).2⟩⟩

private def extrema (g : Set ℝ → ℝ) (k : ℕ) (L : ℝ) (p : Vec n) (M : Mat n) : Set ℝ :=
  {r | ∃ d : ℝ, 0 < d ∧ r = g (nearby k L p M d)}

private lemma lower_mono (hL : 1 ≤ L) (hs : Mᵀ = M) :
    pdeFLower n k L p M ≤ pdeFLower n k 1 p M := by
  change sSup (extrema sInf k L p M) ≤ sSup (extrema sInf k 1 p M)
  have hb : BddAbove (extrema sInf k 1 p M) := by
    refine ⟨pdeF n k 1 p M, ?_⟩
    rintro r ⟨d, hd, rfl⟩
    exact csInf_le (nearby_bdd hd).1 (center hs hd)
  refine csSup_le ⟨_, 1, one_pos, rfl⟩ ?_
  rintro r ⟨d, hd, rfl⟩
  refine le_trans ?_ (le_csSup hb ⟨d, hd, rfl⟩)
  apply le_csInf ⟨_, center hs hd⟩
  rintro s ⟨q, N, hN, hq, hNM, rfl⟩
  exact (csInf_le (nearby_bdd hd).1 ⟨q, N, hN, hq, hNM, rfl⟩).trans (pdeF_mono hL)

/-- Shrink the radius to enforce the pointwise comparison with error ε,
then let ε decrease to zero before taking the outer infimum. -/
private lemma upper_le {A B : ℝ} (hs : Mᵀ = M)
    (h : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ q : Vec n, ∀ N : Mat n,
      (∀ i, |q i - p i| < δ) → (∀ i j, |N i j - M i j| < δ) →
      pdeF n k A q N ≤ pdeF n k B q N + ε) :
    pdeFUpper n k A p M ≤ pdeFUpper n k B p M := by
  change sInf (extrema sSup k A p M) ≤ sInf (extrema sSup k B p M)
  have hb : BddBelow (extrema sSup k A p M) := by
    refine ⟨pdeF n k A p M, ?_⟩
    rintro r ⟨d, hd, rfl⟩
    exact le_csSup (nearby_bdd hd).2 (center hs hd)
  refine le_csInf ⟨_, 1, one_pos, rfl⟩ ?_
  rintro r ⟨d, hd, rfl⟩
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨δ, hδ, hu⟩ := h ε hε
  have hm := lt_min hd hδ
  refine le_trans (csInf_le hb ⟨min d δ, hm, rfl⟩) ?_
  apply csSup_le ⟨_, center hs hm⟩
  rintro s ⟨q, N, hN, hq, hNM, rfl⟩
  refine (hu q N (fun i => (lt_min_iff.mp (hq i)).2)
    (fun i j => (lt_min_iff.mp (hNM i j)).2)).trans (add_le_add_left ?_ _)
  exact le_csSup (nearby_bdd hd).2 ⟨q, N, hN, fun i => (lt_min_iff.mp (hq i)).1,
    fun i j => (lt_min_iff.mp (hNM i j)).1, rfl⟩

end CapTransfer

open CapTransfer

theorem OMA.solution : OMA.R_finance_relative_arbitrage_eigenvalue_bound_R1.H4 := by
  intro n k _ _ _ L hL p M hs
  refine ⟨lower_mono hL hs, fun ht => le_antisymm (upper_le hs ?_) (upper_le hs ?_)⟩
  · intro ε hε
    exact ⟨1, one_pos, fun _ _ _ _ => (pdeF_mono hL).trans (le_add_of_nonneg_right hε.le)⟩
  · exact fun _ hε => pdeF_near k hL ht hε

end
