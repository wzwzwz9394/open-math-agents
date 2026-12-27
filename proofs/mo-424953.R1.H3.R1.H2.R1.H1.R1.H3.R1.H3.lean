import OMAReductions.R_mo_424953_R1_H3_R1_H2_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_424953_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3

open Set Function Topology
open scoped BigOperators

namespace LinkGeometry

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private abbrev GeomReal (m : ℕ) (T : Finset (Finset (Fin m))) : Type :=
  {x : Fin m → ℝ // (∀ v, 0 ≤ x v) ∧ (∑ v, x v = 1) ∧
    ∃ t ∈ T, ∀ v, x v ≠ 0 → v ∈ t}

/-- Points of `GeomReal m T` supported on a simplex `t`. -/
private abbrev simplexSet {m : ℕ} {T : Finset (Finset (Fin m))} (t : Finset (Fin m)) :
    Set (GeomReal m T) :=
  {x | ∀ v, x.1 v ≠ 0 → v ∈ t}

/-- A vertex whose link in `T` is a simple cycle of length at least 3. -/
private abbrev IsInteriorVertex {m : ℕ} (T : Finset (Finset (Fin m))) (v : Fin m) : Prop :=
  ∃ (d : ℕ) (_ : 3 ≤ d) (cyc : Fin d → Fin m),
    Function.Injective cyc ∧ (∀ k, cyc k ≠ v) ∧
    (∀ t : Finset (Fin m), (t ∈ T ∧ v ∈ t) ↔
      ∃ k : Fin d, t = {v, cyc k, cyc ⟨(k.val + 1) % d, Nat.mod_lt _ (by omega)⟩})

/-- A vertex whose link in `T` is a simple path of length at least 1 (at least 2 neighbors). -/
private abbrev IsBoundaryVertex {m : ℕ} (T : Finset (Finset (Fin m))) (v : Fin m) : Prop :=
  ∃ (d : ℕ) (_ : 2 ≤ d) (pth : Fin d → Fin m),
    Function.Injective pth ∧ (∀ k, pth k ≠ v) ∧
    (∀ t : Finset (Fin m), (t ∈ T ∧ v ∈ t) ↔
      ∃ (k : ℕ) (hk : k + 1 < d),
        t = {v, pth ⟨k, by omega⟩, pth ⟨k + 1, hk⟩})

private noncomputable abbrev affineMap {m : ℕ} {T : Finset (Finset (Fin m))}
    (p : Fin m → E2) (x : GeomReal m T) : E2 :=
  ∑ v : Fin m, x.1 v • p v

private lemma isClosed_simplexSet {m : ℕ} {T : Finset (Finset (Fin m))} (t : Finset (Fin m)) :
    IsClosed (simplexSet (T := T) t) := by
  have heq : simplexSet (T := T) t = ⋂ (v : Fin m) (_ : v ∉ t), {x : GeomReal m T | x.1 v = 0} := by
    ext x
    simp only [simplexSet, mem_ofPred_eq, mem_iInter]
    constructor
    · intro hx v hv
      by_contra hne
      exact hv (hx v hne)
    · intro hx v hne
      by_contra hv
      exact hne (hx v hv)
  rw [heq]
  exact isClosed_iInter fun v => isClosed_iInter fun _ =>
    isClosed_eq ((continuous_apply v).comp continuous_subtype_val) continuous_const

private lemma isCompact_geomReal (m : ℕ) (T : Finset (Finset (Fin m))) :
    CompactSpace (GeomReal m T) := by
  let S : Set (Fin m → ℝ) :=
    {x | (∀ v, 0 ≤ x v) ∧ (∑ v, x v = 1) ∧ ∃ t ∈ T, ∀ v, x v ≠ 0 → v ∈ t}
  have hS_sub : S ⊆ stdSimplex ℝ (Fin m) := fun x hx => ⟨hx.1, hx.2.1⟩
  have hS_closed : IsClosed S := by
    have h1 : S = stdSimplex ℝ (Fin m) ∩
        ⋃ t ∈ (T : Set (Finset (Fin m))), ⋂ (v : Fin m) (_ : v ∉ t), {x : Fin m → ℝ | x v = 0} := by
      ext x
      simp only [S, stdSimplex, mem_ofPred_eq, mem_inter_iff, mem_iUnion, mem_iInter, Finset.mem_coe]
      constructor
      · rintro ⟨h0, h1, t, ht, hsupp⟩
        refine ⟨⟨h0, h1⟩, t, ht, fun v hv => ?_⟩
        by_contra hne
        exact hv (hsupp v hne)
      · rintro ⟨⟨h0, h1⟩, t, ht, hzero⟩
        refine ⟨h0, h1, t, ht, fun v hne => ?_⟩
        by_contra hv
        exact hne (hzero v hv)
    rw [h1]
    refine (isClosed_stdSimplex (𝕜 := ℝ) (ι := Fin m)).inter ?_
    exact T.finite_toSet.isClosed_biUnion fun t _ =>
      isClosed_iInter fun v => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply v) continuous_const
  have hS_comp : IsCompact S := (isCompact_stdSimplex (𝕜 := ℝ) (ι := Fin m)).of_isClosed_subset hS_closed hS_sub
  exact isCompact_iff_compactSpace.mp hS_comp

private lemma continuous_affineMap {m : ℕ} {T : Finset (Finset (Fin m))} (p : Fin m → E2) :
    Continuous (affineMap (T := T) p) := by
  unfold affineMap
  exact continuous_finsetSum Finset.univ fun v _ =>
    ((continuous_apply v).comp continuous_subtype_val).smul continuous_const

private noncomputable def vertexPoint {m : ℕ} {T : Finset (Finset (Fin m))}
    (v : Fin m) (hv : ∃ t ∈ T, v ∈ t) : GeomReal m T := by
  classical
  refine ⟨fun w => if w = v then 1 else 0, ?_, ?_, ?_⟩
  · intro w
    dsimp only
    split_ifs <;> norm_num
  · simp
  · obtain ⟨t, ht, hvt⟩ := hv
    refine ⟨t, ht, fun w hw => ?_⟩
    by_cases h : w = v
    · exact h ▸ hvt
    · simp [h] at hw

private lemma affineMap_vertexPoint {m : ℕ} {T : Finset (Finset (Fin m))}
    (p : Fin m → E2) (v : Fin m) (hv : ∃ t ∈ T, v ∈ t) :
    affineMap p (vertexPoint v hv) = p v := by
  classical
  unfold affineMap vertexPoint
  simp


private abbrev det (x y : E2) : ℝ := x 0 * y 1 - x 1 * y 0

private lemma smul_of_det_zero {x y : E2} (hx : x ≠ 0) (h : det x y = 0) :
    ∃ c : ℝ, y = c • x := by
  by_cases h₀ : x 0 = 0
  · have h₁ : x 1 ≠ 0 := by
      intro h₁
      apply hx
      apply PiLp.ext
      intro i
      fin_cases i
      · exact h₀
      · exact h₁
    have hy₀ : y 0 = 0 := by
      have hh : x 1 * y 0 = 0 := by simpa only [det, h₀, zero_mul, zero_sub, neg_eq_zero] using h
      exact (mul_eq_zero.mp hh).resolve_left h₁
    refine ⟨y 1 / x 1, ?_⟩
    apply PiLp.ext
    intro i
    fin_cases i
    · change y 0 = (y 1 / x 1) * x 0
      simp [h₀, hy₀]
    · change y 1 = (y 1 / x 1) * x 1
      rw [div_mul_cancel₀ _ h₁]
  · refine ⟨y 0 / x 0, ?_⟩
    apply PiLp.ext
    intro i
    fin_cases i
    · change y 0 = (y 0 / x 0) * x 0
      rw [div_mul_cancel₀ _ h₀]
    · change y 1 = (y 0 / x 0) * x 1
      apply (eq_div_iff h₀).mpr (show y 1 * x 0 = y 0 * x 1 by
        dsimp only [det] at h
        linear_combination h) |>.trans
      ring

private lemma used_injective {m : ℕ} {T : Finset (Finset (Fin m))} {p : Fin m → E2}
    (hp : Injective (affineMap (T := T) p)) {a b : Fin m}
    (ha : ∃ t ∈ T, a ∈ t) (hb : ∃ t ∈ T, b ∈ t) (h : p a = p b) : a = b := by
  classical
  by_contra hne
  have he : vertexPoint a ha = vertexPoint b hb :=
    hp ((affineMap_vertexPoint p a ha).trans (h.trans (affineMap_vertexPoint p b hb).symm))
  have hh := congrArg (fun z : GeomReal m T => z.1 a) he
  norm_num [vertexPoint, hne] at hh

private noncomputable def weights {m : ℕ} {T : Finset (Finset (Fin m))} {v w a : Fin m}
    (ht : {v, w, a} ∈ T) (hvw : v ≠ w) (hva : v ≠ a) (hwa : w ≠ a)
    (s t : ℝ) (hs : 0 ≤ s) (ht' : 0 ≤ t) (hst : s + t ≤ 1) : GeomReal m T := by
  classical
  let f (i : Fin m) := if i = v then 1 - s - t else if i = w then s else if i = a then t else 0
  have hmem (i : Fin m) (hi : i ∉ ({v, w, a} : Finset (Fin m))) : f i = 0 := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    simp [f, hi.1, hi.2.1, hi.2.2]
  refine ⟨f, fun i => ?_, ?_, {v, w, a}, ht, fun i hi => by
    by_contra hn
    exact hi (hmem i hn)⟩
  · dsimp only [f]
    split_ifs <;> linarith
  · rw [← Finset.sum_subset (Finset.subset_univ ({v, w, a} : Finset (Fin m)))
        (fun i _ hi => hmem i hi),
        Finset.sum_insert (by simp [hvw, hva]), Finset.sum_insert (by simp [hwa]), Finset.sum_singleton]
    simp only [f, hwa.symm, hva.symm, hvw.symm, ↓reduceIte]
    ring

private theorem affine_weights {m : ℕ} {T : Finset (Finset (Fin m))} (p : Fin m → E2)
    {v w a : Fin m} (ht : {v, w, a} ∈ T) (hvw : v ≠ w) (hva : v ≠ a) (hwa : w ≠ a)
    (s t : ℝ) (hs : 0 ≤ s) (ht' : 0 ≤ t) (hst : s + t ≤ 1) :
    affineMap p (weights ht hvw hva hwa s t hs ht' hst) =
      p v + s • (p w - p v) + t • (p a - p v) := by
  classical
  unfold affineMap
  rw [← Finset.sum_subset (Finset.subset_univ ({v, w, a} : Finset (Fin m))) (fun i _ hi => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    simp [weights, hi.1, hi.2.1, hi.2.2]),
    Finset.sum_insert (by simp [hvw, hva]), Finset.sum_insert (by simp [hwa]), Finset.sum_singleton]
  simp only [weights, hwa.symm, hva.symm, hvw.symm, ↓reduceIte]
  module

private theorem collision {m : ℕ} {T : Finset (Finset (Fin m))} {p : Fin m → E2}
    (hp : Injective (affineMap (T := T) p)) {v w a b : Fin m}
    (ha : {v, w, a} ∈ T) (hb : {v, w, b} ∈ T) (hvw : v ≠ w)
    (hva : v ≠ a) (hwa : w ≠ a) (hvb : v ≠ b) (hwb : w ≠ b)
    {l u : ℝ} (hl : 0 ≤ l)
    (h : p b - p v = l • (p a - p v) + u • (p w - p v)) :
    a = b ∧ l ≠ 0 := by
  classical
  let e : ℝ := 1 / (4 * (|u| + l + 1))
  have hden : 0 < 4 * (|u| + l + 1) := by linarith [abs_nonneg u]
  have he : 0 < e := by exact div_pos zero_lt_one hden
  have hprod : e * (|u| + l + 1) = 1/4 := by
    dsimp [e]
    have hne : |u| + l + 1 ≠ 0 := by linarith
    field_simp
  have hₒ : -(e * |u|) ≤ e*u ∧ e*u ≤ e*|u| := by
    constructor
    · simpa only [mul_neg] using mul_le_mul_of_nonneg_left (neg_abs_le u) he.le
    · exact mul_le_mul_of_nonneg_left (le_abs_self u) he.le
  have hal : 0 ≤ e*l := mul_nonneg he.le hl
  have hau : 0 ≤ 1/2+e*u := by nlinarith [hₒ.1]
  have hasum : (1/2+e*u)+e*l ≤ 1 := by nlinarith [hₒ.2]
  have hbsum : 1/2+e ≤ 1 := by nlinarith [mul_nonneg he.le (abs_nonneg u)]
  let za := weights ha hvw hva hwa (1/2+e*u) (e*l) hau hal hasum
  let zb := weights hb hvw hvb hwb (1/2) e (by norm_num) he.le hbsum
  have heq : affineMap p za = affineMap p zb := by
    rw [affine_weights, affine_weights, h]
    module
  have hc : za = zb := hp heq
  have hcoord := congrArg (fun z : GeomReal m T => z.1 b) hc
  simp only [za, zb, weights, hvb.symm, hwb.symm, ↓reduceIte] at hcoord
  by_cases hab : a = b
  · subst b
    rw [if_pos rfl] at hcoord
    exact ⟨rfl, fun hlz => by rw [hlz, mul_zero] at hcoord; linarith⟩
  · rw [if_neg (Ne.symm hab)] at hcoord
    linarith

private theorem det_ne {m : ℕ} {T : Finset (Finset (Fin m))} {p : Fin m → E2}
    (hp : Injective (affineMap (T := T) p)) {v w a : Fin m}
    (ha : {v, w, a} ∈ T) (hvw : v ≠ w) (hva : v ≠ a) (hwa : w ≠ a) :
    det (p w - p v) (p a - p v) ≠ 0 := by
  classical
  intro h
  have hpwv : p w - p v ≠ 0 := by
    intro hh
    exact hvw.symm (used_injective hp ⟨_, ha, by simp⟩ ⟨_, ha, by simp⟩ (sub_eq_zero.mp hh))
  obtain ⟨u, hu⟩ := smul_of_det_zero hpwv h
  exact (collision hp ha ha hvw hva hwa hva hwa le_rfl (by simpa using hu)).2 rfl


private theorem near_segment (z q : E2) {r : ℝ} (hr : 0 < r) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ z + t • (q - z) ∈ Metric.ball z r := by
  let t := min (1/2) (r / (2 * (‖q-z‖+1)))
  have ht : 0 < t := lt_min (by norm_num) (div_pos hr (by positivity))
  refine ⟨t, ht, (min_le_left _ _).trans_lt (by norm_num), ?_⟩
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
  calc
    t * ‖q-z‖ ≤ t*(‖q-z‖+1) := by nlinarith
    _ ≤ (r / (2 * (‖q-z‖+1))) * (‖q-z‖+1) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
    _ = r/2 := by field_simp
    _ < r := half_lt_self hr

private theorem det_dense {x z : E2} (hx : x ≠ 0) :
    Dense {q : E2 | det x (q-z) ≠ 0} := by
  let q : E2 := z + WithLp.toLp 2 ![-x 1, x 0]
  have hq : det x (q-z) ≠ 0 := by
    have he : q-z = WithLp.toLp 2 ![-x 1, x 0] := add_sub_cancel_left _ _
    rw [he]
    have ho : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra! h
      apply hx
      apply PiLp.ext
      intro i
      fin_cases i
      · exact h.1
      · exact h.2
    change x 0 * x 0 - x 1 * (-x 1) ≠ 0
    rcases ho with h | h <;> nlinarith [sq_pos_of_ne_zero h, sq_nonneg (x 0), sq_nonneg (x 1)]
  apply Metric.dense_iff.mpr
  intro y r hr
  by_cases hy : det x (y-z) ≠ 0
  · exact ⟨y, Metric.mem_ball_self hr, hy⟩
  · obtain ⟨t, ht, _, hb⟩ := near_segment y q hr
    refine ⟨_, hb, ?_⟩
    change det x (y + t • (q-y) - z) ≠ 0
    have hy' := not_not.mp hy
    have he : det x (y + t • (q-y) - z) =
        (1-t)*det x (y-z) + t*det x (q-z) := by
      simp only [det, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [he, hy', mul_zero, zero_add]
    exact mul_ne_zero ht.ne' hq

private theorem det_open (x z : E2) : IsOpen {q : E2 | det x (q-z) ≠ 0} := by
  change IsOpen ((fun q => det x (q-z)) ⁻¹' ({0} : Set ℝ)ᶜ)
  apply isClosed_singleton.isOpen_compl.preimage
  simp only [det, PiLp.sub_apply]
  fun_prop

private theorem convex_punctured {K : Set E2} (hc : Convex ℝ K)
    (hi : (interior K).Nonempty) (z : E2) : IsPreconnected (K \ {z}) := by
  by_cases hn : (K \ {z}).Nonempty
  · refine IsConnected.isPreconnected (IsPathConnected.isConnected ?_)
    refine isPathConnected_iff.mpr ⟨hn, fun x hx y hy => ?_⟩
    have hd (u : E2) (hu : u ≠ z) := det_dense (z := z) (sub_ne_zero.mpr hu)
    have hU : IsOpen (interior K ∩ {q : E2 | det (x-z) (q-z) ≠ 0}) :=
      isOpen_interior.inter (det_open _ _)
    obtain ⟨w₀, hw₀K, hw₀x⟩ := (hd x hx.2).inter_open_nonempty _ isOpen_interior hi
    obtain ⟨w, ⟨hwK, hwx⟩, hwy⟩ := (hd y hy.2).inter_open_nonempty _ hU
      ⟨w₀, hw₀K, hw₀x⟩
    have join (u : E2) (hu : u ∈ K \ {z}) (hdet : det (u-z) (w-z) ≠ 0) :
        JoinedIn (K \ {z}) u w := by
      apply JoinedIn.of_segment_subset
      intro a ha
      refine ⟨hc.segment_subset hu.1 (interior_subset hwK) ha, ?_⟩
      change a ≠ z
      intro ha
      subst a
      obtain ⟨t, ht, hz⟩ := (segment_eq_image ℝ u w ▸ ha)
      have hq : det (u-z) ((1-t) • u + t • w - z) = t * det (u-z) (w-z) := by
        simp only [det, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      change (1-t) • u + t • w = z at hz
      rw [hz] at hq
      have hzero : t = 0 := by
        have hh : t * det (u-z) (w-z) = 0 := by simpa only [sub_self, det, PiLp.zero_apply, mul_zero] using hq.symm
        exact (mul_eq_zero.mp hh).resolve_right hdet
      exact hu.2 (by simpa [hzero] using hz)
    exact (join x hx hwx).trans (join y hy hwy).symm
  · rw [Set.not_nonempty_iff_eq_empty.mp hn]
    exact isPreconnected_empty

private theorem pieces_meet {K L : Set E2} (hK : Convex ℝ K) (hL : Convex ℝ L)
    {z q : E2} (hzK : z ∈ K) (hzL : z ∈ L) (hqK : q ∈ K) (hqL : q ∈ L)
    (hne : q ≠ z) {r : ℝ} (hr : 0 < r) :
    ((K ∩ (Metric.ball z r \ {z})) ∩ (L ∩ (Metric.ball z r \ {z}))).Nonempty := by
  obtain ⟨t, ht, ht', hball⟩ := near_segment z q hr
  have he : z + t • (q-z) = (1-t) • z + t • q := by module
  have h₁ : z + t • (q-z) ∈ K := he.symm ▸ hK hzK hqK (by linarith) ht.le (by ring)
  have h₂ : z + t • (q-z) ∈ L := he.symm ▸ hL hzL hqL (by linarith) ht.le (by ring)
  have hnot : z + t • (q-z) ≠ z :=
    fun h => smul_ne_zero ht.ne' (sub_ne_zero.mpr hne) (add_right_injective z (h.trans (add_zero _).symm))
  exact ⟨_, ⟨h₁, hball, hnot⟩, ⟨h₂, hball, hnot⟩⟩

private theorem piece_connected {K : Set E2} (hK : Convex ℝ K) (hKi : (interior K).Nonempty)
    {z : E2} (hz : z ∈ K) {r : ℝ} (hr : 0 < r) :
    IsPreconnected (K ∩ (Metric.ball z r \ {z})) := by
  have hz' : z ∈ closure (interior K) := by
    rw [hK.closure_interior_eq_closure_of_nonempty_interior hKi]
    exact subset_closure hz
  obtain ⟨q, hqK, hqball⟩ := Metric.mem_closure_iff.mp hz' r hr
  have hnon : (interior (K ∩ Metric.ball z r)).Nonempty := by
    rw [interior_inter, Metric.isOpen_ball.interior_eq]
    exact ⟨q, hqK, Metric.mem_ball.mpr (by rwa [dist_comm])⟩
  rw [← inter_sdiff_assoc]
  exact
    convex_punctured (hK.inter (convex_ball z r)) hnon z

private abbrev face {m : ℕ} {T : Finset (Finset (Fin m))} (p : Fin m → E2)
    (t : Finset (Fin m)) : Set E2 :=
  affineMap (T := T) p '' simplexSet (T := T) t

private theorem face_convex {m : ℕ} {T : Finset (Finset (Fin m))} (p : Fin m → E2)
    (t : Finset (Fin m)) (ht : t ∈ T) : Convex ℝ (face (T := T) p t) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
  let w (i : Fin m) := a * x.val i + b * y.val i
  have hw (i : Fin m) (hi : w i ≠ 0) : i ∈ t := by
    by_contra h
    have h₀ : x.val i = 0 := not_not.mp (mt (hx i) h)
    have h₁ : y.val i = 0 := not_not.mp (mt (hy i) h)
    exact hi (by simp [w, h₀, h₁])
  let z : GeomReal m T := ⟨w, fun i => add_nonneg (mul_nonneg ha (x.2.1 i))
    (mul_nonneg hb (y.2.1 i)), by simp [w, Finset.sum_add_distrib, ← Finset.mul_sum,
      x.2.2.1, y.2.2.1, hab], t, ht, hw⟩
  exact ⟨z, hw, by simp [affineMap, z, w, Finset.smul_sum, Finset.sum_add_distrib, add_smul, mul_smul]⟩

private theorem face_vertex {m : ℕ} {T : Finset (Finset (Fin m))} (p : Fin m → E2)
    {t : Finset (Fin m)} (ht : t ∈ T) {v : Fin m} (hv : v ∈ t) :
    p v ∈ face (T := T) p t := by
  classical
  refine ⟨vertexPoint v ⟨t, ht, hv⟩, ?_, affineMap_vertexPoint p v _⟩
  intro w hw
  by_cases h : w = v
  · simpa only [h] using hv
  · simp [vertexPoint, h] at hw

private theorem full_face {m : ℕ} {T : Finset (Finset (Fin m))} {p : Fin m → E2}
    (hp : Injective (affineMap (T := T) p)) {v w a : Fin m}
    (ha : {v, w, a} ∈ T) (hvw : v ≠ w) (hva : v ≠ a) (hwa : w ≠ a)
    (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (hst : s+t < 1) :
    p v + s • (p w-p v) + t • (p a-p v) ∈ interior (face (T := T) p {v,w,a}) := by
  classical
  let x := p w-p v
  let y := p a-p v
  let A (z : E2) := det (z-p v) y / det x y
  let B (z : E2) := det x (z-p v) / det x y
  have hn : det x y ≠ 0 := det_ne hp ha hvw hva hwa
  have hA : Continuous A := by
    dsimp only [A, det, PiLp.sub_apply]
    fun_prop
  have hB : Continuous B := by
    dsimp only [B, det, PiLp.sub_apply]
    fun_prop
  let U : Set E2 := {z | 0 < A z} ∩ {z | 0 < B z} ∩ {z | A z + B z < 1}
  have hU : IsOpen U :=
    ((isOpen_lt continuous_const hA).inter (isOpen_lt continuous_const hB)).inter
      (isOpen_lt (hA.add hB) continuous_const)
  have heval (s t : ℝ) :
      A (p v + s • x + t • y) = s ∧ B (p v + s • x + t • y) = t := by
    constructor
    · apply (div_eq_iff hn).mpr
      simp only [det, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    · apply (div_eq_iff hn).mpr
      simp only [det, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
  have heq (z : E2) : z = p v + A z • x + B z • y := by
    let Z := z - p v
    have hBz : B z * det x y = det x Z := div_mul_cancel₀ _ hn
    have hAz : A z * det x y = det Z y := div_mul_cancel₀ _ hn
    have hlin : det x (Z - B z • y) = 0 := by
      dsimp only [det] at hBz ⊢
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination -hBz
    have hx : x ≠ 0 := by
      intro hx
      exact hn (by simp [det, hx])
    obtain ⟨u, hu⟩ := smul_of_det_zero hx hlin
    have hu' : Z = u • x + B z • y := by rw [← hu]; abel
    have hut : u * det x y = det Z y := by
      rw [hu']
      simp only [det, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have he : u = A z := mul_right_cancel₀ hn (hut.trans hAz.symm)
    rw [he] at hu'
    calc z = p v + Z := by dsimp [Z]; abel
      _ = p v + A z • x + B z • y := by rw [hu']; abel
  have hsub : U ⊆ face (T := T) p {v,w,a} := by
    rintro z ⟨⟨hzA, hzB⟩, hz⟩
    let q := weights ha hvw hva hwa (A z) (B z) hzA.le hzB.le hz.le
    refine ⟨q, ?_, (affine_weights p ha hvw hva hwa _ _ _ _ _).trans (heq z).symm⟩
    intro j hj
    by_contra hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    exact hj (by simp [q, weights, hn.1, hn.2.1, hn.2.2])
  apply interior_maximal hsub hU
  obtain ⟨h₁, h₂⟩ := heval s t
  change (0 < A (p v + s • x + t • y) ∧ 0 < B (p v + s • x + t • y)) ∧
    A (p v + s • x + t • y) + B (p v + s • x + t • y) < 1
  rw [h₁, h₂]
  exact ⟨⟨hs, ht⟩, hst⟩

private theorem face_interior_nonempty {m : ℕ} {T : Finset (Finset (Fin m))} {p : Fin m → E2}
    (hp : Injective (affineMap (T := T) p)) {t : Finset (Fin m)}
    (ht : t ∈ T) (hc : t.card = 3) : (interior (face (T := T) p t)).Nonempty := by
  classical
  obtain ⟨v, w, a, hvw, hva, hwa, rfl⟩ := Finset.card_eq_three.mp hc
  exact ⟨_, full_face hp ht hvw hva hwa (1/4) (1/4) (by norm_num) (by norm_num) (by norm_num)⟩

private theorem simplex_cases {m : ℕ} {T : Finset (Finset (Fin m))} {p : Fin m → E2}
    (hp : Injective (affineMap (T := T) p)) {t : Finset (Fin m)}
    (ht : t ∈ T) (hc : t.card = 3) {z : E2} (hz : z ∈ face (T := T) p t) :
    (∃ v ∈ t, z = p v) ∨
      (∃ u ∈ t, ∃ v ∈ t, u ≠ v ∧ ∃ s : ℝ, 0 < s ∧ s < 1 ∧ z = (1-s) • p u + s • p v) ∨
      z ∈ interior (face (T := T) p t) := by
  classical
  obtain ⟨x, hxt, rfl⟩ := hz
  let F := Finset.univ.filter (fun i : Fin m => x.val i ≠ 0)
  have hF : F ⊆ t := fun i hi => hxt i (Finset.mem_filter.mp hi).2
  have hsum : ∑ i ∈ F, x.val i = 1 := by
    rw [Finset.sum_subset (Finset.subset_univ F) (fun i _ hi => ?_), x.2.2.1]
    exact not_not.mp (by simpa [F] using hi)
  have haff : affineMap p x = ∑ i ∈ F, x.val i • p i := by
    unfold affineMap
    symm
    apply Finset.sum_subset (Finset.subset_univ F)
    intro i _ hi
    have hz : x.val i = 0 := not_not.mp (by simpa [F] using hi)
    simp [hz]
  have hpos {i : Fin m} (hi : i ∈ F) : 0 < x.val i :=
    lt_of_le_of_ne (x.2.1 i) (Finset.mem_filter.mp hi).2.symm
  have hb : F.card ≤ 3 := (Finset.card_le_card hF).trans_eq hc
  interval_cases h : F.card
  · have he := Finset.card_eq_zero.mp h
    simp [he] at hsum
  · obtain ⟨v, hv⟩ := Finset.card_eq_one.mp h
    have hv₁ : v ∈ t := hF (by simp [hv])
    rw [hv, Finset.sum_singleton] at hsum haff
    exact Or.inl ⟨v, hv₁, by simp [haff, hsum]⟩
  · obtain ⟨u, v, huv, hv⟩ := Finset.card_eq_two.mp h
    have huF : u ∈ F := by simp [hv]
    have hvF : v ∈ F := by simp [hv]
    have he : x.val u + x.val v = 1 := by simpa [hv, Finset.sum_pair huv] using hsum
    refine Or.inr (Or.inl ⟨u, hF huF, v, hF hvF, huv, x.val v, hpos hvF, by linarith [hpos huF], ?_⟩)
    rw [haff, hv, Finset.sum_pair huv, show x.val u = 1-x.val v by linarith]
  · have he := Finset.eq_of_subset_of_card_le hF (by omega)
    obtain ⟨v, w, a, hvw, hva, hwa, hFa⟩ := Finset.card_eq_three.mp h
    have ht' : t = {v,w,a} := he.symm.trans hFa
    subst t
    have hv := hpos (i := v) (by simp [hFa])
    have hw := hpos (i := w) (by simp [hFa])
    have ha := hpos (i := a) (by simp [hFa])
    rw [hFa, Finset.sum_insert (by simp [hvw, hva]), Finset.sum_pair hwa] at haff hsum
    have haff' : affineMap p x = p v + x.val w • (p w-p v) + x.val a • (p a-p v) := by
      rw [haff, show x.val v = 1 - x.val w - x.val a by linarith]
      module
    rw [hFa]
    rw [hFa] at ht
    exact Or.inr (Or.inr (haff'.symm ▸ full_face hp ht hvw hva hwa _ _ hw ha (by linarith)))

open Relation

private def Touch {ι : Type} (C : ι → Set E2) (z : E2) (i j : ι) : Prop :=
  z ∈ C i ∧ z ∈ C j ∧ ∃ q ∈ C i, q ∈ C j ∧ q ≠ z

private theorem touch_symm {ι : Type} {C : ι → Set E2} {z : E2} {i j : ι}
    (h : Touch C z i j) : Touch C z j i := by
  obtain ⟨hi, hj, q, hqi, hqj, hn⟩ := h
  exact ⟨hj, hi, q, hqj, hqi, hn⟩

private theorem rev_chain {ι : Type} {C : ι → Set E2} {z : E2} {i j : ι}
    (h : ReflTransGen (Touch C z) i j) : ReflTransGen (Touch C z) j i := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact (ReflTransGen.single (touch_symm h)).trans ih

private theorem union_locally_connected {ι : Type} [Finite ι] (C : ι → Set E2) (z : E2)
    (hC : ∀ i, IsClosed (C i)) (hc : ∀ i, Convex ℝ (C i)) (hi : ∀ i, (interior (C i)).Nonempty)
    (hchain : ∀ i j, z ∈ C i → z ∈ C j → ReflTransGen (Touch C z) i j) :
    ∃ r : ℝ, 0 < r ∧ ∀ s : ℝ, 0 < s → s ≤ r →
      IsPreconnected ((⋃ i, C i) ∩ (Metric.ball z s \ {z})) := by
  let I : Set ι := {i | z ∈ C i}
  let B : Set E2 := ⋃ i ∈ Iᶜ, C i
  have hob : IsOpen Bᶜ := ((toFinite (Iᶜ : Set ι)).isClosed_biUnion fun i _ => hC i).isOpen_compl
  have hz : z ∈ Bᶜ := fun h => by
    obtain ⟨i, hzI, hzC⟩ := mem_iUnion₂.mp h
    exact hzI hzC
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp hob z hz
  refine ⟨r, hr, fun s hs hsr => ?_⟩
  have hrewrite : (⋃ i, C i) ∩ (Metric.ball z s \ {z}) =
      ⋃ i ∈ I, (C i ∩ (Metric.ball z s \ {z})) := by
    ext w
    constructor
    · rintro ⟨hw, hws⟩
      obtain ⟨i, hwi⟩ := mem_iUnion.mp hw
      have hii : i ∈ I := by
        by_contra hn
        exact hb (Metric.ball_subset_ball hsr hws.1) (mem_iUnion₂.mpr ⟨i, hn, hwi⟩)
      exact mem_iUnion₂.mpr ⟨i, hii, hwi, hws⟩
    · intro h
      obtain ⟨i, _, hw, hws⟩ := mem_iUnion₂.mp h
      exact ⟨mem_iUnion.mpr ⟨i, hw⟩, hws⟩
  rw [hrewrite]
  apply IsPreconnected.biUnion_of_reflTransGen (fun i h => piece_connected (hc i) (hi i) h hs)
  intro i hz₁ j hz₂
  refine ReflTransGen.mono ?_ _ _ (hchain i j hz₁ hz₂)
  rintro a b ⟨ha, hb, q, hqa, hqb, hne⟩
  exact ⟨pieces_meet (hc a) (hc b) ha hb hqa hqb hne hs, ha⟩

private theorem chain_numbered {ι : Type} {R : ι → ι → Prop}
    (hR : ∀ ⦃i j⦄, R i j → R j i) {N : ℕ} (g : Fin N → ι)
    (hg : ∀ (n : ℕ) (hn : n+1 < N), R (g ⟨n, by omega⟩) (g ⟨n+1, hn⟩))
    (i j : Fin N) : ReflTransGen R (g i) (g j) := by
  have hN := i.isLt
  have go (n : ℕ) (hn : n < N) : ReflTransGen R (g ⟨0, by omega⟩) (g ⟨n, hn⟩) := by
    induction n with
    | zero => exact .refl
    | succ n ih => exact (ih (by omega)).tail (hg n hn)
  have hr := go i.val i.isLt
  have rev {u v : ι} (hr : ReflTransGen R u v) : ReflTransGen R v u := by
    induction hr with
    | refl => exact .refl
    | tail _ h ih => exact (ReflTransGen.single (hR h)).trans ih
  exact (rev hr).trans (go j.val j.isLt)

private theorem old_chain {m : ℕ} {T : Finset (Finset (Fin m))} {p : Fin m → E2}
    (hp : Injective (affineMap (T := T) p)) (z : E2)
    (hlink : ∀ v, p v = z → IsInteriorVertex T v ∨ IsBoundaryVertex T v)
    (i j : T) (hzi : z ∈ face (T := T) p i) (hzj : z ∈ face (T := T) p j) :
    ReflTransGen (Touch (fun t : T => face (T := T) p t) z) i j := by
  classical
  let C (t : T) := face (T := T) p t
  have hzi' := hzi
  have hzj' := hzj
  obtain ⟨x, hxi, hzx⟩ := hzi
  obtain ⟨y, hyj, hzy⟩ := hzj
  have he := hp (hzx.trans hzy.symm)
  subst y
  change ReflTransGen (Touch C z) i j
  by_cases h : ∃ v, x.val v ≠ 0 ∧ p v ≠ z
  · obtain ⟨v, hxv, hpv⟩ := h
    exact .single ⟨hzi', hzj', p v, face_vertex p i.2 (hxi v hxv), face_vertex p j.2 (hyj v hxv), hpv⟩
  · push Not at h
    obtain ⟨v, hv⟩ : ∃ v, x.val v ≠ 0 := by
      by_contra! hn
      have h₀ := x.2.2.1
      simp [hn] at h₀
    have hvz := h v hv
    have hvi := hxi v hv
    have hvj := hyj v hv
    have hnum {d N : ℕ} (hd : 0 < d) (hNd : N ≤ d) (g : Fin d → Fin m)
        (hg : ∀ a, g a ≠ v)
        (cover : ∀ t : Finset (Fin m), (t ∈ T ∧ v ∈ t) ↔
          ∃ a : Fin N, t = {v, g ⟨a.val, a.isLt.trans_le hNd⟩,
            g ⟨(a.val+1) % d, Nat.mod_lt _ hd⟩}) :
        ReflTransGen (Touch C z) i j := by
      let cell (a : Fin N) : Finset (Fin m) :=
        {v, g ⟨a.val, a.isLt.trans_le hNd⟩, g ⟨(a.val+1) % d, Nat.mod_lt _ hd⟩}
      have mem_cell (a : Fin N) : cell a ∈ T ∧ v ∈ cell a := (cover _).mpr ⟨a, rfl⟩
      let f (a : Fin N) : T := ⟨cell a, (mem_cell a).1⟩
      obtain ⟨a, ha⟩ := (cover i).mp ⟨i.2, hvi⟩
      obtain ⟨b, hb⟩ := (cover j).mp ⟨j.2, hvj⟩
      have hei : i = f a := Subtype.ext ha
      have hej : j = f b := Subtype.ext hb
      rw [hei, hej]
      apply chain_numbered (fun _ _ h => touch_symm h) f ?_ a b
      intro n hn
      let l : Fin N := ⟨n, by omega⟩
      let r : Fin N := ⟨n+1, hn⟩
      let w := g ⟨n+1, hn.trans_le hNd⟩
      have hwl : w ∈ cell l := by
        have hm : (n+1) % d = n+1 := Nat.mod_eq_of_lt (hn.trans_le hNd)
        simp [cell, l, w, hm]
      have hwr : w ∈ cell r := by simp [cell, r, w]
      have hwz : p w ≠ z := by
        rw [← hvz]
        intro hwp
        exact hg _ (used_injective hp ⟨_, (mem_cell l).1, hwl⟩
          ⟨_, (mem_cell l).1, (mem_cell l).2⟩ hwp)
      refine ⟨?_, ?_, p w, face_vertex p (mem_cell l).1 hwl,
        face_vertex p (mem_cell r).1 hwr, hwz⟩
      · rw [← hvz]
        exact face_vertex p (mem_cell l).1 (mem_cell l).2
      · rw [← hvz]
        exact face_vertex p (mem_cell r).1 (mem_cell r).2
    rcases hlink v hvz with ⟨d, hd, g, _, hg, hcyc⟩ | ⟨d, hd, g, _, hg, hpath⟩
    · exact hnum (by omega) le_rfl g hg hcyc
    · refine hnum (N := d-1) (by omega) (by omega) g hg (fun t => (hpath t).trans ?_)
      constructor
      · rintro ⟨a, ha, rfl⟩
        refine ⟨⟨a, by omega⟩, ?_⟩
        simp only [Nat.mod_eq_of_lt ha]
      · rintro ⟨a, rfl⟩
        have h := a.isLt
        refine ⟨a.val, by omega, ?_⟩
        simp only [Nat.mod_eq_of_lt (show a.val + 1 < d by omega)]
private abbrev Side (k : ℕ) := Fin k × Bool

private def boxes {k : ℕ} (a b : Side k → ℝ) : Set E2 :=
  ⋃ i : Fin k, {z | (a (i, false) ≤ z 0 ∧ z 0 ≤ a (i, true)) ∧
    (b (i, false) ≤ z 1 ∧ z 1 ≤ b (i, true))}

private def Ordered {k : ℕ} (a b : Side k → ℝ) : Prop :=
  ∀ i, a (i, false) < a (i, true) ∧ b (i, false) < b (i, true)

private def Generic {k m : ℕ} (p : Fin m → E2) (a b : Side k → ℝ) : Prop :=
  Function.Injective a ∧ Function.Injective b ∧
  (∀ i v, a i ≠ p v 0 ∧ b i ≠ p v 1) ∧
  ∀ i j u v, u ≠ v →
    p u 0 ≠ p v 0 ∨ p u 1 ≠ p v 1 →
    (p v 0 - p u 0) * (b j - p u 1) ≠
      (p v 1 - p u 1) * (a i - p u 0)


private def box {k : ℕ} (a b : Side k → ℝ) (i : Fin k) : Set E2 :=
  {z | (a (i,false) ≤ z 0 ∧ z 0 ≤ a (i,true)) ∧
    (b (i,false) ≤ z 1 ∧ z 1 ≤ b (i,true))}

private def strictBox (a b c d : ℝ) : Set E2 :=
  {z | (a < z 0 ∧ z 0 < b) ∧ (c < z 1 ∧ z 1 < d)}

private theorem strictBox_open (a b c d : ℝ) : IsOpen (strictBox a b c d) := by
  let h (i : Fin 2) := PiLp.continuous_apply (p := 2) (β := fun _ : Fin 2 => ℝ) i
  exact ((isOpen_lt continuous_const (h 0)).inter (isOpen_lt (h 0) continuous_const)).inter
    ((isOpen_lt continuous_const (h 1)).inter (isOpen_lt (h 1) continuous_const))

private theorem strictBox_nonempty {a b c d : ℝ} (h₀ : a < b) (h₁ : c < d) :
    (strictBox a b c d).Nonempty := by
  refine ⟨WithLp.toLp 2 ![(a+b)/2, (c+d)/2], ?_⟩
  change (a < (a+b)/2 ∧ (a+b)/2 < b) ∧ (c < (c+d)/2 ∧ (c+d)/2 < d)
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private theorem box_closed {k : ℕ} (a b : Side k → ℝ) (i : Fin k) : IsClosed (box a b i) := by
  let h (j : Fin 2) := PiLp.continuous_apply (p := 2) (β := fun _ : Fin 2 => ℝ) j
  exact ((isClosed_le continuous_const (h 0)).inter (isClosed_le (h 0) continuous_const)).inter
    ((isClosed_le continuous_const (h 1)).inter (isClosed_le (h 1) continuous_const))

private theorem box_convex {k : ℕ} (a b : Side k → ℝ) (i : Fin k) : Convex ℝ (box a b i) := by
  rintro x ⟨⟨hx₀, hx₁⟩, ⟨hx₂, hx₃⟩⟩ y ⟨⟨hy₀, hy₁⟩, ⟨hy₂, hy₃⟩⟩ c d hc hd hcd
  change (a (i,false) ≤ c*x 0+d*y 0 ∧ c*x 0+d*y 0 ≤ a (i,true)) ∧
    (b (i,false) ≤ c*x 1+d*y 1 ∧ c*x 1+d*y 1 ≤ b (i,true))
  have leC {A x y : ℝ} (hx : A ≤ x) (hy : A ≤ y) : A ≤ c*x+d*y := by
    calc A = (c+d)*A := by rw [hcd, one_mul]
      _ = c*A+d*A := by ring
      _ ≤ c*x+d*y := add_le_add (mul_le_mul_of_nonneg_left hx hc) (mul_le_mul_of_nonneg_left hy hd)
  have leD {B x y : ℝ} (hx : x ≤ B) (hy : y ≤ B) : c*x+d*y ≤ B := by
    calc c*x+d*y ≤ c*B+d*B := add_le_add (mul_le_mul_of_nonneg_left hx hc) (mul_le_mul_of_nonneg_left hy hd)
      _ = (c+d)*B := by ring
      _ = B := by rw [hcd, one_mul]
  exact ⟨⟨leC hx₀ hy₀, leD hx₁ hy₁⟩, ⟨leC hx₂ hy₂, leD hx₃ hy₃⟩⟩

private theorem box_interior {k : ℕ} {a b : Side k → ℝ} {i : Fin k} {z : E2}
    (hz : z ∈ strictBox (a (i,false)) (a (i,true)) (b (i,false)) (b (i,true))) :
    z ∈ interior (box a b i) := by
  have hsub : strictBox (a (i,false)) (a (i,true)) (b (i,false)) (b (i,true)) ⊆ box a b i := by
    rintro w ⟨⟨h₀,h₁⟩,⟨h₂,h₃⟩⟩
    exact ⟨⟨h₀.le,h₁.le⟩,⟨h₂.le,h₃.le⟩⟩
  exact interior_maximal hsub (strictBox_open _ _ _ _) hz

private theorem point_in_open {U : Set E2} (hU : IsOpen U) (hn : U.Nonempty) (z : E2) :
    ∃ q ∈ U, q ≠ z := by
  let e : E2 := WithLp.toLp 2 ![1, 0]
  have he : e ≠ 0 := by
    intro h
    have h₀ : (1:ℝ) = 0 := congrArg (fun x : E2 => x 0) h
    norm_num at h₀
  obtain ⟨q, hUq, hq⟩ := (det_dense (z := z) he).inter_open_nonempty _ hU hn
  refine ⟨q, hUq, ?_⟩
  rintro rfl
  exact hq (by simp [det])

private theorem overlaps_of_interior {K L : Set E2} (hL : Convex ℝ L)
    (hLi : (interior L).Nonempty) {z : E2} (hzK : z ∈ interior K) (hzL : z ∈ L) :
    ∃ q ∈ K, q ∈ L ∧ q ≠ z := by
  obtain ⟨q, hq, hqn⟩ := point_in_open isOpen_interior hLi z
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp isOpen_interior z hzK
  obtain ⟨s, hs, hs', hb'⟩ := near_segment z q hr
  refine ⟨z + s • (q-z), interior_subset (hb hb'), ?_, ?_⟩
  · have he : z + s • (q-z) = (1-s) • z + s • q := by module
    rw [he]
    exact hL hzL (interior_subset hq) (by linarith) hs.le (by ring)
  · intro h
    exact smul_ne_zero hs.ne' (sub_ne_zero.mpr hqn) (add_right_injective z (h.trans (add_zero _).symm))

private theorem boxes_overlap {k : ℕ} {a b : Side k → ℝ} (hord : Ordered a b)
    (ha : Injective a) (hb : Injective b) {i j : Fin k} {z : E2}
    (hi : z ∈ box a b i) (hj : z ∈ box a b j) :
    ∃ q ∈ box a b i, q ∈ box a b j ∧ q ≠ z := by
  have hs (f : Side k → ℝ) (hf : Injective f) (hfi : f (i,false) < f (i,true))
      (hfj : f (j,false) < f (j,true)) (v : ℝ)
      (hi₀ : f (i,false) ≤ v) (hi₁ : v ≤ f (i,true))
      (hj₀ : f (j,false) ≤ v) (hj₁ : v ≤ f (j,true)) :
      max (f (i,false)) (f (j,false)) < min (f (i,true)) (f (j,true)) := by
    apply lt_min <;> apply max_lt
    · exact hfi
    · exact lt_of_le_of_ne (hj₀.trans hi₁) (hf.ne (by simp))
    · exact lt_of_le_of_ne (hi₀.trans hj₁) (hf.ne (by simp))
    · exact hfj
  obtain ⟨⟨hi₀, hi₁⟩, ⟨hi₂, hi₃⟩⟩ := hi
  obtain ⟨⟨hj₀, hj₁⟩, ⟨hj₂, hj₃⟩⟩ := hj
  let L := strictBox (max (a (i,false)) (a (j,false))) (min (a (i,true)) (a (j,true)))
    (max (b (i,false)) (b (j,false))) (min (b (i,true)) (b (j,true)))
  obtain ⟨q, hq, hne⟩ := point_in_open (U := L) (strictBox_open _ _ _ _)
    (strictBox_nonempty (hs a ha (hord i).1 (hord j).1 _ hi₀ hi₁ hj₀ hj₁)
      (hs b hb (hord i).2 (hord j).2 _ hi₂ hi₃ hj₂ hj₃)) z
  obtain ⟨⟨h₀,h₁⟩,⟨h₂,h₃⟩⟩ := hq
  exact ⟨q, ⟨⟨(le_max_left _ _).trans h₀.le, h₁.le.trans (min_le_left _ _)⟩,
    ⟨(le_max_left _ _).trans h₂.le, h₃.le.trans (min_le_left _ _)⟩⟩,
    ⟨⟨(le_max_right _ _).trans h₀.le, h₁.le.trans (min_le_right _ _)⟩,
    ⟨(le_max_right _ _).trans h₂.le, h₃.le.trans (min_le_right _ _)⟩⟩, hne⟩

private theorem open_imp {U : Set E2} (p : Prop) (hU : IsOpen U) :
    IsOpen {x | p → x ∈ U} := by
  by_cases hp : p
  · simpa [hp] using hU
  · simp [hp]

private theorem box_enters_face {k : ℕ} {a b : Side k → ℝ} {i : Fin k} {K : Set E2}
    (hK : Convex ℝ K) {z q : E2} (hz : z ∈ K) (hq : q ∈ K) (hneq : q ≠ z)
    (hB : z ∈ box a b i)
    (h₀ : z 0 = a (i,false) → a (i,false) ≤ q 0)
    (h₁ : z 0 = a (i,true) → q 0 ≤ a (i,true))
    (h₂ : z 1 = b (i,false) → b (i,false) ≤ q 1)
    (h₃ : z 1 = b (i,true) → q 1 ≤ b (i,true)) :
    ∃ w ∈ K, w ∈ box a b i ∧ w ≠ z := by
  let U : Set E2 :=
    ({x | a (i,false) < z 0 → a (i,false) < x 0} ∩
      {x | z 0 < a (i,true) → x 0 < a (i,true)}) ∩
    ({x | b (i,false) < z 1 → b (i,false) < x 1} ∩
      {x | z 1 < b (i,true) → x 1 < b (i,true)})
  let h (j : Fin 2) := PiLp.continuous_apply (p := 2) (β := fun _ : Fin 2 => ℝ) j
  have hU : IsOpen U :=
    ((open_imp _ (isOpen_lt continuous_const (h 0))).inter
      (open_imp _ (isOpen_lt (h 0) continuous_const))).inter
    ((open_imp _ (isOpen_lt continuous_const (h 1))).inter
      (open_imp _ (isOpen_lt (h 1) continuous_const)))
  have hzU : z ∈ U := ⟨⟨id, id⟩, ⟨id, id⟩⟩
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp hU z hzU
  obtain ⟨t, ht, ht', htball⟩ := near_segment z q hr
  let w := z + t • (q-z)
  have hwU := hb htball
  have hw_eq : w = (1-t) • z + t • q := by dsimp [w]; module
  refine ⟨w, hw_eq.symm ▸ hK hz hq (by linarith) ht.le (by ring), ?_, ?_⟩
  · obtain ⟨⟨hz₀,hz₁⟩,⟨hz₂,hz₃⟩⟩ := hB
    obtain ⟨⟨hw₀,hw₁⟩,⟨hw₂,hw₃⟩⟩ := hwU
    change (a (i,false) ≤ w 0 ∧ w 0 ≤ a (i,true)) ∧
      (b (i,false) ≤ w 1 ∧ w 1 ≤ b (i,true))
    have hl (c : Fin 2) (B : ℝ) (hL : B ≤ z c) (hQ : z c = B → B ≤ q c)
        (hW : B < z c → B < w c) : B ≤ w c := by
      rcases hL.lt_or_eq with hL | hL
      · exact (hW hL).le
      · have hh := hQ hL.symm
        rw [hw_eq]
        change B ≤ (1-t)*z c+t*q c
        rw [← hL]
        nlinarith
    have hh (c : Fin 2) (B : ℝ) (hH : z c ≤ B) (hQ : z c = B → q c ≤ B)
        (hW : z c < B → w c < B) : w c ≤ B := by
      rcases hH.lt_or_eq with hH | hH
      · exact (hW hH).le
      · have hh := hQ hH
        rw [hw_eq]
        change (1-t)*z c+t*q c ≤ B
        rw [hH]
        nlinarith
    exact ⟨⟨hl 0 _ hz₀ h₀ hw₀, hh 0 _ hz₁ h₁ hw₁⟩, ⟨hl 1 _ hz₂ h₂ hw₂, hh 1 _ hz₃ h₃ hw₃⟩⟩
  · exact fun h => smul_ne_zero ht.ne' (sub_ne_zero.mpr hneq)
      (add_right_injective z (h.trans (add_zero _).symm))

private theorem box_interior_nonempty {k : ℕ} {a b : Side k → ℝ} {i : Fin k} (h : Ordered a b) :
    (interior (box a b i)).Nonempty := by
  obtain ⟨q, hq⟩ := strictBox_nonempty (h i).1 (h i).2
  exact ⟨q, box_interior hq⟩

private theorem face_box_overlap {m k : ℕ} {T : Finset (Finset (Fin m))} {p : Fin m → E2}
    (hp : Injective (affineMap (T := T) p)) {t : Finset (Fin m)} (ht : t ∈ T)
    (hc : t.card = 3) {a b : Side k → ℝ} (hord : Ordered a b) (hgen : Generic p a b)
    {i : Fin k} {z : E2} (hz : z ∈ face (T := T) p t) (hB : z ∈ box a b i) :
    ∃ q ∈ face (T := T) p t, q ∈ box a b i ∧ q ≠ z := by
  rcases simplex_cases hp ht hc hz with ⟨v,hv,hzv⟩ | ⟨u,hu,v,hv,huv,s,hs,hs',hzuv⟩ | hI
  · have hbI : z ∈ interior (box a b i) := by
      apply box_interior
      obtain ⟨⟨h₀,h₁⟩,⟨h₂,h₃⟩⟩ := hB
      rw [hzv] at h₀ h₁ h₂ h₃ ⊢
      exact ⟨⟨lt_of_le_of_ne h₀ (hgen.2.2.1 _ v).1, lt_of_le_of_ne h₁ (hgen.2.2.1 _ v).1.symm⟩,
        ⟨lt_of_le_of_ne h₂ (hgen.2.2.1 _ v).2, lt_of_le_of_ne h₃ (hgen.2.2.1 _ v).2.symm⟩⟩
    obtain ⟨q, hq₀, hq₁, hn⟩ := overlaps_of_interior (face_convex p t ht)
      (face_interior_nonempty hp ht hc) hbI hz
    exact ⟨q, hq₁, hq₀, hn⟩
  · have hpne : p u ≠ p v := fun h => huv (used_injective hp ⟨t, ht, hu⟩ ⟨t, ht, hv⟩ h)
    have huZ : p u ≠ z := by
      intro h
      have he : s • (p v-p u) = (0 : E2) := by
        calc s • (p v-p u) = (1-s) • p u + s • p v - p u := by module
          _ = 0 := by rw [← hzuv, ← h, sub_self]
      exact smul_ne_zero hs.ne' (sub_ne_zero.mpr hpne.symm) he
    have hvZ : p v ≠ z := by
      intro h
      have he : (1-s) • (p u-p v) = (0 : E2) := by
        calc (1-s) • (p u-p v) = (1-s) • p u + s • p v - p v := by module
          _ = 0 := by rw [← hzuv, ← h, sub_self]
      exact smul_ne_zero (sub_ne_zero.mpr hs'.ne.symm) (sub_ne_zero.mpr hpne) he
    have hcoord (c : Fin 2) : z c = (1-s)*p u c+s*p v c :=
      congrArg (fun q : E2 => q c) hzuv
    have hxy : p u 0 ≠ p v 0 ∨ p u 1 ≠ p v 1 := by
      by_contra! hn
      apply hpne
      apply PiLp.ext
      intro j
      fin_cases j
      · exact hn.1
      · exact hn.2
    have hcorner (e f : Bool) (h₀ : z 0 = a (i,e)) (h₁ : z 1 = b (i,f)) : False := by
      apply hgen.2.2.2 (i,e) (i,f) u v huv hxy
      rw [← h₀, ← h₁, hcoord 0, hcoord 1]
      ring
    have hlow (c : Fin 2) : z c ≤ p u c ∨ z c ≤ p v c := by
      by_contra! h
      have h₁ := mul_pos (sub_pos.mpr hs') (sub_pos.mpr h.1)
      have h₂ := mul_pos hs (sub_pos.mpr h.2)
      nlinarith [hcoord c]
    have hhigh (c : Fin 2) : p u c ≤ z c ∨ p v c ≤ z c := by
      by_contra! h
      have h₁ := mul_pos (sub_pos.mpr hs') (sub_pos.mpr h.1)
      have h₂ := mul_pos hs (sub_pos.mpr h.2)
      nlinarith [hcoord c]
    have direction : ∃ w ∈ face (T := T) p t, w ≠ z ∧
        (z 0 = a (i,false) → a (i,false) ≤ w 0) ∧
        (z 0 = a (i,true) → w 0 ≤ a (i,true)) ∧
        (z 1 = b (i,false) → b (i,false) ≤ w 1) ∧
        (z 1 = b (i,true) → w 1 ≤ b (i,true)) := by
      by_cases h₀ : z 0 = a (i,false)
      · have hn₁ : z 0 ≠ a (i,true) := by have := (hord i).1; intro h; rw [← h, h₀] at this; exact lt_irrefl _ this
        rcases hlow 0 with hh | hh
        · exact ⟨p u, face_vertex p ht hu, huZ, fun _ => h₀ ▸ hh, fun h => (hn₁ h).elim,
            fun h => (hcorner false false h₀ h).elim, fun h => (hcorner false true h₀ h).elim⟩
        · exact ⟨p v, face_vertex p ht hv, hvZ, fun _ => h₀ ▸ hh, fun h => (hn₁ h).elim,
            fun h => (hcorner false false h₀ h).elim, fun h => (hcorner false true h₀ h).elim⟩
      by_cases h₁ : z 0 = a (i,true)
      · rcases hhigh 0 with hh | hh
        · exact ⟨p u, face_vertex p ht hu, huZ, fun h => (h₀ h).elim, fun _ => h₁ ▸ hh,
            fun h => (hcorner true false h₁ h).elim, fun h => (hcorner true true h₁ h).elim⟩
        · exact ⟨p v, face_vertex p ht hv, hvZ, fun h => (h₀ h).elim, fun _ => h₁ ▸ hh,
            fun h => (hcorner true false h₁ h).elim, fun h => (hcorner true true h₁ h).elim⟩
      by_cases h₂ : z 1 = b (i,false)
      · have hn₃ : z 1 ≠ b (i,true) := by have := (hord i).2; intro h; rw [← h, h₂] at this; exact lt_irrefl _ this
        rcases hlow 1 with hh | hh
        · exact ⟨p u, face_vertex p ht hu, huZ, fun h => (h₀ h).elim, fun h => (h₁ h).elim,
            fun _ => h₂ ▸ hh, fun h => (hn₃ h).elim⟩
        · exact ⟨p v, face_vertex p ht hv, hvZ, fun h => (h₀ h).elim, fun h => (h₁ h).elim,
            fun _ => h₂ ▸ hh, fun h => (hn₃ h).elim⟩
      by_cases h₃ : z 1 = b (i,true)
      · rcases hhigh 1 with hh | hh
        · exact ⟨p u, face_vertex p ht hu, huZ, fun h => (h₀ h).elim, fun h => (h₁ h).elim,
            fun h => (h₂ h).elim, fun _ => h₃ ▸ hh⟩
        · exact ⟨p v, face_vertex p ht hv, hvZ, fun h => (h₀ h).elim, fun h => (h₁ h).elim,
            fun h => (h₂ h).elim, fun _ => h₃ ▸ hh⟩
      exact ⟨p u, face_vertex p ht hu, huZ, fun h => (h₀ h).elim, fun h => (h₁ h).elim,
        fun h => (h₂ h).elim, fun h => (h₃ h).elim⟩
    obtain ⟨w, hw, hwn, h₀, h₁, h₂, h₃⟩ := direction
    exact box_enters_face (face_convex p t ht) hz hw hwn hB h₀ h₁ h₂ h₃
  · exact overlaps_of_interior (box_convex a b i) (box_interior_nonempty hord) hI hB

private theorem regular_union {m k : ℕ} {T : Finset (Finset (Fin m))} {p : Fin m → E2}
    (hcard : ∀ t ∈ T, t.card = 3) (hp : Injective (affineMap (T := T) p))
    {z : E2} (hlink : ∀ v, p v = z → IsInteriorVertex T v ∨ IsBoundaryVertex T v)
    {a b : Side k → ℝ} (hord : Ordered a b) (hgen : Generic p a b) :
    ∃ r : ℝ, 0 < r ∧ ∀ s : ℝ, 0 < s → s ≤ r →
      IsPreconnected ((range (affineMap (T := T) p) ∪ boxes a b) ∩ (Metric.ball z s \ {z})) := by
  classical
  let C : T ⊕ Fin k → Set E2 := Sum.elim (fun t : T => face (T := T) p t) (box a b)
  have hclosed (c : T ⊕ Fin k) : IsClosed (C c) := by
    have : CompactSpace (GeomReal m T) := isCompact_geomReal m T
    cases c with
    | inl t => exact ((isClosed_simplexSet (T := T) (t : Finset (Fin m))).isCompact.image
        (continuous_affineMap p)).isClosed
    | inr i => exact box_closed a b i
  have hconv (c : T ⊕ Fin k) : Convex ℝ (C c) := by
    cases c with
    | inl t => exact face_convex p t t.2
    | inr i => exact box_convex a b i
  have hint (c : T ⊕ Fin k) : (interior (C c)).Nonempty := by
    cases c with
    | inl t => exact face_interior_nonempty hp t.2 (hcard t t.2)
    | inr i => exact box_interior_nonempty hord
  have hmix (t : T) (i : Fin k) (ht : z ∈ C (.inl t)) (hi : z ∈ C (.inr i)) :
      Touch C z (.inl t) (.inr i) :=
    ⟨ht, hi, face_box_overlap hp t.2 (hcard t t.2) hord hgen ht hi⟩
  have hchain (c d : T ⊕ Fin k) (hc : z ∈ C c) (hd : z ∈ C d) :
      ReflTransGen (Touch C z) c d := by
    cases c with
    | inl t =>
      cases d with
      | inl u =>
        exact ReflTransGen.lift (Sum.inl : T → T ⊕ Fin k) (fun _ _ h => h)
          _ _ (old_chain hp z hlink t u hc hd)
      | inr i => exact .single (hmix t i hc hd)
    | inr i =>
      cases d with
      | inl t => exact .single (touch_symm (hmix t i hd hc))
      | inr j => exact .single ⟨hc, hd, boxes_overlap hord hgen.1 hgen.2.1 hc hd⟩
  have hr : (⋃ c, C c) = range (affineMap (T := T) p) ∪ boxes a b := by
    ext q
    constructor
    · intro h
      obtain ⟨c, hc⟩ := mem_iUnion.mp h
      cases c with
      | inl t =>
        obtain ⟨x, _, he⟩ := (show q ∈ face (T := T) p t from hc)
        exact Or.inl ⟨x, he⟩
      | inr i => exact Or.inr (mem_iUnion.mpr ⟨i, hc⟩)
    · rintro (⟨x, rfl⟩ | h)
      · obtain ⟨t, ht, hx⟩ := x.2.2.2
        exact mem_iUnion.mpr ⟨Sum.inl ⟨t, ht⟩, ⟨x, hx, rfl⟩⟩
      · obtain ⟨i, hi⟩ := mem_iUnion.mp h
        exact mem_iUnion.mpr ⟨Sum.inr i, hi⟩
  rw [← hr]
  exact union_locally_connected C z hclosed hconv hint hchain

end LinkGeometry

end OMA.P_mo_424953_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3

open OMA.P_mo_424953_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3.LinkGeometry

theorem OMA.solution : OMA.R_mo_424953_R1_H3_R1_H2_R1_H1_R1_H3_R1.H3 := by
  intro m T p U k a b hcard hp hlink hord hgen z hz hU
  exact regular_union hcard hp (fun v hv => hlink v (hv.symm ▸ hU)) hord hgen
