import OMAReductions.R_wp_reinhardt_s_conjecture_R1_H2_R1
import Mathlib

open MeasureTheory OMA.S_wp_reinhardt_s_conjecture
open scoped Pointwise

/-!
Reduce the density bound to a polygonal problem about three pairs of opposite
boundary points. We approximate from outside so that each packing constructed
for a polygon works for the original body with no change to its lattice.
-/

namespace OMA.R_wp_reinhardt_s_conjecture_R1_H2_R1_H2_R1

private lemma origin_inside {K : Set E} (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    (hs : ∀ x ∈ K, -x ∈ K) : (0 : E) ∈ interior K := by
  obtain ⟨x, hx⟩ := hi
  have h := hc.combo_interior_self_mem_interior hx (hs x (interior_subset hx))
    (show (0 : ℝ) < 1/2 by norm_num) (show (0 : ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simpa using h

private lemma neg_inside {K : Set E} (hs : ∀ x ∈ K, -x ∈ K) {x : E}
    (hx : x ∈ interior K) : -x ∈ interior K := by
  have h : Homeomorph.neg E '' K ⊆ K := by
    rintro _ ⟨y, hy, rfl⟩
    exact hs y hy
  apply interior_mono h
  rw [← (Homeomorph.neg E).image_interior]
  exact ⟨x, hx, rfl⟩

private lemma support {K : Set E} (hc : Convex ℝ K) (h0 : (0 : E) ∈ interior K)
    {u : E} (hu : u ∈ frontier K) :
    ∃ f : E →L[ℝ] ℝ, 0 < f u ∧ (∀ x ∈ K, f x ≤ f u) ∧ ∀ x ∈ interior K, f x < f u := by
  obtain ⟨f,hf⟩ := geometric_hahn_banach_open_point hc.interior isOpen_interior hu.2
  refine ⟨f, by simpa using hf 0 h0, ?_, hf⟩
  intro x hx
  have h : closure (interior K) ⊆ {z | f z ≤ f u} :=
    closure_minimal (fun z hz => (hf z hz).le) (isClosed_le f.continuous continuous_const)
  rw [hc.closure_interior_eq_closure_of_nonempty_interior ⟨0,h0⟩] at h
  exact h (subset_closure hx)

/-- A support at u takes v into the interval [-f u, 0]. Thus a positive
leading coefficient strictly larger than the other cannot occur inside. -/
private lemma sector {K : Set E} (hc : Convex ℝ K) (h0 : (0 : E) ∈ interior K)
    (hs : ∀ x ∈ K, -x ∈ K) {u v : E} (hu : u ∈ frontier K)
    (hv : v ∈ K) (hw : u + v ∈ K) {m n : ℤ}
    (hp : (m : ℝ) • u + (n : ℝ) • v ∈ interior K) (hm : 0 < m) (hn : n < m) : False := by
  obtain ⟨f,hpos,hf,hi⟩ := support hc h0 hu
  have hv' := hf _ (hs v hv)
  have hw' := hf _ hw
  have h := hi _ hp
  rw [map_neg] at hv'
  rw [map_add] at hw'
  simp only [map_add, map_smul, smul_eq_mul] at h
  by_cases hsign : 0 ≤ n
  · have hd : (1 : ℝ) ≤ (m : ℝ) - n := by exact_mod_cast (show 1 ≤ m - n by omega)
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ n by exact_mod_cast hsign)
      (show 0 ≤ f v + f u by linarith)]
  · have hm' : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    have hn' : (n : ℝ) < 0 := by exact_mod_cast (lt_of_not_ge hsign)
    nlinarith [mul_nonneg_of_nonpos_of_nonpos hn'.le (show f v ≤ 0 by linarith)]

private lemma exclude {K : Set E} (hk : IsClosed K) (hc : Convex ℝ K)
    (h0 : (0 : E) ∈ interior K) (hs : ∀ x ∈ K, -x ∈ K)
    {u v : E} (hu : u ∈ frontier K) (hv : v ∈ frontier K) (hw : u + v ∈ frontier K)
    {m n : ℤ} (hp : (m : ℝ) • u + (n : ℝ) • v ∈ interior K) : m ≤ 0 ∧ n ≤ 0 := by
  have sub : frontier K ⊆ K := hk.frontier_subset
  rcases lt_trichotomy m n with h | h | h
  · by_contra! bad
    rw [add_comm] at hp hw
    exact sector hc h0 hs hv (sub hu) (sub hw) hp (by omega) h
  · subst n
    rw [← smul_add] at hp
    obtain ⟨f,hpos,_,hi⟩ := support hc h0 hw
    have hf := hi _ hp
    rw [map_smul, smul_eq_mul] at hf
    by_contra! bad
    have hm : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    nlinarith
  · by_contra! bad
    exact sector hc h0 hs hu (sub hv) (sub hw) hp (by omega) h

/-- Three boundary contacts suffice to exclude every nonzero lattice
translation from the difference of two interior points. -/
lemma contact_packs {K : Set E} (hk : IsClosed K) (hc : Convex ℝ K)
    (h0 : (0 : E) ∈ interior K) (hs : ∀ x ∈ K, -x ∈ K)
    {u v : E} (hu : u ∈ frontier K) (hv : v ∈ frontier K) (hw : u + v ∈ frontier K) :
    Packs K ((2 : ℝ) • u) ((2 : ℝ) • v) := by
  rintro _ ⟨m,n,rfl⟩ hn
  apply Set.disjoint_left.mpr
  intro x hx hy
  have shift (t : E) : (fun z => z + t) '' interior K = interior ((fun z => z + t) '' K) :=
    (Homeomorph.addRight t).image_interior K
  rw [← shift] at hy
  obtain ⟨y,hy,rfl⟩ := hy
  have hp := hc.interior hx (neg_inside hs hy) (show (0 : ℝ) ≤ 1/2 by norm_num)
    (show (0 : ℝ) ≤ 1/2 by norm_num) (by norm_num)
  change (1/2 : ℝ) • (y + ((m : ℝ) • (2 : ℝ) • u + (n : ℝ) • (2 : ℝ) • v)) +
    (1/2 : ℝ) • -y ∈ interior K at hp
  have he : (m : ℝ) • u + (n : ℝ) • v ∈ interior K := by
    convert hp using 1
    module
  have he' : ((-m : ℤ) : ℝ) • u + ((-n : ℤ) : ℝ) • v ∈ interior K := by
    simpa only [Int.cast_neg, neg_smul, neg_add] using neg_inside hs he
  have h := exclude hk hc h0 hs hu hv hw he
  have h' := exclude hk hc h0 hs hu hv hw he'
  apply hn
  simp [show m = 0 by omega, show n = 0 by omega]


/-- A small rectangle made by adding two coordinate segments. -/
private lemma small_box {U : Set E} (h : (0 : E) ∈ interior U) :
    ∃ B : Set E, B.Finite ∧ B ⊆ U ∧ (0 : E) ∈ interior (convexHull ℝ B) := by
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h)
  let a := r / 3
  have ha : 0 < a := by dsimp [a]; positivity
  let e (i : Fin 2) : E := EuclideanSpace.single i (1 : ℝ)
  let S (i : Fin 2) : Set E := {(-a) • e i, a • e i}
  have small (i : Fin 2) (x : E) (hx : x ∈ S i) : ‖x‖ = a := by
    rcases hx with (rfl | hx)
    · simp [norm_smul, e, abs_of_pos ha]
    · rw [Set.mem_singleton_iff.mp hx]
      simp [norm_smul, e, abs_of_pos ha]
  have fin (i : Fin 2) : (S i).Finite := (Set.finite_singleton _).insert _
  refine ⟨S 0 + S 1, (fin 0).add (fin 1), ?_, ?_⟩
  · rintro _ ⟨x,hx,y,hy,rfl⟩
    apply hball
    rw [Metric.mem_ball, dist_zero_right]
    have hn := norm_add_le x y
    rw [small 0 x hx, small 1 y hy] at hn
    dsimp [a] at hn
    linarith
  · rw [convexHull_add]
    apply mem_interior_iff_mem_nhds.mpr
    refine Metric.mem_nhds_iff.mpr ⟨a, ha, ?_⟩
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    have coord (i : Fin 2) : x i • e i ∈ convexHull ℝ (S i) := by
      have hi : |x i| < a := by
        rw [← Real.norm_eq_abs]
        exact lt_of_le_of_lt (PiLp.norm_apply_le x i) hx
      unfold S
      rw [convexHull_pair]
      refine ⟨(a - x i)/(2*a), (a + x i)/(2*a), ?_, ?_, ?_, ?_⟩
      · exact div_nonneg (by linarith [(abs_lt.mp hi).2]) (by positivity)
      · exact div_nonneg (by linarith [(abs_lt.mp hi).1]) (by positivity)
      · field_simp
        ring
      · rw [smul_smul, smul_smul, ← add_smul]
        congr 1
        field_simp
        ring
    refine Set.mem_add.mpr ⟨_, coord 0, _, coord 1, ?_⟩
    ext i
    fin_cases i <;> simp [e]

/-- The same finite set controls both the covering and the area error.
Reflection preserves the outer dilate. -/
lemma polygon_sandwich {K : Set E} (hk : IsCompact K) (hc : Convex ℝ K)
    (h0 : (0 : E) ∈ interior K) (hs : ∀ x ∈ K, -x ∈ K) {t : ℝ} (ht : 0 < t) :
    ∃ F : Set E, F.Finite ∧ -F = F ∧ K ⊆ convexHull ℝ F ∧
      convexHull ℝ F ⊆ (1+t) • K := by
  obtain ⟨B,hfin,hsub,hB⟩ := small_box (U := t • K) (by
    rw [interior_smul₀ ht.ne']
    exact Set.mem_smul_set.mpr ⟨0,h0,smul_zero _⟩)
  let U (x : E) := {y : E | y - x ∈ interior (convexHull ℝ B)}
  have ho (x : E) (_ : x ∈ K) : IsOpen (U x) :=
    isOpen_interior.preimage (continuous_id.sub continuous_const)
  have cover : K ⊆ ⋃ x ∈ K, U x := by
    intro x hx
    exact Set.mem_iUnion₂.mpr ⟨x,hx,by simpa [U] using hB⟩
  obtain ⟨A,hA,hfinA,hcov⟩ := hk.elim_finite_subcover_image ho cover
  let C := A + B
  have hC : C.Finite := hfinA.add hfin
  have sub : C ⊆ (1+t) • K := by
    rw [hc.add_smul zero_le_one ht.le, one_smul]
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact Set.mem_add.mpr ⟨x,hA hx,y,hsub hy,rfl⟩
  refine ⟨C ∪ -C,hC.union hC.neg,by ext x; simp [Set.mem_neg, or_comm], ?_, ?_⟩
  · refine Set.Subset.trans ?_ (convexHull_mono (Set.subset_union_left (s := C) (t := -C)))
    dsimp [C]
    rw [convexHull_add]
    intro x hx
    obtain ⟨y,hy,hyx⟩ := Set.mem_iUnion₂.mp (hcov hx)
    exact Set.mem_add.mpr ⟨y,subset_convexHull ℝ A hy,x-y,interior_subset hyx,by abel⟩
  · apply convexHull_min _ (hc.smul (1+t))
    rintro x (hx|hx)
    · exact sub hx
    · obtain ⟨y,hy,he⟩ := Set.mem_smul_set.mp (sub (Set.mem_neg.mp hx))
      exact Set.mem_smul_set.mpr ⟨-y,hs y hy,by rw [smul_neg,he,neg_neg]⟩


/-- Existence of a least-area inscribed affine regular hexagon, formulated
using its two generators. Its area is three times their absolute determinant. -/
def H1 : Prop :=
  ∀ F : Set E, F.Finite → -F = F →
    let P := convexHull ℝ F
    (0 : E) ∈ interior P →
    ∃ u v : E, u ∈ frontier P ∧ v ∈ frontier P ∧ u + v ∈ frontier P ∧
      0 < covol u v ∧ ∀ x y : E, x ∈ frontier P → y ∈ frontier P →
        x + y ∈ frontier P → covol u v ≤ covol x y

/-- Sharp polygonal area inequality at a minimizing contact triple. -/
def H2 : Prop :=
  ∀ F : Set E, F.Finite → -F = F →
    let P := convexHull ℝ F
    (0 : E) ∈ interior P →
    ∀ u v : E, u ∈ frontier P → v ∈ frontier P → u + v ∈ frontier P →
      0 < covol u v →
      (∀ x y : E, x ∈ frontier P → y ∈ frontier P →
        x + y ∈ frontier P → covol u v ≤ covol x y) →
      smoothedOctagonDensity * (4 * covol u v) ≤ (volume P).toReal

private lemma double_covol (u v : E) :
    covol ((2 : ℝ) • u) ((2 : ℝ) • v) = 4 * covol u v := by
  simp only [covol, PiLp.smul_apply, smul_eq_mul]
  rw [show 2 * u 0 * (2 * v 1) - 2 * u 1 * (2 * v 0) =
      4 * (u 0 * v 1 - u 1 * v 0) by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]

private lemma packs_subset {P K : Set E} (h : K ⊆ P) {u v : E}
    (hp : Packs P u v) : Packs K u v := by
  intro w hw hn
  exact (hp w hw hn).mono (interior_mono h) (interior_mono (Set.image_mono h))

theorem main : H1 → H2 → OMA.R_wp_reinhardt_s_conjecture_R1_H2_R1.H2 := by
  intro existsMin area K hk hc hi hs _ hb _ _ _ _
  have h0 := origin_inside hc hi hs
  have estimate (t : ℝ) (ht : 0 < t) :
      smoothedOctagonDensity ≤ (1+t)^2 * latticePackingDensity K := by
    obtain ⟨F,hfin,hneg,hin,hout⟩ := polygon_sandwich hk hc h0 hs ht
    let P := convexHull ℝ F
    have hp : IsCompact P := hfin.isCompact_convexHull ℝ
    have hz : (0 : E) ∈ interior P := interior_mono hin h0
    have symm : ∀ x ∈ P, -x ∈ P := by
      have he : -P = P := by unfold P; rw [← convexHull_neg,hneg]
      intro x hx
      exact Set.mem_neg.mp (show x ∈ -P by rwa [he])
    obtain ⟨u,v,hu,hv,hw,hpos,hmin⟩ := existsMin F hfin hneg hz
    have pack := packs_subset hin (contact_packs hp.isClosed (convex_convexHull ℝ F)
      hz symm hu hv hw)
    have hd : 0 < 4 * covol u v := by positivity
    have hden : (volume K).toReal / (4 * covol u v) ≤ latticePackingDensity K := by
      apply le_csSup hb
      exact ⟨_,_,by rw [double_covol]; exact hd.ne',pack,by rw [double_covol]⟩
    have hv' : (volume P).toReal ≤ (1+t)^2 * (volume K).toReal := by
      have bound := ENNReal.toReal_mono ((hk.smul (1+t)).measure_ne_top (μ := volume)) (measure_mono hout)
      rw [Measure.addHaar_smul_of_nonneg volume (by positivity : 0 ≤ 1+t),
        finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at bound
      exact bound
    calc
      _ ≤ (volume P).toReal / (4 * covol u v) :=
        (le_div_iff₀ hd).mpr (area F hfin hneg hz u v hu hv hw hpos hmin)
      _ ≤ ((1+t)^2 * (volume K).toReal) / (4 * covol u v) :=
        div_le_div_of_nonneg_right hv' hd.le
      _ ≤ _ := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hden (sq_nonneg _)
  have cont : Continuous (fun t : ℝ => (1+t)^2 * latticePackingDensity K) := by fun_prop
  have sub : closure (Set.Ioi (0 : ℝ)) ⊆
      {t : ℝ | smoothedOctagonDensity ≤ (1+t)^2 * latticePackingDensity K} :=
    closure_minimal (fun t ht => estimate t ht) (isClosed_le continuous_const cont)
  rw [closure_Ioi] at sub
  have h : smoothedOctagonDensity ≤ (1+(0 : ℝ))^2 * latticePackingDensity K :=
    sub (by simp : (0 : ℝ) ∈ Set.Ici 0)
  simpa using h

end OMA.R_wp_reinhardt_s_conjecture_R1_H2_R1_H2_R1
