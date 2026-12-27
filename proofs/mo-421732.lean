import OMAStatements.S_mo_421732
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.SetTheory.Cardinal.Arithmetic

open OMA.S_mo_421732 Set Filter Metric Topology
open scoped Topology Cardinal
universe u v
namespace GapCounterexample

instance (α : Type u) : TopologicalSpace (ULift.{v} α) := ⊥
instance (α : Type u) : DiscreteTopology (ULift.{v} α) := ⟨rfl⟩
abbrev Czero (α : Type u) := ZeroAtInftyContinuousMap (ULift.{0} α) ℝ
abbrev LOne (α : Type u) := lp (fun _ : α => ℝ) 1

lemma cz_criterion {α : Type u} (f : ULift.{0} α → ℝ) :
    Tendsto f (cocompact _) (𝓝 0) ↔ ∀ ε > 0, {i | ε ≤ ‖f i‖}.Finite := by
  rw [Metric.tendsto_nhds]
  simp only [dist_zero_right, cocompact_eq_cofinite, eventually_cofinite, not_lt]

lemma cz_le {α : Type u} (f : Czero α) {c : ℝ} (hc : 0 ≤ c) :
    ‖f‖ ≤ c ↔ ∀ i, ‖f i‖ ≤ c := BoundedContinuousFunction.norm_le hc

noncomputable def czMask {α : Type u} (s : Set (ULift.{0} α)) : Czero α →L[ℝ] Czero α := by
  classical
  let f (x : Czero α) : Czero α := by
    refine ⟨⟨fun i => if i ∈ s then x i else 0, continuous_of_discreteTopology⟩, ?_⟩
    rw [cz_criterion]
    intro ε hε
    refine ((cz_criterion _).mp x.zero_at_infty' ε hε).subset ?_
    intro i hi
    change ε ≤ ‖if i ∈ s then x i else 0‖ at hi
    split at hi
    · exact hi
    · simp [hε.not_ge] at hi
  refine LinearMap.mkContinuous ⟨⟨f, ?_⟩, ?_⟩ 1 ?_
  · intro x y
    ext i
    change (if i ∈ s then x i + y i else 0) = (if i ∈ s then x i else 0) + (if i ∈ s then y i else 0)
    split <;> simp_all
  · intro r x
    ext i
    change (if i ∈ s then r • x i else 0) = r • (if i ∈ s then x i else 0)
    split <;> simp_all
  · intro x
    rw [one_mul]
    apply (cz_le _ (norm_nonneg _)).mpr
    intro i
    change ‖if i ∈ s then x i else 0‖ ≤ _
    split
    · exact (cz_le x (norm_nonneg _)).mp le_rfl i
    · simp

lemma czMask_at {α : Type u} (s : Set (ULift.{0} α)) (x : Czero α) (i : ULift.{0} α) :
    (i ∈ s → czMask s x i = x i) ∧ (i ∉ s → czMask s x i = 0) := by
  classical exact ⟨fun h => if_pos h, fun h => if_neg h⟩

lemma czMask_norm {α : Type u} (s : Set (ULift.{0} α)) (x : Czero α) : ‖czMask s x‖ ≤ ‖x‖ := by
  apply (cz_le _ (norm_nonneg _)).mpr
  intro i
  by_cases hi : i ∈ s
  · rw [(czMask_at _ _ _).1 hi]; exact (cz_le x (norm_nonneg _)).mp le_rfl i
  · rw [(czMask_at _ _ _).2 hi, norm_zero]; positivity

lemma czMask_compl {α : Type u} (s : Set (ULift.{0} α)) (x : Czero α) : x - czMask s x = czMask sᶜ x := by
  ext i
  change x i - czMask s x i = czMask sᶜ x i
  by_cases hi : i ∈ s
  · rw [(czMask_at _ _ _).1 hi, (czMask_at _ _ _).2 (by simpa), sub_self]
  · rw [(czMask_at _ _ _).2 hi, (czMask_at _ _ _).1 hi, sub_zero]

lemma cz_approx {α : Type u} (x : Czero α) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : Czero α, (Function.support y).Finite ∧ ‖y‖ ≤ ‖x‖ ∧ ‖x-y‖ ≤ ε := by
  let s : Set (ULift.{0} α) := {i | ε ≤ ‖x i‖}
  refine ⟨czMask s x, ((cz_criterion _).mp x.zero_at_infty' ε hε).subset ?_, czMask_norm s x, ?_⟩
  · intro i hi
    by_contra h
    exact hi ((czMask_at _ _ _).2 h)
  · rw [czMask_compl]
    apply (cz_le _ hε.le).mpr
    intro i
    by_cases hi : i ∈ s
    · rw [(czMask_at _ _ _).2 (by simpa), norm_zero]; exact hε.le
    · rw [(czMask_at _ _ _).1 hi]; exact (lt_of_not_ge hi).le

lemma cz_disjoint_add {α : Type u} {x y : Czero α} (h : Disjoint (Function.support x) (Function.support y))
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x+y‖ ≤ 1 := by
  apply (cz_le _ zero_le_one).mpr
  intro i
  change ‖x i + y i‖ ≤ 1
  by_cases hi : x i = 0
  · simpa [hi] using (cz_le y zero_le_one).mp hy i
  · have hh : y i = 0 := not_not.mp (fun hy' => Set.disjoint_left.mp h hi hy')
    simpa [hh] using (cz_le x zero_le_one).mp hx i

lemma op_unit {A : Type u} {B : Type v} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (T : A →L[ℝ] B) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x : A, ‖x‖ ≤ 1 → ‖T x‖ ≤ c) : ‖T‖ ≤ c := by
  apply T.opNorm_le_bound hc
  intro x
  by_cases hx : x = 0
  · simp [hx]
  have hp : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hh := h (‖x‖⁻¹ • x) (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne'])
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), ← div_eq_inv_mul] at hh
  exact (div_le_iff₀ hp).mp hh

lemma op_finite_almost {I : Type u} {Z : Type v} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (T : Czero I →L[ℝ] Z) {δ : ℝ} (hδ : 0 < δ) :
    ∃ x : Czero I, (Function.support x).Finite ∧ ‖x‖ ≤ 1 ∧ ‖T‖ - δ < ‖T x‖ := by
  by_contra! h
  have hc := h 0 (by simp) (by simp)
  simp only [map_zero, norm_zero] at hc
  have hT : ‖T‖ ≤ ‖T‖ - δ / 2 := by
    apply op_unit T (by linarith)
    intro x hx
    obtain ⟨y,hy,hyn,hxy⟩ := cz_approx x (div_pos hδ (show 0 < 2*(‖T‖+1) by positivity))
    have hv := T.le_opNorm (x-y)
    have h₁ := (h y hy (hyn.trans hx))
    have h₂ := norm_le_insert' (T x) (T y)
    rw [← map_sub] at h₂
    have h₃ : ‖T‖ * ‖x-y‖ ≤ δ / 2 := by
      calc
        _ ≤ ‖T‖ * (δ / (2*(‖T‖+1))) := by gcongr
        _ ≤ δ / 2 := by
          rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
    linarith
  linarith

lemma control_func {I : Type u} (T : Czero I →L[ℝ] ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ F : Finset (ULift.{0} I), ∀ y : Czero I, ‖y‖ ≤ 1 →
      (∀ i ∈ F, y i = 0) → ‖T y‖ ≤ δ := by
  classical
  obtain ⟨x,hxf,hx,htx⟩ := op_finite_almost T hδ
  refine ⟨hxf.toFinset, fun y hy hf => ?_⟩
  have hb (z : Czero I) (hz : ‖z‖ ≤ 1) (hz' : ∀ i ∈ hxf.toFinset, z i = 0) : ‖T x + T z‖ ≤ ‖T‖ := by
    have hzx : Disjoint (Function.support x) (Function.support z) := by
      apply Set.disjoint_left.mpr
      intro i hi hj
      exact hj (hz' i (by simpa using hi))
    rw [← map_add]
    exact (T.le_opNorm _).trans (by simpa using mul_le_mul_of_nonneg_left (cz_disjoint_add hzx hx hz) (norm_nonneg T))
  have hb₁ := hb y hy hf
  have hb₂ : ‖T x - T y‖ ≤ ‖T‖ := by
    simpa [sub_eq_add_neg] using hb (-y) (by simpa) (fun i hi => by simpa using hf i hi)
  simp only [Real.norm_eq_abs] at hb₁ hb₂ htx ⊢
  have htot : |T x| + |T y| ≤ ‖T‖ := by
    have h₁ := (le_abs_self (T x + T y)).trans hb₁
    have h₂ := (neg_le_abs (T x + T y)).trans hb₁
    have h₃ := (le_abs_self (T x - T y)).trans hb₂
    have h₄ := (neg_le_abs (T x - T y)).trans hb₂
    by_cases a : 0 ≤ T x <;> by_cases b : 0 ≤ T y
    · rw [abs_of_nonneg a, abs_of_nonneg b]; linarith
    · rw [abs_of_nonneg a, abs_of_nonpos (le_of_not_ge b)]; linarith
    · rw [abs_of_nonpos (le_of_not_ge a), abs_of_nonneg b]; linarith
    · rw [abs_of_nonpos (le_of_not_ge a), abs_of_nonpos (le_of_not_ge b)]; linarith
  linarith

lemma ls_basic {α : Type u} (x : LOne α) : HasSum (fun i => ‖x i‖) ‖x‖ := by
  simpa using lp.hasSum_norm (p := (1 : ENNReal)) (by simp) x
noncomputable def lsHead {α : Type u} (s : Finset α) (x : LOne α) : LOne α := by
  classical exact ∑ i ∈ s, lp.single 1 i (x i)
lemma lsHead_norm {α : Type u} (s : Finset α) (x : LOne α) : ‖lsHead s x‖ = ∑ i ∈ s, ‖x i‖ := by
  classical
  simpa [lsHead] using lp.norm_sum_single (p := (1 : ENNReal)) (by simp) (⇑x) s
lemma lsHead_tail {α : Type u} (s : Finset α) (x : LOne α) : ‖x - lsHead s x‖ = ‖x‖ - ‖lsHead s x‖ := by
  classical
  rw [lsHead_norm]
  simpa [lsHead] using lp.norm_compl_sum_single (p := (1 : ENNReal)) (by simp) x s
lemma lsHead_add {α : Type u} (s : Finset α) (x y : LOne α) : lsHead s (x+y) = lsHead s x + lsHead s y := by
  classical simp [lsHead, Finset.sum_add_distrib]
lemma ls_tail_small {α : Type u} (x : LOne α) {δ : ℝ} (hδ : 0 < δ) : ∃ s : Finset α, ‖x - lsHead s x‖ < δ := by
  have he : ∀ᶠ s : Finset α in atTop, ∑ i ∈ s, ‖x i‖ ∈ Ioi (‖x‖ - δ) :=
    (ls_basic x).eventually (Ioi_mem_nhds (by linarith))
  obtain ⟨s, hs⟩ := he.exists
  refine ⟨s, ?_⟩
  rw [lsHead_tail, lsHead_norm]
  change ‖x‖ - δ < ∑ i ∈ s, ‖x i‖ at hs
  linarith
noncomputable def lsEval {α : Type u} (i : α) : LOne α →L[ℝ] ℝ :=
  LinearMap.mkContinuous ⟨⟨fun x => x i, by simp⟩, by simp⟩ 1
    (fun x => by change ‖x i‖ ≤ 1 * ‖x‖; simpa using lp.norm_apply_le_norm (p := (1 : ENNReal)) (by simp) x i)
lemma ls_disjoint_norm {α : Type u} (s : Finset α) (x y : LOne α) :
    ‖x‖ + ‖y‖ ≤ ‖x+y‖ + 2 * (‖x-lsHead s x‖ + ‖lsHead s y‖) := by
  have h₁ := norm_le_insert' (lsHead s x) (-lsHead s y)
  have h₂ := norm_le_insert' (y - lsHead s y) (-(x - lsHead s x))
  simp only [norm_neg, sub_neg_eq_add, ← lsHead_add] at h₁ h₂
  have hh : y - lsHead s y + (x - lsHead s x) = x + y - lsHead s (x+y) := by rw [lsHead_add]; abel
  rw [hh, lsHead_tail s (x+y)] at h₂
  simp only [lsHead_tail] at h₂ ⊢
  linarith

lemma op_approx_mask {I : Type u} {J : Type v} (T : Czero I →L[ℝ] LOne J) (ε : ℝ) (hε : ε > 0) :
    ∃ F : Finset (ULift.{0} I), ‖T - T.comp (czMask F)‖ ≤ ε := by
  classical
  obtain ⟨x,hxf,hx,htx⟩ := op_finite_almost T (show 0 < ε/8 by linarith)
  obtain ⟨s,hs⟩ := ls_tail_small (T x) (show 0 < ε/8 by linarith)
  let η := ε / (8*(s.card + 1))
  have hη : 0 < η := by positivity
  choose F hF using fun i : J => control_func ((lsEval i).comp T) hη
  let G := hxf.toFinset ∪ s.biUnion F
  refine ⟨G, op_unit _ hε.le ?_⟩
  intro z hz
  let y := czMask (↑G : Set (ULift.{0} I))ᶜ z
  change ‖T z - T (czMask G z)‖ ≤ ε
  rw [← map_sub, czMask_compl]
  change ‖T y‖ ≤ ε
  have hy : ‖y‖ ≤ 1 := (czMask_norm _ _).trans hz
  have hyz (i : ULift.{0} I) (hi : i ∈ G) : y i = 0 := (czMask_at _ _ _).2 (by simpa)
  have hxy : Disjoint (Function.support x) (Function.support y) := by
    apply Set.disjoint_left.mpr
    intro i hi hj
    exact hj (hyz i (Finset.mem_union_left _ (by simpa using hi)))
  have hhead : ‖lsHead s (T y)‖ ≤ ε/8 := by
    rw [lsHead_norm]
    calc
      _ ≤ ∑ i ∈ s, η := Finset.sum_le_sum fun i hi => by
        exact hF i y hy (fun j hj => hyz j (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,hi,hj⟩)))
      _ ≤ _ := by
        simp only [Finset.sum_const, nsmul_eq_mul, η]
        rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
  have htot := ls_disjoint_norm s (T x) (T y)
  rw [← map_add] at htot
  have hb := (T.le_opNorm (x+y)).trans (mul_le_mul_of_nonneg_left (cz_disjoint_add hxy hx hy) (norm_nonneg _))
  linarith

noncomputable def czSingle {α : Type u} (i : ULift.{0} α) : Czero α := by
  classical
  refine ⟨⟨fun j => if j=i then 1 else 0, continuous_of_discreteTopology⟩, ?_⟩
  rw [cz_criterion]
  intro ε hε
  refine (Set.finite_singleton i).subset ?_
  intro j hj
  by_contra h
  have h' : j ≠ i := h
  simp [h', hε.not_ge] at hj
lemma czSingle_at {α : Type u} (i j : ULift.{0} α) :
    (j = i → czSingle i j = 1) ∧ (j ≠ i → czSingle i j = 0) := by
  classical exact ⟨fun h => if_pos h, fun h => if_neg h⟩
lemma czSingle_norm {α : Type u} (i : ULift.{0} α) : ‖czSingle i‖ ≤ 1 := by
  apply (cz_le _ zero_le_one).mpr
  intro j
  by_cases h : j=i
  · simp [(czSingle_at i j).1 h]
  · simp [(czSingle_at i j).2 h]

noncomputable def czPull {I : Type u} {J : Type v} (e : ULift.{0} J ↪ ULift.{0} I) : Czero I →L[ℝ] Czero J := by
  let f (x : Czero I) : Czero J := by
    refine ⟨⟨fun i => x (e i),continuous_of_discreteTopology⟩, ?_⟩
    rw [cz_criterion]
    intro ε hε
    change (e ⁻¹' {i | ε ≤ ‖x i‖}).Finite
    exact ((cz_criterion _).mp x.zero_at_infty' ε hε).preimage e.injective.injOn
  refine LinearMap.mkContinuous ⟨⟨f, ?_⟩, ?_⟩ 1 ?_
  · intro x y; ext i; rfl
  · intro r x; ext i; rfl
  · intro x
    rw [one_mul]
    exact (cz_le _ (norm_nonneg _)).mpr fun i => (cz_le x (norm_nonneg _)).mp le_rfl (e i)
lemma czPull_norm {I : Type u} {J : Type v} (e : ULift.{0} J ↪ ULift.{0} I) : ‖czPull e‖ ≤ 1 := by
  apply (czPull e).opNorm_le_bound zero_le_one
  intro x
  rw [one_mul]
  exact (cz_le _ (norm_nonneg _)).mpr fun i => (cz_le x (norm_nonneg _)).mp le_rfl (e i)
noncomputable def czEval {I : Type u} (i : ULift.{0} I) : Czero I →L[ℝ] ℝ :=
  LinearMap.mkContinuous ⟨⟨fun x => x i, fun _ _ => rfl⟩, fun _ _ => rfl⟩ 1
    (fun x => by rw [one_mul]; exact (cz_le x (norm_nonneg _)).mp le_rfl i)

lemma mask_decomp {I : Type u} (s : Finset (ULift.{0} I)) (x : Czero I) : czMask s x = ∑ i ∈ s, x i • czSingle i := by
  classical
  ext j
  have he : czEval j (∑ i ∈ s, x i • czSingle i) = ∑ i ∈ s, x i • czEval j (czSingle i) := by simp
  change czMask s x j = czEval j (∑ i ∈ s, x i • czSingle i)
  rw [he]
  change czMask s x j = ∑ i ∈ s, x i • czSingle i j
  by_cases h : j ∈ s
  · rw [(czMask_at _ _ _).1 h, Finset.sum_eq_single j]
    · simp [(czSingle_at j j).1 rfl]
    · intro b hb hb'; simp [(czSingle_at b j).2 hb'.symm]
    · exact fun hn => (hn h).elim
  · rw [(czMask_at _ _ _).2 h, Finset.sum_eq_zero fun i hi => ?_]
    have hj : j ≠ i := fun he => h (he ▸ hi)
    simp [(czSingle_at i j).2 hj]

noncomputable def finiteOp {I A J : Type u} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (d : (A →L[ℝ] LOne J) × List (ULift.{0} I × LOne J)) : (A × Czero I) →L[ℝ] LOne J :=
  (d.1.comp (ContinuousLinearMap.fst ℝ _ _)) +
    (d.2.map (fun a => ((czEval a.1).smulRight a.2).comp (ContinuousLinearMap.snd ℝ _ _))).sum

lemma finiteOp_approx {I A J : Type u} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (T : (A × Czero I) →L[ℝ] LOne J) (ε : ℝ) (hε : 0 < ε) : ∃ d, ‖T - finiteOp d‖ < ε := by
  classical
  let U := T.comp (ContinuousLinearMap.inl ℝ A (Czero I))
  let V := T.comp (ContinuousLinearMap.inr ℝ A (Czero I))
  obtain ⟨s,hs⟩ := op_approx_mask V (ε/2) (by positivity)
  let l := s.toList.map fun i => (i, V (czSingle i))
  have hrep (x : A × Czero I) : finiteOp (U,l) x = U x.1 + V (czMask s x.2) := by
    rw [mask_decomp, map_sum]
    simp [finiteOp, l, List.map_map, ContinuousLinearMap.comp_apply, czEval]
  have hT (x : A × Czero I) : T x = U x.1 + V x.2 := by
    change _ = T (x.1,0) + T (0,x.2)
    rw [← map_add]
    simp
  have hnorm : ‖T - finiteOp (U,l)‖ ≤ ε/2 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro x
    rw [ContinuousLinearMap.sub_apply, hrep, hT, add_sub_add_left_eq_sub]
    exact ((V - V.comp (czMask s)).le_opNorm x.2).trans <|
      mul_le_mul hs (le_max_right _ _) (norm_nonneg _) (by positivity)
  exact ⟨_, hnorm.trans_lt (half_lt_self hε)⟩

abbrev BallIdx (Z : Type u) [Norm Z] := {z : Z // ‖z‖ ≤ 1}
section
variable {Z : Type u} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
lemma qN (x : LOne (BallIdx Z)) : Summable fun i => ‖x i • i.val‖ :=
  (ls_basic x).summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => by
    rw [norm_smul]; exact mul_le_of_le_one_right (norm_nonneg _) i.prop)
variable [CompleteSpace Z]
noncomputable def qMap : LOne (BallIdx Z) →L[ℝ] Z := by
  refine LinearMap.mkContinuous ⟨⟨fun x => ∑' i, x i • i.val, ?_⟩, ?_⟩ 1 ?_
  · intro x y
    simp only [lp.coeFn_add, Pi.add_apply, add_smul]
    exact (qN x).of_norm.tsum_add (qN y).of_norm
  · intro r x
    simp only [lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, ← smul_smul]
    exact ((qN x).of_norm.hasSum.const_smul r).tsum_eq
  · intro x
    rw [one_mul, ← (ls_basic x).tsum_eq]
    exact (norm_tsum_le_tsum_norm (qN x)).trans ((qN x).tsum_le_tsum (fun i => by
      rw [norm_smul]; exact mul_le_of_le_one_right (norm_nonneg _) i.prop) (ls_basic x).summable)
lemma qLift (z : Z) : ∃ y, qMap y = z ∧ ‖y‖ ≤ ‖z‖ := by
  classical
  by_cases hz : z = 0
  · exact ⟨0, by simp [hz], by simp⟩
  have hn : ‖z‖ ≠ 0 := by simpa using hz
  let i : BallIdx Z := ⟨‖z‖⁻¹ • z, by simp [norm_smul, hn]⟩
  refine ⟨lp.single 1 i ‖z‖, ?_, by simp⟩
  change ∑' j : BallIdx Z, (lp.single 1 i ‖z‖ : LOne (BallIdx Z)) j • j.val = z
  rw [tsum_eq_single i]
  · simp [i, smul_smul, hn]
  · intro j hj; rw [lp.single_apply_ne _ _ _ hj, zero_smul]
end

section
variable {X Y : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
abbrev Ball (S : ClosedSubspace ℝ X) : Set X := ↑S.val ∩ closedBall 0 1
noncomputable instance : EMetricSpace (ClosedSubspace ℝ X) :=
  EMetricSpace.induced subspaceUnitBall (by
    intro S T h
    have hh : Ball S = Ball T := congrArg (fun b : TopologicalSpace.Closeds X => (b : Set X)) h
    have ht (A B : ClosedSubspace ℝ X) (hAB : Ball A ⊆ Ball B) : A.val ≤ B.val := by
      intro x hx
      by_cases hz : x = 0
      · simpa [hz] using B.val.zero_mem
      have h0 : ‖x‖ ≠ 0 := by simp [hz]
      have hm : ‖x‖⁻¹ • x ∈ Ball A := ⟨A.val.smul_mem _ hx, by simp [mem_closedBall, norm_smul, h0]⟩
      have h' : ‖x‖⁻¹ • x ∈ B.val := (hAB hm).1
      simpa [smul_smul, h0] using B.val.smul_mem ‖x‖ h'
    exact Subtype.ext (le_antisymm (ht S T hh.le) (ht T S hh.ge))) inferInstance

lemma trim_ball (x y : X) (hx : ‖x‖ ≤ 1) : ∃ z : X, (∀ P : Submodule ℝ X, y ∈ P → z ∈ P) ∧
    ‖z‖ ≤ 1 ∧ ‖x-z‖ ≤ 2 * ‖x-y‖ := by
  by_cases hy : ‖y‖ ≤ 1
  · exact ⟨y, fun _ h => h, hy, by linarith [norm_nonneg (x-y)]⟩
  have hy1 : 1 < ‖y‖ := lt_of_not_ge hy
  have hy0 : 0 < ‖y‖ := by linarith
  refine ⟨‖y‖⁻¹ • y, fun P hp => P.smul_mem _ hp, by simp [norm_smul, hy0.ne'], ?_⟩
  calc
    ‖x - ‖y‖⁻¹ • y‖ = ‖(x-y) + (y-‖y‖⁻¹ • y)‖ := by congr 1; abel
    _ ≤ ‖x-y‖ + ‖y-‖y‖⁻¹ • y‖ := norm_add_le _ _
    _ ≤ 2 * ‖x-y‖ := by
      have he : y - ‖y‖⁻¹ • y = (1 - ‖y‖⁻¹) • y := by rw [sub_smul, one_smul]
      rw [he, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hy1.le)), sub_mul, one_mul, inv_mul_cancel₀ hy0.ne']
      have hh := norm_sub_norm_le y x
      rw [norm_sub_rev] at hh
      linarith

lemma gap_upper (S T : ClosedSubspace ℝ X) {ε : ℝ}
    (h₁ : ∀ x ∈ S.val, ‖x‖ ≤ 1 → ∃ y ∈ T.val, ‖x-y‖ ≤ ε)
    (h₂ : ∀ x ∈ T.val, ‖x‖ ≤ 1 → ∃ y ∈ S.val, ‖x-y‖ ≤ ε) : edist S T ≤ ENNReal.ofReal (2 * ε) := by
  have H (A B : ClosedSubspace ℝ X) (h : ∀ x ∈ A.val, ‖x‖ ≤ 1 → ∃ y ∈ B.val, ‖x-y‖ ≤ ε) :
      ∀ x ∈ Ball A, ∃ z ∈ Ball B, edist x z ≤ ENNReal.ofReal (2 * ε) := by
    intro x hx
    have hn : ‖x‖ ≤ 1 := by simpa [mem_closedBall] using hx.2
    obtain ⟨y, hy, hxy⟩ := h x hx.1 hn
    obtain ⟨z, hz, hzn, hxz⟩ := trim_ball x y hn
    exact ⟨z, ⟨hz _ hy, by simpa [mem_closedBall] using hzn⟩,
      by rw [edist_dist, dist_eq_norm]; exact ENNReal.ofReal_le_ofReal (by linarith)⟩
  exact Metric.hausdorffEDist_le_of_mem_edist (H S T h₁) (H T S h₂)

lemma gap_lower (S T : ClosedSubspace ℝ X) {ε : ℝ} (h : edist S T < ENNReal.ofReal ε)
    (x : X) (hx : x ∈ S.val) (hxn : ‖x‖ ≤ 1) : ∃ y ∈ T.val, ‖y‖ ≤ 1 ∧ ‖x-y‖ < ε := by
  change hausdorffEDist (Ball S) (Ball T) < _ at h
  obtain ⟨y, hy, hxy⟩ := Metric.exists_edist_lt_of_hausdorffEDist_lt
    (show x ∈ Ball S from ⟨hx, by simpa [mem_closedBall] using hxn⟩) h
  refine ⟨y, hy.1, by simpa [mem_closedBall] using hy.2, ?_⟩
  rw [edist_dist, dist_eq_norm, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg _)] at hxy
  exact hxy
noncomputable def gapMap (e : X ≃ₗᵢ[ℝ] Y) (S : ClosedSubspace ℝ X) : ClosedSubspace ℝ Y :=
  ⟨S.val.comap e.symm.toLinearEquiv.toLinearMap, S.property.preimage e.symm.continuous⟩
lemma gapMap_ball (e : X ≃ₗᵢ[ℝ] Y) (S : ClosedSubspace ℝ X) : Ball (gapMap e S) = e '' Ball S := by
  ext y
  constructor
  · rintro ⟨hy, hy'⟩
    exact ⟨e.symm y, ⟨hy, by simpa [mem_closedBall] using hy'⟩, e.apply_symm_apply y⟩
  · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
    refine ⟨?_, by simpa [mem_closedBall] using hx'⟩
    change e.symm (e x) ∈ S.val
    simpa
lemma gapMap_dist (e : X ≃ₗᵢ[ℝ] Y) (S T : ClosedSubspace ℝ X) : edist (gapMap e S) (gapMap e T) = edist S T := by
  change hausdorffEDist (Ball (gapMap e S)) (Ball (gapMap e T)) = hausdorffEDist (Ball S) (Ball T)
  rw [gapMap_ball, gapMap_ball, Metric.hausdorffEDist_image e.isometry]
end

lemma tiny_real (r : ENNReal) (hr : 0 < r) : ∃ ε : ℝ, 0 < ε ∧ ENNReal.ofReal ε < r := by
  obtain ⟨ε,hε,he⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hr
  exact ⟨ε, by exact_mod_cast hε, by simpa using he⟩
lemma cont_gap_bound {G : Type u} [EMetricSpace G] (f : ℝ → G) (K : ℝ) (hK : 0 ≤ K)
    (hf : ∀ s t : ℝ, edist (f s) (f t) ≤ ENNReal.ofReal (K * |s-t|)) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro s
  rw [EMetric.continuousAt_iff]
  intro r hr
  obtain ⟨ε,hε,hεr⟩ := tiny_real r hr
  have hK' : 0 < K+1 := by linarith
  refine ⟨ENNReal.ofReal (ε/(K+1)), by positivity, fun t ht => ?_⟩
  rw [edist_dist, Real.dist_eq, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (abs_nonneg _)] at ht
  apply (hf t s).trans_lt
  apply lt_of_le_of_lt _ hεr
  apply ENNReal.ofReal_le_ofReal
  rw [lt_div_iff₀ hK'] at ht
  nlinarith [abs_nonneg (t-s)]
lemma in_component {X : Type u} [TopologicalSpace X] (f : ℝ → X) (hf : Continuous f) (s t : ℝ) :
    f t ∈ connectedComponent (f s) :=
  (isConnected_range hf).isPreconnected.subset_connectedComponent (mem_range_self s) (mem_range_self t)

section
variable {A B : Type u} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
noncomputable def grp (f : A →L[ℝ] B) : ClosedSubspace ℝ (A × B) :=
  ⟨f.toLinearMap.graph, isClosed_eq continuous_snd (f.continuous.comp continuous_fst)⟩
lemma grp_mem (f : A →L[ℝ] B) (x : A × B) : x ∈ (grp f).val ↔ f x.1 = x.2 := by
  change x.2 = f x.1 ↔ _
  exact eq_comm
lemma grp_upper (f g : A →L[ℝ] B) : edist (grp f) (grp g) ≤ ENNReal.ofReal (2 * ‖f-g‖) := by
  have h (F G : A →L[ℝ] B) (x : A × B) (hx : x ∈ (grp F).val) (hn : ‖x‖ ≤ 1) :
      ∃ y ∈ (grp G).val, ‖x-y‖ ≤ ‖F-G‖ := by
    refine ⟨(x.1, G x.1), (grp_mem _ _).mpr rfl, ?_⟩
    have hn' : ‖x.1‖ ≤ 1 := (le_max_left _ _).trans hn
    have hh : x - (x.1,G x.1) = (0,(F-G) x.1) := by ext <;> simp [(grp_mem _ _).mp hx]
    rw [hh, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
    exact ((F-G).le_opNorm _).trans (by simpa using mul_le_mul_of_nonneg_left hn' (norm_nonneg (F-G)))
  exact gap_upper _ _ (h f g) (by simpa only [norm_sub_rev g f] using h g f)
lemma grp_lower (f g : A →L[ℝ] B) (hf : ‖f‖ ≤ 1) (hg : ‖g‖ ≤ 1)
    (a : A) (ha : ‖a‖ ≤ 1) {ε : ℝ} (h : 2*ε ≤ ‖f a - g a‖) : ENNReal.ofReal ε ≤ edist (grp f) (grp g) := by
  by_contra! hh
  have hfa : ‖f a‖ ≤ 1 := (f.le_opNorm a).trans (by simpa using mul_le_mul hf ha (norm_nonneg a) zero_le_one)
  obtain ⟨z,hz,_,hd⟩ := gap_lower _ _ hh (a, f a) ((grp_mem _ _).mpr rfl) (by
    rw [Prod.norm_def, max_le_iff]; exact ⟨ha,hfa⟩)
  have h₁ : ‖a-z.1‖ < ε := (le_max_left _ _).trans_lt hd
  have h₂ : ‖f a-z.2‖ < ε := (le_max_right _ _).trans_lt hd
  have he : f a - g a = (f a - z.2) - g (a-z.1) := by rw [map_sub, (grp_mem _ _).mp hz]; abel
  have hg' := (g.le_opNorm (a-z.1)).trans (by simpa using mul_le_mul_of_nonneg_right hg (norm_nonneg (a-z.1)))
  rw [he] at h
  linarith [norm_sub_le (f a-z.2) (g (a-z.1))]
variable [CompleteSpace A]
lemma ap_surj (f : A →L[ℝ] B) (h : ∀ y : B, ∃ x : A, ‖x‖ ≤ ‖y‖ ∧ ‖y - f x‖ ≤ 1/2 * ‖y‖) :
    Function.Surjective f := by
  choose g hg₁ hg₂ using h
  intro y
  let r (z : B) := z - f (g z)
  let a (n : ℕ) := g (r^[n] y)
  have hb (n : ℕ) : ‖r^[n] y‖ ≤ (1/2 : ℝ)^n * ‖y‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ']
      exact (hg₂ _).trans (by rw [mul_assoc]; gcongr)
  have ha : Summable a := by
    apply Summable.of_norm_bounded (summable_geometric_two.mul_right ‖y‖)
    exact fun n => (hg₁ _).trans (hb n)
  refine ⟨∑' n, a n, ?_⟩
  apply tendsto_nhds_unique ((f.continuous.tendsto _).comp ha.hasSum.tendsto_sum_nat)
  change Tendsto (fun n : ℕ => f (∑ i ∈ Finset.range n, a i)) atTop (𝓝 y)
  have he (n : ℕ) : f (∑ i ∈ Finset.range n, a i) = y - r^[n] y := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, map_add, ih, Function.iterate_succ_apply']
      dsimp [r, a]
      abel
  simp only [he]
  have hr : Tendsto (fun n : ℕ => r^[n] y) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    apply squeeze_zero (fun _ => norm_nonneg _) hb
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (1/2 : ℝ) by norm_num)
      (by norm_num)).mul (tendsto_const_nhds (x := ‖y‖))
  simpa using (tendsto_const_nhds (x := y)).sub hr
variable [CompleteSpace B]
lemma graph_of_proj (P : ClosedSubspace ℝ (A × B))
    (h : ∀ x ∈ P.val, ‖x.2‖ ≤ ‖x.1‖)
    (hs : ∀ a : A, ∃ x ∈ P.val, ‖x‖ ≤ ‖a‖ ∧ ‖a-x.1‖ ≤ 1/2 * ‖a‖) :
    ∃ f : A →L[ℝ] B, grp f = P := by
  haveI : CompleteSpace P.val := P.property.completeSpace_coe
  let p : P.val →L[ℝ] A := (ContinuousLinearMap.fst ℝ A B).comp P.val.subtypeL
  let q : P.val →L[ℝ] B := (ContinuousLinearMap.snd ℝ A B).comp P.val.subtypeL
  have hp : Function.Bijective p := by
    constructor
    · intro x y hxy
      have hn := h ((x-y : P.val) : A × B) (x-y).prop
      change ‖x.val.2 - y.val.2‖ ≤ ‖x.val.1 - y.val.1‖ at hn
      change x.val.1 = y.val.1 at hxy
      simp only [hxy, sub_self, norm_zero, norm_le_zero_iff, sub_eq_zero] at hn
      exact Subtype.ext (Prod.ext hxy hn)
    · apply ap_surj
      intro a
      obtain ⟨x, hx, hxn, ha⟩ := hs a
      exact ⟨⟨x, hx⟩, hxn, ha⟩
  let e : P.val ≃L[ℝ] A := (LinearEquiv.ofBijective p.toLinearMap hp).toContinuousLinearEquivOfContinuous p.continuous
  have he (x : P.val) : e x = x.val.1 := rfl
  refine ⟨q.comp e.symm.toContinuousLinearMap, Subtype.ext (Submodule.ext fun x => ?_)⟩
  rw [grp_mem]
  change (e.symm x.1).val.2 = x.2 ↔ x ∈ P.val
  constructor
  · intro hx
    have h₁ := e.apply_symm_apply x.1
    rw [he] at h₁
    simpa only [Prod.ext h₁ hx] using (e.symm x.1).prop
  · intro hx
    have h₂ : e (⟨x,hx⟩ : P.val) = x.1 := rfl
    rw [← h₂, e.symm_apply_apply]
lemma grp_zero_nbhd (P : ClosedSubspace ℝ (A × B))
    (hP : edist P (grp 0) < ENNReal.ofReal (1/2)) : ∃ f : A →L[ℝ] B, grp f = P := by
  apply graph_of_proj
  · intro x hx
    by_cases hx0 : x = 0
    · simp [hx0]
    have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    let y : A × B := ‖x‖⁻¹ • x
    have hyn : ‖y‖ = 1 := by simp [y,norm_smul,hn.ne']
    obtain ⟨z,hz,_,hyz⟩ := gap_lower _ _ hP y (P.val.smul_mem _ hx) hyn.le
    have hz' : z.2 = 0 := by simpa using ((grp_mem 0 z).mp hz).symm
    have hb : ‖y.2‖ < 1/2 := by
      have h : ‖y.2-z.2‖ ≤ ‖y-z‖ := le_max_right _ _
      rw [show ‖y.2-z.2‖ = ‖y.2‖ by rw [hz', sub_zero]] at h
      exact h.trans_lt hyz
    have ha : ‖y.1‖ = 1 := by
      rw [Prod.norm_def, max_def] at hyn
      split at hyn <;> linarith
    have H : ‖y.2‖ ≤ ‖y.1‖ := by linarith
    change ‖‖x‖⁻¹ • x.2‖ ≤ ‖‖x‖⁻¹ • x.1‖ at H
    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn)] at H
    exact le_of_mul_le_mul_left H (inv_pos.mpr hn)
  · intro a
    by_cases ha : a = 0
    · exact ⟨0,P.val.zero_mem, by simp [ha], by simp [ha]⟩
    have hn : 0 < ‖a‖ := norm_pos_iff.mpr ha
    let b : A := ‖a‖⁻¹ • a
    have hb : ‖b‖ = 1 := by simp [b, norm_smul, hn.ne']
    obtain ⟨z,hz,hzn,hbz⟩ := gap_lower _ _ (by rwa [edist_comm]) (b,0) ((grp_mem 0 _).mpr (by simp))
      (by simp [Prod.norm_def,hb])
    refine ⟨‖a‖ • z, P.val.smul_mem _ hz, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hn]
      simpa using mul_le_mul_of_nonneg_left hzn hn.le
    · have he : a = ‖a‖ • b := by simp [b, smul_smul, hn.ne']
      change ‖a - ‖a‖ • z.1‖ ≤ _
      rw [show a - ‖a‖ • z.1 = ‖a‖ • (b-z.1) by rw [smul_sub, ← he], norm_smul, Real.norm_eq_abs, abs_of_pos hn, mul_comm (1/2 : ℝ)]
      apply mul_le_mul_of_nonneg_left _ hn.le
      exact ((le_max_left ‖b-z.1‖ ‖(0 : B)-z.2‖).trans_lt hbz).le
end

section
variable {Y Z W : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
abbrev Kern (q : Y →L[ℝ] Z) := q.ker
abbrev Ambient (q : Y →L[ℝ] Z) (W : Type u) := ((Kern q × Z) × W) × Y
noncomputable def leftPathMap (q : Y →L[ℝ] Z) (t : ℝ) : ((Kern q × Z) × W) →L[ℝ] Ambient q W := by
  let J := Kern q
  let a : ((J × Z) × W) →L[ℝ] (J × Z) := ContinuousLinearMap.fst ℝ _ _
  let j : ((J × Z) × W) →L[ℝ] J := (ContinuousLinearMap.fst ℝ J Z).comp a
  let z : ((J × Z) × W) →L[ℝ] Z := (ContinuousLinearMap.snd ℝ J Z).comp a
  let w : ((J × Z) × W) →L[ℝ] W := ContinuousLinearMap.snd ℝ _ _
  exact (((t • j).prod z).prod w).prod ((1-t) • q.ker.subtypeL.comp j)
lemma leftPath_apply (q : Y →L[ℝ] Z) (t : ℝ) (x : (Kern q × Z) × W) :
    leftPathMap q t x = (((t • x.1.1, x.1.2), x.2), (1-t) • (x.1.1 : Y)) := rfl
lemma leftPath_below (q : Y →L[ℝ] Z) (t : ℝ) (x : (Kern q × Z) × W) :
    ‖x‖ ≤ 2 * ‖leftPathMap q t x‖ := by
  let y := leftPathMap q t x
  change ‖x‖ ≤ 2 * ‖y‖
  have h₁ : ‖t • x.1.1‖ ≤ ‖y‖ := by simp [y, leftPath_apply, Prod.norm_def]
  have h₂ : ‖(1-t) • x.1.1‖ ≤ ‖y‖ := by
    change ‖(1-t) • (x.1.1 : Y)‖ ≤ ‖y‖
    simp [y, leftPath_apply, Prod.norm_def]
  have hx : ‖x.1.1‖ ≤ ‖t • x.1.1‖ + ‖(1-t) • x.1.1‖ := by
    simpa [← add_smul] using norm_add_le (t • x.1.1) ((1-t) • x.1.1)
  have hz : ‖x.1.2‖ ≤ ‖y‖ := by simp [y, leftPath_apply, Prod.norm_def]
  have hw : ‖x.2‖ ≤ ‖y‖ := by simp [y, leftPath_apply, Prod.norm_def]
  change max (max ‖x.1.1‖ ‖x.1.2‖) ‖x.2‖ ≤ _
  simp only [max_le_iff]
  exact ⟨⟨by linarith, by linarith [norm_nonneg y]⟩, by linarith [norm_nonneg y]⟩
lemma leftPath_diff (q : Y →L[ℝ] Z) (s t : ℝ) (x : (Kern q × Z) × W) :
    ‖leftPathMap q s x - leftPathMap q t x‖ ≤ |s-t| * ‖x‖ := by
  rw [leftPath_apply, leftPath_apply]
  simp only [Prod.mk_sub_mk, ← sub_smul, sub_self, norm_zero, Prod.norm_def, norm_smul, Real.norm_eq_abs, max_le_iff]
  have he : 1 - s - (1-t) = -(s-t) := by ring
  rw [he, abs_neg]
  change ((_ ≤ _ ∧ _) ∧ _) ∧ (|s-t| * ‖x.1.1‖ ≤ _)
  refine ⟨⟨⟨?_, by positivity⟩, by positivity⟩, ?_⟩ <;>
    exact mul_le_mul_of_nonneg_left (le_trans (le_max_left _ _) (le_max_left _ _)) (abs_nonneg _)

noncomputable def rightMap (q : Y →L[ℝ] Z) (s t : ℝ) : Ambient q W →L[ℝ] (Kern q × Z) := by
  let J := Kern q
  let a : Ambient q W →L[ℝ] (J × Z) := (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)
  let j : Ambient q W →L[ℝ] J := (ContinuousLinearMap.fst ℝ J Z).comp a
  let z : Ambient q W →L[ℝ] Z := (ContinuousLinearMap.snd ℝ J Z).comp a
  let y : Ambient q W →L[ℝ] Y := ContinuousLinearMap.snd ℝ _ _
  exact j.prod (s • q.comp y - t • z)
noncomputable def rightPath (q : Y →L[ℝ] Z) (s t : ℝ) : ClosedSubspace ℝ (Ambient q W) :=
  ⟨(rightMap q s t).ker, (rightMap q s t).isClosed_ker⟩
lemma rightPath_mem (q : Y →L[ℝ] Z) (s t : ℝ) (x : Ambient q W) :
    x ∈ (rightPath q s t).val ↔ x.1.1.1 = 0 ∧ s • q x.2 = t • x.1.1.2 := by
  change (x.1.1.1, s • q x.2 - t • x.1.1.2) = (0,0) ↔ _
  simp [Prod.mk.injEq, sub_eq_zero]
lemma path_approx₁ (q : Y →L[ℝ] Z) (hq : ∀ z : Z, ∃ y, q y = z ∧ ‖y‖ ≤ ‖z‖)
    (s t : ℝ) (x : Ambient q W) (hx : x ∈ (rightPath q 1 s).val) (hxn : ‖x‖ ≤ 1) :
    ∃ y ∈ (rightPath q 1 t).val, ‖x-y‖ ≤ |s-t| := by
  obtain ⟨hj, hx⟩ := (rightPath_mem q 1 s x).mp hx
  rw [one_smul] at hx
  obtain ⟨a,ha,han⟩ := hq ((t-s) • x.1.1.2)
  refine ⟨(x.1,x.2+a), (rightPath_mem _ _ _ _).mpr ⟨hj, ?_⟩, ?_⟩
  · simp only [one_smul, map_add, hx, ha, ← add_smul, add_sub_cancel]
  · have hz : ‖x.1.1.2‖ ≤ 1 := le_trans (by simp [Prod.norm_def]) hxn
    have he : x-(x.1,x.2+a) = (0,-a) := by ext <;> simp
    rw [he, Prod.norm_def, norm_zero, norm_neg, max_eq_right (norm_nonneg _)]
    refine han.trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_sub_comm t s]
    simpa using mul_le_mul_of_nonneg_left hz (abs_nonneg (s-t))
lemma path_approx₂ (q : Y →L[ℝ] Z) (s t : ℝ) (x : Ambient q W)
    (hx : x ∈ (rightPath q s 1).val) (hxn : ‖x‖ ≤ 1) :
    ∃ y ∈ (rightPath q t 1).val, ‖x-y‖ ≤ ‖q‖ * |s-t| := by
  obtain ⟨hj, hx⟩ := (rightPath_mem q s 1 x).mp hx
  rw [one_smul] at hx
  refine ⟨(((x.1.1.1,t • q x.2),x.1.2),x.2), (rightPath_mem _ _ _ _).mpr ⟨hj, by simp⟩, ?_⟩
  have he : x-(((x.1.1.1,t • q x.2),x.1.2),x.2) = (((0, (s-t) • q x.2),0),0) := by
    apply Prod.ext
    · apply Prod.ext
      · apply Prod.ext <;> simp [sub_smul, hx]
      · simp
    · simp
  rw [he]
  simp only [Prod.norm_def, norm_zero, norm_smul, Real.norm_eq_abs, max_eq_right (by positivity : 0 ≤ |s-t| * ‖q x.2‖), max_eq_left (by positivity : 0 ≤ |s-t| * ‖q x.2‖)]
  rw [mul_comm ‖q‖]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact (q.le_opNorm _).trans (by simpa using mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hxn) (norm_nonneg q))
noncomputable def rb (q : Y →L[ℝ] Z) : ((Y × W) × (Kern q × Z)) ≃ₗᵢ[ℝ] Ambient q W where
  toFun x := ((x.2,x.1.2),x.1.1)
  invFun x := ((x.2,x.1.2),x.1.1)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl
  norm_map' := by intro x; simp only [Prod.norm_def]; ac_rfl

variable [CompleteSpace Y] [CompleteSpace Z] [CompleteSpace W]
noncomputable def leftPath (q : Y →L[ℝ] Z) (t : ℝ) : ClosedSubspace ℝ (Ambient q W) := by
  haveI : CompleteSpace q.ker := q.isClosed_ker.completeSpace_coe
  let f : ((Kern q × Z) × W) →L[ℝ] Ambient q W := leftPathMap q t
  have h : AntilipschitzWith 2 f := by
    apply AntilipschitzWith.of_le_mul_dist
    intro x y
    change dist x y ≤ (2 : ℝ) * dist (leftPathMap q t x) (leftPathMap q t y)
    simpa [dist_eq_norm, ← map_sub] using leftPath_below q t (x-y)
  exact ⟨f.toLinearMap.range, h.isClosed_range f.uniformContinuous⟩
lemma leftPath_mem (q : Y →L[ℝ] Z) (t : ℝ) (x : Ambient q W) :
    x ∈ (leftPath q t).val ↔ ∃ y : (Kern q × Z) × W,
       (((t • y.1.1, y.1.2), y.2), (1-t) • (y.1.1 : Y)) = x := Iff.rfl
lemma left_approx (q : Y →L[ℝ] Z) (s t : ℝ) (x : Ambient q W) (hx : x ∈ (leftPath q s).val)
    (hn : ‖x‖ ≤ 1) : ∃ y ∈ (leftPath q t).val, ‖x-y‖ ≤ 2 * |s-t| := by
  change ∃ a, leftPathMap q s a = x at hx
  obtain ⟨a,rfl⟩ := hx
  have ha : ‖a‖ ≤ 2 := (leftPath_below q s a).trans (by linarith)
  refine ⟨leftPathMap q t a, ⟨a,rfl⟩, (leftPath_diff q s t a).trans ?_⟩
  rw [mul_comm 2]
  gcongr
lemma endpoints (q : Y →L[ℝ] Z) : leftPath (W := W) q 0 = rightPath q 1 0 ∧
    leftPath (W := W) q 1 = grp 0 ∧ rightPath q 0 1 = gapMap (rb q) (grp (0 : Y × W →L[ℝ] Kern q × Z)) := by
  refine ⟨Subtype.ext (Submodule.ext fun x => ?_), Subtype.ext (Submodule.ext fun x => ?_),
    Subtype.ext (Submodule.ext fun x => ?_)⟩
  · rw [leftPath_mem, rightPath_mem]
    simp only [zero_smul, sub_zero, one_smul]
    constructor
    · rintro ⟨y, rfl⟩; exact ⟨rfl, y.1.1.prop⟩
    · rintro ⟨hj,hq⟩; exact ⟨((⟨x.2,hq⟩,x.1.1.2), x.1.2), by ext <;> simp [hj]⟩
  · rw [leftPath_mem, grp_mem]
    simp only [one_smul, sub_self, zero_smul, zero_apply]
    constructor
    · rintro ⟨y, rfl⟩; rfl
    · intro h; exact ⟨x.1, Prod.ext rfl h⟩
  · rw [rightPath_mem]
    change _ ↔ (rb q).symm x ∈ (grp 0).val
    rw [grp_mem]
    change _ ↔ (0 : Kern q × Z) = x.1.1
    simp [Prod.ext_iff, eq_comm]
lemma same_component (q : Y →L[ℝ] Z) (hq : ∀ z : Z, ∃ y, q y = z ∧ ‖y‖ ≤ ‖z‖) :
    gapMap (rb q) (grp (0 : Y × W →L[ℝ] Kern q × Z)) ∈ connectedComponent (grp 0) := by
  obtain ⟨h₀,h₁,h₂⟩ := endpoints (W := W) q
  have cL : Continuous (leftPath (W := W) q) := by
    apply cont_gap_bound _ 4 (by norm_num)
    intro s t
    have hh := gap_upper _ _ (left_approx (W := W) q s t)
      (by simpa only [abs_sub_comm t s] using left_approx (W := W) q t s)
    rwa [← mul_assoc, show (2:ℝ)*2=4 by norm_num] at hh
  have cR₁ : Continuous (rightPath (W := W) q 1) := by
    apply cont_gap_bound _ 2 (by norm_num)
    intro s t
    exact gap_upper _ _ (path_approx₁ q hq s t) (by simpa only [abs_sub_comm t s] using path_approx₁ (W := W) q hq t s)
  have cR₂ : Continuous (fun s => rightPath (W := W) q s 1) := by
    apply cont_gap_bound _ (2*‖q‖) (by positivity)
    intro s t
    simpa only [mul_assoc] using gap_upper _ _ (path_approx₂ (W := W) q s t)
      (by simpa only [abs_sub_comm t s] using path_approx₂ (W := W) q t s)
  have mL := in_component _ cL 1 0
  rw [h₀,h₁] at mL
  rw [connectedComponent_eq mL, connectedComponent_eq (in_component _ cR₁ 0 1), ← h₂]
  exact in_component _ cR₂ 1 0
end

abbrev tower (A : Type u) : ℕ → Type u
  | 0 => A
  | n+1 => Set (tower A n)
abbrev Giant (A : Type u) := Σ n, tower A n
def codeSet {A : Type u} (s : Set (Giant A)) (n : ℕ) : Giant A := ⟨n+1, {a | ⟨n,a⟩ ∈ s}⟩
lemma codeSet_faithful {A : Type u} : Function.Injective (@codeSet A) := by
  intro s t h
  ext a
  obtain ⟨n, a⟩ := a
  have hh : (⟨n+1, {b | (⟨n,b⟩ : Giant A) ∈ s}⟩ : Giant A) = ⟨n+1, {b | (⟨n,b⟩ : Giant A) ∈ t}⟩ := congrFun h n
  have hs : {b | (⟨n,b⟩ : Giant A) ∈ s} = {b | (⟨n,b⟩ : Giant A) ∈ t} := Sigma.mk.inj_iff.mp hh |>.2 |> eq_of_heq
  exact Set.ext_iff.mp hs a
def codeEmb {A : Type u} (s : Set (Giant A)) : ULift.{0} (ULift.{u} ℕ) ↪ ULift.{0} (Giant A) :=
  ⟨fun n => ⟨codeSet s n.down.down⟩, by
    intro x y h
    apply ULift.ext; apply ULift.ext
    exact Nat.succ.inj (congrArg (fun z => z.down.fst) h)⟩
lemma big_card {A : Type u} [Nonempty A] : ℵ₀ ≤ Cardinal.mk (Giant A) ∧ Cardinal.mk A ≤ Cardinal.mk (Giant A) := by
  have hnon (n : ℕ) : Nonempty (tower A n) := by cases n <;> infer_instance
  haveI := Infinite.of_injective (fun n : ℕ => (⟨n,Classical.choice (hnon n)⟩ : Giant A))
    (fun _ _ h => congrArg Sigma.fst h)
  exact ⟨Cardinal.aleph0_le_mk _, Cardinal.mk_le_of_injective (f := fun a : A => (⟨0,a⟩ : Giant A))
    (fun a b h => eq_of_heq (Sigma.mk.inj_iff.mp h).2)⟩
lemma no_card {I A B : Type u} [Nonempty B] [Nonempty I] (hω : ℵ₀ ≤ Cardinal.mk I)
    (hA : Cardinal.mk A ≤ Cardinal.mk I) (hB : Cardinal.mk B ≤ Cardinal.mk I) :
    ¬ Nonempty (Set I ↪ ℕ × (A × List (ULift.{0} I × B))) := by
  intro ⟨f⟩
  have hI := Cardinal.mul_eq_self hω
  have hL : Cardinal.mk (List (ULift.{0} I × B)) ≤ Cardinal.mk I := by
    rw [Cardinal.mk_list_eq_max, max_le_iff]
    exact ⟨hω, by simpa using (mul_le_mul' le_rfl hB).trans_eq hI⟩
  have hb : Cardinal.mk (ℕ × (A × List (ULift.{0} I × B))) ≤ Cardinal.mk I := by
    calc
      _ = ℵ₀ * (Cardinal.mk A * Cardinal.mk (List (ULift.{0} I × B))) := by simp
      _ ≤ Cardinal.mk I * Cardinal.mk I := mul_le_mul' hω ((mul_le_mul' hA hL).trans_eq hI)
      _ = _ := hI
  exact (not_le_of_gt (Cardinal.cantor (Cardinal.mk I))) (by
    simpa using (Cardinal.mk_le_of_injective f.injective).trans hb)

lemma chart_obstruction {X E I J : Type u} [EMetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : Set X) (hc : IsOpen C) [ChartedSpace E C] (a b : C)
    (r : ENNReal) (hr : 0 < r) (f : I → X)
    (hs : ∀ U : Set X, IsOpen U → (U ∩ eball a.val r).Nonempty → ∃ i, f i ∈ U)
    (hl : ∀ r' : ENNReal, 0 < r' → ∃ d : ENNReal, 0 < d ∧ d < r' / 2 ∧
       ∃ g : J → X, (∀ j, edist (g j) b.val < r'/2) ∧
         ∀ ⦃j k⦄, j ≠ k → d+d ≤ edist (g j) (g k)) : Nonempty (J ↪ ℕ × I) := by
  classical
  let e := chartAt E a
  have ha : a ∈ e.source := mem_chart_source E a
  let U : Set C := e.source ∩ (Subtype.val ⁻¹' eball a.val r)
  have hU : IsOpen U := e.open_source.inter (isOpen_eball.preimage continuous_subtype_val)
  have hUa : a ∈ U := ⟨ha, mem_eball_self hr⟩
  let V : Set E := e '' U
  have hV : IsOpen V := e.isOpen_image_of_subset_source hU inter_subset_left
  let v (i : I) := if hi : f i ∈ C then e (⟨f i, hi⟩ : C) else e a
  have hv : ∀ t : Set E, IsOpen t → (t ∩ V).Nonempty → ∃ i, v i ∈ t := by
    intro t ht htne
    let V' : Set C := U ∩ e ⁻¹' t
    have hV' : IsOpen V' := ((e.continuousOn.mono inter_subset_left).isOpen_inter_preimage hU ht)
    obtain ⟨_,hyt,y,hy,rfl⟩ := htne
    have hh : (Subtype.val '' V' ∩ eball a.val r).Nonempty := ⟨y.val, ⟨y, ⟨hy,hyt⟩, rfl⟩, hy.2⟩
    obtain ⟨i, z, hz, hzi⟩ := hs _ (hc.isOpenMap_subtype_val _ hV') hh
    have hi : f i ∈ C := hzi ▸ z.prop
    have he : (⟨f i,hi⟩ : C) = z := Subtype.ext hzi.symm
    refine ⟨i, ?_⟩
    have hzt : e z ∈ t := hz.2
    simpa only [v, dif_pos hi, he] using hzt
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp hV _ ⟨a,hUa,rfl⟩
  let c : E := e a
  let w (k : ℕ × I) := (k.1 : ℝ) • (v k.2 - c)
  have hw : DenseRange w := by
    apply dense_iff_inter_open.mpr
    intro t ht hne
    obtain ⟨z,hz⟩ := hne
    obtain ⟨n,hn⟩ := exists_nat_gt (‖z‖ / δ + 1)
    have hn' : 0 < (n : ℝ) := lt_trans (by positivity) hn
    let y := c + (n : ℝ)⁻¹ • z
    have hy : y ∈ V := by
      apply hball
      change dist y c < δ
      rw [dist_eq_norm]
      simp only [y, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn')]
      rw [← div_eq_inv_mul, div_lt_iff₀ hn', mul_comm, ← div_lt_iff₀ hδ]
      linarith
    have hf' : Continuous fun k : E => (n : ℝ) • (k-c) := (continuous_id.sub continuous_const).const_smul _
    have heq : (n : ℝ) • (y - c) = z := by simp [y, smul_smul, hn'.ne']
    obtain ⟨i, hi⟩ := hv _ (ht.preimage hf') ⟨y, by simpa [heq] using hz, hy⟩
    exact ⟨w (n,i), hi, ⟨(n,i),rfl⟩⟩
  let m := chartAt E b
  have hb : b ∈ m.source := mem_chart_source E b
  obtain ⟨r',hr',hr'm⟩ := EMetric.isOpen_iff.mp (hc.isOpenMap_subtype_val _ m.open_source) b.val ⟨b,hb,rfl⟩
  obtain ⟨d,hd,hdr',g,hg,hsep⟩ := hl r' hr'
  have half_le : r'/2 ≤ r' := (show r'/2 ≤ r'/2 + r'/2 from le_self_add).trans_eq (ENNReal.add_halves _)
  let T (j : J) : Set C := Subtype.val ⁻¹' eball (g j) d
  have hT (j : J) : T j ⊆ m.source := by
    intro x hx
    have hxx : x.val ∈ eball b.val r' := by
      change edist x.val b.val < r'
      have H : edist x.val (g j) < r'/2 := lt_trans (show edist x.val (g j) < d from hx) hdr'
      exact (edist_triangle _ (g j) _).trans_lt (by simpa only [ENNReal.add_halves] using ENNReal.add_lt_add H (hg j))
    obtain ⟨y,hy,hxy⟩ := hr'm hxx
    simpa only [Subtype.ext hxy] using hy
  have hne (j : J) : (T j).Nonempty := by
    obtain ⟨y,hy,hyj⟩ := hr'm ((hg j).trans_le half_le)
    refine ⟨y, ?_⟩
    change edist y.val (g j) < d
    simpa [hyj] using hd
  have hhit (j : J) : ∃ i, w i ∈ m '' T j := by
    obtain ⟨x,hx⟩ := hne j
    have ho := m.isOpen_image_of_subset_source (isOpen_eball.preimage continuous_subtype_val) (hT j)
    obtain ⟨y, hy, i, rfl⟩ := (mem_closure_iff_nhds.1 (hw (m x))) _ (ho.mem_nhds ⟨x,hx,rfl⟩)
    exact ⟨i,hy⟩
  choose i hi using hhit
  refine ⟨⟨i, ?_⟩⟩
  intro j k he
  by_contra hne'
  obtain ⟨x,hx,ex⟩ := hi j
  obtain ⟨y,hy,ey⟩ := hi k
  have eq : x = y := m.injOn (hT j hx) (hT k hy) (ex.trans ((congrArg w he).trans ey.symm))
  subst y
  have hxd : edist (g j) x.val < d := by rw [edist_comm]; exact hx
  exact (not_lt_of_ge (hsep hne')) ((edist_triangle _ x.val _).trans_lt (ENNReal.add_lt_add hxd hy))

lemma many_graphs {A Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (q : Y →L[ℝ] Czero (ULift.{u} ℕ)) :
    ∀ r : ENNReal, 0 < r → ∃ d : ENNReal, 0 < d ∧ d < r/2 ∧
      ∃ g : Set (Giant A) → ClosedSubspace ℝ (Ambient q (Czero (Giant A))),
        (∀ s, edist (g s) (gapMap (rb q) (grp 0)) < r/2) ∧
          ∀ ⦃s t⦄, s ≠ t → d+d ≤ edist (g s) (g t) := by
  let W := Czero (Giant A)
  let Z := Czero (ULift.{u} ℕ)
  let J := Kern q
  intro r hr
  have hr₂ : 0 < r/2 := by
    by_contra! hh
    have he : r/2 = 0 := le_antisymm hh bot_le
    have he' := ENNReal.add_halves r
    rw [he, add_zero] at he'
    exact hr.ne he'
  obtain ⟨η,hη,hηr⟩ := tiny_real (r/2) hr₂
  let ε : ℝ := min 1 (η/4)
  have hε : 0 < ε := by positivity
  have hε₁ : ε ≤ 1 := min_le_left _ _
  have hεη : 4*ε ≤ η := by linarith [min_le_right (1:ℝ) (η/4)]
  let Q (s : Set (Giant A)) : (Y × W) →L[ℝ] J × Z :=
    (0 : Y × W →L[ℝ] J).prod ((czPull (codeEmb s)).comp (ContinuousLinearMap.snd ℝ Y W))
  have hQ (s : Set (Giant A)) : ‖Q s‖ ≤ 1 := by
    apply (Q s).opNorm_le_bound zero_le_one
    intro x
    change ‖((0 : J), czPull (codeEmb s) x.2)‖ ≤ 1 * ‖x‖
    rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _), one_mul]
    refine ((czPull (codeEmb s)).le_opNorm x.2).trans ?_
    rw [Prod.norm_def]
    simpa only [one_mul] using mul_le_mul (czPull_norm (codeEmb s)) (le_max_right ‖x.1‖ ‖x.2‖) (norm_nonneg _) zero_le_one
  have hQ' (s : Set (Giant A)) : ‖ε • Q s‖ ≤ ε := by
    apply op_unit _ hε.le
    intro x hx
    change ‖ε • Q s x‖ ≤ ε
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε]
    have hy : ‖Q s x‖ ≤ 1 := ((Q s).le_opNorm x).trans (by simpa using mul_le_mul (hQ s) hx (norm_nonneg x) zero_le_one)
    simpa using mul_le_mul_of_nonneg_left hy hε.le
  refine ⟨ENNReal.ofReal (ε/8), by positivity, ?_, fun s => gapMap (rb q) (grp (ε • Q s)), ?_, ?_⟩
  · exact (ENNReal.ofReal_le_ofReal (by linarith)).trans_lt hηr
  · intro s
    rw [gapMap_dist]
    refine (grp_upper _ _).trans_lt ((ENNReal.ofReal_le_ofReal ?_).trans_lt hηr)
    simpa using (show 2 * ‖ε • Q s‖ ≤ η by linarith [hQ' s])
  · intro s t hst
    rw [gapMap_dist, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply le_trans (ENNReal.ofReal_le_ofReal (show ε/8 + ε/8 ≤ ε/2 by linarith))
    obtain ⟨n,hn⟩ := Function.ne_iff.mp (fun eq => hst (codeSet_faithful eq))
    let i : ULift.{0} (ULift.{u} ℕ) := ⟨⟨n⟩⟩
    let x : Y × W := (0,czSingle (codeEmb s i))
    have hx : ‖x‖ ≤ 1 := by
      change max ‖(0 : Y)‖ ‖czSingle (codeEmb s i)‖ ≤ 1
      exact max_le (by simp) (czSingle_norm _)
    apply grp_lower _ _ ((hQ' _).trans hε₁) ((hQ' _).trans hε₁) x hx
    have hneq : codeEmb t i ≠ codeEmb s i := fun eq => hn (congrArg ULift.down eq).symm
    have hh : (((ε • Q s) x - (ε • Q t) x).2 : Z) i = ε := by
      change ε * czSingle (codeEmb s i) (codeEmb s i) - ε * czSingle (codeEmb s i) (codeEmb t i) = ε
      rw [(czSingle_at (codeEmb s i) (codeEmb s i)).1 rfl, (czSingle_at (codeEmb s i) (codeEmb t i)).2 hneq]
      ring
    have hhh := (cz_le (((ε • Q s) x - (ε • Q t) x).2 : Z) (norm_nonneg _)).mp le_rfl i
    rw [hh, Real.norm_eq_abs, abs_of_pos hε] at hhh
    have hle := hhh.trans (le_max_right ‖((ε • Q s) x - (ε • Q t) x).1‖ ‖((ε • Q s) x - (ε • Q t) x).2‖)
    exact (show 2*(ε/2) ≤ ε by linarith).trans hle

end GapCounterexample
open GapCounterexample

set_option maxHeartbeats 1000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_421732.main) := by
  classical
  intro h
  let Z := Czero (ULift ℕ)
  let Y := LOne (BallIdx Z)
  let q : Y →L[ℝ] Z := qMap
  let J := Kern q
  letI : CompleteSpace J := q.isClosed_ker.completeSpace_coe
  let A := J × Z
  let D := (A →L[ℝ] Y) × Y
  let I := Giant D
  letI : Nonempty I := ⟨⟨0, (0,0)⟩⟩
  let W := Czero I
  let X := Ambient q W
  let a : ClosedSubspace ℝ X := grp 0
  let b : ClosedSubspace ℝ X := gapMap (rb q) (grp 0)
  have H := h ℝ X a
  obtain ⟨ho, E, ni, si, _, ⟨charts⟩⟩ := H
  letI : NormedAddCommGroup E := ni
  letI : NormedSpace ℝ E := si
  let C := connectedComponent a
  letI : ChartedSpace E C := charts
  have hb : b ∈ C := same_component q qLift
  have hc : IsOpen C := ho
  have inj := chart_obstruction (E := E) C hc ⟨a,mem_connectedComponent⟩ ⟨b,hb⟩ (ENNReal.ofReal (1/2))
    (by positivity) (fun d => grp (finiteOp d)) (J := Set I) (fun U hU hne => ?_) (many_graphs q)
  · obtain ⟨hω,hD⟩ := big_card (A := D)
    have hA : Cardinal.mk (A →L[ℝ] Y) ≤ Cardinal.mk D :=
      Cardinal.mk_le_of_injective (f := fun f : A →L[ℝ] Y => ((f,0) : D)) (fun _ _ h => congrArg Prod.fst h)
    have hY : Cardinal.mk Y ≤ Cardinal.mk D :=
      Cardinal.mk_le_of_injective (f := fun y : Y => ((0,y) : D)) (fun _ _ h => congrArg Prod.snd h)
    exact no_card hω (hA.trans hD) (hY.trans hD) inj
  · obtain ⟨S,hSU,hSA⟩ := hne
    obtain ⟨T,rfl⟩ := grp_zero_nbhd S hSA
    obtain ⟨r,hr,hs⟩ := EMetric.isOpen_iff.mp hU _ hSU
    obtain ⟨ε,hε,hεr⟩ := tiny_real r hr
    obtain ⟨d,hd⟩ := finiteOp_approx T (ε/2) (by positivity)
    refine ⟨d, hs ((grp_upper _ _).trans_lt ?_)⟩
    apply lt_trans _ hεr
    apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).2
    rw [norm_sub_rev]
    linarith