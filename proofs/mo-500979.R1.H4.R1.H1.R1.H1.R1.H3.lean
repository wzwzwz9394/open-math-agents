import OMAReductions.R_mo_500979_R1_H4_R1_H1_R1_H1_R1
import Mathlib

/-! Use a dense sequence to choose finitely many test maps. -/

-- Credit: @bigdegenenergy

open MeasureTheory Set Topology TopologicalSpace
open scoped NNReal ENNReal

namespace OMA.P_mo_500979_R1_H4_R1_H1_R1_H1_R1_H3

noncomputable section


private abbrev Paths := Fin 3 → NNReal → ℝ
private abbrev Space := EuclideanSpace ℝ (Fin 3)
private abbrev Ambient := Space × ℝ
private abbrev Candidate := C(Ambient, Ambient) × C(Ambient, Ambient)

private def sample (f : Paths) (q : ℚ) : Space :=
  WithLp.toLp 2 (fun i ↦ f i (Real.toNNReal (q : ℝ)))

private def trace (f : Paths) : Set Space := closure (range (sample f))

private def gap (f : Paths) (x : Space) : ℝ := Metric.infDist x (trace f)

private def liftPoint (f : Paths) (x : Space) : Ambient := (x, (gap f x)⁻¹)

private def loss (f g : Paths) (u v : C(Ambient, Ambient)) (x : Space) : ℝ :=
  if 0 < gap f x then
    let y := u (liftPoint f x)
    |gap g y.1 * y.2 - 1| + dist (v y) (liftPoint f x)
  else 0

private def error (p : Paths × Paths) (w : Candidate) (i : ℕ) : ℝ :=
  loss p.1 p.2 w.1 w.2 (denseSeq Space i) +
    loss p.2 p.1 w.2 w.1 (denseSeq Space i)

private def tol (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private def poolTrials (a : Finset Candidate) (n : ℕ) : Set (Paths × Paths) :=
  {p | ∃ w ∈ a, ∀ i ≤ n, error p w i ≤ tol n}

private def strictTrials (K : Set Candidate) (n : ℕ) : Set (Paths × Paths) :=
  {p | ∃ w ∈ K, ∀ i ≤ n, error p w i < tol n}

private theorem continuousLoss {W : Type*} [TopologicalSpace W] (f g : Paths) (x : Space)
    {u v : W → C(Ambient, Ambient)} (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun w ↦ loss f g (u w) (v w) x) := by
  by_cases hx : 0 < gap f x
  · let y (w : W) := u w (liftPoint f x)
    have hy : Continuous y := (continuous_eval_const _).comp hu
    have hval : Continuous (fun w ↦ v w (y w)) := hv.eval hy
    simp only [loss, if_pos hx]
    change Continuous (fun w ↦ |gap g (y w).1 * (y w).2 - 1| +
      dist (v w (y w)) (liftPoint f x))
    have hb : Continuous (fun w ↦ gap g (y w).1) :=
      (Metric.continuous_infDist_pt (trace g)).comp hy.fst
    exact ((hb.fun_mul hy.snd).fun_sub continuous_const).abs.fun_add
      (hval.dist continuous_const)
  · simp only [loss, if_neg hx]
    exact continuous_const

private theorem continuousError (p : Paths × Paths) (i : ℕ) :
    Continuous (fun w : Candidate ↦ error p w i) := by
  unfold error
  exact (continuousLoss p.1 p.2 _ continuous_fst continuous_snd).fun_add
    (continuousLoss p.2 p.1 _ continuous_snd continuous_fst)

private theorem finitePool (m : Measure (Paths × Paths)) (K : Set Candidate)
    (n : ℕ) (ε : ℝ≥0∞) (hε : ε < m (strictTrials K n)) :
    ∃ a : Finset Candidate, (a : Set Candidate) ⊆ K ∧ ε < m (poolTrials a n) := by
  classical
  obtain ⟨_, w, hw, _⟩ := nonempty_of_measure_ne_zero (ne_of_gt (zero_le.trans_lt hε))
  let : Nonempty K := ⟨⟨w, hw⟩⟩
  let s := denseSeq K
  let pool (j : ℕ) : Finset Candidate := (Finset.range (j + 1)).image fun k ↦ (s k).val
  have hpool (j : ℕ) : (pool j : Set Candidate) ⊆ K := by
    intro v hv
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hv
    exact (s k).property
  have hmono : Monotone (fun j ↦ poolTrials (pool j) n) := by
    intro j k hjk p hp
    obtain ⟨v, hv, htest⟩ := hp
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hv
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_range.mpr
      ((Finset.mem_range.mp hl).trans_le (Nat.succ_le_succ hjk))), htest⟩
  have hcover : strictTrials K n ⊆ ⋃ j, poolTrials (pool j) n := by
    rintro p ⟨v, hv, htest⟩
    let U : Set K := ⋂ i : Fin (n + 1), {u | error p u.val i < tol n}
    have hU : IsOpen U := isOpen_iInter_of_finite fun i ↦
      isOpen_lt ((continuousError p i).comp continuous_subtype_val) continuous_const
    have hvU : (⟨v, hv⟩ : K) ∈ U :=
      mem_iInter.mpr fun i ↦ htest i (Nat.le_of_lt_succ i.isLt)
    obtain ⟨u, hu, ⟨k, hk⟩⟩ := mem_closure_iff.mp
      (denseRange_denseSeq K ⟨v, hv⟩) U hU hvU
    refine mem_iUnion.mpr ⟨k, (s k).val, Finset.mem_image_of_mem _
      (Finset.mem_range.mpr (Nat.lt_succ_self k)), fun i hi ↦ ?_⟩
    change error p (s k).val i ≤ tol n
    change s k = u at hk
    rw [hk]
    exact (mem_iInter.mp hu ⟨i, Nat.lt_succ_of_le hi⟩).le
  have hlarge := hε.trans_le (measure_mono hcover)
  rw [hmono.measure_iUnion] at hlarge
  obtain ⟨j, hj⟩ := lt_iSup_iff.mp hlarge
  exact ⟨pool j, hpool j, hj⟩

end

end OMA.P_mo_500979_R1_H4_R1_H1_R1_H1_R1_H3

theorem OMA.solution : OMA.R_mo_500979_R1_H4_R1_H1_R1_H1_R1.H3 :=
  OMA.P_mo_500979_R1_H4_R1_H1_R1_H1_R1_H3.finitePool
