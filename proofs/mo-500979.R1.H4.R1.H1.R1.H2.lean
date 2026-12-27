import OMAReductions.R_mo_500979_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open MeasureTheory Set TopologicalSpace
open scoped NNReal

namespace OMA.P_mo_500979_R1_H4_R1_H1_R1_H2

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

private def trials (a : ℕ → Candidate) (n : ℕ) : Set (Paths × Paths) :=
  {p | ∃ k : ℕ, ∀ i ≤ n, error p (a k) i ≤ 1 / ((n : ℝ) + 1)}

private theorem measurableSample (q : ℚ) : Measurable (fun f : Paths ↦ sample f q) := by
  let t := Real.toNNReal (q : ℝ)
  have hp (i : Fin 3) : Measurable (fun f : Paths ↦ f i t) :=
    (measurable_pi_apply t).comp (measurable_pi_apply i)
  have hprod : Measurable (fun (f : Paths) (i : Fin 3) ↦ f i t) := measurable_pi_lambda _ hp
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).measurable.comp hprod

private theorem measurableGap {X : Type*} [MeasurableSpace X]
    {f : X → Paths} {x : X → Space} (hf : Measurable f) (hx : Measurable x) :
    Measurable (fun a ↦ gap (f a) (x a)) := by
  simp_rw [gap, trace, Metric.infDist_closure, Metric.infDist_eq_iInf, iInf_range']
  exact .iInf fun q ↦ hx.dist ((measurableSample q).comp hf)

set_option maxHeartbeats 1500000 in
private theorem measurableLoss {X : Type*} [MeasurableSpace X]
    {f g : X → Paths} (hf : Measurable f) (hg : Measurable g)
    (u v : C(Ambient, Ambient)) (x : Space) :
    Measurable (fun a ↦ loss (f a) (g a) u v x) := by
  let z (a : X) : Ambient := liftPoint (f a) x
  let y (a : X) : Ambient := u (z a)
  have hd : Measurable (fun a ↦ gap (f a) x) := measurableGap hf measurable_const
  have hz : Measurable z := measurable_const.prodMk hd.inv
  have hy : Measurable y := u.continuous.measurable.comp hz
  have hback : Measurable (fun a ↦ v (y a)) := v.continuous.measurable.comp hy
  have hd' : Measurable (fun a ↦ gap (g a) (y a).1) := measurableGap hg hy.fst
  have herr : Measurable (fun a ↦ |gap (g a) (y a).1 * (y a).2 - 1| +
      dist (v (y a)) (z a)) :=
    ((hd'.fun_mul hy.snd).fun_sub measurable_const).abs.fun_add (hback.dist hz)
  exact herr.ite (measurableSet_lt measurable_const hd) measurable_const

private theorem measurableError (w : Candidate) (i : ℕ) :
    Measurable (fun p : Paths × Paths ↦ error p w i) := by
  unfold error
  exact (measurableLoss measurable_fst measurable_snd w.1 w.2 _).fun_add
    (measurableLoss measurable_snd measurable_fst w.2 w.1 _)

private theorem measurableTrials (a : ℕ → Candidate) (n : ℕ) :
    MeasurableSet (trials a n) := by
  have he : trials a n =
      ⋃ k : ℕ, ⋂ i : Fin (n + 1), {p | error p (a k) i ≤ 1 / ((n : ℝ) + 1)} := by
    ext p
    simp only [trials, mem_ofPred_eq, mem_iUnion, mem_iInter]
    exact exists_congr fun k ↦ ⟨fun hk i ↦ hk i (Nat.le_of_lt_succ i.isLt),
      fun hk i hi ↦ hk ⟨i, Nat.lt_succ_of_le hi⟩⟩
  rw [he]
  exact MeasurableSet.iUnion fun k ↦ MeasurableSet.iInter fun i ↦
    measurableSet_le (measurableError (a k) i) measurable_const

end

end OMA.P_mo_500979_R1_H4_R1_H1_R1_H2

set_option maxHeartbeats 1500000 in
theorem OMA.solution : OMA.R_mo_500979_R1_H4_R1_H1_R1.H2 :=
  OMA.P_mo_500979_R1_H4_R1_H1_R1_H2.measurableTrials
