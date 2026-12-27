import OMAReductions.R_mo_500979_R1_H4_R1_H1_R1_H1_R1
import Mathlib

/-! Obtain compact closure for finite families with growing local control. -/

-- Credit: @bigdegenenergy

open Set Topology

namespace OMA.P_mo_500979_R1_H4_R1_H1_R1_H1_R1_H2

noncomputable section
private abbrev Space := EuclideanSpace ℝ (Fin 3)
private abbrev Ambient := Space × ℝ
private abbrev Candidate := C(Ambient, Ambient) × C(Ambient, Ambient)

private def tol (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private def stageControlled (B : ℕ → ℕ) (D : ℕ → ℕ → ℕ) (n : ℕ)
    (f : C(Ambient, Ambient)) : Prop :=
  (∀ r ≤ n, ∀ x : Ambient, ‖x‖ ≤ r → ‖f x‖ ≤ B r) ∧
  ∀ r ≤ n, ∀ m ≤ n, ∀ x y : Ambient,
    ‖x‖ ≤ r → ‖y‖ ≤ r → dist x y ≤ tol (D r m) → dist (f x) (f y) ≤ tol m

private def controlled (B : ℕ → ℕ) (D : ℕ → ℕ → ℕ) (f : Ambient → Ambient) : Prop :=
  (∀ r : ℕ, ∀ x : Ambient, ‖x‖ ≤ r → ‖f x‖ ≤ B r) ∧
  ∀ r m : ℕ, ∀ x y : Ambient, ‖x‖ ≤ r → ‖y‖ ≤ r → dist x y ≤ tol (D r m) →
    dist (f x) (f y) ≤ tol m

private def family (B : ℕ → ℕ) (D : ℕ → ℕ → ℕ) : Set Candidate :=
  {w | controlled B D w.1 ∧ controlled B D w.2}

private theorem controlEquicontinuous {ι : Type*} {B : ℕ → ℕ} {D : ℕ → ℕ → ℕ}
    {F : ι → Ambient → Ambient} (hF : ∀ i, controlled B D (F i)) :
    Equicontinuous F := by
  intro x
  refine Metric.equicontinuousAt_iff.mpr fun ε hε ↦ ?_
  obtain ⟨r, hr⟩ := exists_nat_gt ‖x‖
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  let δ := min ((r : ℝ) - ‖x‖) (tol (D r m))
  have ht : 0 < tol (D r m) := by unfold tol; positivity
  refine ⟨δ, lt_min (sub_pos.mpr hr) ht, fun y hy i ↦ ?_⟩
  have hy' : ‖y‖ ≤ r := by
    have hh : ‖y‖ ≤ dist y x + ‖x‖ := by
      simpa only [dist_zero_right] using dist_triangle y x (0 : Ambient)
    have hh' := hy.trans_le (min_le_left _ _)
    linarith
  have hxy : dist x y ≤ tol (D r m) := by
    rw [dist_comm]
    exact hy.le.trans (min_le_right _ _)
  exact ((hF i).2 r m x y hr.le hy' hxy).trans_lt hm

private theorem compactControlled (B : ℕ → ℕ) (D : ℕ → ℕ → ℕ) :
    IsCompact {f : C(Ambient, Ambient) | controlled B D f} := by
  let S : Set (Ambient → Ambient) := {f | controlled B D f}
  have hEq : Equicontinuous ((↑) : S → Ambient → Ambient) :=
    controlEquicontinuous fun f ↦ f.2
  have himage : ContinuousMap.toFun '' {f : C(Ambient, Ambient) | controlled B D f} = S := by
    ext f
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact hg
    · intro hf
      exact ⟨⟨f, hEq.continuous ⟨f, hf⟩⟩, hf, rfl⟩
  apply ArzelaAscoli.isCompact_of_equicontinuous
  · rw [himage]
    let r (x : Ambient) : ℕ := (exists_nat_gt ‖x‖).choose
    have hr (x : Ambient) : ‖x‖ ≤ r x := (exists_nat_gt ‖x‖).choose_spec.le
    have hbounding := isCompact_univ_pi fun x : Ambient ↦
      isCompact_closedBall (0 : Ambient) (B (r x) : ℝ)
    refine hbounding.of_isClosed_subset ?_ fun f (hf : controlled B D f) ↦ ?_
    · have hnorm (x : Ambient) : Continuous (fun f : Ambient → Ambient ↦ ‖f x‖) :=
        (continuous_apply x).norm
      have hdist (x y : Ambient) : Continuous (fun f : Ambient → Ambient ↦ dist (f x) (f y)) :=
        (continuous_apply x).dist (continuous_apply y)
      have hS : S =
        (⋂ (n : ℕ) (x : Ambient) (_ : ‖x‖ ≤ n), {f | ‖f x‖ ≤ B n}) ∩
        (⋂ (n : ℕ) (m : ℕ) (x : Ambient) (y : Ambient) (_ : ‖x‖ ≤ n) (_ : ‖y‖ ≤ n)
          (_ : dist x y ≤ tol (D n m)), {f | dist (f x) (f y) ≤ tol m}) := by
        ext f
        simp only [S, controlled, mem_ofPred_eq, mem_inter_iff, mem_iInter]
      rw [hS]
      exact (isClosed_iInter fun n ↦ isClosed_iInter fun x ↦ isClosed_iInter fun _ ↦
        isClosed_le (hnorm x) continuous_const).inter
        (isClosed_iInter fun n ↦ isClosed_iInter fun m ↦ isClosed_iInter fun x ↦
          isClosed_iInter fun y ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
          isClosed_iInter fun _ ↦ isClosed_le (hdist x y) continuous_const)
    · apply mem_univ_pi.mpr
      intro x
      exact mem_closedBall_zero_iff.mpr (hf.1 (r x) x (hr x))
  · exact controlEquicontinuous fun f ↦ f.2

private theorem compactFamily (B : ℕ → ℕ) (D : ℕ → ℕ → ℕ) :
    IsCompact (family B D) :=
  (compactControlled B D).prod (compactControlled B D)
private theorem tolPositive (n : ℕ) : 0 < tol n := by
  unfold tol
  positivity

private theorem tolAntitone : Antitone tol := by
  intro n m hnm
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hnm)

private theorem individualBound (f : C(Ambient, Ambient)) (r : ℕ) :
    ∃ L : ℕ, ∀ x : Ambient, ‖x‖ ≤ r → ‖f x‖ ≤ L := by
  obtain ⟨v, hv⟩ := (isCompact_closedBall (0 : Ambient) (r : ℝ)).bddAbove_image
    f.continuous.norm.continuousOn
  obtain ⟨L, hL⟩ := exists_nat_gt v
  exact ⟨L, fun x hx ↦ (hv ⟨x, mem_closedBall_zero_iff.mpr hx, rfl⟩).trans hL.le⟩

private theorem individualModulus (f : C(Ambient, Ambient)) (r m : ℕ) :
    ∃ d : ℕ, ∀ x y : Ambient, ‖x‖ ≤ r → ‖y‖ ≤ r →
      dist x y ≤ tol d → dist (f x) (f y) ≤ tol m := by
  have hUC := (isCompact_closedBall (0 : Ambient) (r : ℝ)).uniformContinuousOn_of_continuous
    f.continuous.continuousOn
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff_le.mp hUC _ (tolPositive m)
  obtain ⟨d, hd⟩ := exists_nat_one_div_lt hδ
  exact ⟨d, fun x y hx hy hxy ↦ h x (mem_closedBall_zero_iff.mpr hx)
    y (mem_closedBall_zero_iff.mpr hy) (hxy.trans hd.le)⟩

private theorem extendControls (B : ℕ → ℕ) (D : ℕ → ℕ → ℕ)
    (a : ℕ → Finset C(Ambient, Ambient))
    (ha : ∀ n, ∀ f ∈ a n, stageControlled B D n f) :
    ∃ B' D', ∀ n, ∀ f ∈ a n, controlled B' D' f := by
  classical
  choose bound hbound using individualBound
  choose modulus hmodulus using individualModulus
  let early (n : ℕ) : Finset C(Ambient, Ambient) := (Finset.range n).biUnion a
  have memEarly {n k : ℕ} {f : C(Ambient, Ambient)} (hk : k < n) (hf : f ∈ a k) :
      f ∈ early n := Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk, hf⟩
  let B' (r : ℕ) : ℕ := max (B r) ((early r).sup fun f ↦ bound f r)
  let D' (r m : ℕ) : ℕ := max (D r m) ((early (max r m)).sup fun f ↦ modulus f r m)
  refine ⟨B', D', fun n f hf ↦ ⟨?_, ?_⟩⟩
  · intro r x hx
    by_cases hn : r ≤ n
    · have hle : B r ≤ B' r := le_max_left _ _
      exact ((ha n f hf).1 r hn x hx).trans (by exact_mod_cast hle)
    · have hle : bound f r ≤ B' r :=
        (Finset.le_sup (f := fun f ↦ bound f r) (memEarly (lt_of_not_ge hn) hf)).trans
          (le_max_right _ _)
      exact (hbound f r x hx).trans (by exact_mod_cast hle)
  · intro r m x y hx hy hxy
    by_cases hn : max r m ≤ n
    · exact (ha n f hf).2 r ((le_max_left _ _).trans hn) m ((le_max_right _ _).trans hn)
        x y hx hy (hxy.trans (tolAntitone (le_max_left _ _)))
    · have hle : modulus f r m ≤ D' r m :=
        (Finset.le_sup (f := fun f ↦ modulus f r m) (memEarly (lt_of_not_ge hn) hf)).trans
          (le_max_right _ _)
      exact hmodulus f r m x y hx hy (hxy.trans (tolAntitone hle))

private theorem compactPools (B : ℕ → ℕ) (D : ℕ → ℕ → ℕ) (a : ℕ → Finset Candidate)
    (ha : ∀ n, ∀ w ∈ a n, stageControlled B D n w.1 ∧ stageControlled B D n w.2) :
    IsCompact (closure (⋃ n, (a n : Set Candidate))) := by
  classical
  let maps (n : ℕ) : Finset C(Ambient, Ambient) := (a n).image Prod.fst ∪ (a n).image Prod.snd
  have hm n f (hf : f ∈ maps n) : stageControlled B D n f := by
    rcases Finset.mem_union.mp hf with h | h
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp h
      exact (ha n w hw).1
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp h
      exact (ha n w hw).2
  obtain ⟨B', D', hc⟩ := extendControls B D maps hm
  have hK := compactFamily B' D'
  apply hK.of_isClosed_subset isClosed_closure
  apply closure_minimal ?_ hK.isClosed
  rintro w hw
  obtain ⟨n, hn⟩ := mem_iUnion.mp hw
  exact ⟨hc n w.1 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hn)),
    hc n w.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hn))⟩

end

end OMA.P_mo_500979_R1_H4_R1_H1_R1_H1_R1_H2

theorem OMA.solution : OMA.R_mo_500979_R1_H4_R1_H1_R1_H1_R1.H2 :=
  OMA.P_mo_500979_R1_H4_R1_H1_R1_H1_R1_H2.compactPools
