import OMAReductions.R_mo_375198_R1_H3_R1_H1_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
namespace OMA.R_mo_375198_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1

open Manifold Set Metric Filter
open scoped Manifold ContDiff Topology

noncomputable section

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Each compact set in a smooth topological plane lies in a chart onto the plane. -/
def H1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace Plane M]
    [IsManifold (𝓡 2) ∞ M] (_ : M ≃ₜ Plane) (K : Set M), IsCompact K →
    ∃ e : OpenPartialHomeomorph M Plane, K ⊆ e.source ∧ e.target = univ ∧
      ContMDiffOn (𝓡 2) (𝓡 2) ∞ e e.source ∧
      ContMDiffOn (𝓡 2) (𝓡 2) ∞ e.symm e.target

/-- A smooth plane chart defined on a closed disk extends there to a global diffeomorphism. -/
def H2 : Prop :=
  ∀ (e : OpenPartialHomeomorph Plane Plane) (r : ℝ), 0 < r →
    closedBall 0 r ⊆ e.source →
    ContMDiffOn (𝓡 2) (𝓡 2) ∞ e e.source →
    ContMDiffOn (𝓡 2) (𝓡 2) ∞ e.symm e.target →
    ∃ d : Diffeomorph (𝓡 2) (𝓡 2) Plane Plane ∞, EqOn d e (closedBall 0 r)

variable {M : Type} [TopologicalSpace M] [ChartedSpace Plane M]

private structure Chart (M : Type) [TopologicalSpace M] [ChartedSpace Plane M] where
  map : OpenPartialHomeomorph M Plane
  target_univ : map.target = univ
  smooth : ContMDiffOn (𝓡 2) (𝓡 2) ∞ map map.source
  smooth_inv : ContMDiffOn (𝓡 2) (𝓡 2) ∞ map.symm map.target

private theorem Chart.mem_target (c : Chart M) (y : Plane) : y ∈ c.map.target := by
  rw [c.target_univ]
  trivial

private def Chart.imageBall (c : Chart M) (r : ℝ) : Set M :=
  c.map.source ∩ c.map ⁻¹' ball 0 r

private theorem Chart.isOpen_imageBall (c : Chart M) (r : ℝ) :
    IsOpen (c.imageBall r) :=
  c.map.isOpen_inter_preimage isOpen_ball

private theorem Chart.mem_imageBall (c : Chart M) {r : ℝ} {y : Plane} (hy : y ∈ ball 0 r) :
    c.map.symm y ∈ c.imageBall r :=
  ⟨c.map.map_target (c.mem_target y), by
    change c.map (c.map.symm y) ∈ ball 0 r
    rwa [c.map.right_inv (c.mem_target y)]⟩

private theorem Chart.exists_radius (c : Chart M) {K : Set M} (hK : IsCompact K)
    (hsub : K ⊆ c.map.source) (a : ℝ) :
    ∃ r > a, K ⊆ c.imageBall r := by
  obtain ⟨r, hlt, hr⟩ :=
    (hK.image_of_continuousOn (c.map.continuousOn.mono hsub)).isBounded.subset_ball_lt a 0
  exact ⟨r, hlt, fun x hx => ⟨hsub hx, hr ⟨x, hx, rfl⟩⟩⟩

private theorem Chart.reconcile (c b : Chart M) (r : ℝ) (hr : 0 < r)
    (hsub : c.map.symm '' closedBall 0 r ⊆ b.map.source) (h2 : H2) :
    ∃ a : Chart M, a.map.source = b.map.source ∧
      EqOn a.map.symm c.map.symm (closedBall 0 r) := by
  let e := c.map.symm.trans b.map
  have he : closedBall 0 r ⊆ e.source :=
    fun y hy => ⟨c.mem_target y, hsub ⟨y, hy, rfl⟩⟩
  have he₁ : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e e.source :=
    b.smooth.comp (c.smooth_inv.mono fun _ hy => hy.1) fun _ hy => hy.2
  have he₂ : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e.symm e.target :=
    c.smooth.comp (b.smooth_inv.mono fun _ hy => hy.1) fun _ hy => hy.2
  obtain ⟨d, hd⟩ := h2 e r hr he he₁ he₂
  let D := d.symm.toHomeomorph.toOpenPartialHomeomorph
  let a : Chart M := ⟨b.map.trans D, by simp [D, b.target_univ],
    d.symm.contMDiff.contMDiffOn.comp (b.smooth.mono fun _ hx => hx.1) fun _ hx => hx.2,
    b.smooth_inv.comp (d.contMDiff.contMDiffOn.mono fun _ hx => hx.1) fun _ hx => hx.2⟩
  refine ⟨a, by simp [a, D], ?_⟩
  intro y hy
  change b.map.symm (d y) = c.map.symm y
  rw [hd hy]
  exact b.map.left_inv (he hy).2

private theorem glue (c : ℕ → Chart M) (r : ℕ → ℝ)
    (hr : Monotone r) (hcov : ∀ y : Plane, ∃ n, y ∈ ball 0 (r n))
    (hcovM : ∀ x : M, ∃ n, x ∈ (c n).imageBall (r n))
    (hstep : ∀ n, EqOn (c (n + 1)).map.symm (c n).map.symm (ball 0 (r n))) :
    Nonempty (Diffeomorph (𝓡 2) (𝓡 2) M Plane ∞) := by
  classical
  have hagree (y : Plane) (i j : ℕ) (hij : i ≤ j) (hy : y ∈ ball 0 (r i)) :
      (c j).map.symm y = (c i).map.symm y := by
    induction j, hij using Nat.le_induction with
    | base => rfl
    | succ j hij ih =>
      exact (hstep j (ball_subset_ball (hr hij) hy)).trans ih
  let g (y : Plane) := (c (Nat.find (hcov y))).map.symm y
  have hg (n : ℕ) : EqOn g (c n).map.symm (ball 0 (r n)) := by
    intro y hy
    exact (hagree y _ _ (Nat.find_min' (hcov y) hy) (Nat.find_spec (hcov y))).symm
  have hinj : Function.Injective g := by
    intro y z heq
    obtain ⟨i, hi⟩ := hcov y
    obtain ⟨j, hj⟩ := hcov z
    let n := max i j
    have hy := ball_subset_ball (hr (le_max_left i j)) hi
    have hz := ball_subset_ball (hr (le_max_right i j)) hj
    rw [hg n hy, hg n hz] at heq
    exact (c n).map.symm.injOn ((c n).mem_target y) ((c n).mem_target z) heq
  have hinverse (n : ℕ) {x : M} (hx : x ∈ (c n).imageBall (r n)) :
      g ((c n).map x) = x :=
    (hg n hx.2).trans ((c n).map.left_inv hx.1)
  have hsurj : Function.Surjective g := by
    intro x
    obtain ⟨n, hn⟩ := hcovM x
    exact ⟨(c n).map x, hinverse n hn⟩
  let E := Equiv.ofBijective g ⟨hinj, hsurj⟩
  refine ⟨Diffeomorph.symm ⟨E, ?_, ?_⟩⟩
  · intro y
    obtain ⟨n, hy⟩ := hcov y
    refine ((c n).smooth_inv y ((c n).mem_target y)).contMDiffAt
      ((c n).map.open_target.mem_nhds ((c n).mem_target y))
      |>.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hy] with z hz
    exact hg n hz
  · intro x
    obtain ⟨n, hx⟩ := hcovM x
    refine ((c n).smooth x hx.1).contMDiffAt ((c n).map.open_source.mem_nhds hx.1)
      |>.congr_of_eventuallyEq ?_
    filter_upwards [(c n).isOpen_imageBall (r n) |>.mem_nhds hx] with z hz
    apply E.injective
    exact (E.apply_symm_apply z).trans (hinverse n hz).symm

theorem main : H1 → H2 → OMA.R_mo_375198_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro h1 h2 M _ _ _ _ ⟨F⟩
  classical
  let K (n : ℕ) := F.symm '' closedBall 0 (n : ℝ)
  have hK (n : ℕ) : IsCompact (K n) :=
    (isCompact_closedBall _ _).image F.symm.continuous
  have chart (C : Set M) (hC : IsCompact C) :
      ∃ c : Chart M, C ⊆ c.map.source := by
    obtain ⟨e, hsub, ht, hs, hi⟩ := h1 M F C hC
    exact ⟨⟨e, ht, hs, hi⟩, hsub⟩
  let State (n : ℕ) := { p : Chart M × ℝ //
    (n : ℝ) < p.2 ∧ K n ⊆ p.1.imageBall p.2 }
  have base : Nonempty (State 0) := by
    obtain ⟨c, hc⟩ := chart (K 0) (hK 0)
    obtain ⟨r, hr, hsub⟩ := c.exists_radius (hK 0) hc 0
    exact ⟨⟨(c, r), by simpa using hr, hsub⟩⟩
  have step (n : ℕ) (s : State n) :
      ∃ t : State (n + 1), s.val.2 < t.val.2 ∧
        EqOn t.val.1.map.symm s.val.1.map.symm (ball 0 s.val.2) := by
    let C := s.val.1.map.symm '' closedBall 0 s.val.2
    have hC : IsCompact C :=
      (isCompact_closedBall _ _).image_of_continuousOn
        (s.val.1.map.continuousOn_symm.mono fun y _ => s.val.1.mem_target y)
    obtain ⟨b, hb⟩ := chart (C ∪ K (n + 1)) (hC.union (hK (n + 1)))
    have hr : 0 < s.val.2 := (Nat.cast_nonneg n).trans_lt s.property.1
    obtain ⟨a, ha, hagree⟩ := s.val.1.reconcile b s.val.2 hr
      (fun x hx => hb (Or.inl hx)) h2
    have hsub : K (n + 1) ⊆ a.map.source := fun x hx => ha ▸ hb (Or.inr hx)
    obtain ⟨r, hlt, hcover⟩ := a.exists_radius (hK (n + 1)) hsub
      (max s.val.2 ((n + 1 : ℕ) : ℝ))
    exact ⟨⟨(a, r), (le_max_right _ _).trans_lt hlt, hcover⟩,
      (le_max_left _ _).trans_lt hlt, hagree.mono ball_subset_closedBall⟩
  let S : ∀ n, State n :=
    Nat.rec (Classical.choice base) fun n s => Classical.choose (step n s)
  let c (n : ℕ) := (S n).val.1
  let r (n : ℕ) := (S n).val.2
  have hr (n : ℕ) : (n : ℝ) < r n := (S n).property.1
  refine glue c r (monotone_nat_of_le_succ fun n =>
    (Classical.choose_spec (step n (S n))).1.le) ?_ ?_
    (fun n => (Classical.choose_spec (step n (S n))).2)
  · intro y
    obtain ⟨n, hn⟩ := exists_nat_gt (dist y (0 : Plane))
    exact ⟨n, (hn.trans (hr n))⟩
  · intro x
    obtain ⟨n, hn⟩ := exists_nat_gt (dist (F x) (0 : Plane))
    exact ⟨n, (S n).property.2 ⟨F x, hn.le, F.symm_apply_apply x⟩⟩

end

end OMA.R_mo_375198_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
