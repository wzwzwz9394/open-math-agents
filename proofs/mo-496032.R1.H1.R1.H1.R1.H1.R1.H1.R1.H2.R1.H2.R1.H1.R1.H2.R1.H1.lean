import OMAReductions.R_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open scoped Manifold ContDiff Topology
open OMA.S_mo_496032 Set Filter CategoryTheory AlgebraicTopology

open Metric MeasureTheory OMA.R_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1

namespace OMA.P_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1

private def boundedSide (A : Set E3) : Set E3 :=
  {p | p ∉ A ∧ Bornology.IsBounded (connectedComponentIn Aᶜ p)}

private def exterior (A : Set E3) : Set E3 :=
  {p | p ∉ A ∧ ¬ Bornology.IsBounded (connectedComponentIn Aᶜ p)}

private theorem boundedSide_open {A : Set E3} (hA : IsClosed A) : IsOpen (boundedSide A) := by
  refine isOpen_iff_mem_nhds.mpr fun p hp => ?_
  refine mem_of_superset (hA.isOpen_compl.connectedComponentIn.mem_nhds
    (mem_connectedComponentIn hp.1)) ?_
  intro q hq
  exact ⟨connectedComponentIn_subset Aᶜ p hq, by
    rw [← connectedComponentIn_eq hq]
    exact hp.2⟩

private theorem large_preconnected (r : ℝ) (hr : 0 < r) :
    IsPreconnected {x : E3 | r ≤ ‖x‖} := by
  have hc : Continuous (fun z : E3 × ℝ => z.2 • z.1) :=
    continuous_snd.smul continuous_fst
  have hp := (isPreconnected_sphere (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num : 1 < Module.rank ℝ E3) (0 : E3) 1).prod
    (isPreconnected_Ici (a := r))
  have heq :
      (fun z : E3 × ℝ => z.2 • z.1) '' (sphere (0 : E3) 1 ×ˢ Ici r) =
        {x : E3 | r ≤ ‖x‖} := by
    ext x
    constructor
    · rintro ⟨⟨u, s⟩, ⟨hu, hs⟩, rfl⟩
      have hun : ‖u‖ = 1 := by simpa [mem_sphere, dist_zero_right] using hu
      change r ≤ ‖s • u‖
      simpa [norm_smul, Real.norm_eq_abs, abs_of_pos (hr.trans_le hs), hun] using hs
    · intro hx
      change r ≤ ‖x‖ at hx
      have hpos := hr.trans_le hx
      refine ⟨(‖x‖⁻¹ • x, ‖x‖), ⟨?_, hx⟩, ?_⟩
      · rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
      · change ‖x‖ • (‖x‖⁻¹ • x) = x
        rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  rw [← heq]
  exact hp.image _ hc.continuousOn

private theorem large_unbounded (r : ℝ) : ¬ Bornology.IsBounded {x : E3 | r ≤ ‖x‖} := by
  intro hb
  obtain ⟨B, hB⟩ := hb.exists_norm_le
  obtain ⟨v, hv⟩ := exists_ne (0 : E3)
  have hn := norm_pos_iff.mpr hv
  let s := (max (max B r) 0 + 1) / ‖v‖
  have hs : 0 < s := by dsimp [s]; positivity
  have he : ‖s • v‖ = max (max B r) 0 + 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs, div_mul_cancel₀ _ hn.ne']
  have hir : r ≤ ‖s • v‖ := by
    rw [he]
    linarith [le_max_right B r, le_max_left (max B r) 0]
  have hle := hB (s • v) hir
  rw [he] at hle
  linarith [le_max_left B r, le_max_left (max B r) 0]

private theorem exterior_eq_component {A : Set E3} (hA : Bornology.IsBounded A) :
    ∃ p ∈ Aᶜ, exterior A = connectedComponentIn Aᶜ p ∧ IsCompact (closure (boundedSide A)) := by
  obtain ⟨B, hB⟩ := hA.exists_norm_le
  let r := max B 0 + 1
  let L : Set E3 := {x | r ≤ ‖x‖}
  have hr : 0 < r := by dsimp [r]; positivity
  have hL : L ⊆ Aᶜ := by
    intro x hx hx'
    change r ≤ ‖x‖ at hx
    have h := hB x hx'
    dsimp [r] at hx
    linarith [le_max_left B 0]
  have hLu : ¬ Bornology.IsBounded L := large_unbounded r
  have hp : L.Nonempty := by
    by_contra h
    exact hLu (Set.not_nonempty_iff_eq_empty.mp h ▸ Bornology.isBounded_empty)
  obtain ⟨p, hp⟩ := hp
  have hLp : L ⊆ connectedComponentIn Aᶜ p :=
    (large_preconnected r hr).subset_connectedComponentIn hp hL
  have hpU : ¬ Bornology.IsBounded (connectedComponentIn Aᶜ p) :=
    fun h => hLu (h.subset hLp)
  have hu : boundedSide A ⊆ closedBall 0 r := by
    intro x hx
    rw [mem_closedBall, dist_zero_right]
    by_contra h
    have hxL : x ∈ L := le_of_lt (lt_of_not_ge h)
    have hs := (large_preconnected r hr).subset_connectedComponentIn hxL hL
    exact large_unbounded r (hx.2.subset hs)
  have hcompact := (isCompact_closedBall (0 : E3) r).of_isClosed_subset isClosed_closure
    (closure_minimal hu isClosed_closedBall)

  refine ⟨p, hL hp, ?_, hcompact⟩
  ext q
  constructor
  · intro hq
    have hmeet : (L ∩ connectedComponentIn Aᶜ q).Nonempty := by
      by_contra hn
      apply hq.2
      refine isBounded_iff_forall_norm_le.mpr ⟨r, fun x hx => ?_⟩
      exact le_of_lt (lt_of_not_ge (fun h => hn ⟨x, h, hx⟩))
    obtain ⟨x, hxL, hxq⟩ := hmeet
    rw [connectedComponentIn_eq (hLp hxL), ← connectedComponentIn_eq hxq]
    exact mem_connectedComponentIn hq.1
  · intro hq
    exact ⟨connectedComponentIn_subset Aᶜ p hq, by
      rw [← connectedComponentIn_eq hq]
      exact hpU⟩

private theorem boundedClosure_properties {A : Set E3} (hA : IsClosed A)
    (hb : Bornology.IsBounded A) (hd : Dense Aᶜ) :
    IsCompact (closure (boundedSide A)) ∧ IsConnected (closure (boundedSide A))ᶜ := by
  obtain ⟨p, hp, he, hcompact⟩ := exterior_eq_component hb
  refine ⟨hcompact, ?_⟩
  have ho : IsOpen (exterior A) := he ▸ hA.isOpen_compl.connectedComponentIn
  have hcon : IsConnected (exterior A) := he ▸ isConnected_connectedComponentIn_iff.mpr hp
  have hsub : exterior A ⊆ (closure (boundedSide A))ᶜ := by
    intro x hx
    have hU : boundedSide A ⊆ (exterior A)ᶜ := fun y hy hy' => hy'.2 hy.2
    exact fun hx' => closure_minimal hU ho.isClosed_compl hx' hx
  refine hcon.subset_closure hsub ?_
  refine (hd.open_subset_closure_inter isClosed_closure.isOpen_compl).trans (closure_mono ?_)
  rintro x ⟨hx, hAc⟩
  exact ⟨hAc, fun h => hx (subset_closure ⟨hAc, h⟩)⟩

private theorem dense_compl_range {S : Type} [TopologicalSpace S] [CompactSpace S]
    [ChartedSpace E2 S] [IsManifold (𝓘(ℝ, E2)) ∞ S]
    {f : S → E3} (hf : ContMDiff (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) ∞ f) :
    Dense (range f)ᶜ := by
  classical
  let c (x : S) := chartAt E2 x
  have hcover : (univ : Set S) ⊆ ⋃ x : S, (c x).source :=
    fun x _ => mem_iUnion.mpr ⟨x, mem_chart_source E2 x⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun x => (c x).source) (fun x => (c x).open_source) hcover
  have hdim (x : S) : dimH (f '' (c x).source) ≤ 2 := by
    let g : E2 → E3 := f ∘ (c x).symm
    have himage : f '' (c x).source = g '' (c x).target := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨c x z, (c x).map_source hz, by simp [g, (c x).left_inv hz]⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨(c x).symm z, (c x).map_target hz, rfl⟩
    rw [himage]
    have hle : dimH (g '' (c x).target) ≤ dimH (c x).target := by
      refine dimH_image_le_of_locally_lipschitzOn fun z hz => ?_
      have hc : ContMDiffOn (𝓘(ℝ, E2)) (𝓘(ℝ, E2)) ∞ (c x).symm (c x).target :=
        contMDiffOn_chart_symm
      have hz' := hc.contMDiffAt ((c x).open_target.mem_nhds hz)
      have hgz : ContDiffAt ℝ 1 g z :=
        ((hf.contMDiffAt.comp z hz').contDiffAt).of_le (by simp)
      obtain ⟨C, V, hV, hlip⟩ := hgz.exists_lipschitzOnWith
      exact ⟨C, V, mem_nhdsWithin_of_mem_nhds hV, hlip⟩
    calc
      dimH (g '' (c x).target) ≤ dimH (c x).target := hle
      _ ≤ dimH (univ : Set E2) := dimH_mono (subset_univ _)
      _ = 2 := by rw [Real.dimH_univ_eq_finrank, finrank_euclideanSpace_fin]; norm_num
  have hrange : range f ⊆ ⋃ x ∈ (t : Set S), f '' (c x).source := by
    rintro _ ⟨y, rfl⟩
    obtain ⟨x, hx⟩ := mem_iUnion.mp (ht (mem_univ y))
    obtain ⟨hxt, hy⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨x, mem_iUnion.mpr ⟨hxt, ⟨y, hy, rfl⟩⟩⟩
  have hall : dimH (range f) ≤ 2 := by
    refine (dimH_mono hrange).trans ?_
    rw [dimH_bUnion t.finite_toSet.countable]
    exact iSup₂_le fun x _ => hdim x
  refine dense_compl_of_dimH_lt_finrank (hall.trans_lt ?_)
  rw [finrank_euclideanSpace_fin]
  norm_num
private theorem compactified_exterior_connected {K : Set E3} (hK : IsCompact K)
    (hC : IsConnected Kᶜ) :
    IsConnected (((↑) : E3 → OnePoint E3) '' K)ᶜ := by
  let W := ((↑) : E3 → OnePoint E3) '' Kᶜ
  have hw : IsConnected W := hC.image _ OnePoint.continuous_coe.continuousOn
  have hinf : (OnePoint.infty : OnePoint E3) ∈ closure W := by
    refine mem_closure_iff.mpr fun V hV hinV => ?_
    by_contra h
    have hcompact := ((OnePoint.isOpen_iff_of_mem hinV).mp hV).2
    have hsub : Kᶜ ⊆ (((↑) : E3 → OnePoint E3) ⁻¹' V)ᶜ := by
      intro x hx hxV
      exact h ⟨(x : OnePoint E3), hxV, ⟨x, hx, rfl⟩⟩
    apply NormedSpace.unbounded_univ ℝ E3
    simpa only [union_compl_self] using hK.isBounded.union (hcompact.isBounded.subset hsub)
  rw [OnePoint.compl_image_coe]
  exact hw.subset_closure subset_union_left (union_subset subset_closure (singleton_subset_iff.mpr hinf))


end OMA.P_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro S _ _ _ _ f hf
  have hc := isCompact_range hf.continuous
  obtain ⟨hcompact, hconnected⟩ := OMA.P_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1.boundedClosure_properties
    hc.isClosed hc.isBounded (OMA.P_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1.dense_compl_range hf)
  exact ⟨OMA.P_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1.boundedSide_open hc.isClosed, hcompact,
    OMA.P_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1.compactified_exterior_connected hcompact hconnected⟩
