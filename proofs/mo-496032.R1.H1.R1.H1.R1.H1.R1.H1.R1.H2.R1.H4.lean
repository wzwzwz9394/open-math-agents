import OMAReductions.R_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open scoped Manifold ContDiff Topology
open Set OMA.S_mo_496032 OMA.R_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

private theorem unit_normals_eq_or_neg (D : E2 →L[ℝ] E3) (hD : Function.Injective D)
    {v w : E3} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hvD : ∀ z, inner ℝ v (D z) = 0) (hwD : ∀ z, inner ℝ w (D z) = 0) :
    v = w ∨ v = -w := by
  let P := LinearMap.range D.toLinearMap
  have hP : Module.finrank ℝ P = 2 := by
    change Module.finrank ℝ (LinearMap.range D.toLinearMap) = 2
    rw [LinearMap.finrank_range_of_inj (f := D.toLinearMap) hD, finrank_euclideanSpace_fin]
  have hQ : Module.finrank ℝ Pᗮ = 1 := by
    have he := P.finrank_add_finrank_orthogonal
    rw [hP, finrank_euclideanSpace_fin] at he
    omega
  have hvQ : v ∈ Pᗮ := (P.mem_orthogonal' v).2 fun z hz => by
    obtain ⟨x, rfl⟩ := hz
    exact hvD x
  have hwQ : w ∈ Pᗮ := (P.mem_orthogonal' w).2 fun z hz => by
    obtain ⟨x, rfl⟩ := hz
    exact hwD x
  let vw : Pᗮ := ⟨v, hvQ⟩
  let ww : Pᗮ := ⟨w, hwQ⟩
  have hn : ww ≠ 0 := by
    intro he
    have hz : w = 0 := congrArg Subtype.val he
    simp [hz] at hw
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' ww hn).1 hQ vw
  have he : c • w = v := congrArg Subtype.val hc
  have habs : |c| = 1 := by
    simpa [norm_smul, hw, Real.norm_eq_abs] using congrArg norm he |>.trans hv
  rcases (abs_eq_abs.mp (habs.trans (abs_of_nonneg zero_le_one).symm)) with hc | hc
  · exact Or.inl (by simpa [hc] using he.symm)
  · exact Or.inr (by simpa [hc] using he.symm)

private theorem continuous_sign {S : Type} [TopologicalSpace S] [ConnectedSpace S]
    {v w : S → E3} (hv : Continuous v) (hw : Continuous w) (hn : ∀ x, ‖w x‖ = 1)
    (hp : ∀ x, v x = w x ∨ v x = -w x) :
    v = w ∨ v = fun x => -w x := by
  let P : Set S := {x | v x = w x}
  have hclosed : IsClosed P := isClosed_eq hv hw
  have hcomp : Pᶜ = {x | v x = -w x} := by
    ext x
    change (v x ≠ w x) ↔ (v x = -w x)
    refine ⟨fun h => (hp x).resolve_left h, fun h e => ?_⟩
    have hz : w x = 0 := by
      have he : w x = -w x := e.symm.trans h
      have hm : (2 : ℝ) • w x = 0 := by
        rw [two_smul]
        exact eq_neg_iff_add_eq_zero.mp he
      exact (smul_eq_zero.mp hm).resolve_left (by norm_num)
    have hxn := hn x
    simp [hz] at hxn
  have hclopen : IsClopen P := ⟨hclosed, isClosed_compl_iff.mp (by rw [hcomp]; exact isClosed_eq hv hw.neg)⟩
  rcases isClopen_iff.mp hclopen with h | h
  · right
    funext x
    have hx : x ∈ Pᶜ := by simp [h]
    rw [hcomp] at hx
    exact hx
  · left
    funext x
    have hx : x ∈ P := by simp [h]
    exact hx

private theorem reverse_normal {S : Type} [TopologicalSpace S] [ChartedSpace E2 S]
    {F : ℝ → S → E3} {ν : ℝ → S → E3}
    (hc : ContinuousOn (fun p : ℝ × S => ν p.1 p.2) (Icc 0 1 ×ˢ univ))
    (hn : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : S, ‖ν t x‖ = 1 ∧
      ∀ v : TangentSpace (𝓘(ℝ, E2)) x,
        inner ℝ (ν t x) (mfderiv (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) (F t) x v) = 0)
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x y : S, x ≠ y → F t x = F t y → ν t x ≠ ν t y) :
    ContinuousOn (fun p : ℝ × S => -ν p.1 p.2) (Icc 0 1 ×ˢ univ) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ x : S, ‖-ν t x‖ = 1 ∧
      ∀ v : TangentSpace (𝓘(ℝ, E2)) x,
        inner ℝ (-ν t x) (mfderiv (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) (F t) x v) = 0) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ x y : S, x ≠ y → F t x = F t y → -ν t x ≠ -ν t y) := by
  refine ⟨hc.neg, ?_, ?_⟩
  · intro t ht x
    refine ⟨by simpa only [norm_neg] using (hn t ht x).1, ?_⟩
    intro v
    let D : E2 →L[ℝ] E3 := mfderiv (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) (F t) x
    change E2 at v
    change inner ℝ (-ν t x) (D v) = 0
    have ho : inner ℝ (ν t x) (D v) = 0 := (hn t ht x).2 v
    rw [inner_neg_left, ho, neg_zero]
  · intro t ht x y hxy he h
    exact hs t ht x y hxy he (neg_injective h)

theorem OMA.solution : OMA.R_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
  intro S _ _ _ f g h hfg hgh
  obtain ⟨A, ⟨sa, ia, ν, cn, nn, dn⟩, rfl, hag⟩ := hfg
  obtain ⟨B, ⟨sb, ib, μ, cm, nm, dm⟩, hbg, rfl⟩ := hgh
  have ha1 : (1 : ℝ) ∈ Icc 0 1 := by simp
  have hb0 : (0 : ℝ) ∈ Icc 0 1 := by simp
  have hsame : B 0 = A 1 := hbg.trans hag.symm
  have nc : Continuous (ν 1) := cn.comp_continuous (continuous_const.prodMk continuous_id)
    (fun _ => ⟨ha1, mem_univ _⟩)
  have mc : Continuous (μ 0) := cm.comp_continuous (continuous_const.prodMk continuous_id)
    (fun _ => ⟨hb0, mem_univ _⟩)
  have hp (x : S) : ν 1 x = μ 0 x ∨ ν 1 x = -μ 0 x := by
    have hb := (nm 0 hb0 x).2
    rw [hsame] at hb
    exact unit_normals_eq_or_neg _ ((ia 1 ha1).2 x) (nn 1 ha1 x).1 (nm 0 hb0 x).1
      (nn 1 ha1 x).2 hb
  obtain ⟨μ, cm, nm, dm, hjoint⟩ : ∃ μ : ℝ → S → E3,
      ContinuousOn (fun p : ℝ × S => μ p.1 p.2) (Icc 0 1 ×ˢ univ) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x : S, ‖μ t x‖ = 1 ∧
        ∀ v : TangentSpace (𝓘(ℝ, E2)) x,
          inner ℝ (μ t x) (mfderiv (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) (B t) x v) = 0) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x y : S, x ≠ y → B t x = B t y → μ t x ≠ μ t y) ∧
      μ 0 = ν 1 := by
    rcases continuous_sign nc mc (fun x => (nm 0 hb0 x).1) hp with he | he
    · exact ⟨μ, cm, nm, dm, he.symm⟩
    · obtain ⟨cm', nm', dm'⟩ := reverse_normal (F := B) cm nm dm
      exact ⟨fun t x => -μ t x, cm', nm', dm', he.symm⟩
  let a (t : ℝ) := Real.smoothTransition (3 * t)
  let b (t : ℝ) := Real.smoothTransition (3 * t - 2)
  have ha (t : ℝ) : a t ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hb (t : ℝ) : b t ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have sa' : ContDiff ℝ (⊤ : ℕ∞) a :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
  have sb' : ContDiff ℝ (⊤ : ℕ∞) b :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have smoothTime (c : ℝ → ℝ) (sc : ContDiff ℝ (⊤ : ℕ∞) c) :
      ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, E2))) ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, E2))) ∞
        (fun p : ℝ × S => (c p.1, p.2)) :=
    (sc.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  have sA : SmoothFamily (fun t => A (a t)) :=
    (sa.comp_contMDiff (smoothTime a sa') fun p => ⟨ha p.1, mem_univ _⟩).contMDiffOn
  have sB : SmoothFamily (fun t => B (b t)) :=
    (sb.comp_contMDiff (smoothTime b sb') fun p => ⟨hb p.1, mem_univ _⟩).contMDiffOn
  have sg : ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, E2))) (𝓘(ℝ, E3)) ∞
      (fun p : ℝ × S => g p.2) := by
    rw [← hag]
    exact (ia 1 ha1).1.comp contMDiff_snd
  have glue_left (t : ℝ) (ht : t ≤ 2 / 3) : b t = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have glue_right (t : ℝ) (ht : 1 / 3 ≤ t) : a t = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  let L (t : ℝ) (x : S) := A (a t) x + B (b t) x - g x
  let N (t : ℝ) (x : S) := ν (a t) x + μ (b t) x - ν 1 x
  have left (t : ℝ) (ht : t ≤ 2 / 3) : L t = A (a t) ∧ N t = ν (a t) := by
    constructor <;> funext x <;> simp [L, N, glue_left t ht, hbg, hjoint]
  have right (t : ℝ) (ht : 1 / 3 ≤ t) : L t = B (b t) ∧ N t = μ (b t) := by
    constructor <;> funext x <;> simp [L, N, glue_right t ht, hag]
  have hN : ContinuousOn (fun p : ℝ × S => N p.1 p.2) (Icc 0 1 ×ˢ univ) :=
    ((cn.comp (smoothTime a sa').continuous.continuousOn (fun p _ => ⟨ha p.1, mem_univ _⟩)).add
      (cm.comp (smoothTime b sb').continuous.continuousOn (fun p _ => ⟨hb p.1, mem_univ _⟩))).sub
      (nc.comp continuous_snd).continuousOn
  refine ⟨L, ⟨(sA.add sB).sub sg.contMDiffOn, ?_, N, hN, ?_, ?_⟩, ?_, ?_⟩
  · intro t _
    by_cases ht : t ≤ 2 / 3
    · rw [(left t ht).1]
      exact ia _ (ha t)
    · rw [(right t (by linarith)).1]
      exact ib _ (hb t)
  · intro t _
    by_cases ht : t ≤ 2 / 3
    · rw [(left t ht).1, (left t ht).2]
      exact nn _ (ha t)
    · obtain ⟨he, hν⟩ := right t (by linarith)
      rw [he, hν]
      exact nm _ (hb t)
  · intro t _
    by_cases ht : t ≤ 2 / 3
    · rw [(left t ht).1, (left t ht).2]
      exact dn _ (ha t)
    · obtain ⟨he, hν⟩ := right t (by linarith)
      rw [he, hν]
      exact dm _ (hb t)
  · rw [(left 0 (by norm_num)).1]
    simp [a]
  · rw [(right 1 (by norm_num)).1]
    norm_num [b]
