import OMAReductions.R_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2

open MeasureTheory ProbabilityTheory
open scoped ENNReal

private abbrev Walk (C : Type) := C × (ℕ → C)

private def translate {C : Type} [Mul C] (p : C) (w : Walk C) : Walk C :=
  (p * w.1, w.2)

private def advance {C : Type} [Mul C] (w : Walk C) : Walk C :=
  (w.1 * w.2 0, fun n => w.2 (n + 1))

private def position {C : Type} [Mul C] (w : Walk C) (n : ℕ) : C :=
  Nat.rec w.1 (fun i x => x * w.2 i) n

private noncomputable def walkLaw {C : Type} [MeasurableSpace C]
    (μ : ProbabilityMeasure C) : Measure (Walk C) :=
  (μ : Measure C).prod (Measure.infinitePi fun _ : ℕ => (μ : Measure C))

private instance {C : Type} [MeasurableSpace C] (μ : ProbabilityMeasure C) :
    IsProbabilityMeasure (walkLaw μ) := by
  unfold walkLaw
  infer_instance

private def Bounded {X : Type} (f : X → ℝ) : Prop :=
  ∃ K : ℝ, ∀ x, |f x| ≤ K

private def Harmonic {C : Type} [Mul C] [MeasurableSpace C] (μ : ProbabilityMeasure C)
    (u : C → ℝ) : Prop :=
  ∀ p, (∫ z, u (p * z) ∂(μ : Measure C)) = u p

private noncomputable def walkMoment {C : Type} [Mul C] [MeasurableSpace C]
    (μ : ProbabilityMeasure C) (f : Walk C → ℝ) (p : C) : ℝ :=
  ∫ w, f (translate p w) ∂walkLaw μ

private structure WalkLaws {C : Type} [Group C] [MeasurableSpace C]
    (μ : ProbabilityMeasure C) : Prop where
  translateQMP : ∀ p : C, Measure.QuasiMeasurePreserving (translate p) (walkLaw μ) (walkLaw μ)
  advanceQMP : Measure.QuasiMeasurePreserving advance (walkLaw μ) (walkLaw μ)
  advanceMap : (walkLaw μ).map advance =
    ((μ : Measure C).prod (walkLaw μ)).map (fun pw : C × Walk C => translate pw.1 pw.2)

private theorem splitIncrements {C : Type} [MeasurableSpace C] (μ : ProbabilityMeasure C) :
    (Measure.infinitePi fun _ : ℕ => (μ : Measure C)).map
      (fun w : ℕ → C => (w 0, fun n => w (n + 1))) = walkLaw μ := by
  let P := Measure.infinitePi fun _ : ℕ => (μ : Measure C)
  let eval (n : ℕ) (w : ℕ → C) := w n
  let tail (w : ℕ → C) (n : ℕ) := w (n + 1)
  let M (n : ℕ) := MeasurableSpace.comap (eval n) (inferInstance : MeasurableSpace C)
  have hInd : iIndep M P :=
    (iIndepFun_infinitePi (P := fun _ : ℕ => (μ : Measure C))
      (X := fun _ x => x) (fun _ => measurable_id)).iIndep
  have hLe (n : ℕ) : M n ≤ (inferInstance : MeasurableSpace (ℕ → C)) :=
    (measurable_pi_apply n).comap_le
  have hDisjoint : Disjoint ({0} : Set ℕ) (Set.range Nat.succ) := by simp
  have hind := indep_iSup_of_disjoint hLe hInd hDisjoint
  have htail : MeasurableSpace.comap tail inferInstance = ⨆ n ∈ Set.range Nat.succ, M n := by
    rw [MeasurableSpace.comap_process_pi]
    refine le_antisymm (iSup_le fun n => ?_) (iSup_le fun i => iSup_le fun hi => ?_)
    · exact le_iSup_of_le (n + 1) (le_iSup_of_le ⟨n, rfl⟩ le_rfl)
    · obtain ⟨n, rfl⟩ := hi
      exact le_iSup (fun j => M (j + 1)) n
  have hIndFun : IndepFun (eval 0) tail P := by
    apply (IndepFun_iff_Indep _ _ _).mpr
    rw [htail]
    simpa only [Set.mem_singleton_iff, iSup_iSup_eq_left, M] using hind
  change P.map (fun w => (eval 0 w, tail w)) = walkLaw μ
  rw [hIndFun.map_prod_eq_prod_map_map (measurable_pi_apply 0).aemeasurable
    (measurable_pi_lambda _ fun n => measurable_pi_apply (n + 1)).aemeasurable]
  have h0 : P.map (eval 0) = (μ : Measure C) := Measure.infinitePi_map_eval _ _
  have htailMap : P.map tail = P := Measure.map_infinitePi_infinitePi_of_inj Nat.succ_injective
  rw [h0, htailMap]
  rfl

open Filter Topology
open scoped BoundedContinuousFunction

private def coordinate {C : Type} (n : ℕ) (w : Walk C) : C :=
  match n with
  | 0 => w.1
  | n + 1 => w.2 n

private theorem measurable_coordinate {C : Type} [MeasurableSpace C] (n : ℕ) :
    Measurable (coordinate (C := C) n) := by
  cases n with
  | zero => exact measurable_fst
  | succ n => exact (measurable_pi_apply n).comp measurable_snd

private theorem coordinate_law {C : Type} [MeasurableSpace C] (μ : ProbabilityMeasure C) :
    (walkLaw μ).map (fun w n => coordinate n w) =
      Measure.infinitePi (fun _ : ℕ => (μ : Measure C)) := by
  have hs : Measurable (fun w : ℕ → C => (w 0, fun n => w (n + 1))) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_lambda _ fun n => measurable_pi_apply (n + 1))
  rw [← splitIncrements μ, Measure.map_map (measurable_pi_lambda _ measurable_coordinate) hs]
  have hc : (fun w n => coordinate (C := C) n w) ∘
      (fun w : ℕ → C => (w 0, fun n => w (n + 1))) = id := by
    funext w n
    cases n <;> rfl
  rw [hc, Measure.map_id]

private theorem iid_coordinate {C : Type} [MeasurableSpace C] (μ : ProbabilityMeasure C) :
    iIndepFun (coordinate (C := C)) (walkLaw μ) := by
  apply (iIndepFun_iff_map_fun_eq_infinitePi_map measurable_coordinate).mpr
  rw [coordinate_law]
  congr 1
  funext n
  rw [← Measure.infinitePi_map_eval (fun _ : ℕ => (μ : Measure C)) n,
    ← coordinate_law μ, Measure.map_map (measurable_pi_apply n)
      (measurable_pi_lambda _ measurable_coordinate)]
  rfl

private def history {C : Type} (n : ℕ) (w : Walk C) (i : Set.Iic n) : C :=
  coordinate i w

private def future {C : Type} (n : ℕ) (w : Walk C) (k : ℕ) : C :=
  w.2 (n + k)

private theorem measurable_history {C : Type} [MeasurableSpace C] (n : ℕ) :
    Measurable (history (C := C) n) :=
  measurable_pi_lambda _ fun i => measurable_coordinate i

private theorem measurable_future {C : Type} [MeasurableSpace C] (n : ℕ) :
    Measurable (future (C := C) n) :=
  measurable_pi_lambda _ fun i => (measurable_pi_apply (n + i)).comp measurable_snd

private theorem history_future_indep {C : Type} [MeasurableSpace C]
    (μ : ProbabilityMeasure C) (n : ℕ) :
    IndepFun (history (C := C) n) (future n) (walkLaw μ) := by
  let M (i : ℕ) := MeasurableSpace.comap (coordinate (C := C) i) inferInstance
  have hDisjoint : Disjoint (Set.Iic n) (Set.range fun k : ℕ => n + k + 1) := by
    rw [Set.disjoint_left]
    rintro i hi ⟨k, rfl⟩
    simp only [Set.mem_Iic] at hi
    omega
  have hi := indep_iSup_of_disjoint (m := M)
    (fun i => (measurable_coordinate i).comap_le) (iid_coordinate μ).iIndep hDisjoint
  apply (IndepFun_iff_Indep _ _ _).mpr
  change Indep (MeasurableSpace.comap (fun w (i : Set.Iic n) => coordinate (C := C) i w) _)
    (MeasurableSpace.comap (fun w (k : ℕ) => coordinate (C := C) (n + k + 1) w) _)
    (walkLaw μ)
  rw [MeasurableSpace.comap_process_pi, MeasurableSpace.comap_process_pi]
  change Indep (⨆ i : Set.Iic n, M i) (⨆ k : ℕ, M (n + k + 1)) (walkLaw μ)
  have hL : (⨆ i : Set.Iic n, M i) = ⨆ k ∈ Set.Iic n, M k := by
    refine le_antisymm (iSup_le fun i => ?_) (iSup_le fun i => iSup_le fun hi' => ?_)
    · exact le_iSup_of_le i (le_iSup_of_le i.property le_rfl)
    · exact le_iSup (fun j : Set.Iic n => M j) ⟨i, hi'⟩
  have hR : (⨆ k : ℕ, M (n + k + 1)) = ⨆ k ∈ Set.range (fun k : ℕ => n + k + 1), M k := by
    refine le_antisymm (iSup_le fun k => ?_) (iSup_le fun i => iSup_le fun hi' => ?_)
    · exact le_iSup_of_le (n + k + 1) (le_iSup_of_le ⟨k, rfl⟩ le_rfl)
    · obtain ⟨k, rfl⟩ := hi'
      exact le_iSup (fun k => M (n + k + 1)) k
  rwa [hL, hR]

private theorem future_law {C : Type} [MeasurableSpace C] (μ : ProbabilityMeasure C) (n : ℕ) :
    (walkLaw μ).map (future n) = Measure.infinitePi (fun _ : ℕ => (μ : Measure C)) := by
  let indices (k : ℕ) := n + k + 1
  have hI : Function.Injective indices := by
    intro a b h
    dsimp [indices] at h
    omega
  have hc : future (C := C) n =
      (fun w : ℕ → C => fun k => w (indices k)) ∘ (fun w k => coordinate k w) := rfl
  rw [hc, ← Measure.map_map
    (measurable_pi_lambda _ fun k => measurable_pi_apply (indices k))
    (measurable_pi_lambda _ measurable_coordinate), coordinate_law,
    Measure.map_infinitePi_infinitePi_of_inj hI]

private def endpoint {C : Type} [Mul C] : (n : ℕ) → (Set.Iic n → C) → C
  | 0, h => h ⟨0, by simp⟩
  | n + 1, h => endpoint n (fun i => h ⟨i, Set.mem_Iic.mpr ((Set.mem_Iic.mp i.2).trans (Nat.le_succ n))⟩) *
      h ⟨n + 1, by simp⟩

private theorem endpoint_history {C : Type} [Mul C] (w : Walk C) (n : ℕ) :
    endpoint n (history n w) = position w n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change endpoint n (history n w) * w.2 n = position w n * w.2 n
    rw [ih]

private theorem measurable_endpoint {C : Type} [Mul C] [MeasurableSpace C]
    [MeasurableMul₂ C] (n : ℕ) : Measurable (endpoint (C := C) n) := by
  induction n with
  | zero => exact measurable_pi_apply (⟨0, by simp⟩ : Set.Iic (0 : ℕ))
  | succ n ih =>
    let take (h : Set.Iic (n + 1) → C) (i : Set.Iic n) := h
      ⟨i, Set.mem_Iic.mpr ((Set.mem_Iic.mp i.2).trans (Nat.le_succ n))⟩
    have ht : Measurable take :=
      measurable_pi_lambda _ (fun i => measurable_pi_apply _)
    exact (ih.comp ht).mul (measurable_pi_apply (⟨n + 1, by simp⟩ : Set.Iic (n + 1)))

private theorem bounded_integrable {X : Type} [MeasurableSpace X] {η : Measure X}
    [IsFiniteMeasure η] {f : X → ℝ} (hf : Measurable f) (K : ℝ)
    (hK : ∀ x, |f x| ≤ K) : Integrable f η :=
  (integrable_const K).mono' hf.aestronglyMeasurable <|
    Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hK x

private theorem condExp_indep_integral {Ω A D : Type} [MeasurableSpace Ω]
    [MeasurableSpace A] [MeasurableSpace D] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → A) (Y : Ω → D) (hX : Measurable X) (hY : Measurable Y)
    (hI : IndepFun X Y P) (f : A × D → ℝ) (hf : Measurable f) (K : ℝ)
    (hb : ∀ v, |f v| ≤ K) :
    (fun w => ∫ y, f (X w, y) ∂P.map Y) =ᵐ[P]
      P[fun w => f (X w, Y w) | MeasurableSpace.comap X inferInstance] := by
  let q : A → ℝ := fun x => ∫ y, f (x, y) ∂P.map Y
  let : IsProbabilityMeasure (P.map X) := Measure.isProbabilityMeasure_map hX.aemeasurable
  let : IsProbabilityMeasure (P.map Y) := Measure.isProbabilityMeasure_map hY.aemeasurable
  have hq : Measurable q := hf.stronglyMeasurable.integral_prod_right'.measurable
  have hqB (x : A) : |q x| ≤ K := by
    rw [← Real.norm_eq_abs]
    simpa [q] using norm_integral_le_of_norm_le_const (μ := P.map Y) (f := fun y => f (x, y))
      (Filter.Eventually.of_forall fun y => by simpa [Real.norm_eq_abs] using hb (x, y))
  have hfI : Integrable (fun w => f (X w, Y w)) P :=
    bounded_integrable (hf.comp (hX.prodMk hY)) K (fun w => hb (X w, Y w))
  have hRestrict (s : Set A) :
      Integrable f ((P.map X).restrict s |>.prod (P.map Y)) :=
    bounded_integrable hf K hb
  have hMap := hI.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable
  refine ae_eq_condExp_of_forall_setIntegral_eq hX.comap_le hfI
    (fun _ _ _ => (bounded_integrable (hq.comp hX) K (fun w => hqB (X w))).integrableOn) ?_ ?_
  · rintro _ ⟨s, hs, rfl⟩ _
    change (∫ w in X ⁻¹' s, q (X w) ∂P) = _
    rw [← setIntegral_map hs hq.aestronglyMeasurable hX.aemeasurable]
    change (∫ x in s, ∫ y, f (x, y) ∂P.map Y ∂P.map X) = _
    rw [← integral_prod _ (hRestrict s), Measure.restrict_prod_eq_prod_univ,
      ← hMap, setIntegral_map (hs.prod MeasurableSet.univ)
        hf.aestronglyMeasurable (hX.prodMk hY).aemeasurable]
    simp [Set.mk_preimage_prod]
  · exact (hq.comp (Measurable.of_comap_le le_rfl)).aestronglyMeasurable


private def walkFiltration {C : Type} [MeasurableSpace C] :
    Filtration ℕ (inferInstance : MeasurableSpace (Walk C)) where
  seq n := MeasurableSpace.comap (history (C := C) n) inferInstance
  mono' i j hij := by
    change MeasurableSpace.comap (fun w (k : Set.Iic i) => coordinate (C := C) k w) _ ≤
      MeasurableSpace.comap (fun w (k : Set.Iic j) => coordinate (C := C) k w) _
    rw [MeasurableSpace.comap_process_pi, MeasurableSpace.comap_process_pi]
    exact iSup_le fun k => le_iSup_of_le
      (⟨k, Set.mem_Iic.mpr ((Set.mem_Iic.mp k.property).trans hij)⟩ : Set.Iic j) le_rfl
  le' n := (measurable_history n).comap_le

private theorem measurable_history_filtration {C : Type} [MeasurableSpace C] (n : ℕ) :
    @Measurable (Walk C) (Set.Iic n → C) (walkFiltration n) _ (history n) :=
  Measurable.of_comap_le le_rfl

private theorem walkFiltration_sup {C : Type} [MeasurableSpace C] :
    (⨆ n, (walkFiltration (C := C)) n) = (inferInstance : MeasurableSpace (Walk C)) := by
  refine le_antisymm (iSup_le fun n => walkFiltration.le n) ?_
  have hCoord (i : ℕ) : @Measurable (Walk C) C (⨆ n, walkFiltration (C := C) n) _
      (coordinate i) :=
    ((measurable_pi_apply (⟨i, by simp⟩ : Set.Iic i)).comp (measurable_history_filtration i)).mono
      (le_iSup (fun n => walkFiltration (C := C) n) i) le_rfl
  have hId : @Measurable (Walk C) (Walk C) (⨆ n, walkFiltration (C := C) n) _ id := by
    let : MeasurableSpace (Walk C) := ⨆ n, walkFiltration (C := C) n
    have hHead : Measurable (coordinate (C := C) 0) := hCoord 0
    have hTail : Measurable (fun w : Walk C => fun i : ℕ => coordinate (i + 1) w) :=
      measurable_pi_lambda _ fun i => hCoord (i + 1)
    exact hHead.prodMk hTail
  have hLe : MeasurableSpace.comap (id : Walk C → Walk C)
      (inferInstance : MeasurableSpace (Walk C)) ≤ ⨆ n, walkFiltration (C := C) n :=
    measurable_iff_comap_le.mp hId
  simpa only [MeasurableSpace.comap_id] using hLe

private theorem advance_iterate {C : Type} [Mul C] (n : ℕ) (w : Walk C) :
    advance^[n] w = (position w n, future n w) := by
  induction n with
  | zero =>
    apply Prod.ext
    · rfl
    · funext i
      simp [future, Function.iterate_zero]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    apply Prod.ext
    · rfl
    · funext i
      change w.2 (n + (i + 1)) = w.2 (n + 1 + i)
      exact congrArg w.2 (show n + (i + 1) = n + 1 + i by omega)

private theorem position_advance {C : Type} [Mul C] (n : ℕ) (w : Walk C) :
    position (advance w) n = position w (n + 1) := by
  simpa only [advance_iterate] using congrArg Prod.fst
    (Function.iterate_succ_apply advance n w).symm

private theorem fixed_iterate {C : Type} [Group C] [MeasurableSpace C]
    (μ : ProbabilityMeasure C) (hL : WalkLaws μ) {f : Walk C → ℝ}
    (hFix : (fun w => f (advance w)) =ᵐ[walkLaw μ] f) (n : ℕ) :
    (fun w => f (advance^[n] w)) =ᵐ[walkLaw μ] f := by
  induction n with
  | zero => exact Filter.EventuallyEq.rfl
  | succ n ih =>
    filter_upwards [(hL.advanceQMP.iterate n).ae_eq_comp hFix, ih] with w h1 h2
    simpa only [Function.iterate_succ_apply', Function.comp_apply] using h1.trans h2

private theorem moment_condExp {C : Type} [Group C] [MeasurableSpace C]
    [MeasurableMul₂ C] (μ : ProbabilityMeasure C) (hL : WalkLaws μ)
    {f : Walk C → ℝ} (hf : Measurable f) {K : ℝ} (hK : ∀ w, |f w| ≤ K)
    (hFix : (fun w => f (advance w)) =ᵐ[walkLaw μ] f) (n : ℕ) :
    (fun w => walkMoment μ f (position w n)) =ᵐ[walkLaw μ] (walkLaw μ)[f | walkFiltration n] := by
  let F := fun v : (Set.Iic n → C) × (ℕ → C) =>
    f (endpoint n v.1 * v.2 0, fun k => v.2 (k + 1))
  let split := fun w : ℕ → C => (w 0, fun i => w (i + 1))
  have hSplit : Measurable split := (measurable_pi_apply 0).prodMk
    (measurable_pi_lambda _ fun i => measurable_pi_apply (i + 1))
  have hEval : Measurable (fun v : (Set.Iic n → C) × (ℕ → C) =>
      translate (endpoint n v.1) (split v.2)) :=
    ((measurable_endpoint n |>.comp measurable_fst).mul
      ((measurable_pi_apply 0).comp measurable_snd)).prodMk
        (measurable_pi_lambda _ fun k => (measurable_pi_apply (k + 1)).comp measurable_snd)
  have hF : Measurable F := hf.comp hEval
  have hCond := condExp_indep_integral (walkLaw μ) (history n) (future n)
    (measurable_history n) (measurable_future n) (history_future_indep μ n)
    F hF K (fun v => hK _)
  have hEq : (fun w => F (history n w, future n w)) =ᵐ[walkLaw μ] f := by
    filter_upwards [fixed_iterate μ hL hFix (n + 1)] with w hw
    rw [Function.iterate_succ_apply', advance_iterate] at hw
    simpa only [F, endpoint_history, advance, future] using hw
  change (fun w => walkMoment μ f (position w n)) =ᵐ[walkLaw μ]
    (walkLaw μ)[f | MeasurableSpace.comap (history n) inferInstance]
  refine (Filter.EventuallyEq.of_eq (funext fun w => ?_)).trans
    (hCond.trans (condExp_congr_ae hEq))
  change walkMoment μ f (position w n) = ∫ y, F (history n w, y) ∂(walkLaw μ).map (future n)
  rw [future_law, walkMoment, ← splitIncrements μ]
  have hMeas : Measurable fun v => f (translate (position w n) v) :=
    hf.comp (hL.translateQMP _).measurable
  rw [integral_map hSplit.aemeasurable hMeas.aestronglyMeasurable]
  simp only [F, endpoint_history, translate, split]

private theorem observe_limit {C : Type} [Group C] [MeasurableSpace C]
    [MeasurableMul₂ C] (μ : ProbabilityMeasure C) (hL : WalkLaws μ)
    {f : Walk C → ℝ} (hf : Measurable f) (hb : Bounded f)
    (hFix : (fun w => f (advance w)) =ᵐ[walkLaw μ] f) :
    ∀ᵐ w ∂walkLaw μ,
      Tendsto (fun n => walkMoment μ f (position w n)) atTop (𝓝 (f w)) := by
  obtain ⟨K, hK⟩ := hb
  have hInt : Integrable f (walkLaw μ) := bounded_integrable hf K hK
  have hMeas : StronglyMeasurable[⨆ n, walkFiltration n] f := by
    rw [walkFiltration_sup]
    exact hf.stronglyMeasurable
  filter_upwards [hInt.tendsto_ae_condExp hMeas,
    ae_all_iff.mpr (fun n => moment_condExp μ hL hf hK hFix n)] with w hw heq
  exact (funext heq).symm ▸ hw

private theorem harmonic_martingale {C : Type} [Group C] [MeasurableSpace C]
    [MeasurableMul₂ C] (μ : ProbabilityMeasure C) {v : C → ℝ}
    (hv : Measurable v) {K : ℝ} (hK : ∀ p, |v p| ≤ K) (hH : Harmonic μ v) :
    Martingale (fun n w => v (position w n)) walkFiltration (walkLaw μ) := by
  have hAdapt (n : ℕ) : StronglyMeasurable[walkFiltration n]
      (fun w => v (position w n)) := by
    have h := (hv.comp (measurable_endpoint n)).comp (measurable_history_filtration n)
    simpa only [Function.comp_def, endpoint_history] using h.stronglyMeasurable
  refine martingale_nat hAdapt (fun n => bounded_integrable ((hAdapt n).measurable.mono
    (walkFiltration.le n) le_rfl) K (fun w => hK _)) (fun n => ?_)
  let F := fun a : (Set.Iic n → C) × (ℕ → C) => v (endpoint n a.1 * a.2 0)
  have hF : Measurable F :=
    hv.comp (((measurable_endpoint n).comp measurable_fst).mul
      ((measurable_pi_apply 0).comp measurable_snd))
  have hCond := condExp_indep_integral (walkLaw μ) (history n) (future n)
    (measurable_history n) (measurable_future n) (history_future_indep μ n)
    F hF K (fun a => hK _)
  have hEq (w : Walk C) : F (history n w, future n w) = v (position w (n + 1)) := by
    simp [F, endpoint_history, future, position]
  change (fun w => v (position w n)) =ᵐ[walkLaw μ]
    (walkLaw μ)[fun w => v (position w (n + 1)) | MeasurableSpace.comap (history n) inferInstance]
  simp_rw [hEq] at hCond
  refine (Filter.EventuallyEq.of_eq (funext fun w => ?_)).trans hCond
  change v (position w n) = ∫ y, F (history n w, y) ∂(walkLaw μ).map (future n)
  rw [future_law]
  simp only [F, endpoint_history]
  have hV : Measurable (fun z => v (position w n * z)) :=
    hv.comp (measurable_const_mul _)
  have hm : Measurable (fun y : ℕ → C => y 0) := measurable_pi_apply 0
  rw [← integral_map hm.aemeasurable hV.aestronglyMeasurable,
    Measure.infinitePi_map_eval]
  exact (hH (position w n)).symm


private theorem position_translate {C : Type} [Semigroup C] (p : C) (w : Walk C) (n : ℕ) :
    position (translate p w) n = p * position w n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change position (translate p w) n * w.2 n = p * (position w n * w.2 n)
    rw [ih, mul_assoc]

private theorem harmonic_path_limit {C : Type} [Group C] [MeasurableSpace C]
    [MeasurableMul₂ C] (μ : ProbabilityMeasure C) (hL : WalkLaws μ)
    (u : C → ℝ) (hu : Measurable u) (K : ℝ) (hK0 : 0 ≤ K) (hK : ∀ x, |u x| ≤ K)
    (hH : Harmonic μ u) :
    ∃ f : Walk C → ℝ, Measurable f ∧ Bounded f ∧
      (fun w => f (advance w)) =ᵐ[walkLaw μ] f ∧ ∀ p, walkMoment μ f p = u p := by
  let P := walkLaw μ
  let U (n : ℕ) (w : Walk C) := u (position w n)
  have hM : Martingale U walkFiltration P := harmonic_martingale μ hu hK hH
  let g := walkFiltration.limitProcess U P
  have hg : Measurable g := Filtration.stronglyMeasurable_limit_process'.measurable
  have hLp (n : ℕ) : eLpNorm (U n) 1 P ≤ ENNReal.ofReal K := by
    simpa [P] using eLpNorm_le_of_ae_bound (p := 1) (μ := P) (f := U n)
      (Filter.Eventually.of_forall fun w => by simpa [Real.norm_eq_abs, U] using hK (position w n))
  have hConv : ∀ᵐ w ∂P, Tendsto (fun n => U n w) atTop (𝓝 (g w)) :=
    hM.submartingale.ae_tendsto_limitProcess hLp
  let f (w : Walk C) := max (-K) (min K (g w))
  have hf : Measurable f := measurable_const.max (measurable_const.min hg)
  have hfBound (w : Walk C) : |f w| ≤ K := by
    apply abs_le.mpr
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hfConv : ∀ᵐ w ∂P, Tendsto (fun n => U n w) atTop (𝓝 (f w)) := by
    filter_upwards [hConv] with w hw
    have hb : |g w| ≤ K := le_of_tendsto hw.abs (Filter.Eventually.of_forall fun n => hK _)
    obtain ⟨hlo, hhi⟩ := abs_le.mp hb
    simpa only [f, min_eq_right hhi, max_eq_right hlo] using hw
  have hFix : (fun w => f (advance w)) =ᵐ[P] f := by
    filter_upwards [hL.advanceQMP.ae hfConv, hfConv] with w hAdv hw
    have ht : Tendsto (fun n => U (n + 1) w) atTop (𝓝 (f w)) :=
      hw.comp (tendsto_add_atTop_nat 1)
    have hs : Tendsto (fun n => U (n + 1) w) atTop (𝓝 (f (advance w))) := by
      simpa only [U, position_advance] using hAdv
    exact tendsto_nhds_unique hs ht
  refine ⟨f, hf, ⟨K, hfBound⟩, hFix, fun p => ?_⟩
  have hp : Measurable (fun x => u (p * x)) := hu.comp (measurable_const_mul p)
  have hHp : Harmonic μ (fun x => u (p * x)) := by
    intro x
    simpa only [mul_assoc] using hH (p * x)
  have hMp : Martingale (fun n w => u (p * position w n)) walkFiltration P :=
    harmonic_martingale μ hp (fun x => hK (p * x)) hHp
  have hAve (n : ℕ) : (∫ w, u (p * position w n) ∂P) = u p := by
    calc
      (∫ w, u (p * position w n) ∂P) =
          ∫ w, P[(fun w => u (p * position w n)) | walkFiltration 0] w ∂P :=
        (integral_condExp (walkFiltration.le 0)).symm
      _ = ∫ w, u (p * w.1) ∂P :=
        integral_congr_ae (hMp.condExp_ae_eq (Nat.zero_le n))
      _ = ∫ x, u (p * x) ∂(μ : Measure C) := by
        rw [← integral_map measurable_fst.aemeasurable hp.aestronglyMeasurable]
        change (∫ x, u (p * x) ∂((μ : Measure C).prod
          (Measure.infinitePi fun _ : ℕ => (μ : Measure C))).map Prod.fst) = _
        rw [Measure.map_fst_prod, measure_univ, one_smul]
      _ = u p := hH p
  have hTrans : ∀ᵐ w ∂P,
      Tendsto (fun n => u (p * position w n)) atTop (𝓝 (f (translate p w))) := by
    filter_upwards [(hL.translateQMP p).ae hfConv] with w hw
    simpa only [U, position_translate] using hw
  have hDCT := tendsto_integral_of_dominated_convergence (μ := P) (fun _ => K)
    (fun n => ((hMp.stronglyAdapted n).mono (walkFiltration.le n)).aestronglyMeasurable)
    (integrable_const K)
    (fun n => Filter.Eventually.of_forall fun w => by
      simpa [Real.norm_eq_abs] using hK (p * position w n)) hTrans
  exact tendsto_nhds_unique (by simpa only [hAve] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => u p) atTop (𝓝 (u p)))) hDCT |>.symm

end OMA.P_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2

open OMA.P_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2

theorem OMA.solution : OMA.R_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro C gC tC tgC lcC scC t2C msC bC μ m hm hPair hL
  obtain ⟨hLeft, hAdvance, hMap⟩ := hL
  have hLaw : WalkLaws μ := ⟨hLeft, hAdvance, hMap⟩
  constructor
  · intro f hf hb hFix
    with_unfolding_all exact observe_limit μ hLaw hf hb hFix
  · intro u hu
    exact harmonic_path_limit μ hLaw u u.continuous.measurable ‖u‖
      (norm_nonneg u) u.norm_coe_le_norm hu
