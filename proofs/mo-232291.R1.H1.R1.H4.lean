import OMAReductions.R_mo_232291_R1_H1_R1
import Mathlib

/-!
# mo-232291.R1.H1.R1.H4 — Countable norming reflexivity criterion

Adapted from Yongxi Lin, Yuhao Lei, and Jiayuan Sheng's Lean 4 formalization
`CoolRmal/norm-attainment` (Palomar Archive snapshot `e6dc4905242d`, December 2026):
https://github.com/PalomarArchive/CoolRmal--norm-attainment--e6dc4905242d

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Modifications from upstream (Lean 4.37.0-rc2 -> 4.33.1, module flattening):
- Stripped Lean 4.37 module keywords; added 4 `dite_eq_`/`ite_eq_` compat lemmas.
- Applied Mathlib 4.33.1 API renamings (`continuous_subtype_val`, `WeakBilin.eval_continuous`, `ContinuousMap.one_apply`).
- Added standalone wrapper proving `H4`.
-/

private theorem dite_eq_left {α : Sort*} {c : Prop} [h : Decidable c] {t : c → α} {e : ¬c → α} (hc : c) :
    dite c t e = t hc := dif_pos hc
private theorem dite_eq_right {α : Sort*} {c : Prop} [h : Decidable c] {t : c → α} {e : ¬c → α} (hc : ¬c) :
    dite c t e = e hc := dif_neg hc
private theorem ite_eq_left {α : Sort*} {c : Prop} [h : Decidable c] {t e : α} (hc : c) :
    ite c t e = t := if_pos hc
private theorem ite_eq_right {α : Sort*} {c : Prop} [h : Decidable c] {t e : α} (hc : ¬c) :
    ite c t e = e := if_neg hc
section
noncomputable section
open Filter Topology
namespace NormAttainment
variable (𝕜 : Type*) [RCLike 𝕜]
def IsReflexive (E : Type*) [NormedAddCommGroup E] [NormedSpace 𝕜 E] : Prop :=
  Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 E)
def WeakTendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] (u : ℕ → E) (x : E) :
    Prop :=
  ∀ f : StrongDual 𝕜 E, Tendsto (fun n => f (u n)) atTop (𝓝 (f x))
variable {𝕜}
def WeakStarTendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (u : ℕ → StrongDual 𝕜 E) (f : StrongDual 𝕜 E) : Prop :=
  ∀ x : E, Tendsto (fun n => u n x) atTop (𝓝 (f x))
def ev {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] (x : X) (f : StrongDual 𝕜 X) :
    StrongDual 𝕜 (X →L[𝕜] X) :=
  f.comp (ContinuousLinearMap.apply 𝕜 X x)
variable (𝕜)
def projTensor (X : Type*) [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
    Submodule 𝕜 (StrongDual 𝕜 (X →L[𝕜] X)) :=
  (Submodule.span 𝕜 (Set.range fun p : X × StrongDual 𝕜 X => ev p.1 p.2)).topologicalClosure
def HasScalarTrace (X : Type*) [NormedAddCommGroup X] [NormedSpace 𝕜 X] : Prop :=
  ∃ z ∈ projTensor 𝕜 X, z (ContinuousLinearMap.id 𝕜 X) = 1 ∧
    ∀ K : X →L[𝕜] X, IsCompactOperator K → z K = 0
def IsScalarPlusCompact (X : Type*) [NormedAddCommGroup X] [NormedSpace 𝕜 X] : Prop :=
  ∀ T : X →L[𝕜] X, ∃ (c : 𝕜) (K : X →L[𝕜] X),
    IsCompactOperator K ∧ T = c • ContinuousLinearMap.id 𝕜 X + K
variable {𝕜}
def IsUKK {E : Type*} [AddCommGroup E] (ν : E → ℝ) (conv : (ℕ → E) → E → Prop) : Prop :=
  ∀ s > 0, ∃ ρ > 0, ∀ (u : ℕ → E) (u₀ : E), conv u u₀ → (∀ n, ν (u n) ≤ 1) →
    (∀ n, s ≤ ν (u n - u₀)) → ν u₀ ≤ 1 - ρ
variable (𝕜)
def HasEquivUKKNorm (E : Type*) [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (conv : (ℕ → E) → E → Prop) : Prop :=
  ∃ ν : Seminorm 𝕜 E, (∃ C : ℝ, ∀ x, ‖x‖ ≤ ν x ∧ ν x ≤ C * ‖x‖) ∧ IsUKK ν conv
end NormAttainment
end
section
noncomputable section
open Filter Topology
namespace NormAttainment
variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
theorem WeakTendsto.unique {u : ℕ → E} {x y : E} (hx : WeakTendsto 𝕜 u x)
    (hy : WeakTendsto 𝕜 u y) : x = y :=
  (SeparatingDual.eq_iff_forall_dual_eq (R := 𝕜)).2 fun f => tendsto_nhds_unique (hx f) (hy f)
theorem weakTendsto_of_tendsto {u : ℕ → E} {x : E} (h : Tendsto u atTop (𝓝 x)) :
    WeakTendsto 𝕜 u x :=
  fun f => (f.continuous.tendsto x).comp h
theorem WeakTendsto.comp_tendsto {u : ℕ → E} {x : E} (h : WeakTendsto 𝕜 u x) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) : WeakTendsto 𝕜 (u ∘ φ) x :=
  fun f => (h f).comp hφ
theorem WeakTendsto.comp_strictMono {u : ℕ → E} {x : E} (h : WeakTendsto 𝕜 u x) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) : WeakTendsto 𝕜 (u ∘ φ) x :=
  h.comp_tendsto hφ.tendsto_atTop
theorem norm_inclusionInDoubleDual (x : E) :
    ‖NormedSpace.inclusionInDoubleDual 𝕜 E x‖ = ‖x‖ :=
  (NormedSpace.inclusionInDoubleDualLi 𝕜).norm_map x
theorem WeakTendsto.exists_norm_le {u : ℕ → E} {x : E} (h : WeakTendsto 𝕜 u x) :
    ∃ C, ∀ n, ‖u n‖ ≤ C := by
  have hb : ∀ f : StrongDual 𝕜 E,
      ∃ C, ∀ n, ‖NormedSpace.inclusionInDoubleDual 𝕜 E (u n) f‖ ≤ C := fun f => by
    obtain ⟨C, hC⟩ := (h f).norm.bddAbove_range
    exact ⟨C, fun n => hC ⟨n, rfl⟩⟩
  obtain ⟨C, hC⟩ := banach_steinhaus hb
  exact ⟨C, fun n => by simpa only [norm_inclusionInDoubleDual] using hC n⟩
theorem WeakTendsto.norm_le_of_eventually_le {u : ℕ → E} {x : E} (h : WeakTendsto 𝕜 u x)
    {C : ℝ} (hC : ∀ᶠ n in atTop, ‖u n‖ ≤ C) : ‖x‖ ≤ C := by
  obtain ⟨g, hg, hgx⟩ := exists_dual_vector'' 𝕜 x
  have hlim : Tendsto (fun n => ‖g (u n)‖) atTop (𝓝 ‖x‖) := by
    simpa [hgx] using (h g).norm
  refine le_of_tendsto hlim (hC.mono fun n hn => ?_)
  calc ‖g (u n)‖ ≤ ‖g‖ * ‖u n‖ := g.le_opNorm _
    _ ≤ 1 * ‖u n‖ := by gcongr
    _ ≤ C := by simpa using hn
theorem tendsto_of_isCompactOperator_of_weakTendsto {F : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {K : E →L[𝕜] F} (hK : IsCompactOperator K) {u : ℕ → E} {x : E}
    (h : WeakTendsto 𝕜 u x) : Tendsto (fun n => K (u n)) atTop (𝓝 (K x)) := by
  obtain ⟨C, hC⟩ := h.exists_norm_le
  obtain ⟨L, hL, hKL⟩ := hK.image_closedBall_subset_compact C
  have hmem : ∀ n, K (u n) ∈ L := fun n =>
    hKL ⟨u n, mem_closedBall_zero_iff.2 (hC n), rfl⟩
  have hw : WeakTendsto 𝕜 (fun n => K (u n)) (K x) := fun g => h (g.comp K)
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨y, -, ψ, hψ, hy⟩ := hL.tendsto_subseq fun n => hmem (ns n)
  have hyx : y = K x :=
    (weakTendsto_of_tendsto hy).unique ((hw.comp_tendsto hns).comp_strictMono hψ)
  exact ⟨ψ, hyx ▸ hy⟩
theorem weakTendsto_of_weakStarTendsto (hE : IsReflexive 𝕜 E) {u : ℕ → StrongDual 𝕜 E}
    {f : StrongDual 𝕜 E} (h : WeakStarTendsto u f) : WeakTendsto 𝕜 u f := by
  intro Φ
  obtain ⟨x, rfl⟩ := hE Φ
  exact h x
theorem exists_weakStarTendsto_subseq [TopologicalSpace.SeparableSpace E]
    {u : ℕ → StrongDual 𝕜 E} {C : ℝ} (hu : ∀ n, ‖u n‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (f : StrongDual 𝕜 E), StrictMono φ ∧ WeakStarTendsto (u ∘ φ) f ∧
      ‖f‖ ≤ C := by
  obtain ⟨f, hf, φ, hφ, hlim⟩ := WeakDual.isSeqCompact_closedBall 𝕜 E (0 : StrongDual 𝕜 E) C
    (x := fun n => StrongDual.toWeakDual (u n)) fun n => by simpa using hu n
  refine ⟨φ, WeakDual.toStrongDual f, hφ, fun x => ?_, by simpa using hf⟩
  exact ((WeakBilin.eval_continuous (topDualPairing 𝕜 E) x).tendsto f).comp hlim
theorem exists_dual_forall_mem_eq_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {S : Submodule 𝕜 F} (hS : IsClosed (S : Set F)) {z : F} (hz : z ∉ S) :
    ∃ f : StrongDual 𝕜 F, (∀ y ∈ S, f y = 0) ∧ f z ≠ 0 := by
  have : IsClosed (S : Set F) := hS
  have hz' : S.mkQ z ≠ 0 := by simpa [Submodule.Quotient.mk_eq_zero] using hz
  obtain ⟨g, hg⟩ := SeparatingDual.exists_ne_zero (R := 𝕜) hz'
  refine ⟨g.comp S.mkQL, fun y hy => ?_, hg⟩
  simp [(Submodule.Quotient.mk_eq_zero S).2 hy]
theorem separableSpace_of_separableSpace_dual {F : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] [TopologicalSpace.SeparableSpace (StrongDual 𝕜 F)] :
    TopologicalSpace.SeparableSpace F := by
  obtain ⟨φ, hφ⟩ := TopologicalSpace.exists_dense_seq (StrongDual 𝕜 F)
  have hy : ∀ n, ∃ y : F, ‖y‖ ≤ 1 ∧ ‖φ n‖ / 2 ≤ ‖φ n y‖ := by
    intro n
    rcases eq_or_ne (φ n) 0 with h0 | h0
    · exact ⟨0, by simp, by simp [h0]⟩
    · obtain ⟨y, hy1, hy2⟩ := (φ n).exists_lt_apply_of_lt_opNorm
        (half_lt_self (norm_pos_iff.2 h0))
      exact ⟨y, hy1.le, hy2.le⟩
  choose y hy1 hy2 using hy
  let S := (Submodule.span 𝕜 (Set.range y)).topologicalClosure
  have hS : ∀ z, z ∈ S := by
    intro z
    by_contra hz
    obtain ⟨g, hgS, hgz⟩ :=
      exists_dual_forall_mem_eq_zero (Submodule.isClosed_topologicalClosure _) hz
    have hg : 0 < ‖g‖ := norm_pos_iff.2 fun h => hgz (by simp [h])
    obtain ⟨n, hn⟩ := hφ.exists_dist_lt g (by positivity : 0 < ‖g‖ / 4)
    rw [dist_eq_norm] at hn
    have hgy : g (y n) = 0 :=
      hgS _ (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩))
    have h1 : ‖φ n (y n)‖ ≤ ‖g‖ / 4 := by
      calc ‖φ n (y n)‖ = ‖(g - φ n) (y n)‖ := by simp [hgy]
        _ ≤ ‖g - φ n‖ * ‖y n‖ := (g - φ n).le_opNorm _
        _ ≤ ‖g‖ / 4 * 1 := by gcongr; exact hy1 n
        _ = ‖g‖ / 4 := by ring
    have h2 : ‖g‖ - ‖φ n‖ ≤ ‖g - φ n‖ := norm_sub_norm_le g (φ n)
    linarith [hy2 n]
  have hsep : TopologicalSpace.IsSeparable (S : Set F) := by
    rw [Submodule.topologicalClosure_coe]
    exact (TopologicalSpace.IsSeparable.span (R := 𝕜)
      (Set.countable_range y).isSeparable).closure
  rw [← TopologicalSpace.isSeparable_univ_iff]
  convert hsep
  exact (Set.eq_univ_of_forall hS).symm
theorem separableSpace_dual_of_isReflexive [TopologicalSpace.SeparableSpace E]
    (hE : IsReflexive 𝕜 E) : TopologicalSpace.SeparableSpace (StrongDual 𝕜 E) := by
  have : TopologicalSpace.SeparableSpace (StrongDual 𝕜 (StrongDual 𝕜 E)) :=
    hE.denseRange.separableSpace (NormedSpace.inclusionInDoubleDual 𝕜 E).continuous
  exact separableSpace_of_separableSpace_dual (𝕜 := 𝕜)
theorem exists_weakTendsto_subseq [TopologicalSpace.SeparableSpace E] (hE : IsReflexive 𝕜 E)
    {u : ℕ → E} {C : ℝ} (hu : ∀ n, ‖u n‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (x : E), StrictMono φ ∧ WeakTendsto 𝕜 (u ∘ φ) x ∧ ‖x‖ ≤ C := by
  have := separableSpace_dual_of_isReflexive hE
  obtain ⟨φ, Φ, hφ, hlim, hΦ⟩ := exists_weakStarTendsto_subseq (E := StrongDual 𝕜 E)
    (u := fun n => NormedSpace.inclusionInDoubleDual 𝕜 E (u n)) (C := C)
    fun n => by rw [norm_inclusionInDoubleDual]; exact hu n
  obtain ⟨x, rfl⟩ := hE Φ
  exact ⟨φ, x, hφ, fun f => hlim f, by rwa [norm_inclusionInDoubleDual] at hΦ⟩
theorem IsReflexive.dual (hE : IsReflexive 𝕜 E) : IsReflexive 𝕜 (StrongDual 𝕜 E) := by
  intro Φ
  refine ⟨Φ.comp (NormedSpace.inclusionInDoubleDual 𝕜 E), ?_⟩
  ext Ψ
  obtain ⟨x, rfl⟩ := hE Ψ
  rfl
theorem IsReflexive.of_dual [CompleteSpace E] (h : IsReflexive 𝕜 (StrongDual 𝕜 E)) :
    IsReflexive 𝕜 E := by
  intro Ψ₀
  by_contra hΨ₀
  push Not at hΨ₀
  set J := NormedSpace.inclusionInDoubleDual 𝕜 E
  let S : Submodule 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 E)) :=
    LinearMap.range (J : E →ₗ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E))
  have hz : Ψ₀ ∉ S := by
    rintro ⟨x, hx⟩
    exact hΨ₀ x hx
  obtain ⟨Θ, hΘS, hΘ⟩ := @exists_dual_forall_mem_eq_zero 𝕜 _ (StrongDual 𝕜 (StrongDual 𝕜 E)) _ _
    S (NormedSpace.inclusionInDoubleDualLi 𝕜).isometry.isUniformInducing.isComplete_range.isClosed
    Ψ₀ hz
  obtain ⟨f, rfl⟩ := h Θ
  have hf : f = 0 := by
    ext x
    simpa [J] using hΘS (J x) ⟨x, rfl⟩
  exact hΘ (by simp [hf])
theorem exists_unit_weakTendsto_zero [TopologicalSpace.SeparableSpace E] (hE : IsReflexive 𝕜 E)
    (hinf : ¬ FiniteDimensional 𝕜 E) :
    ∃ u : ℕ → E, (∀ n, ‖u n‖ = 1) ∧ WeakTendsto 𝕜 u 0 := by
  obtain ⟨R, f, -, hfR, hsep⟩ := exists_seq_norm_le_one_le_norm_sub (𝕜 := 𝕜) hinf
  obtain ⟨φ, x, hφ, hx, -⟩ := exists_weakTendsto_subseq hE hfR
  set d : ℕ → E := fun n => f (φ (n + 1)) - f (φ n)
  have hd1 : ∀ n, 1 ≤ ‖d n‖ := fun n => hsep (hφ.injective.ne (Nat.succ_ne_self n))
  have hd0 : ∀ n, d n ≠ 0 := fun n h => by
    have := hd1 n
    rw [h, norm_zero] at this
    linarith
  have hdw : ∀ g : StrongDual 𝕜 E, Tendsto (fun n => g (d n)) atTop (𝓝 0) := by
    intro g
    have h1 : Tendsto (fun n => g (f (φ (n + 1)))) atTop (𝓝 (g x)) :=
      (hx g).comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun n => g (f (φ n))) atTop (𝓝 (g x)) := hx g
    simpa [d] using h1.sub h2
  refine ⟨fun n => (‖d n‖⁻¹ : 𝕜) • d n, fun n => norm_smul_inv_norm (hd0 n), fun g => ?_⟩
  rw [map_zero]
  refine squeeze_zero_norm (fun n => ?_) (tendsto_zero_iff_norm_tendsto_zero.1 (hdw g))
  rw [map_smul, smul_eq_mul, norm_mul]
  have hle : ‖(‖d n‖⁻¹ : 𝕜)‖ ≤ 1 := by
    rw [norm_inv, RCLike.norm_ofReal, abs_norm]
    exact inv_le_one_of_one_le₀ (hd1 n)
  calc ‖(‖d n‖⁻¹ : 𝕜)‖ * ‖g (d n)‖ ≤ 1 * ‖g (d n)‖ := by gcongr
    _ = ‖g (d n)‖ := one_mul _
theorem exists_convexCombination_norm_lt {u : ℕ → E} (h : WeakTendsto 𝕜 u 0) (N : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (s : Finset ℕ) (w : ℕ → ℝ), (∀ n ∈ s, N ≤ n) ∧ (∀ n ∈ s, 0 ≤ w n) ∧
      ∑ n ∈ s, w n = 1 ∧ ‖∑ n ∈ s, ((w n : ℝ) : 𝕜) • u n‖ < ε := by
  let _ : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
  have _ : IsScalarTower ℝ 𝕜 E := .restrictScalars ℝ 𝕜 E
  by_contra hcon
  push Not at hcon
  set v : ℕ → E := fun k => u (k + N)
  have hdisj : Disjoint (Metric.ball (0 : E) ε) (convexHull ℝ (Set.range v)) := by
    rw [Set.disjoint_left]
    intro y hy hyA
    rw [convexHull_range_eq_exists_affineCombination] at hyA
    obtain ⟨s, w, hw0, hw1, rfl⟩ := hyA
    rw [Finset.affineCombination_eq_linear_combination s v w hw1, mem_ball_zero_iff] at hy
    have key := hcon (s.map (addRightEmbedding N)) (fun n => w (n - N))
      (by simp) (by simpa using hw0) (by simpa using hw1)
    simp only [Finset.sum_map, addRightEmbedding_apply, add_tsub_cancel_right] at key
    simp only [v, RCLike.real_smul_eq_coe_smul (K := 𝕜)] at hy
    linarith
  obtain ⟨g, c, hg1, hg2⟩ := RCLike.geometric_hahn_banach_open (𝕜 := 𝕜) (convex_ball 0 ε)
    Metric.isOpen_ball (convex_convexHull ℝ _) hdisj
  have hc : 0 < c := by simpa using hg1 0 (Metric.mem_ball_self hε)
  have hle : ∀ k, c ≤ RCLike.re (g (u (k + N))) := fun k =>
    hg2 _ (subset_convexHull ℝ _ ⟨k, rfl⟩)
  have hlim : Tendsto (fun k => RCLike.re (g (u (k + N)))) atTop (𝓝 0) := by
    have := (RCLike.continuous_re.tendsto _).comp ((h g).comp (tendsto_add_atTop_nat N))
    simpa [Function.comp_def] using this
  obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds hc)).exists
  exact absurd (hle k) (not_le.2 hk)
theorem isCompact_closedBall_weakSpace (hE : IsReflexive 𝕜 E) :
    IsCompact (toWeakSpace 𝕜 E '' Metric.closedBall (0 : E) 1) := by
  have hK := WeakDual.isCompact_closedBall (𝕜 := 𝕜) (E := StrongDual 𝕜 E) 0 1
  have hrange : WeakDual.toStrongDual ⁻¹' Metric.closedBall
      (0 : StrongDual 𝕜 (StrongDual 𝕜 E)) 1 ⊆
        Set.range (NormedSpace.inclusionInDoubleDualWeak 𝕜 E) := by
    intro Φ _
    obtain ⟨x, hx⟩ := hE (WeakDual.toStrongDual Φ)
    exact ⟨toWeakSpace 𝕜 E x, hx⟩
  have hc := (NormedSpace.isEmbedding_inclusionInDoubleDualWeak 𝕜 E).isInducing.isCompact_preimage'
    hK hrange
  have key : ∀ w : WeakSpace 𝕜 E,
      ‖WeakDual.toStrongDual (NormedSpace.inclusionInDoubleDualWeak 𝕜 E w)‖ =
        ‖(toWeakSpace 𝕜 E).symm w‖ :=
    fun w => norm_inclusionInDoubleDual ((toWeakSpace 𝕜 E).symm w)
  convert hc using 1
  ext w
  simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, Set.mem_image]
  rw [key]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa using hx
  · intro hw
    exact ⟨(toWeakSpace 𝕜 E).symm w, hw, by simp⟩
end NormAttainment
end
section
noncomputable section
open Filter Topology
namespace NormAttainment
variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
section Weak
variable {u v : ℕ → E} {x y : E}
theorem WeakTendsto.const (x : E) : WeakTendsto 𝕜 (fun _ : ℕ => x) x :=
  fun _ => tendsto_const_nhds
theorem WeakTendsto.add (hu : WeakTendsto 𝕜 u x) (hv : WeakTendsto 𝕜 v y) :
    WeakTendsto 𝕜 (fun n => u n + v n) (x + y) := fun f => by
  simpa only [map_add] using (hu f).add (hv f)
theorem WeakTendsto.neg (hu : WeakTendsto 𝕜 u x) : WeakTendsto 𝕜 (fun n => -u n) (-x) :=
  fun f => by simpa only [map_neg] using (hu f).neg
theorem WeakTendsto.sub (hu : WeakTendsto 𝕜 u x) (hv : WeakTendsto 𝕜 v y) :
    WeakTendsto 𝕜 (fun n => u n - v n) (x - y) := fun f => by
  simpa only [map_sub] using (hu f).sub (hv f)
theorem WeakTendsto.smul {c : ℕ → 𝕜} {c₀ : 𝕜} (hc : Tendsto c atTop (𝓝 c₀))
    (hu : WeakTendsto 𝕜 u x) : WeakTendsto 𝕜 (fun n => c n • u n) (c₀ • x) := fun f => by
  simpa only [map_smul, smul_eq_mul] using hc.mul (hu f)
theorem WeakTendsto.const_smul (hu : WeakTendsto 𝕜 u x) (c : 𝕜) :
    WeakTendsto 𝕜 (fun n => c • u n) (c • x) :=
  hu.smul tendsto_const_nhds
theorem WeakTendsto.smul_zero_of_bounded {c : ℕ → 𝕜} {A : ℝ} (hc : ∀ n, ‖c n‖ ≤ A)
    (hu : WeakTendsto 𝕜 u 0) : WeakTendsto 𝕜 (fun n => c n • u n) 0 := fun f => by
  have h := hu f
  rw [map_zero] at h ⊢
  simp only [map_smul, smul_eq_mul]
  exact isBoundedUnder_le_mul_tendsto_zero ⟨A, eventually_map.2 (Eventually.of_forall hc)⟩ h
theorem WeakTendsto.map {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] (T : E →L[𝕜] F)
    (hu : WeakTendsto 𝕜 u x) : WeakTendsto 𝕜 (fun n => T (u n)) (T x) :=
  fun f => hu (f.comp T)
theorem weakTendsto_sub_iff : WeakTendsto 𝕜 u x ↔ WeakTendsto 𝕜 (fun n => u n - x) 0 := by
  constructor
  · intro h
    simpa using h.sub (WeakTendsto.const x)
  · intro h
    simpa using h.add (WeakTendsto.const x)
theorem WeakTendsto.shift (hu : WeakTendsto 𝕜 u x) (k : ℕ) :
    WeakTendsto 𝕜 (fun n => u (n + k)) x :=
  fun f => (tendsto_add_atTop_iff_nat (f := fun n => f (u n)) k).2 (hu f)
theorem WeakTendsto.of_tendsto_of_eq {u : ℕ → E} {x : E} (h : Tendsto u atTop (𝓝 x)) :
    WeakTendsto 𝕜 u x :=
  weakTendsto_of_tendsto h
end Weak
section WeakStar
variable {u v : ℕ → StrongDual 𝕜 E} {f g : StrongDual 𝕜 E}
theorem WeakStarTendsto.const (f : StrongDual 𝕜 E) : WeakStarTendsto (fun _ : ℕ => f) f :=
  fun _ => tendsto_const_nhds
theorem WeakStarTendsto.add (hu : WeakStarTendsto u f) (hv : WeakStarTendsto v g) :
    WeakStarTendsto (fun n => u n + v n) (f + g) := fun x => by
  simpa using (hu x).add (hv x)
theorem WeakStarTendsto.sub (hu : WeakStarTendsto u f) (hv : WeakStarTendsto v g) :
    WeakStarTendsto (fun n => u n - v n) (f - g) := fun x => by
  simpa using (hu x).sub (hv x)
theorem WeakStarTendsto.smul {c : ℕ → 𝕜} {c₀ : 𝕜} (hc : Tendsto c atTop (𝓝 c₀))
    (hu : WeakStarTendsto u f) : WeakStarTendsto (fun n => c n • u n) (c₀ • f) := fun x => by
  simpa using hc.mul (hu x)
theorem WeakStarTendsto.const_smul (hu : WeakStarTendsto u f) (c : 𝕜) :
    WeakStarTendsto (fun n => c • u n) (c • f) :=
  hu.smul tendsto_const_nhds
theorem WeakStarTendsto.comp_strictMono (hu : WeakStarTendsto u f) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) : WeakStarTendsto (u ∘ φ) f :=
  fun x => (hu x).comp hφ.tendsto_atTop
theorem WeakStarTendsto.shift (hu : WeakStarTendsto u f) (k : ℕ) :
    WeakStarTendsto (fun n => u (n + k)) f :=
  fun x => (tendsto_add_atTop_iff_nat (f := fun n => u n x) k).2 (hu x)
theorem WeakStarTendsto.comp_right (hu : WeakStarTendsto u f) (T : E →L[𝕜] E) :
    WeakStarTendsto (fun n => (u n).comp T) (f.comp T) :=
  fun x => hu (T x)
end WeakStar
theorem Submodule.mem_of_weakTendsto (F : Submodule 𝕜 E) (hF : IsClosed (F : Set E))
    {u : ℕ → E} {x : E} (hu : ∀ n, u n ∈ F) (h : WeakTendsto 𝕜 u x) : x ∈ F := by
  by_contra hx
  have : IsClosed (F : Set E) := hF
  have hne : (F.mkQL x : E ⧸ F) ≠ 0 := by
    rw [Submodule.mkQL_apply, Submodule.mkQ_apply, Ne, Submodule.Quotient.mk_eq_zero]
    exact hx
  obtain ⟨g, hg⟩ := SeparatingDual.exists_ne_zero (R := 𝕜) hne
  have hlim := h (g.comp F.mkQL)
  have h0 : ∀ n, (g.comp F.mkQL) (u n) = 0 := fun n => by
    rw [ContinuousLinearMap.comp_apply, Submodule.mkQL_apply, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero F).2 (hu n), map_zero]
  simp only [h0] at hlim
  exact hg (tendsto_nhds_unique hlim tendsto_const_nhds)
end NormAttainment
end
section
noncomputable section
open Filter Topology Set
namespace NormAttainment
variable {𝕜 : Type*} [RCLike 𝕜]
lemma norm_I_le_one : ‖(RCLike.I : 𝕜)‖ ≤ 1 := by
  rw [RCLike.norm_I]
  split_ifs <;> norm_num
lemma norm_le_abs_re_add_abs_im (z : 𝕜) : ‖z‖ ≤ |RCLike.re z| + |RCLike.im z| := by
  have hI : ‖(RCLike.I : 𝕜)‖ ≤ 1 := norm_I_le_one
  calc ‖z‖ = ‖(RCLike.re z : 𝕜) + (RCLike.im z : 𝕜) * RCLike.I‖ := by rw [RCLike.re_add_im]
    _ ≤ ‖(RCLike.re z : 𝕜)‖ + ‖(RCLike.im z : 𝕜) * RCLike.I‖ := norm_add_le _ _
    _ ≤ |RCLike.re z| + |RCLike.im z| * 1 := by
        rw [norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal]
        gcongr
    _ = |RCLike.re z| + |RCLike.im z| := by rw [mul_one]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
theorem weakTendsto_of_weakStarTendsto_of_mem {V : Set (StrongDual 𝕜 X)}
    (hseq : ∀ u : ℕ → StrongDual 𝕜 X, (∀ n, u n ∈ V) →
      ∃ (φ : ℕ → ℕ) (f : StrongDual 𝕜 X), StrictMono φ ∧ WeakTendsto 𝕜 (u ∘ φ) f)
    {u : ℕ → StrongDual 𝕜 X} (hu : ∀ n, u n ∈ V) {f : StrongDual 𝕜 X}
    (h : WeakStarTendsto u f) : WeakTendsto 𝕜 u f := by
  intro Φ
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨φ, g, hφ, hg⟩ := hseq (u ∘ ns) fun n => hu (ns n)
  have hgf : g = f := by
    ext x
    exact tendsto_nhds_unique (hg (NormedSpace.inclusionInDoubleDual 𝕜 X x))
      ((h x).comp (hns.comp hφ.tendsto_atTop))
  subst hgf
  exact ⟨φ, hg Φ⟩
section Rotation
variable {V : Set (StrongDual 𝕜 X)}
lemma weakSeqCompact_union_smul
    (hseq : ∀ u : ℕ → StrongDual 𝕜 X, (∀ n, u n ∈ V) →
      ∃ (φ : ℕ → ℕ) (f : StrongDual 𝕜 X), StrictMono φ ∧ WeakTendsto 𝕜 (u ∘ φ) f) (c : 𝕜) :
    ∀ u : ℕ → StrongDual 𝕜 X, (∀ n, u n ∈ V ∪ (c • ·) '' V) →
      ∃ (φ : ℕ → ℕ) (f : StrongDual 𝕜 X), StrictMono φ ∧ WeakTendsto 𝕜 (u ∘ φ) f := by
  intro u hu
  have h : ∀ n, ∃ a : 𝕜, ∃ w ∈ V, ‖a‖ ≤ 1 + ‖c‖ ∧ u n = a • w := by
    intro n
    rcases hu n with h | ⟨w, hw, h⟩
    · exact ⟨1, u n, h, by simp, by simp⟩
    · exact ⟨c, w, hw, by linarith [norm_nonneg c], h.symm⟩
  choose a w hw ha hu' using h
  obtain ⟨φ, f, hφ, hf⟩ := hseq w hw
  obtain ⟨a₀, -, ψ, hψ, ha₀⟩ := tendsto_subseq_of_bounded
    (Metric.isBounded_closedBall (x := (0 : 𝕜)) (r := 1 + ‖c‖)) (x := a ∘ φ)
    fun n => mem_closedBall_zero_iff.2 (ha (φ n))
  refine ⟨φ ∘ ψ, a₀ • f, hφ.comp hψ, ?_⟩
  have hseq' : u ∘ (φ ∘ ψ) = fun n => ((a ∘ φ) ∘ ψ) n • ((w ∘ φ) ∘ ψ) n :=
    funext fun n => hu' _
  rw [hseq']
  exact WeakTendsto.smul ha₀ (hf.comp_strictMono hψ)
lemma exists_two_mul_abs_re_le (hnorm : ∀ x : X, ∀ ε > 0, ∃ v ∈ V, ‖x‖ - ε ≤ ‖v x‖) (x : X)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ v ∈ V ∪ ((RCLike.I : 𝕜) • ·) '' V, ‖x‖ - ε ≤ 2 * |RCLike.re (v x)| := by
  obtain ⟨v, hv, hvx⟩ := hnorm x ε hε
  have hle := norm_le_abs_re_add_abs_im (v x)
  rcases le_total |RCLike.im (v x)| |RCLike.re (v x)| with h | h
  · exact ⟨v, Or.inl hv, by linarith⟩
  · refine ⟨(RCLike.I : 𝕜) • v, Or.inr ⟨v, hv, rfl⟩, ?_⟩
    rw [smul_apply, smul_eq_mul, RCLike.I_mul_re, abs_neg]
    linarith
end Rotation
variable [TopologicalSpace.SeparableSpace X]
theorem exists_seq_tendsto_of_mem_closure {A : Set (WeakDual 𝕜 X)}
    (hA : ∀ a ∈ A, ‖WeakDual.toStrongDual a‖ ≤ 1) {k : WeakDual 𝕜 X} (hk : k ∈ closure A) :
    ∃ u : ℕ → WeakDual 𝕜 X, (∀ n, u n ∈ A) ∧ Tendsto u atTop (𝓝 k) := by
  set B := WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 X) 1
  have hAB : A ⊆ B := fun a ha => by simpa [B] using hA a ha
  have hkB : k ∈ B := closure_minimal hAB (WeakDual.isClosed_closedBall 0 1) hk
  have := WeakDual.metrizable_of_isCompact 𝕜 X B (WeakDual.isCompact_closedBall 0 1)
  have hk' : (⟨k, hkB⟩ : B) ∈ closure (Subtype.val ⁻¹' A : Set B) := by
    rw [closure_subtype, Subtype.image_preimage_coe, inter_eq_right.2 hAB]
    exact hk
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 hk'
  exact ⟨fun n => (u n : WeakDual 𝕜 X), hu, (continuous_subtype_val.tendsto _).comp hlim⟩
section Closure
variable {V : Set (StrongDual 𝕜 X)} (hV₁ : ∀ v ∈ V, ‖v‖ ≤ 1)
include hV₁
omit [TopologicalSpace.SeparableSpace X] in
lemma norm_le_one_of_mem_closure {k : WeakDual 𝕜 X}
    (hk : k ∈ closure (WeakDual.toStrongDual ⁻¹' V)) : ‖WeakDual.toStrongDual k‖ ≤ 1 := by
  have h : WeakDual.toStrongDual ⁻¹' V ⊆
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 X) 1 :=
    fun v hv => by simpa using hV₁ (WeakDual.toStrongDual v) hv
  simpa using closure_minimal h (WeakDual.isClosed_closedBall 0 1) hk
omit [TopologicalSpace.SeparableSpace X] in
lemma isCompact_closure_preimage : IsCompact (closure (WeakDual.toStrongDual ⁻¹' V)) :=
  (WeakDual.isCompact_closedBall (0 : StrongDual 𝕜 X) 1).of_isClosed_subset isClosed_closure
    fun k hk => by simpa using norm_le_one_of_mem_closure hV₁ hk
variable (hseq : ∀ u : ℕ → StrongDual 𝕜 X, (∀ n, u n ∈ V) →
      ∃ (φ : ℕ → ℕ) (f : StrongDual 𝕜 X), StrictMono φ ∧ WeakTendsto 𝕜 (u ∘ φ) f)
include hseq
lemma exists_seq_weakTendsto_of_mem_closure {k : WeakDual 𝕜 X}
    (hk : k ∈ closure (WeakDual.toStrongDual ⁻¹' V)) :
    ∃ u : ℕ → StrongDual 𝕜 X, (∀ n, u n ∈ V) ∧ WeakTendsto 𝕜 u (WeakDual.toStrongDual k) := by
  obtain ⟨u, hu, hlim⟩ := exists_seq_tendsto_of_mem_closure (fun a ha => hV₁ _ ha) hk
  exact ⟨fun n => WeakDual.toStrongDual (u n), hu,
    weakTendsto_of_weakStarTendsto_of_mem hseq hu fun x =>
      ((WeakBilin.eval_continuous (topDualPairing 𝕜 X) x).tendsto k).comp hlim⟩
lemma isSeparable_image_closure (hVc : V.Countable) :
    TopologicalSpace.IsSeparable
      (WeakDual.toStrongDual '' closure (WeakDual.toStrongDual ⁻¹' V)) := by
  set S := (Submodule.span 𝕜 V).topologicalClosure
  have hS : TopologicalSpace.IsSeparable (S : Set (StrongDual 𝕜 X)) := by
    rw [Submodule.topologicalClosure_coe]
    exact (TopologicalSpace.IsSeparable.span (R := 𝕜) hVc.isSeparable).closure
  refine hS.mono ?_
  rintro _ ⟨k, hk, rfl⟩
  obtain ⟨u, hu, hlim⟩ := exists_seq_weakTendsto_of_mem_closure hV₁ hseq hk
  exact Submodule.mem_of_weakTendsto S (Submodule.isClosed_topologicalClosure _)
    (fun n => Submodule.le_topologicalClosure _ (Submodule.subset_span (hu n))) hlim
theorem continuousOn_closure (Φ : StrongDual 𝕜 (StrongDual 𝕜 X)) :
    ContinuousOn (fun k : WeakDual 𝕜 X => Φ (WeakDual.toStrongDual k))
      (closure (WeakDual.toStrongDual ⁻¹' V)) := by
  set W := WeakDual.toStrongDual ⁻¹' V
  set F := fun k : WeakDual 𝕜 X => Φ (WeakDual.toStrongDual k)
  have hW : ∀ a ∈ W, ‖WeakDual.toStrongDual a‖ ≤ 1 := fun a ha => hV₁ _ ha
  have hF : ∀ (u : ℕ → WeakDual 𝕜 X) (k : WeakDual 𝕜 X), (∀ n, u n ∈ W) →
      Tendsto u atTop (𝓝 k) → Tendsto (fun n => F (u n)) atTop (𝓝 (F k)) :=
    fun u k hu hlim => weakTendsto_of_weakStarTendsto_of_mem hseq hu
      (fun x => ((WeakBilin.eval_continuous (topDualPairing 𝕜 X) x).tendsto k).comp hlim) Φ
  intro k₀ _
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  set A := W ∩ {w | ε / 2 ≤ dist (F w) (F k₀)}
  have hk₀A : k₀ ∉ closure A := by
    intro h
    obtain ⟨u, hu, hlim⟩ := exists_seq_tendsto_of_mem_closure (A := A) (fun a ha => hW a ha.1) h
    obtain ⟨n, hn⟩ := ((hF u k₀ (fun n => (hu n).1) hlim).eventually
      (Metric.ball_mem_nhds _ (half_pos hε))).exists
    exact absurd (hu n).2 (not_le.2 hn)
  have hfar : ∀ k ∈ closure W, ε ≤ dist (F k) (F k₀) → k ∈ closure A := by
    intro k hk hfk
    obtain ⟨u, hu, hlim⟩ := exists_seq_tendsto_of_mem_closure hW hk
    refine mem_closure_of_tendsto hlim ?_
    filter_upwards [(hF u k hu hlim).eventually (Metric.ball_mem_nhds _ (half_pos hε))]
      with n hn
    refine ⟨hu n, ?_⟩
    have h1 := dist_triangle (F k) (F (u n)) (F k₀)
    have h2 := dist_comm (F k) (F (u n))
    show ε / 2 ≤ dist (F (u n)) (F k₀)
    linarith
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds hk₀A)] with k hk hkA
  by_contra hcon
  exact hkA (hfar k hk (not_lt.1 hcon))
end Closure
end NormAttainment
end
section
noncomputable section
open MeasureTheory Filter Topology Set
namespace NormAttainment
section Abstract
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [T2Space Ω] [MeasurableSpace Ω]
  [BorelSpace Ω]
theorem exists_measure_of_nonneg {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A : V →ₗ[ℝ] C(Ω, ℝ)) (ℓ : V →ₗ[ℝ] ℝ) (M : ℝ)
    (h : ∀ v c, (∀ ω, 0 ≤ A v ω + c) → 0 ≤ ℓ v + c * M) :
    ∃ ν : Measure Ω, IsFiniteMeasure ν ∧ ν.real univ = M ∧ ∀ v, ∫ ω, A v ω ∂ν = ℓ v := by
  let B : V × ℝ →ₗ[ℝ] C(Ω, ℝ) := A.coprod (LinearMap.smulRight LinearMap.id 1)
  let L : V × ℝ →ₗ[ℝ] ℝ := ℓ.coprod (LinearMap.smulRight LinearMap.id M)
  have hB : ∀ p ω, B p ω = A p.1 ω + p.2 := fun p ω => by simp [B]
  have hL : ∀ p, L p = ℓ p.1 + p.2 * M := fun p => by simp [L]
  have hpos : ∀ p, 0 ≤ B p → 0 ≤ L p := by
    intro p hp
    rw [hL]
    exact h _ _ fun ω => (hB p ω) ▸ hp ω
  have hker : LinearMap.ker B ≤ LinearMap.ker L := by
    intro p hp
    rw [LinearMap.mem_ker] at hp ⊢
    have h1 := hpos p (by rw [hp])
    have h2 := hpos (-p) (by rw [map_neg, hp, neg_zero])
    rw [map_neg] at h2
    linarith
  let f : C(Ω, ℝ) →ₗ.[ℝ] ℝ :=
    ⟨LinearMap.range B, (LinearMap.ker B).liftQ L hker ∘ₗ B.quotKerEquivRange.symm.toLinearMap⟩
  have hf : ∀ p, f ⟨B p, LinearMap.mem_range_self B p⟩ = L p := by
    intro p
    simp [f]
  have hnonneg : ∀ x : f.domain, (x : C(Ω, ℝ)) ∈ PointedCone.positive ℝ C(Ω, ℝ) → 0 ≤ f x := by
    rintro ⟨g, p, rfl⟩ hg
    exact (hf p).symm ▸ hpos p hg
  have hdense : ∀ g, ∃ x : f.domain, (x : C(Ω, ℝ)) + g ∈ PointedCone.positive ℝ C(Ω, ℝ) := by
    intro g
    refine ⟨⟨B (0, ‖g‖), LinearMap.mem_range_self B _⟩, ?_⟩
    refine ContinuousMap.le_def.mpr fun ω => ?_
    have := (abs_le.mp ((g.norm_coe_le_norm ω).trans_eq' (Real.norm_eq_abs _).symm)).1
    change 0 ≤ B (0, ‖g‖) ω + g ω
    rw [hB]
    simp only [map_zero, ContinuousMap.zero_apply, zero_add]
    linarith
  obtain ⟨G, hGf, hGpos⟩ := riesz_extension (PointedCone.positive ℝ C(Ω, ℝ)) f hnonneg hdense
  have hGB : ∀ p, G (B p) = L p := fun p => (hGf ⟨B p, _⟩).trans (hf p)
  let Λ : CompactlySupportedContinuousMap Ω ℝ →ₚ[ℝ] ℝ :=
    PositiveLinearMap.mk₀
      { toFun := fun g => G g.toContinuousMap
        map_add' := fun g g' => by
          rw [← map_add]
          rfl
        map_smul' := fun c g => by
          rw [RingHom.id_apply, ← map_smul]
          rfl }
      (fun g hg => hGpos _ (fun ω => hg ω))
  have hΛ : ∀ g : C(Ω, ℝ), ∫ ω, g ω ∂(RealRMK.rieszMeasure Λ) = G g := fun g =>
    RealRMK.integral_rieszMeasure Λ (CompactlySupportedContinuousMap.continuousMapEquiv g)
  refine ⟨RealRMK.rieszMeasure Λ, inferInstance, ?_, fun v => ?_⟩
  · have := hΛ 1
    simp only [ContinuousMap.one_apply, integral_const, smul_eq_mul, mul_one] at this
    rw [this, show (1 : C(Ω, ℝ)) = B (0, 1) by ext ω; simp [hB], hGB, hL]
    simp
  · rw [hΛ, show A v = B (v, 0) by ext ω; simp [hB], hGB, hL]
    simp
end Abstract
section CK
variable {K : Type*} [TopologicalSpace K]
def boolSign (s : Bool) : ℝ := if s then 1 else -1
@[simp] lemma boolSign_true : boolSign true = 1 := rfl
@[simp] lemma boolSign_false : boolSign false = -1 := rfl
lemma abs_boolSign (s : Bool) : |boolSign s| = 1 := by cases s <;> simp
def signedLift : C(K, ℝ) →ₗ[ℝ] C(K × Bool, ℝ) where
  toFun g := ⟨fun p => boolSign p.2 * g p.1,
    ((continuous_of_discreteTopology (f := boolSign)).comp continuous_snd).mul
      (g.continuous.comp continuous_fst)⟩
  map_add' g g' := by ext p; simp [mul_add]
  map_smul' c g := by ext p; simp [mul_left_comm]
@[simp] lemma signedLift_apply (g : C(K, ℝ)) (p : K × Bool) :
    signedLift g p = boolSign p.2 * g p.1 := rfl
variable [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
theorem exists_measure_signed (Λ : StrongDual ℝ C(K, ℝ)) :
    ∃ ν : Measure (K × Bool), IsFiniteMeasure ν ∧ ν.real univ = ‖Λ‖ ∧
      ∀ g : C(K, ℝ), Λ g = ∫ p, boolSign p.2 * g p.1 ∂ν := by
  have hpos : ∀ g c, (∀ p, 0 ≤ signedLift g p + c) → 0 ≤ Λ g + c * ‖Λ‖ := by
    intro g c hgc
    rcases isEmpty_or_nonempty K with hK | hK
    · have hg : ∀ g : C(K, ℝ), g = 0 := fun g => ContinuousMap.ext fun k => isEmptyElim k
      have hΛ : ‖Λ‖ = 0 := le_antisymm (ContinuousLinearMap.opNorm_le_bound _ le_rfl fun g => by
        simp [hg g]) (norm_nonneg Λ)
      simp [hg g, hΛ]
    have habs : ∀ k, |g k| ≤ c := fun k => by
      have h1 := hgc (k, true)
      have h2 := hgc (k, false)
      simp only [signedLift_apply, boolSign_true, boolSign_false] at h1 h2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hc : 0 ≤ c := (abs_nonneg _).trans (habs hK.some)
    have hgn : ‖g‖ ≤ c := (ContinuousMap.norm_le g hc).mpr fun k =>
      (Real.norm_eq_abs _).le.trans (habs k)
    have h3 : -(Λ g) ≤ ‖Λ‖ * c := by
      calc -(Λ g) ≤ |Λ g| := neg_le_abs _
        _ = ‖Λ g‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖Λ‖ * ‖g‖ := Λ.le_opNorm g
        _ ≤ ‖Λ‖ * c := by gcongr
    linarith
  obtain ⟨ν, hν, hνM, hνΛ⟩ :=
    exists_measure_of_nonneg (signedLift (K := K)) (Λ : C(K, ℝ) →ₗ[ℝ] ℝ) ‖Λ‖ hpos
  exact ⟨ν, hν, hνM, fun g => (hνΛ g).symm⟩
theorem exists_measures_sub (Λ : StrongDual ℝ C(K, ℝ)) :
    ∃ μ₁ μ₂ : Measure K, IsFiniteMeasure μ₁ ∧ IsFiniteMeasure μ₂ ∧
      ∀ g : C(K, ℝ), Λ g = ∫ k, g k ∂μ₁ - ∫ k, g k ∂μ₂ := by
  obtain ⟨ν, hν, -, hΛ⟩ := exists_measure_signed Λ
  set S : Set (K × Bool) := Prod.snd ⁻¹' {true}
  have hS : MeasurableSet S := measurable_snd (measurableSet_singleton true)
  refine ⟨(ν.restrict S).map Prod.fst, (ν.restrict Sᶜ).map Prod.fst, inferInstance,
    inferInstance, fun g => ?_⟩
  have hg : Integrable (fun p : K × Bool => boolSign p.2 * g p.1) ν :=
    (signedLift g).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [hΛ, ← integral_add_compl hS hg,
    integral_map measurable_fst.aemeasurable g.continuous.aestronglyMeasurable,
    integral_map measurable_fst.aemeasurable g.continuous.aestronglyMeasurable,
    setIntegral_congr_fun hS (g := fun p => g p.1) fun p hp => by simp_all [S],
    setIntegral_congr_fun hS.compl (g := fun p => -g p.1) fun p hp => by
      simp only [S, mem_compl_iff, mem_preimage, mem_singleton_iff, Bool.not_eq_true] at hp
      simp [hp],
    integral_neg, sub_eq_add_neg]
end CK
theorem weakTendsto_zero_of_tendsto_pointwise {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] {g : ℕ → C(K, ℝ)} {C : ℝ} (hb : ∀ n, ‖g n‖ ≤ C)
    (hp : ∀ k, Tendsto (fun n => g n k) atTop (𝓝 0)) : WeakTendsto ℝ g 0 := by
  let _ : MeasurableSpace K := borel K
  have _ : BorelSpace K := ⟨rfl⟩
  intro Λ
  obtain ⟨ν, hν, -, hΛ⟩ := exists_measure_signed Λ
  have key : Tendsto (fun n => ∫ p, boolSign p.2 * g n p.1 ∂ν) atTop (𝓝 (∫ _p, (0 : ℝ) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun n => (signedLift (g n)).continuous.aestronglyMeasurable) (integrable_const C)
      (fun n => Eventually.of_forall fun p => ?_) (Eventually.of_forall fun p => ?_)
    · rw [norm_mul, Real.norm_eq_abs, abs_boolSign, one_mul]
      exact (g n).norm_coe_le_norm p.1 |>.trans (hb n)
    · simpa using (hp p.1).const_mul (boolSign p.2)
  rw [integral_zero] at key
  rw [map_zero]
  simpa only [hΛ] using key
end NormAttainment
end
section
noncomputable section
open MeasureTheory Filter Topology Set
namespace NormAttainment
variable {𝕜 : Type*} [RCLike 𝕜]
lemma eq_of_forall_re_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {f g : StrongDual 𝕜 E} (h : ∀ x, RCLike.re (f x) = RCLike.re (g x)) : f = g := by
  ext x
  refine RCLike.ext (h x) ?_
  have h1 := h ((RCLike.I : 𝕜) • x)
  simp only [map_smul, smul_eq_mul, RCLike.I_mul_re] at h1
  linarith
lemma stronglyMeasurable_of_forall_dist_le {α E : Type*} [MeasurableSpace α]
    [PseudoMetricSpace E] {f : α → E} (y : ℕ → E) (hy : ∀ a, ∀ ε > 0, ∃ j, dist (f a) (y j) ≤ ε)
    (hm : ∀ j (r : ℝ), MeasurableSet {a | dist (f a) (y j) ≤ r}) : StronglyMeasurable f := by
  classical
  have hp : ∀ (n : ℕ) (a : α), ∃ j, dist (f a) (y j) ≤ 1 / ((n : ℝ) + 1) :=
    fun n a => hy a _ Nat.one_div_pos_of_nat
  refine stronglyMeasurable_of_tendsto atTop (f := fun n a => y (Nat.find (hp n a)))
    (fun n => StronglyMeasurable.of_discrete.comp_measurable
      (measurable_find (hp n) fun j => hm j _)) ?_
  refine tendsto_pi_nhds.2 fun a => tendsto_iff_dist_tendsto_zero.2 ?_
  refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
  rw [dist_comm]
  exact Nat.find_spec (hp n a)
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] (K : Set (WeakDual 𝕜 X))
def signedPt (ω : K × Bool) : StrongDual 𝕜 X :=
  ((boolSign ω.2 : ℝ) : 𝕜) • WeakDual.toStrongDual (ω.1 : WeakDual 𝕜 X)
lemma re_signedPt_apply (ω : K × Bool) (x : X) :
    RCLike.re (signedPt K ω x) = boolSign ω.2 * RCLike.re ((ω.1 : WeakDual 𝕜 X) x) := by
  rw [signedPt, smul_apply, smul_eq_mul, RCLike.re_ofReal_mul]
  rfl
lemma re_apply_signedPt (Φ : StrongDual 𝕜 (StrongDual 𝕜 X)) (ω : K × Bool) :
    RCLike.re (Φ (signedPt K ω)) =
      boolSign ω.2 * RCLike.re (Φ (WeakDual.toStrongDual (ω.1 : WeakDual 𝕜 X))) := by
  rw [signedPt, map_smul, smul_eq_mul, RCLike.re_ofReal_mul]
def reEval (x : X) : C(K, ℝ) :=
  ⟨fun k => RCLike.re ((k : WeakDual 𝕜 X) x),
    RCLike.continuous_re.comp ((WeakBilin.eval_continuous (topDualPairing 𝕜 X) x).comp continuous_subtype_val)⟩
@[simp] lemma reEval_apply (x : X) (k : K) :
    reEval K x k = RCLike.re ((k : WeakDual 𝕜 X) x) := rfl
lemma reEval_add (x y : X) : reEval K (x + y) = reEval K x + reEval K y := by
  ext k
  simp [map_add]
lemma reEval_smul (r : ℝ) (x : X) : reEval K ((r : 𝕜) • x) = r • reEval K x := by
  ext k
  simp [map_smul]
variable {K}
lemma norm_signedPt_le (hK₁ : ∀ k ∈ K, ‖WeakDual.toStrongDual k‖ ≤ 1) (ω : K × Bool) :
    ‖signedPt K ω‖ ≤ 1 := by
  rw [signedPt, norm_smul, RCLike.norm_ofReal, abs_boolSign, one_mul]
  exact hK₁ _ ω.1.2
lemma norm_le_of_forall_abs_re_le
    (hnorm : ∀ x : X, ∀ ε > 0, ∃ k ∈ K, ‖x‖ - ε ≤ 2 * |RCLike.re (k x)|) {x : X} {c : ℝ}
    (h : ∀ k ∈ K, |RCLike.re (k x)| ≤ c) : ‖x‖ ≤ 2 * c := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨k, hk, hkx⟩ := hnorm x ε hε
  linarith [h k hk]
section Measurable
variable [MeasurableSpace K] [BorelSpace K]
lemma stronglyMeasurable_signedPt
    (hsep : TopologicalSpace.IsSeparable (WeakDual.toStrongDual '' K)) :
    StronglyMeasurable (signedPt K) := by
  obtain ⟨c, hc, hsub⟩ := hsep
  obtain ⟨y, hy⟩ := (hc.insert 0).exists_eq_range (insert_nonempty 0 c)
  have hκ : StronglyMeasurable fun k : K => WeakDual.toStrongDual (k : WeakDual 𝕜 X) := by
    refine stronglyMeasurable_of_forall_dist_le y (fun k ε hε => ?_) (fun j r => ?_)
    · have hk : WeakDual.toStrongDual (k : WeakDual 𝕜 X) ∈ closure (range y) := by
        rw [← hy]
        exact closure_mono (subset_insert 0 c) (hsub ⟨k, k.2, rfl⟩)
      obtain ⟨j, hj⟩ := Metric.mem_closure_range_iff.1 hk ε hε
      exact ⟨j, hj.le⟩
    · exact ((WeakDual.isClosed_closedBall (y j) r).preimage continuous_subtype_val).measurableSet
  have hs : StronglyMeasurable fun ω : K × Bool => ((boolSign ω.2 : ℝ) : 𝕜) :=
    (StronglyMeasurable.of_discrete (f := fun s : Bool => ((boolSign s : ℝ) : 𝕜))).comp_measurable
      measurable_snd
  exact hs.smul (hκ.comp_measurable measurable_fst)
def intPt (ν : Measure (K × Bool)) : StrongDual 𝕜 X := ∫ ω, signedPt K ω ∂ν
section Integral
variable (hK₁ : ∀ k ∈ K, ‖WeakDual.toStrongDual k‖ ≤ 1)
  (hsep : TopologicalSpace.IsSeparable (WeakDual.toStrongDual '' K))
  (ν : Measure (K × Bool)) [IsFiniteMeasure ν]
include hK₁ hsep
lemma integrable_signedPt : Integrable (signedPt K) ν :=
  Integrable.of_bound (stronglyMeasurable_signedPt hsep).aestronglyMeasurable 1
    (Eventually.of_forall (norm_signedPt_le hK₁))
lemma re_intPt_apply (x : X) :
    RCLike.re (intPt ν x) = ∫ ω, boolSign ω.2 * RCLike.re ((ω.1 : WeakDual 𝕜 X) x) ∂ν := by
  have hint := integrable_signedPt hK₁ hsep ν
  rw [intPt, ContinuousLinearMap.integral_apply hint, ← integral_re]
  · simp only [re_signedPt_apply]
  · exact (ContinuousLinearMap.apply 𝕜 𝕜 x).integrable_comp hint
lemma re_apply_intPt (Φ : StrongDual 𝕜 (StrongDual 𝕜 X)) :
    RCLike.re (Φ (intPt ν)) =
      ∫ ω, boolSign ω.2 * RCLike.re (Φ (WeakDual.toStrongDual (ω.1 : WeakDual 𝕜 X))) ∂ν := by
  have hint := integrable_signedPt hK₁ hsep ν
  rw [intPt, ← Φ.integral_comp_comm hint, ← integral_re (Φ.integrable_comp hint)]
  simp only [re_apply_signedPt]
end Integral
section Compact
variable [CompactSpace K] (hK₁ : ∀ k ∈ K, ‖WeakDual.toStrongDual k‖ ≤ 1)
  (hsep : TopologicalSpace.IsSeparable (WeakDual.toStrongDual '' K))
  (hnorm : ∀ x : X, ∀ ε > 0, ∃ k ∈ K, ‖x‖ - ε ≤ 2 * |RCLike.re (k x)|)
include hK₁ hsep hnorm
theorem exists_intPt_eq (f : StrongDual 𝕜 X) :
    ∃ ν : Measure (K × Bool), IsFiniteMeasure ν ∧ intPt ν = f := by
  let _ : Module ℝ X := Module.compHom X (algebraMap ℝ 𝕜)
  let A : X →ₗ[ℝ] C(K × Bool, ℝ) := signedLift ∘ₗ
    { toFun := reEval K
      map_add' := reEval_add K
      map_smul' := fun r x => reEval_smul K r x }
  let ℓ : X →ₗ[ℝ] ℝ :=
    { toFun := fun x => RCLike.re (f x)
      map_add' := fun x y => by simp only [map_add]
      map_smul' := fun r x => by
        change RCLike.re (f ((r : 𝕜) • x)) = r * RCLike.re (f x)
        rw [map_smul, smul_eq_mul, RCLike.re_ofReal_mul] }
  have hA : ∀ x ω, A x ω = boolSign ω.2 * RCLike.re ((ω.1 : WeakDual 𝕜 X) x) := fun x ω => rfl
  have hpos : ∀ x c, (∀ ω, 0 ≤ A x ω + c) → 0 ≤ ℓ x + c * (2 * ‖f‖) := by
    intro x c hxc
    have hle : ∀ k ∈ K, |RCLike.re (k x)| ≤ c := by
      intro k hk
      have h1 := hxc (⟨k, hk⟩, true)
      have h2 := hxc (⟨k, hk⟩, false)
      rw [hA] at h1 h2
      simp only [boolSign_true, boolSign_false, one_mul, neg_one_mul] at h1 h2
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have hx := norm_le_of_forall_abs_re_le hnorm hle
    have h3 : -RCLike.re (f x) ≤ ‖f‖ * (2 * c) :=
      calc -RCLike.re (f x) ≤ ‖f x‖ := (neg_le_abs _).trans (RCLike.abs_re_le_norm _)
        _ ≤ ‖f‖ * ‖x‖ := f.le_opNorm x
        _ ≤ ‖f‖ * (2 * c) := by gcongr
    change 0 ≤ RCLike.re (f x) + c * (2 * ‖f‖)
    linarith
  obtain ⟨ν, hν, -, hνA⟩ := exists_measure_of_nonneg A ℓ (2 * ‖f‖) hpos
  refine ⟨ν, hν, eq_of_forall_re_eq fun x => ?_⟩
  rw [re_intPt_apply hK₁ hsep ν x]
  exact hνA x
theorem eq_zero_of_forall_re_apply_eq_zero {Ψ : StrongDual 𝕜 (StrongDual 𝕜 X)}
    (h : ∀ k ∈ K, RCLike.re (Ψ (WeakDual.toStrongDual k)) = 0) : Ψ = 0 := by
  refine eq_of_forall_re_eq fun f => ?_
  obtain ⟨ν, hν, rfl⟩ := exists_intPt_eq hK₁ hsep hnorm f
  have h0 : ∀ ω : K × Bool,
      boolSign ω.2 * RCLike.re (Ψ (WeakDual.toStrongDual (ω.1 : WeakDual 𝕜 X))) = 0 :=
    fun ω => by rw [h _ ω.1.2, mul_zero]
  rw [re_apply_intPt hK₁ hsep ν Ψ]
  simp only [h0, integral_zero, zero_apply, map_zero]
theorem exists_re_apply_eq [CompleteSpace X] (Φ : StrongDual 𝕜 (StrongDual 𝕜 X))
    (hΦ : Continuous fun k : K => RCLike.re (Φ (WeakDual.toStrongDual (k : WeakDual 𝕜 X)))) :
    ∃ x : X, ∀ k ∈ K, RCLike.re (k x) = RCLike.re (Φ (WeakDual.toStrongDual k)) := by
  let _ : Module ℝ X := Module.compHom X (algebraMap ℝ 𝕜)
  let T : X →ₗ[ℝ] C(K, ℝ) :=
    { toFun := reEval K
      map_add' := reEval_add K
      map_smul' := fun r x => reEval_smul K r x }
  have hT₁ : ∀ x, ‖T x‖ ≤ 1 * ‖x‖ := fun x => by
    rw [one_mul]
    refine (ContinuousMap.norm_le _ (norm_nonneg x)).2 fun k => ?_
    calc ‖T x k‖ = |RCLike.re ((k : WeakDual 𝕜 X) x)| := Real.norm_eq_abs _
      _ ≤ ‖(k : WeakDual 𝕜 X) x‖ := RCLike.abs_re_le_norm _
      _ ≤ ‖WeakDual.toStrongDual (k : WeakDual 𝕜 X)‖ * ‖x‖ :=
          (WeakDual.toStrongDual (k : WeakDual 𝕜 X)).le_opNorm x
      _ ≤ 1 * ‖x‖ := by gcongr; exact hK₁ _ k.2
      _ = ‖x‖ := one_mul _
  have hT₂ : ∀ x, ‖x‖ ≤ ((2 : NNReal) : ℝ) * ‖T x‖ := fun x => by
    rw [NNReal.coe_ofNat]
    refine norm_le_of_forall_abs_re_le hnorm fun k hk => ?_
    have := (T x).norm_coe_le_norm ⟨k, hk⟩
    rwa [Real.norm_eq_abs] at this
  have hclosed : IsClosed (LinearMap.range T : Set C(K, ℝ)) := by
    rw [LinearMap.coe_range]
    exact (AddMonoidHomClass.antilipschitz_of_bound T hT₂).isClosed_range
      (AddMonoidHomClass.uniformContinuous_of_bound T 1 hT₁)
  let g : C(K, ℝ) := ⟨_, hΦ⟩
  by_cases hg : g ∈ LinearMap.range T
  · obtain ⟨x, hx⟩ := LinearMap.mem_range.1 hg
    exact ⟨x, fun k hk => DFunLike.congr_fun hx ⟨k, hk⟩⟩
  · exfalso
    obtain ⟨Λ, hΛT, hΛg⟩ := exists_dual_forall_mem_eq_zero hclosed hg
    obtain ⟨ν, hν, -, hΛ⟩ := exists_measure_signed Λ
    have h0 : intPt ν = 0 := eq_of_forall_re_eq fun x => by
      rw [re_intPt_apply hK₁ hsep ν x, zero_apply, map_zero]
      have := hΛT (T x) (LinearMap.mem_range_self T x)
      rw [hΛ] at this
      exact this
    apply hΛg
    rw [hΛ]
    have := re_apply_intPt hK₁ hsep ν Φ
    rw [h0, map_zero, map_zero] at this
    exact this.symm
end Compact
end Measurable
theorem isReflexive_of_isCompact [CompleteSpace X] (hK : IsCompact K)
    (hK₁ : ∀ k ∈ K, ‖WeakDual.toStrongDual k‖ ≤ 1)
    (hsep : TopologicalSpace.IsSeparable (WeakDual.toStrongDual '' K))
    (hcont : ∀ Φ : StrongDual 𝕜 (StrongDual 𝕜 X),
      ContinuousOn (fun k : WeakDual 𝕜 X => Φ (WeakDual.toStrongDual k)) K)
    (hnorm : ∀ x : X, ∀ ε > 0, ∃ k ∈ K, ‖x‖ - ε ≤ 2 * |RCLike.re (k x)|) :
    IsReflexive 𝕜 X := by
  have _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let _ : MeasurableSpace K := borel K
  have _ : BorelSpace K := ⟨rfl⟩
  intro Φ
  obtain ⟨x, hx⟩ := exists_re_apply_eq hK₁ hsep hnorm Φ
    (RCLike.continuous_re.comp (hcont Φ).domRestrict)
  refine ⟨x, (sub_eq_zero.1 (eq_zero_of_forall_re_apply_eq_zero hK₁ hsep hnorm
    fun k hk => ?_)).symm⟩
  rw [sub_apply, map_sub, NormedSpace.dual_def, ← hx k hk]
  exact sub_self _
end NormAttainment
end
section
noncomputable section
namespace NormAttainment
variable {𝕜 : Type*} [RCLike 𝕜]
theorem isReflexive_of_norming_of_weakSeqCompact {X : Type*} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    (V : Set (StrongDual 𝕜 X)) (hVc : V.Countable) (hV₁ : ∀ v ∈ V, ‖v‖ ≤ 1)
    (hnorm : ∀ x : X, ∀ ε > 0, ∃ v ∈ V, ‖x‖ - ε ≤ ‖v x‖)
    (hseq : ∀ u : ℕ → StrongDual 𝕜 X, (∀ n, u n ∈ V) →
      ∃ (φ : ℕ → ℕ) (f : StrongDual 𝕜 X), StrictMono φ ∧ WeakTendsto 𝕜 (u ∘ φ) f) :
    IsReflexive 𝕜 X := by
  set V' := V ∪ ((RCLike.I : 𝕜) • ·) '' V
  have hV'₁ : ∀ v ∈ V', ‖v‖ ≤ 1 := by
    rintro _ (hv | ⟨v, hv, rfl⟩)
    · exact hV₁ _ hv
    · calc ‖(RCLike.I : 𝕜) • v‖ = ‖(RCLike.I : 𝕜)‖ * ‖v‖ := norm_smul _ _
        _ ≤ 1 * 1 := by gcongr; exacts [norm_I_le_one, hV₁ v hv]
        _ = 1 := one_mul 1
  have hV'seq := weakSeqCompact_union_smul hseq (RCLike.I : 𝕜)
  refine isReflexive_of_isCompact (K := closure (WeakDual.toStrongDual ⁻¹' V'))
    (isCompact_closure_preimage hV'₁) (fun k hk => norm_le_one_of_mem_closure hV'₁ hk)
    (isSeparable_image_closure hV'₁ hV'seq (hVc.union (hVc.image _)))
    (continuousOn_closure hV'₁ hV'seq) fun x ε hε => ?_
  obtain ⟨v, hv, hvx⟩ := exists_two_mul_abs_re_le hnorm x hε
  exact ⟨StrongDual.toWeakDual v, subset_closure hv, hvx⟩
end NormAttainment
end

theorem OMA.solution : OMA.R_mo_232291_R1_H1_R1.H4 := by
  intro X _ _ _ _ V hVc hV₁ hnorm hseq
  exact NormAttainment.isReflexive_of_norming_of_weakSeqCompact (𝕜 := ℝ) V hVc hV₁ hnorm hseq
