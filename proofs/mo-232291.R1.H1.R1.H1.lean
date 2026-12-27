import OMAReductions.R_mo_232291_R1_H1_R1
import Mathlib

/-!
# mo-232291.R1.H1.R1.H1 — Renorming theorem for norm-attaining operators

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
- Applied 18 minor Mathlib 4.33.1 API renamings (`continuous_subtype_val`, `WeakBilin.eval_continuous`, `UniformEquiv.isUniformEmbedding`, etc.).
- Added standalone wrapper proving `H1`.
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
variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
abbrev L2 (𝕜 : Type*) [RCLike 𝕜] : Type _ := lp (fun _ : ℕ => 𝕜) 2
variable (𝕜 X) in
theorem exists_separating_seq [TopologicalSpace.SeparableSpace X] :
    ∃ f : ℕ → StrongDual 𝕜 X, (∀ n, ‖f n‖ ≤ 1) ∧ ∀ x, (∀ n, f n x = 0) → x = 0 := by
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq X
  choose f hf1 hfu using fun n => exists_dual_vector'' 𝕜 (u n)
  refine ⟨f, hf1, fun x hx => ?_⟩
  by_contra hx0
  have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
  obtain ⟨n, hn⟩ := hu.exists_dist_lt x (show 0 < ‖x‖ / 3 by positivity)
  rw [dist_eq_norm] at hn
  have h1 : ‖f n (u n)‖ = ‖u n‖ := by rw [hfu n, RCLike.norm_ofReal, abs_norm]
  have h2 : ‖f n (x - u n)‖ ≤ ‖x - u n‖ := by
    calc ‖f n (x - u n)‖ ≤ ‖f n‖ * ‖x - u n‖ := (f n).le_opNorm _
      _ ≤ 1 * ‖x - u n‖ := mul_le_mul_of_nonneg_right (hf1 n) (norm_nonneg _)
      _ = ‖x - u n‖ := one_mul _
  have h3 : f n (u n) = -f n (x - u n) := by rw [map_sub, hx n]; ring
  have h4 : ‖u n‖ ≤ ‖x - u n‖ := by rw [← h1, h3, norm_neg]; exact h2
  have h5 : ‖x‖ ≤ ‖x - u n‖ + ‖u n‖ := by
    calc ‖x‖ = ‖(x - u n) + u n‖ := by rw [sub_add_cancel]
      _ ≤ ‖x - u n‖ + ‖u n‖ := norm_add_le _ _
  linarith
namespace Emb
variable (f : ℕ → StrongDual 𝕜 X)
def term (n : ℕ) : X →L[𝕜] L2 𝕜 :=
  (((1 / 2 : ℝ) ^ n : ℝ) : 𝕜) •
    (ContinuousLinearMap.toSpanSingleton 𝕜 (lp.single 2 n (1 : 𝕜))).comp (f n)
theorem term_apply (n : ℕ) (x : X) :
    term f n x = ((((1 / 2 : ℝ) ^ n : ℝ) : 𝕜) * f n x) • lp.single 2 n (1 : 𝕜) := by
  rw [term, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, smul_smul]
theorem norm_term_le (hf : ∀ n, ‖f n‖ ≤ 1) (n : ℕ) : ‖term f n‖ ≤ (1 / 2 : ℝ) ^ n := by
  have h1 : ‖ContinuousLinearMap.toSpanSingleton 𝕜
      (lp.single (E := fun _ : ℕ => 𝕜) 2 n (1 : 𝕜))‖ = 1 := by
    rw [ContinuousLinearMap.norm_toSpanSingleton, lp.norm_single (by norm_num), norm_one]
  have h2 : ‖(ContinuousLinearMap.toSpanSingleton 𝕜
      (lp.single (E := fun _ : ℕ => 𝕜) 2 n (1 : 𝕜))).comp (f n)‖ ≤ 1 :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (by rw [h1, one_mul]; exact hf n)
  rw [term, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) h2
theorem summable_term (hf : ∀ n, ‖f n‖ ≤ 1) : Summable (term f) :=
  Summable.of_norm_bounded summable_geometric_two (norm_term_le f hf)
theorem isCompactOperator_term (n : ℕ) : IsCompactOperator (term f n) := by
  have h : IsCompactOperator ((ContinuousLinearMap.toSpanSingleton 𝕜
      (lp.single (E := fun _ : ℕ => 𝕜) 2 n (1 : 𝕜))) ∘ (f n)) :=
    (isCompactOperator_of_locallyCompactSpace_dom (f n)).clm_comp _
  exact h.smul ((((1 / 2 : ℝ) ^ n : ℝ) : 𝕜))
def emb : X →L[𝕜] L2 𝕜 := ∑' n, term f n
theorem isCompactOperator_emb (hf : ∀ n, ‖f n‖ ≤ 1) : IsCompactOperator (emb f) := by
  refine isCompactOperator_of_tendsto (summable_term f hf).hasSum.tendsto_sum_nat
    (Eventually.of_forall fun N => ?_)
  induction N with
  | zero =>
    rw [Finset.sum_range_zero]
    exact isCompactOperator_zero
  | succ N ih =>
    rw [Finset.sum_range_succ]
    exact ih.add (isCompactOperator_term f N)
theorem emb_apply_coord (hf : ∀ n, ‖f n‖ ≤ 1) (x : X) (m : ℕ) :
    (emb f x : ℕ → 𝕜) m = (((1 / 2 : ℝ) ^ m : ℝ) : 𝕜) * f m x := by
  set Φ : (X →L[𝕜] L2 𝕜) →L[𝕜] 𝕜 :=
    (lp.evalCLM 𝕜 (fun _ : ℕ => 𝕜) 2 m).comp (ContinuousLinearMap.apply 𝕜 (L2 𝕜) x) with hΦ
  have hΦapp : ∀ A : X →L[𝕜] L2 𝕜, Φ A = (A x : ℕ → 𝕜) m := fun A => rfl
  have h1 := Φ.hasSum (summable_term f hf).hasSum
  have h2 : HasSum (fun n => Φ (term f n)) ((((1 / 2 : ℝ) ^ m : ℝ) : 𝕜) * f m x) := by
    convert hasSum_ite_eq m ((((1 / 2 : ℝ) ^ m : ℝ) : 𝕜) * f m x) using 1
    funext n
    rw [hΦapp, term_apply, lp.coeFn_smul, Pi.smul_apply, lp.single_apply, smul_eq_mul]
    rcases eq_or_ne n m with rfl | h
    · simp
    · simp [h, Ne.symm h]
  rw [← hΦapp]
  exact h1.unique h2
theorem injective_emb (hf : ∀ n, ‖f n‖ ≤ 1) (hsep : ∀ x, (∀ n, f n x = 0) → x = 0) :
    Function.Injective (emb f) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  refine hsep x fun n => ?_
  have h := emb_apply_coord f hf x n
  rw [hx] at h
  have h0 : ((0 : L2 𝕜) : ℕ → 𝕜) n = 0 := rfl
  rw [h0] at h
  have hc : (((1 / 2 : ℝ) ^ n : ℝ) : 𝕜) ≠ 0 := by
    rw [Ne, RCLike.ofReal_eq_zero]
    positivity
  exact (mul_eq_zero.1 h.symm).resolve_left hc
end Emb
variable (𝕜 X) in
theorem exists_compact_injective_l2 [TopologicalSpace.SeparableSpace X] :
    ∃ J : X →L[𝕜] L2 𝕜, IsCompactOperator J ∧ Function.Injective J := by
  obtain ⟨f, hf, hsep⟩ := exists_separating_seq 𝕜 X
  exact ⟨Emb.emb f, Emb.isCompactOperator_emb f hf, Emb.injective_emb f hf hsep⟩
example : InnerProductSpace 𝕜 (L2 𝕜) := inferInstance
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
open Filter Topology
namespace NormAttainment
structure EquivNorm (𝕜 : Type*) [RCLike 𝕜] (E : Type*) [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] where
  toSeminorm : Seminorm 𝕜 E
  exists_bounds' : ∃ c C : ℝ, 0 < c ∧ ∀ x, c * ‖x‖ ≤ toSeminorm x ∧ toSeminorm x ≤ C * ‖x‖
namespace EquivNorm
variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
instance : FunLike (EquivNorm 𝕜 E) E ℝ where
  coe N := N.toSeminorm
  coe_injective N M h := by
    cases N; cases M; congr; exact DFunLike.coe_injective h
instance : SeminormClass (EquivNorm 𝕜 E) 𝕜 E where
  map_zero N := map_zero N.toSeminorm
  map_add_le_add N := map_add_le_add N.toSeminorm
  map_neg_eq_map N := map_neg_eq_map N.toSeminorm
  map_smul_eq_mul N := map_smul_eq_mul N.toSeminorm
theorem ext {N M : EquivNorm 𝕜 E} (h : ∀ x, N x = M x) : N = M := DFunLike.ext _ _ h
@[simp] theorem coe_toSeminorm (N : EquivNorm 𝕜 E) : ⇑N.toSeminorm = N := rfl
def ofBounds (p : Seminorm 𝕜 E) (c C : ℝ) (hc : 0 < c) (h₁ : ∀ x, c * ‖x‖ ≤ p x)
    (h₂ : ∀ x, p x ≤ C * ‖x‖) : EquivNorm 𝕜 E :=
  ⟨p, c, C, hc, fun x => ⟨h₁ x, h₂ x⟩⟩
@[simp] theorem ofBounds_apply (p : Seminorm 𝕜 E) (c C : ℝ) (hc : 0 < c)
    (h₁ : ∀ x, c * ‖x‖ ≤ p x) (h₂ : ∀ x, p x ≤ C * ‖x‖) (x : E) :
    ofBounds p c C hc h₁ h₂ x = p x := rfl
variable (𝕜 E) in
def ref : EquivNorm 𝕜 E :=
  ofBounds (normSeminorm 𝕜 E) 1 1 one_pos (fun x => by simp) (fun x => by simp)
@[simp] theorem ref_apply (x : E) : ref 𝕜 E x = ‖x‖ := rfl
variable (N : EquivNorm 𝕜 E)
def lower : ℝ := N.exists_bounds'.choose
def upper : ℝ := max 1 N.exists_bounds'.choose_spec.choose
theorem lower_pos : 0 < N.lower := N.exists_bounds'.choose_spec.choose_spec.1
theorem upper_pos : 0 < N.upper := lt_of_lt_of_le one_pos (le_max_left _ _)
theorem lower_mul_le (x : E) : N.lower * ‖x‖ ≤ N x :=
  (N.exists_bounds'.choose_spec.choose_spec.2 x).1
theorem le_upper_mul (x : E) : N x ≤ N.upper * ‖x‖ :=
  (N.exists_bounds'.choose_spec.choose_spec.2 x).2.trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg x))
theorem norm_le_mul (x : E) : ‖x‖ ≤ N.lower⁻¹ * N x := by
  rw [le_inv_mul_iff₀ N.lower_pos]
  exact N.lower_mul_le x
theorem nonneg (x : E) : 0 ≤ N x := apply_nonneg N x
theorem eq_zero_iff {x : E} : N x = 0 ↔ x = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, map_zero]⟩
  have := N.lower_mul_le x
  rw [h] at this
  exact norm_eq_zero.1 (le_antisymm (nonpos_of_mul_nonpos_right this N.lower_pos)
    (norm_nonneg x))
theorem pos_of_ne_zero {x : E} (hx : x ≠ 0) : 0 < N x :=
  lt_of_le_of_ne (N.nonneg x) (fun h => hx (N.eq_zero_iff.1 h.symm))
theorem apply_ofReal_smul {r : ℝ} (hr : 0 ≤ r) (x : E) : N ((r : 𝕜) • x) = r * N x := by
  rw [map_smul_eq_mul, RCLike.norm_ofReal, abs_of_nonneg hr]
theorem map_sub_rev (x y : E) : N (x - y) = N (y - x) := by
  rw [← map_neg_eq_map N, neg_sub]
theorem abs_sub_le (x y : E) : |N x - N y| ≤ N (x - y) := by
  rw [abs_sub_le_iff]
  constructor
  · simpa using map_add_le_add N (x - y) y
  · have := map_add_le_add N (y - x) x
    rw [sub_add_cancel, N.map_sub_rev] at this
    linarith
def Space (_N : EquivNorm 𝕜 E) : Type _ := E
instance : AddCommGroup N.Space := inferInstanceAs (AddCommGroup E)
instance : Module 𝕜 N.Space := inferInstanceAs (Module 𝕜 E)
def toAddGroupNorm : AddGroupNorm N.Space where
  toFun := N
  map_zero' := map_zero N
  add_le' := map_add_le_add N
  neg' := map_neg_eq_map N
  eq_zero_of_map_eq_zero' _ h := N.eq_zero_iff.1 h
instance : NormedAddCommGroup N.Space := N.toAddGroupNorm.toNormedAddCommGroup
instance : NormedSpace 𝕜 N.Space where
  norm_smul_le a x := (map_smul_eq_mul N a x).le
def equivₗ : E ≃ₗ[𝕜] N.Space where
  toFun x := x
  invFun x := x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
def equiv : E ≃L[𝕜] N.Space :=
  N.equivₗ.toContinuousLinearEquivOfBounds N.upper N.lower⁻¹ (fun x => N.le_upper_mul x)
    (fun x => N.norm_le_mul x)
@[simp] theorem norm_equiv (x : E) : ‖N.equiv x‖ = N x := rfl
@[simp] theorem apply_equiv_symm (y : N.Space) : N (N.equiv.symm y) = ‖y‖ := rfl
@[simp] theorem equiv_symm_equiv (x : E) : N.equiv.symm (N.equiv x) = x := rfl
@[simp] theorem equiv_equiv_symm (y : N.Space) : N.equiv (N.equiv.symm y) = y := rfl
theorem continuous : Continuous N := continuous_norm.comp N.equiv.continuous
instance [CompleteSpace E] : CompleteSpace N.Space :=
  (completeSpace_congr (e := N.equiv.toEquiv)
    (UniformEquiv.isUniformEmbedding
      ⟨N.equiv.toEquiv, N.equiv.toContinuousLinearMap.uniformContinuous,
        N.equiv.symm.toContinuousLinearMap.uniformContinuous⟩)).mp inferInstance
theorem tendsto_zero_of_tendsto_zero {u : ℕ → E} (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun n => N (u n)) atTop (𝓝 0) := by
  have := (N.continuous.tendsto 0).comp hu
  rw [map_zero] at this
  exact this
theorem tendsto_of_tendsto {u : ℕ → E} {x : E} (hu : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun n => N (u n)) atTop (𝓝 (N x)) :=
  (N.continuous.tendsto x).comp hu
theorem le_of_weakTendsto {u : ℕ → E} {x : E} (h : WeakTendsto 𝕜 u x) {C : ℝ}
    (hC : ∀ᶠ n in atTop, N (u n) ≤ C) : N x ≤ C := by
  have h' : WeakTendsto 𝕜 (fun n => N.equiv (u n)) (N.equiv x) :=
    h.map N.equiv.toContinuousLinearMap
  exact h'.norm_le_of_eventually_le hC
theorem le_of_weakTendsto_of_tendsto {u : ℕ → E} {x : E} (h : WeakTendsto 𝕜 u x) {a : ℝ}
    (ha : Tendsto (fun n => N (u n)) atTop (𝓝 a)) : N x ≤ a := by
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  have : N x ≤ a + ε / 2 :=
    N.le_of_weakTendsto h ((ha.eventually (gt_mem_nhds (by linarith : a < a + ε / 2))).mono
      fun _ h => h.le)
  linarith
end EquivNorm
end NormAttainment
end
section
noncomputable section
open Filter Topology Real
namespace NormAttainment
theorem abs_log_sub_log_le_iff {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |log a - log b| ≤ t ↔ a ≤ exp t * b ∧ b ≤ exp t * a := by
  rw [abs_sub_le_iff]
  have h1 : log a - log b ≤ t ↔ a ≤ exp t * b := by
    rw [sub_le_iff_le_add, ← log_exp t, ← log_mul (exp_pos t).ne' hb.ne',
      log_le_log_iff ha (mul_pos (exp_pos t) hb), log_exp]
  have h2 : log b - log a ≤ t ↔ b ≤ exp t * a := by
    rw [sub_le_iff_le_add, ← log_exp t, ← log_mul (exp_pos t).ne' ha.ne',
      log_le_log_iff hb (mul_pos (exp_pos t) ha), log_exp]
  rw [h1, h2]
namespace EquivNorm
variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
theorem ratio_mem (N : EquivNorm 𝕜 E) {x : E} (hx : x ≠ 0) :
    N.lower ≤ N x / ‖x‖ ∧ N x / ‖x‖ ≤ N.upper := by
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  exact ⟨(le_div_iff₀ hn).2 (N.lower_mul_le x), (div_le_iff₀ hn).2 (N.le_upper_mul x)⟩
theorem ratio_pos (N : EquivNorm 𝕜 E) {x : E} (hx : x ≠ 0) : 0 < N x / ‖x‖ :=
  div_pos (N.pos_of_ne_zero hx) (norm_pos_iff.2 hx)
def logRatio (N : EquivNorm 𝕜 E) : BoundedContinuousFunction {x : E // x ≠ 0} ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => log (N x / ‖(x : E)‖))
    (by
      refine continuousOn_log.comp_continuous
        ((N.continuous.comp continuous_subtype_val).div
          (continuous_norm.comp continuous_subtype_val) fun x => norm_ne_zero_iff.2 x.2)
        fun x => ?_
      exact (N.ratio_pos x.2).ne')
    (max |log N.lower| |log N.upper|)
    (by
      intro x
      have h := N.ratio_mem x.2
      rw [Real.norm_eq_abs, abs_le]
      have h1 := log_le_log N.lower_pos h.1
      have h2 := log_le_log (N.ratio_pos x.2) h.2
      constructor
      · have := neg_abs_le (log N.lower)
        have := le_max_left |log N.lower| |log N.upper|
        linarith
      · have := le_abs_self (log N.upper)
        have := le_max_right |log N.lower| |log N.upper|
        linarith)
theorem logRatio_apply (N : EquivNorm 𝕜 E) (x : {x : E // x ≠ 0}) :
    N.logRatio x = log (N x / ‖(x : E)‖) := rfl
theorem logRatio_injective : Function.Injective (logRatio : EquivNorm 𝕜 E → _) := by
  intro N M h
  apply EquivNorm.ext; intro x
  by_cases hx : x = 0
  · simp [hx]
  have := congrArg (fun g => g ⟨x, hx⟩) h
  simp only [logRatio_apply] at this
  have h' := log_injOn_pos (Set.mem_Ioi.2 (N.ratio_pos hx)) (Set.mem_Ioi.2 (M.ratio_pos hx)) this
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  field_simp at h'
  exact h'
instance : MetricSpace (EquivNorm 𝕜 E) :=
  MetricSpace.induced logRatio logRatio_injective inferInstance
theorem dist_def (N M : EquivNorm 𝕜 E) : dist N M = dist N.logRatio M.logRatio := rfl
theorem isometry_logRatio : Isometry (logRatio : EquivNorm 𝕜 E → _) :=
  Isometry.of_dist_eq fun _ _ => rfl
theorem dist_le_iff {N M : EquivNorm 𝕜 E} {t : ℝ} (ht : 0 ≤ t) :
    dist N M ≤ t ↔ ∀ x, N x ≤ exp t * M x ∧ M x ≤ exp t * N x := by
  rw [dist_def, BoundedContinuousFunction.dist_le ht]
  constructor
  · intro h x
    by_cases hx : x = 0
    · simp [hx]
    have := h ⟨x, hx⟩
    rw [Real.dist_eq, logRatio_apply, logRatio_apply,
      log_div (N.pos_of_ne_zero hx).ne' (norm_ne_zero_iff.2 hx),
      log_div (M.pos_of_ne_zero hx).ne' (norm_ne_zero_iff.2 hx), sub_sub_sub_cancel_right] at this
    exact (abs_log_sub_log_le_iff (N.pos_of_ne_zero hx) (M.pos_of_ne_zero hx)).1 this
  · intro h x
    rw [Real.dist_eq, logRatio_apply, logRatio_apply,
      log_div (N.pos_of_ne_zero x.2).ne' (norm_ne_zero_iff.2 x.2),
      log_div (M.pos_of_ne_zero x.2).ne' (norm_ne_zero_iff.2 x.2), sub_sub_sub_cancel_right]
    exact (abs_log_sub_log_le_iff (N.pos_of_ne_zero x.2) (M.pos_of_ne_zero x.2)).2 (h x)
theorem le_exp_dist_mul (N M : EquivNorm 𝕜 E) (x : E) : N x ≤ exp (dist N M) * M x :=
  ((dist_le_iff dist_nonneg).1 le_rfl x).1
theorem le_exp_mul_of_dist_le {N M : EquivNorm 𝕜 E} {t : ℝ} (h : dist N M ≤ t) (x : E) :
    N x ≤ exp t * M x :=
  (N.le_exp_dist_mul M x).trans
    (mul_le_mul_of_nonneg_right (exp_le_exp.2 h) (M.nonneg x))
theorem le_exp_mul_of_dist_le' {N M : EquivNorm 𝕜 E} {t : ℝ} (h : dist N M ≤ t) (x : E) :
    M x ≤ exp t * N x :=
  le_exp_mul_of_dist_le (by rwa [dist_comm]) x
theorem le_exp_mul_of_dist_lt {N M : EquivNorm 𝕜 E} {t : ℝ} (h : dist N M < t) (x : E) :
    N x ≤ exp t * M x :=
  le_exp_mul_of_dist_le h.le x
theorem le_exp_mul_of_dist_lt' {N M : EquivNorm 𝕜 E} {t : ℝ} (h : dist N M < t) (x : E) :
    M x ≤ exp t * N x :=
  le_exp_mul_of_dist_le' h.le x
theorem dist_le_log_of_le {N M : EquivNorm 𝕜 E} {K : ℝ} (hK : 1 ≤ K) (h₁ : ∀ x, M x ≤ N x)
    (h₂ : ∀ x, N x ≤ K * M x) : dist N M ≤ log K := by
  have hK0 : 0 < K := lt_of_lt_of_le one_pos hK
  rw [dist_le_iff (log_nonneg hK), exp_log hK0]
  intro x
  refine ⟨h₂ x, (h₁ x).trans ?_⟩
  exact le_mul_of_one_le_left (N.nonneg x) hK
theorem isClosed_range_logRatio : IsClosed (Set.range (logRatio : EquivNorm 𝕜 E → _)) := by
  classical
  refine isClosed_of_closure_subset fun g hg => ?_
  obtain ⟨Ns, hNs, hlim⟩ := mem_closure_iff_seq_limit.1 hg
  choose N hN using hNs
  set p : E → ℝ := fun x => if hx : x = 0 then 0 else ‖x‖ * exp (g ⟨x, hx⟩) with hp
  have hpt : ∀ x, Tendsto (fun n => N n x) atTop (𝓝 (p x)) := by
    intro x
    by_cases hx : x = 0
    · simp [hp, hx]
    have h1 : Tendsto (fun n => Ns n ⟨x, hx⟩) atTop (𝓝 (g ⟨x, hx⟩)) :=
      ((BoundedContinuousFunction.lipschitz_eval_const
        (⟨x, hx⟩ : {x : E // x ≠ 0})).continuous.tendsto g).comp hlim
    have h2 : Tendsto (fun n => ‖x‖ * exp (Ns n ⟨x, hx⟩)) atTop (𝓝 (‖x‖ * exp (g ⟨x, hx⟩))) :=
      ((continuous_exp.tendsto _).comp h1).const_mul _
    have h3 : ∀ n, ‖x‖ * exp (Ns n ⟨x, hx⟩) = N n x := by
      intro n
      rw [← hN n, logRatio_apply, exp_log ((N n).ratio_pos hx)]
      field_simp
    simp only [h3] at h2
    simpa [hp, hx] using h2
  have hadd : ∀ x y, p (x + y) ≤ p x + p y := fun x y =>
    le_of_tendsto_of_tendsto' (hpt (x + y)) ((hpt x).add (hpt y))
      fun n => map_add_le_add (N n) x y
  have hsmul : ∀ (a : 𝕜) (x : E), p (a • x) = ‖a‖ * p x := fun a x =>
    tendsto_nhds_unique (hpt (a • x)) (by
      simpa only [map_smul_eq_mul] using (hpt x).const_mul ‖a‖)
  let P : Seminorm 𝕜 E := Seminorm.of p hadd hsmul
  have hP : ∀ x, P x = p x := fun x => rfl
  have hbound : ∀ x (hx : x ≠ 0), |g ⟨x, hx⟩| ≤ ‖g‖ := fun x hx => by
    simpa [Real.norm_eq_abs] using g.norm_coe_le_norm ⟨x, hx⟩
  have hlow : ∀ x, exp (-‖g‖) * ‖x‖ ≤ P x := by
    intro x
    by_cases hx : x = 0
    · simp [P, hp, hx]
    rw [hP]
    simp only [hp, hx, dite_false]
    rw [mul_comm]
    have h1 := neg_abs_le (g ⟨x, hx⟩)
    have h2 := hbound x hx
    have h3 : -‖g‖ ≤ g ⟨x, hx⟩ := by linarith
    exact mul_le_mul_of_nonneg_left (exp_le_exp.2 h3) (norm_nonneg x)
  have hup : ∀ x, P x ≤ exp ‖g‖ * ‖x‖ := by
    intro x
    by_cases hx : x = 0
    · simp [P, hp, hx]
    rw [hP]
    simp only [hp, hx, dite_false]
    have h1 := le_abs_self (g ⟨x, hx⟩)
    have h2 := hbound x hx
    have h3 : g ⟨x, hx⟩ ≤ ‖g‖ := by linarith
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (exp_le_exp.2 h3) (norm_nonneg x)
  refine ⟨ofBounds P _ _ (exp_pos _) hlow hup, ?_⟩
  ext x
  rw [logRatio_apply, ofBounds_apply, hP]
  simp only [hp, x.2, dite_false]
  have hn : ‖(x : E)‖ ≠ 0 := norm_ne_zero_iff.2 x.2
  rw [mul_div_assoc, mul_div_cancel₀ _ hn, log_exp]
instance : CompleteSpace (EquivNorm 𝕜 E) :=
  (completeSpace_iff_isComplete_range isometry_logRatio.isUniformInducing).2
    isClosed_range_logRatio.isComplete
example : BaireSpace (EquivNorm 𝕜 E) := inferInstance
theorem le_two_mul_of_dist_ref_lt_log_two {N : EquivNorm 𝕜 E} (h : dist N (ref 𝕜 E) < log 2)
    (x : E) : N x ≤ 2 * ‖x‖ ∧ ‖x‖ ≤ 2 * N x := by
  have h1 := le_exp_mul_of_dist_lt h x
  have h2 := le_exp_mul_of_dist_lt' h x
  rw [exp_log two_pos, ref_apply] at h1 h2
  exact ⟨h1, h2⟩
end EquivNorm
end NormAttainment
end
section
noncomputable section
open Filter Topology Real
namespace NormAttainment
namespace EquivNorm
variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable (N : EquivNorm 𝕜 E)
def dualEquiv : StrongDual 𝕜 E ≃L[𝕜] StrongDual 𝕜 N.Space :=
  N.equiv.arrowCongr (ContinuousLinearEquiv.refl 𝕜 𝕜)
@[simp] theorem dualEquiv_apply (f : StrongDual 𝕜 E) (y : N.Space) :
    N.dualEquiv f y = f (N.equiv.symm y) := rfl
theorem norm_dualEquiv_le (f : StrongDual 𝕜 E) : ‖N.dualEquiv f‖ ≤ N.lower⁻¹ * ‖f‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (inv_nonneg.2 N.lower_pos.le) (norm_nonneg f)) fun y => ?_
  show ‖f (N.equiv.symm y)‖ ≤ _
  calc ‖f (N.equiv.symm y)‖ ≤ ‖f‖ * ‖N.equiv.symm y‖ := f.le_opNorm _
    _ ≤ ‖f‖ * (N.lower⁻¹ * N (N.equiv.symm y)) :=
      mul_le_mul_of_nonneg_left (N.norm_le_mul _) (norm_nonneg _)
    _ = N.lower⁻¹ * ‖f‖ * ‖y‖ := by rw [apply_equiv_symm]; ring
theorem norm_apply_le_norm_dualEquiv_mul (f : StrongDual 𝕜 E) (x : E) :
    ‖f x‖ ≤ ‖N.dualEquiv f‖ * N x := by
  have := (N.dualEquiv f).le_opNorm (N.equiv x)
  simpa using this
theorem inv_upper_mul_le_norm_dualEquiv (f : StrongDual 𝕜 E) :
    N.upper⁻¹ * ‖f‖ ≤ ‖N.dualEquiv f‖ := by
  rw [inv_mul_le_iff₀ N.upper_pos]
  refine ContinuousLinearMap.opNorm_le_bound _ (by have := N.upper_pos; positivity) fun x => ?_
  calc ‖f x‖ ≤ ‖N.dualEquiv f‖ * N x := N.norm_apply_le_norm_dualEquiv_mul f x
    _ ≤ ‖N.dualEquiv f‖ * (N.upper * ‖x‖) :=
      mul_le_mul_of_nonneg_left (N.le_upper_mul x) (norm_nonneg _)
    _ = N.upper * ‖N.dualEquiv f‖ * ‖x‖ := by ring
def dual : EquivNorm 𝕜 (StrongDual 𝕜 E) :=
  ofBounds ((normSeminorm 𝕜 (StrongDual 𝕜 N.Space)).comp N.dualEquiv.toLinearMap)
    N.upper⁻¹ N.lower⁻¹ (inv_pos.2 N.upper_pos)
    (fun f => N.inv_upper_mul_le_norm_dualEquiv f) (fun f => N.norm_dualEquiv_le f)
theorem dual_apply (f : StrongDual 𝕜 E) : N.dual f = ‖N.dualEquiv f‖ := rfl
theorem norm_apply_le_dual_mul (f : StrongDual 𝕜 E) (x : E) : ‖f x‖ ≤ N.dual f * N x :=
  N.norm_apply_le_norm_dualEquiv_mul f x
theorem dual_le {f : StrongDual 𝕜 E} {c : ℝ} (hc : 0 ≤ c) (h : ∀ x, ‖f x‖ ≤ c * N x) :
    N.dual f ≤ c :=
  ContinuousLinearMap.opNorm_le_bound _ hc fun y => by
    show ‖f (N.equiv.symm y)‖ ≤ _
    simpa using h (N.equiv.symm y)
theorem dual_le_iff {f : StrongDual 𝕜 E} {c : ℝ} (hc : 0 ≤ c) :
    N.dual f ≤ c ↔ ∀ x, ‖f x‖ ≤ c * N x :=
  ⟨fun h x => (N.norm_apply_le_dual_mul f x).trans
    (mul_le_mul_of_nonneg_right h (N.nonneg x)), N.dual_le hc⟩
theorem exists_dual_le_one (x : E) : ∃ f : StrongDual 𝕜 E, N.dual f ≤ 1 ∧ f x = N x := by
  obtain ⟨g, hg, hgx⟩ := exists_dual_vector'' 𝕜 (N.equiv x)
  refine ⟨N.dualEquiv.symm g, ?_, ?_⟩
  · rw [dual_apply, ContinuousLinearEquiv.apply_symm_apply]
    exact hg
  · rw [norm_equiv] at hgx
    exact hgx
theorem exists_dual_eq_one {x : E} (hx : x ≠ 0) :
    ∃ f : StrongDual 𝕜 E, N.dual f = 1 ∧ f x = N x := by
  obtain ⟨f, hf, hfx⟩ := N.exists_dual_le_one x
  refine ⟨f, le_antisymm hf ?_, hfx⟩
  have h := N.norm_apply_le_dual_mul f x
  rw [hfx, RCLike.norm_ofReal, abs_of_nonneg (N.nonneg x)] at h
  have hpos := N.pos_of_ne_zero hx
  nlinarith
theorem dual_dual_apply (x : E) :
    N.dual.dual (NormedSpace.inclusionInDoubleDual 𝕜 E x) = N x := by
  apply le_antisymm
  · refine N.dual.dual_le (N.nonneg x) fun f => ?_
    rw [NormedSpace.dual_def, mul_comm]
    exact N.norm_apply_le_dual_mul f x
  · obtain ⟨f, hf, hfx⟩ := N.exists_dual_le_one x
    have h := N.dual.norm_apply_le_dual_mul (NormedSpace.inclusionInDoubleDual 𝕜 E x) f
    rw [NormedSpace.dual_def, hfx, RCLike.norm_ofReal, abs_of_nonneg (N.nonneg x)] at h
    calc N x ≤ N.dual.dual _ * N.dual f := h
      _ ≤ N.dual.dual _ * 1 := mul_le_mul_of_nonneg_left hf (apply_nonneg _ _)
      _ = _ := mul_one _
theorem dual_le_of_le {N M : EquivNorm 𝕜 E} {K : ℝ} (hK : 0 ≤ K) (h : ∀ x, N x ≤ K * M x)
    (f : StrongDual 𝕜 E) : M.dual f ≤ K * N.dual f :=
  M.dual_le (mul_nonneg hK (apply_nonneg _ _)) fun x =>
    calc ‖f x‖ ≤ N.dual f * N x := N.norm_apply_le_dual_mul f x
      _ ≤ N.dual f * (K * M x) := mul_le_mul_of_nonneg_left (h x) (apply_nonneg _ _)
      _ = K * N.dual f * M x := by ring
theorem dist_dual_le (N M : EquivNorm 𝕜 E) : dist N.dual M.dual ≤ dist N M := by
  rw [dist_le_iff dist_nonneg]
  intro f
  exact ⟨dual_le_of_le (exp_pos _).le (fun x => le_exp_mul_of_dist_le' le_rfl x) f,
    dual_le_of_le (exp_pos _).le (fun x => le_exp_mul_of_dist_le le_rfl x) f⟩
theorem dist_dual (N M : EquivNorm 𝕜 E) : dist N.dual M.dual = dist N M := by
  refine le_antisymm (dist_dual_le N M) ?_
  have h := dist_dual_le N.dual M.dual
  rw [dist_le_iff dist_nonneg]
  intro x
  have h1 := le_exp_mul_of_dist_le h (NormedSpace.inclusionInDoubleDual 𝕜 E x)
  have h2 := le_exp_mul_of_dist_le' h (NormedSpace.inclusionInDoubleDual 𝕜 E x)
  rw [dual_dual_apply, dual_dual_apply] at h1 h2
  exact ⟨h1, h2⟩
def predual (Q : EquivNorm 𝕜 (StrongDual 𝕜 E)) : EquivNorm 𝕜 E :=
  ofBounds (Q.dual.toSeminorm.comp (NormedSpace.inclusionInDoubleDual 𝕜 E).toLinearMap)
    Q.dual.lower Q.dual.upper Q.dual.lower_pos
    (fun x => by
      have h := Q.dual.lower_mul_le (NormedSpace.inclusionInDoubleDual 𝕜 E x)
      have h' : ‖NormedSpace.inclusionInDoubleDual 𝕜 E x‖ = ‖x‖ :=
        (NormedSpace.inclusionInDoubleDualLi (E := E) 𝕜).norm_map x
      rw [h'] at h
      exact h)
    (fun x => by
      have h := Q.dual.le_upper_mul (NormedSpace.inclusionInDoubleDual 𝕜 E x)
      have h' : ‖NormedSpace.inclusionInDoubleDual 𝕜 E x‖ = ‖x‖ :=
        (NormedSpace.inclusionInDoubleDualLi (E := E) 𝕜).norm_map x
      rw [h'] at h
      exact h)
theorem predual_apply (Q : EquivNorm 𝕜 (StrongDual 𝕜 E)) (x : E) :
    Q.predual x = Q.dual (NormedSpace.inclusionInDoubleDual 𝕜 E x) := rfl
@[simp] theorem dual_predual : N.dual.predual = N := by
  apply EquivNorm.ext; intro x
  rw [predual_apply, dual_dual_apply]
theorem predual_dual (hE : IsReflexive 𝕜 E) (Q : EquivNorm 𝕜 (StrongDual 𝕜 E)) :
    Q.predual.dual = Q := by
  apply EquivNorm.ext; intro f
  apply le_antisymm
  · refine Q.predual.dual_le (Q.nonneg f) fun x => ?_
    rw [predual_apply, mul_comm]
    have h := Q.norm_apply_le_dual_mul (NormedSpace.inclusionInDoubleDual 𝕜 E x) f
    rw [NormedSpace.dual_def] at h
    exact h
  · obtain ⟨Φ, hΦ, hΦf⟩ := Q.exists_dual_le_one f
    obtain ⟨x, rfl⟩ := hE Φ
    have h := Q.predual.norm_apply_le_dual_mul f x
    rw [← NormedSpace.dual_def 𝕜 E x f, hΦf, RCLike.norm_ofReal, abs_of_nonneg (Q.nonneg f)] at h
    calc Q f ≤ Q.predual.dual f * Q.predual x := h
      _ ≤ Q.predual.dual f * 1 :=
        mul_le_mul_of_nonneg_left (by rw [predual_apply]; exact hΦ) (apply_nonneg _ _)
      _ = _ := mul_one _
theorem dual_surjective (hE : IsReflexive 𝕜 E) :
    Function.Surjective (dual : EquivNorm 𝕜 E → EquivNorm 𝕜 (StrongDual 𝕜 E)) :=
  fun Q => ⟨Q.predual, predual_dual hE Q⟩
theorem dist_predual (hE : IsReflexive 𝕜 E) (Q Q' : EquivNorm 𝕜 (StrongDual 𝕜 E)) :
    dist Q.predual Q'.predual = dist Q Q' := by
  rw [← dist_dual, predual_dual hE, predual_dual hE]
def conj : (E →L[𝕜] E) ≃A[𝕜] (N.Space →L[𝕜] N.Space) :=
  N.equiv.conjContinuousAlgEquiv
@[simp] theorem conj_apply_apply (T : E →L[𝕜] E) (y : N.Space) :
    N.conj T y = N.equiv (T (N.equiv.symm y)) := rfl
theorem conj_apply_equiv (T : E →L[𝕜] E) (x : E) : N.conj T (N.equiv x) = N.equiv (T x) := rfl
def opNorm (T : E →L[𝕜] E) : ℝ := ‖N.conj T‖
theorem opNorm_def (T : E →L[𝕜] E) : N.opNorm T = ‖N.conj T‖ := rfl
theorem opNorm_nonneg (T : E →L[𝕜] E) : 0 ≤ N.opNorm T := norm_nonneg _
theorem le_opNorm (T : E →L[𝕜] E) (x : E) : N (T x) ≤ N.opNorm T * N x :=
  (N.conj T).le_opNorm (N.equiv x)
theorem opNorm_le {T : E →L[𝕜] E} {c : ℝ} (hc : 0 ≤ c) (h : ∀ x, N (T x) ≤ c * N x) :
    N.opNorm T ≤ c :=
  ContinuousLinearMap.opNorm_le_bound _ hc fun y => h (N.equiv.symm y)
theorem opNorm_le_iff {T : E →L[𝕜] E} {c : ℝ} (hc : 0 ≤ c) :
    N.opNorm T ≤ c ↔ ∀ x, N (T x) ≤ c * N x :=
  ⟨fun h x => (N.le_opNorm T x).trans (mul_le_mul_of_nonneg_right h (N.nonneg x)),
    N.opNorm_le hc⟩
theorem opNorm_mul_le (S T : E →L[𝕜] E) : N.opNorm (S * T) ≤ N.opNorm S * N.opNorm T := by
  rw [opNorm_def, map_mul]
  exact norm_mul_le _ _
theorem opNorm_comp_le (S T : E →L[𝕜] E) : N.opNorm (S.comp T) ≤ N.opNorm S * N.opNorm T :=
  N.opNorm_mul_le S T
theorem opNorm_add_le (S T : E →L[𝕜] E) : N.opNorm (S + T) ≤ N.opNorm S + N.opNorm T := by
  rw [opNorm_def, map_add]
  exact norm_add_le _ _
theorem opNorm_sub_le (S T : E →L[𝕜] E) : N.opNorm (S - T) ≤ N.opNorm S + N.opNorm T := by
  rw [opNorm_def, map_sub]
  exact norm_sub_le _ _
theorem opNorm_smul (c : 𝕜) (T : E →L[𝕜] E) : N.opNorm (c • T) = ‖c‖ * N.opNorm T := by
  rw [opNorm_def, map_smul, norm_smul]
  rfl
theorem opNorm_one_le : N.opNorm (1 : E →L[𝕜] E) ≤ 1 := by
  rw [opNorm_def, map_one]
  exact ContinuousLinearMap.norm_id_le
theorem opNorm_pow_le_one {T : E →L[𝕜] E} (hT : N.opNorm T ≤ 1) (n : ℕ) :
    N.opNorm (T ^ n) ≤ 1 := by
  induction n with
  | zero => simpa using N.opNorm_one_le
  | succ n ih =>
    rw [pow_succ]
    calc N.opNorm (T ^ n * T) ≤ N.opNorm (T ^ n) * N.opNorm T := N.opNorm_mul_le _ _
      _ ≤ 1 * 1 := mul_le_mul ih hT (N.opNorm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
theorem norm_le_opNorm_mul (T : E →L[𝕜] E) : ‖T‖ ≤ N.upper * N.lower⁻¹ * N.opNorm T := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (by have := N.upper_pos; have := N.lower_pos; have := N.opNorm_nonneg T; positivity)
    fun x => ?_
  calc ‖T x‖ ≤ N.lower⁻¹ * N (T x) := N.norm_le_mul _
    _ ≤ N.lower⁻¹ * (N.opNorm T * N x) :=
      mul_le_mul_of_nonneg_left (N.le_opNorm T x) (inv_nonneg.2 N.lower_pos.le)
    _ ≤ N.lower⁻¹ * (N.opNorm T * (N.upper * ‖x‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (N.le_upper_mul x)
        (N.opNorm_nonneg T)) (inv_nonneg.2 N.lower_pos.le)
    _ = N.upper * N.lower⁻¹ * N.opNorm T * ‖x‖ := by ring
theorem opNorm_le_norm_mul (T : E →L[𝕜] E) : N.opNorm T ≤ N.upper * N.lower⁻¹ * ‖T‖ := by
  refine N.opNorm_le
    (by have := N.upper_pos; have := N.lower_pos; positivity) fun x => ?_
  calc N (T x) ≤ N.upper * ‖T x‖ := N.le_upper_mul _
    _ ≤ N.upper * (‖T‖ * ‖x‖) := mul_le_mul_of_nonneg_left (T.le_opNorm x) N.upper_pos.le
    _ ≤ N.upper * (‖T‖ * (N.lower⁻¹ * N x)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (N.norm_le_mul x) (norm_nonneg T))
        N.upper_pos.le
    _ = N.upper * N.lower⁻¹ * ‖T‖ * N x := by ring
theorem exists_lt_apply {T : E →L[𝕜] E} {r : ℝ} (hr : r < N.opNorm T) :
    ∃ x, N x ≤ 1 ∧ r < N (T x) := by
  by_contra h
  simp only [not_exists, not_and, not_lt] at h
  have hr0 : 0 ≤ r := by
    have := h 0 (by simp)
    simpa using this
  refine absurd (N.opNorm_le hr0 fun x => ?_) (not_le.2 hr)
  by_cases hx : x = 0
  · simp [hx]
  have hpos := N.pos_of_ne_zero hx
  have := h ((((N x)⁻¹ : ℝ) : 𝕜) • x) (by
    rw [map_smul_eq_mul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hpos),
      inv_mul_cancel₀ hpos.ne'])
  rw [map_smul, map_smul_eq_mul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hpos)] at this
  rw [inv_mul_le_iff₀ hpos] at this
  linarith
theorem dual_comp_le (f : StrongDual 𝕜 E) (T : E →L[𝕜] E) :
    N.dual (f.comp T) ≤ N.dual f * N.opNorm T :=
  N.dual_le (mul_nonneg (apply_nonneg _ _) (N.opNorm_nonneg T)) fun x =>
    calc ‖f (T x)‖ ≤ N.dual f * N (T x) := N.norm_apply_le_dual_mul f (T x)
      _ ≤ N.dual f * (N.opNorm T * N x) :=
        mul_le_mul_of_nonneg_left (N.le_opNorm T x) (apply_nonneg _ _)
      _ = N.dual f * N.opNorm T * N x := by ring
theorem exists_dual_comp_gt {T : E →L[𝕜] E} {r : ℝ} (hr : r < N.opNorm T) :
    ∃ f : StrongDual 𝕜 E, N.dual f ≤ 1 ∧ r < N.dual (f.comp T) := by
  obtain ⟨x, hx, hTx⟩ := N.exists_lt_apply hr
  obtain ⟨f, hf, hfx⟩ := N.exists_dual_le_one (T x)
  refine ⟨f, hf, lt_of_lt_of_le hTx ?_⟩
  have h := N.norm_apply_le_dual_mul (f.comp T) x
  rw [ContinuousLinearMap.comp_apply, hfx, RCLike.norm_ofReal,
    abs_of_nonneg (N.nonneg _)] at h
  calc N (T x) ≤ N.dual (f.comp T) * N x := h
    _ ≤ N.dual (f.comp T) * 1 := mul_le_mul_of_nonneg_left hx (apply_nonneg _ _)
    _ = _ := mul_one _
def IsAttaining (T : E →L[𝕜] E) : Prop := ∃ x, N x = 1 ∧ N (T x) = N.opNorm T
theorem isCompactOperator_conj {K : E →L[𝕜] E} (hK : IsCompactOperator K) :
    IsCompactOperator (N.conj K) := by
  have : ⇑(N.conj K) = ⇑(N.equiv : E →L[𝕜] N.Space) ∘ (K ∘ ⇑(N.equiv.symm :
      N.Space →L[𝕜] E)) := rfl
  rw [this]
  exact (hK.comp_clm _).clm_comp _
theorem conj_symm_apply_apply (T : N.Space →L[𝕜] N.Space) (x : E) :
    N.conj.symm T x = N.equiv.symm (T (N.equiv x)) := rfl
theorem opNorm_conj_symm (T : N.Space →L[𝕜] N.Space) : N.opNorm (N.conj.symm T) = ‖T‖ := by
  rw [opNorm_def]
  simp
theorem dual_le_of_weakStarTendsto {u : ℕ → StrongDual 𝕜 E} {f : StrongDual 𝕜 E}
    (h : WeakStarTendsto u f) {C : ℝ} (hC : ∀ᶠ n in atTop, N.dual (u n) ≤ C) :
    N.dual f ≤ C := by
  have hC0 : 0 ≤ C := by
    obtain ⟨n, hn⟩ := hC.exists
    exact (apply_nonneg _ _).trans hn
  refine N.dual_le hC0 fun x => ?_
  have h1 : Tendsto (fun n => ‖u n x‖) atTop (𝓝 ‖f x‖) := (h x).norm
  refine le_of_tendsto h1 (hC.mono fun n hn => ?_)
  exact (N.norm_apply_le_dual_mul (u n) x).trans (mul_le_mul_of_nonneg_right hn (N.nonneg x))
theorem dual_le_of_weakStarTendsto_of_tendsto {u : ℕ → StrongDual 𝕜 E} {f : StrongDual 𝕜 E}
    (h : WeakStarTendsto u f) {a : ℝ} (ha : Tendsto (fun n => N.dual (u n)) atTop (𝓝 a)) :
    N.dual f ≤ a := by
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  have : N.dual f ≤ a + ε / 2 :=
    N.dual_le_of_weakStarTendsto h
      ((ha.eventually (gt_mem_nhds (by linarith : a < a + ε / 2))).mono fun _ h => h.le)
  linarith
theorem exists_apply_eq_dual (hE : IsReflexive 𝕜 E) (f : StrongDual 𝕜 E) :
    ∃ x, N x ≤ 1 ∧ f x = N.dual f := by
  obtain ⟨Φ, hΦ, hΦf⟩ := N.dual.exists_dual_le_one f
  obtain ⟨x, rfl⟩ := hE Φ
  refine ⟨x, ?_, ?_⟩
  · rw [← dual_dual_apply]
    exact hΦ
  · rw [← NormedSpace.dual_def 𝕜 E x f]
    exact hΦf
end EquivNorm
end NormAttainment
end
section
noncomputable section
open Filter Topology Real
namespace NormAttainment
variable {𝕜 : Type*} [RCLike 𝕜]
structure IsSeqConv (𝕜 : Type*) [RCLike 𝕜] {E : Type*} [AddCommGroup E] [Module 𝕜 E]
    (conv : (ℕ → E) → E → Prop) : Prop where
  comp_strictMono : ∀ {u : ℕ → E} {x : E} {φ : ℕ → ℕ}, StrictMono φ → conv u x → conv (u ∘ φ) x
  smul : ∀ {u : ℕ → E} {x : E} (c : 𝕜), conv u x → conv (fun n => c • u n) (c • x)
def IsLSCAlong {E : Type*} (ν : E → ℝ) (conv : (ℕ → E) → E → Prop) : Prop :=
  ∀ (u : ℕ → E) (x : E) (a : ℝ), conv u x → Tendsto (fun n => ν (u n)) atTop (𝓝 a) → ν x ≤ a
def UKKAt {E : Type*} [Sub E] (ν : E → ℝ) (conv : (ℕ → E) → E → Prop) (s : ℝ) : Prop :=
  ∃ ρ > 0, ∀ (u : ℕ → E) (u₀ : E), conv u u₀ → (∀ n, ν (u n) ≤ 1) →
    (∀ n, s ≤ ν (u n - u₀)) → ν u₀ ≤ 1 - ρ
section General
variable {E : Type*} [AddCommGroup E] {ν : E → ℝ} {conv : (ℕ → E) → E → Prop}
theorem UKKAt.mono {s t : ℝ} (h : UKKAt ν conv s) (hst : s ≤ t) : UKKAt ν conv t := by
  obtain ⟨ρ, hρ, h⟩ := h
  exact ⟨ρ, hρ, fun u u₀ hu h1 h2 => h u u₀ hu h1 fun n => hst.trans (h2 n)⟩
theorem isUKK_iff_forall_ukkAt : IsUKK ν conv ↔ ∀ s > 0, UKKAt ν conv s := Iff.rfl
theorem isUKK_of_forall_nat (h : ∀ n : ℕ, UKKAt ν conv (1 / (n + 1))) : IsUKK ν conv := by
  intro s hs
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hs
  exact (h n).mono hn.le
end General
section Instances
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
theorem isSeqConv_weakTendsto : IsSeqConv 𝕜 (WeakTendsto 𝕜 : (ℕ → E) → E → Prop) where
  comp_strictMono hφ h := h.comp_strictMono hφ
  smul c h := h.const_smul c
theorem isSeqConv_weakStarTendsto :
    IsSeqConv 𝕜 (WeakStarTendsto : (ℕ → StrongDual 𝕜 E) → StrongDual 𝕜 E → Prop) where
  comp_strictMono hφ h := h.comp_strictMono hφ
  smul c h := h.const_smul c
theorem EquivNorm.isLSCAlong_weakTendsto (N : EquivNorm 𝕜 E) : IsLSCAlong N (WeakTendsto 𝕜) :=
  fun _ _ _ h ha => N.le_of_weakTendsto_of_tendsto h ha
theorem EquivNorm.isLSCAlong_dual (N : EquivNorm 𝕜 E) : IsLSCAlong N.dual WeakStarTendsto :=
  fun _ _ _ h ha => N.dual_le_of_weakStarTendsto_of_tendsto h ha
theorem EquivNorm.isLSCAlong_weakStarTendsto (hE : IsReflexive 𝕜 E)
    (Q : EquivNorm 𝕜 (StrongDual 𝕜 E)) : IsLSCAlong Q WeakStarTendsto := by
  have h := Q.predual.isLSCAlong_dual
  rwa [EquivNorm.predual_dual hE] at h
end Instances
theorem exists_pos_exp_le {K : ℝ} (hK : 1 < K) : ∃ t > 0, exp t ≤ K :=
  ⟨log K, log_pos hK, (exp_log (by linarith)).le⟩
namespace EquivNorm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
theorem UKKAt.nhds {N : EquivNorm 𝕜 E} {conv : (ℕ → E) → E → Prop} (hconv : IsSeqConv 𝕜 conv)
    {s : ℝ} (h : UKKAt N conv (s / 2)) :
    ∃ t > 0, ∀ M : EquivNorm 𝕜 E, dist M N < t → UKKAt M conv s := by
  obtain ⟨ρ, hρ, hN⟩ := h
  set ρ' := min ρ (1 / 2) with hρ'def
  have hρ'0 : 0 < ρ' := lt_min hρ (by norm_num)
  have hρ'1 : ρ' ≤ 1 / 2 := min_le_right _ _
  have hρ'ρ : ρ' ≤ ρ := min_le_left _ _
  have hK : 1 < min 2 ((1 - ρ' / 2) / (1 - ρ')) := by
    refine lt_min (by norm_num) ?_
    rw [lt_div_iff₀ (by linarith)]
    linarith
  obtain ⟨t₀, ht₀, hexp⟩ := exists_pos_exp_le hK
  refine ⟨t₀ / 2, by positivity, fun M hM => ⟨ρ' / 2, by positivity, fun u u₀ hu hu1 hus => ?_⟩⟩
  set t := t₀ / 2 with htdef
  have h2t : exp t * exp t = exp t₀ := by rw [← exp_add]; congr 1; ring
  have hNM : ∀ x, N x ≤ exp t * M x := fun x => le_exp_mul_of_dist_lt' hM x
  have hMN : ∀ x, M x ≤ exp t * N x := fun x => le_exp_mul_of_dist_lt hM x
  have het : 0 < exp (-t) := exp_pos _
  have hinv : exp (-t) * exp t = 1 := by rw [← exp_add]; simp
  set c : 𝕜 := ((exp (-t) : ℝ) : 𝕜)
  have key := hN (fun n => c • u n) (c • u₀) (hconv.smul c hu) (fun n => ?_) (fun n => ?_)
  · rw [N.apply_ofReal_smul het.le] at key
    have h1 : M u₀ ≤ exp t₀ * (1 - ρ) := by
      calc M u₀ ≤ exp t * N u₀ := hMN u₀
        _ = exp t * exp t * (exp (-t) * N u₀) := by
          rw [← mul_assoc, mul_assoc (exp t) (exp t) (exp (-t)), mul_comm (exp t) (exp (-t)),
            hinv, mul_one]
        _ ≤ exp t * exp t * (1 - ρ) :=
          mul_le_mul_of_nonneg_left key (by positivity)
        _ = exp t₀ * (1 - ρ) := by rw [h2t]
    have h2 : exp t₀ * (1 - ρ) ≤ exp t₀ * (1 - ρ') :=
      mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
    have h3 : exp t₀ * (1 - ρ') ≤ (1 - ρ' / 2) / (1 - ρ') * (1 - ρ') :=
      mul_le_mul_of_nonneg_right (hexp.trans (min_le_right _ _)) (by linarith)
    rw [div_mul_cancel₀ _ (by linarith)] at h3
    linarith
  · rw [N.apply_ofReal_smul het.le]
    calc exp (-t) * N (u n) ≤ exp (-t) * (exp t * M (u n)) :=
          mul_le_mul_of_nonneg_left (hNM _) het.le
      _ = M (u n) := by rw [← mul_assoc, hinv, one_mul]
      _ ≤ 1 := hu1 n
  · rw [← smul_sub, N.apply_ofReal_smul het.le]
    have h1 : M (u n - u₀) ≤ exp t * N (u n - u₀) := hMN _
    have h2 : s ≤ exp t * N (u n - u₀) := (hus n).trans h1
    have h3 : exp t₀ ≤ 2 := hexp.trans (min_le_left _ _)
    have h4 : s ≤ exp t * exp t * (exp (-t) * N (u n - u₀)) := by
      calc s ≤ exp t * N (u n - u₀) := h2
        _ = exp t * (exp (-t) * exp t) * N (u n - u₀) := by rw [hinv, mul_one]
        _ = exp t * exp t * (exp (-t) * N (u n - u₀)) := by ring
    rw [h2t] at h4
    have h5 : 0 ≤ exp (-t) * N (u n - u₀) := mul_nonneg het.le (N.nonneg _)
    nlinarith
theorem sqrt_add_sq_add_sq_le (a b c d : ℝ) :
    √((a + b) ^ 2 + (c + d) ^ 2) ≤ √(a ^ 2 + c ^ 2) + √(b ^ 2 + d ^ 2) := by
  rw [sqrt_le_left (by positivity)]
  have h1 := sq_sqrt (show 0 ≤ a ^ 2 + c ^ 2 by positivity)
  have h2 := sq_sqrt (show 0 ≤ b ^ 2 + d ^ 2 by positivity)
  have h3 : a * b + c * d ≤ √(a ^ 2 + c ^ 2) * √(b ^ 2 + d ^ 2) := by
    rw [← sqrt_mul (by positivity)]
    refine le_trans (le_abs_self _) (abs_le_sqrt ?_)
    nlinarith [sq_nonneg (a * d - b * c)]
  nlinarith
def smulSeminorm (η : ℝ) (hη : 0 ≤ η) (p : Seminorm 𝕜 E) : Seminorm 𝕜 E :=
  Seminorm.of (fun x => η * p x)
    (fun x y => by
      have := map_add_le_add p x y
      nlinarith)
    (fun a x => by
      simp only [map_smul_eq_mul]
      ring)
@[simp] theorem smulSeminorm_apply (η : ℝ) (hη : 0 ≤ η) (p : Seminorm 𝕜 E) (x : E) :
    smulSeminorm η hη p x = η * p x := rfl
variable (N : EquivNorm 𝕜 E)
def addSq (q : Seminorm 𝕜 E) (C : ℝ) (hq : ∀ x, q x ≤ C * ‖x‖) : EquivNorm 𝕜 E :=
  ofBounds
    (Seminorm.of (fun x => √(N x ^ 2 + q x ^ 2))
      (fun x y => by
        refine le_trans (sqrt_le_sqrt ?_) (sqrt_add_sq_add_sq_le _ _ _ _)
        have h1 := map_add_le_add N x y
        have h2 := map_add_le_add q x y
        have h3 := N.nonneg (x + y)
        have h4 := apply_nonneg q (x + y)
        nlinarith)
      (fun a x => by
        simp only [map_smul_eq_mul]
        rw [show (‖a‖ * N x) ^ 2 + (‖a‖ * q x) ^ 2 = ‖a‖ ^ 2 * (N x ^ 2 + q x ^ 2) by ring,
          sqrt_mul (by positivity), sqrt_sq (norm_nonneg a)]))
    N.lower (√(N.upper ^ 2 + C ^ 2)) N.lower_pos
    (fun x => by
      show N.lower * ‖x‖ ≤ √(N x ^ 2 + q x ^ 2)
      refine (N.lower_mul_le x).trans ?_
      rw [le_sqrt (N.nonneg x) (by positivity)]
      nlinarith [sq_nonneg (q x)])
    (fun x => by
      show √(N x ^ 2 + q x ^ 2) ≤ √(N.upper ^ 2 + C ^ 2) * ‖x‖
      have hqx := apply_nonneg q x
      have h1 := N.le_upper_mul x
      have h2 := hq x
      have h3 := N.nonneg x
      have hx := norm_nonneg x
      rw [sqrt_le_left (by positivity), mul_pow, sq_sqrt (by positivity)]
      have h4 : N x ^ 2 ≤ (N.upper * ‖x‖) ^ 2 := pow_le_pow_left₀ h3 h1 2
      have h5 : q x ^ 2 ≤ (C * ‖x‖) ^ 2 := pow_le_pow_left₀ hqx h2 2
      nlinarith)
theorem addSq_apply (q : Seminorm 𝕜 E) (C : ℝ) (hq : ∀ x, q x ≤ C * ‖x‖) (x : E) :
    N.addSq q C hq x = √(N x ^ 2 + q x ^ 2) := rfl
theorem addSq_sq (q : Seminorm 𝕜 E) (C : ℝ) (hq : ∀ x, q x ≤ C * ‖x‖) (x : E) :
    N.addSq q C hq x ^ 2 = N x ^ 2 + q x ^ 2 := by
  rw [addSq_apply, sq_sqrt (by positivity)]
theorem le_addSq (q : Seminorm 𝕜 E) (C : ℝ) (hq : ∀ x, q x ≤ C * ‖x‖) (x : E) :
    N x ≤ N.addSq q C hq x := by
  rw [addSq_apply, le_sqrt (N.nonneg x) (by positivity)]
  nlinarith [sq_nonneg (q x)]
theorem apply_le_addSq (q : Seminorm 𝕜 E) (C : ℝ) (hq : ∀ x, q x ≤ C * ‖x‖) (x : E) :
    q x ≤ N.addSq q C hq x := by
  rw [addSq_apply, le_sqrt (apply_nonneg q x) (by positivity)]
  nlinarith [sq_nonneg (N x)]
theorem addSq_le_add (q : Seminorm 𝕜 E) (C : ℝ) (hq : ∀ x, q x ≤ C * ‖x‖) (x : E) :
    N.addSq q C hq x ≤ N x + q x := by
  rw [addSq_apply, sqrt_le_left (add_nonneg (N.nonneg x) (apply_nonneg q x))]
  nlinarith [N.nonneg x, apply_nonneg q x]
theorem dist_addSq_le (q : Seminorm 𝕜 E) (C : ℝ) (hq : ∀ x, q x ≤ C * ‖x‖) {K : ℝ}
    (hK : 0 ≤ K) (h : ∀ x, q x ≤ K * N x) : dist (N.addSq q C hq) N ≤ K := by
  refine (dist_le_log_of_le (K := 1 + K) (by linarith) (N.le_addSq q C hq) fun x => ?_).trans ?_
  · calc N.addSq q C hq x ≤ N x + q x := N.addSq_le_add q C hq x
      _ ≤ N x + K * N x := by linarith [h x]
      _ = (1 + K) * N x := by ring
  · have := log_le_sub_one_of_pos (show 0 < 1 + K by linarith)
    linarith
theorem isUKK_addSq {conv : (ℕ → E) → E → Prop} (hconv : IsSeqConv 𝕜 conv) (ν : EquivNorm 𝕜 E)
    (hN : IsLSCAlong N conv) (hν : IsLSCAlong ν conv) (hνU : IsUKK ν conv) {η : ℝ} (hη : 0 < η)
    (C : ℝ) (hq : ∀ x, smulSeminorm η hη.le ν.toSeminorm x ≤ C * ‖x‖) :
    IsUKK (N.addSq (smulSeminorm η hη.le ν.toSeminorm) C hq) conv := by
  intro s hs
  set q := smulSeminorm η hη.le ν.toSeminorm with hqdef
  set N' := N.addSq q C hq with hN'def
  have hqx : ∀ x, q x = η * ν x := fun x => rfl
  set C₀ := N.upper * ν.lower⁻¹ with hC₀
  have hC₀pos : 0 < C₀ := mul_pos N.upper_pos (inv_pos.2 ν.lower_pos)
  have hNν : ∀ x, N x ≤ C₀ * ν x := fun x => by
    calc N x ≤ N.upper * ‖x‖ := N.le_upper_mul x
      _ ≤ N.upper * (ν.lower⁻¹ * ν x) :=
        mul_le_mul_of_nonneg_left (ν.norm_le_mul x) N.upper_pos.le
      _ = C₀ * ν x := by ring
  set K := C₀ + η with hK
  have hKpos : 0 < K := by positivity
  have hN'ν : ∀ x, N' x ≤ K * ν x := fun x => by
    calc N' x ≤ N x + q x := N.addSq_le_add q C hq x
      _ ≤ C₀ * ν x + η * ν x := by rw [hqx]; linarith [hNν x]
      _ = K * ν x := by ring
  set s' := s / K with hs'
  have hs'pos : 0 < s' := div_pos hs hKpos
  set B := η⁻¹ with hB
  have hBpos : 0 < B := inv_pos.2 hη
  obtain ⟨ρ₀, hρ₀, hν0⟩ := hνU (s' / (B + 1)) (by positivity)
  set r := min ρ₀ 1 with hr
  have hr0 : 0 < r := lt_min hρ₀ one_pos
  have hr1 : r ≤ 1 := min_le_right _ _
  have hrρ : r ≤ ρ₀ := min_le_left _ _
  set g := η ^ 2 * (s' / 2) ^ 2 * r with hg
  have hgpos : 0 < g := by positivity
  refine ⟨min g 1 / 2, by positivity, fun u u₀ hu hu1 hus => ?_⟩
  have hνu : ∀ n, ν (u n) ≤ B := fun n => by
    have h1 : q (u n) ≤ 1 := (N.apply_le_addSq q C hq (u n)).trans (hu1 n)
    rw [hqx] at h1
    rw [hB, ← one_div, le_div_iff₀ hη]
    linarith
  have hNu : ∀ n, N (u n) ≤ 1 := fun n => (N.le_addSq q C hq (u n)).trans (hu1 n)
  have hsep : ∀ n, s' ≤ ν (u n - u₀) := fun n => by
    rw [hs', div_le_iff₀ hKpos, mul_comm]
    exact (hus n).trans (hN'ν _)
  obtain ⟨p, -, φ, hφ, hp⟩ := tendsto_subseq_of_bounded
    (x := fun n => (N (u n), ν (u n)))
    ((Metric.isBounded_Icc (0 : ℝ) 1).prod (Metric.isBounded_Icc (0 : ℝ) B))
    (fun n => ⟨⟨N.nonneg _, hNu n⟩, ⟨ν.nonneg _, hνu n⟩⟩)
  set α := p.1 with hαdef
  set β := p.2 with hβdef
  have hα : Tendsto (fun n => N (u (φ n))) atTop (𝓝 α) :=
    (continuous_fst.tendsto p).comp hp
  have hβ : Tendsto (fun n => ν (u (φ n))) atTop (𝓝 β) :=
    (continuous_snd.tendsto p).comp hp
  have hconvφ : conv (u ∘ φ) u₀ := hconv.comp_strictMono hφ hu
  have hNu₀ : N u₀ ≤ α := hN _ _ _ hconvφ hα
  have hνu₀ : ν u₀ ≤ β := hν _ _ _ hconvφ hβ
  have hβB : β ≤ B := le_of_tendsto' hβ fun n => hνu _
  have hα0 : 0 ≤ α := ge_of_tendsto' hα fun n => N.nonneg _
  have hβ0 : 0 ≤ β := ge_of_tendsto' hβ fun n => ν.nonneg _
  have hαβ : α ^ 2 + η ^ 2 * β ^ 2 ≤ 1 := by
    have : Tendsto (fun n => N (u (φ n)) ^ 2 + η ^ 2 * ν (u (φ n)) ^ 2) atTop
        (𝓝 (α ^ 2 + η ^ 2 * β ^ 2)) := (hα.pow 2).add ((hβ.pow 2).const_mul _)
    refine le_of_tendsto' this fun n => ?_
    have h1 := N.addSq_sq q C hq (u (φ n))
    rw [hqx] at h1
    have h2 := hu1 (φ n)
    have h3 : N' (u (φ n)) ^ 2 ≤ 1 := by
      have := N'.nonneg (u (φ n))
      nlinarith
    have h4 : (η * ν (u (φ n))) ^ 2 = η ^ 2 * ν (u (φ n)) ^ 2 := by ring
    linarith
  have hβs : s' ≤ 2 * β := by
    have : Tendsto (fun n => ν (u (φ n)) + β) atTop (𝓝 (β + β)) := hβ.add_const β
    have h := ge_of_tendsto' this fun n =>
      (hsep (φ n)).trans ((map_sub_le_add ν _ _).trans (by linarith [hνu₀]))
    linarith
  have hdrop : ν u₀ ≤ β * (1 - r) := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set δ := min ε 1 with hδ
    have hδ0 : 0 < δ := lt_min hε one_pos
    have hδ1 : δ ≤ 1 := min_le_right _ _
    have hδε : δ ≤ ε := min_le_left _ _
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.1
      (hβ.eventually (ge_mem_nhds (show β < β + δ by linarith)))
    set ψ : ℕ → ℕ := fun n => φ (n + n₀) with hψdef
    have hψ : StrictMono ψ := hφ.comp fun a b hab => Nat.add_lt_add_right hab n₀
    have hβδ : 0 < β + δ := by linarith
    set c : 𝕜 := (((β + δ)⁻¹ : ℝ) : 𝕜) with hc
    have hconvw := hconv.smul c (hconv.comp_strictMono hψ hu)
    have key := hν0 (fun n => c • (u ∘ ψ) n) (c • u₀) hconvw (fun n => ?_) (fun n => ?_)
    · rw [ν.apply_ofReal_smul (inv_nonneg.2 hβδ.le), inv_mul_le_iff₀ hβδ] at key
      have h1 : ν u₀ ≤ (β + δ) * (1 - r) := by
        refine key.trans (mul_le_mul_of_nonneg_left (by linarith) hβδ.le)
      nlinarith
    · rw [ν.apply_ofReal_smul (inv_nonneg.2 hβδ.le), inv_mul_le_iff₀ hβδ, mul_one]
      exact hn₀ _ (Nat.le_add_left _ _)
    · rw [← smul_sub, ν.apply_ofReal_smul (inv_nonneg.2 hβδ.le), div_le_iff₀ (by positivity)]
      have h2 : β + δ ≤ B + 1 := by linarith
      have h3 : s' ≤ ν (u (ψ n) - u₀) := hsep (ψ n)
      have h4 : 0 ≤ ν (u (ψ n) - u₀) := ν.nonneg _
      calc s' ≤ ν (u (ψ n) - u₀) := h3
        _ = (β + δ)⁻¹ * ν (u (ψ n) - u₀) * (β + δ) := by field_simp
        _ ≤ (β + δ)⁻¹ * ν (u (ψ n) - u₀) * (B + 1) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
  have hfinal : N' u₀ ^ 2 ≤ 1 - g := by
    have h1 := N.addSq_sq q C hq u₀
    rw [hqx] at h1
    have hνu₀0 := ν.nonneg u₀
    have h2 : ν u₀ ^ 2 ≤ (β * (1 - r)) ^ 2 := pow_le_pow_left₀ hνu₀0 hdrop 2
    have h3 : (1 - r) ^ 2 ≤ 1 - r := by nlinarith
    have h4 : (s' / 2) ^ 2 ≤ β ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h5 : N u₀ ^ 2 ≤ α ^ 2 := pow_le_pow_left₀ (N.nonneg u₀) hNu₀ 2
    have h6 : η ^ 2 * ν u₀ ^ 2 ≤ η ^ 2 * (β ^ 2 * (1 - r)) := by
      have : (β * (1 - r)) ^ 2 = β ^ 2 * (1 - r) ^ 2 := by ring
      rw [this] at h2
      exact mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 (sq_nonneg β)))
        (sq_nonneg η)
    have h7 : η ^ 2 * ((s' / 2) ^ 2 * r) ≤ η ^ 2 * (β ^ 2 * r) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 hr0.le) (sq_nonneg η)
    rw [h1, hg]
    nlinarith
  have hN'0 := N'.nonneg u₀
  by_cases hg1 : g ≤ 1
  · rw [min_eq_left hg1]
    nlinarith [sq_nonneg (g / 2)]
  · rw [not_le] at hg1
    nlinarith
end EquivNorm
end NormAttainment
end
section
noncomputable section
open Filter Topology Real
namespace NormAttainment
variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [NormedAddCommGroup H] [NormedSpace 𝕜 H]
def RotAt (N : E → ℝ) (J : E →L[𝕜] H) (s : ℝ) : Prop :=
  ∃ ρ > 0, ∀ v w, N v ≤ 1 → N w ≤ 1 → s ≤ ‖J (v - w)‖ → N (v + w) ≤ 2 - ρ
theorem RotAt.mono {N : E → ℝ} {J : E →L[𝕜] H} {s t : ℝ} (h : RotAt N J s) (hst : s ≤ t) :
    RotAt N J t := by
  obtain ⟨ρ, hρ, h⟩ := h
  exact ⟨ρ, hρ, fun v w hv hw hvw => h v w hv hw (hst.trans hvw)⟩
namespace EquivNorm
def IsRotund (N : EquivNorm 𝕜 E) (J : E →L[𝕜] H) : Prop := ∀ s > 0, RotAt N J s
theorem isRotund_of_forall_nat {N : EquivNorm 𝕜 E} {J : E →L[𝕜] H}
    (h : ∀ n : ℕ, RotAt N J (1 / (n + 1))) : N.IsRotund J := by
  intro s hs
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hs
  exact (h n).mono hn.le
theorem IsRotund.tendsto_zero {N : EquivNorm 𝕜 E} {J : E →L[𝕜] H} (h : N.IsRotund J)
    {v w : ℕ → E} (hv : ∀ ε > 0, ∀ᶠ i in atTop, N (v i) ≤ 1 + ε)
    (hw : ∀ ε > 0, ∀ᶠ i in atTop, N (w i) ≤ 1 + ε)
    (hvw : Tendsto (fun i => N (v i + w i)) atTop (𝓝 2)) :
    Tendsto (fun i => J (v i - w i)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro s hs
  obtain ⟨ρ, hρ, hrot⟩ := h (s / 2) (by positivity)
  set ρ' := min ρ 1 with hρ'
  have hρ'0 : 0 < ρ' := lt_min hρ one_pos
  have hρ'1 : ρ' ≤ 1 := min_le_right _ _
  set ε := min 1 (ρ' / 8) with hε
  have hε0 : 0 < ε := lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hερ : ε ≤ ρ' / 8 := min_le_right _ _
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 ((hv ε hε0).and (hw ε hε0))
  obtain ⟨n₂, hn₂⟩ := eventually_atTop.1
    (hvw.eventually (lt_mem_nhds (show 2 - ρ' / 2 < 2 by linarith)))
  refine ⟨max n₁ n₂, fun i hi => ?_⟩
  rw [dist_zero_right]
  by_contra hcon
  rw [not_lt] at hcon
  obtain ⟨hvi, hwi⟩ := hn₁ i (le_of_max_le_left hi)
  have hvwi := hn₂ i (le_of_max_le_right hi)
  have h1ε : 0 < 1 + ε := by linarith
  set c : 𝕜 := (((1 + ε)⁻¹ : ℝ) : 𝕜)
  have hc0 : (0 : ℝ) ≤ (1 + ε)⁻¹ := inv_nonneg.2 h1ε.le
  have key := hrot (c • v i) (c • w i)
    (by rw [N.apply_ofReal_smul hc0, inv_mul_le_iff₀ h1ε, mul_one]; exact hvi)
    (by rw [N.apply_ofReal_smul hc0, inv_mul_le_iff₀ h1ε, mul_one]; exact hwi)
    (by
      rw [← smul_sub, map_smul, norm_smul, RCLike.norm_ofReal, abs_of_nonneg hc0]
      rw [le_inv_mul_iff₀ h1ε]
      nlinarith [norm_nonneg (J (v i - w i))])
  rw [← smul_add, N.apply_ofReal_smul hc0, inv_mul_le_iff₀ h1ε] at key
  have : (1 + ε) * (2 - ρ) ≤ (1 + ε) * (2 - ρ') :=
    mul_le_mul_of_nonneg_left (by linarith [min_le_left ρ 1]) h1ε.le
  nlinarith
theorem RotAt.nhds {N : EquivNorm 𝕜 E} {J : E →L[𝕜] H} {s : ℝ} (h : RotAt N J (s / 2)) :
    ∃ t > 0, ∀ M : EquivNorm 𝕜 E, dist M N < t → RotAt M J s := by
  obtain ⟨ρ, hρ, hN⟩ := h
  set ρ' := min ρ 1 with hρ'def
  have hρ'0 : 0 < ρ' := lt_min hρ one_pos
  have hρ'1 : ρ' ≤ 1 := min_le_right _ _
  have hρ'ρ : ρ' ≤ ρ := min_le_left _ _
  have hK : 1 < min 2 ((2 - ρ' / 2) / (2 - ρ')) := by
    refine lt_min (by norm_num) ?_
    rw [lt_div_iff₀ (by linarith)]
    linarith
  obtain ⟨t₀, ht₀, hexp⟩ := exists_pos_exp_le hK
  refine ⟨t₀ / 2, by positivity, fun M hM => ⟨ρ' / 2, by positivity, fun v w hv hw hvw => ?_⟩⟩
  set t := t₀ / 2 with htdef
  have h2t : exp t * exp t = exp t₀ := by rw [← exp_add]; congr 1; ring
  have hNM : ∀ x, N x ≤ exp t * M x := fun x => le_exp_mul_of_dist_lt' hM x
  have hMN : ∀ x, M x ≤ exp t * N x := fun x => le_exp_mul_of_dist_lt hM x
  have het : 0 < exp (-t) := exp_pos _
  have hinv : exp (-t) * exp t = 1 := by rw [← exp_add]; simp
  have hexpt : exp t ≤ 2 := by
    have : exp t ≤ exp t₀ := exp_le_exp.2 (by linarith)
    linarith [hexp.trans (min_le_left _ _)]
  set c : 𝕜 := ((exp (-t) : ℝ) : 𝕜)
  have hsc : ∀ x, N (c • x) ≤ 1 → N (c • x) = exp (-t) * N x := fun x _ =>
    N.apply_ofReal_smul het.le x
  have hv' : N (c • v) ≤ 1 := by
    rw [N.apply_ofReal_smul het.le]
    calc exp (-t) * N v ≤ exp (-t) * (exp t * M v) := mul_le_mul_of_nonneg_left (hNM _) het.le
      _ = M v := by rw [← mul_assoc, hinv, one_mul]
      _ ≤ 1 := hv
  have hw' : N (c • w) ≤ 1 := by
    rw [N.apply_ofReal_smul het.le]
    calc exp (-t) * N w ≤ exp (-t) * (exp t * M w) := mul_le_mul_of_nonneg_left (hNM _) het.le
      _ = M w := by rw [← mul_assoc, hinv, one_mul]
      _ ≤ 1 := hw
  have hsep : s / 2 ≤ ‖J (c • v - c • w)‖ := by
    rw [← smul_sub, map_smul, norm_smul, RCLike.norm_ofReal, abs_of_nonneg het.le]
    have h1 : s ≤ exp t * (exp (-t) * ‖J (v - w)‖) := by
      rw [← mul_assoc, mul_comm (exp t), hinv, one_mul]; exact hvw
    nlinarith [mul_nonneg het.le (norm_nonneg (J (v - w)))]
  have key := hN _ _ hv' hw' hsep
  rw [← smul_add, N.apply_ofReal_smul het.le] at key
  have h1 : M (v + w) ≤ exp t₀ * (2 - ρ) := by
    calc M (v + w) ≤ exp t * N (v + w) := hMN _
      _ = exp t * exp t * (exp (-t) * N (v + w)) := by
        rw [← mul_assoc, mul_assoc (exp t) (exp t) (exp (-t)), mul_comm (exp t) (exp (-t)),
          hinv, mul_one]
      _ ≤ exp t * exp t * (2 - ρ) := mul_le_mul_of_nonneg_left key (by positivity)
      _ = exp t₀ * (2 - ρ) := by rw [h2t]
  have h2 : exp t₀ * (2 - ρ) ≤ exp t₀ * (2 - ρ') :=
    mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
  have h3 : exp t₀ * (2 - ρ') ≤ (2 - ρ' / 2) / (2 - ρ') * (2 - ρ') :=
    mul_le_mul_of_nonneg_right (hexp.trans (min_le_right _ _)) (by linarith)
  rw [div_mul_cancel₀ _ (by linarith)] at h3
  linarith
def jSeminorm (J : E →L[𝕜] H) : Seminorm 𝕜 E := (normSeminorm 𝕜 H).comp J.toLinearMap
@[simp] theorem jSeminorm_apply (J : E →L[𝕜] H) (x : E) : jSeminorm J x = ‖J x‖ := rfl
theorem rotAt_addSq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    (N : EquivNorm 𝕜 E) (J : E →L[𝕜] H) {η : ℝ} (hη : 0 < η) (C : ℝ)
    (hq : ∀ x, smulSeminorm η hη.le (jSeminorm J) x ≤ C * ‖x‖) {s : ℝ} (hs : 0 < s) :
    RotAt (N.addSq (smulSeminorm η hη.le (jSeminorm J)) C hq) J s := by
  set N' := N.addSq (smulSeminorm η hη.le (jSeminorm J)) C hq with hN'
  set g := η ^ 2 * s ^ 2 with hg
  have hg0 : 0 < g := by positivity
  refine ⟨min g 4 / 4, by positivity, fun v w hv hw hvw => ?_⟩
  have hsq : ∀ x, N' x ^ 2 = N x ^ 2 + η ^ 2 * ‖J x‖ ^ 2 := fun x => by
    rw [hN', addSq_sq, smulSeminorm_apply, jSeminorm_apply]
    ring
  have hpar := parallelogram_law_with_norm 𝕜 (J v) (J w)
  have hNvw : N (v + w) ^ 2 ≤ 2 * N v ^ 2 + 2 * N w ^ 2 := by
    have h1 := map_add_le_add N v w
    have h2 := N.nonneg (v + w)
    nlinarith [sq_nonneg (N v - N w)]
  have hJ : ‖J (v + w)‖ ^ 2 = 2 * ‖J v‖ ^ 2 + 2 * ‖J w‖ ^ 2 - ‖J (v - w)‖ ^ 2 := by
    rw [map_add, map_sub]
    nlinarith
  have hv2 : N' v ^ 2 ≤ 1 := by nlinarith [N'.nonneg v]
  have hw2 : N' w ^ 2 ≤ 1 := by nlinarith [N'.nonneg w]
  have hs2 : s ^ 2 ≤ ‖J (v - w)‖ ^ 2 := pow_le_pow_left₀ hs.le hvw 2
  have hmain : N' (v + w) ^ 2 ≤ 4 - g := by
    rw [hsq (v + w), hJ, hg]
    rw [hsq v] at hv2
    rw [hsq w] at hw2
    nlinarith [mul_le_mul_of_nonneg_left hs2 (sq_nonneg η)]
  have h0 := N'.nonneg (v + w)
  by_cases hg4 : g ≤ 4
  · rw [min_eq_left hg4]
    nlinarith [sq_nonneg (g / 4)]
  · rw [not_le] at hg4
    nlinarith
end EquivNorm
theorem dense_interior_of {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {P : EquivNorm 𝕜 X → Prop}
    (hP : ∀ (N₀ : EquivNorm 𝕜 X) (ε : ℝ), 0 < ε →
      ∃ N', dist N' N₀ < ε ∧ ∃ t > 0, ∀ M, dist M N' < t → P M) :
    Dense (interior {N | P N}) := by
  rw [Metric.dense_iff]
  intro N₀ r hr
  obtain ⟨N', hN', t, ht, hP'⟩ := hP N₀ r hr
  refine ⟨N', Metric.mem_ball.2 hN', ?_⟩
  rw [mem_interior]
  exact ⟨Metric.ball N' t, fun M hM => hP' M (Metric.mem_ball.1 hM), Metric.isOpen_ball,
    Metric.mem_ball_self ht⟩
def EquivNorm.ofHasEquivUKKNorm {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (ν : Seminorm 𝕜 X) (h : ∃ C : ℝ, ∀ x, ‖x‖ ≤ ν x ∧ ν x ≤ C * ‖x‖) : EquivNorm 𝕜 X :=
  EquivNorm.ofBounds ν 1 h.choose one_pos (fun x => by simpa using (h.choose_spec x).1)
    (fun x => (h.choose_spec x).2)
theorem exists_ukk_equivNorm {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {conv : (ℕ → X) → X → Prop} (h : HasEquivUKKNorm 𝕜 X conv) :
    ∃ ν : EquivNorm 𝕜 X, IsUKK ν conv := by
  obtain ⟨ν, hν, hU⟩ := h
  exact ⟨EquivNorm.ofHasEquivUKKNorm ν hν, hU⟩
section Generic
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
theorem exists_isUKK_near (ν : EquivNorm 𝕜 X) (hν : IsUKK ν (WeakTendsto 𝕜))
    (N₀ : EquivNorm 𝕜 X) {ε : ℝ} (hε : 0 < ε) :
    ∃ N' : EquivNorm 𝕜 X, dist N' N₀ < ε ∧ IsUKK N' (WeakTendsto 𝕜) := by
  set K₀ := ν.upper * N₀.lower⁻¹ with hK₀def
  have hK₀ : 0 < K₀ := mul_pos ν.upper_pos (inv_pos.2 N₀.lower_pos)
  set η := ε / (2 * K₀) with hη
  have hη0 : 0 < η := by positivity
  have hq : ∀ x, EquivNorm.smulSeminorm η hη0.le ν.toSeminorm x ≤ (η * ν.upper) * ‖x‖ :=
    fun x => by
      rw [EquivNorm.smulSeminorm_apply, EquivNorm.coe_toSeminorm, mul_assoc]
      exact mul_le_mul_of_nonneg_left (ν.le_upper_mul x) hη0.le
  refine ⟨N₀.addSq _ _ hq, ?_, N₀.isUKK_addSq isSeqConv_weakTendsto ν
    N₀.isLSCAlong_weakTendsto ν.isLSCAlong_weakTendsto hν hη0 _ hq⟩
  refine lt_of_le_of_lt (N₀.dist_addSq_le _ _ hq (K := η * K₀) (by positivity) fun x => ?_) ?_
  · rw [EquivNorm.smulSeminorm_apply, EquivNorm.coe_toSeminorm, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hη0.le
    calc ν x ≤ ν.upper * ‖x‖ := ν.le_upper_mul x
      _ ≤ ν.upper * (N₀.lower⁻¹ * N₀ x) :=
        mul_le_mul_of_nonneg_left (N₀.norm_le_mul x) ν.upper_pos.le
      _ = K₀ * N₀ x := by ring
  · have : η * K₀ = ε / 2 := by rw [hη]; field_simp
    linarith
theorem exists_dual_isUKK_near (hX : IsReflexive 𝕜 X) (ν : EquivNorm 𝕜 (StrongDual 𝕜 X))
    (hν : IsUKK ν WeakStarTendsto) (N₀ : EquivNorm 𝕜 X) {ε : ℝ} (hε : 0 < ε) :
    ∃ N' : EquivNorm 𝕜 X, dist N' N₀ < ε ∧ IsUKK N'.dual WeakStarTendsto := by
  set N₁ := N₀.dual
  set K₀ := ν.upper * N₁.lower⁻¹ with hK₀def
  have hK₀ : 0 < K₀ := mul_pos ν.upper_pos (inv_pos.2 N₁.lower_pos)
  set η := ε / (2 * K₀) with hη
  have hη0 : 0 < η := by positivity
  have hq : ∀ x, EquivNorm.smulSeminorm η hη0.le ν.toSeminorm x ≤ (η * ν.upper) * ‖x‖ :=
    fun x => by
      rw [EquivNorm.smulSeminorm_apply, EquivNorm.coe_toSeminorm, mul_assoc]
      exact mul_le_mul_of_nonneg_left (ν.le_upper_mul x) hη0.le
  set Q := N₁.addSq _ _ hq with hQ
  have hQU : IsUKK Q WeakStarTendsto :=
    N₁.isUKK_addSq isSeqConv_weakStarTendsto ν N₀.isLSCAlong_dual
      (EquivNorm.isLSCAlong_weakStarTendsto hX ν) hν hη0 _ hq
  refine ⟨Q.predual, ?_, by rw [EquivNorm.predual_dual hX]; exact hQU⟩
  rw [← EquivNorm.dist_dual, EquivNorm.predual_dual hX]
  refine lt_of_le_of_lt (N₁.dist_addSq_le _ _ hq (K := η * K₀) (by positivity) fun f => ?_) ?_
  · rw [EquivNorm.smulSeminorm_apply, EquivNorm.coe_toSeminorm, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hη0.le
    calc ν f ≤ ν.upper * ‖f‖ := ν.le_upper_mul f
      _ ≤ ν.upper * (N₁.lower⁻¹ * N₁ f) :=
        mul_le_mul_of_nonneg_left (N₁.norm_le_mul f) ν.upper_pos.le
      _ = K₀ * N₁ f := by ring
  · have : η * K₀ = ε / 2 := by rw [hη]; field_simp
    linarith
theorem exists_isRotund_near {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    (J : X →L[𝕜] H) (N₀ : EquivNorm 𝕜 X) {ε : ℝ} (hε : 0 < ε) :
    ∃ N' : EquivNorm 𝕜 X, dist N' N₀ < ε ∧ N'.IsRotund J := by
  set K₀ := ‖J‖ * N₀.lower⁻¹ + 1 with hK₀def
  have hK₀ : 0 < K₀ := by have := N₀.lower_pos; positivity
  set η := ε / (2 * K₀) with hη
  have hη0 : 0 < η := by positivity
  have hq : ∀ x, EquivNorm.smulSeminorm η hη0.le (EquivNorm.jSeminorm J) x ≤
      (η * ‖J‖) * ‖x‖ := fun x => by
    rw [EquivNorm.smulSeminorm_apply, EquivNorm.jSeminorm_apply, mul_assoc]
    exact mul_le_mul_of_nonneg_left (J.le_opNorm x) hη0.le
  refine ⟨N₀.addSq _ _ hq, ?_, fun s hs => EquivNorm.rotAt_addSq N₀ J hη0 _ hq hs⟩
  refine lt_of_le_of_lt (N₀.dist_addSq_le _ _ hq (K := η * K₀) (by positivity) fun x => ?_) ?_
  · rw [EquivNorm.smulSeminorm_apply, EquivNorm.jSeminorm_apply, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hη0.le
    have h0 := N₀.nonneg x
    calc ‖J x‖ ≤ ‖J‖ * ‖x‖ := J.le_opNorm x
      _ ≤ ‖J‖ * (N₀.lower⁻¹ * N₀ x) :=
        mul_le_mul_of_nonneg_left (N₀.norm_le_mul x) (norm_nonneg J)
      _ ≤ K₀ * N₀ x := by rw [hK₀def]; nlinarith
  · have : η * K₀ = ε / 2 := by rw [hη]; field_simp
    linarith
theorem exists_generic (hX : IsReflexive 𝕜 X) (h₁ : HasEquivUKKNorm 𝕜 X (WeakTendsto 𝕜))
    (h₂ : HasEquivUKKNorm 𝕜 (StrongDual 𝕜 X) WeakStarTendsto)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] (J : X →L[𝕜] H) :
    ∃ U : ℕ → Set (EquivNorm 𝕜 X), (∀ n, IsOpen (U n)) ∧ (∀ n, Dense (U n)) ∧
      ∀ N : EquivNorm 𝕜 X, (∀ n, N ∈ U n) →
        IsUKK N (WeakTendsto 𝕜) ∧ IsUKK N.dual WeakStarTendsto ∧ N.IsRotund J := by
  obtain ⟨ν₁, hν₁⟩ := exists_ukk_equivNorm h₁
  obtain ⟨ν₂, hν₂⟩ := exists_ukk_equivNorm h₂
  set A : ℕ → Set (EquivNorm 𝕜 X) := fun n => interior {N | UKKAt N (WeakTendsto 𝕜) (1 / (n + 1))}
  set B : ℕ → Set (EquivNorm 𝕜 X) := fun n =>
    interior {N | UKKAt N.dual WeakStarTendsto (1 / (n + 1))}
  set C : ℕ → Set (EquivNorm 𝕜 X) := fun n => interior {N | RotAt N J (1 / (n + 1))}
  have hA : ∀ n, Dense (A n) := fun n => dense_interior_of fun N₀ ε hε => by
    obtain ⟨N', hN', hU⟩ := exists_isUKK_near ν₁ hν₁ N₀ hε
    obtain ⟨t, ht, hnhds⟩ := EquivNorm.UKKAt.nhds isSeqConv_weakTendsto
      (hU (1 / (n + 1) / 2) (by positivity))
    exact ⟨N', hN', t, ht, hnhds⟩
  have hB : ∀ n, Dense (B n) := fun n => dense_interior_of fun N₀ ε hε => by
    obtain ⟨N', hN', hU⟩ := exists_dual_isUKK_near hX ν₂ hν₂ N₀ hε
    obtain ⟨t, ht, hnhds⟩ := EquivNorm.UKKAt.nhds isSeqConv_weakStarTendsto
      (hU (1 / (n + 1) / 2) (by positivity))
    refine ⟨N', hN', t, ht, fun M hM => hnhds M.dual ?_⟩
    rwa [EquivNorm.dist_dual]
  have hC : ∀ n, Dense (C n) := fun n => dense_interior_of fun N₀ ε hε => by
    obtain ⟨N', hN', hR⟩ := exists_isRotund_near J N₀ hε
    obtain ⟨t, ht, hnhds⟩ := EquivNorm.RotAt.nhds (hR (1 / (n + 1) / 2) (by positivity))
    exact ⟨N', hN', t, ht, hnhds⟩
  refine ⟨fun n => A n ∩ B n ∩ C n, fun n => (isOpen_interior.inter isOpen_interior).inter
    isOpen_interior, fun n => ((hA n).inter_of_isOpen_left (hB n) isOpen_interior).inter_of_isOpen_left
    (hC n) (isOpen_interior.inter isOpen_interior), fun N hN => ⟨?_, ?_, ?_⟩⟩
  · exact isUKK_of_forall_nat fun n => by
      have hs : interior {M : EquivNorm 𝕜 X | UKKAt M (WeakTendsto 𝕜) (1 / (n + 1))} ⊆
          {M : EquivNorm 𝕜 X | UKKAt M (WeakTendsto 𝕜) (1 / (n + 1))} := interior_subset
      exact hs (hN n).1.1
  · exact isUKK_of_forall_nat fun n => by
      have hs : interior {M : EquivNorm 𝕜 X | UKKAt M.dual WeakStarTendsto (1 / (n + 1))} ⊆
          {M : EquivNorm 𝕜 X | UKKAt M.dual WeakStarTendsto (1 / (n + 1))} := interior_subset
      exact hs (hN n).1.2
  · exact EquivNorm.isRotund_of_forall_nat fun n => by
      have hs : interior {M : EquivNorm 𝕜 X | RotAt M J (1 / (n + 1))} ⊆
          {M : EquivNorm 𝕜 X | RotAt M J (1 / (n + 1))} := interior_subset
      exact hs (hN n).2
end Generic
end NormAttainment
end
section
noncomputable section
open Filter Topology Finset
namespace NormAttainment
variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
def cesaro (S : X →L[𝕜] X) (n : ℕ) : X →L[𝕜] X :=
  ((n : 𝕜) + 1)⁻¹ • ∑ k ∈ range (n + 1), S ^ k
def cesaroAux (S : X →L[𝕜] X) (n : ℕ) : X →L[𝕜] X :=
  ((n : 𝕜) + 1)⁻¹ • ∑ k ∈ range (n + 1), ∑ j ∈ range k, S ^ j
variable {S : X →L[𝕜] X}
theorem natCast_add_one_ne_zero (n : ℕ) : ((n : 𝕜) + 1) ≠ 0 := by
  exact_mod_cast Nat.succ_ne_zero n
theorem one_sub_cesaro (n : ℕ) : 1 - cesaro S n = (1 - S) * cesaroAux S n := by
  rw [cesaroAux, mul_smul_comm, Finset.mul_sum]
  simp_rw [mul_neg_geom_sum]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, smul_sub, cesaro]
  congr 1
  rw [← Nat.cast_smul_eq_nsmul 𝕜, Nat.cast_add, Nat.cast_one, inv_smul_smul₀
    (natCast_add_one_ne_zero n)]
theorem one_sub_mul_cesaro (n : ℕ) :
    (1 - S) * cesaro S n = ((n : 𝕜) + 1)⁻¹ • (1 - S ^ (n + 1)) := by
  rw [cesaro, mul_smul_comm, mul_neg_geom_sum]
theorem cesaro_mul_one_sub (n : ℕ) :
    cesaro S n * (1 - S) = ((n : 𝕜) + 1)⁻¹ • (1 - S ^ (n + 1)) := by
  rw [cesaro, smul_mul_assoc, geom_sum_mul_neg]
theorem norm_cesaro_le {C : ℝ} (hS : ∀ k, ‖S ^ k‖ ≤ C) (n : ℕ) : ‖cesaro S n‖ ≤ C := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hS 0)
  rw [cesaro, norm_smul, norm_inv]
  have h1 : ‖∑ k ∈ range (n + 1), S ^ k‖ ≤ (n + 1) * C := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun k _ => hS k).trans ?_
    simp
  have h2 : ‖((n : 𝕜) + 1)‖ = n + 1 := by
    rw [show ((n : 𝕜) + 1) = ((n + 1 : ℕ) : 𝕜) by push_cast; ring, RCLike.norm_natCast]
    push_cast; ring
  rw [h2]
  have h3 : (0 : ℝ) < n + 1 := by positivity
  rw [inv_mul_le_iff₀ h3]
  exact h1
theorem cesaro_apply_of_fixed {x : X} (hx : S x = x) (n : ℕ) : cesaro S n x = x := by
  have hk : ∀ k : ℕ, (S ^ k) x = x := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, mul_apply_eq_comp, hx, ih]
  rw [cesaro, smul_apply, _root_.sum_apply]
  simp_rw [hk]
  rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul 𝕜, Nat.cast_add,
    Nat.cast_one, inv_smul_smul₀ (natCast_add_one_ne_zero n)]
theorem tendsto_inv_natCast_add_one_smul {C : ℝ} (hS : ∀ k, ‖S ^ k‖ ≤ C) (y : X) :
    Tendsto (fun n : ℕ => ((n : 𝕜) + 1)⁻¹ • (y - (S ^ (n + 1)) y)) atTop (𝓝 0) := by
  have hb : ∀ n : ℕ, ‖y - (S ^ (n + 1)) y‖ ≤ ‖y‖ + C * ‖y‖ := fun n =>
    (norm_sub_le _ _).trans (add_le_add le_rfl ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hS _) (norm_nonneg _))))
  have h0 : Tendsto (fun n : ℕ => ((n : 𝕜) + 1)⁻¹) atTop (𝓝 0) := by
    have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := 𝕜)
    simpa [one_div] using this
  exact h0.zero_smul_isBoundedUnder_le ⟨‖y‖ + C * ‖y‖, eventually_map.2 (Eventually.of_forall hb)⟩
theorem tendsto_cesaro_one_sub {C : ℝ} (hS : ∀ k, ‖S ^ k‖ ≤ C) (y : X) :
    Tendsto (fun n => cesaro S n ((1 - S) y)) atTop (𝓝 0) := by
  have : ∀ n, cesaro S n ((1 - S) y) = ((n : 𝕜) + 1)⁻¹ • (y - (S ^ (n + 1)) y) := fun n => by
    rw [← mul_apply_eq_comp, cesaro_mul_one_sub]
    simp
  simp_rw [this]
  exact tendsto_inv_natCast_add_one_smul hS y
theorem tendsto_cesaro_of_mem_closure {C : ℝ} (hS : ∀ k, ‖S ^ k‖ ≤ C) {w : X}
    (hw : w ∈ (LinearMap.range (((1 : X →L[𝕜] X) - S : X →L[𝕜] X) : X →ₗ[𝕜] X)).topologicalClosure) :
    Tendsto (fun n => cesaro S n w) atTop (𝓝 0) := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hS 0)
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hw
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨v, hv, hwv⟩ := hw (ε / (2 * (C + 1))) (by positivity)
  obtain ⟨y, rfl⟩ := hv
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 (tendsto_cesaro_one_sub hS y) (ε / 2) (by positivity)
  refine ⟨N₀, fun n hn => ?_⟩
  have h1 := hN₀ n hn
  rw [dist_zero_right] at h1 ⊢
  have h2 : ‖cesaro S n (w - (1 - S) y)‖ ≤ C * ‖w - (1 - S) y‖ :=
    ((cesaro S n).le_opNorm _).trans (mul_le_mul_of_nonneg_right (norm_cesaro_le hS n)
      (norm_nonneg _))
  rw [dist_eq_norm] at hwv
  have h3 : C * ‖w - (1 - S) y‖ ≤ C * (ε / (2 * (C + 1))) :=
    mul_le_mul_of_nonneg_left hwv.le hC
  have h4 : C * (ε / (2 * (C + 1))) ≤ ε / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  calc ‖cesaro S n w‖ = ‖cesaro S n (w - (1 - S) y) + cesaro S n ((1 - S) y)‖ := by
        rw [← map_add, sub_add_cancel]
    _ ≤ ‖cesaro S n (w - (1 - S) y)‖ + ‖cesaro S n ((1 - S) y)‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := by
        have := h2.trans (h3.trans h4)
        linarith
    _ = ε := by ring
theorem exists_fixed_tendsto_cesaro [TopologicalSpace.SeparableSpace X] (hX : IsReflexive 𝕜 X)
    {C : ℝ} (hS : ∀ k, ‖S ^ k‖ ≤ C) (x : X) :
    ∃ y, S y = y ∧ Tendsto (fun n => cesaro S n x) atTop (𝓝 y) := by
  have hb : ∀ n, ‖cesaro S n x‖ ≤ C * ‖x‖ := fun n =>
    ((cesaro S n).le_opNorm x).trans (mul_le_mul_of_nonneg_right (norm_cesaro_le hS n)
      (norm_nonneg _))
  obtain ⟨φ, y, hφ, hy, -⟩ := exists_weakTendsto_subseq hX hb
  have hfix : S y = y := by
    have h1 : WeakTendsto 𝕜 (fun n => ((1 : X →L[𝕜] X) - S) (cesaro S (φ n) x))
        (((1 : X →L[𝕜] X) - S) y) :=
      WeakTendsto.map ((1 : X →L[𝕜] X) - S) hy
    have h2 : Tendsto (fun n => ((1 : X →L[𝕜] X) - S) (cesaro S (φ n) x)) atTop (𝓝 0) := by
      have : ∀ n, ((1 : X →L[𝕜] X) - S) (cesaro S n x) =
          ((n : 𝕜) + 1)⁻¹ • (x - (S ^ (n + 1)) x) := by
        intro n
        rw [← mul_apply_eq_comp, one_sub_mul_cesaro]
        simp
      simp_rw [this]
      exact (tendsto_inv_natCast_add_one_smul hS x).comp hφ.tendsto_atTop
    have h3 := h1.unique (weakTendsto_of_tendsto h2)
    have : y - S y = 0 := by simpa using h3
    exact (sub_eq_zero.1 this).symm
  set F := (LinearMap.range (((1 : X →L[𝕜] X) - S : X →L[𝕜] X) : X →ₗ[𝕜] X)).topologicalClosure with hF
  have hxy : x - y ∈ F := by
    refine Submodule.mem_of_weakTendsto F (Submodule.isClosed_topologicalClosure _)
      (u := fun n => x - cesaro S (φ n) x) (fun n => ?_) ((WeakTendsto.const x).sub hy)
    refine Submodule.le_topologicalClosure _ ⟨cesaroAux S (φ n) x, ?_⟩
    show ((1 : X →L[𝕜] X) - S) (cesaroAux S (φ n) x) = x - cesaro S (φ n) x
    rw [← mul_apply_eq_comp, ← one_sub_cesaro]
    rfl
  refine ⟨y, hfix, ?_⟩
  have h := tendsto_cesaro_of_mem_closure hS hxy
  have : ∀ n, cesaro S n x = y + cesaro S n (x - y) := fun n => by
    rw [map_sub, cesaro_apply_of_fixed hfix]
    abel
  simp_rw [this]
  simpa using tendsto_const_nhds.add h
theorem tendsto_apply_of_mem_projTensor {A : ℕ → X →L[𝕜] X} {P : X →L[𝕜] X} {C : ℝ}
    (hA : ∀ n, ‖A n‖ ≤ C) (hAP : ∀ x, Tendsto (fun n => A n x) atTop (𝓝 (P x)))
    {w : StrongDual 𝕜 (X →L[𝕜] X)} (hw : w ∈ projTensor 𝕜 X) :
    Tendsto (fun n => w (A n)) atTop (𝓝 (w P)) := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hA 0)
  let V : Submodule 𝕜 (StrongDual 𝕜 (X →L[𝕜] X)) :=
    { carrier := {w | Tendsto (fun n => w (A n)) atTop (𝓝 (w P))}
      add_mem' := fun {a b} ha hb => by
        simpa only [Set.mem_ofPred_eq, add_apply] using
          (show Tendsto _ _ _ from ha).add (show Tendsto _ _ _ from hb)
      zero_mem' := by simp
      smul_mem' := fun c a ha => by
        simpa only [Set.mem_ofPred_eq, smul_apply, smul_eq_mul] using
          (show Tendsto _ _ _ from ha).const_mul c }
  have hV : IsClosed (V : Set (StrongDual 𝕜 (X →L[𝕜] X))) := by
    have heq : Equicontinuous (fun n (w : StrongDual 𝕜 (X →L[𝕜] X)) => w (A n)) := by
      refine Metric.equicontinuous_of_continuity_modulus (fun t => C * t) ?_
        (fun n (w : StrongDual 𝕜 (X →L[𝕜] X)) => w (A n)) ?_
      · simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul C
      · intro a b n
        calc dist (a (A n)) (b (A n)) = ‖(a - b) (A n)‖ := by rw [dist_eq_norm]; rfl
          _ ≤ ‖a - b‖ * ‖A n‖ := (a - b).le_opNorm _
          _ ≤ ‖a - b‖ * C := mul_le_mul_of_nonneg_left (hA n) (a - b).opNorm_nonneg
          _ = C * dist a b := by rw [mul_comm]; congr 1; exact (dist_eq_norm a b).symm
    exact Equicontinuous.isClosed_setOfPred_tendsto heq
      ((ContinuousLinearMap.apply 𝕜 𝕜 P).continuous)
  have hle : projTensor 𝕜 X ≤ V := by
    refine Submodule.topologicalClosure_minimal _ ?_ hV
    rw [Submodule.span_le]
    rintro _ ⟨⟨x, f⟩, rfl⟩
    show Tendsto (fun n => f (A n x)) atTop (𝓝 (f (P x)))
    exact (f.continuous.tendsto _).comp (hAP x)
  exact hle hw
theorem isCompactOperator_cesaro_sub_one {S : X →L[𝕜] X}
    (hS : IsCompactOperator ((S - 1 : X →L[𝕜] X))) (n : ℕ) :
    IsCompactOperator ((cesaro S n - 1 : X →L[𝕜] X)) := by
  have : cesaro S n - 1 = (S - 1) * cesaroAux S n := by
    rw [← neg_sub, one_sub_cesaro, ← neg_mul, neg_sub]
  rw [this]
  exact hS.comp_clm _
theorem exists_fixed_of_isCompactOperator [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    (hX : IsReflexive 𝕜 X) (hz : HasScalarTrace 𝕜 X) {S : X →L[𝕜] X} {C : ℝ}
    (hS : ∀ k, ‖S ^ k‖ ≤ C) (hSK : IsCompactOperator ((S - 1 : X →L[𝕜] X))) :
    ∃ x, x ≠ 0 ∧ S x = x := by
  choose P hPfix hP using exists_fixed_tendsto_cesaro hX hS
  have hlim : Tendsto (fun n x => cesaro S n x) atTop (𝓝 P) := tendsto_pi_nhds.2 hP
  let Pl : X →L[𝕜] X := continuousLinearMapOfTendsto (fun n => cesaro S n) hlim
  have hPl : ∀ x, Pl x = P x := fun x => rfl
  obtain ⟨z, hzmem, hz1, hzK⟩ := hz
  have hzA : ∀ n, z (cesaro S n) = 1 := by
    intro n
    have h1 := hzK _ (isCompactOperator_cesaro_sub_one hSK n)
    rw [map_sub] at h1
    have h2 : z 1 = 1 := hz1
    rw [h2, sub_eq_zero] at h1
    exact h1
  have hzP : z Pl = 1 := by
    have h := tendsto_apply_of_mem_projTensor (norm_cesaro_le hS)
      (P := Pl) (fun x => by rw [hPl]; exact hP x) hzmem
    simp_rw [hzA] at h
    exact tendsto_nhds_unique tendsto_const_nhds h |>.symm
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, Pl x₀ ≠ 0 := by
    by_contra h
    simp only [ne_eq, not_exists, not_not] at h
    have : Pl = 0 := ContinuousLinearMap.ext h
    rw [this, map_zero] at hzP
    exact zero_ne_one hzP
  exact ⟨Pl x₀, hx₀, hPfix x₀⟩
theorem exists_eigenvector_of_opNorm_le [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    (hX : IsReflexive 𝕜 X) (hz : HasScalarTrace 𝕜 X) (N : EquivNorm 𝕜 X) {c : 𝕜} (hc : c ≠ 0)
    {K : X →L[𝕜] X} (hK : IsCompactOperator K)
    (hT : N.opNorm (c • ContinuousLinearMap.id 𝕜 X + K) ≤ ‖c‖) :
    ∃ x, x ≠ 0 ∧ (c • ContinuousLinearMap.id 𝕜 X + K) x = c • x := by
  set S : X →L[𝕜] X := c⁻¹ • (c • ContinuousLinearMap.id 𝕜 X + K) with hSdef
  have hS1 : N.opNorm S ≤ 1 := by
    rw [hSdef, EquivNorm.opNorm_smul, norm_inv]
    calc ‖c‖⁻¹ * N.opNorm (c • ContinuousLinearMap.id 𝕜 X + K) ≤ ‖c‖⁻¹ * ‖c‖ :=
          mul_le_mul_of_nonneg_left hT (inv_nonneg.2 (norm_nonneg c))
      _ = 1 := inv_mul_cancel₀ (norm_ne_zero_iff.2 hc)
  have hpow : ∀ k, ‖S ^ k‖ ≤ N.upper * N.lower⁻¹ * 1 := fun k =>
    (N.norm_le_opNorm_mul _).trans (mul_le_mul_of_nonneg_left (N.opNorm_pow_le_one hS1 k)
      (by have := N.upper_pos; have := N.lower_pos; positivity))
  have hSK : IsCompactOperator ((S - 1 : X →L[𝕜] X)) := by
    have : S - 1 = c⁻¹ • K := by
      rw [hSdef, smul_add, smul_smul, inv_mul_cancel₀ hc, one_smul]
      ext x
      simp
    rw [this]
    exact hK.smul c⁻¹
  obtain ⟨x, hx, hSx⟩ := exists_fixed_of_isCompactOperator hX hz hpow hSK
  refine ⟨x, hx, ?_⟩
  have : c⁻¹ • (c • ContinuousLinearMap.id 𝕜 X + K) x = x := hSx
  calc (c • ContinuousLinearMap.id 𝕜 X + K) x
      = c • (c⁻¹ • (c • ContinuousLinearMap.id 𝕜 X + K) x) := by
        rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
    _ = c • x := by rw [this]
theorem norm_le_opNorm [TopologicalSpace.SeparableSpace X] (hX : IsReflexive 𝕜 X)
    (hinf : ¬ FiniteDimensional 𝕜 X) (N : EquivNorm 𝕜 X) (c : 𝕜) {K : X →L[𝕜] X}
    (hK : IsCompactOperator K) : ‖c‖ ≤ N.opNorm (c • ContinuousLinearMap.id 𝕜 X + K) := by
  obtain ⟨u, hu1, hu0⟩ := exists_unit_weakTendsto_zero hX hinf
  have hNu : ∀ n, N.lower ≤ N (u n) := fun n => by
    simpa [hu1 n] using N.lower_mul_le (u n)
  have hNpos : ∀ n, 0 < N (u n) := fun n => lt_of_lt_of_le N.lower_pos (hNu n)
  set v : ℕ → X := fun n => (((N (u n))⁻¹ : ℝ) : 𝕜) • u n with hv
  have hNv : ∀ n, N (v n) = 1 := fun n => by
    rw [hv, map_smul_eq_mul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 (hNpos n)),
      inv_mul_cancel₀ (hNpos n).ne']
  have hv0 : WeakTendsto 𝕜 v 0 := by
    refine hu0.smul_zero_of_bounded (A := N.lower⁻¹) fun n => ?_
    rw [RCLike.norm_ofReal, abs_of_pos (inv_pos.2 (hNpos n))]
    exact inv_anti₀ N.lower_pos (hNu n)
  have hKv : Tendsto (fun n => N (K (v n))) atTop (𝓝 0) := by
    have := tendsto_of_isCompactOperator_of_weakTendsto hK hv0
    rw [map_zero] at this
    exact N.tendsto_zero_of_tendsto_zero this
  have hle : ∀ n, ‖c‖ - N (K (v n)) ≤ N.opNorm (c • ContinuousLinearMap.id 𝕜 X + K) := by
    intro n
    have h1 := N.le_opNorm (c • ContinuousLinearMap.id 𝕜 X + K) (v n)
    rw [hNv, mul_one] at h1
    have h2 : (c • ContinuousLinearMap.id 𝕜 X + K) (v n) = c • v n + K (v n) := by simp
    have h3 := N.abs_sub_le (c • v n + K (v n)) (c • v n)
    rw [add_sub_cancel_left, map_smul_eq_mul, hNv, mul_one] at h3
    have h4 := (abs_le.1 h3).1
    rw [h2] at h1
    linarith
  have := tendsto_const_nhds (x := ‖c‖) |>.sub hKv
  rw [sub_zero] at this
  exact le_of_tendsto' this hle
end NormAttainment
end
section
noncomputable section
open Filter Topology
namespace NormAttainment
variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [NormedAddCommGroup H] [NormedSpace 𝕜 H]
theorem exists_ne_zero_of_not_finiteDimensional (hinf : ¬ FiniteDimensional 𝕜 E) :
    ∃ x : E, x ≠ 0 := by
  by_contra h
  simp only [ne_eq, not_exists, not_not] at h
  have : Subsingleton E := ⟨fun a b => (h a).trans (h b).symm⟩
  exact hinf inferInstance
namespace EquivNorm
structure IsBadFor (J : E →L[𝕜] H) (b a₀ : ℝ) (M : EquivNorm 𝕜 E) (c : 𝕜) (K : E →L[𝕜] E) :
    Prop where
  isCompactOperator : IsCompactOperator K
  opNorm_eq : M.opNorm (c • ContinuousLinearMap.id 𝕜 E + K) = 1
  norm_le : ‖c‖ ≤ 1 - 4 * b
  sep : ∀ t : 𝕜, ‖t‖ = 1 → ∀ y : E, ‖y‖ ≤ 4 → b ≤ ‖K y‖ →
    a₀ ≤ ‖J ((c • ContinuousLinearMap.id 𝕜 E + K) y - t • y)‖
  bad : ∃ (f : ℕ → StrongDual 𝕜 E) (f₀ : StrongDual 𝕜 E), (∀ i, M.dual (f i) ≤ 1) ∧
    WeakStarTendsto f f₀ ∧ M.dual f₀ ≤ 1 - b ∧
    Tendsto (fun i => M.dual ((f i).comp (c • ContinuousLinearMap.id 𝕜 E + K))) atTop (𝓝 1)
def IsBad (J : E →L[𝕜] H) (b a₀ : ℝ) (M : EquivNorm 𝕜 E) : Prop :=
  ∃ (c : 𝕜) (K : E →L[𝕜] E), M.IsBadFor J b a₀ c K
variable (N : EquivNorm 𝕜 E)
theorem isAttaining_of_apply_eq_smul {T : E →L[𝕜] E} (hT : N.opNorm T = 1) {y : E} {t : 𝕜}
    (hy : y ≠ 0) (ht : ‖t‖ = 1) (hTy : T y = t • y) : N.IsAttaining T := by
  have hNy : 0 < N y := N.pos_of_ne_zero hy
  have hinv : (0 : ℝ) ≤ (N y)⁻¹ := inv_nonneg.2 hNy.le
  refine ⟨(((N y)⁻¹ : ℝ) : 𝕜) • y, ?_, ?_⟩
  · rw [N.apply_ofReal_smul hinv, inv_mul_cancel₀ hNy.ne']
  · rw [map_smul, hTy, smul_comm, map_smul_eq_mul, N.apply_ofReal_smul hinv, ht, one_mul,
      inv_mul_cancel₀ hNy.ne', hT]
theorem isAttaining_of_dual_comp (hE : IsReflexive 𝕜 E) {T : E →L[𝕜] E} (hT : N.opNorm T = 1)
    {g : StrongDual 𝕜 E} (hg : N.dual g ≤ 1) (hgT : 1 ≤ N.dual (g.comp T)) :
    N.IsAttaining T := by
  obtain ⟨x, hx, hgx⟩ := N.exists_apply_eq_dual hE (g.comp T)
  have h1 : 1 ≤ N (T x) := by
    have h := N.norm_apply_le_dual_mul g (T x)
    have e : g (T x) = (g.comp T) x := rfl
    rw [e, hgx, RCLike.norm_ofReal, abs_of_nonneg (N.dual.nonneg _)] at h
    nlinarith [N.nonneg (T x)]
  have h2 : N (T x) ≤ N x := by
    have := N.le_opNorm T x
    rwa [hT, one_mul] at this
  refine ⟨x, le_antisymm hx (h1.trans h2), ?_⟩
  rw [hT]
  exact le_antisymm (h2.trans hx) h1
theorem IsAttaining.of_smul {N : EquivNorm 𝕜 E} {T : E →L[𝕜] E} {r : ℝ} (hr : 0 < r)
    (h : N.IsAttaining ((r : 𝕜) • T)) : N.IsAttaining T := by
  obtain ⟨x, hx, hTx⟩ := h
  refine ⟨x, hx, ?_⟩
  rw [N.opNorm_smul, RCLike.norm_ofReal, abs_of_pos hr, smul_apply,
    N.apply_ofReal_smul hr.le] at hTx
  exact mul_left_cancel₀ hr.ne' hTx
theorem dual_lt_one_of_not_isAttaining (hE : IsReflexive 𝕜 E)
    (hN : IsUKK N.dual WeakStarTendsto) {T : E →L[𝕜] E} (hT : N.opNorm T = 1)
    (hna : ¬ N.IsAttaining T) {g : ℕ → StrongDual 𝕜 E} {g₀ : StrongDual 𝕜 E}
    (hg : ∀ n, N.dual (g n) ≤ 1) (hgT : Tendsto (fun n => N.dual ((g n).comp T)) atTop (𝓝 1))
    (hconv : WeakStarTendsto g g₀) : N.dual g₀ < 1 := by
  have hg₀ : N.dual g₀ ≤ 1 := N.dual_le_of_weakStarTendsto hconv (Eventually.of_forall hg)
  by_contra hlt
  have hfreq : ∀ n : ℕ, ∃ᶠ k in atTop, N.dual (g k - g₀) < 1 / (n + 1) := by
    intro n
    obtain ⟨ρ, hρ, hU⟩ := hN (1 / (n + 1)) Nat.one_div_pos_of_nat
    rw [Filter.frequently_atTop]
    intro k₀
    by_contra hk
    simp only [not_exists, not_and, not_lt] at hk
    have := hU (fun k => g (k + k₀)) g₀ (hconv.shift k₀) (fun k => hg _)
      (fun k => hk _ (Nat.le_add_left _ _))
    linarith
  obtain ⟨φ, hφ, hφg⟩ := Filter.extraction_forall_of_frequently hfreq
  have hlim : 1 ≤ N.dual (g₀.comp T) := by
    have hA : Tendsto (fun n => N.dual ((g (φ n)).comp T)) atTop (𝓝 1) :=
      hgT.comp hφ.tendsto_atTop
    have hB : Tendsto (fun n : ℕ => N.dual (g₀.comp T) + 1 / ((n : ℝ) + 1)) atTop
        (𝓝 (N.dual (g₀.comp T))) := by
      simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine le_of_tendsto_of_tendsto' hA hB fun n => ?_
    have e : (g (φ n)).comp T = g₀.comp T + (g (φ n) - g₀).comp T := by
      ext x
      simp
    have h1 := N.dual_comp_le (g (φ n) - g₀) T
    rw [hT, mul_one] at h1
    calc N.dual ((g (φ n)).comp T) ≤ N.dual (g₀.comp T) + N.dual ((g (φ n) - g₀).comp T) := by
          rw [e]; exact map_add_le_add _ _ _
      _ ≤ N.dual (g₀.comp T) + 1 / (n + 1) := by linarith [hφg n]
  exact hna (N.isAttaining_of_dual_comp hE hT hg₀ hlim)
theorem exists_sep [TopologicalSpace.SeparableSpace E] (hE : IsReflexive 𝕜 E)
    {J : E →L[𝕜] H} (hJc : IsCompactOperator J) (hJi : Function.Injective J)
    {T K : E →L[𝕜] E} (hK : IsCompactOperator K) (hT : N.opNorm T = 1)
    (hna : ¬ N.IsAttaining T) {b : ℝ} (hb : 0 < b) :
    ∃ a₀ > 0, ∀ t : 𝕜, ‖t‖ = 1 → ∀ y : E, ‖y‖ ≤ 4 → b ≤ ‖K y‖ →
      a₀ ≤ ‖J (T y - t • y)‖ := by
  by_contra hcon
  have h : ∀ n : ℕ, ∃ t : 𝕜, ‖t‖ = 1 ∧ ∃ y : E, ‖y‖ ≤ 4 ∧ b ≤ ‖K y‖ ∧
      ‖J (T y - t • y)‖ < 1 / (n + 1) := by
    intro n
    by_contra hn
    apply hcon
    refine ⟨1 / (n + 1), Nat.one_div_pos_of_nat, fun t ht y hy hKy => ?_⟩
    by_contra hlt
    exact hn ⟨t, ht, y, hy, hKy, lt_of_not_ge hlt⟩
  choose t ht y hy hKy hJ using h
  obtain ⟨φ₁, y₀, hφ₁, hy₀, -⟩ := exists_weakTendsto_subseq hE hy
  obtain ⟨t₀, ht₀mem, φ₂, hφ₂, ht₀⟩ := tendsto_subseq_of_bounded (x := t ∘ φ₁)
    (Metric.isBounded_sphere (x := (0 : 𝕜)) (r := 1)) (fun n => by simp [ht])
  set ψ := φ₁ ∘ φ₂ with hψdef
  have hψ : StrictMono ψ := hφ₁.comp hφ₂
  have hyψ : WeakTendsto 𝕜 (fun n => y (ψ n)) y₀ := hy₀.comp_strictMono hφ₂
  have htψ : Tendsto (fun n => t (ψ n)) atTop (𝓝 t₀) := ht₀
  have ht₀1 : ‖t₀‖ = 1 := by
    rw [Metric.isClosed_sphere.closure_eq] at ht₀mem
    simpa using ht₀mem
  have hKy₀ : b ≤ ‖K y₀‖ :=
    ge_of_tendsto (tendsto_of_isCompactOperator_of_weakTendsto hK hyψ).norm
      (Eventually.of_forall fun n => hKy _)
  have hy₀0 : y₀ ≠ 0 := by
    rintro rfl
    rw [map_zero, norm_zero] at hKy₀
    linarith
  have hw : WeakTendsto 𝕜 (fun n => T (y (ψ n)) - t (ψ n) • y (ψ n)) (T y₀ - t₀ • y₀) :=
    (hyψ.map T).sub (hyψ.smul htψ)
  have hJlim := tendsto_of_isCompactOperator_of_weakTendsto hJc hw
  have hJ0 : Tendsto (fun n => J (T (y (ψ n)) - t (ψ n) • y (ψ n))) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => (hJ (ψ n)).le.trans (Nat.one_div_le_one_div (hψ.id_le n)))
      tendsto_one_div_add_atTop_nhds_zero_nat
  have h0 : J (T y₀ - t₀ • y₀) = 0 := tendsto_nhds_unique hJlim hJ0
  have hTy₀ : T y₀ = t₀ • y₀ := sub_eq_zero.1 (hJi (h0.trans (map_zero J).symm))
  exact hna (N.isAttaining_of_apply_eq_smul hT hy₀0 ht₀1 hTy₀)
section Reduction
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
  [TopologicalSpace.SeparableSpace X]
theorem isAttaining_of_forall_not_isBad_aux (hinf : ¬ FiniteDimensional 𝕜 X)
    (hX : IsReflexive 𝕜 X) (hz : HasScalarTrace 𝕜 X) {J : X →L[𝕜] H}
    (hJc : IsCompactOperator J) (hJi : Function.Injective J) (N : EquivNorm 𝕜 X)
    (hN : IsUKK N.dual WeakStarTendsto)
    (hbad : ∀ j k : ℕ, ¬ N.IsBad J (1 / (j + 11)) (1 / (k + 1))) {c : 𝕜} {K : X →L[𝕜] X}
    (hK : IsCompactOperator K) (h1 : N.opNorm (c • ContinuousLinearMap.id 𝕜 X + K) = 1) :
    N.IsAttaining (c • ContinuousLinearMap.id 𝕜 X + K) := by
  set T := c • ContinuousLinearMap.id 𝕜 X + K with hTdef
  have hc1 : ‖c‖ ≤ 1 := h1 ▸ norm_le_opNorm hX hinf N c hK
  by_contra hna
  have hc1' : ‖c‖ < 1 := by
    rcases hc1.lt_or_eq with h | h
    · exact h
    exfalso
    have hc0 : c ≠ 0 := by
      rintro rfl
      simp at h
    obtain ⟨x, hx0, hx⟩ := exists_eigenvector_of_opNorm_le hX hz N hc0 hK (by rw [h1, h])
    exact hna (N.isAttaining_of_apply_eq_smul h1 hx0 h hx)
  have hmax : ∀ n : ℕ, ∃ g : StrongDual 𝕜 X, N.dual g ≤ 1 ∧
      1 - 1 / ((n : ℝ) + 1) < N.dual (g.comp T) := fun n =>
    N.exists_dual_comp_gt (by rw [h1]; linarith [Nat.one_div_pos_of_nat (α := ℝ) (n := n)])
  choose g hg1 hgT using hmax
  have hgT' : Tendsto (fun n => N.dual ((g n).comp T)) atTop (𝓝 1) := by
    have hlow : Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
      (fun n => (hgT n).le) fun n => ?_
    have := N.dual_comp_le (g n) T
    rw [h1, mul_one] at this
    exact this.trans (hg1 n)
  have hgb : ∀ n, ‖g n‖ ≤ N.dual.lower⁻¹ := fun n => by
    have h := N.dual.norm_le_mul (g n)
    have h' : N.dual.lower⁻¹ * N.dual (g n) ≤ N.dual.lower⁻¹ :=
      mul_le_of_le_one_right (inv_nonneg.2 N.dual.lower_pos.le) (hg1 n)
    exact h.trans h'
  obtain ⟨φ, g₀, hφ, hconv, -⟩ := exists_weakStarTendsto_subseq hgb
  have hf1 : ∀ i, N.dual ((g ∘ φ) i) ≤ 1 := fun i => hg1 _
  have hfT : Tendsto (fun i => N.dual (((g ∘ φ) i).comp T)) atTop (𝓝 1) :=
    hgT'.comp hφ.tendsto_atTop
  have hg₀ : N.dual g₀ < 1 := N.dual_lt_one_of_not_isAttaining hX hN h1 hna hf1 hfT hconv
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt
    (show 0 < min ((1 - ‖c‖) / 4) (1 - N.dual g₀) from lt_min (by linarith) (by linarith))
  have hbj : (1 : ℝ) / ((j : ℝ) + 11) ≤ 1 / ((j : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hb0 : (0 : ℝ) < 1 / ((j : ℝ) + 11) := by positivity
  have hb1 : (1 : ℝ) / ((j : ℝ) + 11) < (1 - ‖c‖) / 4 :=
    hbj.trans_lt (hj.trans_le (min_le_left _ _))
  have hb2 : (1 : ℝ) / ((j : ℝ) + 11) < 1 - N.dual g₀ :=
    hbj.trans_lt (hj.trans_le (min_le_right _ _))
  obtain ⟨a₀, ha₀, hsep⟩ := N.exists_sep hX hJc hJi hK h1 hna hb0
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt ha₀
  refine hbad j k ⟨c, K, ⟨hK, h1, by linarith, fun t ht y hy hKy => ?_, ?_⟩⟩
  · exact hk.le.trans (hsep t ht y hy hKy)
  · exact ⟨g ∘ φ, g₀, hf1, hconv, by linarith, hfT⟩
theorem isAttaining_of_forall_not_isBad (hinf : ¬ FiniteDimensional 𝕜 X)
    (hX : IsReflexive 𝕜 X) (hT : IsScalarPlusCompact 𝕜 X) (hz : HasScalarTrace 𝕜 X)
    {J : X →L[𝕜] H} (hJc : IsCompactOperator J) (hJi : Function.Injective J)
    (N : EquivNorm 𝕜 X) (hN : IsUKK N.dual WeakStarTendsto)
    (hbad : ∀ j k : ℕ, ¬ N.IsBad J (1 / (j + 11)) (1 / (k + 1))) (T : X →L[𝕜] X) :
    N.IsAttaining T := by
  rcases (N.opNorm_nonneg T).lt_or_eq with hr | hr
  · set r := N.opNorm T with hrdef
    set S : X →L[𝕜] X := ((r⁻¹ : ℝ) : 𝕜) • T with hS
    have hS1 : N.opNorm S = 1 := by
      rw [hS, N.opNorm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hr), inv_mul_cancel₀ hr.ne']
    obtain ⟨c, K, hK, hSK⟩ := hT S
    have hSa : N.IsAttaining S := by
      rw [hSK] at hS1 ⊢
      exact N.isAttaining_of_forall_not_isBad_aux hinf hX hz hJc hJi hN hbad hK hS1
    refine IsAttaining.of_smul (inv_pos.2 hr) hSa
  · obtain ⟨x, hx⟩ := exists_ne_zero_of_not_finiteDimensional hinf
    have hNx : 0 < N x := N.pos_of_ne_zero hx
    have hinv : (0 : ℝ) ≤ (N x)⁻¹ := inv_nonneg.2 hNx.le
    refine ⟨(((N x)⁻¹ : ℝ) : 𝕜) • x, ?_, ?_⟩
    · rw [N.apply_ofReal_smul hinv, inv_mul_cancel₀ hNx.ne']
    · refine le_antisymm ?_ (hr ▸ N.nonneg _)
      have := N.le_opNorm T ((((N x)⁻¹ : ℝ) : 𝕜) • x)
      rw [← hr, zero_mul] at this
      rw [← hr]
      exact this
end Reduction
end EquivNorm
end NormAttainment
end
section
noncomputable section
open Filter Topology
namespace NormAttainment
structure Param (𝕜 : Type*) [RCLike 𝕜] (X : Type*) [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] where
  x : X
  f : StrongDual 𝕜 X
  a : 𝕜
namespace Param
variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
def c (p : Param 𝕜 X) : 𝕜 := p.a - p.f p.x
def W (z : StrongDual 𝕜 (X →L[𝕜] X)) (p : Param 𝕜 X) : StrongDual 𝕜 (X →L[𝕜] X) :=
  ev p.x p.f + p.c • z
variable (N : EquivNorm 𝕜 X)
def D (p q : Param 𝕜 X) : ℝ := N (p.x - q.x) + N.dual (p.f - q.f) + ‖p.a - q.a‖
def H (p : Param 𝕜 X) : ℝ := 1 - (N p.x + N.dual p.f) / 20
def A (δ : ℝ) (p : Param 𝕜 X) : ℝ := 1 + δ * H N p
def IsParam (p : Param 𝕜 X) : Prop :=
  ∃ (y : ℕ → X) (g : ℕ → StrongDual 𝕜 X), (∀ i, N (y i) ≤ 1) ∧ (∀ i, N.dual (g i) ≤ 1) ∧
    WeakTendsto 𝕜 y p.x ∧ WeakStarTendsto g p.f ∧ Tendsto (fun i => g i (y i)) atTop (𝓝 p.a)
def IsGood (ρ : ℝ) (p : Param 𝕜 X) : Prop :=
  IsParam N p ∧ N p.x ≤ 1 - ρ ∧ N.dual p.f ≤ 1 - ρ ∧ ‖p.a‖ ≤ 1 - ρ ∧ ρ ≤ ‖p.c‖
def Conv (p : ℕ → Param 𝕜 X) (q : Param 𝕜 X) : Prop :=
  WeakTendsto 𝕜 (fun i => (p i).x) q.x ∧ WeakStarTendsto (fun i => (p i).f) q.f ∧
    Tendsto (fun i => (p i).a) atTop (𝓝 q.a)
variable {N}
theorem W_apply (z : StrongDual 𝕜 (X →L[𝕜] X)) (p : Param 𝕜 X) (T : X →L[𝕜] X) :
    p.W z T = p.f (T p.x) + p.c * z T := rfl
theorem W_apply_smul_add {z : StrongDual 𝕜 (X →L[𝕜] X)}
    (hz1 : z (ContinuousLinearMap.id 𝕜 X) = 1) {K : X →L[𝕜] X} (hzK : z K = 0) (p : Param 𝕜 X)
    (c : 𝕜) : p.W z (c • ContinuousLinearMap.id 𝕜 X + K) = c * p.a + p.f (K p.x) := by
  rw [W_apply, map_add, map_smul, hz1, hzK, smul_eq_mul, mul_one, add_zero]
  simp only [Param.c, add_apply, smul_apply,
    ContinuousLinearMap.id_apply, map_add, map_smul, smul_eq_mul]
  ring
theorem IsParam.zero : IsParam N (⟨0, 0, 0⟩ : Param 𝕜 X) := by
  refine ⟨fun _ => 0, fun _ => 0, fun _ => by simp, fun _ => by simp,
    WeakTendsto.const 0, WeakStarTendsto.const 0, ?_⟩
  simp
theorem IsParam.bounds {p : Param 𝕜 X} (h : IsParam N p) :
    N p.x ≤ 1 ∧ N.dual p.f ≤ 1 ∧ ‖p.a‖ ≤ 1 := by
  obtain ⟨y, g, hy, hg, hyx, hgf, ha⟩ := h
  refine ⟨N.le_of_weakTendsto hyx (Eventually.of_forall hy),
    N.dual_le_of_weakStarTendsto hgf (Eventually.of_forall hg), ?_⟩
  refine le_of_tendsto ha.norm (Eventually.of_forall fun i => ?_)
  have h1 := N.norm_apply_le_dual_mul (g i) (y i)
  have h2 : N.dual (g i) * N (y i) ≤ 1 * 1 :=
    mul_le_mul (hg i) (hy i) (N.nonneg _) zero_le_one
  linarith
theorem IsGood.isParam {ρ : ℝ} {p : Param 𝕜 X} (h : IsGood N ρ p) : IsParam N p := h.1
theorem D_comm (p q : Param 𝕜 X) : D N p q = D N q p := by
  rw [D, D, N.map_sub_rev, N.dual.map_sub_rev, norm_sub_rev]
theorem D_nonneg (p q : Param 𝕜 X) : 0 ≤ D N p q := by
  have := N.nonneg (p.x - q.x)
  have := N.dual.nonneg (p.f - q.f)
  have := norm_nonneg (p.a - q.a)
  rw [D]
  linarith
theorem D_triangle (p q r : Param 𝕜 X) : D N p r ≤ D N p q + D N q r := by
  have h1 : N (p.x - r.x) ≤ N (p.x - q.x) + N (q.x - r.x) := by
    rw [← sub_add_sub_cancel p.x q.x r.x]
    exact map_add_le_add N _ _
  have h2 : N.dual (p.f - r.f) ≤ N.dual (p.f - q.f) + N.dual (q.f - r.f) := by
    rw [← sub_add_sub_cancel p.f q.f r.f]
    exact map_add_le_add N.dual _ _
  have h3 : ‖p.a - r.a‖ ≤ ‖p.a - q.a‖ + ‖q.a - r.a‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
  simp only [D]
  linarith
theorem exists_conv_subseq [TopologicalSpace.SeparableSpace X] (hX : IsReflexive 𝕜 X)
    {p : ℕ → Param 𝕜 X} {C : ℝ} (hx : ∀ i, N (p i).x ≤ C) (hf : ∀ i, N.dual (p i).f ≤ C)
    (ha : ∀ i, ‖(p i).a‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (q : Param 𝕜 X), StrictMono φ ∧ Conv (p ∘ φ) q := by
  have h1 : ∀ i, ‖(p i).x‖ ≤ N.lower⁻¹ * C := fun i =>
    (N.norm_le_mul _).trans (mul_le_mul_of_nonneg_left (hx i) (inv_nonneg.2 N.lower_pos.le))
  obtain ⟨φ₁, x, hφ₁, hx₁, -⟩ := exists_weakTendsto_subseq hX h1
  have h2 : ∀ i, ‖(p (φ₁ i)).f‖ ≤ N.dual.lower⁻¹ * C := fun i =>
    (N.dual.norm_le_mul _).trans
      (mul_le_mul_of_nonneg_left (hf _) (inv_nonneg.2 N.dual.lower_pos.le))
  obtain ⟨φ₂, f, hφ₂, hf₂, -⟩ := exists_weakStarTendsto_subseq h2
  have h3 : ∀ i, (p (φ₁ (φ₂ i))).a ∈ Metric.closedBall (0 : 𝕜) C := fun i => by
    simpa using ha _
  obtain ⟨a, -, φ₃, hφ₃, ha₃⟩ := tendsto_subseq_of_bounded Metric.isBounded_closedBall h3
  exact ⟨φ₁ ∘ φ₂ ∘ φ₃, ⟨x, f, a⟩, hφ₁.comp (hφ₂.comp hφ₃),
    (hx₁.comp_strictMono hφ₂).comp_strictMono hφ₃, hf₂.comp_strictMono hφ₃, ha₃⟩
omit [NormedSpace 𝕜 X] in
theorem tendsto_of_denseRange_of_lipschitz {E : Type*} [PseudoMetricSpace E] {F : ℕ → E → 𝕜}
    {G : E → 𝕜} {L : ℝ} (hF : ∀ i x y, ‖F i x - F i y‖ ≤ L * dist x y)
    (hG : ∀ x y, ‖G x - G y‖ ≤ L * dist x y) {w : ℕ → E} (hw : DenseRange w)
    (h : ∀ m, Tendsto (fun i => F i (w m)) atTop (𝓝 (G (w m)))) (x : E) :
    Tendsto (fun i => F i x) atTop (𝓝 (G x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hL : 0 < 3 * (|L| + 1) := by positivity
  obtain ⟨m, hm⟩ := hw.exists_dist_lt x (div_pos hε hL)
  obtain ⟨I, hI⟩ := Metric.tendsto_atTop.1 (h m) (ε / 3) (by positivity)
  refine ⟨I, fun i hi => ?_⟩
  have h1 := hF i x (w m)
  have h2 := hG (w m) x
  have h3 := hI i hi
  rw [dist_eq_norm] at h3 ⊢
  have hd : L * dist x (w m) ≤ ε / 3 := by
    calc L * dist x (w m) ≤ |L| * dist x (w m) :=
          mul_le_mul_of_nonneg_right (le_abs_self L) dist_nonneg
      _ ≤ (|L| + 1) * (ε / (3 * (|L| + 1))) :=
          mul_le_mul (by linarith) hm.le dist_nonneg (by positivity)
      _ = ε / 3 := by field_simp
  have hd' : L * dist (w m) x ≤ ε / 3 := by rwa [dist_comm]
  calc ‖F i x - G x‖ = ‖(F i x - F i (w m)) + (F i (w m) - G (w m)) + (G (w m) - G x)‖ := by
        congr 1; ring
    _ ≤ ‖F i x - F i (w m)‖ + ‖F i (w m) - G (w m)‖ + ‖G (w m) - G x‖ := norm_add₃_le
    _ < ε := by linarith
omit [NormedSpace 𝕜 X] in
theorem tendsto_of_dist_le_one_div {u v : ℕ → 𝕜} {a : 𝕜}
    (h : ∀ᶠ i in atTop, dist (u i) (v i) ≤ 1 / ((i : ℝ) + 1)) (hv : Tendsto v atTop (𝓝 a)) :
    Tendsto u atTop (𝓝 a) := by
  rw [tendsto_iff_dist_tendsto_zero] at hv ⊢
  have h0 : Tendsto (fun i : ℕ => 1 / ((i : ℝ) + 1) + dist (v i) a) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.add hv
  refine squeeze_zero' (Eventually.of_forall fun i => dist_nonneg) (h.mono fun i hi => ?_) h0
  linarith [dist_triangle (u i) (v i) a]
theorem IsParam.of_conv [TopologicalSpace.SeparableSpace X] (hX : IsReflexive 𝕜 X)
    {p : ℕ → Param 𝕜 X} {q : Param 𝕜 X} (hp : ∀ i, IsParam N (p i)) (hpq : Conv p q) :
    IsParam N q := by
  have : TopologicalSpace.SeparableSpace (StrongDual 𝕜 X) :=
    separableSpace_dual_of_isReflexive hX
  obtain ⟨φ, hφ⟩ := TopologicalSpace.exists_dense_seq (StrongDual 𝕜 X)
  obtain ⟨w, hw⟩ := TopologicalSpace.exists_dense_seq X
  choose y g hy hg hyx hgf ha using hp
  have hk : ∀ i, ∃ k, (∀ m ∈ Finset.range (i + 1),
      dist (φ m (y i k)) (φ m (p i).x) ≤ 1 / ((i : ℝ) + 1) ∧
        dist (g i k (w m)) ((p i).f (w m)) ≤ 1 / ((i : ℝ) + 1)) ∧
      dist (g i k (y i k)) (p i).a ≤ 1 / ((i : ℝ) + 1) := by
    intro i
    have hpos : (0 : ℝ) < 1 / ((i : ℝ) + 1) := by positivity
    have h1 : ∀ᶠ k in atTop, ∀ m ∈ Finset.range (i + 1),
        dist (φ m (y i k)) (φ m (p i).x) ≤ 1 / ((i : ℝ) + 1) ∧
          dist (g i k (w m)) ((p i).f (w m)) ≤ 1 / ((i : ℝ) + 1) := by
      rw [Filter.eventually_all_finset]
      intro m _
      exact ((hyx i (φ m)).eventually (Metric.closedBall_mem_nhds _ hpos)).and
        ((hgf i (w m)).eventually (Metric.closedBall_mem_nhds _ hpos))
    exact (h1.and ((ha i).eventually (Metric.closedBall_mem_nhds _ hpos))).exists
  choose k hk using hk
  obtain ⟨hqx, hqf, hqa⟩ := hpq
  have hmem : ∀ m, ∀ᶠ i in atTop, m ∈ Finset.range (i + 1) := fun m =>
    eventually_atTop.2 ⟨m, fun i hi => Finset.mem_range.2 (by omega)⟩
  refine ⟨fun i => y i (k i), fun i => g i (k i), fun i => hy i _, fun i => hg i _, ?_, ?_, ?_⟩
  ·
    have hB : ∀ i, ‖y i (k i)‖ ≤ N.lower⁻¹ := fun i => by
      simpa using (N.norm_le_mul (y i (k i))).trans
        (mul_le_mul_of_nonneg_left (hy i _) (inv_nonneg.2 N.lower_pos.le))
    intro ψ
    refine tendsto_of_denseRange_of_lipschitz (F := fun i ψ => ψ (y i (k i)))
      (G := fun ψ => ψ q.x) (L := max N.lower⁻¹ ‖q.x‖) (fun i ψ₁ ψ₂ => ?_) (fun ψ₁ ψ₂ => ?_) hφ
      (fun m => ?_) ψ
    · rw [← sub_apply, dist_eq_norm, mul_comm]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_left ((hB i).trans (le_max_left _ _)) (norm_nonneg _))
    · rw [← sub_apply, dist_eq_norm, mul_comm]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _))
    · exact tendsto_of_dist_le_one_div ((hmem m).mono fun i hi => ((hk i).1 m hi).1) (hqx (φ m))
  ·
    have hB : ∀ i, ‖g i (k i)‖ ≤ N.dual.lower⁻¹ := fun i => by
      simpa using (N.dual.norm_le_mul (g i (k i))).trans
        (mul_le_mul_of_nonneg_left (hg i _) (inv_nonneg.2 N.dual.lower_pos.le))
    intro v
    refine tendsto_of_denseRange_of_lipschitz (F := fun i v => g i (k i) v)
      (G := fun v => q.f v) (L := max N.dual.lower⁻¹ ‖q.f‖) (fun i v₁ v₂ => ?_)
      (fun v₁ v₂ => ?_) hw (fun m => ?_) v
    · rw [← map_sub, dist_eq_norm]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right ((hB i).trans (le_max_left _ _)) (norm_nonneg _))
    · rw [← map_sub, dist_eq_norm]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    · exact tendsto_of_dist_le_one_div ((hmem m).mono fun i hi => ((hk i).1 m hi).2) (hqf (w m))
  · exact tendsto_of_dist_le_one_div (Eventually.of_forall fun i => (hk i).2) hqa
theorem tendsto_apply_compact {g : ℕ → StrongDual 𝕜 X} {f : StrongDual 𝕜 X} {B : ℝ}
    (hg : ∀ i, N.dual (g i) ≤ B) (hgf : WeakStarTendsto g f) {K : X →L[𝕜] X}
    (hK : IsCompactOperator K) {y : ℕ → X} {x : X} (hyx : WeakTendsto 𝕜 y x) :
    Tendsto (fun i => g i (K (y i))) atTop (𝓝 (f (K x))) := by
  have hKy := tendsto_of_isCompactOperator_of_weakTendsto hK hyx
  have hN : Tendsto (fun i => N (K (y i) - K x)) atTop (𝓝 0) :=
    N.tendsto_zero_of_tendsto_zero (tendsto_sub_nhds_zero_iff.2 hKy)
  have h1 : Tendsto (fun i => g i (K (y i)) - g i (K x)) atTop (𝓝 0) := by
    have := hN.const_mul B
    rw [mul_zero] at this
    refine squeeze_zero_norm (fun i => ?_) this
    rw [← map_sub]
    exact (N.norm_apply_le_dual_mul _ _).trans (mul_le_mul_of_nonneg_right (hg i) (N.nonneg _))
  have h2 := h1.add (hgf (K x))
  simp only [sub_add_cancel, zero_add] at h2
  exact h2
theorem tendsto_apply_of_defining (hT : IsScalarPlusCompact 𝕜 X)
    {z : StrongDual 𝕜 (X →L[𝕜] X)} (hz1 : z (ContinuousLinearMap.id 𝕜 X) = 1)
    (hzK : ∀ K : X →L[𝕜] X, IsCompactOperator K → z K = 0) {p : Param 𝕜 X}
    {y : ℕ → X} {g : ℕ → StrongDual 𝕜 X} (hg : ∀ i, N.dual (g i) ≤ 1)
    (hyx : WeakTendsto 𝕜 y p.x) (hgf : WeakStarTendsto g p.f)
    (ha : Tendsto (fun i => g i (y i)) atTop (𝓝 p.a)) (T : X →L[𝕜] X) :
    Tendsto (fun i => g i (T (y i))) atTop (𝓝 (p.W z T)) := by
  obtain ⟨c, K, hK, rfl⟩ := hT T
  rw [W_apply_smul_add hz1 (hzK K hK)]
  refine ((ha.const_mul c).add (tendsto_apply_compact hg hgf hK hyx)).congr fun i => ?_
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, map_add, map_smul,
    smul_eq_mul]
theorem tendsto_W_of_conv (hT : IsScalarPlusCompact 𝕜 X)
    {z : StrongDual 𝕜 (X →L[𝕜] X)} (hz1 : z (ContinuousLinearMap.id 𝕜 X) = 1)
    (hzK : ∀ K : X →L[𝕜] X, IsCompactOperator K → z K = 0) {p : ℕ → Param 𝕜 X}
    {q : Param 𝕜 X} (hf : ∀ i, N.dual (p i).f ≤ 1) (hpq : Conv p q) (T : X →L[𝕜] X) :
    Tendsto (fun i => (p i).W z T) atTop (𝓝 (q.W z T)) := by
  obtain ⟨hx, hfc, ha⟩ := hpq
  obtain ⟨c, K, hK, rfl⟩ := hT T
  simp only [W_apply_smul_add hz1 (hzK K hK)]
  exact (ha.const_mul c).add (tendsto_apply_compact hf hfc hK hx)
theorem norm_c_sub_le {p q : Param 𝕜 X} (hpf : N.dual p.f ≤ 1) (hqx : N q.x ≤ 1) :
    ‖p.c - q.c‖ ≤ D N p q := by
  have h1 : ‖p.f (p.x - q.x)‖ ≤ N (p.x - q.x) :=
    calc _ ≤ N.dual p.f * N (p.x - q.x) := N.norm_apply_le_dual_mul _ _
      _ ≤ 1 * N (p.x - q.x) := mul_le_mul_of_nonneg_right hpf (N.nonneg _)
      _ = _ := one_mul _
  have h2 : ‖(p.f - q.f) q.x‖ ≤ N.dual (p.f - q.f) :=
    calc _ ≤ N.dual (p.f - q.f) * N q.x := N.norm_apply_le_dual_mul _ _
      _ ≤ N.dual (p.f - q.f) * 1 := mul_le_mul_of_nonneg_left hqx (N.dual.nonneg _)
      _ = _ := mul_one _
  have heq : p.c - q.c = (p.a - q.a) - (p.f (p.x - q.x) + (p.f - q.f) q.x) := by
    simp only [c, map_sub, sub_apply]
    ring
  rw [heq, D]
  calc _ ≤ ‖p.a - q.a‖ + (‖p.f (p.x - q.x)‖ + ‖(p.f - q.f) q.x‖) :=
        (norm_sub_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ ≤ _ := by linarith
theorem norm_W_sub_le {z : StrongDual 𝕜 (X →L[𝕜] X)}
    (hz : ∀ T : X →L[𝕜] X, ‖z T‖ ≤ N.opNorm T) {p q : Param 𝕜 X} (hpf : N.dual p.f ≤ 1)
    (hqx : N q.x ≤ 1) (T : X →L[𝕜] X) :
    ‖p.W z T - q.W z T‖ ≤ 2 * D N p q * N.opNorm T := by
  have hT := N.opNorm_nonneg T
  have h1 : ‖p.f (T (p.x - q.x))‖ ≤ N.opNorm T * N (p.x - q.x) :=
    calc _ ≤ N.dual p.f * N (T (p.x - q.x)) := N.norm_apply_le_dual_mul _ _
      _ ≤ 1 * (N.opNorm T * N (p.x - q.x)) :=
          mul_le_mul hpf (N.le_opNorm _ _) (N.nonneg _) zero_le_one
      _ = _ := one_mul _
  have h2 : ‖(p.f - q.f) (T q.x)‖ ≤ N.dual (p.f - q.f) * N.opNorm T :=
    calc _ ≤ N.dual (p.f - q.f) * N (T q.x) := N.norm_apply_le_dual_mul _ _
      _ ≤ N.dual (p.f - q.f) * (N.opNorm T * 1) :=
          mul_le_mul_of_nonneg_left ((N.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_left hqx hT)) (N.dual.nonneg _)
      _ = _ := by ring
  have h3 : ‖(p.c - q.c) * z T‖ ≤ D N p q * N.opNorm T := by
    rw [norm_mul]
    exact mul_le_mul (norm_c_sub_le hpf hqx) (hz T) (norm_nonneg _) (D_nonneg _ _)
  have heq : p.W z T - q.W z T =
      p.f (T (p.x - q.x)) + (p.f - q.f) (T q.x) + (p.c - q.c) * z T := by
    simp only [W_apply, map_sub, sub_apply]
    ring
  have hD : N (p.x - q.x) + N.dual (p.f - q.f) ≤ D N p q := by
    rw [D]
    linarith [norm_nonneg (p.a - q.a)]
  rw [heq]
  calc _ ≤ ‖p.f (T (p.x - q.x))‖ + ‖(p.f - q.f) (T q.x)‖ + ‖(p.c - q.c) * z T‖ :=
        norm_add₃_le
    _ ≤ N.opNorm T * N (p.x - q.x) + N.dual (p.f - q.f) * N.opNorm T +
        D N p q * N.opNorm T := by gcongr
    _ ≤ 2 * D N p q * N.opNorm T := by nlinarith [mul_le_mul_of_nonneg_left hD hT]
theorem abs_H_sub_le (p q : Param 𝕜 X) : |H N p - H N q| ≤ D N p q / 20 := by
  have h1 := abs_le.1 (N.abs_sub_le p.x q.x)
  have h2 := abs_le.1 (N.dual.abs_sub_le p.f q.f)
  have h3 := norm_nonneg (p.a - q.a)
  simp only [H, D]
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
theorem H_mem {p : Param 𝕜 X} (hx : N p.x ≤ 1) (hf : N.dual p.f ≤ 1) :
    9 / 10 ≤ H N p ∧ H N p ≤ 1 := by
  have := N.nonneg p.x
  have := N.dual.nonneg p.f
  constructor <;> · rw [H]; linarith
theorem A_mem {δ : ℝ} (hδ : 0 ≤ δ) {p : Param 𝕜 X} (hx : N p.x ≤ 1) (hf : N.dual p.f ≤ 1) :
    1 + 9 / 10 * δ ≤ A N δ p ∧ A N δ p ≤ 1 + δ := by
  obtain ⟨h1, h2⟩ := H_mem hx hf
  constructor <;> · rw [A]; nlinarith
end Param
end NormAttainment
end
section
noncomputable section
open Filter Topology Real Bornology Metric
open scoped ComplexOrder Pointwise
namespace NormAttainment
variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
section SeminormClass
variable {F : Type*} [FunLike F E ℝ] [SeminormClass F 𝕜 E]
theorem absConvex_setOf_le (p : F) (c : ℝ) : AbsConvex 𝕜 {x | p x ≤ c} := by
  refine ⟨fun a ha y hy => ?_, fun x hx y hy a b ha hb hab => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := hy
    show p (a • z) ≤ c
    rw [map_smul_eq_mul]
    exact (mul_le_of_le_one_left (apply_nonneg p z) ha).trans hz
  · have h1 : ‖a‖ + ‖b‖ = 1 := by
      have : ((‖a‖ + ‖b‖ : ℝ) : 𝕜) = 1 := by
        rw [RCLike.ofReal_add, RCLike.norm_of_nonneg' ha, RCLike.norm_of_nonneg' hb, hab]
      exact_mod_cast this
    show p (a • x + b • y) ≤ c
    calc p (a • x + b • y) ≤ p (a • x) + p (b • y) := map_add_le_add p _ _
      _ = ‖a‖ * p x + ‖b‖ * p y := by rw [map_smul_eq_mul, map_smul_eq_mul]
      _ ≤ ‖a‖ * c + ‖b‖ * c := by
        gcongr
        · exact hx
        · exact hy
      _ = c := by rw [← add_mul, h1, one_mul]
theorem closedAbsConvexHull_subset_setOf_le {p : F} (hp : Continuous p) {S : Set E} {c : ℝ}
    (h : ∀ s ∈ S, p s ≤ c) : closedAbsConvexHull 𝕜 S ⊆ {x | p x ≤ c} :=
  closedAbsConvexHull_min h (absConvex_setOf_le p c) (isClosed_le hp continuous_const)
end SeminormClass
variable {S : Set E}
theorem closedAbsConvexHull_subset_setOf_norm_apply_le (f : StrongDual 𝕜 E) {c : ℝ}
    (h : ∀ s ∈ S, ‖f s‖ ≤ c) : closedAbsConvexHull 𝕜 S ⊆ {x | ‖f x‖ ≤ c} :=
  closedAbsConvexHull_subset_setOf_le (p := (normSeminorm 𝕜 𝕜).comp f.toLinearMap)
    (continuous_norm.comp f.continuous) h
theorem nonempty_of_closedAbsConvexHull_mem_nhds (h : closedAbsConvexHull 𝕜 S ∈ 𝓝 (0 : E)) :
    S.Nonempty := by
  rw [Set.nonempty_iff_ne_empty]
  rintro rfl
  have h1 : closedAbsConvexHull 𝕜 (∅ : Set E) ⊆ ∅ :=
    closedAbsConvexHull_min subset_rfl AbsConvex.empty isClosed_empty
  exact h1 (mem_of_mem_nhds h)
theorem closedAbsConvexHull_mem_nhds_of_mem_nhds (h : S ∈ 𝓝 (0 : E)) :
    closedAbsConvexHull 𝕜 S ∈ 𝓝 (0 : E) :=
  mem_of_superset h subset_closedAbsConvexHull
theorem gauge_eq_sInf_ofReal_smul {X : Type*} [AddCommGroup X] [Module 𝕜 X] [Module ℝ X]
    [IsScalarTower ℝ 𝕜 X] (s : Set X) (x : X) :
    gauge s x = sInf {r : ℝ | 0 < r ∧ x ∈ (r : 𝕜) • s} := by
  have hs : ∀ r : ℝ, ((r : 𝕜) • s : Set X) = r • s := fun r => by
    ext y
    simp only [Set.mem_smul_set, RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  simp only [gauge_def, hs]
  rfl
namespace EquivNorm
theorem apply_le_div_mul_of_forall_le {F : Type*} [FunLike F E ℝ] [SeminormClass F 𝕜 E] (p : F)
    (M : EquivNorm 𝕜 E) {t c : ℝ} (ht : 0 < t) (h : ∀ x, M x ≤ t → p x ≤ c) (x : E) :
    p x ≤ c / t * M x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hM := M.pos_of_ne_zero hx
  have key := h (((t / M x : ℝ) : 𝕜) • x) (by
    rw [M.apply_ofReal_smul (div_nonneg ht.le hM.le), div_mul_cancel₀ _ hM.ne'])
  rw [map_smul_eq_mul, RCLike.norm_ofReal, abs_of_pos (div_pos ht hM), div_mul_eq_mul_div,
    div_le_iff₀ hM] at key
  rw [div_mul_eq_mul_div, le_div_iff₀ ht]
  linarith
theorem setOf_le_mem_nhds (N : EquivNorm 𝕜 E) {t : ℝ} (ht : 0 < t) :
    {x | N x ≤ t} ∈ 𝓝 (0 : E) :=
  (N.continuous.tendsto 0).eventually_le_const (by rwa [map_zero])
theorem isBounded_of_forall_le (N : EquivNorm 𝕜 E) {t : ℝ} (h : ∀ s ∈ S, N s ≤ t) :
    IsBounded S :=
  isBounded_iff_forall_norm_le.2 ⟨N.lower⁻¹ * t, fun s hs =>
    (N.norm_le_mul s).trans (mul_le_mul_of_nonneg_left (h s hs) (inv_nonneg.2 N.lower_pos.le))⟩
theorem closedAbsConvexHull_mem_nhds_of_forall_le (N : EquivNorm 𝕜 E) {a : ℝ} (ha : 0 < a)
    (h : ∀ x, N x ≤ a → x ∈ closedAbsConvexHull 𝕜 S) : closedAbsConvexHull 𝕜 S ∈ 𝓝 (0 : E) :=
  mem_of_superset (N.setOf_le_mem_nhds ha) h
theorem closedAbsConvexHull_setOf_le_one_union_mem_nhds (N : EquivNorm 𝕜 E) (T : Set E) :
    closedAbsConvexHull 𝕜 ({x | N x ≤ 1} ∪ T) ∈ 𝓝 (0 : E) :=
  closedAbsConvexHull_mem_nhds_of_mem_nhds
    (mem_of_superset (N.setOf_le_mem_nhds one_pos) Set.subset_union_left)
theorem isBounded_setOf_le_one_union (N : EquivNorm 𝕜 E) {T : Set E} {c : ℝ}
    (hT : ∀ s ∈ T, N s ≤ c) : IsBounded ({x | N x ≤ 1} ∪ T) :=
  N.isBounded_of_forall_le (t := max 1 c) fun s hs => by
    rcases hs with hs | hs
    · exact le_trans hs (le_max_left _ _)
    · exact (hT s hs).trans (le_max_right _ _)
section RealScalars
variable [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
theorem convex_closedAbsConvexHull_real (S : Set E) : Convex ℝ (closedAbsConvexHull 𝕜 S) :=
  convex_RCLike_iff_convex_real.1 (absConvex_convexClosedHull (𝕜 := 𝕜)).2
def gaugeHull (S : Set E) (h0 : closedAbsConvexHull 𝕜 S ∈ 𝓝 0) (hb : IsBounded S) :
    EquivNorm 𝕜 E where
  toSeminorm := gaugeSeminorm (𝕜 := 𝕜) (absConvex_convexClosedHull (𝕜 := 𝕜)).1
    (convex_closedAbsConvexHull_real S) (absorbent_nhds_zero h0)
  exists_bounds' := by
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 h0
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hb
    have hR1 : 0 < max R 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hsub : closedAbsConvexHull 𝕜 S ⊆ closedBall 0 (max R 1) := by
      intro x hx
      have := closedAbsConvexHull_subset_setOf_le (p := normSeminorm 𝕜 E) continuous_norm
        (fun s hs => (hR s hs).trans (le_max_left R 1)) hx
      simpa using this
    refine ⟨(max R 1)⁻¹, r⁻¹, inv_pos.2 hR1, fun x => ⟨?_, ?_⟩⟩
    · have := le_gauge_of_subset_closedBall (absorbent_nhds_zero h0) hR1.le hsub (x := x)
      rw [inv_mul_eq_div]
      exact this
    · have := mul_gauge_le_norm hball (x := x)
      rw [inv_mul_eq_div, le_div_iff₀ hr, mul_comm]
      exact this
theorem gaugeHull_apply (h0 : closedAbsConvexHull 𝕜 S ∈ 𝓝 0) (hb : IsBounded S) (x : E) :
    gaugeHull S h0 hb x = gauge (closedAbsConvexHull 𝕜 S) x := rfl
theorem gaugeHull_le_one_iff (h0 : closedAbsConvexHull 𝕜 S ∈ 𝓝 0) (hb : IsBounded S) {x : E} :
    gaugeHull S h0 hb x ≤ 1 ↔ x ∈ closedAbsConvexHull 𝕜 S := by
  rw [gaugeHull_apply, gauge_le_one_iff_mem_closure (convex_closedAbsConvexHull_real S) h0,
    isClosed_closedAbsConvexHull.closure_eq]
end RealScalars
variable (𝕜) in
open scoped Classical in
def ofSet (S : Set E) : EquivNorm 𝕜 E :=
  letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  haveI : IsScalarTower ℝ 𝕜 E := IsScalarTower.restrictScalars ℝ 𝕜 E
  if h : closedAbsConvexHull 𝕜 S ∈ 𝓝 0 ∧ IsBounded S then gaugeHull S h.1 h.2 else ref 𝕜 E
theorem ofSet_eq_ref_of_not (h : ¬(closedAbsConvexHull 𝕜 S ∈ 𝓝 0 ∧ IsBounded S)) :
    ofSet 𝕜 S = ref 𝕜 E := by
  classical
  rw [ofSet, dite_eq_right h]
theorem ofSet_apply_eq_sInf (h0 : closedAbsConvexHull 𝕜 S ∈ 𝓝 0) (hb : IsBounded S) (x : E) :
    ofSet 𝕜 S x = sInf {r : ℝ | 0 < r ∧ x ∈ (r : 𝕜) • closedAbsConvexHull 𝕜 S} := by
  classical
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  have : IsScalarTower ℝ 𝕜 E := IsScalarTower.restrictScalars ℝ 𝕜 E
  rw [ofSet, dite_eq_left ⟨h0, hb⟩, gaugeHull_apply]
  exact gauge_eq_sInf_ofReal_smul _ x
theorem ofSet_apply_eq_gauge [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
    (h0 : closedAbsConvexHull 𝕜 S ∈ 𝓝 0) (hb : IsBounded S) (x : E) :
    ofSet 𝕜 S x = gauge (closedAbsConvexHull 𝕜 S) x := by
  rw [ofSet_apply_eq_sInf h0 hb, gauge_eq_sInf_ofReal_smul (𝕜 := 𝕜)]
theorem ofSet_le_one_iff (h0 : closedAbsConvexHull 𝕜 S ∈ 𝓝 0) (hb : IsBounded S) {x : E} :
    ofSet 𝕜 S x ≤ 1 ↔ x ∈ closedAbsConvexHull 𝕜 S := by
  classical
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  have : IsScalarTower ℝ 𝕜 E := IsScalarTower.restrictScalars ℝ 𝕜 E
  rw [ofSet, dite_eq_left ⟨h0, hb⟩]
  exact gaugeHull_le_one_iff h0 hb
theorem ofSet_le_one_iff_mem_closure (h0 : closedAbsConvexHull 𝕜 S ∈ 𝓝 0) (hb : IsBounded S)
    {x : E} : ofSet 𝕜 S x ≤ 1 ↔ x ∈ closure (absConvexHull 𝕜 S) := by
  rw [← closedAbsConvexHull_eq_closure_absConvexHull]
  exact ofSet_le_one_iff h0 hb
theorem ofSet_le_one_of_mem (h0 : closedAbsConvexHull 𝕜 S ∈ 𝓝 0) (hb : IsBounded S) {x : E}
    (hx : x ∈ S) : ofSet 𝕜 S x ≤ 1 :=
  (ofSet_le_one_iff h0 hb).2 (subset_closedAbsConvexHull hx)
theorem ofSet_le_iff_mem_smul (h0 : closedAbsConvexHull 𝕜 S ∈ 𝓝 0) (hb : IsBounded S) {x : E}
    {t : ℝ} (ht : 0 < t) : ofSet 𝕜 S x ≤ t ↔ x ∈ (t : 𝕜) • closedAbsConvexHull 𝕜 S := by
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ (RCLike.ofReal_ne_zero.2 ht.ne'),
    ← ofSet_le_one_iff h0 hb, ← RCLike.ofReal_inv,
    (ofSet 𝕜 S).apply_ofReal_smul (inv_nonneg.2 ht.le), inv_mul_le_iff₀ ht, mul_one]
theorem dual_ofSet_le_iff (h0 : closedAbsConvexHull 𝕜 S ∈ 𝓝 0) (hb : IsBounded S)
    {f : StrongDual 𝕜 E} {c : ℝ} (hc : 0 ≤ c) :
    (ofSet 𝕜 S).dual f ≤ c ↔ ∀ s ∈ S, ‖f s‖ ≤ c := by
  refine ⟨fun h s hs => ?_, fun h => (ofSet 𝕜 S).dual_le hc fun x => ?_⟩
  · calc ‖f s‖ ≤ (ofSet 𝕜 S).dual f * ofSet 𝕜 S s := (ofSet 𝕜 S).norm_apply_le_dual_mul f s
      _ ≤ c * 1 := mul_le_mul h (ofSet_le_one_of_mem h0 hb hs) (apply_nonneg _ _) hc
      _ = c := mul_one c
  · have := apply_le_div_mul_of_forall_le ((normSeminorm 𝕜 𝕜).comp f.toLinearMap) (ofSet 𝕜 S)
      one_pos (c := c) (fun y hy => closedAbsConvexHull_subset_setOf_norm_apply_le f h
        ((ofSet_le_one_iff h0 hb).1 hy)) x
    rwa [div_one] at this
theorem dual_ofSet_le_one_iff_mem_polar (h0 : closedAbsConvexHull 𝕜 S ∈ 𝓝 0) (hb : IsBounded S)
    {f : StrongDual 𝕜 E} : (ofSet 𝕜 S).dual f ≤ 1 ↔ f ∈ StrongDual.polar 𝕜 S := by
  rw [dual_ofSet_le_iff h0 hb zero_le_one, StrongDual.mem_polar_iff]
theorem norm_apply_le_dual_ofSet (h0 : closedAbsConvexHull 𝕜 S ∈ 𝓝 0) (hb : IsBounded S)
    (f : StrongDual 𝕜 E) {s : E} (hs : s ∈ S) : ‖f s‖ ≤ (ofSet 𝕜 S).dual f :=
  (dual_ofSet_le_iff h0 hb (apply_nonneg _ _)).1 le_rfl s hs
theorem dual_ofSet_eq_iSup (h0 : closedAbsConvexHull 𝕜 S ∈ 𝓝 0) (hb : IsBounded S)
    (f : StrongDual 𝕜 E) : (ofSet 𝕜 S).dual f = ⨆ s : S, ‖f s‖ := by
  refine le_antisymm ?_
    (Real.iSup_le (fun s => norm_apply_le_dual_ofSet h0 hb f s.2) (apply_nonneg _ _))
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hb
  have hbdd : BddAbove (Set.range fun s : S => ‖f s‖) := ⟨‖f‖ * R, by
    rintro _ ⟨s, rfl⟩
    exact (f.le_opNorm s).trans (mul_le_mul_of_nonneg_left (hR s s.2) (norm_nonneg f))⟩
  exact (dual_ofSet_le_iff h0 hb (Real.iSup_nonneg fun _ => norm_nonneg _)).2 fun s hs =>
    le_ciSup hbdd (⟨s, hs⟩ : S)
theorem exists_lt_norm_apply_of_lt_dual_ofSet (h0 : closedAbsConvexHull 𝕜 S ∈ 𝓝 0)
    (hb : IsBounded S) {f : StrongDual 𝕜 E} {t : ℝ} (h : t < (ofSet 𝕜 S).dual f) :
    ∃ s ∈ S, t < ‖f s‖ := by
  by_contra hcon
  push Not at hcon
  rcases lt_or_ge t 0 with ht | ht
  · obtain ⟨s, hs⟩ := nonempty_of_closedAbsConvexHull_mem_nhds h0
    exact absurd (hcon s hs) (not_le.2 (ht.trans_le (norm_nonneg _)))
  · exact absurd ((dual_ofSet_le_iff h0 hb ht).2 hcon) (not_le.2 h)
theorem ofSet_le_iff_forall (h0 : closedAbsConvexHull 𝕜 S ∈ 𝓝 0) (hb : IsBounded S) {x : E}
    {t : ℝ} : ofSet 𝕜 S x ≤ t ↔ ∀ f : StrongDual 𝕜 E, (∀ s ∈ S, ‖f s‖ ≤ 1) → ‖f x‖ ≤ t := by
  refine ⟨fun hx f hf => ?_, fun h => ?_⟩
  · calc ‖f x‖ ≤ (ofSet 𝕜 S).dual f * ofSet 𝕜 S x := (ofSet 𝕜 S).norm_apply_le_dual_mul f x
      _ ≤ 1 * t := mul_le_mul ((dual_ofSet_le_iff h0 hb zero_le_one).2 hf) hx
          (apply_nonneg _ _) zero_le_one
      _ = t := one_mul t
  · obtain ⟨f, hf, hfx⟩ := (ofSet 𝕜 S).exists_dual_le_one x
    have := h f ((dual_ofSet_le_iff h0 hb zero_le_one).1 hf)
    rwa [hfx, RCLike.norm_ofReal, abs_of_nonneg (apply_nonneg _ _)] at this
theorem mem_closedAbsConvexHull_iff_forall (h0 : closedAbsConvexHull 𝕜 S ∈ 𝓝 0)
    (hb : IsBounded S) {x : E} :
    x ∈ closedAbsConvexHull 𝕜 S ↔ ∀ f : StrongDual 𝕜 E, (∀ s ∈ S, ‖f s‖ ≤ 1) → ‖f x‖ ≤ 1 := by
  rw [← ofSet_le_one_iff h0 hb, ofSet_le_iff_forall h0 hb]
theorem ofSet_le_of_subset {T : Set E} (h0 : closedAbsConvexHull 𝕜 S ∈ 𝓝 0) (hb : IsBounded T)
    (hST : S ⊆ T) (x : E) : ofSet 𝕜 T x ≤ ofSet 𝕜 S x := by
  have hmono := (closedAbsConvexHull 𝕜).monotone hST
  have h0T : closedAbsConvexHull 𝕜 T ∈ 𝓝 0 := mem_of_superset h0 hmono
  have := apply_le_div_mul_of_forall_le (ofSet 𝕜 T) (ofSet 𝕜 S) one_pos (c := 1)
    (fun y hy => (ofSet_le_one_iff h0T hb).2 (hmono ((ofSet_le_one_iff h0 (hb.subset hST)).1 hy)))
    x
  rwa [div_one, one_mul] at this
theorem le_mul_ofSet (N : EquivNorm 𝕜 E) (h0 : closedAbsConvexHull 𝕜 S ∈ 𝓝 0) {b : ℝ}
    (hS : ∀ s ∈ S, N s ≤ b) (x : E) : N x ≤ b * ofSet 𝕜 S x := by
  have hb := N.isBounded_of_forall_le hS
  have := apply_le_div_mul_of_forall_le N (ofSet 𝕜 S) one_pos (c := b) (fun y hy =>
    closedAbsConvexHull_subset_setOf_le N.continuous hS ((ofSet_le_one_iff h0 hb).1 hy)) x
  rwa [div_one] at this
theorem ofSet_le_inv_mul (N : EquivNorm 𝕜 E) {a : ℝ} (ha : 0 < a)
    (hK : ∀ x, N x ≤ a → x ∈ closedAbsConvexHull 𝕜 S) (hb : IsBounded S) (x : E) :
    ofSet 𝕜 S x ≤ a⁻¹ * N x := by
  have h0 := N.closedAbsConvexHull_mem_nhds_of_forall_le ha hK
  have := apply_le_div_mul_of_forall_le (ofSet 𝕜 S) N ha (c := 1)
    (fun y hy => (ofSet_le_one_iff h0 hb).2 (hK y hy)) x
  rwa [one_div] at this
theorem div_le_ofSet (N : EquivNorm 𝕜 E) (h0 : closedAbsConvexHull 𝕜 S ∈ 𝓝 0) {b : ℝ}
    (hb0 : 0 < b) (hS : ∀ s ∈ S, N s ≤ b) (x : E) : N x / b ≤ ofSet 𝕜 S x := by
  rw [div_le_iff₀ hb0, mul_comm]
  exact le_mul_ofSet N h0 hS x
theorem ofSet_le_div (N : EquivNorm 𝕜 E) {a : ℝ} (ha : 0 < a)
    (hK : ∀ x, N x ≤ a → x ∈ closedAbsConvexHull 𝕜 S) (hb : IsBounded S) (x : E) :
    ofSet 𝕜 S x ≤ N x / a := by
  rw [div_eq_inv_mul]
  exact ofSet_le_inv_mul N ha hK hb x
theorem dist_ofSet_le (N : EquivNorm 𝕜 E) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hS : ∀ s ∈ S, N s ≤ b) (hK : ∀ x, N x ≤ a → x ∈ closedAbsConvexHull 𝕜 S) :
    dist (ofSet 𝕜 S) N ≤ max (log b) (-log a) := by
  have hb0 : 0 < b := ha.trans_le hab
  have hb := N.isBounded_of_forall_le hS
  have h0 := N.closedAbsConvexHull_mem_nhds_of_forall_le ha hK
  have ht : 0 ≤ max (log b) (-log a) := by
    rcases le_total 1 b with h | h
    · exact (log_nonneg h).trans (le_max_left _ _)
    · exact (neg_nonneg.2 (log_nonpos ha.le (hab.trans h))).trans (le_max_right _ _)
  have hainv : a⁻¹ = exp (-log a) := by rw [exp_neg, exp_log ha]
  rw [dist_le_iff ht]
  intro x
  constructor
  · calc ofSet 𝕜 S x ≤ a⁻¹ * N x := ofSet_le_inv_mul N ha hK hb x
      _ ≤ exp (max (log b) (-log a)) * N x := by
        refine mul_le_mul_of_nonneg_right ?_ (N.nonneg x)
        rw [hainv]
        exact exp_le_exp.2 (le_max_right _ _)
  · calc N x ≤ b * ofSet 𝕜 S x := le_mul_ofSet N h0 hS x
      _ ≤ exp (max (log b) (-log a)) * ofSet 𝕜 S x :=
        mul_le_mul_of_nonneg_right
          ((exp_log hb0).symm.le.trans (exp_le_exp.2 (le_max_left _ _))) (apply_nonneg _ _)
theorem dist_ofSet_le_log (N : EquivNorm 𝕜 E) {c : ℝ} (hc : 1 ≤ c) (hS : ∀ s ∈ S, N s ≤ c)
    (hK : ∀ x, N x ≤ c⁻¹ → x ∈ closedAbsConvexHull 𝕜 S) : dist (ofSet 𝕜 S) N ≤ log c := by
  have hc0 : 0 < c := one_pos.trans_le hc
  have := dist_ofSet_le N (inv_pos.2 hc0) ((inv_le_one_of_one_le₀ hc).trans hc) hS hK
  rwa [log_inv, neg_neg, max_self] at this
theorem ofSet_setOf_le_one (N : EquivNorm 𝕜 E) : ofSet 𝕜 {x | N x ≤ 1} = N := by
  have h := dist_ofSet_le_log (S := {x | N x ≤ 1}) N le_rfl (fun s hs => hs)
    (fun x hx => subset_closedAbsConvexHull (by rwa [inv_one] at hx))
  rw [log_one] at h
  exact dist_le_zero.1 h
theorem norm_le_mul_ofSet (h0 : closedAbsConvexHull 𝕜 S ∈ 𝓝 0) {R : ℝ}
    (hR : ∀ s ∈ S, ‖s‖ ≤ R) (x : E) : ‖x‖ ≤ R * ofSet 𝕜 S x :=
  le_mul_ofSet (ref 𝕜 E) h0 hR x
theorem norm_div_le_ofSet (h0 : closedAbsConvexHull 𝕜 S ∈ 𝓝 0) {R : ℝ} (hR0 : 0 < R)
    (hR : ∀ s ∈ S, ‖s‖ ≤ R) (x : E) : ‖x‖ / R ≤ ofSet 𝕜 S x :=
  div_le_ofSet (ref 𝕜 E) h0 hR0 hR x
theorem ofSet_le_inv_mul_norm {r : ℝ} (hr : 0 < r)
    (hball : ball (0 : E) r ⊆ closedAbsConvexHull 𝕜 S) (hb : IsBounded S) (x : E) :
    ofSet 𝕜 S x ≤ r⁻¹ * ‖x‖ := by
  have hcb : closedBall (0 : E) r ⊆ closedAbsConvexHull 𝕜 S := by
    let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
    rw [← closure_ball (0 : E) hr.ne']
    exact closure_minimal hball isClosed_closedAbsConvexHull
  exact ofSet_le_inv_mul (ref 𝕜 E) hr (fun y hy => hcb (mem_closedBall_zero_iff.2 hy)) hb x
theorem ofSet_le_norm_div {r : ℝ} (hr : 0 < r)
    (hball : ball (0 : E) r ⊆ closedAbsConvexHull 𝕜 S) (hb : IsBounded S) (x : E) :
    ofSet 𝕜 S x ≤ ‖x‖ / r := by
  rw [div_eq_inv_mul]
  exact ofSet_le_inv_mul_norm hr hball hb x
variable (N : EquivNorm 𝕜 E)
def perturbSet (V : Set (StrongDual 𝕜 E)) (U : Set E) : Set E :=
  {x | N x ≤ 1 ∧ ∀ g ∈ V, ‖g x‖ ≤ 1} ∪ U
theorem mem_perturbSet {V : Set (StrongDual 𝕜 E)} {U : Set E} {x : E} :
    x ∈ N.perturbSet V U ↔ (N x ≤ 1 ∧ ∀ g ∈ V, ‖g x‖ ≤ 1) ∨ x ∈ U := Iff.rfl
def perturb (V : Set (StrongDual 𝕜 E)) (U : Set E) : EquivNorm 𝕜 E :=
  ofSet 𝕜 (N.perturbSet V U)
variable {N} {V : Set (StrongDual 𝕜 E)} {U : Set E} {cV cU : ℝ}
theorem perturb_def : N.perturb V U = ofSet 𝕜 (N.perturbSet V U) := rfl
theorem closedAbsConvexHull_perturbSet_mem_nhds (hV : ∀ g ∈ V, N.dual g ≤ cV) :
    closedAbsConvexHull 𝕜 (N.perturbSet V U) ∈ 𝓝 (0 : E) := by
  have hc : 0 < max 1 cV := one_pos.trans_le (le_max_left _ _)
  refine closedAbsConvexHull_mem_nhds_of_mem_nhds
    (mem_of_superset (N.setOf_le_mem_nhds (inv_pos.2 hc)) fun x hx => Or.inl ⟨?_, fun g hg => ?_⟩)
  · exact le_trans hx (inv_le_one_of_one_le₀ (le_max_left _ _))
  · calc ‖g x‖ ≤ N.dual g * N x := N.norm_apply_le_dual_mul g x
      _ ≤ max 1 cV * (max 1 cV)⁻¹ :=
        mul_le_mul ((hV g hg).trans (le_max_right _ _)) hx (N.nonneg x) hc.le
      _ = 1 := mul_inv_cancel₀ hc.ne'
theorem isBounded_perturbSet (hU : ∀ u ∈ U, N u ≤ cU) : IsBounded (N.perturbSet V U) :=
  N.isBounded_of_forall_le (t := max 1 cU) fun x hx => by
    rcases hx with hx | hx
    · exact hx.1.trans (le_max_left _ _)
    · exact (hU x hx).trans (le_max_right _ _)
theorem perturb_le_one_iff (hV : ∀ g ∈ V, N.dual g ≤ cV) (hU : ∀ u ∈ U, N u ≤ cU) {x : E} :
    N.perturb V U x ≤ 1 ↔ x ∈ closedAbsConvexHull 𝕜 (N.perturbSet V U) :=
  ofSet_le_one_iff (closedAbsConvexHull_perturbSet_mem_nhds hV) (isBounded_perturbSet hU)
theorem perturb_le_one_of_mem (hV : ∀ g ∈ V, N.dual g ≤ cV) (hU : ∀ u ∈ U, N u ≤ cU) {x : E}
    (hx : x ∈ N.perturbSet V U) : N.perturb V U x ≤ 1 :=
  ofSet_le_one_of_mem (closedAbsConvexHull_perturbSet_mem_nhds hV) (isBounded_perturbSet hU) hx
theorem perturb_le_one_of_mem_left (hV : ∀ g ∈ V, N.dual g ≤ cV) (hU : ∀ u ∈ U, N u ≤ cU)
    {x : E} (hx : N x ≤ 1) (hg : ∀ g ∈ V, ‖g x‖ ≤ 1) : N.perturb V U x ≤ 1 :=
  perturb_le_one_of_mem hV hU (Or.inl ⟨hx, hg⟩)
theorem perturb_le_one_of_mem_right (hV : ∀ g ∈ V, N.dual g ≤ cV) (hU : ∀ u ∈ U, N u ≤ cU)
    {u : E} (hu : u ∈ U) : N.perturb V U u ≤ 1 :=
  perturb_le_one_of_mem hV hU (Or.inr hu)
theorem perturb_le_of_le (hV : ∀ g ∈ V, N.dual g ≤ cV) (hU : ∀ u ∈ U, N u ≤ cU) {x : E}
    {t : ℝ} (ht : 0 ≤ t) (hx : N x ≤ t) (hg : ∀ g ∈ V, ‖g x‖ ≤ t) : N.perturb V U x ≤ t := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [N.eq_zero_iff.1 (le_antisymm hx (N.nonneg x)), map_zero]
  have h1 := perturb_le_one_of_mem_left (x := ((t⁻¹ : ℝ) : 𝕜) • x) hV hU
    (by rw [N.apply_ofReal_smul (inv_nonneg.2 ht.le), inv_mul_le_iff₀ ht, mul_one]; exact hx)
    (fun g hgV => by
      rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 ht),
        inv_mul_le_iff₀ ht, mul_one]
      exact hg g hgV)
  rwa [(N.perturb V U).apply_ofReal_smul (inv_nonneg.2 ht.le), inv_mul_le_iff₀ ht,
    mul_one] at h1
theorem lt_or_exists_lt_of_lt_perturb (hV : ∀ g ∈ V, N.dual g ≤ cV) (hU : ∀ u ∈ U, N u ≤ cU)
    {x : E} {t : ℝ} (h : t < N.perturb V U x) : t < N x ∨ ∃ g ∈ V, t < ‖g x‖ := by
  by_contra hcon
  push Not at hcon
  exact absurd (perturb_le_of_le hV hU ((N.nonneg x).trans hcon.1) hcon.1 hcon.2) (not_le.2 h)
theorem perturb_le_mul {c : ℝ} (hV : ∀ g ∈ V, N.dual g ≤ c) (hU : ∀ u ∈ U, N u ≤ cU)
    (hc : 1 ≤ c) (x : E) : N.perturb V U x ≤ c * N x := by
  refine perturb_le_of_le hV hU (mul_nonneg (zero_le_one.trans hc) (N.nonneg x))
    (le_mul_of_one_le_left (N.nonneg x) hc) fun g hg => ?_
  exact (N.norm_apply_le_dual_mul g x).trans (mul_le_mul_of_nonneg_right (hV g hg) (N.nonneg x))
theorem le_mul_perturb {c : ℝ} (hV : ∀ g ∈ V, N.dual g ≤ cV) (hU : ∀ u ∈ U, N u ≤ c)
    (hc : 1 ≤ c) (x : E) : N x ≤ c * N.perturb V U x :=
  le_mul_ofSet N (closedAbsConvexHull_perturbSet_mem_nhds hV) (fun s hs => by
    rcases hs with hs | hs
    · exact hs.1.trans hc
    · exact hU s hs) x
theorem dist_perturb_le {c : ℝ} (hV : ∀ g ∈ V, N.dual g ≤ c) (hU : ∀ u ∈ U, N u ≤ c)
    (hc : 1 ≤ c) : dist (N.perturb V U) N ≤ log c := by
  rw [dist_le_iff (log_nonneg hc), exp_log (one_pos.trans_le hc)]
  exact fun x => ⟨perturb_le_mul hV hU hc x, le_mul_perturb hV hU hc x⟩
theorem dual_perturb_le_iff (hV : ∀ g ∈ V, N.dual g ≤ cV) (hU : ∀ u ∈ U, N u ≤ cU)
    {f : StrongDual 𝕜 E} {t : ℝ} (ht : 0 ≤ t) :
    (N.perturb V U).dual f ≤ t ↔
      (∀ x, N x ≤ 1 → (∀ g ∈ V, ‖g x‖ ≤ 1) → ‖f x‖ ≤ t) ∧ ∀ u ∈ U, ‖f u‖ ≤ t := by
  rw [perturb, dual_ofSet_le_iff (closedAbsConvexHull_perturbSet_mem_nhds hV)
    (isBounded_perturbSet hU) ht]
  constructor
  · intro h
    exact ⟨fun x hx hg => h x (Or.inl ⟨hx, hg⟩), fun u hu => h u (Or.inr hu)⟩
  · rintro ⟨h1, h2⟩ s (hs | hs)
    · exact h1 s hs.1 hs.2
    · exact h2 s hs
theorem dual_perturb_eq_iSup (hV : ∀ g ∈ V, N.dual g ≤ cV) (hU : ∀ u ∈ U, N u ≤ cU)
    (f : StrongDual 𝕜 E) : (N.perturb V U).dual f = ⨆ s : N.perturbSet V U, ‖f s‖ :=
  dual_ofSet_eq_iSup (closedAbsConvexHull_perturbSet_mem_nhds hV) (isBounded_perturbSet hU) f
theorem dual_perturb_le (hV : ∀ g ∈ V, N.dual g ≤ cV) (hU : ∀ u ∈ U, N u ≤ cU)
    {f : StrongDual 𝕜 E} {t : ℝ} (hf : N.dual f ≤ t) (hfU : ∀ u ∈ U, ‖f u‖ ≤ t) :
    (N.perturb V U).dual f ≤ t := by
  have ht : 0 ≤ t := (apply_nonneg _ _).trans hf
  refine (dual_perturb_le_iff hV hU ht).2 ⟨fun x hx _ => ?_, hfU⟩
  calc ‖f x‖ ≤ N.dual f * N x := N.norm_apply_le_dual_mul f x
    _ ≤ t * 1 := mul_le_mul hf hx (N.nonneg x) ht
    _ = t := mul_one t
theorem dual_perturb_le_one_of_mem (hV : ∀ g ∈ V, N.dual g ≤ cV) (hU : ∀ u ∈ U, N u ≤ cU)
    {g : StrongDual 𝕜 E} (hg : g ∈ V) (hgU : ∀ u ∈ U, ‖g u‖ ≤ 1) :
    (N.perturb V U).dual g ≤ 1 :=
  (dual_perturb_le_iff hV hU zero_le_one).2 ⟨fun _ _ hx => hx g hg, hgU⟩
theorem exists_lt_of_lt_dual_perturb (hV : ∀ g ∈ V, N.dual g ≤ cV) (hU : ∀ u ∈ U, N u ≤ cU)
    {f : StrongDual 𝕜 E} {t : ℝ} (h : t < (N.perturb V U).dual f) :
    (∃ x, N x ≤ 1 ∧ (∀ g ∈ V, ‖g x‖ ≤ 1) ∧ t < ‖f x‖) ∨ ∃ u ∈ U, t < ‖f u‖ := by
  obtain ⟨s, hs, hts⟩ := exists_lt_norm_apply_of_lt_dual_ofSet
    (closedAbsConvexHull_perturbSet_mem_nhds hV) (isBounded_perturbSet hU) h
  rcases hs with hs | hs
  · exact Or.inl ⟨s, hs.1, hs.2, hts⟩
  · exact Or.inr ⟨s, hs, hts⟩
theorem ofSet_union_le_dual_perturb (hE : IsReflexive 𝕜 E) (hV : ∀ g ∈ V, N.dual g ≤ cV)
    (hU : ∀ u ∈ U, N u ≤ cU) (f : StrongDual 𝕜 E) :
    ofSet 𝕜 ({φ | N.dual φ ≤ 1} ∪ V) f ≤ (N.perturb V U).dual f := by
  set Q := ofSet 𝕜 ({φ : StrongDual 𝕜 E | N.dual φ ≤ 1} ∪ V)
  have hgen : ∀ x, ∀ φ ∈ ({φ : StrongDual 𝕜 E | N.dual φ ≤ 1} ∪ V), ‖φ x‖ ≤ Q.predual x := by
    intro x φ hφ
    have h1 := Q.norm_apply_le_dual_mul (NormedSpace.inclusionInDoubleDual 𝕜 E x) φ
    rw [NormedSpace.dual_def] at h1
    calc ‖φ x‖ ≤ Q.dual (NormedSpace.inclusionInDoubleDual 𝕜 E x) * Q φ := h1
      _ ≤ Q.dual (NormedSpace.inclusionInDoubleDual 𝕜 E x) * 1 :=
        mul_le_mul_of_nonneg_left (ofSet_le_one_of_mem
          (N.dual.closedAbsConvexHull_setOf_le_one_union_mem_nhds V)
          (N.dual.isBounded_setOf_le_one_union hV) hφ) (apply_nonneg _ _)
      _ = Q.predual x := by rw [mul_one, predual_apply]
  have key : ∀ x, N.perturb V U x ≤ 1 * Q.predual x := by
    intro x
    rw [one_mul]
    refine perturb_le_of_le hV hU (apply_nonneg _ _) ?_ fun g hg => hgen x g (Or.inr hg)
    obtain ⟨φ, hφ, hφx⟩ := N.exists_dual_le_one x
    have := hgen x φ (Or.inl hφ)
    rwa [hφx, RCLike.norm_ofReal, abs_of_nonneg (N.nonneg x)] at this
  have := dual_le_of_le zero_le_one key f
  rwa [predual_dual hE, one_mul] at this
theorem mem_closedAbsConvexHull_of_dual_perturb_le_one (hE : IsReflexive 𝕜 E)
    (hV : ∀ g ∈ V, N.dual g ≤ cV) (hU : ∀ u ∈ U, N u ≤ cU) {f : StrongDual 𝕜 E}
    (hf : (N.perturb V U).dual f ≤ 1) :
    f ∈ closedAbsConvexHull 𝕜 ({φ : StrongDual 𝕜 E | N.dual φ ≤ 1} ∪ V) :=
  (ofSet_le_one_iff (N.dual.closedAbsConvexHull_setOf_le_one_union_mem_nhds V)
    (N.dual.isBounded_setOf_le_one_union hV)).1 ((ofSet_union_le_dual_perturb hE hV hU f).trans hf)
end EquivNorm
end NormAttainment
end
section
noncomputable section
open Filter Topology
namespace NormAttainment
variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
structure Choice (θ s ρ δ γ r κ d η ξ : ℝ) : Prop where
  θ_pos : 0 < θ
  θ_le : θ ≤ 1 / 4
  s_pos : 0 < s
  s_le : s ≤ θ / 4
  ρ_pos : 0 < ρ
  ρ_le : ρ ≤ θ / 2
  δ_pos : 0 < δ
  δ_le : δ ≤ ρ * θ * s / 1000
  γ_pos : 0 < γ
  sqrt_γ_le : Real.sqrt γ ≤ δ * ρ / 1000
  r_pos : 0 < r
  r_le : r ≤ γ * ρ ^ 2 / 1000
  κ_pos : 0 < κ
  κ_le : κ ≤ 1 / 100
  d_pos : 0 < d
  d_le : d ≤ δ * κ * γ * ρ ^ 2 / 10000
  η_pos : 0 < η
  η_le : η ≤ δ * κ * γ * ρ ^ 2 / 10000
  ξ_pos : 0 < ξ
  ξ_le : ξ ≤ δ * κ * γ * ρ ^ 2 / 10000
theorem Choice.one_le_C {θ s ρ δ γ r κ d η ξ : ℝ} (hC : Choice θ s ρ δ γ r κ d η ξ) :
    1 ≤ 1 + 11 / 10 * δ := by
  linarith [hC.δ_pos]
theorem Param.norm_c_le_two {N : EquivNorm 𝕜 X} {p : Param 𝕜 X} (hp : p.IsParam N) :
    ‖p.c‖ ≤ 2 := by
  obtain ⟨hx, hf, ha⟩ := hp.bounds
  have h1 : ‖p.f p.x‖ ≤ 1 := (N.norm_apply_le_dual_mul _ _).trans
    ((mul_le_mul hf hx (N.nonneg _) zero_le_one).trans (le_of_eq (one_mul 1)))
  exact (norm_sub_le _ _).trans (by linarith)
theorem Choice.small {θ s ρ δ γ r κ d η ξ : ℝ} (hC : Choice θ s ρ δ γ r κ d η ξ) :
    ρ ≤ 1 / 8 ∧ 64000 * δ ≤ ρ ∧ Real.sqrt γ ≤ δ * ρ / 1000 ∧ γ ≤ Real.sqrt γ ∧
      r ≤ ρ * Real.sqrt γ / 1000 ∧ γ ≤ ρ * Real.sqrt γ / 1000 ∧
      η ≤ ρ * Real.sqrt γ / 1000 := by
  have hθ1 := hC.θ_le
  have hs := hC.s_pos
  have hs1 := hC.s_le
  have hρ := hC.ρ_pos
  have hρ1 := hC.ρ_le
  have hδ := hC.δ_pos
  have hδ1 := hC.δ_le
  have hγ := hC.γ_pos
  have hsq := hC.sqrt_γ_le
  have hr1 := hC.r_le
  have hκ := hC.κ_pos
  have hκ1 := hC.κ_le
  have hη1 := hC.η_le
  have hρ8 : ρ ≤ 1 / 8 := by linarith [hC.θ_pos]
  have hδρ : 64000 * δ ≤ ρ := by
    have h1 : ρ * θ * s ≤ ρ * (1 / 4) * (1 / 16) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hθ1 hρ.le) (by linarith) hs.le (by positivity)
    linarith
  have hδ1' : δ ≤ 1 := by linarith
  have hsq0 := Real.sqrt_nonneg γ
  have hss := Real.mul_self_sqrt hγ.le
  have hsq1 : Real.sqrt γ ≤ 1 := by nlinarith
  have hγsq : γ ≤ Real.sqrt γ := by nlinarith
  have hρρ : ρ ^ 2 ≤ ρ := by nlinarith
  refine ⟨hρ8, hδρ, hsq, hγsq, ?_, ?_, ?_⟩
  · have h2 : γ * ρ ^ 2 ≤ Real.sqrt γ * ρ := mul_le_mul hγsq hρρ (by positivity) hsq0
    linarith
  · have h3 : Real.sqrt γ * Real.sqrt γ ≤ Real.sqrt γ * (δ * ρ / 1000) :=
      mul_le_mul_of_nonneg_left hsq hsq0
    have h4 : Real.sqrt γ * (δ * ρ / 1000) ≤ Real.sqrt γ * (1 * ρ / 1000) :=
      mul_le_mul_of_nonneg_left (by gcongr) hsq0
    linarith
  · have h5 : δ * κ * γ * ρ ^ 2 ≤ 1 * 1 * Real.sqrt γ * ρ :=
      mul_le_mul (mul_le_mul (mul_le_mul hδ1' (by linarith) hκ.le zero_le_one) hγsq hγ.le
        (by norm_num)) hρρ (by positivity) (by positivity)
    nlinarith
structure Partition (N : EquivNorm 𝕜 X) (ρ r d : ℝ) where
  active : ℕ → ℕ → Prop
  rep : ℕ → ℕ → Param 𝕜 X
  base : ℕ → Param 𝕜 X
  rep_isParam : ∀ n m, (rep n m).IsParam N
  base_isParam : ∀ n, (base n).IsParam N
  exists_active : ∀ p : Param 𝕜 X, p.IsGood N ρ → ∃ n m, active n m ∧ Param.D N p (rep n m) < d
  rep_good : ∀ n m, active n m → (rep n m).IsGood N ρ
  base_good : ∀ n m, active n m → (base n).IsGood N ρ
  D_rep_base : ∀ n m, active n m → Param.D N (rep n m) (base n) < r
  escape : ∀ q : Param 𝕜 X, ∃ n₀, ∀ n m, active n m → n₀ ≤ n → r / 4 ≤ Param.D N (rep n m) q
namespace Partition
variable {N : EquivNorm 𝕜 X} {ρ r d : ℝ} (P : Partition N ρ r d)
def β (γ : ℝ) (n m : ℕ) : 𝕜 := ((1 - γ : ℝ) : 𝕜) * (P.rep n m).c / (P.base n).c
theorem rep_sub_base {n m : ℕ} (h : P.active n m) :
    N ((P.rep n m).x - (P.base n).x) < r ∧ N.dual ((P.rep n m).f - (P.base n).f) < r ∧
      ‖(P.rep n m).c - (P.base n).c‖ < r := by
  have hD := P.D_rep_base n m h
  have hc := Param.norm_c_sub_le (P.rep_isParam n m).bounds.2.1 (P.base_isParam n).bounds.1
  have h1 := N.nonneg ((P.rep n m).x - (P.base n).x)
  have h2 := N.dual.nonneg ((P.rep n m).f - (P.base n).f)
  have h3 := norm_nonneg ((P.rep n m).a - (P.base n).a)
  refine ⟨?_, ?_, hc.trans_lt hD⟩ <;> · rw [Param.D] at hD; linarith
theorem base_c_ne_zero (hρ : 0 < ρ) {n m : ℕ} (h : P.active n m) : (P.base n).c ≠ 0 :=
  norm_pos_iff.1 (hρ.trans_le (P.base_good n m h).2.2.2.2)
theorem β_mul_base_c (hρ : 0 < ρ) (γ : ℝ) {n m : ℕ} (h : P.active n m) :
    P.β γ n m * (P.base n).c = ((1 - γ : ℝ) : 𝕜) * (P.rep n m).c :=
  div_mul_cancel₀ _ (P.base_c_ne_zero hρ h)
theorem norm_β_sub_one_le (hρ : 0 < ρ) {γ : ℝ} (hγ : 0 ≤ γ) {n m : ℕ} (h : P.active n m) :
    ‖P.β γ n m - 1‖ ≤ (r + 2 * γ) / ρ := by
  have hne := P.base_c_ne_zero hρ h
  have heq : P.β γ n m - 1 =
      (((P.rep n m).c - (P.base n).c) - (γ : 𝕜) * (P.rep n m).c) / (P.base n).c := by
    rw [Partition.β]
    field_simp
    push_cast
    ring
  have hnum : ‖((P.rep n m).c - (P.base n).c) - (γ : 𝕜) * (P.rep n m).c‖ ≤ r + 2 * γ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg hγ]
    have := (P.rep_sub_base h).2.2
    have := Param.norm_c_le_two (P.rep_isParam n m)
    nlinarith
  rw [heq, norm_div]
  have hr : 0 ≤ r + 2 * γ := by
    have := (P.rep_sub_base h).2.2
    linarith [norm_nonneg ((P.rep n m).c - (P.base n).c)]
  exact div_le_div₀ hr hnum hρ (P.base_good n m h).2.2.2.2
theorem norm_β_sub_one_le_of_choice {θ s δ γ κ η ξ : ℝ} (hC : Choice θ s ρ δ γ r κ d η ξ)
    {n m : ℕ} (h : P.active n m) : ‖P.β γ n m - 1‖ ≤ 3 * Real.sqrt γ / 1000 := by
  obtain ⟨-, -, -, -, hr, hγ, -⟩ := hC.small
  refine (P.norm_β_sub_one_le hC.ρ_pos hC.γ_pos.le h).trans ?_
  rw [div_le_iff₀ hC.ρ_pos]
  linarith
theorem norm_β_le_two {θ s δ γ κ η ξ : ℝ} (hC : Choice θ s ρ δ γ r κ d η ξ) {n m : ℕ}
    (h : P.active n m) : ‖P.β γ n m‖ ≤ 2 := by
  have h1 := P.norm_β_sub_one_le_of_choice hC h
  have h2 : ‖P.β γ n m‖ ≤ ‖P.β γ n m - 1‖ + 1 := by
    simpa using norm_add_le (P.β γ n m - 1) 1
  obtain ⟨hρ8, hδρ, hsq, -⟩ := hC.small
  have := hC.δ_pos
  have : δ * ρ ≤ 1 := by nlinarith
  linarith
end Partition
structure Families (N : EquivNorm 𝕜 X) (z : StrongDual 𝕜 (X →L[𝕜] X)) {ρ r d : ℝ}
    (P : Partition N ρ r d) (η : ℝ) where
  R : ℕ → Finset ℕ
  u : ℕ → ℕ → X
  v : ℕ → ℕ → StrongDual 𝕜 X
  Ra : ℕ → ℕ → Finset ℕ
  wa : ℕ → ℕ → ℕ → ℝ
  Q : ℕ → ℕ → Finset ℕ
  wc : ℕ → ℕ → ℕ → ℝ
  e : ℕ → ℕ → ℕ → X
  e' : ℕ → ℕ → ℕ → StrongDual 𝕜 X
  norm_base_add_u : ∀ n, ∀ k ∈ R n, N ((P.base n).x + u n k) ≤ 1
  dual_base_add_v : ∀ n, ∀ k ∈ R n, N.dual ((P.base n).f + v n k) ≤ 1
  v_u_diag : ∀ n, ∀ k ∈ R n, ‖v n k (u n k) - (P.base n).c‖ ≤ η
  v_u_ne : ∀ n, ∀ k ∈ R n, ∀ n', ∀ k' ∈ R n', (n, k) ≠ (n', k') → ‖v n' k' (u n k)‖ ≤ η
  base_f_u : ∀ n, ∀ k ∈ R n, ∀ n' ≤ n, ‖(P.base n').f (u n k)‖ ≤ η
  v_base_x : ∀ n, ∀ k ∈ R n, ∀ n' ≤ n, ‖v n k (P.base n').x‖ ≤ η
  u_weak : ∀ φ : StrongDual 𝕜 X, ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ k ∈ R n, ‖φ (u n k)‖ ≤ ε
  v_weakStar : ∀ w : X, ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ k ∈ R n, ‖v n k w‖ ≤ ε
  Ra_subset : ∀ n m, Ra n m ⊆ R n
  wa_nonneg : ∀ n m k, 0 ≤ wa n m k
  wa_sum : ∀ n m, ∑ k ∈ Ra n m, wa n m k = 1
  rep_f_u : ∀ n m, ∀ k ∈ Ra n m, ‖(P.rep n m).f (u n k)‖ ≤ η
  v_rep_x : ∀ n m, ∀ k ∈ Ra n m, ‖v n k (P.rep n m).x‖ ≤ η
  mazur_u : ∀ n m, N (∑ k ∈ Ra n m, ((wa n m k : ℝ) : 𝕜) • u n k) ≤ η
  mazur_v : ∀ n m, N.dual (∑ k ∈ Ra n m, ((wa n m k : ℝ) : 𝕜) • v n k) ≤ η
  mazur_uv : ∀ n m (T : X →L[𝕜] X),
    ‖∑ k ∈ Ra n m, ((wa n m k : ℝ) : 𝕜) * v n k (T (u n k)) - (P.base n).c * z T‖ ≤
      η * N.opNorm T
  wc_nonneg : ∀ n m j, 0 ≤ wc n m j
  wc_sum : ∀ n m, ∑ j ∈ Q n m, wc n m j = 1
  norm_e : ∀ n m, ∀ j ∈ Q n m, N (e n m j) ≤ 3
  dual_e' : ∀ n m, ∀ j ∈ Q n m, N.dual (e' n m j) ≤ 3
  e'_e : ∀ n m, ∀ j ∈ Q n m, e' n m j (e n m j) = 1
  code_mazur : ∀ n m (T : X →L[𝕜] X),
    ‖∑ j ∈ Q n m, ((wc n m j : ℝ) : 𝕜) * e' n m j (T (e n m j)) - z T‖ ≤ η * N.opNorm T
  e'_e_ne : ∀ n m, ∀ j ∈ Q n m, ∀ n' m', ∀ j' ∈ Q n' m', (n, m, j) ≠ (n', m', j') →
    ‖e' n' m' j' (e n m j)‖ ≤ η
  code_base : ∀ n m, ∀ j ∈ Q n m, ‖e' n m j (P.base n).x‖ ≤ η ∧ ‖(P.base n).f (e n m j)‖ ≤ η
  code_res : ∀ n m, ∀ j ∈ Q n m, ∀ k ∈ R n, ‖e' n m j (u n k)‖ ≤ η ∧ ‖v n k (e n m j)‖ ≤ η
  code_rep : ∀ n m, ∀ j ∈ Q n m, ‖e' n m j (P.rep n m).x‖ ≤ η ∧ ‖(P.rep n m).f (e n m j)‖ ≤ η
  e_weak : ∀ φ : StrongDual 𝕜 X, ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ m, ∀ j ∈ Q n m, ‖φ (e n m j)‖ ≤ ε
  e'_weakStar : ∀ w : X, ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ m, ∀ j ∈ Q n m, ‖e' n m j w‖ ≤ ε
structure Lift where
  n : ℕ
  m : ℕ
  k : ℕ
  j : ℕ
  σ : Bool
  deriving DecidableEq
namespace Lift
def sgn (γ : ℝ) (ℓ : Lift) : ℝ := if ℓ.σ then Real.sqrt γ else -Real.sqrt γ
def coef (γ : ℝ) (ℓ ℓ' : Lift) : ℝ :=
  (if ℓ.k = ℓ'.k then 1 - γ else 0) +
    (if ℓ.m = ℓ'.m ∧ ℓ.j = ℓ'.j then (if ℓ.σ = ℓ'.σ then γ else -γ) else 0)
theorem abs_sgn (γ : ℝ) (ℓ : Lift) : |ℓ.sgn γ| = Real.sqrt γ := by
  unfold sgn
  split_ifs
  · exact abs_of_nonneg (Real.sqrt_nonneg γ)
  · rw [abs_neg, abs_of_nonneg (Real.sqrt_nonneg γ)]
theorem norm_sgn (γ : ℝ) (ℓ : Lift) : ‖((ℓ.sgn γ : ℝ) : 𝕜)‖ = Real.sqrt γ := by
  rw [RCLike.norm_ofReal, abs_sgn]
theorem sgn_mul_self {γ : ℝ} (hγ : 0 ≤ γ) (ℓ : Lift) : ℓ.sgn γ * ℓ.sgn γ = γ := by
  unfold sgn
  split_ifs <;> simp [Real.mul_self_sqrt hγ]
end Lift
namespace Families
variable {N : EquivNorm 𝕜 X} {z : StrongDual 𝕜 (X →L[𝕜] X)} {ρ r d η : ℝ}
  {P : Partition N ρ r d} (F : Families N z P η)
def Valid (ℓ : Lift) : Prop := P.active ℓ.n ℓ.m ∧ ℓ.k ∈ F.Ra ℓ.n ℓ.m ∧ ℓ.j ∈ F.Q ℓ.n ℓ.m
def Y (δ γ : ℝ) (ℓ : Lift) : X :=
  ((Param.A N δ (P.rep ℓ.n ℓ.m) : ℝ) : 𝕜) •
    ((P.rep ℓ.n ℓ.m).x + F.u ℓ.n ℓ.k + ((ℓ.sgn γ : ℝ) : 𝕜) • F.e ℓ.n ℓ.m ℓ.j)
def G (δ γ : ℝ) (ℓ : Lift) : StrongDual 𝕜 X :=
  ((Param.A N δ (P.rep ℓ.n ℓ.m) : ℝ) : 𝕜) •
    ((P.rep ℓ.n ℓ.m).f + P.β γ ℓ.n ℓ.m • F.v ℓ.n ℓ.k +
      (((ℓ.sgn γ : ℝ) : 𝕜) * (P.rep ℓ.n ℓ.m).c) • F.e' ℓ.n ℓ.m ℓ.j)
def U (δ γ : ℝ) : Set X := {y | ∃ ℓ, F.Valid ℓ ∧ F.Y δ γ ℓ = y}
def V (δ γ : ℝ) : Set (StrongDual 𝕜 X) := {g | ∃ ℓ, F.Valid ℓ ∧ F.G δ γ ℓ = g}
def newNorm (δ γ : ℝ) : EquivNorm 𝕜 X := N.perturb (F.V δ γ) (F.U δ γ)
variable {θ s δ γ κ ξ : ℝ}
theorem norm_u_le {n k : ℕ} (hk : k ∈ F.R n) : N (F.u n k) ≤ 2 := by
  have h := F.norm_base_add_u n k hk
  have h' : N (F.u n k) ≤ N ((P.base n).x + F.u n k) + N (P.base n).x := by
    simpa using map_sub_le_add N ((P.base n).x + F.u n k) (P.base n).x
  linarith [(P.base_isParam n).bounds.1]
theorem dual_v_le {n k : ℕ} (hk : k ∈ F.R n) : N.dual (F.v n k) ≤ 2 := by
  have h := F.dual_base_add_v n k hk
  have h' : N.dual (F.v n k) ≤ N.dual ((P.base n).f + F.v n k) + N.dual (P.base n).f := by
    simpa using map_sub_le_add N.dual ((P.base n).f + F.v n k) (P.base n).f
  linarith [(P.base_isParam n).bounds.2.1]
theorem norm_rep_add_u_le {n m k : ℕ} (h : P.active n m) (hk : k ∈ F.R n) :
    N ((P.rep n m).x + F.u n k) ≤ 1 + r := by
  have h1 := F.norm_base_add_u n k hk
  have h2 := (P.rep_sub_base h).1
  have heq : (P.rep n m).x + F.u n k =
      ((P.base n).x + F.u n k) + ((P.rep n m).x - (P.base n).x) := by abel
  rw [heq]
  exact (map_add_le_add N _ _).trans (by linarith)
theorem dual_rep_add_β_le {n m k : ℕ} (h : P.active n m) (hk : k ∈ F.R n) (γ : ℝ) :
    N.dual ((P.rep n m).f + P.β γ n m • F.v n k) ≤ 1 + r + 2 * ‖P.β γ n m - 1‖ := by
  have h1 := F.dual_base_add_v n k hk
  have h2 := (P.rep_sub_base h).2.1
  have h3 := F.dual_v_le hk
  have heq : (P.rep n m).f + P.β γ n m • F.v n k = ((P.base n).f + F.v n k) +
      ((P.rep n m).f - (P.base n).f) + (P.β γ n m - 1) • F.v n k := by
    ext x
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
    ring
  rw [heq]
  refine (map_add_le_add _ _ _).trans ?_
  refine (add_le_add (map_add_le_add _ _ _) le_rfl).trans ?_
  rw [map_smul_eq_mul]
  nlinarith [norm_nonneg (P.β γ n m - 1)]
theorem norm_Y_le (hC : Choice θ s ρ δ γ r κ d η ξ) {ℓ : Lift} (hℓ : F.Valid ℓ) :
    N (F.Y δ γ ℓ) ≤ 1 + 11 / 10 * δ := by
  obtain ⟨hact, hk, hj⟩ := hℓ
  obtain ⟨hρ8, hδρ, hsq, hγsq, hr, hγ, hη⟩ := hC.small
  have hδ := hC.δ_pos
  have hb := (P.rep_isParam ℓ.n ℓ.m).bounds
  obtain ⟨hA1, hA⟩ := Param.A_mem hδ.le hb.1 hb.2.1
  have hA0 : 0 ≤ Param.A N δ (P.rep ℓ.n ℓ.m) := by linarith
  have hxu := F.norm_rep_add_u_le hact (F.Ra_subset _ _ hk)
  have he : N (((ℓ.sgn γ : ℝ) : 𝕜) • F.e ℓ.n ℓ.m ℓ.j) ≤ Real.sqrt γ * 3 := by
    rw [map_smul_eq_mul, Lift.norm_sgn]
    exact mul_le_mul_of_nonneg_left (F.norm_e _ _ _ hj) (Real.sqrt_nonneg _)
  have hin := (map_add_le_add N _ _).trans (add_le_add hxu he)
  have hsq0 := Real.sqrt_nonneg γ
  have h1 : ρ * Real.sqrt γ ≤ 1 / 8 * Real.sqrt γ := mul_le_mul_of_nonneg_right hρ8 hsq0
  have h2 : δ * ρ ≤ δ * (1 / 8) := mul_le_mul_of_nonneg_left hρ8 hδ.le
  have hsmall : 1 + r + Real.sqrt γ * 3 ≤ 1 + δ / 20 := by linarith
  rw [Families.Y, N.apply_ofReal_smul hA0]
  refine (mul_le_mul hA (hin.trans hsmall) (N.nonneg _) (by linarith)).trans ?_
  nlinarith
theorem dual_G_le (hC : Choice θ s ρ δ γ r κ d η ξ) {ℓ : Lift} (hℓ : F.Valid ℓ) :
    N.dual (F.G δ γ ℓ) ≤ 1 + 11 / 10 * δ := by
  obtain ⟨hact, hk, hj⟩ := hℓ
  obtain ⟨hρ8, hδρ, hsq, hγsq, hr, hγ, hη⟩ := hC.small
  have hδ := hC.δ_pos
  have hb := (P.rep_isParam ℓ.n ℓ.m).bounds
  obtain ⟨hA1, hA⟩ := Param.A_mem hδ.le hb.1 hb.2.1
  have hA0 : 0 ≤ Param.A N δ (P.rep ℓ.n ℓ.m) := by linarith
  have hfv := F.dual_rep_add_β_le hact (F.Ra_subset _ _ hk) γ
  have hβ := P.norm_β_sub_one_le_of_choice hC hact
  have hsq0 := Real.sqrt_nonneg γ
  have he : N.dual ((((ℓ.sgn γ : ℝ) : 𝕜) * (P.rep ℓ.n ℓ.m).c) • F.e' ℓ.n ℓ.m ℓ.j) ≤
      Real.sqrt γ * 2 * 3 := by
    rw [map_smul_eq_mul, norm_mul, Lift.norm_sgn]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (Param.norm_c_le_two (P.rep_isParam _ _))
      hsq0) (F.dual_e' _ _ _ hj) (N.dual.nonneg _) (by positivity)
  have hin := (map_add_le_add N.dual _ _).trans (add_le_add hfv he)
  have h1 : ρ * Real.sqrt γ ≤ 1 / 8 * Real.sqrt γ := mul_le_mul_of_nonneg_right hρ8 hsq0
  have h2 : δ * ρ ≤ δ * (1 / 8) := mul_le_mul_of_nonneg_left hρ8 hδ.le
  have hsmall : 1 + r + 2 * ‖P.β γ ℓ.n ℓ.m - 1‖ + Real.sqrt γ * 2 * 3 ≤ 1 + δ / 20 := by
    linarith
  rw [Families.G, N.dual.apply_ofReal_smul hA0]
  refine (mul_le_mul hA (hin.trans hsmall) (N.dual.nonneg _) (by linarith)).trans ?_
  nlinarith
theorem norm_main_le (hρ : 0 < ρ) (hγ0 : 0 ≤ γ) (hr1 : r ≤ 1) {b₁ : ℝ} {ℓ ℓ' : Lift}
    (hℓ : F.Valid ℓ) (hℓ' : F.Valid ℓ') (hβ : ‖P.β γ ℓ'.n ℓ'.m‖ ≤ 2)
    (hβ1 : ‖P.β γ ℓ'.n ℓ'.m - 1‖ ≤ b₁) :
    ‖((P.rep ℓ'.n ℓ'.m).f + P.β γ ℓ'.n ℓ'.m • F.v ℓ'.n ℓ'.k)
        ((P.rep ℓ.n ℓ.m).x + F.u ℓ.n ℓ.k)‖ ≤ 1 - ρ + 8 * r + 2 * γ + 5 * η + 4 * b₁ := by
  obtain ⟨n, m, k, j, σ⟩ := ℓ
  obtain ⟨n', m', k', j', σ'⟩ := ℓ'
  obtain ⟨hact, hk, -⟩ := hℓ
  obtain ⟨hact', hk', -⟩ := hℓ'
  dsimp only at hact hk hact' hk' hβ hβ1 ⊢
  have hkR := F.Ra_subset _ _ hk
  have hkR' := F.Ra_subset _ _ hk'
  have hgood' := P.rep_good n' m' hact'
  obtain ⟨hx, -, -⟩ := P.rep_sub_base hact
  obtain ⟨-, hf', -⟩ := P.rep_sub_base hact'
  have hu := F.norm_u_le hkR
  have hv' := F.dual_v_le hkR'
  have hf'1 : N.dual (P.rep n' m').f ≤ 1 - ρ := hgood'.2.2.1
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (F.v_u_diag n k hkR)
  have hb₁ : 0 ≤ b₁ := (norm_nonneg _).trans hβ1
  have hr0 : 0 ≤ r := (N.nonneg _).trans hx.le
  have key : ∀ (φ : StrongDual 𝕜 X) (w : X) {a b : ℝ}, N.dual φ ≤ a → N w ≤ b →
      ‖φ w‖ ≤ a * b := fun φ w a b ha hb => (N.norm_apply_le_dual_mul φ w).trans
    (mul_le_mul ha hb (N.nonneg _) ((N.dual.nonneg _).trans ha))
  have hβmul : ∀ {t : 𝕜} {b : ℝ}, ‖t‖ ≤ b → ‖P.β γ n' m' * t‖ ≤ 2 * b := fun ht => by
    rw [norm_mul]
    exact mul_le_mul hβ ht (norm_nonneg _) zero_le_two
  have hfu : n' ≤ n → ‖(P.rep n' m').f (F.u n k)‖ ≤ η + 2 * r := fun hle => by
    have h1 := F.base_f_u n k hkR n' hle
    have h2 := key ((P.rep n' m').f - (P.base n').f) (F.u n k) hf'.le hu
    have h3 : (P.rep n' m').f (F.u n k) =
        (P.base n').f (F.u n k) + ((P.rep n' m').f - (P.base n').f) (F.u n k) := by
      rw [sub_apply]
      ring
    rw [h3]
    exact (norm_add_le _ _).trans (by linarith)
  have hvx : n ≤ n' → ‖F.v n' k' (P.rep n m).x‖ ≤ η + 2 * r := fun hle => by
    have h1 := F.v_base_x n' k' hkR' n hle
    have h2 := key (F.v n' k') ((P.rep n m).x - (P.base n).x) hv' hx.le
    have h3 : F.v n' k' (P.rep n m).x =
        F.v n' k' (P.base n).x + F.v n' k' ((P.rep n m).x - (P.base n).x) := by
      rw [map_sub]
      ring
    rw [h3]
    exact (norm_add_le _ _).trans (by linarith)
  have hvu : (n, k) ≠ (n', k') → ‖P.β γ n' m' * F.v n' k' (F.u n k)‖ ≤ 2 * η := fun hne =>
    hβmul (F.v_u_ne n k hkR n' k' hkR' hne)
  have hexp : ((P.rep n' m').f + P.β γ n' m' • F.v n' k') ((P.rep n m).x + F.u n k) =
      ((P.rep n' m').f (P.rep n m).x + (P.rep n' m').f (F.u n k)) +
        P.β γ n' m' * F.v n' k' (P.rep n m).x + P.β γ n' m' * F.v n' k' (F.u n k) := by
    simp only [add_apply, smul_apply, map_add, smul_eq_mul]
    ring
  rcases lt_trichotomy n n' with hlt | rfl | hgt
  ·
    have h1 : ‖(P.rep n' m').f (P.rep n m).x + (P.rep n' m').f (F.u n k)‖ ≤
        (1 - ρ) * (1 + r) := by
      rw [← map_add]
      exact key _ _ hf'1 (F.norm_rep_add_u_le hact hkR)
    have h2 := hβmul (hvx hlt.le)
    have h3 := hvu fun h => hlt.ne (congrArg Prod.fst h)
    rw [hexp]
    refine norm_add₃_le.trans ?_
    nlinarith [mul_nonneg hρ.le hr0]
  ·
    have hfx : ‖(P.rep n m').f (F.u n k)‖ ≤ η + 2 * r := hfu le_rfl
    have h2 := hβmul (hvx le_rfl)
    rcases eq_or_ne k k' with rfl | hkk
    ·
      obtain ⟨hx', -, -⟩ := P.rep_sub_base hact'
      have hxx : N ((P.rep n m).x - (P.rep n m').x) ≤ 2 * r := by
        have heq : (P.rep n m).x - (P.rep n m').x =
            ((P.rep n m).x - (P.base n).x) - ((P.rep n m').x - (P.base n).x) := by abel
        rw [heq]
        exact (map_sub_le_add N _ _).trans (by linarith)
      have hT1 : ‖(P.rep n m').f (P.rep n m).x + ((1 - γ : ℝ) : 𝕜) * (P.rep n m').c‖ ≤
          1 - ρ + 2 * γ + 2 * r := by
        have heq : (P.rep n m').f (P.rep n m).x + ((1 - γ : ℝ) : 𝕜) * (P.rep n m').c =
            (P.rep n m').a - (γ : 𝕜) * (P.rep n m').c +
              (P.rep n m').f ((P.rep n m).x - (P.rep n m').x) := by
          simp only [Param.c, map_sub]
          push_cast
          ring
        have h1 := key (P.rep n m').f _ (hf'1.trans (by linarith : 1 - ρ ≤ 1)) hxx
        have h3 : ‖(γ : 𝕜) * (P.rep n m').c‖ ≤ γ * 2 := by
          rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg hγ0]
          exact mul_le_mul_of_nonneg_left (Param.norm_c_le_two (P.rep_isParam _ _)) hγ0
        rw [heq]
        refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
        linarith [hgood'.2.2.2.1]
      have hT4 : ‖P.β γ n m' * F.v n k (F.u n k) - ((1 - γ : ℝ) : 𝕜) * (P.rep n m').c‖ ≤
          2 * η := by
        rw [← P.β_mul_base_c hρ γ hact', ← mul_sub]
        exact hβmul (F.v_u_diag n k hkR)
      have heq : ((P.rep n m').f (P.rep n m).x + (P.rep n m').f (F.u n k)) +
          P.β γ n m' * F.v n k (P.rep n m).x + P.β γ n m' * F.v n k (F.u n k) =
          ((P.rep n m').f (P.rep n m).x + ((1 - γ : ℝ) : 𝕜) * (P.rep n m').c) +
            (P.rep n m').f (F.u n k) + P.β γ n m' * F.v n k (P.rep n m).x +
            (P.β γ n m' * F.v n k (F.u n k) - ((1 - γ : ℝ) : 𝕜) * (P.rep n m').c) := by ring
      rw [hexp, heq]
      refine (norm_add_le _ _).trans ((add_le_add norm_add₃_le le_rfl).trans ?_)
      linarith
    ·
      have h1 : ‖(P.rep n m').f (P.rep n m).x‖ ≤ (1 - ρ) * 1 :=
        key _ _ hf'1 (P.rep_isParam n m).bounds.1
      have h3 := hvu fun h => hkk (congrArg Prod.snd h)
      rw [hexp]
      refine (norm_add_le _ _).trans ((add_le_add norm_add₃_le le_rfl).trans ?_)
      linarith
  ·
    have hxn : N (P.rep n m).x ≤ 1 - ρ + r := by
      have h0 := (P.base_good n m hact).2.1
      have heq : (P.rep n m).x = (P.base n).x + ((P.rep n m).x - (P.base n).x) := by abel
      rw [heq]
      exact (map_add_le_add N _ _).trans (by linarith)
    have hg := F.dual_rep_add_β_le hact' hkR' γ
    have h1 := key _ _ (hg.trans (by linarith : 1 + r + 2 * ‖P.β γ n' m' - 1‖ ≤
      1 + r + 2 * b₁)) hxn
    have h2 := hfu hgt.le
    have h3 := hvu fun h => hgt.ne' (congrArg Prod.fst h)
    have heq : ((P.rep n' m').f (P.rep n m).x + (P.rep n' m').f (F.u n k)) +
        P.β γ n' m' * F.v n' k' (P.rep n m).x + P.β γ n' m' * F.v n' k' (F.u n k) =
        ((P.rep n' m').f + P.β γ n' m' • F.v n' k') (P.rep n m).x +
          (P.rep n' m').f (F.u n k) + P.β γ n' m' * F.v n' k' (F.u n k) := by
      simp only [add_apply, smul_apply, smul_eq_mul]
      ring
    rw [hexp, heq]
    refine norm_add₃_le.trans ?_
    have h4 : (r + 2 * b₁) * (1 - ρ + r) ≤ (r + 2 * b₁) * 2 :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith
theorem norm_G_Y_le_one (hC : Choice θ s ρ δ γ r κ d η ξ) {ℓ ℓ' : Lift} (hℓ : F.Valid ℓ)
    (hℓ' : F.Valid ℓ') : ‖F.G δ γ ℓ' (F.Y δ γ ℓ)‖ ≤ 1 := by
  obtain ⟨hρ8, hδρ, hsq, hγsq, hr, hγ, hη⟩ := hC.small
  have hρ := hC.ρ_pos
  have hδ := hC.δ_pos
  have hγ0 := hC.γ_pos.le
  have hsq0 := Real.sqrt_nonneg γ
  have hρs : ρ * Real.sqrt γ ≤ 1 / 8 * Real.sqrt γ := mul_le_mul_of_nonneg_right hρ8 hsq0
  have hδs : δ * ρ ≤ δ * (1 / 8) := mul_le_mul_of_nonneg_left hρ8 hδ.le
  have hsq1 : Real.sqrt γ ≤ 1 := by nlinarith
  have hr1 : r ≤ 1 := by nlinarith
  have hss := Real.mul_self_sqrt hγ0
  obtain ⟨hact, hk, hj⟩ := hℓ
  obtain ⟨hact', hk', hj'⟩ := hℓ'
  have hβ := P.norm_β_le_two hC hact'
  have hβ1 := P.norm_β_sub_one_le_of_choice hC hact'
  have hmain := F.norm_main_le hρ hγ0 hr1 ⟨hact, hk, hj⟩ ⟨hact', hk', hj'⟩ hβ hβ1
  have hb := (P.rep_isParam ℓ.n ℓ.m).bounds
  have hb' := (P.rep_isParam ℓ'.n ℓ'.m).bounds
  obtain ⟨hA1, hA⟩ := Param.A_mem hδ.le hb.1 hb.2.1
  obtain ⟨hA1', hA'⟩ := Param.A_mem hδ.le hb'.1 hb'.2.1
  have hA0 : 0 ≤ Param.A N δ (P.rep ℓ.n ℓ.m) := by linarith
  have hA0' : 0 ≤ Param.A N δ (P.rep ℓ'.n ℓ'.m) := by linarith
  have key : ∀ (φ : StrongDual 𝕜 X) (w : X) {a b : ℝ}, N.dual φ ≤ a → N w ≤ b →
      ‖φ w‖ ≤ a * b := fun φ w a b ha hb => (N.norm_apply_le_dual_mul φ w).trans
    (mul_le_mul ha hb (N.nonneg _) ((N.dual.nonneg _).trans ha))
  have ht : N (((ℓ.sgn γ : ℝ) : 𝕜) • F.e ℓ.n ℓ.m ℓ.j) ≤ Real.sqrt γ * 3 := by
    rw [map_smul_eq_mul, Lift.norm_sgn]
    exact mul_le_mul_of_nonneg_left (F.norm_e _ _ _ hj) hsq0
  have hw : N.dual ((((ℓ'.sgn γ : ℝ) : 𝕜) * (P.rep ℓ'.n ℓ'.m).c) • F.e' ℓ'.n ℓ'.m ℓ'.j) ≤
      Real.sqrt γ * 2 * 3 := by
    rw [map_smul_eq_mul, norm_mul, Lift.norm_sgn]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (Param.norm_c_le_two (P.rep_isParam _ _))
      hsq0) (F.dual_e' _ _ _ hj') (N.dual.nonneg _) (by positivity)
  have hg : N.dual ((P.rep ℓ'.n ℓ'.m).f + P.β γ ℓ'.n ℓ'.m • F.v ℓ'.n ℓ'.k) ≤ 2 :=
    (F.dual_rep_add_β_le hact' (F.Ra_subset _ _ hk') γ).trans (by linarith)
  have hxu := F.norm_rep_add_u_le hact (F.Ra_subset _ _ hk)
  have h2 := key _ _ hg ht
  have h3 := key _ _ hw hxu
  have h4 := key _ _ hw ht
  have hGY : F.G δ γ ℓ' (F.Y δ γ ℓ) =
      ((Param.A N δ (P.rep ℓ'.n ℓ'.m) : ℝ) : 𝕜) * (((Param.A N δ (P.rep ℓ.n ℓ.m) : ℝ) : 𝕜) *
        (((P.rep ℓ'.n ℓ'.m).f + P.β γ ℓ'.n ℓ'.m • F.v ℓ'.n ℓ'.k)
            ((P.rep ℓ.n ℓ.m).x + F.u ℓ.n ℓ.k) +
          ((P.rep ℓ'.n ℓ'.m).f + P.β γ ℓ'.n ℓ'.m • F.v ℓ'.n ℓ'.k)
            (((ℓ.sgn γ : ℝ) : 𝕜) • F.e ℓ.n ℓ.m ℓ.j) +
          ((((ℓ'.sgn γ : ℝ) : 𝕜) * (P.rep ℓ'.n ℓ'.m).c) • F.e' ℓ'.n ℓ'.m ℓ'.j)
            ((P.rep ℓ.n ℓ.m).x + F.u ℓ.n ℓ.k) +
          ((((ℓ'.sgn γ : ℝ) : 𝕜) * (P.rep ℓ'.n ℓ'.m).c) • F.e' ℓ'.n ℓ'.m ℓ'.j)
            (((ℓ.sgn γ : ℝ) : 𝕜) • F.e ℓ.n ℓ.m ℓ.j))) := by
    simp only [Families.G, Families.Y, smul_apply, map_smul, add_apply, map_add, smul_eq_mul]
    ring
  rw [hGY, norm_mul, norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal, abs_of_nonneg hA0,
    abs_of_nonneg hA0']
  have hX := (norm_add_le _ _).trans (add_le_add norm_add₃_le le_rfl) |>.trans
    (add_le_add (add_le_add (add_le_add hmain h2) h3) h4)
  have hX' : 1 - ρ + 8 * r + 2 * γ + 5 * η + 4 * (3 * Real.sqrt γ / 1000) +
      2 * (Real.sqrt γ * 3) + Real.sqrt γ * 2 * 3 * (1 + r) +
      Real.sqrt γ * 2 * 3 * (Real.sqrt γ * 3) ≤ 1 - ρ + δ / 40 := by
    nlinarith
  have h5 := mul_le_mul hA (hX.trans hX') (norm_nonneg _) (by linarith)
  have h6 := mul_le_mul hA' h5 (by positivity) (by linarith)
  refine h6.trans ?_
  nlinarith [mul_pos hδ hδ, mul_pos hδ hρ]
theorem forall_V_le (hC : Choice θ s ρ δ γ r κ d η ξ) :
    ∀ g ∈ F.V δ γ, N.dual g ≤ 1 + 11 / 10 * δ := by
  rintro g ⟨ℓ, hℓ, rfl⟩
  exact F.dual_G_le hC hℓ
theorem forall_U_le (hC : Choice θ s ρ δ γ r κ d η ξ) :
    ∀ y ∈ F.U δ γ, N y ≤ 1 + 11 / 10 * δ := by
  rintro y ⟨ℓ, hℓ, rfl⟩
  exact F.norm_Y_le hC hℓ
theorem newNorm_Y_le_one (hC : Choice θ s ρ δ γ r κ d η ξ) {ℓ : Lift} (hℓ : F.Valid ℓ) :
    F.newNorm δ γ (F.Y δ γ ℓ) ≤ 1 :=
  EquivNorm.perturb_le_one_of_mem_right (F.forall_V_le hC) (F.forall_U_le hC) ⟨ℓ, hℓ, rfl⟩
theorem dual_newNorm_G_le_one (hC : Choice θ s ρ δ γ r κ d η ξ) {ℓ : Lift} (hℓ : F.Valid ℓ) :
    (F.newNorm δ γ).dual (F.G δ γ ℓ) ≤ 1 :=
  EquivNorm.dual_perturb_le_one_of_mem (F.forall_V_le hC) (F.forall_U_le hC) ⟨ℓ, hℓ, rfl⟩
    (by
      rintro _ ⟨ℓ', hℓ', rfl⟩
      exact F.norm_G_Y_le_one hC hℓ' hℓ)
theorem newNorm_le (hC : Choice θ s ρ δ γ r κ d η ξ) (x : X) :
    F.newNorm δ γ x ≤ (1 + 11 / 10 * δ) * N x :=
  EquivNorm.perturb_le_mul (F.forall_V_le hC) (F.forall_U_le hC) hC.one_le_C x
theorem le_newNorm (hC : Choice θ s ρ δ γ r κ d η ξ) (x : X) :
    N x ≤ (1 + 11 / 10 * δ) * F.newNorm δ γ x :=
  EquivNorm.le_mul_perturb (F.forall_V_le hC) (F.forall_U_le hC) hC.one_le_C x
theorem dist_newNorm_le (hC : Choice θ s ρ δ γ r κ d η ξ) :
    dist (F.newNorm δ γ) N ≤ Real.log (1 + 11 / 10 * δ) :=
  EquivNorm.dist_perturb_le (F.forall_V_le hC) (F.forall_U_le hC) hC.one_le_C
theorem lt_or_exists_lt_of_lt_newNorm (hC : Choice θ s ρ δ γ r κ d η ξ) {x : X} {t : ℝ}
    (h : t < F.newNorm δ γ x) : t < N x ∨ ∃ g ∈ F.V δ γ, t < ‖g x‖ :=
  EquivNorm.lt_or_exists_lt_of_lt_perturb (F.forall_V_le hC) (F.forall_U_le hC) h
theorem exists_lt_of_lt_dual_newNorm (hC : Choice θ s ρ δ γ r κ d η ξ)
    {f : StrongDual 𝕜 X} {t : ℝ} (h : t < (F.newNorm δ γ).dual f) :
    (∃ x, N x ≤ 1 ∧ (∀ g ∈ F.V δ γ, ‖g x‖ ≤ 1) ∧ t < ‖f x‖) ∨ ∃ u ∈ F.U δ γ, t < ‖f u‖ :=
  EquivNorm.exists_lt_of_lt_dual_perturb (F.forall_V_le hC) (F.forall_U_le hC) h
end Families
end NormAttainment
end
section
noncomputable section
open Filter Topology
namespace NormAttainment
variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
theorem EquivNorm.dual_le_of_forall_le (N : EquivNorm 𝕜 X) {f : StrongDual 𝕜 X} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ x, N x ≤ 1 → ‖f x‖ ≤ c) : N.dual f ≤ c := by
  refine N.dual_le hc fun x => ?_
  have := EquivNorm.apply_le_div_mul_of_forall_le ((normSeminorm 𝕜 𝕜).comp f.toLinearMap) N
    one_pos (fun x hx => by simpa using h x hx) x
  simpa using this
theorem tendsto_zero_of_forall_eventually_norm_le {E : Type*} [SeminormedAddCommGroup E]
    {a : ℕ → E} (h : ∀ ε > 0, ∀ᶠ i in atTop, ‖a i‖ ≤ ε) : Tendsto a atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun i => ha.trans_le (norm_nonneg _),
    fun a ha => ?_⟩
  exact (h (a / 2) (by linarith)).mono fun i hi => by linarith
theorem tendsto_dual_comp_of_isCompactOperator (N : EquivNorm 𝕜 X) {K : X →L[𝕜] X}
    (hK : IsCompactOperator K) {g : ℕ → StrongDual 𝕜 X} {C : ℝ} (hg : ∀ i, N.dual (g i) ≤ C)
    (hg0 : WeakStarTendsto g 0) : Tendsto (fun i => N.dual ((g i).comp K)) atTop (𝓝 0) := by
  obtain ⟨L, hL, hKL⟩ := hK.image_closedBall_subset_compact N.lower⁻¹
  set B := N.dual.lower⁻¹ * C with hBdef
  have hgB : ∀ i, ‖g i‖ ≤ B := fun i => (N.dual.norm_le_mul _).trans
    (mul_le_mul_of_nonneg_left (hg i) (inv_nonneg.2 N.dual.lower_pos.le))
  have hB : 0 ≤ B := (norm_nonneg _).trans (hgB 0)
  refine tendsto_zero_of_forall_eventually_norm_le fun ε hε => ?_
  have he : 0 < ε / (2 * (B + 1)) := by positivity
  obtain ⟨t, -, htf, hcover⟩ := finite_cover_balls_of_compact hL he
  have hev : ∀ᶠ i in atTop, ∀ y ∈ t, ‖g i y‖ ≤ ε / 2 := by
    refine (Filter.eventually_all_finite htf).2 fun y _ => ?_
    have h0 := (hg0 y).norm
    simp only [zero_apply, norm_zero] at h0
    exact (h0.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 2))).mono fun i hi => hi.le
  refine hev.mono fun i hi => ?_
  rw [Real.norm_of_nonneg (N.dual.nonneg _)]
  have hBe : B * (ε / (2 * (B + 1))) ≤ ε / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  refine N.dual_le_of_forall_le hε.le fun x hx => ?_
  have hxB : x ∈ Metric.closedBall (0 : X) N.lower⁻¹ := by
    rw [mem_closedBall_zero_iff]
    exact (N.norm_le_mul x).trans (by
      simpa using mul_le_mul_of_nonneg_left hx (inv_nonneg.2 N.lower_pos.le))
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (hcover (hKL ⟨x, hxB, rfl⟩))
  rw [Metric.mem_ball, dist_eq_norm] at hxy
  have h1 : ‖g i (K x - y)‖ ≤ B * (ε / (2 * (B + 1))) :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (hgB i) hxy.le (norm_nonneg _) hB)
  have h2 : ‖g i (K x)‖ ≤ ‖g i y‖ + ‖g i (K x - y)‖ := by
    rw [map_sub]
    simpa using norm_le_insert' (g i (K x)) (g i y)
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
  linarith [hi y hy]
namespace Families
theorem norm_add₈_le {E : Type*} [SeminormedAddCommGroup E] (a b c d e f g h : E) :
    ‖a + b + c + d + e + f + g + h‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖f‖ + ‖g‖ + ‖h‖ := by
  have h1 := norm_add_le (a + b + c + d + e + f + g) h
  have h2 := norm_add_le (a + b + c + d + e + f) g
  have h3 := norm_add_le (a + b + c + d + e) f
  have h4 := norm_add_le (a + b + c + d) e
  have h5 := norm_add_le (a + b + c) d
  have h6 := norm_add_le (a + b) c
  have h7 := norm_add_le a b
  linarith
theorem Lift.sgn_mul_sgn {γ : ℝ} (hγ : 0 ≤ γ) (ℓ ℓ' : Lift) :
    ℓ.sgn γ * ℓ'.sgn γ = if ℓ.σ = ℓ'.σ then γ else -γ := by
  obtain ⟨_, _, _, _, _ | _⟩ := ℓ <;> obtain ⟨_, _, _, _, _ | _⟩ := ℓ' <;>
    simp [Lift.sgn, Real.mul_self_sqrt hγ]
theorem Lift.abs_coef_le {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (ℓ ℓ' : Lift) :
    |ℓ.coef γ ℓ'| ≤ 1 := by
  unfold Lift.coef
  rw [abs_le]
  split_ifs <;> constructor <;> linarith
theorem sum_ofReal_mul_const_add {ι : Type*} (t : Finset ι) (w : ι → ℝ)
    (hw : ∑ j ∈ t, w j = 1) (C : 𝕜) (D : ι → 𝕜) :
    ∑ j ∈ t, ((w j : ℝ) : 𝕜) * (C + D j) = C + ∑ j ∈ t, ((w j : ℝ) : 𝕜) * D j := by
  have h : ∑ j ∈ t, ((w j : ℝ) : 𝕜) = 1 := by
    rw [← RCLike.ofReal_sum, hw, RCLike.ofReal_one]
  rw [Finset.sum_congr rfl fun j _ => mul_add (((w j : ℝ) : 𝕜)) C (D j),
    Finset.sum_add_distrib, ← Finset.sum_mul, h, one_mul]
theorem sum_ofReal_mul_add_const {ι : Type*} (t : Finset ι) (w : ι → ℝ)
    (hw : ∑ j ∈ t, w j = 1) (C : 𝕜) (D : ι → 𝕜) :
    ∑ j ∈ t, ((w j : ℝ) : 𝕜) * (D j + C) = ∑ j ∈ t, ((w j : ℝ) : 𝕜) * D j + C := by
  rw [Finset.sum_congr rfl fun j _ => by rw [add_comm (D j) C], sum_ofReal_mul_const_add t w hw,
    add_comm]
theorem norm_sum_ofReal_mul_le {ι : Type*} (t : Finset ι) (w : ι → ℝ)
    (hw0 : ∀ j ∈ t, 0 ≤ w j) (hw : ∑ j ∈ t, w j = 1) (Z : ι → 𝕜) {B : ℝ}
    (hZ : ∀ j ∈ t, ‖Z j‖ ≤ B) : ‖∑ j ∈ t, ((w j : ℝ) : 𝕜) * Z j‖ ≤ B := by
  refine (norm_sum_le _ _).trans ?_
  calc ∑ j ∈ t, ‖((w j : ℝ) : 𝕜) * Z j‖ ≤ ∑ j ∈ t, w j * B :=
        Finset.sum_le_sum fun j hj => by
          rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (hw0 j hj)]
          exact mul_le_mul_of_nonneg_left (hZ j hj) (hw0 j hj)
    _ = B := by rw [← Finset.sum_mul, hw, one_mul]
theorem sum_ofReal_mul_apply {ι : Type*} (t : Finset ι) (w : ι → ℝ) (hw : ∑ k ∈ t, w k = 1)
    (f : StrongDual 𝕜 X) (β : 𝕜) (v : ι → StrongDual 𝕜 X) (x : X) (u : ι → X)
    (T : X →L[𝕜] X) :
    ∑ k ∈ t, ((w k : ℝ) : 𝕜) * (f + β • v k) (T (x + u k)) =
      f (T x) + f (T (∑ k ∈ t, ((w k : ℝ) : 𝕜) • u k)) +
        β * (∑ k ∈ t, ((w k : ℝ) : 𝕜) • v k) (T x) +
        β * ∑ k ∈ t, ((w k : ℝ) : 𝕜) * v k (T (u k)) := by
  have h : ∑ k ∈ t, ((w k : ℝ) : 𝕜) = 1 := by
    rw [← RCLike.ofReal_sum, hw, RCLike.ofReal_one]
  calc ∑ k ∈ t, ((w k : ℝ) : 𝕜) * (f + β • v k) (T (x + u k))
      = ∑ k ∈ t, (((w k : ℝ) : 𝕜) * f (T x) + ((w k : ℝ) : 𝕜) * f (T (u k)) +
          β * (((w k : ℝ) : 𝕜) * v k (T x)) + β * (((w k : ℝ) : 𝕜) * v k (T (u k)))) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [add_apply, smul_apply, map_add, smul_eq_mul]
        ring
    _ = (∑ k ∈ t, ((w k : ℝ) : 𝕜)) * f (T x) + ∑ k ∈ t, ((w k : ℝ) : 𝕜) * f (T (u k)) +
          β * ∑ k ∈ t, ((w k : ℝ) : 𝕜) * v k (T x) +
          β * ∑ k ∈ t, ((w k : ℝ) : 𝕜) * v k (T (u k)) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
          Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    _ = _ := by
        rw [h, one_mul]
        simp only [map_sum, map_smul, smul_eq_mul, sum_apply, smul_apply]
variable {N : EquivNorm 𝕜 X} {z : StrongDual 𝕜 (X →L[𝕜] X)} {ρ r d η : ℝ}
  {P : Partition N ρ r d} (F : Families N z P η) {θ s δ γ κ ξ : ℝ}
theorem G_apply_Y (δ γ : ℝ) (ℓ : Lift) (T : X →L[𝕜] X) :
    F.G δ γ ℓ (T (F.Y δ γ ℓ)) = ((Param.A N δ (P.rep ℓ.n ℓ.m) : ℝ) : 𝕜) ^ 2 *
      (((P.rep ℓ.n ℓ.m).f + P.β γ ℓ.n ℓ.m • F.v ℓ.n ℓ.k) (T ((P.rep ℓ.n ℓ.m).x + F.u ℓ.n ℓ.k)) +
        ((ℓ.sgn γ : ℝ) : 𝕜) * (((P.rep ℓ.n ℓ.m).f + P.β γ ℓ.n ℓ.m • F.v ℓ.n ℓ.k)
            (T (F.e ℓ.n ℓ.m ℓ.j)) +
          (P.rep ℓ.n ℓ.m).c * F.e' ℓ.n ℓ.m ℓ.j (T ((P.rep ℓ.n ℓ.m).x + F.u ℓ.n ℓ.k))) +
        ((ℓ.sgn γ : ℝ) : 𝕜) ^ 2 * ((P.rep ℓ.n ℓ.m).c * F.e' ℓ.n ℓ.m ℓ.j (T (F.e ℓ.n ℓ.m ℓ.j)))) := by
  simp only [Families.G, Families.Y, smul_apply, map_smul, map_add, add_apply, smul_eq_mul]
  ring
theorem tendsto_K_terms {K : X →L[𝕜] X} (hK : IsCompactOperator K) {ℓ : ℕ → Lift}
    (hℓ : ∀ i, F.Valid (ℓ i)) (hn : Tendsto (fun i => (ℓ i).n) atTop atTop) :
    Tendsto (fun i => N (K (F.u (ℓ i).n (ℓ i).k))) atTop (𝓝 0) ∧
      Tendsto (fun i => N (K (F.e (ℓ i).n (ℓ i).m (ℓ i).j))) atTop (𝓝 0) ∧
      Tendsto (fun i => N.dual ((F.v (ℓ i).n (ℓ i).k).comp K)) atTop (𝓝 0) ∧
      Tendsto (fun i => N.dual ((F.e' (ℓ i).n (ℓ i).m (ℓ i).j).comp K)) atTop (𝓝 0) := by
  have hk : ∀ i, (ℓ i).k ∈ F.R (ℓ i).n := fun i => F.Ra_subset _ _ (hℓ i).2.1
  have hb := fun n => (P.base_isParam n).bounds
  have hu : ∀ i, N (F.u (ℓ i).n (ℓ i).k) ≤ 2 := fun i => by
    have h := F.norm_base_add_u _ _ (hk i)
    have h' : N (F.u (ℓ i).n (ℓ i).k) ≤ N ((P.base (ℓ i).n).x + F.u (ℓ i).n (ℓ i).k) +
        N (P.base (ℓ i).n).x := by
      simpa using map_sub_le_add N ((P.base (ℓ i).n).x + F.u (ℓ i).n (ℓ i).k)
        (P.base (ℓ i).n).x
    linarith [(hb (ℓ i).n).1]
  have hv : ∀ i, N.dual (F.v (ℓ i).n (ℓ i).k) ≤ 2 := fun i => by
    have h := F.dual_base_add_v _ _ (hk i)
    have h' : N.dual (F.v (ℓ i).n (ℓ i).k) ≤ N.dual ((P.base (ℓ i).n).f + F.v (ℓ i).n (ℓ i).k) +
        N.dual (P.base (ℓ i).n).f := by
      simpa using map_sub_le_add N.dual ((P.base (ℓ i).n).f + F.v (ℓ i).n (ℓ i).k)
        (P.base (ℓ i).n).f
    linarith [(hb (ℓ i).n).2.1]
  have hev : ∀ n₀, ∀ᶠ i in atTop, n₀ ≤ (ℓ i).n := fun n₀ => hn.eventually_ge_atTop n₀
  have hwu : WeakTendsto 𝕜 (fun i => F.u (ℓ i).n (ℓ i).k) 0 := fun φ => by
    rw [map_zero]
    refine tendsto_zero_of_forall_eventually_norm_le fun ε hε => ?_
    obtain ⟨n₀, hn₀⟩ := F.u_weak φ ε hε
    exact (hev n₀).mono fun i hi => hn₀ _ hi _ (hk i)
  have hwe : WeakTendsto 𝕜 (fun i => F.e (ℓ i).n (ℓ i).m (ℓ i).j) 0 := fun φ => by
    rw [map_zero]
    refine tendsto_zero_of_forall_eventually_norm_le fun ε hε => ?_
    obtain ⟨n₀, hn₀⟩ := F.e_weak φ ε hε
    exact (hev n₀).mono fun i hi => hn₀ _ hi _ _ (hℓ i).2.2
  have hwv : WeakStarTendsto (fun i => F.v (ℓ i).n (ℓ i).k) 0 := fun w => by
    rw [zero_apply]
    refine tendsto_zero_of_forall_eventually_norm_le fun ε hε => ?_
    obtain ⟨n₀, hn₀⟩ := F.v_weakStar w ε hε
    exact (hev n₀).mono fun i hi => hn₀ _ hi _ (hk i)
  have hwe' : WeakStarTendsto (fun i => F.e' (ℓ i).n (ℓ i).m (ℓ i).j) 0 := fun w => by
    rw [zero_apply]
    refine tendsto_zero_of_forall_eventually_norm_le fun ε hε => ?_
    obtain ⟨n₀, hn₀⟩ := F.e'_weakStar w ε hε
    exact (hev n₀).mono fun i hi => hn₀ _ hi _ _ (hℓ i).2.2
  have hKu := tendsto_of_isCompactOperator_of_weakTendsto hK hwu
  have hKe := tendsto_of_isCompactOperator_of_weakTendsto hK hwe
  rw [map_zero] at hKu hKe
  exact ⟨N.tendsto_zero_of_tendsto_zero hKu, N.tendsto_zero_of_tendsto_zero hKe,
    tendsto_dual_comp_of_isCompactOperator N hK hv hwv,
    tendsto_dual_comp_of_isCompactOperator N hK (fun i => F.dual_e' _ _ _ (hℓ i).2.2) hwe'⟩
theorem gain (hC : Choice θ s ρ δ γ r κ d η ξ) (hzN : ∀ T : X →L[𝕜] X, ‖z T‖ ≤ N.opNorm T)
    (M' : EquivNorm 𝕜 X) (hY : ∀ ℓ, F.Valid ℓ → M' (F.Y δ γ ℓ) ≤ 1)
    (hG : ∀ ℓ, F.Valid ℓ → M'.dual (F.G δ γ ℓ) ≤ 1) {p : Param 𝕜 X} (hp : p.IsGood N ρ)
    (T : X →L[𝕜] X) :
    ‖p.W z T‖ ≤ (Param.A N δ p ^ 2)⁻¹ * M'.opNorm T +
      (6 * η / ρ + 3 * d) * (N.opNorm T + M'.opNorm T) := by
  obtain ⟨hρ8, hδρ, hsq, hγsq, hr, hγ, hη⟩ := hC.small
  have hρ := hC.ρ_pos
  have hδ := hC.δ_pos
  have hγ0 := hC.γ_pos.le
  have hd := hC.d_pos
  have hη0 := hC.η_pos
  have hTN := N.opNorm_nonneg T
  have hTM := M'.opNorm_nonneg T
  obtain ⟨n, m, hact, hD⟩ := P.exists_active p hp
  have hqb := (P.rep_isParam n m).bounds
  have hpb := hp.isParam.bounds
  have hβ := P.norm_β_le_two hC hact
  obtain ⟨hA1, hA⟩ := Param.A_mem hδ.le hqb.1 hqb.2.1
  obtain ⟨hA1p, hAp⟩ := Param.A_mem hδ.le hpb.1 hpb.2.1
  have hM : ∀ ℓ, F.Valid ℓ → ‖F.G δ γ ℓ (T (F.Y δ γ ℓ))‖ ≤ M'.opNorm T := fun ℓ hℓ =>
    (M'.norm_apply_le_dual_mul _ _).trans <| by
      calc M'.dual (F.G δ γ ℓ) * M' (T (F.Y δ γ ℓ)) ≤ 1 * (M'.opNorm T * 1) :=
            mul_le_mul (hG ℓ hℓ) ((M'.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_left (hY ℓ hℓ) hTM)) (M'.nonneg _) zero_le_one
        _ = _ := by ring
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = Param.A N δ (P.rep n m) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℕ → 𝕜, ∀ k, g k =
      ((P.rep n m).f + P.β γ n m • F.v n k) (T ((P.rep n m).x + F.u n k)) := ⟨_, fun _ => rfl⟩
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ℕ → 𝕜, ∀ j, Ψ j = F.e' n m j (T (F.e n m j)) := ⟨_, fun _ => rfl⟩
  have hpair : ∀ k j, F.G δ γ ⟨n, m, k, j, true⟩ (T (F.Y δ γ ⟨n, m, k, j, true⟩)) +
      F.G δ γ ⟨n, m, k, j, false⟩ (T (F.Y δ γ ⟨n, m, k, j, false⟩)) =
      2 * ((A : 𝕜) ^ 2 * g k + (A : 𝕜) ^ 2 * ((γ : 𝕜) * ((P.rep n m).c * Ψ j))) := by
    intro k j
    have h1 : ((Lift.sgn γ ⟨n, m, k, j, true⟩ : ℝ) : 𝕜) = ((Real.sqrt γ : ℝ) : 𝕜) := by
      simp [Lift.sgn]
    have h2 : ((Lift.sgn γ ⟨n, m, k, j, false⟩ : ℝ) : 𝕜) = -((Real.sqrt γ : ℝ) : 𝕜) := by
      simp [Lift.sgn]
    have hs : ((Real.sqrt γ : ℝ) : 𝕜) ^ 2 = (γ : 𝕜) := by
      rw [← RCLike.ofReal_pow, Real.sq_sqrt hγ0]
    rw [F.G_apply_Y, F.G_apply_Y, h1, h2, hg, hΨ, hAdef]
    linear_combination (2 * ((Param.A N δ (P.rep n m) : ℝ) : 𝕜) ^ 2 *
      ((P.rep n m).c * F.e' n m j (T (F.e n m j)))) * hs
  have hΦ : ∀ k ∈ F.Ra n m, ∀ j ∈ F.Q n m,
      ‖(A : 𝕜) ^ 2 * g k + (A : 𝕜) ^ 2 * ((γ : 𝕜) * ((P.rep n m).c * Ψ j))‖ ≤ M'.opNorm T := by
    intro k hk j hj
    have h1 := hM _ (show F.Valid ⟨n, m, k, j, true⟩ from ⟨hact, hk, hj⟩)
    have h2 := hM _ (show F.Valid ⟨n, m, k, j, false⟩ from ⟨hact, hk, hj⟩)
    have h3 : ‖(2 : 𝕜) * ((A : 𝕜) ^ 2 * g k + (A : 𝕜) ^ 2 * ((γ : 𝕜) * ((P.rep n m).c * Ψ j)))‖
        ≤ 2 * M'.opNorm T := by
      rw [← hpair]
      exact (norm_add_le _ _).trans (by linarith)
    rw [norm_mul, RCLike.norm_two] at h3
    linarith
  have hSnorm : ‖∑ k ∈ F.Ra n m, ((F.wa n m k : ℝ) : 𝕜) * ∑ j ∈ F.Q n m,
      ((F.wc n m j : ℝ) : 𝕜) * ((A : 𝕜) ^ 2 * g k +
        (A : 𝕜) ^ 2 * ((γ : 𝕜) * ((P.rep n m).c * Ψ j)))‖ ≤ M'.opNorm T :=
    norm_sum_ofReal_mul_le _ _ (fun k _ => F.wa_nonneg n m k) (F.wa_sum n m) _ fun k hk =>
      norm_sum_ofReal_mul_le _ _ (fun j _ => F.wc_nonneg n m j) (F.wc_sum n m) _ fun j hj =>
        hΦ k hk j hj
  have hSval : ∑ k ∈ F.Ra n m, ((F.wa n m k : ℝ) : 𝕜) * ∑ j ∈ F.Q n m,
      ((F.wc n m j : ℝ) : 𝕜) * ((A : 𝕜) ^ 2 * g k +
        (A : 𝕜) ^ 2 * ((γ : 𝕜) * ((P.rep n m).c * Ψ j))) =
      (A : 𝕜) ^ 2 * (∑ k ∈ F.Ra n m, ((F.wa n m k : ℝ) : 𝕜) * g k +
        (γ : 𝕜) * ((P.rep n m).c * ∑ j ∈ F.Q n m, ((F.wc n m j : ℝ) : 𝕜) * Ψ j)) := by
    simp only [sum_ofReal_mul_const_add _ _ (F.wc_sum n m)]
    rw [sum_ofReal_mul_add_const _ _ (F.wa_sum n m), mul_add, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun k _ => by ring
    · exact Finset.sum_congr rfl fun j _ => by ring
  have hgsum := sum_ofReal_mul_apply (F.Ra n m) (F.wa n m) (F.wa_sum n m) (P.rep n m).f
    (P.β γ n m) (F.v n) (P.rep n m).x (F.u n) T
  simp only [← hg] at hgsum
  have he1 : ‖(P.rep n m).f (T (∑ k ∈ F.Ra n m, ((F.wa n m k : ℝ) : 𝕜) • F.u n k))‖ ≤
      η * N.opNorm T :=
    calc _ ≤ N.dual (P.rep n m).f * N (T (∑ k ∈ F.Ra n m, ((F.wa n m k : ℝ) : 𝕜) • F.u n k)) :=
          N.norm_apply_le_dual_mul _ _
      _ ≤ 1 * (N.opNorm T * η) :=
          mul_le_mul hqb.2.1 ((N.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_left (F.mazur_u n m) hTN)) (N.nonneg _) zero_le_one
      _ = _ := by ring
  have he2 : ‖P.β γ n m * (∑ k ∈ F.Ra n m, ((F.wa n m k : ℝ) : 𝕜) • F.v n k)
      (T (P.rep n m).x)‖ ≤ 2 * (η * N.opNorm T) := by
    rw [norm_mul]
    refine mul_le_mul hβ ?_ (norm_nonneg _) zero_le_two
    calc _ ≤ N.dual (∑ k ∈ F.Ra n m, ((F.wa n m k : ℝ) : 𝕜) • F.v n k) * N (T (P.rep n m).x) :=
          N.norm_apply_le_dual_mul _ _
      _ ≤ η * (N.opNorm T * 1) :=
          mul_le_mul (F.mazur_v n m) ((N.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_left hqb.1 hTN)) (N.nonneg _) hη0.le
      _ = _ := by ring
  have he3 : ‖P.β γ n m * (∑ k ∈ F.Ra n m, ((F.wa n m k : ℝ) : 𝕜) * F.v n k (T (F.u n k)) -
      (P.base n).c * z T)‖ ≤ 2 * (η * N.opNorm T) := by
    rw [norm_mul]
    exact mul_le_mul hβ (F.mazur_uv n m T) (norm_nonneg _) zero_le_two
  have he4 : ‖(γ : 𝕜) * ((P.rep n m).c *
      (∑ j ∈ F.Q n m, ((F.wc n m j : ℝ) : 𝕜) * Ψ j - z T))‖ ≤ γ * (2 * (η * N.opNorm T)) := by
    rw [norm_mul, norm_mul, RCLike.norm_ofReal, abs_of_nonneg hγ0]
    refine mul_le_mul_of_nonneg_left (mul_le_mul (Param.norm_c_le_two (P.rep_isParam n m)) ?_
      (norm_nonneg _) zero_le_two) hγ0
    simp only [hΨ]
    exact F.code_mazur n m T
  have hβc := P.β_mul_base_c hρ γ hact
  push_cast at hβc
  have hid : (A : 𝕜) ^ 2 * (∑ k ∈ F.Ra n m, ((F.wa n m k : ℝ) : 𝕜) * g k +
      (γ : 𝕜) * ((P.rep n m).c * ∑ j ∈ F.Q n m, ((F.wc n m j : ℝ) : 𝕜) * Ψ j)) =
      (A : 𝕜) ^ 2 * ((P.rep n m).W z T +
        ((P.rep n m).f (T (∑ k ∈ F.Ra n m, ((F.wa n m k : ℝ) : 𝕜) • F.u n k)) +
          P.β γ n m * (∑ k ∈ F.Ra n m, ((F.wa n m k : ℝ) : 𝕜) • F.v n k) (T (P.rep n m).x) +
          P.β γ n m * (∑ k ∈ F.Ra n m, ((F.wa n m k : ℝ) : 𝕜) * F.v n k (T (F.u n k)) -
            (P.base n).c * z T) +
          (γ : 𝕜) * ((P.rep n m).c *
            (∑ j ∈ F.Q n m, ((F.wc n m j : ℝ) : 𝕜) * Ψ j - z T)))) := by
    rw [hgsum, Param.W_apply]
    linear_combination ((A : 𝕜) ^ 2 * z T) * hβc
  rw [hSval, hid, norm_mul, norm_pow, RCLike.norm_ofReal] at hSnorm
  have hA0 : 0 < A := by rw [hAdef]; linarith
  rw [abs_of_pos hA0, ← le_inv_mul_iff₀ (by positivity)] at hSnorm
  have hδ1 : δ ≤ 1 := by linarith
  have hρ1 : ρ ≤ 1 := by linarith
  have hδρ1 : δ * ρ ≤ 1 * 1 := mul_le_mul hδ1 hρ1 hρ.le zero_le_one
  have hγ2 : γ * (2 * (η * N.opNorm T)) ≤ 1 / 2 * (2 * (η * N.opNorm T)) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hWq : ‖(P.rep n m).W z T‖ ≤ (A ^ 2)⁻¹ * M'.opNorm T + 6 * (η * N.opNorm T) := by
    have h1 := norm_sub_le ((P.rep n m).W z T +
        ((P.rep n m).f (T (∑ k ∈ F.Ra n m, ((F.wa n m k : ℝ) : 𝕜) • F.u n k)) +
          P.β γ n m * (∑ k ∈ F.Ra n m, ((F.wa n m k : ℝ) : 𝕜) • F.v n k) (T (P.rep n m).x) +
          P.β γ n m * (∑ k ∈ F.Ra n m, ((F.wa n m k : ℝ) : 𝕜) * F.v n k (T (F.u n k)) -
            (P.base n).c * z T) +
          (γ : 𝕜) * ((P.rep n m).c *
            (∑ j ∈ F.Q n m, ((F.wc n m j : ℝ) : 𝕜) * Ψ j - z T))))
      ((P.rep n m).f (T (∑ k ∈ F.Ra n m, ((F.wa n m k : ℝ) : 𝕜) • F.u n k)) +
          P.β γ n m * (∑ k ∈ F.Ra n m, ((F.wa n m k : ℝ) : 𝕜) • F.v n k) (T (P.rep n m).x) +
          P.β γ n m * (∑ k ∈ F.Ra n m, ((F.wa n m k : ℝ) : 𝕜) * F.v n k (T (F.u n k)) -
            (P.base n).c * z T) +
          (γ : 𝕜) * ((P.rep n m).c *
            (∑ j ∈ F.Q n m, ((F.wc n m j : ℝ) : 𝕜) * Ψ j - z T)))
    rw [add_sub_cancel_right] at h1
    have h2 := (norm_add_le _ _).trans (add_le_add norm_add₃_le le_rfl) |>.trans
      (add_le_add (add_le_add (add_le_add he1 he2) he3) he4)
    linarith
  have hWpq := Param.norm_W_sub_le hzN hpb.2.1 hqb.1 (p := p) (q := P.rep n m) T
  have hWpq' : ‖p.W z T - (P.rep n m).W z T‖ ≤ 2 * d * N.opNorm T :=
    hWpq.trans (mul_le_mul_of_nonneg_right (by linarith) hTN)
  have hsplit : ‖p.W z T‖ ≤ ‖(P.rep n m).W z T‖ + ‖p.W z T - (P.rep n m).W z T‖ := by
    simpa using norm_add_le ((P.rep n m).W z T) (p.W z T - (P.rep n m).W z T)
  have hinv : (A ^ 2)⁻¹ ≤ (Param.A N δ p ^ 2)⁻¹ + d := by
    have hab : |Param.A N δ p - A| ≤ δ * (d / 20) := by
      rw [hAdef, Param.A, Param.A, show 1 + δ * Param.H N p - (1 + δ * Param.H N (P.rep n m)) =
        δ * (Param.H N p - Param.H N (P.rep n m)) by ring, abs_mul, abs_of_pos hδ]
      exact mul_le_mul_of_nonneg_left ((Param.abs_H_sub_le p _).trans (by linarith)) hδ.le
    have hA1' : 1 ≤ A := by rw [hAdef]; linarith
    have hAp1 : 1 ≤ Param.A N δ p := by linarith
    rw [← sub_le_iff_le_add', inv_sub_inv (by positivity) (by positivity),
      div_le_iff₀ (by positivity)]
    have h1 := abs_le.1 hab
    have h2 : 1 ≤ A ^ 2 * Param.A N δ p ^ 2 :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hA1') (one_le_pow₀ hAp1)
    have h3 : Param.A N δ p ^ 2 - A ^ 2 ≤ δ * (d / 20) * (Param.A N δ p + A) := by
      have : Param.A N δ p ^ 2 - A ^ 2 = (Param.A N δ p - A) * (Param.A N δ p + A) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right h1.2 (by linarith)
    have h4 : δ * (d / 20) * (Param.A N δ p + A) ≤ 1 * (d / 20) * 4 := by
      have hA2 : A ≤ 1 + δ := by rw [hAdef]; exact hA
      exact mul_le_mul (mul_le_mul_of_nonneg_right hδ1 (by positivity)) (by linarith)
        (by linarith) (by positivity)
    exact (h3.trans (h4.trans (by linarith))).trans (le_mul_of_one_le_right hd.le h2)
  have h6 : 6 * η ≤ 6 * η / ρ := by
    rw [le_div_iff₀ hρ]
    exact mul_le_of_le_one_right (by positivity) hρ1
  have h7 := mul_le_mul_of_nonneg_right hinv hTM
  have h8 := mul_le_mul_of_nonneg_right h6 hTN
  have h9 : 0 ≤ 6 * η / ρ * M'.opNorm T := mul_nonneg (by positivity) hTM
  have h10 := mul_nonneg hd.le hTM
  have h11 := mul_nonneg hd.le hTN
  linarith
theorem compare (hC : Choice θ s ρ δ γ r κ d η ξ) (hz1 : z (ContinuousLinearMap.id 𝕜 X) = 1)
    (hzK : ∀ K : X →L[𝕜] X, IsCompactOperator K → z K = 0) {ℓ ℓ' : Lift} (hℓ : F.Valid ℓ)
    (hℓ' : F.Valid ℓ') (hn : ℓ.n = ℓ'.n) {c : 𝕜} {K : X →L[𝕜] X} (hK : IsCompactOperator K)
    (hc : ‖c‖ ≤ 1) (hT : N.opNorm (c • ContinuousLinearMap.id 𝕜 X + K) ≤ 2) {p : Param 𝕜 X}
    (hp : p = P.rep ℓ.n ℓ.m ∨ p = P.rep ℓ'.n ℓ'.m) :
    ‖F.G δ γ ℓ' ((c • ContinuousLinearMap.id 𝕜 X + K) (F.Y δ γ ℓ)) -
        ((Param.A N δ (P.rep ℓ.n ℓ.m) * Param.A N δ (P.rep ℓ'.n ℓ'.m) : ℝ) : 𝕜) *
          (((ℓ.coef γ ℓ' : ℝ) : 𝕜) * p.W z (c • ContinuousLinearMap.id 𝕜 X + K) +
            ((1 - ℓ.coef γ ℓ' : ℝ) : 𝕜) * p.f ((c • ContinuousLinearMap.id 𝕜 X + K) p.x))‖ ≤
      Param.A N δ (P.rep ℓ.n ℓ.m) * Param.A N δ (P.rep ℓ'.n ℓ'.m) *
        (14 * η / ρ + (if ℓ.m = ℓ'.m then 0 else 21 * r / ρ) +
          10 / ρ * (N (K (F.u ℓ.n ℓ.k)) + N (K (F.e ℓ.n ℓ.m ℓ.j)) +
            N.dual ((F.v ℓ'.n ℓ'.k).comp K) + N.dual ((F.e' ℓ'.n ℓ'.m ℓ'.j).comp K))) := by
  obtain ⟨n, m, k, j, σ⟩ := ℓ
  obtain ⟨n', m', k', j', σ'⟩ := ℓ'
  obtain ⟨hact, hk, hj⟩ := hℓ
  obtain ⟨hact', hk', hj'⟩ := hℓ'
  dsimp only at hn hact hk hj hact' hk' hj' hp ⊢
  subst hn
  obtain ⟨hρ8, hδρ, hsq, hγsq, hr, hγ, hη⟩ := hC.small
  have hρ := hC.ρ_pos
  have hδ := hC.δ_pos
  have hγ0 := hC.γ_pos.le
  have hη0 := hC.η_pos.le
  have hr0 := hC.r_pos.le
  have hsq0 := Real.sqrt_nonneg γ
  have hδ1 : δ ≤ 1 := by linarith
  have hρ1 : ρ ≤ 1 := by linarith
  have hδρ1 : δ * ρ ≤ 1 * 1 := mul_le_mul hδ1 hρ1 hρ.le zero_le_one
  have hsq1 : Real.sqrt γ ≤ 1 / 1000 := by linarith
  have hγ1 : γ ≤ 1 / 2 := by linarith
  have hkR := F.Ra_subset _ _ hk
  have hkR' := F.Ra_subset _ _ hk'
  have hu := F.norm_u_le hkR
  have hv' := F.dual_v_le hkR'
  have he := F.norm_e _ _ _ hj
  have he' := F.dual_e' _ _ _ hj'
  have hqb := (P.rep_isParam n m).bounds
  have hqb' := (P.rep_isParam n m').bounds
  have hc' := Param.norm_c_le_two (P.rep_isParam n m')
  have hβ' := P.norm_β_le_two hC hact'
  have key : ∀ (φ : StrongDual 𝕜 X) (y : X) {a b : ℝ}, N.dual φ ≤ a → N y ≤ b →
      ‖φ y‖ ≤ a * b := fun φ y a b ha hb => (N.norm_apply_le_dual_mul φ y).trans
    (mul_le_mul ha hb (N.nonneg _) ((N.dual.nonneg _).trans ha))
  set T := c • ContinuousLinearMap.id 𝕜 X + K with hTdef
  have hzT : z T = c := by
    rw [hTdef, map_add, map_smul, hz1, hzK K hK, smul_eq_mul, mul_one, add_zero]
  have hTy : ∀ y, N (T y) ≤ 2 * N y := fun y =>
    (N.le_opNorm T y).trans (mul_le_mul_of_nonneg_right hT (N.nonneg _))
  obtain ⟨κ₀, hκ₀⟩ : ∃ κ₀ : ℝ, κ₀ = Lift.coef γ ⟨n, m, k, j, σ⟩ ⟨n, m', k', j', σ'⟩ :=
    ⟨_, rfl⟩
  rw [← hκ₀]
  have hκabs : ‖((κ₀ : ℝ) : 𝕜)‖ ≤ 1 := by
    rw [RCLike.norm_ofReal, hκ₀]
    exact Lift.abs_coef_le hγ0 (by linarith) _ _
  obtain ⟨s₁, hs₁⟩ : ∃ s₁ : 𝕜, s₁ = ((Lift.sgn γ ⟨n, m, k, j, σ⟩ : ℝ) : 𝕜) := ⟨_, rfl⟩
  obtain ⟨s₂, hs₂⟩ : ∃ s₂ : 𝕜, s₂ = ((Lift.sgn γ ⟨n, m', k', j', σ'⟩ : ℝ) : 𝕜) := ⟨_, rfl⟩
  have hns₁ : ‖s₁‖ ≤ 1 / 1000 := by rw [hs₁, Lift.norm_sgn]; linarith
  have hns₂ : ‖s₂‖ ≤ 1 / 1000 := by rw [hs₂, Lift.norm_sgn]; linarith
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = if m = m' then 0 else r := ⟨_, rfl⟩
  have hε0 : 0 ≤ ε := by rw [hεdef]; split_ifs <;> linarith
  obtain ⟨E9, hE9⟩ : ∃ E9 : 𝕜, E9 = (P.rep n m').f (T (P.rep n m).x) +
      (κ₀ : 𝕜) * (P.rep n m').c * c - (p.f (T p.x) + (κ₀ : 𝕜) * p.c * c) := ⟨_, rfl⟩
  have hεb : ‖(P.rep n m').f (F.u n k)‖ ≤ η + 2 * ε ∧
      ‖(P.rep n m').f (F.e n m j)‖ ≤ η + 3 * ε ∧
      ‖F.v n k' (P.rep n m).x‖ ≤ η + 2 * ε ∧ ‖F.e' n m' j' (P.rep n m).x‖ ≤ η + 3 * ε ∧
      ‖E9‖ ≤ 6 * ε := by
    by_cases hm : m = m'
    · subst m'
      rw [ite_eq_left rfl] at hεdef
      subst ε
      refine ⟨by simpa using F.rep_f_u n m k hk, by simpa using (F.code_rep n m j hj).2,
        by simpa using F.v_rep_x n m k' hk', by simpa using (F.code_rep n m j' hj').1, ?_⟩
      rw [hE9]
      rcases hp with rfl | rfl <;> simp
    · rw [ite_eq_right hm] at hεdef
      subst ε
      obtain ⟨hx, hf, hc₀⟩ := P.rep_sub_base hact
      obtain ⟨hx', hf', hc₀'⟩ := P.rep_sub_base hact'
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · have h1 := F.base_f_u n k hkR n le_rfl
        have h2 := key ((P.rep n m').f - (P.base n).f) (F.u n k) hf'.le hu
        have h3 : (P.rep n m').f (F.u n k) =
            (P.base n).f (F.u n k) + ((P.rep n m').f - (P.base n).f) (F.u n k) := by
          rw [sub_apply]
          ring
        rw [h3]
        exact (norm_add_le _ _).trans (by linarith)
      · have h1 := (F.code_base n m j hj).2
        have h2 := key ((P.rep n m').f - (P.base n).f) (F.e n m j) hf'.le he
        have h3 : (P.rep n m').f (F.e n m j) =
            (P.base n).f (F.e n m j) + ((P.rep n m').f - (P.base n).f) (F.e n m j) := by
          rw [sub_apply]
          ring
        rw [h3]
        exact (norm_add_le _ _).trans (by linarith)
      · have h1 := F.v_base_x n k' hkR' n le_rfl
        have h2 := key (F.v n k') ((P.rep n m).x - (P.base n).x) hv' hx.le
        have h3 : F.v n k' (P.rep n m).x =
            F.v n k' (P.base n).x + F.v n k' ((P.rep n m).x - (P.base n).x) := by
          rw [map_sub]
          ring
        rw [h3]
        exact (norm_add_le _ _).trans (by linarith)
      · have h1 := (F.code_base n m' j' hj').1
        have h2 := key (F.e' n m' j') ((P.rep n m).x - (P.base n).x) he' hx.le
        have h3 : F.e' n m' j' (P.rep n m).x =
            F.e' n m' j' (P.base n).x + F.e' n m' j' ((P.rep n m).x - (P.base n).x) := by
          rw [map_sub]
          ring
        rw [h3]
        exact (norm_add_le _ _).trans (by linarith)
      · rw [hE9]
        rcases hp with rfl | rfl
        · have hff : N.dual ((P.rep n m').f - (P.rep n m).f) ≤ 2 * r := by
            have heq : (P.rep n m').f - (P.rep n m).f =
                ((P.rep n m').f - (P.base n).f) - ((P.rep n m).f - (P.base n).f) := by abel
            rw [heq]
            exact (map_sub_le_add _ _ _).trans (by linarith)
          have hcc : ‖(P.rep n m').c - (P.rep n m).c‖ ≤ 2 * r := by
            have heq : (P.rep n m').c - (P.rep n m).c =
                ((P.rep n m').c - (P.base n).c) - ((P.rep n m).c - (P.base n).c) := by abel
            rw [heq]
            exact (norm_sub_le _ _).trans (by linarith)
          have h1 := key _ (T (P.rep n m).x) hff ((hTy _).trans
            (by linarith [hqb.1] : 2 * N (P.rep n m).x ≤ 2 * 1))
          have heq : (P.rep n m').f (T (P.rep n m).x) + (κ₀ : 𝕜) * (P.rep n m').c * c -
              ((P.rep n m).f (T (P.rep n m).x) + (κ₀ : 𝕜) * (P.rep n m).c * c) =
              ((P.rep n m').f - (P.rep n m).f) (T (P.rep n m).x) +
                (κ₀ : 𝕜) * c * ((P.rep n m').c - (P.rep n m).c) := by
            rw [sub_apply]
            ring
          have h2 : ‖(κ₀ : 𝕜) * c * ((P.rep n m').c - (P.rep n m).c)‖ ≤ 1 * 1 * (2 * r) := by
            rw [norm_mul, norm_mul]
            exact mul_le_mul (mul_le_mul hκabs hc (norm_nonneg _) zero_le_one) hcc
              (norm_nonneg _) (by norm_num)
          rw [heq]
          refine (norm_add_le _ _).trans ?_
          linarith
        · have hxx : N ((P.rep n m).x - (P.rep n m').x) ≤ 2 * r := by
            have heq : (P.rep n m).x - (P.rep n m').x =
                ((P.rep n m).x - (P.base n).x) - ((P.rep n m').x - (P.base n).x) := by abel
            rw [heq]
            exact (map_sub_le_add _ _ _).trans (by linarith)
          have heq : (P.rep n m').f (T (P.rep n m).x) + (κ₀ : 𝕜) * (P.rep n m').c * c -
              ((P.rep n m').f (T (P.rep n m').x) + (κ₀ : 𝕜) * (P.rep n m').c * c) =
              (P.rep n m').f (T ((P.rep n m).x - (P.rep n m').x)) := by
            rw [map_sub, map_sub]
            ring
          rw [heq]
          have h1 := key _ _ hqb'.2.1 ((hTy _).trans
            (by linarith : 2 * N ((P.rep n m).x - (P.rep n m').x) ≤ 2 * (2 * r)))
          linarith
  obtain ⟨Ek, hEk⟩ : ∃ Ek : 𝕜, Ek =
      ((P.rep n m').f + P.β γ n m' • F.v n k' + (s₂ * (P.rep n m').c) • F.e' n m' j')
        (K (F.u n k)) +
      s₁ * ((P.rep n m').f + P.β γ n m' • F.v n k' + (s₂ * (P.rep n m').c) • F.e' n m' j')
        (K (F.e n m j)) +
      P.β γ n m' * ((F.v n k').comp K) (P.rep n m).x +
      s₂ * (P.rep n m').c * ((F.e' n m' j').comp K) (P.rep n m).x := ⟨_, rfl⟩
  have hg' : N.dual ((P.rep n m').f + P.β γ n m' • F.v n k' +
      (s₂ * (P.rep n m').c) • F.e' n m' j') ≤ 3 := by
    have h1 := F.dual_rep_add_β_le hact' hkR' γ
    have h2 := P.norm_β_sub_one_le_of_choice hC hact'
    have h3 : N.dual ((s₂ * (P.rep n m').c) • F.e' n m' j') ≤ 1 / 1000 * 2 * 3 := by
      rw [map_smul_eq_mul, norm_mul]
      exact mul_le_mul (mul_le_mul hns₂ hc' (norm_nonneg _) (by norm_num)) he' (N.dual.nonneg _)
        (by norm_num)
    have h4 := map_add_le_add N.dual ((P.rep n m').f + P.β γ n m' • F.v n k')
      ((s₂ * (P.rep n m').c) • F.e' n m' j')
    have h5 : r ≤ 1 / 1000 := by nlinarith
    linarith
  have hEkb : ‖Ek‖ ≤ 3 * N (K (F.u n k)) + 3 * N (K (F.e n m j)) +
      2 * N.dual ((F.v n k').comp K) + 2 * N.dual ((F.e' n m' j').comp K) := by
    have h1 := key _ (K (F.u n k)) hg' le_rfl
    have h2 : ‖s₁ * ((P.rep n m').f + P.β γ n m' • F.v n k' +
        (s₂ * (P.rep n m').c) • F.e' n m' j') (K (F.e n m j))‖ ≤ 1 * (3 * N (K (F.e n m j))) := by
      rw [norm_mul]
      exact mul_le_mul (by linarith) (key _ _ hg' le_rfl) (norm_nonneg _) zero_le_one
    have h3 : ‖P.β γ n m' * ((F.v n k').comp K) (P.rep n m).x‖ ≤
        2 * (N.dual ((F.v n k').comp K) * 1) := by
      rw [norm_mul]
      exact mul_le_mul hβ' (key _ _ le_rfl hqb.1) (norm_nonneg _) zero_le_two
    have h4 : ‖s₂ * (P.rep n m').c * ((F.e' n m' j').comp K) (P.rep n m).x‖ ≤
        1 * 2 * (N.dual ((F.e' n m' j').comp K) * 1) := by
      rw [norm_mul, norm_mul]
      exact mul_le_mul (mul_le_mul (by linarith) hc' (norm_nonneg _) zero_le_one)
        (key _ _ le_rfl hqb.1) (norm_nonneg _) (by norm_num)
    rw [hEk]
    refine (norm_add_le _ _).trans ((add_le_add norm_add₃_le le_rfl).trans ?_)
    linarith
  obtain ⟨Ep, hEp⟩ : ∃ Ep : 𝕜, Ep =
      ((P.rep n m').f + P.β γ n m' • F.v n k' + (s₂ * (P.rep n m').c) • F.e' n m' j')
        ((P.rep n m).x + F.u n k + s₁ • F.e n m j) -
      (P.rep n m').f (P.rep n m).x - (κ₀ : 𝕜) * (P.rep n m').c := ⟨_, rfl⟩
  have hκdec : (κ₀ : 𝕜) * (P.rep n m').c =
      (if k = k' then ((1 - γ : ℝ) : 𝕜) * (P.rep n m').c else 0) +
        (if m = m' ∧ j = j' then s₁ * s₂ * (P.rep n m').c else 0) := by
    have hss := Lift.sgn_mul_sgn hγ0 ⟨n, m, k, j, σ⟩ ⟨n, m', k', j', σ'⟩
    dsimp only at hss
    rw [hκ₀, hs₁, hs₂, ← RCLike.ofReal_mul, hss]
    simp only [Lift.coef]
    split_ifs <;> push_cast <;> ring
  have hEpdec : Ep = (P.rep n m').f (F.u n k) + s₁ * (P.rep n m').f (F.e n m j) +
      P.β γ n m' * F.v n k' (P.rep n m).x +
      (P.β γ n m' * F.v n k' (F.u n k) -
        (if k = k' then ((1 - γ : ℝ) : 𝕜) * (P.rep n m').c else 0)) +
      s₁ * (P.β γ n m' * F.v n k' (F.e n m j)) +
      s₂ * (P.rep n m').c * F.e' n m' j' (P.rep n m).x +
      s₂ * (P.rep n m').c * F.e' n m' j' (F.u n k) +
      (s₁ * s₂ * (P.rep n m').c * F.e' n m' j' (F.e n m j) -
        (if m = m' ∧ j = j' then s₁ * s₂ * (P.rep n m').c else 0)) := by
    rw [hEp, hκdec]
    simp only [add_apply, smul_apply, map_add, map_smul, smul_eq_mul]
    ring
  have hD2 : ‖s₁ * (P.rep n m').f (F.e n m j)‖ ≤ 1 * (η + 3 * ε) := by
    rw [norm_mul]
    exact mul_le_mul (by linarith) hεb.2.1 (norm_nonneg _) zero_le_one
  have hD3 : ‖P.β γ n m' * F.v n k' (P.rep n m).x‖ ≤ 2 * (η + 2 * ε) := by
    rw [norm_mul]
    exact mul_le_mul hβ' hεb.2.2.1 (norm_nonneg _) zero_le_two
  have hD4 : ‖P.β γ n m' * F.v n k' (F.u n k) -
      (if k = k' then ((1 - γ : ℝ) : 𝕜) * (P.rep n m').c else 0)‖ ≤ 2 * η := by
    by_cases hkk : k = k'
    · subst k'
      rw [ite_eq_left rfl, ← P.β_mul_base_c hρ γ hact', ← mul_sub, norm_mul]
      exact mul_le_mul hβ' (F.v_u_diag n k hkR) (norm_nonneg _) zero_le_two
    · rw [ite_eq_right hkk, sub_zero, norm_mul]
      exact mul_le_mul hβ' (F.v_u_ne n k hkR n k' hkR' (by simpa using hkk)) (norm_nonneg _)
        zero_le_two
  have hD5 : ‖s₁ * (P.β γ n m' * F.v n k' (F.e n m j))‖ ≤ 1 * (2 * η) := by
    rw [norm_mul, norm_mul]
    exact mul_le_mul (by linarith) (mul_le_mul hβ' (F.code_res n m j hj k' hkR').2
      (norm_nonneg _) zero_le_two) (by positivity) zero_le_one
  have hD6 : ‖s₂ * (P.rep n m').c * F.e' n m' j' (P.rep n m).x‖ ≤ 1 * 2 * (η + 3 * ε) := by
    rw [norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul (by linarith) hc' (norm_nonneg _) zero_le_one) hεb.2.2.2.1
      (norm_nonneg _) (by norm_num)
  have hD7 : ‖s₂ * (P.rep n m').c * F.e' n m' j' (F.u n k)‖ ≤ 1 * 2 * η := by
    rw [norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul (by linarith) hc' (norm_nonneg _) zero_le_one)
      (F.code_res n m' j' hj' k hkR).1 (norm_nonneg _) (by norm_num)
  have hD8 : ‖s₁ * s₂ * (P.rep n m').c * F.e' n m' j' (F.e n m j) -
      (if m = m' ∧ j = j' then s₁ * s₂ * (P.rep n m').c else 0)‖ ≤ 1 * 1 * 2 * η := by
    by_cases hmj : m = m' ∧ j = j'
    · rw [ite_eq_left hmj]
      obtain ⟨rfl, rfl⟩ := hmj
      rw [F.e'_e _ _ _ hj, mul_one, sub_self, norm_zero]
      positivity
    · rw [ite_eq_right hmj, sub_zero, norm_mul, norm_mul, norm_mul]
      have hne : (n, m, j) ≠ (n, m', j') := by
        intro h
        simp only [Prod.mk.injEq] at h
        exact hmj ⟨h.2.1, h.2.2⟩
      exact mul_le_mul (mul_le_mul (mul_le_mul (by linarith) (by linarith) (norm_nonneg _)
        zero_le_one) hc' (norm_nonneg _) (by norm_num)) (F.e'_e_ne n m j hj n m' j' hj' hne)
        (norm_nonneg _) (by norm_num)
  have hEpb : ‖Ep‖ ≤ 14 * η + 15 * ε := by
    rw [hEpdec]
    refine (norm_add₈_le _ _ _ _ _ _ _ _).trans ?_
    linarith [hεb.1]
  have hA0 : 0 ≤ Param.A N δ (P.rep n m) := by
    linarith [(Param.A_mem hδ.le hqb.1 hqb.2.1).1]
  have hA0' : 0 ≤ Param.A N δ (P.rep n m') := by
    linarith [(Param.A_mem hδ.le hqb'.1 hqb'.2.1).1]
  calc _ = ‖((Param.A N δ (P.rep n m) * Param.A N δ (P.rep n m') : ℝ) : 𝕜) *
        (c * Ep + Ek + E9)‖ := by
        congr 1
        rw [hEp, hEk, hE9, Param.W_apply, hzT, hs₁, hs₂]
        simp only [Families.G, Families.Y, hTdef, add_apply, smul_apply,
          ContinuousLinearMap.id_apply, map_add, map_smul, smul_eq_mul,
          ContinuousLinearMap.comp_apply]
        push_cast
        ring
    _ ≤ _ := by
        rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (mul_nonneg hA0 hA0')]
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hA0 hA0')
        have h1 : ‖c * Ep‖ ≤ 14 * η + 15 * ε := by
          rw [norm_mul]
          exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans hEpb
        have h2 : 14 * η ≤ 14 * η / ρ := by
          rw [le_div_iff₀ hρ]
          exact mul_le_of_le_one_right (by positivity) hρ1
        have h3 : 21 * ε ≤ if m = m' then 0 else 21 * r / ρ := by
          rw [hεdef]
          split_ifs
          · simp
          · rw [le_div_iff₀ hρ]
            exact mul_le_of_le_one_right (by positivity) hρ1
        have hKs : 0 ≤ N (K (F.u n k)) + N (K (F.e n m j)) +
            N.dual ((F.v n k').comp K) + N.dual ((F.e' n m' j').comp K) :=
          add_nonneg (add_nonneg (add_nonneg (N.nonneg _) (N.nonneg _)) (N.dual.nonneg _))
            (N.dual.nonneg _)
        have h4 : 3 ≤ 10 / ρ := by
          rw [le_div_iff₀ hρ]
          linarith
        have h5 := mul_le_mul_of_nonneg_right h4 hKs
        have h6 := N.nonneg (K (F.u n k))
        have h7 := N.nonneg (K (F.e n m j))
        have h8 := N.dual.nonneg ((F.v n k').comp K)
        have h9 := N.dual.nonneg ((F.e' n m' j').comp K)
        refine norm_add₃_le.trans ?_
        linarith [hεb.2.2.2.2]
end Families
end NormAttainment
end
section
noncomputable section
open Filter Topology
namespace NormAttainment
variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  {H : Type*} [NormedAddCommGroup H] [NormedSpace 𝕜 H]
def SepCond (J : X →L[𝕜] H) (b a₀ : ℝ) (c : 𝕜) (K : X →L[𝕜] X) : Prop :=
  ∀ t : 𝕜, ‖t‖ = 1 → ∀ y : X, ‖y‖ ≤ 4 → b ≤ ‖K y‖ →
    a₀ ≤ ‖J ((c • ContinuousLinearMap.id 𝕜 X + K) y - t • y)‖
def LocalTest₁ (N : EquivNorm 𝕜 X) (b θ s : ℝ) : Prop :=
  ∀ (c : 𝕜) (K : X →L[𝕜] X), IsCompactOperator K → ‖c‖ ≤ 1 →
    N.opNorm (c • ContinuousLinearMap.id 𝕜 X + K) ≤ 1 + s →
    ∀ (y : ℕ → X) (g : ℕ → StrongDual 𝕜 X) (y₀ : X) (g₀ : StrongDual 𝕜 X),
      (∀ i, N (y i) ≤ 1) → (∀ i, N.dual (g i) ≤ 1) → WeakTendsto 𝕜 y y₀ →
      WeakStarTendsto g g₀ → N.dual g₀ ≤ 1 - b / 2 →
      (∀ i, 1 - s ≤ ‖g i ((c • ContinuousLinearMap.id 𝕜 X + K) (y i))‖) → N y₀ ≤ 1 - 4 * θ
def LocalTest₂ (N : EquivNorm 𝕜 X) (J : X →L[𝕜] H) (z : StrongDual 𝕜 (X →L[𝕜] X))
    (b a₀ θ s ρ : ℝ) : Prop :=
  ∀ (c : 𝕜) (K : X →L[𝕜] X), IsCompactOperator K → ‖c‖ ≤ 1 - 4 * b → SepCond J b a₀ c K →
    N.opNorm (c • ContinuousLinearMap.id 𝕜 X + K) ≤ 1 + s →
    ∀ p : Param 𝕜 X, p.IsParam N → N p.x ≤ 1 - θ →
      1 - s ≤ ‖p.W z (c • ContinuousLinearMap.id 𝕜 X + K)‖ → p.IsGood N ρ
theorem LocalTest₁.mono {N : EquivNorm 𝕜 X} {b θ s s' : ℝ} (h : LocalTest₁ N b θ s)
    (hs : s' ≤ s) : LocalTest₁ N b θ s' :=
  fun c K hK hc hT y g y₀ g₀ hy hg hyy hgg hg₀ hl =>
    h c K hK hc (hT.trans (by linarith)) y g y₀ g₀ hy hg hyy hgg hg₀
      fun i => le_trans (by linarith) (hl i)
theorem exists_localTest₁ (N : EquivNorm 𝕜 X) (hN₁ : IsUKK N (WeakTendsto 𝕜)) {b : ℝ}
    (hb : 0 < b) : ∃ θ > 0, θ ≤ 1 / 4 ∧ ∀ s, 0 ≤ s → s ≤ b / 12 → LocalTest₁ N b θ s := by
  obtain ⟨ρ, hρ, hU⟩ := hN₁ (b / 4) (by positivity)
  refine ⟨min ρ 1 / 4, by positivity, by have := min_le_right ρ 1; linarith, ?_⟩
  intro s hs0 hsb c K _ _ hT y g y₀ g₀ hy hg hyy hgg hg₀ hl
  set T := c • ContinuousLinearMap.id 𝕜 X + K with hTdef
  have hy₀ : N y₀ ≤ 1 := N.le_of_weakTendsto hyy (Eventually.of_forall hy)
  have hgT : ‖g₀ (T y₀)‖ ≤ (1 - b / 2) * (1 + s) :=
    calc ‖g₀ (T y₀)‖ ≤ N.dual g₀ * N (T y₀) := N.norm_apply_le_dual_mul _ _
      _ ≤ (1 - b / 2) * ((1 + s) * 1) :=
          mul_le_mul hg₀ ((N.le_opNorm _ _).trans (mul_le_mul hT hy₀ (N.nonneg _)
            (by linarith))) (N.nonneg _) ((N.dual.nonneg _).trans hg₀)
      _ = _ := by ring
  have hev : ∀ᶠ i in atTop, ‖g i (T y₀)‖ < ‖g₀ (T y₀)‖ + b / 24 :=
    (hgg (T y₀)).norm.eventually (gt_mem_nhds (by linarith))
  have hsep : ∀ᶠ i in atTop, b / 4 ≤ N (y i - y₀) := hev.mono fun i hi => by
    have h1 : ‖g i (T (y i))‖ ≤ ‖g i (T y₀)‖ + (1 + s) * N (y i - y₀) := by
      have : g i (T (y i)) = g i (T y₀) + g i (T (y i - y₀)) := by
        rw [map_sub, map_sub]
        ring
      rw [this]
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      calc ‖g i (T (y i - y₀))‖ ≤ N.dual (g i) * N (T (y i - y₀)) :=
            N.norm_apply_le_dual_mul _ _
        _ ≤ 1 * ((1 + s) * N (y i - y₀)) :=
            mul_le_mul (hg i) ((N.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right hT (N.nonneg _))) (N.nonneg _) zero_le_one
        _ = _ := one_mul _
    have h2 := hl i
    by_contra hcon
    push Not at hcon
    nlinarith [mul_lt_mul_of_pos_left hcon (show 0 < 1 + s by linarith), mul_nonneg hb.le hs0]
  obtain ⟨i₀, hi₀⟩ := eventually_atTop.1 hsep
  have h := hU (fun i => y (i + i₀)) y₀ (hyy.shift i₀) (fun i => hy _)
    (fun i => hi₀ _ (Nat.le_add_left _ _))
  have : min ρ 1 ≤ ρ := min_le_left _ _
  linarith
theorem localTest₂_c {N : EquivNorm 𝕜 X} {z : StrongDual 𝕜 (X →L[𝕜] X)}
    (hz1 : z (ContinuousLinearMap.id 𝕜 X) = 1)
    (hzK : ∀ K : X →L[𝕜] X, IsCompactOperator K → z K = 0) {θ s : ℝ} (hs₀ : 0 ≤ s)
    (hs : s ≤ θ / 4) {c : 𝕜} {K : X →L[𝕜] X} (hK : IsCompactOperator K) (hc : ‖c‖ ≤ 1)
    (hT : N.opNorm (c • ContinuousLinearMap.id 𝕜 X + K) ≤ 1 + s) {p : Param 𝕜 X}
    (hp : p.IsParam N) (hpx : N p.x ≤ 1 - θ)
    (hW : 1 - s ≤ ‖p.W z (c • ContinuousLinearMap.id 𝕜 X + K)‖) : θ / 2 ≤ ‖p.c‖ := by
  obtain ⟨-, hpf1, -⟩ := hp.bounds
  have hθ : 0 ≤ 1 - θ := (N.nonneg _).trans hpx
  have hzT : z (c • ContinuousLinearMap.id 𝕜 X + K) = c := by
    rw [map_add, map_smul, hz1, hzK K hK, smul_eq_mul, mul_one, add_zero]
  have h1 : ‖p.f ((c • ContinuousLinearMap.id 𝕜 X + K) p.x)‖ ≤ (1 + s) * (1 - θ) :=
    calc _ ≤ N.dual p.f * N ((c • ContinuousLinearMap.id 𝕜 X + K) p.x) :=
          N.norm_apply_le_dual_mul _ _
      _ ≤ 1 * ((1 + s) * (1 - θ)) :=
          mul_le_mul hpf1 ((N.le_opNorm _ _).trans (mul_le_mul hT hpx (N.nonneg _)
            (by linarith))) (N.nonneg _) zero_le_one
      _ = _ := one_mul _
  have h2 : ‖p.c * c‖ ≤ ‖p.c‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) hc
  have h3 : ‖p.W z (c • ContinuousLinearMap.id 𝕜 X + K)‖ ≤ (1 + s) * (1 - θ) + ‖p.c‖ := by
    rw [Param.W_apply, hzT]
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  nlinarith [mul_nonneg hs₀ (show 0 ≤ θ by linarith)]
theorem localTest₂_f {N : EquivNorm 𝕜 X} (hN₂ : IsUKK N.dual WeakStarTendsto) {θ : ℝ}
    (hθ : 0 < θ) :
    ∃ ρ₂ > 0, ∀ p : Param 𝕜 X, p.IsParam N → θ / 2 ≤ ‖p.c‖ → N.dual p.f ≤ 1 - ρ₂ := by
  obtain ⟨ρ₂, hρ₂, hU⟩ := hN₂ (θ / 4) (by positivity)
  refine ⟨ρ₂, hρ₂, fun p hp hc => ?_⟩
  obtain ⟨y, g, hy, hg, hyx, hgf, ha⟩ := hp
  have hlim : Tendsto (fun i => (g i - p.f) (y i)) atTop (𝓝 p.c) := by
    have := ha.sub (hyx p.f)
    simpa [Param.c, sub_apply] using this
  have hev : ∀ᶠ i in atTop, θ / 4 ≤ N.dual (g i - p.f) := by
    have h1 := hlim.norm.eventually (lt_mem_nhds (show θ / 4 < ‖p.c‖ by linarith))
    refine h1.mono fun i hi => ?_
    have h2 := N.norm_apply_le_dual_mul (g i - p.f) (y i)
    have h3 : N.dual (g i - p.f) * N (y i) ≤ N.dual (g i - p.f) :=
      mul_le_of_le_one_right (N.dual.nonneg _) (hy i)
    linarith
  obtain ⟨i₀, hi₀⟩ := eventually_atTop.1 hev
  exact hU (fun i => g (i + i₀)) p.f (hgf.shift i₀) (fun i => hg _)
    (fun i => hi₀ _ (Nat.le_add_left _ _))
theorem exists_norm_one_norm_mul_add_eq (α β : 𝕜) :
    ∃ t : 𝕜, ‖t‖ = 1 ∧ ‖t * α + β‖ = ‖α‖ + ‖β‖ := by
  rcases eq_or_ne α 0 with rfl | hα
  · exact ⟨1, norm_one, by simp⟩
  rcases eq_or_ne β 0 with rfl | hβ
  · exact ⟨1, norm_one, by simp⟩
  have ha : 0 < ‖α‖ := norm_pos_iff.2 hα
  have hb : 0 < ‖β‖ := norm_pos_iff.2 hβ
  have ha' : ((‖α‖ : ℝ) : 𝕜) ≠ 0 := by exact_mod_cast ha.ne'
  have hb' : ((‖β‖ : ℝ) : 𝕜) ≠ 0 := by exact_mod_cast hb.ne'
  refine ⟨β * (‖α‖ : 𝕜) / (α * (‖β‖ : 𝕜)), ?_, ?_⟩
  · rw [norm_div, norm_mul, norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal, abs_norm,
      abs_norm, mul_comm ‖β‖, div_self (by positivity)]
  · have h : β * (‖α‖ : 𝕜) / (α * (‖β‖ : 𝕜)) * α + β = ((1 + ‖α‖ / ‖β‖ : ℝ) : 𝕜) * β := by
      push_cast
      field_simp
      ring
    rw [h, norm_mul, RCLike.norm_ofReal, abs_of_pos (by positivity)]
    field_simp
    ring
theorem localTest₂_a {N : EquivNorm 𝕜 X} {J : X →L[𝕜] H} (hN₃ : N.IsRotund J)
    (hN₀ : dist N (EquivNorm.ref 𝕜 X) < Real.log 2) {z : StrongDual 𝕜 (X →L[𝕜] X)}
    (hz1 : z (ContinuousLinearMap.id 𝕜 X) = 1)
    (hzK : ∀ K : X →L[𝕜] X, IsCompactOperator K → z K = 0) {b a₀ : ℝ} (hb : 0 < b)
    (ha₀ : 0 < a₀) :
    ∃ ρ₃ > 0, ∀ s, 0 ≤ s → s ≤ b → s ≤ ρ₃ / 8 → s ≤ 1 →
      ∀ (c : 𝕜) (K : X →L[𝕜] X), IsCompactOperator K → ‖c‖ ≤ 1 - 4 * b →
        SepCond J b a₀ c K → N.opNorm (c • ContinuousLinearMap.id 𝕜 X + K) ≤ 1 + s →
        ∀ p : Param 𝕜 X, p.IsParam N →
          1 - s ≤ ‖p.W z (c • ContinuousLinearMap.id 𝕜 X + K)‖ → ‖p.a‖ ≤ 1 - ρ₃ / 2 := by
  obtain ⟨ρ₃, hρ₃, hR⟩ := hN₃ (a₀ / 2) (by positivity)
  refine ⟨ρ₃, hρ₃, fun s hs0 hsb hsρ hs1 c K hK hc hsep hT p hp hW => ?_⟩
  obtain ⟨y, g, hy, hg, hyx, hgf, ha⟩ := hp
  set T := c • ContinuousLinearMap.id 𝕜 X + K with hTdef
  have hlimT : Tendsto (fun i => g i (T (y i))) atTop (𝓝 (p.W z T)) := by
    rw [hTdef, Param.W_apply_smul_add hz1 (hzK K hK)]
    refine ((ha.const_mul c).add (Param.tendsto_apply_compact hg hgf hK hyx)).congr fun i => ?_
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, map_add, map_smul,
      smul_eq_mul]
  have href := fun x => EquivNorm.le_two_mul_of_dist_ref_lt_log_two hN₀ x
  have key : ∀ ε, 0 < ε → ε ≤ b / 2 → ‖p.a‖ ≤ 1 - ρ₃ + 3 * s + 2 * ε := by
    intro ε hε hεb
    have h1 := ha.norm.eventually (lt_mem_nhds (show ‖p.a‖ - ε < ‖p.a‖ by linarith))
    have h2 := hlimT.norm.eventually (lt_mem_nhds (show 1 - s - ε < ‖p.W z T‖ by linarith))
    obtain ⟨i, hi1, hi2⟩ := (h1.and h2).exists
    obtain ⟨t, ht1, ht⟩ := exists_norm_one_norm_mul_add_eq (g i (y i)) (g i (T (y i)))
    have hs' : 0 < 1 + s := by linarith
    have hTy : N (T (y i)) ≤ 1 + s := (N.le_opNorm _ _).trans
      ((mul_le_mul hT (hy i) (N.nonneg _) hs'.le).trans (le_of_eq (mul_one _)))
    have hβ : ‖g i (T (y i))‖ ≤ N (T (y i)) :=
      (N.norm_apply_le_dual_mul _ _).trans (mul_le_of_le_one_left (N.nonneg _) (hg i))
    have hy4 : ‖y i‖ ≤ 4 := by linarith [(href (y i)).2, hy i]
    have hKy : b ≤ ‖K (y i)‖ := by
      have hsplit : T (y i) = K (y i) + c • y i := by
        simp only [hTdef, add_apply, smul_apply, ContinuousLinearMap.id_apply]
        exact add_comm _ _
      have h3 : N (T (y i)) ≤ N (K (y i)) + ‖c‖ * N (y i) := by
        rw [hsplit, ← map_smul_eq_mul N c (y i)]
        exact map_add_le_add N _ _
      have h4 : ‖c‖ * N (y i) ≤ 1 - 4 * b :=
        (mul_le_of_le_one_right (norm_nonneg _) (hy i)).trans hc
      linarith [(href (K (y i))).1]
    have hJ := hsep t ht1 (y i) hy4 hKy
    set r : ℝ := (1 + s)⁻¹ with hrdef
    have hr0 : 0 < r := inv_pos.2 hs'
    have hr2 : 1 / 2 ≤ r := by
      rw [hrdef, one_div]
      exact inv_anti₀ hs' (by linarith)
    have hv : N ((r : 𝕜) • T (y i)) ≤ 1 := by
      rw [N.apply_ofReal_smul hr0.le, hrdef, inv_mul_le_iff₀ hs', mul_one]
      exact hTy
    have hw : N ((r : 𝕜) • (t • y i)) ≤ 1 := by
      rw [N.apply_ofReal_smul hr0.le, map_smul_eq_mul, ht1, one_mul, hrdef, inv_mul_le_iff₀ hs',
        mul_one]
      linarith [hy i]
    have hvw : a₀ / 2 ≤ ‖J ((r : 𝕜) • T (y i) - (r : 𝕜) • (t • y i))‖ := by
      rw [← smul_sub, map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos hr0]
      nlinarith [mul_le_mul_of_nonneg_left hJ hr0.le, mul_le_mul_of_nonneg_right hr2 ha₀.le]
    have hrot := hR _ _ hv hw hvw
    have hlow : r * (‖g i (y i)‖ + ‖g i (T (y i))‖) ≤
        N ((r : 𝕜) • T (y i) + (r : 𝕜) • (t • y i)) := by
      have hg' : g i ((r : 𝕜) • T (y i) + (r : 𝕜) • (t • y i)) =
          (r : 𝕜) * (t * g i (y i) + g i (T (y i))) := by
        simp only [map_add, map_smul, smul_eq_mul]
        ring
      calc r * (‖g i (y i)‖ + ‖g i (T (y i))‖) =
            ‖g i ((r : 𝕜) • T (y i) + (r : 𝕜) • (t • y i))‖ := by
            rw [hg', norm_mul, RCLike.norm_ofReal, abs_of_pos hr0, ht]
        _ ≤ N.dual (g i) * N ((r : 𝕜) • T (y i) + (r : 𝕜) • (t • y i)) :=
            N.norm_apply_le_dual_mul _ _
        _ ≤ 1 * N ((r : 𝕜) • T (y i) + (r : 𝕜) • (t • y i)) :=
            mul_le_mul_of_nonneg_right (hg i) (N.nonneg _)
        _ = _ := one_mul _
    have hfin : ‖g i (y i)‖ + ‖g i (T (y i))‖ ≤ (1 + s) * (2 - ρ₃) := by
      have := hlow.trans hrot
      rwa [hrdef, inv_mul_le_iff₀ hs'] at this
    nlinarith [mul_nonneg hs0 hρ₃.le]
  have hmain : ‖p.a‖ ≤ 1 - ρ₃ + 3 * s := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h := key (min (ε / 2) (b / 2)) (lt_min (by linarith) (by linarith)) (min_le_right _ _)
    have : min (ε / 2) (b / 2) ≤ ε / 2 := min_le_left _ _
    linarith
  linarith
theorem exists_localTest₂ {N : EquivNorm 𝕜 X} {J : X →L[𝕜] H}
    (hN₂ : IsUKK N.dual WeakStarTendsto) (hN₃ : N.IsRotund J)
    (hN₀ : dist N (EquivNorm.ref 𝕜 X) < Real.log 2) {z : StrongDual 𝕜 (X →L[𝕜] X)}
    (hz1 : z (ContinuousLinearMap.id 𝕜 X) = 1)
    (hzK : ∀ K : X →L[𝕜] X, IsCompactOperator K → z K = 0) {b a₀ θ : ℝ} (hb : 0 < b)
    (ha₀ : 0 < a₀) (hθ : 0 < θ) :
    ∃ s > 0, s ≤ b / 12 ∧ s ≤ θ / 4 ∧ ∃ ρ > 0, ρ ≤ θ / 2 ∧ LocalTest₂ N J z b a₀ θ s ρ := by
  obtain ⟨ρ₂, hρ₂, hf⟩ := localTest₂_f (N := N) hN₂ hθ
  obtain ⟨ρ₃, hρ₃, ha⟩ := localTest₂_a hN₃ hN₀ hz1 hzK hb ha₀
  set s := min (min (b / 12) (θ / 4)) (min (ρ₃ / 8) 1) with hsdef
  have hs₁ : s ≤ b / 12 := (min_le_left _ _).trans (min_le_left _ _)
  have hs₂ : s ≤ θ / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hs₃ : s ≤ ρ₃ / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hs₄ : s ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have hs₀ : 0 < s := lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity)
    one_pos)
  set ρ := min (min (θ / 2) ρ₂) (ρ₃ / 2) with hρdef
  have hρ₁ : ρ ≤ θ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hρ₂' : ρ ≤ ρ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hρ₃' : ρ ≤ ρ₃ / 2 := min_le_right _ _
  have hρ₀ : 0 < ρ := lt_min (lt_min (by positivity) hρ₂) (by positivity)
  refine ⟨s, hs₀, hs₁, hs₂, ρ, hρ₀, hρ₁, fun c K hK hc hsep hT p hp hpx hW => ?_⟩
  have hc1 : ‖c‖ ≤ 1 := hc.trans (by linarith)
  have hcp : θ / 2 ≤ ‖p.c‖ := localTest₂_c hz1 hzK hs₀.le hs₂ hK hc1 hT hp hpx hW
  have hfp := hf p hp hcp
  have hap := ha s hs₀.le (by linarith) hs₃ hs₄ c K hK hc hsep hT p hp hW
  refine ⟨hp, by linarith, by linarith, by linarith, by linarith⟩
end NormAttainment
end
section
noncomputable section
open Filter Topology
namespace NormAttainment
variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
def Drop (N : EquivNorm 𝕜 X) (r κ : ℝ) : Prop :=
  ∀ (p : ℕ → Param 𝕜 X) (q : Param 𝕜 X), (∀ i, N (p i).x ≤ 1) → (∀ i, N.dual (p i).f ≤ 1) →
    Param.Conv p q → (∀ i, r / 4 ≤ Param.D N (p i) q) →
    ∀ ε > 0, ∀ᶠ i in atTop, Param.H N (p i) ≤ Param.H N q - κ + ε
theorem Drop.mono {N : EquivNorm 𝕜 X} {r κ κ' : ℝ} (h : Drop N r κ) (hκ : κ' ≤ κ) :
    Drop N r κ' := fun p q hx hf hpq hD ε hε =>
  (h p q hx hf hpq hD ε hε).mono fun _ hi => by linarith
theorem le_sub_of_ukk_drop {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (ν : EquivNorm 𝕜 E) {conv : (ℕ → E) → E → Prop}
    (hsmul : ∀ {u : ℕ → E} {x : E} (c : 𝕜), conv u x → conv (fun n => c • u n) (c • x))
    (hshift : ∀ {u : ℕ → E} {x : E} (k : ℕ), conv u x → conv (fun n => u (n + k)) x)
    (hlsc : ∀ {u : ℕ → E} {x : E} {C : ℝ}, conv u x → (∀ᶠ n in atTop, ν (u n) ≤ C) → ν x ≤ C)
    {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ)
    (hU : ∀ (u : ℕ → E) (u₀ : E), conv u u₀ → (∀ n, ν (u n) ≤ 1) →
      (∀ n, σ / 2 ≤ ν (u n - u₀)) → ν u₀ ≤ 1 - ρ)
    {u : ℕ → E} {u₀ : E} {L : ℝ} (hu : conv u u₀)
    (hL : Tendsto (fun n => ν (u n)) atTop (𝓝 L)) (hL1 : L ≤ 1)
    (hsep : ∀ n, σ ≤ ν (u n - u₀)) : ν u₀ ≤ L - σ / 2 * ρ := by
  have hle : ν u₀ ≤ L := by
    refine le_of_forall_pos_le_add fun η hη => hlsc hu ?_
    exact (hL.eventually (gt_mem_nhds (by linarith : L < L + η))).mono fun n hn => hn.le
  have hLσ : σ / 2 ≤ L := by
    have h1 : ∀ n, σ ≤ ν (u n) + ν u₀ := fun n => (hsep n).trans (map_sub_le_add ν _ _)
    have h2 : σ ≤ L + ν u₀ := ge_of_tendsto (hL.add_const (ν u₀)) (Eventually.of_forall h1)
    linarith
  have key : ∀ η, 0 < η → η ≤ 1 → ν u₀ ≤ (L + η) * (1 - ρ) := by
    intro η hη hη1
    have hLη : 0 < L + η := by linarith
    obtain ⟨k, hk⟩ := eventually_atTop.1 (hL.eventually (gt_mem_nhds (by linarith : L < L + η)))
    set c : ℝ := (L + η)⁻¹ with hcdef
    have hc0 : 0 < c := inv_pos.2 hLη
    have h := hU (fun n => (c : 𝕜) • u (n + k)) ((c : 𝕜) • u₀) (hsmul _ (hshift k hu))
      (fun n => by
        rw [ν.apply_ofReal_smul hc0.le, hcdef, inv_mul_le_iff₀ hLη, mul_one]
        exact (hk (n + k) (Nat.le_add_left _ _)).le)
      (fun n => by
        rw [← smul_sub, ν.apply_ofReal_smul hc0.le, hcdef, le_inv_mul_iff₀ hLη]
        nlinarith [hsep (n + k), mul_le_mul_of_nonneg_right (show L + η ≤ 2 by linarith) hσ.le])
    rwa [ν.apply_ofReal_smul hc0.le, hcdef, inv_mul_le_iff₀ hLη] at h
  have hlim : ν u₀ ≤ L * (1 - ρ) := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h := key (min ε 1) (lt_min hε one_pos) (min_le_right _ _)
    have h1 : min ε 1 ≤ ε := min_le_left _ _
    nlinarith [mul_nonneg (le_of_lt (lt_min hε one_pos)) hρ.le]
  nlinarith [mul_nonneg (sub_nonneg.2 hLσ) hρ.le]
theorem exists_drop (N : EquivNorm 𝕜 X) (hN₁ : IsUKK N (WeakTendsto 𝕜))
    (hN₂ : IsUKK N.dual WeakStarTendsto) {r : ℝ} (hr : 0 < r) : ∃ κ > 0, Drop N r κ := by
  obtain ⟨ρ₁, hρ₁, hU₁⟩ := hN₁ (r / 12 / 2) (by positivity)
  obtain ⟨ρ₂, hρ₂, hU₂⟩ := hN₂ (r / 12 / 2) (by positivity)
  have hmin₁ : min ρ₁ ρ₂ ≤ ρ₁ := min_le_left _ _
  have hmin₂ : min ρ₁ ρ₂ ≤ ρ₂ := min_le_right _ _
  refine ⟨r / 480 * min ρ₁ ρ₂, by positivity, ?_⟩
  intro p q hx hf hpq hD ε hε
  by_contra hcon
  rw [Filter.not_eventually] at hcon
  obtain ⟨φ, hφ, hφP⟩ := extraction_of_frequently_atTop hcon
  obtain ⟨hqx, hqf, hqa⟩ := hpq
  have hev : ∀ᶠ i in atTop, r / 12 ≤ N ((p (φ i)).x - q.x) ∨
      r / 12 ≤ N.dual ((p (φ i)).f - q.f) := by
    have h1 := (tendsto_iff_norm_sub_tendsto_zero.1 (hqa.comp hφ.tendsto_atTop)).eventually
      (gt_mem_nhds (show (0 : ℝ) < r / 12 by positivity))
    refine h1.mono fun i hi => ?_
    by_contra hcon'
    push Not at hcon'
    have h2 := hD (φ i)
    simp only [Param.D] at h2
    simp only [Function.comp] at hi
    linarith [hcon'.1, hcon'.2]
  have hH : ∀ i, N (p (φ i)).x + N.dual (p (φ i)).f <
      N q.x + N.dual q.f + 20 * (r / 480 * min ρ₁ ρ₂) - 20 * ε := fun i => by
    have h := hφP i
    simp only [Param.H, not_le] at h
    linarith
  rcases frequently_or_distrib.1 hev.frequently with hA | hB
  ·
    obtain ⟨ψ, hψ, hψP⟩ := extraction_of_frequently_atTop hA
    have hmem : ∀ i, N (p (φ (ψ i))).x ∈ Set.Icc (0 : ℝ) 1 := fun i =>
      ⟨N.nonneg _, hx _⟩
    obtain ⟨L, -, χ, hχ, hL⟩ := tendsto_subseq_of_bounded (Metric.isBounded_Icc 0 1) hmem
    have hL1 : L ≤ 1 := le_of_tendsto' hL fun i => hx _
    have hux : WeakTendsto 𝕜 (fun i => (p (φ (ψ (χ i)))).x) q.x :=
      ((hqx.comp_strictMono hφ).comp_strictMono hψ).comp_strictMono hχ
    have hdrop := le_sub_of_ukk_drop N (conv := WeakTendsto 𝕜) (fun c h => h.const_smul c)
      (fun k h => h.shift k) (fun h hC => N.le_of_weakTendsto h hC) (by positivity) hρ₁ hU₁
      hux hL hL1 (fun i => hψP (χ i))
    have hfx : WeakStarTendsto (fun i => (p (φ (ψ (χ i)))).f) q.f :=
      ((hqf.comp_strictMono hφ).comp_strictMono hψ).comp_strictMono hχ
    have hev2 : ∀ᶠ i in atTop, N.dual (p (φ (ψ (χ i)))).f ≤
        N q.x + N.dual q.f + 20 * (r / 480 * min ρ₁ ρ₂) - 10 * ε - L := by
      refine (hL.eventually (lt_mem_nhds (show L - 10 * ε < L by linarith))).mono fun i hi => ?_
      have := hH (ψ (χ i))
      simp only [Function.comp] at hi
      linarith
    have := N.dual_le_of_weakStarTendsto hfx hev2
    nlinarith
  ·
    obtain ⟨ψ, hψ, hψP⟩ := extraction_of_frequently_atTop hB
    have hmem : ∀ i, N.dual (p (φ (ψ i))).f ∈ Set.Icc (0 : ℝ) 1 := fun i =>
      ⟨N.dual.nonneg _, hf _⟩
    obtain ⟨L, -, χ, hχ, hL⟩ := tendsto_subseq_of_bounded (Metric.isBounded_Icc 0 1) hmem
    have hL1 : L ≤ 1 := le_of_tendsto' hL fun i => hf _
    have huf : WeakStarTendsto (fun i => (p (φ (ψ (χ i)))).f) q.f :=
      ((hqf.comp_strictMono hφ).comp_strictMono hψ).comp_strictMono hχ
    have hdrop := le_sub_of_ukk_drop N.dual (conv := WeakStarTendsto)
      (fun c h => h.const_smul c) (fun k h => h.shift k)
      (fun h hC => N.dual_le_of_weakStarTendsto h hC) (by positivity) hρ₂ hU₂ huf hL hL1
      (fun i => hψP (χ i))
    have hxx : WeakTendsto 𝕜 (fun i => (p (φ (ψ (χ i)))).x) q.x :=
      ((hqx.comp_strictMono hφ).comp_strictMono hψ).comp_strictMono hχ
    have hev2 : ∀ᶠ i in atTop, N (p (φ (ψ (χ i)))).x ≤
        N q.x + N.dual q.f + 20 * (r / 480 * min ρ₁ ρ₂) - 10 * ε - L := by
      refine (hL.eventually (lt_mem_nhds (show L - 10 * ε < L by linarith))).mono fun i hi => ?_
      have := hH (ψ (χ i))
      simp only [Function.comp] at hi
      linarith
    have := N.le_of_weakTendsto hxx hev2
    nlinarith
end NormAttainment
end
section
noncomputable section
namespace NormAttainment
namespace Exclusion
variable {θ s ρ δ γ r κ d η ξ : ℝ}
theorem exp_neg_ge (ξ : ℝ) : 1 - 2 * ξ ≤ Real.exp (-(2 * ξ)) := by
  linarith [Real.add_one_le_exp (-(2 * ξ))]
section Basic
variable (hC : Choice θ s ρ δ γ r κ d η ξ)
include hC
theorem ρ_le_eighth : ρ ≤ 1 / 8 := by linarith [hC.ρ_le, hC.θ_le]
theorem s_le_sixteenth : s ≤ 1 / 16 := by linarith [hC.s_le, hC.θ_le]
theorem δ_le_ρ : δ ≤ ρ / 1000 := by
  have h1 : θ * s ≤ 1 := by nlinarith [hC.θ_pos, hC.s_pos, hC.θ_le, hC.s_le]
  have h2 : ρ * θ * s ≤ ρ := by nlinarith [hC.ρ_pos]
  linarith [hC.δ_le]
theorem δ_le_s : δ ≤ s / 1000 := by
  have hρ := ρ_le_eighth hC
  have h1 : ρ * θ ≤ 1 := by nlinarith [hC.θ_pos, hC.ρ_pos, hC.θ_le]
  have h2 : ρ * θ * s ≤ s := by nlinarith [hC.s_pos]
  linarith [hC.δ_le]
theorem δ_le_θ : δ ≤ θ / 1000 := by
  have hρ := ρ_le_eighth hC
  have hs := s_le_sixteenth hC
  have h1 : ρ * s ≤ 1 := by nlinarith [hC.s_pos, hC.ρ_pos]
  have h2 : ρ * θ * s ≤ θ := by nlinarith [hC.θ_pos]
  linarith [hC.δ_le]
theorem δ_le : δ ≤ 1 / 1000 := by
  have := δ_le_ρ hC
  have := ρ_le_eighth hC
  linarith
theorem sqrt_γ_le : Real.sqrt γ ≤ δ / 1000 := by
  have := hC.sqrt_γ_le
  have := ρ_le_eighth hC
  nlinarith [hC.δ_pos, hC.ρ_pos]
theorem sqrt_γ_div_le : Real.sqrt γ / ρ ≤ δ / 1000 := by
  rw [div_le_iff₀ hC.ρ_pos]
  linarith [hC.sqrt_γ_le]
theorem γ_le_sqrt : γ ≤ Real.sqrt γ := by
  have h1 := Real.sq_sqrt hC.γ_pos.le
  have h2 : Real.sqrt γ ≤ 1 := by linarith [sqrt_γ_le hC, δ_le hC]
  nlinarith [Real.sqrt_nonneg γ]
theorem γ_le : γ ≤ δ / 1000 := (γ_le_sqrt hC).trans (sqrt_γ_le hC)
theorem r_div_le : r / ρ ≤ γ * ρ / 1000 := by
  rw [div_le_iff₀ hC.ρ_pos]
  have := hC.r_le
  nlinarith
theorem r_le : r ≤ δ / 10 ^ 6 := by
  have h1 := hC.r_le
  have h2 := γ_le hC
  have h3 := ρ_le_eighth hC
  have h5 : ρ ^ 2 ≤ 1 := by nlinarith [hC.ρ_pos]
  have h4 : γ * ρ ^ 2 ≤ γ := mul_le_of_le_one_right hC.γ_pos.le h5
  linarith
theorem bound_le : δ * κ * γ * ρ ^ 2 / 10000 ≤ δ / 10 ^ 6 := by
  have h1 := hC.κ_le
  have h2 : γ ≤ 1 := by linarith [γ_le hC, δ_le hC]
  have h3 := ρ_le_eighth hC
  have h4 : γ * ρ ^ 2 ≤ 1 := by nlinarith [hC.γ_pos, hC.ρ_pos]
  have h5 : κ * (γ * ρ ^ 2) ≤ 1 / 100 := by nlinarith [hC.κ_pos, hC.γ_pos, hC.ρ_pos]
  have h6 : δ * (κ * (γ * ρ ^ 2)) ≤ δ / 100 := by nlinarith [hC.δ_pos]
  have : δ * κ * γ * ρ ^ 2 = δ * (κ * (γ * ρ ^ 2)) := by ring
  rw [this]
  linarith
theorem ξ_le : ξ ≤ δ / 10 ^ 6 := hC.ξ_le.trans (bound_le hC)
theorem η_le : η ≤ δ / 10 ^ 6 := hC.η_le.trans (bound_le hC)
theorem d_le : d ≤ δ / 10 ^ 6 := hC.d_le.trans (bound_le hC)
theorem η_div_le : η / ρ ≤ δ * κ * γ * ρ / 10000 := by
  rw [div_le_iff₀ hC.ρ_pos]
  have := hC.η_le
  nlinarith
theorem η_div_le' : η / ρ ≤ δ / 10 ^ 6 := by
  refine (η_div_le hC).trans ?_
  have h1 := hC.κ_le
  have h2 : γ ≤ 1 := by linarith [γ_le hC, δ_le hC]
  have h3 := ρ_le_eighth hC
  have h4 : γ * ρ ≤ 1 := by nlinarith [hC.γ_pos, hC.ρ_pos]
  have h5 : κ * (γ * ρ) ≤ 1 / 100 := by nlinarith [hC.κ_pos, hC.γ_pos, hC.ρ_pos]
  have h6 : δ * (κ * (γ * ρ)) ≤ δ / 100 := by nlinarith [hC.δ_pos]
  have : δ * κ * γ * ρ = δ * (κ * (γ * ρ)) := by ring
  rw [this]
  linarith
theorem exp_le : Real.exp (2 * ξ) ≤ 1 + 4 * ξ := by
  have hξ := hC.ξ_pos
  have hξ' : ξ ≤ 1 / 8 := by linarith [ξ_le hC, δ_le hC]
  have h1 := exp_neg_ge ξ
  have h2 : Real.exp (2 * ξ) * Real.exp (-(2 * ξ)) = 1 := by
    rw [← Real.exp_add]
    simp
  have h3 : 0 < Real.exp (2 * ξ) := Real.exp_pos _
  have h4 : Real.exp (2 * ξ) * (1 - 2 * ξ) ≤ 1 := by nlinarith
  nlinarith
theorem one_le_exp : 1 ≤ Real.exp (2 * ξ) := by
  have := Real.add_one_le_exp (2 * ξ)
  linarith [hC.ξ_pos]
theorem exp_neg_le_one : Real.exp (-(2 * ξ)) ≤ 1 := by
  rw [Real.exp_le_one_iff]
  linarith [hC.ξ_pos]
theorem C_sq_le : (1 + 11 / 10 * δ) ^ 2 ≤ 1 + 3 * δ := by
  have := δ_le hC
  nlinarith [hC.δ_pos]
theorem τ_le : (1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) ≤ 1 + 4 * δ := by
  have h1 := C_sq_le hC
  have h2 := exp_le hC
  have h3 := ξ_le hC
  have h4 := δ_le hC
  have h5 := hC.δ_pos
  have h6 : (1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) ≤ (1 + 3 * δ) * (1 + 4 * ξ) :=
    mul_le_mul h1 h2 (Real.exp_pos _).le (by linarith)
  nlinarith [hC.ξ_pos]
theorem one_le_τ : 1 ≤ (1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) := by
  have h1 : 1 ≤ (1 + 11 / 10 * δ) ^ 2 := by nlinarith [hC.δ_pos]
  have h2 := one_le_exp hC
  nlinarith
theorem C_mul_τ_le :
    (1 + 11 / 10 * δ) * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ)) ≤ 1 + 6 * δ := by
  have h1 := τ_le hC
  have h4 := δ_le hC
  have h5 := hC.δ_pos
  have h6 : (1 + 11 / 10 * δ) * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ)) ≤
      (1 + 11 / 10 * δ) * (1 + 4 * δ) := mul_le_mul_of_nonneg_left h1 (by linarith)
  nlinarith
end Basic
section Old
variable (hC : Choice θ s ρ δ γ r κ d η ξ)
include hC
theorem τ_le_one_add : (1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) ≤ 1 + s := by
  linarith [τ_le hC, δ_le_s hC, hC.s_pos]
theorem selection_lt : (1 + 11 / 10 * δ) ^ 2 * Real.exp ξ * (1 - s) < Real.exp (-ξ) := by
  have h1 := C_sq_le hC
  have h2 := exp_neg_ge ξ
  have h3 := δ_le_s hC
  have h4 := ξ_le hC
  have hs := s_le_sixteenth hC
  have h5 : (1 + 11 / 10 * δ) ^ 2 * (1 - s) < Real.exp (-(2 * ξ)) := by
    have : (1 + 11 / 10 * δ) ^ 2 * (1 - s) ≤ (1 + 3 * δ) * (1 - s) :=
      mul_le_mul_of_nonneg_right h1 (by linarith)
    nlinarith [hC.s_pos, hC.δ_pos, hC.ξ_pos]
  calc (1 + 11 / 10 * δ) ^ 2 * Real.exp ξ * (1 - s)
      = (1 + 11 / 10 * δ) ^ 2 * (1 - s) * Real.exp ξ := by ring
    _ < Real.exp (-(2 * ξ)) * Real.exp ξ := mul_lt_mul_of_pos_right h5 (Real.exp_pos ξ)
    _ = Real.exp (-ξ) := by rw [← Real.exp_add]; ring_nf
theorem selection_le : (1 + 11 / 10 * δ) * (1 - 4 * θ) ≤ 1 - 3 * θ := by
  have := δ_le_θ hC
  nlinarith [hC.δ_pos, hC.θ_le, hC.θ_pos]
theorem old_le : 1 - s ≤ (1 + 11 / 10 * δ)⁻¹ * Real.exp (-(2 * ξ)) := by
  rw [le_inv_mul_iff₀ (by linarith [hC.δ_pos])]
  have := exp_neg_ge ξ
  have := δ_le_s hC
  have := ξ_le hC
  nlinarith [hC.δ_pos, hC.s_pos]
theorem old_lt :
    ((1 + 9 / 10 * δ) ^ 2)⁻¹ * Real.exp (2 * ξ) +
        (6 * η / ρ + 3 * d) * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) + Real.exp (2 * ξ)) <
      (1 + 11 / 10 * δ)⁻¹ * Real.exp (-(2 * ξ)) := by
  have hδ := hC.δ_pos
  have hδ1 := δ_le hC
  have hE := exp_le hC
  have he := exp_neg_ge ξ
  have hξ := ξ_le hC
  have hξ0 := hC.ξ_pos
  have hsq : δ ^ 2 ≤ δ / 1000 := by nlinarith
  have hcube : δ ^ 3 ≤ δ / 10 ^ 6 := by nlinarith
  have hinv1 : ((1 + 9 / 10 * δ) ^ 2)⁻¹ ≤ 1 - 17 / 10 * δ := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    have : (1 - 17 / 10 * δ) * (1 + 9 / 10 * δ) ^ 2 =
        1 + δ / 10 - 9 / 4 * δ ^ 2 - 1377 / 1000 * δ ^ 3 := by ring
    rw [this]
    linarith
  have hinv2 : 1 - 11 / 10 * δ ≤ (1 + 11 / 10 * δ)⁻¹ := by
    have := (le_inv_mul_iff₀ (show (0 : ℝ) < 1 + 11 / 10 * δ by linarith)
      (a := 1 - 11 / 10 * δ) (b := 1)).2 (by nlinarith)
    rwa [mul_one] at this
  have h1 : ((1 + 9 / 10 * δ) ^ 2)⁻¹ * Real.exp (2 * ξ) ≤ (1 - 17 / 10 * δ) * (1 + 4 * ξ) :=
    mul_le_mul hinv1 hE (Real.exp_pos _).le (by linarith)
  have h2 : (1 - 11 / 10 * δ) * (1 - 2 * ξ) ≤ (1 + 11 / 10 * δ)⁻¹ * Real.exp (-(2 * ξ)) :=
    mul_le_mul hinv2 he (by linarith) (inv_nonneg.2 (by linarith))
  have h3 : 6 * η / ρ + 3 * d ≤ 9 * δ / 10 ^ 6 := by
    have := η_div_le' hC
    have := d_le hC
    have : 6 * η / ρ = 6 * (η / ρ) := by ring
    linarith
  have h4 : (1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) + Real.exp (2 * ξ) ≤ 3 := by
    linarith [τ_le hC]
  have h5 : 0 ≤ 6 * η / ρ + 3 * d := by
    have := hC.η_pos
    have := hC.d_pos
    have := hC.ρ_pos
    positivity
  have h6 : (6 * η / ρ + 3 * d) *
      ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) + Real.exp (2 * ξ)) ≤ 9 * δ / 10 ^ 6 * 3 :=
    mul_le_mul h3 h4 (by positivity) (by positivity)
  nlinarith
end Old
section New
variable (hC : Choice θ s ρ δ γ r κ d η ξ)
include hC
theorem bound_le_γρ : δ * κ * γ * ρ ^ 2 / 10000 ≤ γ * ρ / 10 ^ 8 := by
  have h1 := hC.κ_le
  have h2 := δ_le hC
  have h3 := ρ_le_eighth hC
  have h4 : δ * κ * ρ ≤ 1 / 10 ^ 4 := by
    have : δ * κ ≤ 1 / 1000 * (1 / 100) :=
      mul_le_mul h2 h1 hC.κ_pos.le (by norm_num)
    nlinarith [hC.ρ_pos, mul_pos hC.δ_pos hC.κ_pos]
  have : δ * κ * γ * ρ ^ 2 = (γ * ρ) * (δ * κ * ρ) := by ring
  rw [this]
  have := mul_le_mul_of_nonneg_left h4 (mul_pos hC.γ_pos hC.ρ_pos).le
  linarith
theorem η_div_le_γρ : η / ρ ≤ γ * ρ / 10 ^ 8 := by
  refine (η_div_le hC).trans ?_
  have h1 := hC.κ_le
  have h2 := δ_le hC
  have h4 : δ * κ ≤ 1 / 10 ^ 4 := by
    have : δ * κ ≤ 1 / 1000 * (1 / 100) :=
      mul_le_mul h2 h1 hC.κ_pos.le (by norm_num)
    linarith
  have : δ * κ * γ * ρ = (γ * ρ) * (δ * κ) := by ring
  rw [this]
  have := mul_le_mul_of_nonneg_left h4 (mul_pos hC.γ_pos hC.ρ_pos).le
  linarith
theorem bound_le_δκ : δ * κ * γ * ρ ^ 2 / 10000 ≤ δ * κ / 10000 := by
  have h2 : γ ≤ 1 := by linarith [γ_le hC, δ_le hC]
  have h3 := ρ_le_eighth hC
  have h4 : γ * ρ ^ 2 ≤ 1 := by nlinarith [hC.γ_pos, hC.ρ_pos]
  have : δ * κ * γ * ρ ^ 2 = (δ * κ) * (γ * ρ ^ 2) := by ring
  rw [this]
  have := mul_le_mul_of_nonneg_left h4 (mul_pos hC.δ_pos hC.κ_pos).le
  linarith
theorem η_div_le_δκ : η / ρ ≤ δ * κ / 10000 := by
  refine (η_div_le hC).trans ?_
  have h2 : γ ≤ 1 := by linarith [γ_le hC, δ_le hC]
  have h3 := ρ_le_eighth hC
  have h4 : γ * ρ ≤ 1 := by nlinarith [hC.γ_pos, hC.ρ_pos]
  have : δ * κ * γ * ρ = (δ * κ) * (γ * ρ) := by ring
  rw [this]
  have := mul_le_mul_of_nonneg_left h4 (mul_pos hC.δ_pos hC.κ_pos).le
  linarith
theorem bdd_lt :
    (1 + 11 / 10 * δ) * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) *
      (1 - 3 * θ + 2 * ((1 + δ) * (r + 3 * Real.sqrt γ) + δ))) < Real.exp (-(2 * ξ)) := by
  have hCτ := C_mul_τ_le hC
  have hδθ := δ_le_θ hC
  have hr := r_le hC
  have hr0 := hC.r_pos
  have hsq := sqrt_γ_le hC
  have hsq0 := Real.sqrt_nonneg γ
  have hδ := hC.δ_pos
  have hδ1 := δ_le hC
  have hθ := hC.θ_le
  have hθ0 := hC.θ_pos
  have hξ := ξ_le hC
  have he := exp_neg_ge ξ
  have hR : (1 + δ) * (r + 3 * Real.sqrt γ) ≤ 2 * (δ / 10 ^ 6 + 3 * (δ / 1000)) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
  have hR0 : 0 ≤ (1 + δ) * (r + 3 * Real.sqrt γ) := by positivity
  have hX0 : 0 ≤ 1 - 3 * θ + 2 * ((1 + δ) * (r + 3 * Real.sqrt γ) + δ) := by linarith
  have hX : 1 - 3 * θ + 2 * ((1 + δ) * (r + 3 * Real.sqrt γ) + δ) ≤ 1 - 2 * θ := by linarith
  calc (1 + 11 / 10 * δ) * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) *
        (1 - 3 * θ + 2 * ((1 + δ) * (r + 3 * Real.sqrt γ) + δ)))
      = (1 + 11 / 10 * δ) * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ)) *
        (1 - 3 * θ + 2 * ((1 + δ) * (r + 3 * Real.sqrt γ) + δ)) := by ring
    _ ≤ (1 + 6 * δ) * (1 - 2 * θ) := mul_le_mul hCτ hX hX0 (by linarith)
    _ < Real.exp (-(2 * ξ)) := by nlinarith
theorem lt_lt :
    (1 + δ) * ((1 + 11 / 10 * δ) * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ)) * (1 - ρ) +
      (1 + δ) * (η + 2 * r + 2 / ρ * η + 12 * Real.sqrt γ) +
        3 * Real.sqrt γ * ((1 + 11 / 10 * δ) * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ)))) <
      Real.exp (-(2 * ξ)) := by
  have hCτ := C_mul_τ_le hC
  have hCτ0 : 0 ≤ (1 + 11 / 10 * δ) * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ)) := by
    have := hC.δ_pos
    positivity
  have hδ := hC.δ_pos
  have hδ1 := δ_le hC
  have hδρ := δ_le_ρ hC
  have hρ := hC.ρ_pos
  have hρ1 := ρ_le_eighth hC
  have hη := η_le hC
  have hηρ := η_div_le' hC
  have hr := r_le hC
  have hsq := sqrt_γ_le hC
  have hsq0 := Real.sqrt_nonneg γ
  have hξ := ξ_le hC
  have he := exp_neg_ge ξ
  have hsmall : η + 2 * r + 2 / ρ * η + 12 * Real.sqrt γ ≤ δ / 50 := by
    have : 2 / ρ * η = 2 * (η / ρ) := by ring
    linarith
  have hsmall0 : 0 ≤ η + 2 * r + 2 / ρ * η + 12 * Real.sqrt γ := by
    have := hC.η_pos
    have := hC.r_pos
    positivity
  have i1 : (1 + 11 / 10 * δ) * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ)) * (1 - ρ) ≤
      (1 + 6 * δ) * (1 - ρ) := mul_le_mul_of_nonneg_right hCτ (by linarith)
  have i2 : (1 + δ) * (η + 2 * r + 2 / ρ * η + 12 * Real.sqrt γ) ≤ 2 * (δ / 50) :=
    mul_le_mul (by linarith) hsmall hsmall0 (by norm_num)
  have i3 : 3 * Real.sqrt γ * ((1 + 11 / 10 * δ) * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ))) ≤
      3 * (δ / 1000) * 2 := mul_le_mul (by linarith) (by linarith) hCτ0 (by positivity)
  have hIn : (1 + 11 / 10 * δ) * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ)) * (1 - ρ) +
      (1 + δ) * (η + 2 * r + 2 / ρ * η + 12 * Real.sqrt γ) +
        3 * Real.sqrt γ * ((1 + 11 / 10 * δ) * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ))) ≤
      1 - ρ + 7 * δ := by nlinarith
  calc _ ≤ (1 + δ) * (1 - ρ + 7 * δ) := mul_le_mul_of_nonneg_left hIn (by linarith)
    _ < Real.exp (-(2 * ξ)) := by nlinarith
theorem gt_lt :
    (1 + δ) * ((1 - ρ) * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) * (1 + 11 / 10 * δ)) +
      2 / ρ * ((1 + δ) * (2 * η + 2 * r + 6 * Real.sqrt γ)) +
        6 * Real.sqrt γ * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) * (1 + 11 / 10 * δ))) <
      Real.exp (-(2 * ξ)) := by
  have hCτ' := C_mul_τ_le hC
  have hCτ : (1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) * (1 + 11 / 10 * δ) ≤ 1 + 6 * δ := by
    linarith [mul_comm ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ)) (1 + 11 / 10 * δ)]
  have hCτ0 : 0 ≤ (1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) * (1 + 11 / 10 * δ) := by
    have := hC.δ_pos
    positivity
  have hδ := hC.δ_pos
  have hδ1 := δ_le hC
  have hδρ := δ_le_ρ hC
  have hρ := hC.ρ_pos
  have hρ1 := ρ_le_eighth hC
  have hηρ := η_div_le' hC
  have hrρ := r_div_le hC
  have hγ := γ_le hC
  have hsqρ := sqrt_γ_div_le hC
  have hsq := sqrt_γ_le hC
  have hsq0 := Real.sqrt_nonneg γ
  have hξ := ξ_le hC
  have he := exp_neg_ge ξ
  have hγρ : γ * ρ / 1000 ≤ δ / 10 ^ 6 := by
    have : γ * ρ ≤ γ := mul_le_of_le_one_right hC.γ_pos.le (by linarith)
    linarith
  have hsmall : 2 / ρ * ((1 + δ) * (2 * η + 2 * r + 6 * Real.sqrt γ)) ≤ δ / 40 := by
    have e1 : 2 / ρ * ((1 + δ) * (2 * η + 2 * r + 6 * Real.sqrt γ)) =
        (1 + δ) * (2 * (2 * (η / ρ) + 2 * (r / ρ) + 6 * (Real.sqrt γ / ρ))) := by
      field_simp
    rw [e1]
    have h0 : 0 ≤ 2 * (2 * (η / ρ) + 2 * (r / ρ) + 6 * (Real.sqrt γ / ρ)) := by
      have := hC.η_pos
      have := hC.r_pos
      positivity
    have h1 : 2 * (2 * (η / ρ) + 2 * (r / ρ) + 6 * (Real.sqrt γ / ρ)) ≤ δ / 80 := by linarith
    calc _ ≤ 2 * (δ / 80) := mul_le_mul (by linarith) h1 h0 (by norm_num)
      _ = δ / 40 := by ring
  have i1 : (1 - ρ) * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) * (1 + 11 / 10 * δ)) ≤
      (1 - ρ) * (1 + 6 * δ) := mul_le_mul_of_nonneg_left hCτ (by linarith)
  have i3 : 6 * Real.sqrt γ * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) * (1 + 11 / 10 * δ)) ≤
      6 * (δ / 1000) * 2 := mul_le_mul (by linarith) (by linarith) hCτ0 (by positivity)
  have hIn : (1 - ρ) * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) * (1 + 11 / 10 * δ)) +
      2 / ρ * ((1 + δ) * (2 * η + 2 * r + 6 * Real.sqrt γ)) +
        6 * Real.sqrt γ * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) * (1 + 11 / 10 * δ)) ≤
      1 - ρ + 7 * δ := by nlinarith
  calc _ ≤ (1 + δ) * (1 - ρ + 7 * δ) := mul_le_mul_of_nonneg_left hIn (by linarith)
    _ < Real.exp (-(2 * ξ)) := by nlinarith
theorem sq_mul_τ_le :
    (1 + δ) ^ 2 * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ)) ≤ 1 + 8 * δ := by
  have hτ := τ_le hC
  have hδ := hC.δ_pos
  have hδ1 := δ_le hC
  have h1 : (1 + δ) ^ 2 ≤ 1 + 3 * δ := by nlinarith
  have h2 : (1 + δ) ^ 2 * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ)) ≤
      (1 + 3 * δ) * (1 + 4 * δ) := mul_le_mul h1 hτ (by positivity) (by linarith)
  nlinarith
theorem ne_lt :
    (1 + δ) ^ 2 * (3 * γ * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ)) +
      (1 + γ) * (1 - ρ) ^ 2 * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ)) + 14 * η / ρ +
        21 * r / ρ) < Real.exp (-(2 * ξ)) := by
  have hτ := τ_le hC
  have hτ1 := one_le_τ hC
  have hδ := hC.δ_pos
  have hδ1 := δ_le hC
  have hδρ := δ_le_ρ hC
  have hρ := hC.ρ_pos
  have hρ1 := ρ_le_eighth hC
  have hηρ := η_div_le' hC
  have hrρ := r_div_le hC
  have hγ := γ_le hC
  have hγ0 := hC.γ_pos
  have hξ := ξ_le hC
  have he := exp_neg_ge ξ
  have hγρ : γ * ρ / 1000 ≤ δ / 10 ^ 6 := by
    have : γ * ρ ≤ γ := mul_le_of_le_one_right hC.γ_pos.le (by linarith)
    linarith
  have h1 : 3 * γ + (1 + γ) * (1 - ρ) ^ 2 ≤ 1 - ρ + 4 * γ := by nlinarith
  have h2 : 0 ≤ 3 * γ + (1 + γ) * (1 - ρ) ^ 2 := by positivity
  have h3 : ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ)) * (3 * γ + (1 + γ) * (1 - ρ) ^ 2) ≤
      (1 + 4 * δ) * (1 - ρ + 4 * γ) := mul_le_mul hτ h1 h2 (by linarith)
  have h4 : 14 * η / ρ + 21 * r / ρ ≤ δ / 1000 := by
    have : 14 * η / ρ + 21 * r / ρ = 14 * (η / ρ) + 21 * (r / ρ) := by ring
    linarith
  have hIn : 3 * γ * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ)) +
      (1 + γ) * (1 - ρ) ^ 2 * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ)) + 14 * η / ρ +
        21 * r / ρ ≤ 1 - ρ + 6 * δ := by nlinarith
  have h5 : (1 + δ) ^ 2 ≤ 1 + 3 * δ := by nlinarith
  have hIn0 : 0 ≤ 1 - ρ + 6 * δ := by linarith
  calc _ ≤ (1 + 3 * δ) * (1 - ρ + 6 * δ) := mul_le_mul h5 hIn (by
        have := hC.η_pos
        have := hC.r_pos
        have := one_le_τ hC
        positivity) (by linarith)
    _ < Real.exp (-(2 * ξ)) := by nlinarith
theorem pos_le {t : ℝ} (ht1 : 1 - 2 * γ ≤ t) (ht2 : t ≤ 1 - γ) :
    t * (Real.exp (2 * ξ) + (1 + δ) ^ 2 * ((6 * η / ρ + 3 * d) *
        ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) + Real.exp (2 * ξ)))) +
      (1 - t) * ((1 + δ) ^ 2 * ((1 - ρ) ^ 2 * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ)))) +
      (1 + δ) ^ 2 * (14 * η / ρ + 21 * r / ρ) ≤
    Real.exp (2 * ξ) - γ * ρ + (1 + δ) ^ 2 * ((6 * η / ρ + 3 * d) *
        ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) + Real.exp (2 * ξ))) +
      (1 + δ) ^ 2 * (14 * η / ρ + 21 * r / ρ) := by
  have hE := one_le_exp hC
  have hδ := hC.δ_pos
  have hδρ := δ_le_ρ hC
  have hρ := hC.ρ_pos
  have hρ1 := ρ_le_eighth hC
  have hγ := γ_le hC
  have hδ1 := δ_le hC
  have hγ0 := hC.γ_pos
  have hQ1 : 0 ≤ (1 + δ) ^ 2 * ((6 * η / ρ + 3 * d) *
      ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) + Real.exp (2 * ξ))) := by
    have := hC.η_pos
    have := hC.d_pos
    positivity
  have hQ2 : (1 + δ) ^ 2 * ((1 - ρ) ^ 2 * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ))) ≤
      1 - ρ := by
    have h1 := sq_mul_τ_le hC
    have h2 : (1 + δ) ^ 2 * ((1 - ρ) ^ 2 * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ))) =
        ((1 + δ) ^ 2 * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ))) * (1 - ρ) ^ 2 := by ring
    rw [h2]
    have h3 : ((1 + δ) ^ 2 * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ))) * (1 - ρ) ^ 2 ≤
        (1 + 8 * δ) * (1 - ρ) ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    have h4 : (1 + 8 * δ) * (1 - ρ) ≤ 1 := by nlinarith
    nlinarith
  have ht0 : 0 ≤ t := by linarith
  have ht1' : t ≤ 1 := by linarith
  have i1 : t * (Real.exp (2 * ξ) + (1 + δ) ^ 2 * ((6 * η / ρ + 3 * d) *
        ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) + Real.exp (2 * ξ)))) ≤
      t * Real.exp (2 * ξ) + (1 + δ) ^ 2 * ((6 * η / ρ + 3 * d) *
        ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) + Real.exp (2 * ξ))) := by
    nlinarith
  have i2 : (1 - t) * ((1 + δ) ^ 2 * ((1 - ρ) ^ 2 * ((1 + 11 / 10 * δ) ^ 2 *
      Real.exp (2 * ξ)))) ≤ (1 - t) * (1 - ρ) := mul_le_mul_of_nonneg_left hQ2 (by linarith)
  have i3 : t * Real.exp (2 * ξ) + (1 - t) * (1 - ρ) ≤ Real.exp (2 * ξ) - γ * ρ := by
    nlinarith
  linarith
theorem pos_lt :
    Real.exp (2 * ξ) - γ * ρ + (1 + δ) ^ 2 * ((6 * η / ρ + 3 * d) *
        ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) + Real.exp (2 * ξ))) +
      (1 + δ) ^ 2 * (14 * η / ρ + 21 * r / ρ) < Real.exp (-(2 * ξ)) := by
  have hE := exp_le hC
  have he := exp_neg_ge ξ
  have hδ := hC.δ_pos
  have hδ1 := δ_le hC
  have hγρ0 : 0 < γ * ρ := mul_pos hC.γ_pos hC.ρ_pos
  have hb := bound_le_γρ hC
  have hηρ := η_div_le_γρ hC
  have hrρ := r_div_le hC
  have hd : d ≤ γ * ρ / 10 ^ 8 := hC.d_le.trans hb
  have hξ : ξ ≤ γ * ρ / 10 ^ 8 := hC.ξ_le.trans hb
  have hτE : (1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) + Real.exp (2 * ξ) ≤ 3 := by
    have := τ_le hC
    have := ξ_le hC
    linarith
  have h1 : (1 + δ) ^ 2 ≤ 2 := by nlinarith
  have h2 : 6 * η / ρ + 3 * d ≤ 9 * (γ * ρ / 10 ^ 8) := by
    have : 6 * η / ρ = 6 * (η / ρ) := by ring
    linarith
  have h20 : 0 ≤ 6 * η / ρ + 3 * d := by
    have := hC.η_pos
    have := hC.d_pos
    have := hC.ρ_pos
    positivity
  have h3 : (6 * η / ρ + 3 * d) *
      ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) + Real.exp (2 * ξ)) ≤
      9 * (γ * ρ / 10 ^ 8) * 3 := mul_le_mul h2 hτE (by positivity) (by positivity)
  have h4 : (1 + δ) ^ 2 * ((6 * η / ρ + 3 * d) *
      ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) + Real.exp (2 * ξ))) ≤
      2 * (9 * (γ * ρ / 10 ^ 8) * 3) := mul_le_mul h1 h3 (by positivity) (by norm_num)
  have h5 : 14 * η / ρ + 21 * r / ρ ≤ 14 * (γ * ρ / 10 ^ 8) + 21 * (γ * ρ / 1000) := by
    have : 14 * η / ρ + 21 * r / ρ = 14 * (η / ρ) + 21 * (r / ρ) := by ring
    linarith
  have h50 : 0 ≤ 14 * η / ρ + 21 * r / ρ := by
    have := hC.η_pos
    have := hC.r_pos
    have := hC.ρ_pos
    positivity
  have h6 : (1 + δ) ^ 2 * (14 * η / ρ + 21 * r / ρ) ≤
      2 * (14 * (γ * ρ / 10 ^ 8) + 21 * (γ * ρ / 1000)) :=
    mul_le_mul h1 h5 h50 (by norm_num)
  linarith
theorem zero_le {W : ℝ} (h : Real.exp (-(2 * ξ)) ≤ (1 + δ) ^ 2 * (W + 14 * η / ρ)) :
    1 - s ≤ W := by
  by_contra hW
  push Not at hW
  have he := exp_neg_ge ξ
  have hδ := hC.δ_pos
  have hδ1 := δ_le hC
  have hδs := δ_le_s hC
  have hηρ := η_div_le' hC
  have hξ := ξ_le hC
  have hs := s_le_sixteenth hC
  have h1 : (1 + δ) ^ 2 * (W + 14 * η / ρ) < (1 + δ) ^ 2 * (1 - s + 14 * η / ρ) :=
    mul_lt_mul_of_pos_left (by linarith) (by positivity)
  have h2 : (1 + δ) ^ 2 ≤ 1 + 3 * δ := by nlinarith
  have h3 : 14 * η / ρ ≤ 14 * (δ / 10 ^ 6) := by
    have : 14 * η / ρ = 14 * (η / ρ) := by ring
    linarith
  have h30 : 0 ≤ 14 * η / ρ := by
    have := hC.η_pos
    have := hC.ρ_pos
    positivity
  have h4 : (1 + δ) ^ 2 * (1 - s + 14 * η / ρ) ≤ (1 + 3 * δ) * (1 - s + 14 * (δ / 10 ^ 6)) :=
    mul_le_mul h2 (by linarith) (by linarith) (by linarith)
  nlinarith
set_option maxHeartbeats 1200000 in
theorem zero_false {A Ā W : ℝ} (hA1 : 1 + 9 / 10 * δ ≤ A) (hA2 : A ≤ 1 + δ) (hĀ1 : 1 ≤ Ā)
    (hĀ : Ā ≤ A - δ * κ) (hW0 : 0 ≤ W)
    (hW : W ≤ (A ^ 2)⁻¹ * Real.exp (2 * ξ) + (6 * η / ρ + 3 * d) *
      ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) + Real.exp (2 * ξ)))
    (he : Real.exp (-(2 * ξ)) ≤ Ā ^ 2 * (W + 14 * η / ρ)) : False := by
  have hE := exp_le hC
  have he' := exp_neg_ge ξ
  have hδ := hC.δ_pos
  have hδ1 := δ_le hC
  have hκ := hC.κ_pos
  have hκ1 := hC.κ_le
  have hδκ : 0 < δ * κ := mul_pos hδ hκ
  have hδκ1 : δ * κ ≤ 1 / 1000 := by nlinarith
  have hb := bound_le_δκ hC
  have hηρ := η_div_le_δκ hC
  have hd : d ≤ δ * κ / 10000 := hC.d_le.trans hb
  have hξ : ξ ≤ δ * κ / 10000 := hC.ξ_le.trans hb
  have hA0 : 0 < A := by linarith
  have hτE : (1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) + Real.exp (2 * ξ) ≤ 3 := by
    have := τ_le hC
    have := ξ_le hC
    linarith
  set err := (6 * η / ρ + 3 * d) *
    ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) + Real.exp (2 * ξ)) with herrdef
  have herr : err ≤ (6 * (δ * κ / 10000) + 3 * (δ * κ / 10000)) * 3 := by
    have h1 : 6 * η / ρ + 3 * d ≤ 6 * (δ * κ / 10000) + 3 * (δ * κ / 10000) := by
      have : 6 * η / ρ = 6 * (η / ρ) := by ring
      linarith
    have h0 : 0 ≤ 6 * η / ρ + 3 * d := by
      have := hC.η_pos
      have := hC.d_pos
      have := hC.ρ_pos
      positivity
    exact mul_le_mul h1 hτE (by positivity) (by positivity)
  have herr0 : 0 ≤ err := by
    have := hC.η_pos
    have := hC.d_pos
    have := hC.ρ_pos
    rw [herrdef]
    positivity
  have h14 : 0 ≤ 14 * η / ρ := by
    have := hC.η_pos
    have := hC.ρ_pos
    positivity
  have h14' : 14 * η / ρ ≤ 14 * (δ * κ / 10000) := by
    rw [mul_div_assoc]
    linarith
  have hpos : 0 ≤ 2 * A - A ^ 2 / 2 - δ * κ := by nlinarith
  have hsq : (A - δ * κ) ^ 2 ≤ (1 - δ * κ / 2) * A ^ 2 := by
    nlinarith [mul_nonneg hδκ.le hpos]
  have hsq' : (A - δ * κ) ^ 2 * (A ^ 2)⁻¹ ≤ 1 - δ * κ / 2 := by
    have := mul_le_mul_of_nonneg_right hsq (inv_nonneg.2 (sq_nonneg A))
    calc (A - δ * κ) ^ 2 * (A ^ 2)⁻¹ ≤ (1 - δ * κ / 2) * A ^ 2 * (A ^ 2)⁻¹ := this
      _ = 1 - δ * κ / 2 := by rw [mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
  have hĀsq : Ā ^ 2 ≤ (A - δ * κ) ^ 2 := pow_le_pow_left₀ (by linarith) hĀ 2
  have hAδκ : (A - δ * κ) ^ 2 ≤ 2 := by nlinarith
  have h1 : Ā ^ 2 * (W + 14 * η / ρ) ≤ (A - δ * κ) ^ 2 * (W + 14 * η / ρ) :=
    mul_le_mul_of_nonneg_right hĀsq (by linarith)
  have h2 : (A - δ * κ) ^ 2 * (W + 14 * η / ρ) ≤
      (A - δ * κ) ^ 2 * ((A ^ 2)⁻¹ * Real.exp (2 * ξ) + err + 14 * η / ρ) :=
    mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  have h3 : (A - δ * κ) ^ 2 * ((A ^ 2)⁻¹ * Real.exp (2 * ξ) + err + 14 * η / ρ) =
      ((A - δ * κ) ^ 2 * (A ^ 2)⁻¹) * Real.exp (2 * ξ) +
        (A - δ * κ) ^ 2 * (err + 14 * η / ρ) := by ring
  have h4 : ((A - δ * κ) ^ 2 * (A ^ 2)⁻¹) * Real.exp (2 * ξ) ≤
      (1 - δ * κ / 2) * Real.exp (2 * ξ) :=
    mul_le_mul_of_nonneg_right hsq' (Real.exp_pos _).le
  have h5 : (A - δ * κ) ^ 2 * (err + 14 * η / ρ) ≤ 2 * (err + 14 * η / ρ) :=
    mul_le_mul_of_nonneg_right hAδκ (by linarith)
  have h6 : (1 - δ * κ / 2) * Real.exp (2 * ξ) ≤ (1 - δ * κ / 2) * (1 + 4 * ξ) :=
    mul_le_mul_of_nonneg_left hE (by linarith)
  have h7 : (1 - δ * κ / 2) * (1 + 4 * ξ) ≤ 1 + 4 * ξ - δ * κ / 2 := by
    nlinarith [mul_nonneg hδκ.le hC.ξ_pos.le]
  have hfin : Real.exp (-(2 * ξ)) ≤ 1 + 4 * ξ - δ * κ / 2 + 2 * (err + 14 * η / ρ) := by
    linarith
  linarith
end New
end Exclusion
end NormAttainment
end
section
noncomputable section
open Filter Topology
namespace NormAttainment
namespace Exclusion
variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
theorem norm_c_le {N : EquivNorm 𝕜 X} {p : Param 𝕜 X} (hp : p.IsParam N) : ‖p.c‖ ≤ 2 := by
  obtain ⟨hx, hf, ha⟩ := hp.bounds
  have h1 := N.norm_apply_le_dual_mul p.f p.x
  have h2 : N.dual p.f * N p.x ≤ 1 := by nlinarith [N.nonneg p.x, N.dual.nonneg p.f]
  calc ‖p.c‖ = ‖p.a - p.f p.x‖ := rfl
    _ ≤ ‖p.a‖ + ‖p.f p.x‖ := norm_sub_le _ _
    _ ≤ 2 := by linarith
theorem norm_apply_apply_le (N : EquivNorm 𝕜 X) (f : StrongDual 𝕜 X) (T : X →L[𝕜] X) (x : X) :
    ‖f (T x)‖ ≤ N.dual f * (N.opNorm T * N x) :=
  (N.norm_apply_le_dual_mul f (T x)).trans
    (mul_le_mul_of_nonneg_left (N.le_opNorm T x) (N.dual.nonneg f))
theorem norm_W_le {N : EquivNorm 𝕜 X} {z : StrongDual 𝕜 (X →L[𝕜] X)}
    (hzN : ∀ T : X →L[𝕜] X, ‖z T‖ ≤ N.opNorm T) {p : Param 𝕜 X} (hp : p.IsParam N)
    (T : X →L[𝕜] X) : ‖p.W z T‖ ≤ 3 * N.opNorm T := by
  obtain ⟨hx, hf, -⟩ := hp.bounds
  have hT := N.opNorm_nonneg T
  have h1 : ‖p.f (T p.x)‖ ≤ N.opNorm T :=
    (norm_apply_apply_le N p.f T p.x).trans (by
      have : N.opNorm T * N p.x ≤ N.opNorm T := mul_le_of_le_one_right hT hx
      nlinarith [N.dual.nonneg p.f, N.nonneg p.x, mul_nonneg hT (N.nonneg p.x)])
  have h2 : ‖p.c * z T‖ ≤ 2 * N.opNorm T := by
    rw [norm_mul]
    exact mul_le_mul (norm_c_le hp) (hzN T) (norm_nonneg _) zero_le_two
  rw [Param.W_apply]
  calc ‖p.f (T p.x) + p.c * z T‖ ≤ ‖p.f (T p.x)‖ + ‖p.c * z T‖ := norm_add_le _ _
    _ ≤ 3 * N.opNorm T := by linarith
theorem apply_smul_id_add (c : 𝕜) (K : X →L[𝕜] X) (x : X) :
    (c • ContinuousLinearMap.id 𝕜 X + K) x = c • x + K x := by
  simp
theorem norm_apply_T_le {c : 𝕜} (hc : ‖c‖ ≤ 1) (K : X →L[𝕜] X) (g : StrongDual 𝕜 X) (x : X) :
    ‖g ((c • ContinuousLinearMap.id 𝕜 X + K) x)‖ ≤ ‖g x‖ + ‖g (K x)‖ := by
  rw [apply_smul_id_add, map_add, map_smul, smul_eq_mul]
  calc ‖c * g x + g (K x)‖ ≤ ‖c * g x‖ + ‖g (K x)‖ := norm_add_le _ _
    _ ≤ ‖g x‖ + ‖g (K x)‖ := by
      rw [norm_mul]
      gcongr
      exact mul_le_of_le_one_left (norm_nonneg _) hc
variable {N : EquivNorm 𝕜 X} {z : StrongDual 𝕜 (X →L[𝕜] X)} {ρ r d η : ℝ}
  {P : Partition N ρ r d} (F : Families N z P η)
theorem norm_u_le {n k : ℕ} (hk : k ∈ F.R n) : N (F.u n k) ≤ 2 := by
  have h := F.norm_base_add_u n k hk
  have h' : N (F.u n k) ≤ N ((P.base n).x + F.u n k) + N (P.base n).x := by
    simpa using map_sub_le_add N ((P.base n).x + F.u n k) (P.base n).x
  linarith [(P.base_isParam n).bounds.1]
theorem dual_v_le {n k : ℕ} (hk : k ∈ F.R n) : N.dual (F.v n k) ≤ 2 := by
  have h := F.dual_base_add_v n k hk
  have h' : N.dual (F.v n k) ≤ N.dual ((P.base n).f + F.v n k) + N.dual (P.base n).f := by
    simpa using map_sub_le_add N.dual ((P.base n).f + F.v n k) (P.base n).f
  linarith [(P.base_isParam n).bounds.2.1]
omit F in
theorem norm_rep_x_sub_lt {n m : ℕ} (h : P.active n m) :
    N ((P.rep n m).x - (P.base n).x) < r := by
  have := P.D_rep_base n m h
  rw [Param.D] at this
  linarith [N.dual.nonneg ((P.rep n m).f - (P.base n).f),
    norm_nonneg ((P.rep n m).a - (P.base n).a)]
omit F in
theorem dual_rep_f_sub_lt {n m : ℕ} (h : P.active n m) :
    N.dual ((P.rep n m).f - (P.base n).f) < r := by
  have := P.D_rep_base n m h
  rw [Param.D] at this
  linarith [N.nonneg ((P.rep n m).x - (P.base n).x),
    norm_nonneg ((P.rep n m).a - (P.base n).a)]
omit F in
theorem norm_β_le (hρ : 0 < ρ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) {n m : ℕ}
    (h : P.active n m) : ‖P.β γ n m‖ ≤ 2 / ρ := by
  have hc := norm_c_le (P.rep_isParam n m)
  have hcb := (P.base_good n m h).2.2.2.2
  rw [Partition.β, norm_div, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (by linarith),
    div_le_div_iff₀ (by linarith) hρ]
  have h1 : (1 - γ) * ‖(P.rep n m).c‖ ≤ 2 := by nlinarith [norm_nonneg (P.rep n m).c]
  nlinarith [norm_nonneg (P.rep n m).c]
theorem norm_sgn (γ : ℝ) (ℓ : Lift) : ‖((ℓ.sgn γ : ℝ) : 𝕜)‖ = Real.sqrt γ := by
  rw [RCLike.norm_ofReal, Lift.sgn]
  split_ifs <;> simp [abs_of_nonneg (Real.sqrt_nonneg γ)]
omit F in
theorem A_rep_mem {δ : ℝ} (hδ : 0 ≤ δ) (n m : ℕ) :
    1 + 9 / 10 * δ ≤ Param.A N δ (P.rep n m) ∧ Param.A N δ (P.rep n m) ≤ 1 + δ :=
  Param.A_mem hδ (P.rep_isParam n m).bounds.1 (P.rep_isParam n m).bounds.2.1
omit F in
theorem A_rep_nonneg {δ : ℝ} (hδ : 0 ≤ δ) (n m : ℕ) : 0 ≤ Param.A N δ (P.rep n m) := by
  linarith [(A_rep_mem (P := P) hδ n m).1]
theorem apply_Y (δ γ : ℝ) (ℓ : Lift) (g : StrongDual 𝕜 X) :
    g (F.Y δ γ ℓ) = ((Param.A N δ (P.rep ℓ.n ℓ.m) : ℝ) : 𝕜) *
      (g (P.rep ℓ.n ℓ.m).x + g (F.u ℓ.n ℓ.k) + ((ℓ.sgn γ : ℝ) : 𝕜) * g (F.e ℓ.n ℓ.m ℓ.j)) := by
  simp only [Families.Y, map_smul, map_add, smul_eq_mul]
theorem G_apply (δ γ : ℝ) (ℓ : Lift) (y : X) :
    F.G δ γ ℓ y = ((Param.A N δ (P.rep ℓ.n ℓ.m) : ℝ) : 𝕜) *
      ((P.rep ℓ.n ℓ.m).f y + P.β γ ℓ.n ℓ.m * F.v ℓ.n ℓ.k y +
        ((ℓ.sgn γ : ℝ) : 𝕜) * (P.rep ℓ.n ℓ.m).c * F.e' ℓ.n ℓ.m ℓ.j y) := by
  simp only [Families.G, smul_apply, add_apply,
    smul_eq_mul]
theorem norm_apply_Y_le {δ : ℝ} (hδ : 0 ≤ δ) (γ : ℝ) (ℓ : Lift) (g : StrongDual 𝕜 X) :
    ‖g (F.Y δ γ ℓ)‖ ≤ Param.A N δ (P.rep ℓ.n ℓ.m) *
      (‖g (P.rep ℓ.n ℓ.m).x‖ + ‖g (F.u ℓ.n ℓ.k)‖ + Real.sqrt γ * ‖g (F.e ℓ.n ℓ.m ℓ.j)‖) := by
  have hA := A_rep_nonneg (P := P) hδ ℓ.n ℓ.m
  rw [apply_Y, norm_mul, RCLike.norm_ofReal, abs_of_nonneg hA]
  refine mul_le_mul_of_nonneg_left ?_ hA
  calc _ ≤ ‖g (P.rep ℓ.n ℓ.m).x‖ + ‖g (F.u ℓ.n ℓ.k)‖ +
        ‖((ℓ.sgn γ : ℝ) : 𝕜) * g (F.e ℓ.n ℓ.m ℓ.j)‖ := norm_add₃_le
    _ = _ := by rw [norm_mul, norm_sgn]
theorem norm_G_apply_le {δ : ℝ} (hδ : 0 ≤ δ) (γ : ℝ) (ℓ : Lift) (y : X) :
    ‖F.G δ γ ℓ y‖ ≤ Param.A N δ (P.rep ℓ.n ℓ.m) *
      (‖(P.rep ℓ.n ℓ.m).f y‖ + ‖P.β γ ℓ.n ℓ.m‖ * ‖F.v ℓ.n ℓ.k y‖ +
        Real.sqrt γ * ‖(P.rep ℓ.n ℓ.m).c‖ * ‖F.e' ℓ.n ℓ.m ℓ.j y‖) := by
  have hA := A_rep_nonneg (P := P) hδ ℓ.n ℓ.m
  rw [G_apply, norm_mul, RCLike.norm_ofReal, abs_of_nonneg hA]
  refine mul_le_mul_of_nonneg_left ?_ hA
  calc _ ≤ ‖(P.rep ℓ.n ℓ.m).f y‖ + ‖P.β γ ℓ.n ℓ.m * F.v ℓ.n ℓ.k y‖ +
        ‖((ℓ.sgn γ : ℝ) : 𝕜) * (P.rep ℓ.n ℓ.m).c * F.e' ℓ.n ℓ.m ℓ.j y‖ := norm_add₃_le
    _ = _ := by rw [norm_mul, norm_mul, norm_mul, norm_sgn]
theorem weakTendsto_u {ℓ : ℕ → Lift} (hℓ : ∀ i, F.Valid (ℓ i))
    (hn : Tendsto (fun i => (ℓ i).n) atTop atTop) :
    WeakTendsto 𝕜 (fun i => F.u (ℓ i).n (ℓ i).k) 0 := fun φ => by
  rw [map_zero]
  refine tendsto_zero_of_forall_eventually_norm_le fun ε hε => ?_
  obtain ⟨n₀, hn₀⟩ := F.u_weak φ ε hε
  exact (hn.eventually_ge_atTop n₀).mono fun i hi => hn₀ _ hi _ (F.Ra_subset _ _ (hℓ i).2.1)
theorem weakTendsto_e {ℓ : ℕ → Lift} (hℓ : ∀ i, F.Valid (ℓ i))
    (hn : Tendsto (fun i => (ℓ i).n) atTop atTop) :
    WeakTendsto 𝕜 (fun i => F.e (ℓ i).n (ℓ i).m (ℓ i).j) 0 := fun φ => by
  rw [map_zero]
  refine tendsto_zero_of_forall_eventually_norm_le fun ε hε => ?_
  obtain ⟨n₀, hn₀⟩ := F.e_weak φ ε hε
  exact (hn.eventually_ge_atTop n₀).mono fun i hi => hn₀ _ hi _ _ (hℓ i).2.2
end Exclusion
end NormAttainment
end
section
noncomputable section
open Filter Topology
namespace NormAttainment
namespace Exclusion
variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  {N : EquivNorm 𝕜 X} {z : StrongDual 𝕜 (X →L[𝕜] X)} {ρ r d η : ℝ}
  {P : Partition N ρ r d} (F : Families N z P η) {θ s δ γ κ ξ : ℝ}
theorem norm_Y_sub_le (hC : Choice θ s ρ δ γ r κ d η ξ) {ℓ : Lift} (hℓ : F.Valid ℓ) :
    N (F.Y δ γ ℓ - ((P.base ℓ.n).x + F.u ℓ.n ℓ.k)) ≤ (1 + δ) * (r + 3 * Real.sqrt γ) + δ := by
  have hδ := hC.δ_pos.le
  have hA := A_rep_mem (P := P) hδ ℓ.n ℓ.m
  have hA0 := A_rep_nonneg (P := P) hδ ℓ.n ℓ.m
  set A := Param.A N δ (P.rep ℓ.n ℓ.m) with hAdef
  have hk : ℓ.k ∈ F.R ℓ.n := F.Ra_subset _ _ hℓ.2.1
  have heq : F.Y δ γ ℓ - ((P.base ℓ.n).x + F.u ℓ.n ℓ.k) =
      (A : 𝕜) • ((P.rep ℓ.n ℓ.m).x - (P.base ℓ.n).x) +
        ((A : 𝕜) * ((ℓ.sgn γ : ℝ) : 𝕜)) • F.e ℓ.n ℓ.m ℓ.j +
          ((A - 1 : ℝ) : 𝕜) • ((P.base ℓ.n).x + F.u ℓ.n ℓ.k) := by
    simp only [Families.Y, ← hAdef]
    push_cast
    simp only [smul_add, smul_sub, sub_smul, one_smul, mul_smul]
    abel
  rw [heq]
  have h1 : N ((A : 𝕜) • ((P.rep ℓ.n ℓ.m).x - (P.base ℓ.n).x)) ≤ (1 + δ) * r := by
    rw [N.apply_ofReal_smul hA0]
    exact mul_le_mul hA.2 (norm_rep_x_sub_lt hℓ.1).le (N.nonneg _) (by linarith)
  have h2 : N (((A : 𝕜) * ((ℓ.sgn γ : ℝ) : 𝕜)) • F.e ℓ.n ℓ.m ℓ.j) ≤
      (1 + δ) * (3 * Real.sqrt γ) := by
    rw [map_smul_eq_mul, norm_mul, RCLike.norm_ofReal, abs_of_nonneg hA0, norm_sgn]
    have := F.norm_e _ _ _ hℓ.2.2
    have hs := Real.sqrt_nonneg γ
    calc A * Real.sqrt γ * N (F.e ℓ.n ℓ.m ℓ.j) ≤ (1 + δ) * Real.sqrt γ * 3 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hA.2 hs) this (N.nonneg _) (by positivity)
      _ = _ := by ring
  have h3 : N (((A - 1 : ℝ) : 𝕜) • ((P.base ℓ.n).x + F.u ℓ.n ℓ.k)) ≤ δ := by
    rw [N.apply_ofReal_smul (by linarith)]
    have := F.norm_base_add_u _ _ hk
    calc (A - 1) * N ((P.base ℓ.n).x + F.u ℓ.n ℓ.k) ≤ δ * 1 :=
          mul_le_mul (by linarith) this (N.nonneg _) hδ
      _ = δ := mul_one δ
  calc _ ≤ N ((A : 𝕜) • ((P.rep ℓ.n ℓ.m).x - (P.base ℓ.n).x) +
          ((A : 𝕜) * ((ℓ.sgn γ : ℝ) : 𝕜)) • F.e ℓ.n ℓ.m ℓ.j) +
        N (((A - 1 : ℝ) : 𝕜) • ((P.base ℓ.n).x + F.u ℓ.n ℓ.k)) := map_add_le_add N _ _
    _ ≤ N ((A : 𝕜) • ((P.rep ℓ.n ℓ.m).x - (P.base ℓ.n).x)) +
          N (((A : 𝕜) * ((ℓ.sgn γ : ℝ) : 𝕜)) • F.e ℓ.n ℓ.m ℓ.j) +
        N (((A - 1 : ℝ) : 𝕜) • ((P.base ℓ.n).x + F.u ℓ.n ℓ.k)) := by
          gcongr
          exact map_add_le_add N _ _
    _ ≤ _ := by linarith
theorem norm_G_T_Y_le_of_lt (hC : Choice θ s ρ δ γ r κ d η ξ) {c : 𝕜} (hc : ‖c‖ ≤ 1)
    {K : X →L[𝕜] X} {τ : ℝ} (hT : N.opNorm (c • ContinuousLinearMap.id 𝕜 X + K) ≤ τ)
    {ℓ ℓ' : Lift} (hℓ : F.Valid ℓ) (hℓ' : F.Valid ℓ') (hlt : ℓ'.n < ℓ.n) :
    ‖F.G δ γ ℓ' ((c • ContinuousLinearMap.id 𝕜 X + K) (F.Y δ γ ℓ))‖ ≤
      (1 + δ) * ((1 + 11 / 10 * δ) * τ * (1 - ρ) +
        (1 + δ) * (η + 2 * r + 2 / ρ * η + 12 * Real.sqrt γ) +
          3 * Real.sqrt γ * ((1 + 11 / 10 * δ) * τ)) +
      (1 + δ) * ((1 + 11 / 10 * δ) * N (K (F.u ℓ.n ℓ.k))) := by
  set T := c • ContinuousLinearMap.id 𝕜 X + K with hTdef
  set g := F.G δ γ ℓ' with hgdef
  have hδ := hC.δ_pos.le
  have hρ := hC.ρ_pos
  have hγ0 := hC.γ_pos.le
  have hγ1 : γ ≤ 1 := by linarith [γ_le hC, δ_le hC]
  have hτ : 0 ≤ τ := (N.opNorm_nonneg _).trans hT
  have hg : N.dual g ≤ 1 + 11 / 10 * δ := F.dual_G_le hC hℓ'
  have hA := A_rep_mem (P := P) hδ ℓ.n ℓ.m
  have hA' := A_rep_mem (P := P) hδ ℓ'.n ℓ'.m
  have hgood := P.rep_good _ _ hℓ.1
  have hk : ℓ.k ∈ F.R ℓ.n := F.Ra_subset _ _ hℓ.2.1
  have hk' : ℓ'.k ∈ F.R ℓ'.n := F.Ra_subset _ _ hℓ'.2.1
  have hsq := Real.sqrt_nonneg γ
  have h0 := norm_apply_Y_le F hδ γ ℓ (g.comp T)
  simp only [ContinuousLinearMap.comp_apply] at h0
  have h1 : ‖g (T (P.rep ℓ.n ℓ.m).x)‖ ≤ (1 + 11 / 10 * δ) * τ * (1 - ρ) := by
    refine (norm_apply_apply_le N g T _).trans ?_
    have : N.opNorm T * N (P.rep ℓ.n ℓ.m).x ≤ τ * (1 - ρ) :=
      mul_le_mul hT hgood.2.1 (N.nonneg _) hτ
    calc _ ≤ (1 + 11 / 10 * δ) * (τ * (1 - ρ)) :=
          mul_le_mul hg this (mul_nonneg (N.opNorm_nonneg _) (N.nonneg _)) (by linarith)
      _ = _ := by ring
  have h3 : ‖g (T (F.e ℓ.n ℓ.m ℓ.j))‖ ≤ (1 + 11 / 10 * δ) * τ * 3 := by
    refine (norm_apply_apply_le N g T _).trans ?_
    have : N.opNorm T * N (F.e ℓ.n ℓ.m ℓ.j) ≤ τ * 3 :=
      mul_le_mul hT (F.norm_e _ _ _ hℓ.2.2) (N.nonneg _) hτ
    calc _ ≤ (1 + 11 / 10 * δ) * (τ * 3) :=
          mul_le_mul hg this (mul_nonneg (N.opNorm_nonneg _) (N.nonneg _)) (by linarith)
      _ = _ := by ring
  have h2 : ‖g (T (F.u ℓ.n ℓ.k))‖ ≤
      ‖g (F.u ℓ.n ℓ.k)‖ + (1 + 11 / 10 * δ) * N (K (F.u ℓ.n ℓ.k)) := by
    refine (norm_apply_T_le hc K g _).trans (add_le_add le_rfl ?_)
    exact (N.norm_apply_le_dual_mul _ _).trans (mul_le_mul_of_nonneg_right hg (N.nonneg _))
  have h4 : ‖g (F.u ℓ.n ℓ.k)‖ ≤ (1 + δ) * (η + 2 * r + 2 / ρ * η + 12 * Real.sqrt γ) := by
    refine (norm_G_apply_le F hδ γ ℓ' _).trans ?_
    have hf : ‖(P.rep ℓ'.n ℓ'.m).f (F.u ℓ.n ℓ.k)‖ ≤ η + 2 * r := by
      have e1 : (P.rep ℓ'.n ℓ'.m).f (F.u ℓ.n ℓ.k) = (P.base ℓ'.n).f (F.u ℓ.n ℓ.k) +
          ((P.rep ℓ'.n ℓ'.m).f - (P.base ℓ'.n).f) (F.u ℓ.n ℓ.k) := by simp
      rw [e1]
      have i1 := F.base_f_u ℓ.n ℓ.k hk ℓ'.n hlt.le
      have i2 := N.norm_apply_le_dual_mul ((P.rep ℓ'.n ℓ'.m).f - (P.base ℓ'.n).f)
        (F.u ℓ.n ℓ.k)
      have i5 : N.dual ((P.rep ℓ'.n ℓ'.m).f - (P.base ℓ'.n).f) * N (F.u ℓ.n ℓ.k) ≤ r * 2 :=
        mul_le_mul (dual_rep_f_sub_lt hℓ'.1).le (norm_u_le F hk) (N.nonneg _) hC.r_pos.le
      calc _ ≤ _ := norm_add_le _ _
        _ ≤ η + 2 * r := by linarith
    have hv : ‖F.v ℓ'.n ℓ'.k (F.u ℓ.n ℓ.k)‖ ≤ η :=
      F.v_u_ne ℓ.n ℓ.k hk ℓ'.n ℓ'.k hk' (fun h => by simp only [Prod.mk.injEq] at h; omega)
    have he' : ‖F.e' ℓ'.n ℓ'.m ℓ'.j (F.u ℓ.n ℓ.k)‖ ≤ 6 := by
      refine (N.norm_apply_le_dual_mul _ _).trans ?_
      have := mul_le_mul (F.dual_e' _ _ _ hℓ'.2.2) (norm_u_le F hk) (N.nonneg _) (by norm_num)
      linarith
    have i6 : ‖P.β γ ℓ'.n ℓ'.m‖ * ‖F.v ℓ'.n ℓ'.k (F.u ℓ.n ℓ.k)‖ ≤ 2 / ρ * η :=
      mul_le_mul (norm_β_le hρ hγ0 hγ1 hℓ'.1) hv (norm_nonneg _) (by positivity)
    have i7 : Real.sqrt γ * ‖(P.rep ℓ'.n ℓ'.m).c‖ * ‖F.e' ℓ'.n ℓ'.m ℓ'.j (F.u ℓ.n ℓ.k)‖ ≤
        Real.sqrt γ * 2 * 6 :=
      mul_le_mul (mul_le_mul_of_nonneg_left (norm_c_le (P.rep_isParam _ _)) hsq) he'
        (norm_nonneg _) (by positivity)
    exact mul_le_mul hA'.2 (by linarith) (by positivity) (by linarith)
  have i8 := mul_le_mul_of_nonneg_left h3 hsq
  calc _ ≤ _ := h0
    _ ≤ (1 + δ) * ((1 + 11 / 10 * δ) * τ * (1 - ρ) +
          ((1 + δ) * (η + 2 * r + 2 / ρ * η + 12 * Real.sqrt γ) +
            (1 + 11 / 10 * δ) * N (K (F.u ℓ.n ℓ.k))) +
          Real.sqrt γ * ((1 + 11 / 10 * δ) * τ * 3)) :=
        mul_le_mul hA.2 (by linarith) (by positivity) (by linarith)
    _ = _ := by ring
theorem norm_G_T_Y_le_of_gt (hC : Choice θ s ρ δ γ r κ d η ξ) {c : 𝕜} (hc : ‖c‖ ≤ 1)
    {K : X →L[𝕜] X} {τ : ℝ} (hT : N.opNorm (c • ContinuousLinearMap.id 𝕜 X + K) ≤ τ)
    {ℓ ℓ' : Lift} (hℓ : F.Valid ℓ) (hℓ' : F.Valid ℓ') (hgt : ℓ.n < ℓ'.n) :
    ‖F.G δ γ ℓ' ((c • ContinuousLinearMap.id 𝕜 X + K) (F.Y δ γ ℓ))‖ ≤
      (1 + δ) * ((1 - ρ) * (τ * (1 + 11 / 10 * δ)) +
        2 / ρ * ((1 + δ) * (2 * η + 2 * r + 6 * Real.sqrt γ)) +
          6 * Real.sqrt γ * (τ * (1 + 11 / 10 * δ))) +
      (1 + δ) * (2 / ρ * ((1 + 11 / 10 * δ) * N.dual ((F.v ℓ'.n ℓ'.k).comp K))) := by
  set T := c • ContinuousLinearMap.id 𝕜 X + K with hTdef
  set y := F.Y δ γ ℓ with hydef
  have hδ := hC.δ_pos.le
  have hρ := hC.ρ_pos
  have hγ0 := hC.γ_pos.le
  have hγ1 : γ ≤ 1 := by linarith [γ_le hC, δ_le hC]
  have hτ : 0 ≤ τ := (N.opNorm_nonneg _).trans hT
  have hA := A_rep_mem (P := P) hδ ℓ.n ℓ.m
  have hA' := A_rep_mem (P := P) hδ ℓ'.n ℓ'.m
  have hgood' := P.rep_good _ _ hℓ'.1
  have hk : ℓ.k ∈ F.R ℓ.n := F.Ra_subset _ _ hℓ.2.1
  have hk' : ℓ'.k ∈ F.R ℓ'.n := F.Ra_subset _ _ hℓ'.2.1
  have hsq := Real.sqrt_nonneg γ
  have hy : N y ≤ 1 + 11 / 10 * δ := F.norm_Y_le hC hℓ
  have hTy : N (T y) ≤ τ * (1 + 11 / 10 * δ) :=
    (N.le_opNorm T y).trans (mul_le_mul hT hy (N.nonneg _) hτ)
  have h0 := norm_G_apply_le F hδ γ ℓ' (T y)
  have h1 : ‖(P.rep ℓ'.n ℓ'.m).f (T y)‖ ≤ (1 - ρ) * (τ * (1 + 11 / 10 * δ)) :=
    (N.norm_apply_le_dual_mul _ _).trans
      (mul_le_mul hgood'.2.2.1 hTy (N.nonneg _) (by linarith [ρ_le_eighth hC]))
  have h2 : ‖F.v ℓ'.n ℓ'.k (T y)‖ ≤
      ‖F.v ℓ'.n ℓ'.k y‖ + (1 + 11 / 10 * δ) * N.dual ((F.v ℓ'.n ℓ'.k).comp K) := by
    refine (norm_apply_T_le hc K _ y).trans (add_le_add le_rfl ?_)
    have := N.norm_apply_le_dual_mul ((F.v ℓ'.n ℓ'.k).comp K) y
    simp only [ContinuousLinearMap.comp_apply] at this
    calc _ ≤ _ := this
      _ ≤ N.dual ((F.v ℓ'.n ℓ'.k).comp K) * (1 + 11 / 10 * δ) :=
          mul_le_mul_of_nonneg_left hy (N.dual.nonneg _)
      _ = _ := by ring
  have h3 : ‖F.v ℓ'.n ℓ'.k y‖ ≤ (1 + δ) * (2 * η + 2 * r + 6 * Real.sqrt γ) := by
    refine (norm_apply_Y_le F hδ γ ℓ _).trans ?_
    have hx : ‖F.v ℓ'.n ℓ'.k (P.rep ℓ.n ℓ.m).x‖ ≤ η + 2 * r := by
      have e1 : F.v ℓ'.n ℓ'.k (P.rep ℓ.n ℓ.m).x = F.v ℓ'.n ℓ'.k (P.base ℓ.n).x +
          F.v ℓ'.n ℓ'.k ((P.rep ℓ.n ℓ.m).x - (P.base ℓ.n).x) := by
        rw [map_sub]
        ring
      rw [e1]
      have i1 := F.v_base_x ℓ'.n ℓ'.k hk' ℓ.n hgt.le
      have i2 := N.norm_apply_le_dual_mul (F.v ℓ'.n ℓ'.k) ((P.rep ℓ.n ℓ.m).x - (P.base ℓ.n).x)
      have i5 : N.dual (F.v ℓ'.n ℓ'.k) * N ((P.rep ℓ.n ℓ.m).x - (P.base ℓ.n).x) ≤ 2 * r :=
        mul_le_mul (dual_v_le F hk') (norm_rep_x_sub_lt hℓ.1).le (N.nonneg _) (by norm_num)
      calc _ ≤ _ := norm_add_le _ _
        _ ≤ η + 2 * r := by linarith
    have hu : ‖F.v ℓ'.n ℓ'.k (F.u ℓ.n ℓ.k)‖ ≤ η :=
      F.v_u_ne ℓ.n ℓ.k hk ℓ'.n ℓ'.k hk' (fun h => by simp only [Prod.mk.injEq] at h; omega)
    have he : ‖F.v ℓ'.n ℓ'.k (F.e ℓ.n ℓ.m ℓ.j)‖ ≤ 6 := by
      refine (N.norm_apply_le_dual_mul _ _).trans ?_
      have := mul_le_mul (dual_v_le F hk') (F.norm_e _ _ _ hℓ.2.2) (N.nonneg _) (by norm_num)
      linarith
    have i6 := mul_le_mul_of_nonneg_left he hsq
    exact mul_le_mul hA.2 (by linarith) (by positivity) (by linarith)
  have h4 : ‖F.e' ℓ'.n ℓ'.m ℓ'.j (T y)‖ ≤ 3 * (τ * (1 + 11 / 10 * δ)) :=
    (N.norm_apply_le_dual_mul _ _).trans
      (mul_le_mul (F.dual_e' _ _ _ hℓ'.2.2) hTy (N.nonneg _) (by norm_num))
  have i7 : ‖P.β γ ℓ'.n ℓ'.m‖ * ‖F.v ℓ'.n ℓ'.k (T y)‖ ≤
      2 / ρ * ((1 + δ) * (2 * η + 2 * r + 6 * Real.sqrt γ) +
        (1 + 11 / 10 * δ) * N.dual ((F.v ℓ'.n ℓ'.k).comp K)) :=
    mul_le_mul (norm_β_le hρ hγ0 hγ1 hℓ'.1) (by linarith) (norm_nonneg _) (by positivity)
  have i8 : Real.sqrt γ * ‖(P.rep ℓ'.n ℓ'.m).c‖ * ‖F.e' ℓ'.n ℓ'.m ℓ'.j (T y)‖ ≤
      Real.sqrt γ * 2 * (3 * (τ * (1 + 11 / 10 * δ))) :=
    mul_le_mul (mul_le_mul_of_nonneg_left (norm_c_le (P.rep_isParam _ _)) hsq) h4
      (norm_nonneg _) (by positivity)
  calc _ ≤ _ := h0
    _ ≤ (1 + δ) * ((1 - ρ) * (τ * (1 + 11 / 10 * δ)) +
          2 / ρ * ((1 + δ) * (2 * η + 2 * r + 6 * Real.sqrt γ) +
            (1 + 11 / 10 * δ) * N.dual ((F.v ℓ'.n ℓ'.k).comp K)) +
          Real.sqrt γ * 2 * (3 * (τ * (1 + 11 / 10 * δ)))) :=
        mul_le_mul hA'.2 (by linarith) (by positivity) (by linarith)
    _ = _ := by ring
def Kterms (K : X →L[𝕜] X) (ℓ ℓ' : Lift) : ℝ :=
  N (K (F.u ℓ.n ℓ.k)) + N (K (F.e ℓ.n ℓ.m ℓ.j)) + N.dual ((F.v ℓ'.n ℓ'.k).comp K) +
    N.dual ((F.e' ℓ'.n ℓ'.m ℓ'.j).comp K)
theorem Kterms_nonneg (K : X →L[𝕜] X) (ℓ ℓ' : Lift) : 0 ≤ Kterms F K ℓ ℓ' := by
  have := N.nonneg (K (F.u ℓ.n ℓ.k))
  have := N.nonneg (K (F.e ℓ.n ℓ.m ℓ.j))
  have := N.dual.nonneg ((F.v ℓ'.n ℓ'.k).comp K)
  have := N.dual.nonneg ((F.e' ℓ'.n ℓ'.m ℓ'.j).comp K)
  rw [Kterms]
  linarith
theorem tendsto_Kterms {K : X →L[𝕜] X} (hK : IsCompactOperator K) {ℓ ℓ' : ℕ → Lift}
    (hℓ : ∀ i, F.Valid (ℓ i)) (hℓ' : ∀ i, F.Valid (ℓ' i))
    (hn : Tendsto (fun i => (ℓ i).n) atTop atTop) (hn' : Tendsto (fun i => (ℓ' i).n) atTop atTop) :
    Tendsto (fun i => Kterms F K (ℓ i) (ℓ' i)) atTop (𝓝 0) := by
  obtain ⟨h1, h2, -, -⟩ := F.tendsto_K_terms hK hℓ hn
  obtain ⟨-, -, h3, h4⟩ := F.tendsto_K_terms hK hℓ' hn'
  have := ((h1.add h2).add h3).add h4
  simp only [add_zero] at this
  exact this
theorem coef_self (γ : ℝ) (ℓ : Lift) : ℓ.coef γ ℓ = 1 := by
  simp [Lift.coef]
theorem abs_coef_le_of_ne {γ : ℝ} (hγ : 0 ≤ γ) {ℓ ℓ' : Lift} (hk : ℓ.k ≠ ℓ'.k) :
    |ℓ.coef γ ℓ'| ≤ γ := by
  rw [Lift.coef, ite_eq_right hk, zero_add]
  split_ifs <;> simp [abs_of_nonneg hγ, hγ]
theorem coef_mem_of_ne {γ : ℝ} (hγ : 0 ≤ γ) {ℓ ℓ' : Lift} (hn : ℓ.n = ℓ'.n) (hk : ℓ.k = ℓ'.k)
    (hne : ℓ ≠ ℓ') : 1 - 2 * γ ≤ ℓ.coef γ ℓ' ∧ ℓ.coef γ ℓ' ≤ 1 - γ := by
  rw [Lift.coef, ite_eq_left hk]
  by_cases hmj : ℓ.m = ℓ'.m ∧ ℓ.j = ℓ'.j
  · rw [ite_eq_left hmj]
    have hσ : ℓ.σ ≠ ℓ'.σ := by
      intro hσ
      apply hne
      obtain ⟨n, m, k, j, σ⟩ := ℓ
      obtain ⟨n', m', k', j', σ'⟩ := ℓ'
      simp only at hn hk hmj hσ
      obtain ⟨rfl, rfl⟩ := hmj
      subst hn hk hσ
      rfl
    rw [ite_eq_right hσ]
    constructor <;> linarith
  · rw [ite_eq_right hmj]
    constructor <;> linarith
theorem norm_G_T_Y_le_of_compare (hC : Choice θ s ρ δ γ r κ d η ξ)
    (hz1 : z (ContinuousLinearMap.id 𝕜 X) = 1)
    (hzK : ∀ K : X →L[𝕜] X, IsCompactOperator K → z K = 0) {ℓ ℓ' : Lift} (hℓ : F.Valid ℓ)
    (hℓ' : F.Valid ℓ') (hn : ℓ.n = ℓ'.n) {c : 𝕜} {K : X →L[𝕜] X} (hK : IsCompactOperator K)
    (hc : ‖c‖ ≤ 1) (hT : N.opNorm (c • ContinuousLinearMap.id 𝕜 X + K) ≤ 2) {p : Param 𝕜 X}
    (hp : p = P.rep ℓ.n ℓ.m ∨ p = P.rep ℓ'.n ℓ'.m) :
    ‖F.G δ γ ℓ' ((c • ContinuousLinearMap.id 𝕜 X + K) (F.Y δ γ ℓ))‖ ≤
      Param.A N δ (P.rep ℓ.n ℓ.m) * Param.A N δ (P.rep ℓ'.n ℓ'.m) *
        (|ℓ.coef γ ℓ'| * ‖p.W z (c • ContinuousLinearMap.id 𝕜 X + K)‖ +
          |1 - ℓ.coef γ ℓ'| * ‖p.f ((c • ContinuousLinearMap.id 𝕜 X + K) p.x)‖) +
      Param.A N δ (P.rep ℓ.n ℓ.m) * Param.A N δ (P.rep ℓ'.n ℓ'.m) *
        (14 * η / ρ + (if ℓ.m = ℓ'.m then 0 else 21 * r / ρ) + 10 / ρ * Kterms F K ℓ ℓ') := by
  have hδ := hC.δ_pos.le
  have hAA : 0 ≤ Param.A N δ (P.rep ℓ.n ℓ.m) * Param.A N δ (P.rep ℓ'.n ℓ'.m) :=
    mul_nonneg (A_rep_nonneg hδ _ _) (A_rep_nonneg hδ _ _)
  have h := F.compare hC hz1 hzK hℓ hℓ' hn hK hc hT hp
  refine (norm_le_insert' _ _).trans (add_le_add ?_ h)
  rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg hAA]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (le_of_eq ?_)) hAA
  rw [norm_mul, norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal]
omit F in
theorem ite_le (hC : Choice θ s ρ δ γ r κ d η ξ) (P : Prop) [Decidable P] :
    0 ≤ (if P then (0 : ℝ) else 21 * r / ρ) ∧ (if P then (0 : ℝ) else 21 * r / ρ) ≤ 21 * r / ρ := by
  have := hC.r_pos
  have := hC.ρ_pos
  have h : 0 ≤ 21 * r / ρ := by positivity
  split_ifs
  · exact ⟨le_rfl, h⟩
  · exact ⟨h, le_rfl⟩
omit F in
theorem norm_f_T_x_le (hC : Choice θ s ρ δ γ r κ d η ξ) {T : X →L[𝕜] X} {τ : ℝ}
    (hT : N.opNorm T ≤ τ) {p : Param 𝕜 X} (hp : p.IsGood N ρ) :
    ‖p.f (T p.x)‖ ≤ (1 - ρ) ^ 2 * τ := by
  have hτ0 : 0 ≤ τ := (N.opNorm_nonneg _).trans hT
  refine (norm_apply_apply_le N _ T _).trans ?_
  have h1 : N.opNorm T * N p.x ≤ τ * (1 - ρ) := mul_le_mul hT hp.2.1 (N.nonneg _) hτ0
  have h2 := mul_le_mul hp.2.2.1 h1 (mul_nonneg (N.opNorm_nonneg _) (N.nonneg _))
    (by linarith [ρ_le_eighth hC])
  calc _ ≤ (1 - ρ) * (τ * (1 - ρ)) := h2
    _ = _ := by ring
theorem norm_G_T_Y_le_of_ne (hC : Choice θ s ρ δ γ r κ d η ξ)
    (hz1 : z (ContinuousLinearMap.id 𝕜 X) = 1)
    (hzK : ∀ K : X →L[𝕜] X, IsCompactOperator K → z K = 0)
    (hzN : ∀ T : X →L[𝕜] X, ‖z T‖ ≤ N.opNorm T) {ℓ ℓ' : Lift} (hℓ : F.Valid ℓ)
    (hℓ' : F.Valid ℓ') (hn : ℓ.n = ℓ'.n) (hk : ℓ.k ≠ ℓ'.k) {c : 𝕜} {K : X →L[𝕜] X}
    (hK : IsCompactOperator K) (hc : ‖c‖ ≤ 1) {τ : ℝ}
    (hT : N.opNorm (c • ContinuousLinearMap.id 𝕜 X + K) ≤ τ) (hτ : τ ≤ 2) :
    ‖F.G δ γ ℓ' ((c • ContinuousLinearMap.id 𝕜 X + K) (F.Y δ γ ℓ))‖ ≤
      (1 + δ) ^ 2 * (3 * γ * τ + (1 + γ) * (1 - ρ) ^ 2 * τ + 14 * η / ρ + 21 * r / ρ) +
      (1 + δ) ^ 2 * (10 / ρ * Kterms F K ℓ ℓ') := by
  have hδ := hC.δ_pos.le
  have hρ := hC.ρ_pos
  have hγ0 := hC.γ_pos.le
  have hτ0 : 0 ≤ τ := (N.opNorm_nonneg _).trans hT
  have h := norm_G_T_Y_le_of_compare F hC hz1 hzK hℓ hℓ' hn hK hc (hT.trans hτ)
    (p := P.rep ℓ.n ℓ.m) (Or.inl rfl)
  have hA := A_rep_mem (P := P) hδ ℓ.n ℓ.m
  have hA' := A_rep_mem (P := P) hδ ℓ'.n ℓ'.m
  have hAA : Param.A N δ (P.rep ℓ.n ℓ.m) * Param.A N δ (P.rep ℓ'.n ℓ'.m) ≤ (1 + δ) ^ 2 := by
    rw [sq]
    exact mul_le_mul hA.2 hA'.2 (by linarith) (by linarith)
  have hcoef := abs_coef_le_of_ne hγ0 hk (ℓ := ℓ) (ℓ' := ℓ')
  have h1coef : |1 - ℓ.coef γ ℓ'| ≤ 1 + γ := by
    rw [abs_le] at hcoef ⊢
    constructor <;> linarith
  have hW := (norm_W_le hzN (P.rep_isParam ℓ.n ℓ.m) (c • ContinuousLinearMap.id 𝕜 X + K)).trans
    (mul_le_mul_of_nonneg_left hT (by norm_num : (0 : ℝ) ≤ 3))
  have hf := norm_f_T_x_le hC hT (P.rep_good _ _ hℓ.1)
  have i1 := mul_le_mul hcoef hW (norm_nonneg _) hγ0
  have i2 := mul_le_mul h1coef hf (norm_nonneg _) (by linarith)
  have i3 := mul_le_mul hAA (add_le_add i1 i2) (by positivity) (by positivity)
  have hite := ite_le hC (ℓ.m = ℓ'.m)
  have hKt := Kterms_nonneg F K ℓ ℓ'
  have i4 := mul_le_mul hAA
    (by linarith : 14 * η / ρ + (if ℓ.m = ℓ'.m then 0 else 21 * r / ρ) +
      10 / ρ * Kterms F K ℓ ℓ' ≤ 14 * η / ρ + 21 * r / ρ + 10 / ρ * Kterms F K ℓ ℓ')
    (by
      have h14 : 0 ≤ 14 * η / ρ := by have := hC.η_pos; positivity
      have h10 : 0 ≤ 10 / ρ * Kterms F K ℓ ℓ' := mul_nonneg (by positivity) hKt
      linarith [hite.1]) (by positivity)
  calc _ ≤ _ := h
    _ ≤ _ := add_le_add i3 i4
    _ = _ := by ring
theorem norm_G_T_Y_le_of_pos (hC : Choice θ s ρ δ γ r κ d η ξ)
    (hz1 : z (ContinuousLinearMap.id 𝕜 X) = 1)
    (hzK : ∀ K : X →L[𝕜] X, IsCompactOperator K → z K = 0)
    (hzN : ∀ T : X →L[𝕜] X, ‖z T‖ ≤ N.opNorm T) {ℓ ℓ' : Lift} (hℓ : F.Valid ℓ)
    (hℓ' : F.Valid ℓ') (hn : ℓ.n = ℓ'.n) (hk : ℓ.k = ℓ'.k) (hne : ℓ ≠ ℓ') {c : 𝕜}
    {K : X →L[𝕜] X} (hK : IsCompactOperator K) (hc : ‖c‖ ≤ 1)
    (hT : N.opNorm (c • ContinuousLinearMap.id 𝕜 X + K) ≤
      (1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ))
    (hT' : (F.newNorm δ γ).opNorm (c • ContinuousLinearMap.id 𝕜 X + K) ≤ Real.exp (2 * ξ)) :
    ‖F.G δ γ ℓ' ((c • ContinuousLinearMap.id 𝕜 X + K) (F.Y δ γ ℓ))‖ ≤
      Real.exp (2 * ξ) - γ * ρ + (1 + δ) ^ 2 * ((6 * η / ρ + 3 * d) *
        ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) + Real.exp (2 * ξ))) +
      (1 + δ) ^ 2 * (14 * η / ρ + 21 * r / ρ) + (1 + δ) ^ 2 * (10 / ρ * Kterms F K ℓ ℓ') := by
  have hδ := hC.δ_pos.le
  have hρ := hC.ρ_pos
  have hγ0 := hC.γ_pos.le
  have hγ1 := γ_le hC
  have hδ1 := δ_le hC
  have hE0 := (Real.exp_pos (2 * ξ)).le
  have hτ0 : 0 ≤ (1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) := by positivity
  have hτ2 : (1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) ≤ 2 := by
    have := τ_le hC
    linarith
  obtain ⟨ht1, ht2⟩ := coef_mem_of_ne hγ0 hn hk hne
  obtain ⟨p, hp, hpA⟩ : ∃ p, (p = P.rep ℓ.n ℓ.m ∨ p = P.rep ℓ'.n ℓ'.m) ∧
      Param.A N δ (P.rep ℓ.n ℓ.m) * Param.A N δ (P.rep ℓ'.n ℓ'.m) ≤ Param.A N δ p ^ 2 := by
    have h0 := A_rep_nonneg (P := P) hδ ℓ.n ℓ.m
    have h0' := A_rep_nonneg (P := P) hδ ℓ'.n ℓ'.m
    rcases le_total (Param.A N δ (P.rep ℓ'.n ℓ'.m)) (Param.A N δ (P.rep ℓ.n ℓ.m)) with h | h
    · exact ⟨_, Or.inl rfl, by rw [sq]; exact mul_le_mul_of_nonneg_left h h0⟩
    · exact ⟨_, Or.inr rfl, by rw [sq]; exact mul_le_mul_of_nonneg_right h h0'⟩
  have hpgood : p.IsGood N ρ := by
    rcases hp with rfl | rfl
    · exact P.rep_good _ _ hℓ.1
    · exact P.rep_good _ _ hℓ'.1
  have hpA' : 1 + 9 / 10 * δ ≤ Param.A N δ p ∧ Param.A N δ p ≤ 1 + δ := by
    rcases hp with rfl | rfl <;> exact A_rep_mem hδ _ _
  have hA2 : Param.A N δ p ^ 2 ≤ (1 + δ) ^ 2 := pow_le_pow_left₀ (by linarith) hpA'.2 2
  have hA20 : 0 < Param.A N δ p ^ 2 := by
    have : 0 < Param.A N δ p := by linarith
    positivity
  have h := norm_G_T_Y_le_of_compare F hC hz1 hzK hℓ hℓ' hn hK hc (hT.trans hτ2) hp
  rw [abs_of_nonneg (by linarith : 0 ≤ ℓ.coef γ ℓ'),
    abs_of_nonneg (by linarith : 0 ≤ 1 - ℓ.coef γ ℓ')] at h
  have hW := F.gain hC hzN (F.newNorm δ γ) (fun ℓ hℓ => F.newNorm_Y_le_one hC hℓ)
    (fun ℓ hℓ => F.dual_newNorm_G_le_one hC hℓ) hpgood (c • ContinuousLinearMap.id 𝕜 X + K)
  have herr0 : 0 ≤ 6 * η / ρ + 3 * d := by
    have := hC.η_pos
    have := hC.d_pos
    positivity
  have hW' : Param.A N δ p ^ 2 * ‖p.W z (c • ContinuousLinearMap.id 𝕜 X + K)‖ ≤
      Real.exp (2 * ξ) + (1 + δ) ^ 2 * ((6 * η / ρ + 3 * d) *
        ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) + Real.exp (2 * ξ))) := by
    have i1 : (Param.A N δ p ^ 2)⁻¹ * (F.newNorm δ γ).opNorm (c • ContinuousLinearMap.id 𝕜 X + K) ≤
        (Param.A N δ p ^ 2)⁻¹ * Real.exp (2 * ξ) :=
      mul_le_mul_of_nonneg_left hT' (inv_nonneg.2 hA20.le)
    have i2 : (6 * η / ρ + 3 * d) * (N.opNorm (c • ContinuousLinearMap.id 𝕜 X + K) +
        (F.newNorm δ γ).opNorm (c • ContinuousLinearMap.id 𝕜 X + K)) ≤
        (6 * η / ρ + 3 * d) * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) + Real.exp (2 * ξ)) :=
      mul_le_mul_of_nonneg_left (add_le_add hT hT') herr0
    have i3 := mul_le_mul_of_nonneg_left (hW.trans (add_le_add i1 i2)) hA20.le
    have i4 : Param.A N δ p ^ 2 * ((Param.A N δ p ^ 2)⁻¹ * Real.exp (2 * ξ)) =
        Real.exp (2 * ξ) := by
      rw [← mul_assoc, mul_inv_cancel₀ hA20.ne', one_mul]
    have i5 := mul_le_mul_of_nonneg_right hA2 (mul_nonneg herr0 (by positivity :
      (0 : ℝ) ≤ (1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) + Real.exp (2 * ξ)))
    rw [mul_add, i4] at i3
    linarith
  have hf := norm_f_T_x_le hC hT hpgood
  set t := ℓ.coef γ ℓ' with htdef
  have hAA0 : 0 ≤ Param.A N δ (P.rep ℓ.n ℓ.m) * Param.A N δ (P.rep ℓ'.n ℓ'.m) :=
    mul_nonneg (A_rep_nonneg hδ _ _) (A_rep_nonneg hδ _ _)
  have hAA := hpA.trans hA2
  have j1 : Param.A N δ (P.rep ℓ.n ℓ.m) * Param.A N δ (P.rep ℓ'.n ℓ'.m) *
      (t * ‖p.W z (c • ContinuousLinearMap.id 𝕜 X + K)‖) ≤
      t * (Real.exp (2 * ξ) + (1 + δ) ^ 2 * ((6 * η / ρ + 3 * d) *
        ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) + Real.exp (2 * ξ)))) := by
    have := mul_le_mul_of_nonneg_right hpA
      (norm_nonneg (p.W z (c • ContinuousLinearMap.id 𝕜 X + K)))
    have := mul_le_mul_of_nonneg_left (this.trans hW') (by linarith : 0 ≤ t)
    calc _ = t * (Param.A N δ (P.rep ℓ.n ℓ.m) * Param.A N δ (P.rep ℓ'.n ℓ'.m) *
          ‖p.W z (c • ContinuousLinearMap.id 𝕜 X + K)‖) := by ring
      _ ≤ _ := this
  have j2 : Param.A N δ (P.rep ℓ.n ℓ.m) * Param.A N δ (P.rep ℓ'.n ℓ'.m) *
      ((1 - t) * ‖p.f ((c • ContinuousLinearMap.id 𝕜 X + K) p.x)‖) ≤
      (1 - t) * ((1 + δ) ^ 2 * ((1 - ρ) ^ 2 * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ)))) := by
    have := mul_le_mul hAA hf (norm_nonneg _) (by positivity)
    have := mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ 1 - t)
    calc _ = (1 - t) * (Param.A N δ (P.rep ℓ.n ℓ.m) * Param.A N δ (P.rep ℓ'.n ℓ'.m) *
          ‖p.f ((c • ContinuousLinearMap.id 𝕜 X + K) p.x)‖) := by ring
      _ ≤ _ := this
  have hite := ite_le hC (ℓ.m = ℓ'.m)
  have hKt := Kterms_nonneg F K ℓ ℓ'
  have j3 := mul_le_mul hAA
    (by linarith : 14 * η / ρ + (if ℓ.m = ℓ'.m then 0 else 21 * r / ρ) +
      10 / ρ * Kterms F K ℓ ℓ' ≤ 14 * η / ρ + 21 * r / ρ + 10 / ρ * Kterms F K ℓ ℓ')
    (by
      have h14 : 0 ≤ 14 * η / ρ := by have := hC.η_pos; positivity
      have h10 : 0 ≤ 10 / ρ * Kterms F K ℓ ℓ' := mul_nonneg (by positivity) hKt
      linarith [hite.1]) (by positivity)
  have hpos := pos_le hC ht1 ht2
  have j4 : Param.A N δ (P.rep ℓ.n ℓ.m) * Param.A N δ (P.rep ℓ'.n ℓ'.m) *
      (t * ‖p.W z (c • ContinuousLinearMap.id 𝕜 X + K)‖ +
        (1 - t) * ‖p.f ((c • ContinuousLinearMap.id 𝕜 X + K) p.x)‖) =
      Param.A N δ (P.rep ℓ.n ℓ.m) * Param.A N δ (P.rep ℓ'.n ℓ'.m) *
        (t * ‖p.W z (c • ContinuousLinearMap.id 𝕜 X + K)‖) +
      Param.A N δ (P.rep ℓ.n ℓ.m) * Param.A N δ (P.rep ℓ'.n ℓ'.m) *
        ((1 - t) * ‖p.f ((c • ContinuousLinearMap.id 𝕜 X + K) p.x)‖) := by ring
  have j5 : (1 + δ) ^ 2 * (14 * η / ρ + 21 * r / ρ + 10 / ρ * Kterms F K ℓ ℓ') =
      (1 + δ) ^ 2 * (14 * η / ρ + 21 * r / ρ) + (1 + δ) ^ 2 * (10 / ρ * Kterms F K ℓ ℓ') := by
    ring
  linarith
theorem norm_G_T_Y_le_of_eq (hC : Choice θ s ρ δ γ r κ d η ξ)
    (hz1 : z (ContinuousLinearMap.id 𝕜 X) = 1)
    (hzK : ∀ K : X →L[𝕜] X, IsCompactOperator K → z K = 0) {ℓ : Lift} (hℓ : F.Valid ℓ)
    {c : 𝕜} {K : X →L[𝕜] X} (hK : IsCompactOperator K) (hc : ‖c‖ ≤ 1)
    (hT : N.opNorm (c • ContinuousLinearMap.id 𝕜 X + K) ≤ 2) :
    ‖F.G δ γ ℓ ((c • ContinuousLinearMap.id 𝕜 X + K) (F.Y δ γ ℓ))‖ ≤
      Param.A N δ (P.rep ℓ.n ℓ.m) ^ 2 *
          ‖(P.rep ℓ.n ℓ.m).W z (c • ContinuousLinearMap.id 𝕜 X + K)‖ +
        Param.A N δ (P.rep ℓ.n ℓ.m) ^ 2 * (14 * η / ρ + 10 / ρ * Kterms F K ℓ ℓ) := by
  have h := norm_G_T_Y_le_of_compare F hC hz1 hzK hℓ hℓ rfl hK hc hT
    (p := P.rep ℓ.n ℓ.m) (Or.inl rfl)
  rw [coef_self, abs_one, sub_self, abs_zero, ite_eq_left rfl] at h
  calc _ ≤ _ := h
    _ = _ := by ring
theorem conv_comp {p : ℕ → Param 𝕜 X} {q : Param 𝕜 X} (h : Param.Conv p q) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) : Param.Conv (p ∘ φ) q :=
  ⟨h.1.comp_strictMono hφ, h.2.1.comp_strictMono hφ, h.2.2.comp hφ.tendsto_atTop⟩
theorem conv_shift {p : ℕ → Param 𝕜 X} {q : Param 𝕜 X} (h : Param.Conv p q) (k : ℕ) :
    Param.Conv (fun i => p (i + k)) q :=
  ⟨h.1.shift k, h.2.1.shift k, (tendsto_add_atTop_iff_nat k).2 h.2.2⟩
end Exclusion
end NormAttainment
end
section
noncomputable section
open Filter Topology
namespace NormAttainment
variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  {H : Type*} [NormedAddCommGroup H] [NormedSpace 𝕜 H]
theorem EquivNorm.opNorm_le_mul_of_le {N M : EquivNorm 𝕜 X} {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (h₁ : ∀ x, N x ≤ a * M x) (h₂ : ∀ x, M x ≤ b * N x) (T : X →L[𝕜] X) :
    N.opNorm T ≤ a * b * M.opNorm T := by
  refine N.opNorm_le (mul_nonneg (mul_nonneg ha hb) (M.opNorm_nonneg T)) fun x => ?_
  calc N (T x) ≤ a * M (T x) := h₁ _
    _ ≤ a * (M.opNorm T * M x) := mul_le_mul_of_nonneg_left (M.le_opNorm T x) ha
    _ ≤ a * (M.opNorm T * (b * N x)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h₂ x) (M.opNorm_nonneg T)) ha
    _ = a * b * M.opNorm T * N x := by ring
def Large (ξ : ℝ) (T : X →L[𝕜] X) (y : ℕ → X) (g : ℕ → StrongDual 𝕜 X) : Prop :=
  ∀ ε > 0, ∀ᶠ i in atTop, Real.exp (-(2 * ξ)) - ε ≤ ‖g i (T (y i))‖
theorem Large.comp {ξ : ℝ} {T : X →L[𝕜] X} {y : ℕ → X} {g : ℕ → StrongDual 𝕜 X}
    (h : Large ξ T y g) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    Large ξ T (y ∘ φ) (g ∘ φ) := fun ε hε => hφ.eventually (h ε hε)
structure BadOp (J : X →L[𝕜] H) (b a₀ δ ξ : ℝ) (N N' : EquivNorm 𝕜 X) (c : 𝕜)
    (K : X →L[𝕜] X) : Prop where
  compact : IsCompactOperator K
  norm_c : ‖c‖ ≤ 1 - 4 * b
  sep : SepCond J b a₀ c K
  opNorm_new : N'.opNorm (c • ContinuousLinearMap.id 𝕜 X + K) ≤ Real.exp (2 * ξ)
  opNorm_old :
    N.opNorm (c • ContinuousLinearMap.id 𝕜 X + K) ≤ (1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ)
structure Standing {N : EquivNorm 𝕜 X} {z : StrongDual 𝕜 (X →L[𝕜] X)} {ρ r d η : ℝ}
    {P : Partition N ρ r d} (F : Families N z P η) (J : X →L[𝕜] H)
    (b a₀ θ s δ γ κ ξ : ℝ) : Prop where
  reflexive : IsReflexive 𝕜 X
  scalarPlusCompact : IsScalarPlusCompact 𝕜 X
  choice : Choice θ s ρ δ γ r κ d η ξ
  z_id : z (ContinuousLinearMap.id 𝕜 X) = 1
  z_compact : ∀ K : X →L[𝕜] X, IsCompactOperator K → z K = 0
  norm_z_le : ∀ T : X →L[𝕜] X, ‖z T‖ ≤ N.opNorm T
  test₁ : LocalTest₁ N b θ s
  test₂ : LocalTest₂ N J z b a₀ θ s ρ
  drop : Drop N r κ
structure NewCase {N : EquivNorm 𝕜 X} {z : StrongDual 𝕜 (X →L[𝕜] X)} {ρ r d η : ℝ}
    {P : Partition N ρ r d} (F : Families N z P η) (θ δ γ ξ : ℝ) (T : X →L[𝕜] X)
    (ℓ ℓ' : ℕ → Lift) : Prop where
  valid : ∀ i, F.Valid (ℓ i)
  valid' : ∀ i, F.Valid (ℓ' i)
  weak : ∃ y₀, WeakTendsto 𝕜 (fun i => F.Y δ γ (ℓ i)) y₀ ∧ N y₀ ≤ 1 - 3 * θ
  large : Large ξ T (fun i => F.Y δ γ (ℓ i)) (fun i => F.G δ γ (ℓ' i))
section
variable {N : EquivNorm 𝕜 X} {z : StrongDual 𝕜 (X →L[𝕜] X)} {ρ r d η : ℝ}
  {P : Partition N ρ r d} {F : Families N z P η} {J : X →L[𝕜] H}
  {b a₀ θ s δ γ κ ξ : ℝ}
theorem NewCase.comp {T : X →L[𝕜] X} {ℓ ℓ' : ℕ → Lift} (h : NewCase F θ δ γ ξ T ℓ ℓ')
    {φ : ℕ → ℕ} (hφ : StrictMono φ) : NewCase F θ δ γ ξ T (ℓ ∘ φ) (ℓ' ∘ φ) := by
  obtain ⟨hv, hv', ⟨y₀, hy, hy₀⟩, hL⟩ := h
  exact ⟨fun i => hv _, fun i => hv' _, ⟨y₀, hy.comp_strictMono hφ, hy₀⟩,
    hL.comp hφ.tendsto_atTop⟩
theorem BadOp.of_isBadFor (hC : Choice θ s ρ δ γ r κ d η ξ) {M : EquivNorm 𝕜 X}
    (hM : dist M (F.newNorm δ γ) < ξ) {c : 𝕜} {K : X →L[𝕜] X}
    (hbad : M.IsBadFor J b a₀ c K) : BadOp J b a₀ δ ξ N (F.newNorm δ γ) c K := by
  have hnew : (F.newNorm δ γ).opNorm (c • ContinuousLinearMap.id 𝕜 X + K) ≤
      Real.exp (2 * ξ) := by
    have := EquivNorm.opNorm_le_mul_of_le (N := F.newNorm δ γ) (M := M)
      (Real.exp_pos ξ).le (Real.exp_pos ξ).le (fun x => EquivNorm.le_exp_mul_of_dist_lt' hM x)
      (fun x => EquivNorm.le_exp_mul_of_dist_lt hM x) (c • ContinuousLinearMap.id 𝕜 X + K)
    rw [hbad.opNorm_eq, mul_one, ← Real.exp_add] at this
    rwa [two_mul]
  refine ⟨hbad.isCompactOperator, hbad.norm_le, hbad.sep, hnew, ?_⟩
  have hC1 := hC.one_le_C
  have := EquivNorm.opNorm_le_mul_of_le (N := N) (M := F.newNorm δ γ) (by linarith)
    (by linarith) (F.le_newNorm hC) (F.newNorm_le hC) (c • ContinuousLinearMap.id 𝕜 X + K)
  calc _ ≤ _ := this
    _ ≤ (1 + 11 / 10 * δ) * (1 + 11 / 10 * δ) * Real.exp (2 * ξ) :=
        mul_le_mul_of_nonneg_left hnew (by nlinarith)
    _ = _ := by ring
theorem Large.false_of_le {ξ : ℝ} {T : X →L[𝕜] X} {y : ℕ → X} {g : ℕ → StrongDual 𝕜 X}
    (hL : Large ξ T y g) {B : ℝ} (hB : B < Real.exp (-(2 * ξ))) {a : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝 0)) (hle : ∀ᶠ i in atTop, ‖g i (T (y i))‖ ≤ B + a i) : False := by
  have hε : 0 < (Real.exp (-(2 * ξ)) - B) / 2 := by linarith
  obtain ⟨i, h1, h2, h3⟩ := ((hL _ hε).and (hle.and (ha.eventually (gt_mem_nhds hε)))).exists
  linarith
theorem Large.false_of_forall_le {ξ : ℝ} {T : X →L[𝕜] X} {y : ℕ → X}
    {g : ℕ → StrongDual 𝕜 X} (hL : Large ξ T y g) {B : ℝ} (hB : B < Real.exp (-(2 * ξ)))
    (hle : ∀ i, ‖g i (T (y i))‖ ≤ B) : False :=
  hL.false_of_le hB (a := fun _ => 0) tendsto_const_nhds
    (Eventually.of_forall fun i => by simpa using hle i)
theorem NewCase.extract {T : X →L[𝕜] X} {ℓ ℓ' : ℕ → Lift} (h : NewCase F θ δ γ ξ T ℓ ℓ')
    {p : ℕ → Prop} (hp : ∃ᶠ i in atTop, p i) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ i, p (φ i)) ∧ NewCase F θ δ γ ξ T (ℓ ∘ φ) (ℓ' ∘ φ) := by
  obtain ⟨φ, hφ, hpφ⟩ := Filter.extraction_of_frequently_atTop hp
  exact ⟨φ, hφ, hpφ, h.comp hφ⟩
theorem Standing.b_pos (hS : Standing F J b a₀ θ s δ γ κ ξ) : 0 < b := by
  have hC := hS.choice
  by_contra hb
  push Not at hb
  obtain ⟨x, hx⟩ : ∃ x : X, x ≠ 0 := by
    by_contra h
    push Not at h
    have h0 : ContinuousLinearMap.id 𝕜 X = 0 := ContinuousLinearMap.ext fun x => by simp [h x]
    have h1 := hS.z_id
    rw [h0, map_zero] at h1
    exact zero_ne_one h1
  have hNx := N.pos_of_ne_zero hx
  have hNy : N ((((N x)⁻¹ : ℝ) : 𝕜) • x) = 1 := by
    rw [N.apply_ofReal_smul (inv_nonneg.2 hNx.le), inv_mul_cancel₀ hNx.ne']
  have hy0 : (((N x)⁻¹ : ℝ) : 𝕜) • x ≠ 0 := fun h => by
    rw [h, map_zero] at hNy
    exact zero_ne_one hNy
  obtain ⟨f, hf, hfy⟩ := N.exists_dual_eq_one hy0
  have hT : ∀ v : X, ((1 : 𝕜) • ContinuousLinearMap.id 𝕜 X + 0) v = v := fun v => by simp
  have hev : ∀ _ : ℕ, 1 - s ≤
      ‖f (((1 : 𝕜) • ContinuousLinearMap.id 𝕜 X + 0) ((((N x)⁻¹ : ℝ) : 𝕜) • x))‖ := fun _ => by
    rw [hT, hfy, hNy, RCLike.ofReal_one, norm_one]
    linarith [hC.s_pos]
  have h := hS.test₁ 1 0 isCompactOperator_zero (by simp)
    ((N.opNorm_le zero_le_one fun v => by rw [hT, one_mul]).trans (by linarith [hC.s_pos]))
    (fun _ => (((N x)⁻¹ : ℝ) : 𝕜) • x) (fun _ => f) ((((N x)⁻¹ : ℝ) : 𝕜) • x) f
    (fun _ => hNy.le) (fun _ => hf.le) (WeakTendsto.const _) (WeakStarTendsto.const f)
    (by rw [hf]; linarith) hev
  rw [hNy] at h
  linarith [hC.θ_pos]
theorem Standing.norm_c_le_one (hS : Standing F J b a₀ θ s δ γ κ ξ) {c : 𝕜} {K : X →L[𝕜] X}
    (hB : BadOp J b a₀ δ ξ N (F.newNorm δ γ) c K) : ‖c‖ ≤ 1 := by
  have := hS.b_pos
  have := hB.norm_c
  linarith
theorem Standing.τ_le_two (hS : Standing F J b a₀ θ s δ γ κ ξ) :
    (1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) ≤ 2 := by
  have := Exclusion.τ_le hS.choice
  have := Exclusion.δ_le hS.choice
  linarith
theorem Standing.opNorm_le_one_add (hS : Standing F J b a₀ θ s δ γ κ ξ) {c : 𝕜}
    {K : X →L[𝕜] X} (hB : BadOp J b a₀ δ ξ N (F.newNorm δ γ) c K) :
    N.opNorm (c • ContinuousLinearMap.id 𝕜 X + K) ≤ 1 + s :=
  hB.opNorm_old.trans (Exclusion.τ_le_one_add hS.choice)
theorem Standing.exists_selection [TopologicalSpace.SeparableSpace X]
    (hS : Standing F J b a₀ θ s δ γ κ ξ) {M : EquivNorm 𝕜 X} (hM : dist M (F.newNorm δ γ) < ξ)
    {c : 𝕜} {K : X →L[𝕜] X} (hbad : M.IsBadFor J b a₀ c K) :
    ∃ (y : ℕ → X) (g : ℕ → StrongDual 𝕜 X) (y₀ : X),
      (∀ i, (N (y i) ≤ 1 ∧ ∀ h ∈ F.V δ γ, ‖h (y i)‖ ≤ 1) ∨ y i ∈ F.U δ γ) ∧
      (∀ i, N.dual (g i) ≤ 1 ∨ g i ∈ F.V δ γ) ∧ WeakTendsto 𝕜 y y₀ ∧ N y₀ ≤ 1 - 3 * θ ∧
      Large ξ (c • ContinuousLinearMap.id 𝕜 X + K) y g := by
  have hC := hS.choice
  have hB := BadOp.of_isBadFor (F := F) hC hM hbad
  have hc := hS.norm_c_le_one hB
  have hb := hS.b_pos
  have hC1 := hC.one_le_C
  have hCpos : 0 < 1 + 11 / 10 * δ := by linarith
  have heξ := Real.exp_pos ξ
  have hN'M : ∀ f, (F.newNorm δ γ).dual f ≤ Real.exp ξ * M.dual f := fun f =>
    EquivNorm.dual_le_of_le heξ.le (fun x => EquivNorm.le_exp_mul_of_dist_lt hM x) f
  have hMN' : ∀ f, M.dual f ≤ Real.exp ξ * (F.newNorm δ γ).dual f := fun f =>
    EquivNorm.dual_le_of_le heξ.le (fun x => EquivNorm.le_exp_mul_of_dist_lt' hM x) f
  have hNN' : ∀ f, N.dual f ≤ (1 + 11 / 10 * δ) * (F.newNorm δ γ).dual f := fun f =>
    EquivNorm.dual_le_of_le hCpos.le (fun x => F.newNorm_le hC x) f
  obtain ⟨f, f₀, hf, hff, hf₀, hfT⟩ := hbad.bad
  have hMf : ∀ i, (Real.exp ξ)⁻¹ * M.dual ((f i).comp (c • ContinuousLinearMap.id 𝕜 X + K)) ≤
      (F.newNorm δ γ).dual ((f i).comp (c • ContinuousLinearMap.id 𝕜 X + K)) := fun i => by
    rw [inv_mul_le_iff₀ heξ]
    exact hMN' _
  have hy : ∀ i : ℕ, ∃ v : X, ((N v ≤ 1 ∧ ∀ h ∈ F.V δ γ, ‖h v‖ ≤ 1) ∨ v ∈ F.U δ γ) ∧
      (F.newNorm δ γ).dual ((f i).comp (c • ContinuousLinearMap.id 𝕜 X + K)) -
        1 / ((i : ℝ) + 1) < ‖f i ((c • ContinuousLinearMap.id 𝕜 X + K) v)‖ := fun i => by
    have hlt : (F.newNorm δ γ).dual ((f i).comp (c • ContinuousLinearMap.id 𝕜 X + K)) -
        1 / ((i : ℝ) + 1) <
        (F.newNorm δ γ).dual ((f i).comp (c • ContinuousLinearMap.id 𝕜 X + K)) := by
      have : 0 < 1 / ((i : ℝ) + 1) := by positivity
      linarith
    rcases F.exists_lt_of_lt_dual_newNorm hC hlt with ⟨v, hv1, hv2, hv3⟩ | ⟨v, hv, hv'⟩
    · exact ⟨v, Or.inl ⟨hv1, hv2⟩, hv3⟩
    · exact ⟨v, Or.inr hv, hv'⟩
  choose y hyS hyf using hy
  have hg : ∀ i : ℕ, ∃ w : StrongDual 𝕜 X, (N.dual w ≤ 1 ∨ w ∈ F.V δ γ) ∧
      (Real.exp ξ)⁻¹ * ‖f i ((c • ContinuousLinearMap.id 𝕜 X + K) (y i))‖ - 1 / ((i : ℝ) + 1) <
        ‖w ((c • ContinuousLinearMap.id 𝕜 X + K) (y i))‖ := fun i => by
    have h1 : ‖f i ((c • ContinuousLinearMap.id 𝕜 X + K) (y i))‖ ≤
        Real.exp ξ * F.newNorm δ γ ((c • ContinuousLinearMap.id 𝕜 X + K) (y i)) := by
      refine ((F.newNorm δ γ).norm_apply_le_dual_mul _ _).trans ?_
      have h2 := (hN'M (f i)).trans (mul_le_mul_of_nonneg_left (hf i) heξ.le)
      rw [mul_one] at h2
      exact mul_le_mul_of_nonneg_right h2 ((F.newNorm δ γ).nonneg _)
    have hlt : (Real.exp ξ)⁻¹ * ‖f i ((c • ContinuousLinearMap.id 𝕜 X + K) (y i))‖ -
        1 / ((i : ℝ) + 1) < F.newNorm δ γ ((c • ContinuousLinearMap.id 𝕜 X + K) (y i)) := by
      have h2 : (Real.exp ξ)⁻¹ * ‖f i ((c • ContinuousLinearMap.id 𝕜 X + K) (y i))‖ ≤
          F.newNorm δ γ ((c • ContinuousLinearMap.id 𝕜 X + K) (y i)) := by
        rw [inv_mul_le_iff₀ heξ]
        exact h1
      have : 0 < 1 / ((i : ℝ) + 1) := by positivity
      linarith
    rcases F.lt_or_exists_lt_of_lt_newNorm hC hlt with h | ⟨w, hw, hw'⟩
    · obtain ⟨w, hw1, hwx⟩ := N.exists_dual_le_one ((c • ContinuousLinearMap.id 𝕜 X + K) (y i))
      refine ⟨w, Or.inl hw1, ?_⟩
      rw [hwx, RCLike.norm_ofReal, abs_of_nonneg (N.nonneg _)]
      exact h
    · exact ⟨w, Or.inr hw, hw'⟩
  choose g hgS hgf using hg
  have hlow : ∀ i, (Real.exp ξ)⁻¹ * ((Real.exp ξ)⁻¹ *
      M.dual ((f i).comp (c • ContinuousLinearMap.id 𝕜 X + K)) - 1 / ((i : ℝ) + 1)) -
        1 / ((i : ℝ) + 1) ≤ ‖g i ((c • ContinuousLinearMap.id 𝕜 X + K) (y i))‖ := fun i => by
    have h2 := mul_le_mul_of_nonneg_left (by linarith [hyf i, hMf i] :
      (Real.exp ξ)⁻¹ * M.dual ((f i).comp (c • ContinuousLinearMap.id 𝕜 X + K)) -
        1 / ((i : ℝ) + 1) ≤ ‖f i ((c • ContinuousLinearMap.id 𝕜 X + K) (y i))‖)
      (inv_nonneg.2 heξ.le)
    linarith [hgf i]
  have h0 : Tendsto (fun i : ℕ => 1 / ((i : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim1 : Tendsto (fun i => (Real.exp ξ)⁻¹ *
      M.dual ((f i).comp (c • ContinuousLinearMap.id 𝕜 X + K)) - 1 / ((i : ℝ) + 1)) atTop
      (𝓝 (Real.exp (-ξ))) := by
    have := (hfT.const_mul (Real.exp ξ)⁻¹).sub h0
    rwa [show (Real.exp ξ)⁻¹ * 1 - 0 = Real.exp (-ξ) by
      rw [mul_one, sub_zero, Real.exp_neg]] at this
  have hlim2 : Tendsto (fun i => (Real.exp ξ)⁻¹ * ((Real.exp ξ)⁻¹ *
      M.dual ((f i).comp (c • ContinuousLinearMap.id 𝕜 X + K)) - 1 / ((i : ℝ) + 1)) -
        1 / ((i : ℝ) + 1)) atTop (𝓝 (Real.exp (-(2 * ξ)))) := by
    have := (hlim1.const_mul (Real.exp ξ)⁻¹).sub h0
    rwa [show (Real.exp ξ)⁻¹ * Real.exp (-ξ) - 0 = Real.exp (-(2 * ξ)) by
      rw [sub_zero, ← Real.exp_neg, ← Real.exp_add]
      congr 1
      ring] at this
  have hL : Large ξ (c • ContinuousLinearMap.id 𝕜 X + K) y g := fun ε hε =>
    (hlim2.eventually (lt_mem_nhds (by linarith :
      Real.exp (-(2 * ξ)) - ε < Real.exp (-(2 * ξ))))).mono fun i hi => hi.le.trans (hlow i)
  obtain ⟨i₀, hi₀⟩ := Filter.eventually_atTop.1
    (hlim1.eventually (lt_mem_nhds (Exclusion.selection_lt hC)))
  have hbig : ∀ i ≥ i₀, (1 + 11 / 10 * δ) ^ 2 * Real.exp ξ * (1 - s) ≤
      ‖f i ((c • ContinuousLinearMap.id 𝕜 X + K) (y i))‖ := fun i hi => by
    linarith [hi₀ i hi, hyf i, hMf i]
  have hyN : ∀ i, N (y i) ≤ 1 + 11 / 10 * δ := fun i => by
    rcases hyS i with h | h
    · linarith [h.1]
    · exact F.forall_U_le hC _ h
  obtain ⟨φ, y₀, hφ, hyφ, -⟩ := exists_weakTendsto_subseq hS.reflexive
    (u := fun i => y (i + i₀)) (C := N.lower⁻¹ * (1 + 11 / 10 * δ)) fun i =>
      (N.norm_le_mul _).trans (mul_le_mul_of_nonneg_left (hyN _) (inv_nonneg.2 N.lower_pos.le))
  have hψ : StrictMono fun i => φ i + i₀ := fun a b hab => Nat.add_lt_add_right (hφ hab) i₀
  have hNf : ∀ i, N.dual (f i) ≤ (1 + 11 / 10 * δ) * Real.exp ξ := fun i => by
    have h2 := (hN'M (f i)).trans (mul_le_mul_of_nonneg_left (hf i) heξ.le)
    rw [mul_one] at h2
    exact (hNN' (f i)).trans (mul_le_mul_of_nonneg_left h2 hCpos.le)
  have hNf₀ : N.dual f₀ ≤ (1 + 11 / 10 * δ) * Real.exp ξ * (1 - b) := by
    have h2 := (hN'M f₀).trans (mul_le_mul_of_nonneg_left hf₀ heξ.le)
    calc N.dual f₀ ≤ (1 + 11 / 10 * δ) * (F.newNorm δ γ).dual f₀ := hNN' f₀
      _ ≤ (1 + 11 / 10 * δ) * (Real.exp ξ * (1 - b)) := mul_le_mul_of_nonneg_left h2 hCpos.le
      _ = _ := by ring
  have hDpos : 0 < (1 + 11 / 10 * δ) * Real.exp ξ := mul_pos hCpos heξ
  have hy1 : ∀ i, N ((((1 + 11 / 10 * δ)⁻¹ : ℝ) : 𝕜) • y (φ i + i₀)) ≤ 1 := fun i => by
    rw [N.apply_ofReal_smul (inv_nonneg.2 hCpos.le), inv_mul_le_iff₀ hCpos, mul_one]
    exact hyN _
  have hg1 : ∀ i, N.dual (((((1 + 11 / 10 * δ) * Real.exp ξ)⁻¹ : ℝ) : 𝕜) • f (φ i + i₀)) ≤ 1 :=
    fun i => by
      rw [N.dual.apply_ofReal_smul (inv_nonneg.2 hDpos.le), inv_mul_le_iff₀ hDpos, mul_one]
      exact hNf _
  have hg₀ : N.dual (((((1 + 11 / 10 * δ) * Real.exp ξ)⁻¹ : ℝ) : 𝕜) • f₀) ≤ 1 - b / 2 := by
    rw [N.dual.apply_ofReal_smul (inv_nonneg.2 hDpos.le), inv_mul_le_iff₀ hDpos]
    calc N.dual f₀ ≤ (1 + 11 / 10 * δ) * Real.exp ξ * (1 - b) := hNf₀
      _ ≤ (1 + 11 / 10 * δ) * Real.exp ξ * (1 - b / 2) :=
          mul_le_mul_of_nonneg_left (by linarith) hDpos.le
  have hCne : 1 + 11 / 10 * δ ≠ 0 := hCpos.ne'
  have heξne : Real.exp ξ ≠ 0 := heξ.ne'
  have hev : ∀ i, 1 - s ≤ ‖(((((1 + 11 / 10 * δ) * Real.exp ξ)⁻¹ : ℝ) : 𝕜) • f (φ i + i₀))
      ((c • ContinuousLinearMap.id 𝕜 X + K) ((((1 + 11 / 10 * δ)⁻¹ : ℝ) : 𝕜) • y (φ i + i₀)))‖ :=
    fun i => by
      rw [map_smul, smul_apply, map_smul, smul_eq_mul, smul_eq_mul, norm_mul, norm_mul,
        RCLike.norm_ofReal, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.2 hDpos.le),
        abs_of_nonneg (inv_nonneg.2 hCpos.le)]
      have h1 := hbig (φ i + i₀) (Nat.le_add_left _ _)
      have h2 : ((1 + 11 / 10 * δ) * Real.exp ξ)⁻¹ * ((1 + 11 / 10 * δ)⁻¹ *
          ((1 + 11 / 10 * δ) ^ 2 * Real.exp ξ * (1 - s))) = 1 - s := by
        calc ((1 + 11 / 10 * δ) * Real.exp ξ)⁻¹ * ((1 + 11 / 10 * δ)⁻¹ *
              ((1 + 11 / 10 * δ) ^ 2 * Real.exp ξ * (1 - s))) =
            (((1 + 11 / 10 * δ) * Real.exp ξ)⁻¹ * ((1 + 11 / 10 * δ) * Real.exp ξ)) *
              (((1 + 11 / 10 * δ)⁻¹ * (1 + 11 / 10 * δ)) * (1 - s)) := by ring
          _ = 1 - s := by rw [inv_mul_cancel₀ hDpos.ne', inv_mul_cancel₀ hCne, one_mul, one_mul]
      calc 1 - s = _ := h2.symm
        _ ≤ _ := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hCpos.le)) (inv_nonneg.2 hDpos.le)
  have h₁ := hS.test₁ c K hB.compact hc (hS.opNorm_le_one_add hB) _ _ _ _ hy1 hg1
    (hyφ.const_smul _) ((hff.comp_strictMono hψ).const_smul _) hg₀ hev
  have hy₀ : N y₀ ≤ 1 - 3 * θ := by
    rw [N.apply_ofReal_smul (inv_nonneg.2 hCpos.le), inv_mul_le_iff₀ hCpos] at h₁
    exact h₁.trans (Exclusion.selection_le hC)
  exact ⟨fun i => y (φ i + i₀), fun i => g (φ i + i₀), y₀, fun i => hyS _, fun i => hgS _,
    hyφ, hy₀, hL.comp hψ.tendsto_atTop⟩
theorem Standing.not_large_old_aux [TopologicalSpace.SeparableSpace X]
    (hS : Standing F J b a₀ θ s δ γ κ ξ) {c : 𝕜} {K : X →L[𝕜] X}
    (hB : BadOp J b a₀ δ ξ N (F.newNorm δ γ) c K) {y : ℕ → X} {g : ℕ → StrongDual 𝕜 X}
    {y₀ : X} (hy : ∀ i, N (y i) ≤ 1) (hg : ∀ i, N.dual (g i) ≤ 1) (hyy : WeakTendsto 𝕜 y y₀)
    (hy₀ : N y₀ ≤ 1 - 3 * θ)
    (hL : ∀ ε > 0, ∀ᶠ i in atTop, (1 + 11 / 10 * δ)⁻¹ * Real.exp (-(2 * ξ)) - ε ≤
      ‖g i ((c • ContinuousLinearMap.id 𝕜 X + K) (y i))‖) : False := by
  have hC := hS.choice
  have hδ := hC.δ_pos.le
  have hgy : ∀ i, ‖g i (y i)‖ ≤ 1 := fun i => by
    have h1 := N.norm_apply_le_dual_mul (g i) (y i)
    have h2 : N.dual (g i) * N (y i) ≤ 1 * 1 :=
      mul_le_mul (hg i) (hy i) (N.nonneg _) zero_le_one
    linarith
  obtain ⟨φ, q, hφ, hqx, hqf, hqa⟩ := Param.exists_conv_subseq hS.reflexive
    (p := fun i => (⟨y i, g i, g i (y i)⟩ : Param 𝕜 X)) (C := 1) hy hg hgy
  have hqx' : WeakTendsto 𝕜 (fun i => y (φ i)) q.x := hqx
  have hqf' : WeakStarTendsto (fun i => g (φ i)) q.f := hqf
  have hqa' : Tendsto (fun i => g (φ i) (y (φ i))) atTop (𝓝 q.a) := hqa
  have hx : q.x = y₀ := hqx'.unique (hyy.comp_strictMono hφ)
  have hqP : q.IsParam N :=
    ⟨fun i => y (φ i), fun i => g (φ i), fun i => hy _, fun i => hg _, hqx', hqf', hqa'⟩
  have hW := Param.tendsto_apply_of_defining hS.scalarPlusCompact hS.z_id hS.z_compact
    (fun i => hg (φ i)) hqx' hqf' hqa' (c • ContinuousLinearMap.id 𝕜 X + K)
  have hWlow : (1 + 11 / 10 * δ)⁻¹ * Real.exp (-(2 * ξ)) ≤
      ‖q.W z (c • ContinuousLinearMap.id 𝕜 X + K)‖ :=
    le_of_forall_sub_le fun ε hε =>
      ge_of_tendsto hW.norm (hφ.tendsto_atTop.eventually (hL ε hε))
  have hWs : 1 - s ≤ ‖q.W z (c • ContinuousLinearMap.id 𝕜 X + K)‖ :=
    (Exclusion.old_le hC).trans hWlow
  have hqx1 : N q.x ≤ 1 - θ := by
    rw [hx]
    linarith [hC.θ_pos]
  have hgood := hS.test₂ c K hB.compact hB.norm_c hB.sep (hS.opNorm_le_one_add hB) q hqP hqx1 hWs
  have hgain := F.gain hC hS.norm_z_le (F.newNorm δ γ) (fun ℓ hℓ => F.newNorm_Y_le_one hC hℓ)
    (fun ℓ hℓ => F.dual_newNorm_G_le_one hC hℓ) hgood (c • ContinuousLinearMap.id 𝕜 X + K)
  have hA := Param.A_mem hδ hqP.bounds.1 hqP.bounds.2.1
  have hA0 : 0 < 1 + 9 / 10 * δ := by linarith
  have hinv : (Param.A N δ q ^ 2)⁻¹ ≤ ((1 + 9 / 10 * δ) ^ 2)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_left₀ hA0.le hA.1 2)
  have herr0 : 0 ≤ 6 * η / ρ + 3 * d := by
    have := hC.η_pos
    have := hC.d_pos
    have := hC.ρ_pos
    positivity
  have i1 : (Param.A N δ q ^ 2)⁻¹ *
      (F.newNorm δ γ).opNorm (c • ContinuousLinearMap.id 𝕜 X + K) ≤
      ((1 + 9 / 10 * δ) ^ 2)⁻¹ * Real.exp (2 * ξ) :=
    mul_le_mul hinv hB.opNorm_new (EquivNorm.opNorm_nonneg _ _) (inv_nonneg.2 (by positivity))
  have i2 : (6 * η / ρ + 3 * d) * (N.opNorm (c • ContinuousLinearMap.id 𝕜 X + K) +
      (F.newNorm δ γ).opNorm (c • ContinuousLinearMap.id 𝕜 X + K)) ≤
      (6 * η / ρ + 3 * d) * ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) + Real.exp (2 * ξ)) :=
    mul_le_mul_of_nonneg_left (add_le_add hB.opNorm_old hB.opNorm_new) herr0
  have := Exclusion.old_lt hC
  linarith
theorem Standing.not_large_old [TopologicalSpace.SeparableSpace X]
    (hS : Standing F J b a₀ θ s δ γ κ ξ) {c : 𝕜} {K : X →L[𝕜] X}
    (hB : BadOp J b a₀ δ ξ N (F.newNorm δ γ) c K) {y : ℕ → X} {g : ℕ → StrongDual 𝕜 X}
    {y₀ : X} (hy : ∀ i, N (y i) ≤ 1 + 11 / 10 * δ) (hg : ∀ i, N.dual (g i) ≤ 1 + 11 / 10 * δ)
    (hor : ∀ i, N (y i) ≤ 1 ∨ N.dual (g i) ≤ 1) (hyy : WeakTendsto 𝕜 y y₀)
    (hy₀ : N y₀ ≤ 1 - 3 * θ) (hL : Large ξ (c • ContinuousLinearMap.id 𝕜 X + K) y g) : False := by
  have hC := hS.choice
  have hδ := hC.δ_pos.le
  have hC1 := hC.one_le_C
  have hCpos : 0 < 1 + 11 / 10 * δ := by linarith
  have hCinv : (1 + 11 / 10 * δ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hC1
  have hCinv0 : 0 ≤ (1 + 11 / 10 * δ)⁻¹ := inv_nonneg.2 hCpos.le
  by_cases hfr : ∃ᶠ i in atTop, N (y i) ≤ 1
  ·
    obtain ⟨φ, hφ, hφy⟩ := Filter.extraction_of_frequently_atTop hfr
    refine hS.not_large_old_aux hB (y := fun i => y (φ i))
      (g := fun i => (((1 + 11 / 10 * δ)⁻¹ : ℝ) : 𝕜) • g (φ i)) hφy (fun i => ?_)
      (hyy.comp_strictMono hφ) hy₀ (fun ε hε => ?_)
    · rw [N.dual.apply_ofReal_smul hCinv0, inv_mul_le_iff₀ hCpos, mul_one]
      exact hg _
    · filter_upwards [hφ.tendsto_atTop.eventually (hL ε hε)] with i hi
      rw [smul_apply, smul_eq_mul, norm_mul, RCLike.norm_ofReal, abs_of_nonneg hCinv0]
      have := mul_le_mul_of_nonneg_left hi hCinv0
      nlinarith [mul_le_mul_of_nonneg_right hCinv hε.le]
  ·
    rw [Filter.not_frequently] at hfr
    have hev : ∀ᶠ i in atTop, N.dual (g i) ≤ 1 :=
      hfr.mono fun i hi => (hor i).resolve_left hi
    obtain ⟨φ, hφ, hφg⟩ := Filter.extraction_of_eventually_atTop hev
    refine hS.not_large_old_aux hB (y := fun i => (((1 + 11 / 10 * δ)⁻¹ : ℝ) : 𝕜) • y (φ i))
      (g := fun i => g (φ i)) (y₀ := (((1 + 11 / 10 * δ)⁻¹ : ℝ) : 𝕜) • y₀) (fun i => ?_) hφg
      ((hyy.comp_strictMono hφ).const_smul _) ?_ (fun ε hε => ?_)
    · rw [N.apply_ofReal_smul hCinv0, inv_mul_le_iff₀ hCpos, mul_one]
      exact hy _
    · rw [N.apply_ofReal_smul hCinv0]
      nlinarith [mul_le_mul_of_nonneg_right hCinv (N.nonneg y₀)]
    · filter_upwards [hφ.tendsto_atTop.eventually (hL ε hε)] with i hi
      rw [map_smul, map_smul, smul_eq_mul, norm_mul, RCLike.norm_ofReal, abs_of_nonneg hCinv0]
      have := mul_le_mul_of_nonneg_left hi hCinv0
      nlinarith [mul_le_mul_of_nonneg_right hCinv hε.le]
theorem Standing.not_newCase_bdd (hS : Standing F J b a₀ θ s δ γ κ ξ) {c : 𝕜} {K : X →L[𝕜] X}
    (hB : BadOp J b a₀ δ ξ N (F.newNorm δ γ) c K) {ℓ ℓ' : ℕ → Lift}
    (h : NewCase F θ δ γ ξ (c • ContinuousLinearMap.id 𝕜 X + K) ℓ ℓ') {n k : ℕ}
    (hn : ∀ i, (ℓ i).n = n) (hk : ∀ i, (ℓ i).k = k) : False := by
  have hC := hS.choice
  obtain ⟨hv, hv', ⟨y₀, hyy, hy₀⟩, hL⟩ := h
  have hR : ∀ i, N (F.Y δ γ (ℓ i) - ((P.base n).x + F.u n k)) ≤
      (1 + δ) * (r + 3 * Real.sqrt γ) + δ := fun i => by
    have := Exclusion.norm_Y_sub_le F hC (hv i)
    rwa [hn i, hk i] at this
  have hR₀ : N (y₀ - ((P.base n).x + F.u n k)) ≤ (1 + δ) * (r + 3 * Real.sqrt γ) + δ :=
    N.le_of_weakTendsto (hyy.sub (WeakTendsto.const _)) (Eventually.of_forall hR)
  refine hL.false_of_forall_le (Exclusion.bdd_lt hC) fun i => ?_
  have hY : N (F.Y δ γ (ℓ i)) ≤ 1 - 3 * θ + 2 * ((1 + δ) * (r + 3 * Real.sqrt γ) + δ) := by
    have h1 : y₀ + (F.Y δ γ (ℓ i) - ((P.base n).x + F.u n k)) -
        (y₀ - ((P.base n).x + F.u n k)) = F.Y δ γ (ℓ i) := by abel
    have h2 := map_add_le_add N y₀ (F.Y δ γ (ℓ i) - ((P.base n).x + F.u n k))
    have h3 := map_sub_le_add N (y₀ + (F.Y δ γ (ℓ i) - ((P.base n).x + F.u n k)))
      (y₀ - ((P.base n).x + F.u n k))
    rw [h1] at h3
    linarith [hR i]
  have hg := F.dual_G_le hC (hv' i)
  have h0 : 0 ≤ 1 - 3 * θ + 2 * ((1 + δ) * (r + 3 * Real.sqrt γ) + δ) := (N.nonneg _).trans hY
  refine (Exclusion.norm_apply_apply_le N _ _ _).trans ?_
  exact mul_le_mul hg (mul_le_mul hB.opNorm_old hY (N.nonneg _) (by positivity))
    (mul_nonneg (N.opNorm_nonneg _) (N.nonneg _)) (by linarith [hC.one_le_C])
theorem Standing.not_newCase_lt (hS : Standing F J b a₀ θ s δ γ κ ξ) {c : 𝕜} {K : X →L[𝕜] X}
    (hB : BadOp J b a₀ δ ξ N (F.newNorm δ γ) c K) {ℓ ℓ' : ℕ → Lift}
    (h : NewCase F θ δ γ ξ (c • ContinuousLinearMap.id 𝕜 X + K) ℓ ℓ')
    (hlt : ∀ i, (ℓ' i).n < (ℓ i).n) (htend : Tendsto (fun i => (ℓ i).n) atTop atTop) :
    False := by
  have hC := hS.choice
  have hc := hS.norm_c_le_one hB
  obtain ⟨hv, hv', -, hL⟩ := h
  have ha := ((F.tendsto_K_terms hB.compact hv htend).1.const_mul (1 + 11 / 10 * δ)).const_mul
    (1 + δ)
  rw [mul_zero, mul_zero] at ha
  exact hL.false_of_le (Exclusion.lt_lt hC) ha (Eventually.of_forall fun i =>
    Exclusion.norm_G_T_Y_le_of_lt F hC hc hB.opNorm_old (hv i) (hv' i) (hlt i))
theorem Standing.not_newCase_gt (hS : Standing F J b a₀ θ s δ γ κ ξ) {c : 𝕜} {K : X →L[𝕜] X}
    (hB : BadOp J b a₀ δ ξ N (F.newNorm δ γ) c K) {ℓ ℓ' : ℕ → Lift}
    (h : NewCase F θ δ γ ξ (c • ContinuousLinearMap.id 𝕜 X + K) ℓ ℓ')
    (hgt : ∀ i, (ℓ i).n < (ℓ' i).n) (htend : Tendsto (fun i => (ℓ' i).n) atTop atTop) :
    False := by
  have hC := hS.choice
  have hc := hS.norm_c_le_one hB
  obtain ⟨hv, hv', -, hL⟩ := h
  have ha := (((F.tendsto_K_terms hB.compact hv' htend).2.2.1.const_mul
    (1 + 11 / 10 * δ)).const_mul (2 / ρ)).const_mul (1 + δ)
  rw [mul_zero, mul_zero, mul_zero] at ha
  exact hL.false_of_le (Exclusion.gt_lt hC) ha (Eventually.of_forall fun i =>
    Exclusion.norm_G_T_Y_le_of_gt F hC hc hB.opNorm_old (hv i) (hv' i) (hgt i))
theorem Standing.not_newCase_ne (hS : Standing F J b a₀ θ s δ γ κ ξ) {c : 𝕜} {K : X →L[𝕜] X}
    (hB : BadOp J b a₀ δ ξ N (F.newNorm δ γ) c K) {ℓ ℓ' : ℕ → Lift}
    (h : NewCase F θ δ γ ξ (c • ContinuousLinearMap.id 𝕜 X + K) ℓ ℓ')
    (hn : ∀ i, (ℓ i).n = (ℓ' i).n) (hk : ∀ i, (ℓ i).k ≠ (ℓ' i).k)
    (htend : Tendsto (fun i => (ℓ i).n) atTop atTop) : False := by
  have hC := hS.choice
  have hc := hS.norm_c_le_one hB
  obtain ⟨hv, hv', -, hL⟩ := h
  have htend' : Tendsto (fun i => (ℓ' i).n) atTop atTop := htend.congr hn
  have ha := ((Exclusion.tendsto_Kterms F hB.compact hv hv' htend htend').const_mul
    (10 / ρ)).const_mul ((1 + δ) ^ 2)
  rw [mul_zero, mul_zero] at ha
  exact hL.false_of_le (Exclusion.ne_lt hC) ha (Eventually.of_forall fun i =>
    Exclusion.norm_G_T_Y_le_of_ne F hC hS.z_id hS.z_compact hS.norm_z_le (hv i) (hv' i) (hn i)
      (hk i) hB.compact hc hB.opNorm_old hS.τ_le_two)
theorem Standing.not_newCase_pos (hS : Standing F J b a₀ θ s δ γ κ ξ) {c : 𝕜} {K : X →L[𝕜] X}
    (hB : BadOp J b a₀ δ ξ N (F.newNorm δ γ) c K) {ℓ ℓ' : ℕ → Lift}
    (h : NewCase F θ δ γ ξ (c • ContinuousLinearMap.id 𝕜 X + K) ℓ ℓ')
    (hn : ∀ i, (ℓ i).n = (ℓ' i).n) (hk : ∀ i, (ℓ i).k = (ℓ' i).k) (hne : ∀ i, ℓ i ≠ ℓ' i)
    (htend : Tendsto (fun i => (ℓ i).n) atTop atTop) : False := by
  have hC := hS.choice
  have hc := hS.norm_c_le_one hB
  obtain ⟨hv, hv', -, hL⟩ := h
  have htend' : Tendsto (fun i => (ℓ' i).n) atTop atTop := htend.congr hn
  have ha := ((Exclusion.tendsto_Kterms F hB.compact hv hv' htend htend').const_mul
    (10 / ρ)).const_mul ((1 + δ) ^ 2)
  rw [mul_zero, mul_zero] at ha
  exact hL.false_of_le (Exclusion.pos_lt hC) ha (Eventually.of_forall fun i =>
    Exclusion.norm_G_T_Y_le_of_pos F hC hS.z_id hS.z_compact hS.norm_z_le (hv i) (hv' i) (hn i)
      (hk i) (hne i) hB.compact hc hB.opNorm_old hB.opNorm_new)
theorem Standing.not_newCase_zero [TopologicalSpace.SeparableSpace X]
    (hS : Standing F J b a₀ θ s δ γ κ ξ) {c : 𝕜} {K : X →L[𝕜] X}
    (hB : BadOp J b a₀ δ ξ N (F.newNorm δ γ) c K) {ℓ : ℕ → Lift}
    (h : NewCase F θ δ γ ξ (c • ContinuousLinearMap.id 𝕜 X + K) ℓ ℓ)
    (htend : Tendsto (fun i => (ℓ i).n) atTop atTop) : False := by
  have hC := hS.choice
  have hc := hS.norm_c_le_one hB
  have hδ := hC.δ_pos
  have hρ := hC.ρ_pos
  obtain ⟨hv, -, ⟨y₀, hyy, hy₀⟩, hL⟩ := h
  have hb : ∀ i, N (P.rep (ℓ i).n (ℓ i).m).x ≤ 1 ∧ N.dual (P.rep (ℓ i).n (ℓ i).m).f ≤ 1 ∧
      ‖(P.rep (ℓ i).n (ℓ i).m).a‖ ≤ 1 := fun i => (P.rep_isParam _ _).bounds
  obtain ⟨φ, q, hφ, hpq⟩ := Param.exists_conv_subseq hS.reflexive
    (p := fun i => P.rep (ℓ i).n (ℓ i).m) (C := 1) (fun i => (hb i).1) (fun i => (hb i).2.1)
    (fun i => (hb i).2.2)
  obtain ⟨Ā, hĀmem, ψ, hψ, hĀ⟩ := (isCompact_Icc (a := 1 + 9 / 10 * δ) (b := 1 + δ)).tendsto_subseq
    (x := fun i => Param.A N δ (P.rep (ℓ (φ i)).n (ℓ (φ i)).m))
    (fun i => Exclusion.A_rep_mem hδ.le _ _)
  have hχ : StrictMono fun i => φ (ψ i) := hφ.comp hψ
  have hpqχ : Param.Conv (fun i => P.rep (ℓ (φ (ψ i))).n (ℓ (φ (ψ i))).m) q :=
    Exclusion.conv_comp hpq hψ
  have hĀχ : Tendsto (fun i => Param.A N δ (P.rep (ℓ (φ (ψ i))).n (ℓ (φ (ψ i))).m)) atTop
      (𝓝 Ā) := hĀ
  have htendχ : Tendsto (fun i => (ℓ (φ (ψ i))).n) atTop atTop := htend.comp hχ.tendsto_atTop
  have hvχ : ∀ i, F.Valid (ℓ (φ (ψ i))) := fun i => hv _
  have hqP : q.IsParam N := Param.IsParam.of_conv hS.reflexive (fun i => P.rep_isParam _ _) hpqχ
  have hqb := hqP.bounds
  have hĀ1 : 1 ≤ Ā := by linarith [hĀmem.1]
  have hYw : WeakTendsto 𝕜 (fun i => F.Y δ γ (ℓ (φ (ψ i)))) (((Ā : ℝ) : 𝕜) • q.x) := by
    have h1 := Exclusion.weakTendsto_u F hvχ htendχ
    have h2 := (Exclusion.weakTendsto_e F hvχ htendχ).smul_zero_of_bounded
      (c := fun i => (((ℓ (φ (ψ i))).sgn γ : ℝ) : 𝕜)) (A := Real.sqrt γ)
      (fun i => (Exclusion.norm_sgn γ _).le)
    have h3 := ((hpqχ.1.add h1).add h2).smul (((RCLike.continuous_ofReal (K := 𝕜)).tendsto Ā).comp hĀχ)
    dsimp only [Function.comp_def] at h3
    simpa only [add_zero, Families.Y] using h3
  have hy₀q : y₀ = ((Ā : ℝ) : 𝕜) • q.x := (hyy.comp_strictMono hχ).unique hYw
  have hqx : N q.x ≤ 1 - θ := by
    have h1 : N y₀ = Ā * N q.x := by rw [hy₀q, N.apply_ofReal_smul (by linarith)]
    have h2 : N q.x ≤ Ā * N q.x := le_mul_of_one_le_left (N.nonneg _) hĀ1
    linarith [hC.θ_pos]
  have hbound : ∀ j, ‖F.G δ γ (ℓ j) ((c • ContinuousLinearMap.id 𝕜 X + K) (F.Y δ γ (ℓ j)))‖ ≤
      Param.A N δ (P.rep (ℓ j).n (ℓ j).m) ^ 2 *
          ‖(P.rep (ℓ j).n (ℓ j).m).W z (c • ContinuousLinearMap.id 𝕜 X + K)‖ +
        Param.A N δ (P.rep (ℓ j).n (ℓ j).m) ^ 2 *
          (14 * η / ρ + 10 / ρ * Exclusion.Kterms F K (ℓ j) (ℓ j)) := fun j =>
    Exclusion.norm_G_T_Y_le_of_eq F hC hS.z_id hS.z_compact (hv j) hB.compact hc
      (hB.opNorm_old.trans hS.τ_le_two)
  have hWχ := Param.tendsto_W_of_conv hS.scalarPlusCompact hS.z_id hS.z_compact
    (fun i => (hb _).2.1) hpqχ (c • ContinuousLinearMap.id 𝕜 X + K)
  have hKχ := Exclusion.tendsto_Kterms F hB.compact hvχ hvχ htendχ htendχ
  have hlim := ((hĀχ.pow 2).mul hWχ.norm).add
    ((hĀχ.pow 2).mul ((hKχ.const_mul (10 / ρ)).const_add (14 * η / ρ)))
  have he : Real.exp (-(2 * ξ)) ≤
      Ā ^ 2 * (‖q.W z (c • ContinuousLinearMap.id 𝕜 X + K)‖ + 14 * η / ρ) := by
    have h1 : Real.exp (-(2 * ξ)) ≤ Ā ^ 2 * ‖q.W z (c • ContinuousLinearMap.id 𝕜 X + K)‖ +
        Ā ^ 2 * (14 * η / ρ + 10 / ρ * 0) :=
      le_of_forall_sub_le fun ε hε => ge_of_tendsto hlim
        ((hχ.tendsto_atTop.eventually (hL ε hε)).mono fun i hi => hi.trans (hbound _))
    rw [mul_zero, add_zero, ← mul_add] at h1
    exact h1
  have hW0 : 0 ≤ ‖q.W z (c • ContinuousLinearMap.id 𝕜 X + K)‖ + 14 * η / ρ := by
    have := hC.η_pos
    positivity
  have hĀ2 : Ā ^ 2 ≤ (1 + δ) ^ 2 := pow_le_pow_left₀ (by linarith) hĀmem.2 2
  have hWs : 1 - s ≤ ‖q.W z (c • ContinuousLinearMap.id 𝕜 X + K)‖ :=
    Exclusion.zero_le hC (he.trans (mul_le_mul_of_nonneg_right hĀ2 hW0))
  have hgood := hS.test₂ c K hB.compact hB.norm_c hB.sep (hS.opNorm_le_one_add hB) q hqP hqx hWs
  obtain ⟨n₀, hn₀⟩ := P.escape q
  obtain ⟨i₁, hi₁⟩ := Filter.eventually_atTop.1 (htendχ.eventually_ge_atTop n₀)
  have hD : ∀ i, r / 4 ≤
      Param.D N (P.rep (ℓ (φ (ψ (i + i₁)))).n (ℓ (φ (ψ (i + i₁)))).m) q :=
    fun i => hn₀ _ _ (hv _).1 (hi₁ _ (Nat.le_add_left _ _))
  have hdrop := hS.drop (fun i => P.rep (ℓ (φ (ψ (i + i₁)))).n (ℓ (φ (ψ (i + i₁)))).m) q
    (fun i => (hb _).1) (fun i => (hb _).2.1) (Exclusion.conv_shift hpqχ i₁) hD
  have hĀ' : Tendsto (fun i => Param.A N δ (P.rep (ℓ (φ (ψ (i + i₁)))).n
      (ℓ (φ (ψ (i + i₁)))).m)) atTop (𝓝 Ā) :=
    (tendsto_add_atTop_iff_nat
      (f := fun i => Param.A N δ (P.rep (ℓ (φ (ψ i))).n (ℓ (φ (ψ i))).m)) i₁).2 hĀχ
  have hĀq : Ā ≤ Param.A N δ q - δ * κ := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    refine le_of_tendsto hĀ' ((hdrop (ε / δ) (div_pos hε hδ)).mono fun i hi => ?_)
    have h1 := mul_le_mul_of_nonneg_left hi hδ.le
    rw [mul_add, mul_div_cancel₀ _ hδ.ne'] at h1
    simp only [Param.A]
    linarith
  have hgain := F.gain hC hS.norm_z_le (F.newNorm δ γ) (fun ℓ hℓ => F.newNorm_Y_le_one hC hℓ)
    (fun ℓ hℓ => F.dual_newNorm_G_le_one hC hℓ) hgood (c • ContinuousLinearMap.id 𝕜 X + K)
  have hAq := Param.A_mem hδ.le hqb.1 hqb.2.1
  have herr0 : 0 ≤ 6 * η / ρ + 3 * d := by
    have := hC.η_pos
    have := hC.d_pos
    positivity
  have hW : ‖q.W z (c • ContinuousLinearMap.id 𝕜 X + K)‖ ≤
      (Param.A N δ q ^ 2)⁻¹ * Real.exp (2 * ξ) + (6 * η / ρ + 3 * d) *
        ((1 + 11 / 10 * δ) ^ 2 * Real.exp (2 * ξ) + Real.exp (2 * ξ)) :=
    hgain.trans (add_le_add (mul_le_mul_of_nonneg_left hB.opNorm_new (inv_nonneg.2 (sq_nonneg _)))
      (mul_le_mul_of_nonneg_left (add_le_add hB.opNorm_old hB.opNorm_new) herr0))
  exact Exclusion.zero_false hC hAq.1 hAq.2 hĀ1 hĀq (norm_nonneg _) hW he
theorem Standing.not_newCase [TopologicalSpace.SeparableSpace X]
    (hS : Standing F J b a₀ θ s δ γ κ ξ) {c : 𝕜} {K : X →L[𝕜] X}
    (hB : BadOp J b a₀ δ ξ N (F.newNorm δ γ) c K) {ℓ ℓ' : ℕ → Lift}
    (h : NewCase F θ δ γ ξ (c • ContinuousLinearMap.id 𝕜 X + K) ℓ ℓ') : False := by
  by_cases htend : Tendsto (fun i => (ℓ i).n) atTop atTop
  ·
    by_cases h1 : ∃ᶠ i in atTop, (ℓ' i).n < (ℓ i).n
    · obtain ⟨φ, hφ, hφ1, h'⟩ := h.extract h1
      exact hS.not_newCase_lt hB h' hφ1 (htend.comp hφ.tendsto_atTop)
    rw [Filter.not_frequently] at h1
    by_cases h2 : ∃ᶠ i in atTop, (ℓ i).n < (ℓ' i).n
    · obtain ⟨φ, hφ, hφ2, h'⟩ := h.extract h2
      exact hS.not_newCase_gt hB h' hφ2
        (tendsto_atTop_mono (fun i => (hφ2 i).le) (htend.comp hφ.tendsto_atTop))
    rw [Filter.not_frequently] at h2
    have hn : ∀ᶠ i in atTop, (ℓ i).n = (ℓ' i).n :=
      (h1.and h2).mono fun i hi => le_antisymm (not_lt.1 hi.1) (not_lt.1 hi.2)
    by_cases h3 : ∃ᶠ i in atTop, (ℓ i).n = (ℓ' i).n ∧ (ℓ i).k ≠ (ℓ' i).k
    · obtain ⟨φ, hφ, hφ3, h'⟩ := h.extract h3
      exact hS.not_newCase_ne hB h' (fun i => (hφ3 i).1) (fun i => (hφ3 i).2)
        (htend.comp hφ.tendsto_atTop)
    rw [Filter.not_frequently] at h3
    have hk : ∀ᶠ i in atTop, (ℓ i).n = (ℓ' i).n ∧ (ℓ i).k = (ℓ' i).k :=
      (hn.and h3).mono fun i hi => ⟨hi.1, not_not.1 fun hne => hi.2 ⟨hi.1, hne⟩⟩
    by_cases h4 : ∃ᶠ i in atTop, ((ℓ i).n = (ℓ' i).n ∧ (ℓ i).k = (ℓ' i).k) ∧ ℓ i ≠ ℓ' i
    · obtain ⟨φ, hφ, hφ4, h'⟩ := h.extract h4
      exact hS.not_newCase_pos hB h' (fun i => (hφ4 i).1.1) (fun i => (hφ4 i).1.2)
        (fun i => (hφ4 i).2) (htend.comp hφ.tendsto_atTop)
    rw [Filter.not_frequently] at h4
    have heq : ∀ᶠ i in atTop, ℓ i = ℓ' i :=
      (hk.and h4).mono fun i hi => not_not.1 fun hne => hi.2 ⟨hi.1, hne⟩
    obtain ⟨i₀, hi₀⟩ := Filter.eventually_atTop.1 heq
    have hshift : StrictMono fun i => i + i₀ := fun a b hab => Nat.add_lt_add_right hab i₀
    have h' := h.comp hshift
    have he : ℓ' ∘ (fun i => i + i₀) = ℓ ∘ (fun i => i + i₀) :=
      funext fun i => (hi₀ _ (Nat.le_add_left _ _)).symm
    rw [he] at h'
    exact hS.not_newCase_zero hB h' (htend.comp hshift.tendsto_atTop)
  ·
    obtain ⟨B, hB'⟩ : ∃ B, ∃ᶠ i in atTop, (ℓ i).n < B := by
      by_contra hcon
      refine htend (Filter.tendsto_atTop.2 fun B => ?_)
      have h1 : ¬ ∃ᶠ i in atTop, (ℓ i).n < B := fun h => hcon ⟨B, h⟩
      rw [Filter.not_frequently] at h1
      exact h1.mono fun i hi => not_lt.1 hi
    have h1 : ∃ᶠ i in atTop, ∃ n ∈ Finset.range B, (ℓ i).n = n :=
      hB'.mono fun i hi => ⟨_, Finset.mem_range.2 hi, rfl⟩
    obtain ⟨n, -, hn⟩ := (Filter.frequently_exists_finset (Finset.range B)).1 h1
    obtain ⟨φ, hφ, hφn, h'⟩ := h.extract hn
    have h2 : ∃ᶠ i in atTop, ∃ k ∈ F.R n, (ℓ (φ i)).k = k :=
      Filter.Frequently.of_forall fun i => ⟨_, by
        rw [← hφn i]
        exact F.Ra_subset _ _ (h'.valid i).2.1, rfl⟩
    obtain ⟨k, -, hk⟩ := (Filter.frequently_exists_finset (F.R n)).1 h2
    obtain ⟨ψ, -, hψk, h''⟩ := h'.extract hk
    exact hS.not_newCase_bdd hB h'' (fun i => hφn (ψ i)) hψk
theorem Standing.not_isBadFor [TopologicalSpace.SeparableSpace X]
    (hS : Standing F J b a₀ θ s δ γ κ ξ) {M : EquivNorm 𝕜 X} (hM : dist M (F.newNorm δ γ) < ξ)
    {c : 𝕜} {K : X →L[𝕜] X} (hbad : M.IsBadFor J b a₀ c K) : False := by
  have hC := hS.choice
  have hB := BadOp.of_isBadFor (F := F) hC hM hbad
  obtain ⟨y, g, y₀, hy, hg, hyy, hy₀, hL⟩ := hS.exists_selection hM hbad
  have hC1 := hC.one_le_C
  by_cases hfr : ∃ᶠ i in atTop, ¬ (y i ∈ F.U δ γ ∧ g i ∈ F.V δ γ)
  ·
    obtain ⟨φ, hφ, hφP⟩ := Filter.extraction_of_frequently_atTop hfr
    refine hS.not_large_old hB (y := y ∘ φ) (g := g ∘ φ) (y₀ := y₀) (fun i => ?_) (fun i => ?_)
      (fun i => ?_) (hyy.comp_strictMono hφ) hy₀ (hL.comp hφ.tendsto_atTop)
    · rcases hy (φ i) with h | h
      · exact h.1.trans hC1
      · exact F.forall_U_le hC _ h
    · rcases hg (φ i) with h | h
      · exact h.trans hC1
      · exact F.forall_V_le hC _ h
    · rcases hy (φ i) with h | h
      · exact Or.inl h.1
      · rcases hg (φ i) with h' | h'
        · exact Or.inr h'
        · exact absurd ⟨h, h'⟩ (hφP i)
  ·
    rw [Filter.not_frequently] at hfr
    simp only [not_not] at hfr
    obtain ⟨i₀, hi₀⟩ := Filter.eventually_atTop.1 hfr
    have hU : ∀ i, ∃ ℓ, F.Valid ℓ ∧ F.Y δ γ ℓ = y (i + i₀) := fun i =>
      (hi₀ (i + i₀) (Nat.le_add_left _ _)).1
    have hV : ∀ i, ∃ ℓ, F.Valid ℓ ∧ F.G δ γ ℓ = g (i + i₀) := fun i =>
      (hi₀ (i + i₀) (Nat.le_add_left _ _)).2
    choose ℓ hℓ hℓY using hU
    choose ℓ' hℓ' hℓG using hV
    have hshift : StrictMono fun i => i + i₀ := fun a b hab => Nat.add_lt_add_right hab i₀
    have h1 : (fun i => F.Y δ γ (ℓ i)) = y ∘ fun i => i + i₀ := funext hℓY
    have h2 : (fun i => F.G δ γ (ℓ' i)) = g ∘ fun i => i + i₀ := funext hℓG
    refine hS.not_newCase hB (ℓ := ℓ) (ℓ' := ℓ') ⟨hℓ, hℓ', ⟨y₀, ?_, hy₀⟩, ?_⟩
    · rw [h1]
      exact hyy.comp_strictMono hshift
    · rw [h1, h2]
      exact hL.comp hshift.tendsto_atTop
end
end NormAttainment
end
section
noncomputable section
open Filter Topology Set
namespace NormAttainment
variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
@[simp] lemma ev_apply (x : X) (f : StrongDual 𝕜 X) (T : X →L[𝕜] X) : ev x f T = f (T x) := rfl
lemma ev_add_left (x x' : X) (f : StrongDual 𝕜 X) : ev (x + x') f = ev x f + ev x' f := by
  ext T; simp
lemma ev_smul_left (c : 𝕜) (x : X) (f : StrongDual 𝕜 X) : ev (c • x) f = c • ev x f := by
  ext T; simp
lemma ev_add_right (x : X) (f f' : StrongDual 𝕜 X) : ev x (f + f') = ev x f + ev x f' := by
  ext T; simp
lemma ev_smul_right (c : 𝕜) (x : X) (f : StrongDual 𝕜 X) : ev x (c • f) = c • ev x f := by
  ext T; simp
lemma norm_apply_apply_le (f : StrongDual 𝕜 X) (T : X →L[𝕜] X) (x : X) :
    ‖f (T x)‖ ≤ ‖f‖ * ‖T‖ * ‖x‖ :=
  calc ‖f (T x)‖ ≤ ‖f‖ * ‖T x‖ := f.le_opNorm _
    _ ≤ ‖f‖ * (‖T‖ * ‖x‖) := by gcongr; exact T.le_opNorm x
    _ = ‖f‖ * ‖T‖ * ‖x‖ := (mul_assoc _ _ _).symm
lemma norm_ev_le (x : X) (f : StrongDual 𝕜 X) : ‖ev x f‖ ≤ ‖x‖ * ‖f‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun T => ?_
  rw [ev_apply]
  calc ‖f (T x)‖ ≤ ‖f‖ * ‖T‖ * ‖x‖ := norm_apply_apply_le f T x
    _ = ‖x‖ * ‖f‖ * ‖T‖ := by ring
lemma ev_mem_projTensor (x : X) (f : StrongDual 𝕜 X) : ev x f ∈ projTensor 𝕜 X :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(x, f), rfl⟩)
lemma isClosed_projTensor : IsClosed (projTensor 𝕜 X : Set (StrongDual 𝕜 (X →L[𝕜] X))) :=
  Submodule.isClosed_topologicalClosure _
variable (𝕜 X) in
def evCLM : X →L[𝕜] StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 (X →L[𝕜] X) :=
  (ContinuousLinearMap.compL 𝕜 (X →L[𝕜] X) X 𝕜).flip ∘L ContinuousLinearMap.apply 𝕜 X
@[simp] lemma evCLM_apply (x : X) (f : StrongDual 𝕜 X) : evCLM 𝕜 X x f = ev x f := rfl
theorem isReflexive_opSpace_of_projTensor_eq_top (hX : IsReflexive 𝕜 X)
    (h : projTensor 𝕜 X = ⊤) : IsReflexive 𝕜 (X →L[𝕜] X) := by
  intro Ψ
  let e : X ≃ₗᵢ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 X) :=
    LinearIsometryEquiv.ofSurjective (NormedSpace.inclusionInDoubleDualLi 𝕜) hX
  let β : X →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 X) :=
    ContinuousLinearMap.compL 𝕜 (StrongDual 𝕜 X) (StrongDual 𝕜 (X →L[𝕜] X)) 𝕜 Ψ ∘L evCLM 𝕜 X
  let T : X →L[𝕜] X := e.symm.toLinearIsometry.toContinuousLinearMap ∘L β
  refine ⟨T, ?_⟩
  have hT : ∀ x f, f (T x) = Ψ (ev x f) := by
    intro x f
    have h1 : e (T x) = β x := by simp [T]
    have h2 : e (T x) f = f (T x) := rfl
    rw [← h2, h1]
    rfl
  refine ContinuousLinearMap.ext_on (s := range fun p : X × StrongDual 𝕜 X => ev p.1 p.2) ?_ ?_
  · rw [Submodule.dense_iff_topologicalClosure_eq_top]
    exact h
  · rintro _ ⟨⟨x, f⟩, rfl⟩
    simp [hT]
end NormAttainment
end
section
noncomputable section
open MeasureTheory Filter Topology Set
namespace NormAttainment
variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
lemma exists_seq_cover_closedBall {E : Type*} [SeminormedAddCommGroup E]
    [TopologicalSpace.SeparableSpace E] {ε : ℝ} (hε : 0 < ε) :
    ∃ y : ℕ → E, (∀ k, ‖y k‖ ≤ 1 + ε) ∧ ∀ x : E, ‖x‖ ≤ 1 → ∃ k, ‖x - y k‖ ≤ ε := by
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq E
  refine ⟨fun k => if ‖u k‖ ≤ 1 + ε then u k else 0, fun k => ?_, fun x hx => ?_⟩
  · dsimp only
    split_ifs with h
    · exact h
    · rw [norm_zero]
      linarith
  · obtain ⟨k, hk⟩ := hu.exists_dist_lt x hε
    rw [dist_eq_norm] at hk
    have hk' : ‖u k‖ ≤ 1 + ε :=
      calc ‖u k‖ = ‖x - (x - u k)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖x‖ + ‖x - u k‖ := norm_sub_le _ _
        _ ≤ 1 + ε := by linarith
    exact ⟨k, by simp only [hk', ite_true]; exact hk.le⟩
theorem exists_mem_projTensor_norm_integral_sub_le [TopologicalSpace.SeparableSpace X]
    [TopologicalSpace.SeparableSpace (StrongDual 𝕜 X)]
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsFiniteMeasure ν]
    (α : Ω → X) (β : Ω → StrongDual 𝕜 X) (hα : ∀ ω, ‖α ω‖ ≤ 1) (hβ : ∀ ω, ‖β ω‖ ≤ 1)
    (hαm : ∀ y r, MeasurableSet {ω | ‖α ω - y‖ ≤ r})
    (hβm : ∀ g r, MeasurableSet {ω | ‖β ω - g‖ ≤ r}) {ε : ℝ} (hε : 0 < ε) :
    ∃ w ∈ projTensor 𝕜 X, ∀ T : X →L[𝕜] X,
      AEStronglyMeasurable (fun ω => β ω (T (α ω))) ν →
      ‖∫ ω, β ω (T (α ω)) ∂ν - w T‖ ≤ ε * (2 + ε) * ‖T‖ * ν.real univ := by
  classical
  obtain ⟨y, hy, hyc⟩ := exists_seq_cover_closedBall (E := X) hε
  obtain ⟨g, hg, hgc⟩ := exists_seq_cover_closedBall (E := StrongDual 𝕜 X) hε
  have hp : ∀ ω, ∃ k, ‖α ω - y k‖ ≤ ε := fun ω => hyc _ (hα ω)
  have hq : ∀ ω, ∃ l, ‖β ω - g l‖ ≤ ε := fun ω => hgc _ (hβ ω)
  let p : Ω → ℕ := fun ω => Nat.find (hp ω)
  let q : Ω → ℕ := fun ω => Nat.find (hq ω)
  have hpm : Measurable p := measurable_find hp fun k => hαm (y k) ε
  have hqm : Measurable q := measurable_find hq fun l => hβm (g l) ε
  let Φ : Ω → ℕ × ℕ := fun ω => (p ω, q ω)
  have hΦ : Measurable Φ := hpm.prodMk hqm
  let ν' : Measure (ℕ × ℕ) := ν.map Φ
  have hsum : Summable fun j : ℕ × ℕ => ν'.real {j} := by
    refine ENNReal.summable_toReal (ne_top_of_le_ne_top (measure_ne_top ν' univ) ?_)
    exact tsum_measure_le_measure_univ (fun j => (measurableSet_singleton j).nullMeasurableSet)
      fun i j hij => (Set.disjoint_singleton.mpr hij).aedisjoint
  let a : ℕ × ℕ → StrongDual 𝕜 (X →L[𝕜] X) := fun j => (ν'.real {j} : 𝕜) • ev (y j.1) (g j.2)
  have ha : ∀ j, ‖a j‖ ≤ ν'.real {j} * ((1 + ε) * (1 + ε)) := fun j => by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun T => ?_
    simp only [a, smul_apply, ev_apply, smul_eq_mul, norm_mul,
      RCLike.norm_ofReal, abs_of_nonneg measureReal_nonneg, mul_assoc]
    gcongr
    calc ‖g j.2 (T (y j.1))‖ ≤ ‖g j.2‖ * ‖T‖ * ‖y j.1‖ := norm_apply_apply_le _ _ _
      _ ≤ (1 + ε) * ‖T‖ * (1 + ε) := by gcongr <;> simp [hg, hy]
      _ = (1 + ε) * ((1 + ε) * ‖T‖) := by ring
  have hasum : Summable a :=
    Summable.of_norm_bounded (E := StrongDual 𝕜 (X →L[𝕜] X)) (hsum.mul_right _) ha
  refine ⟨∑' j, a j, ?_, fun T hT => ?_⟩
  · exact isClosed_projTensor.mem_of_tendsto hasum.hasSum (Eventually.of_forall fun s =>
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (ev_mem_projTensor _ _))
  let c : ℕ × ℕ → 𝕜 := fun j => g j.2 (T (y j.1))
  have hcb : ∀ j, ‖c j‖ ≤ (1 + ε) * ‖T‖ * (1 + ε) := fun j =>
    (norm_apply_apply_le _ _ _).trans (by gcongr <;> simp [hg, hy])
  have hcm : Measurable c := measurable_of_countable c
  have hc' : Integrable c ν' := Integrable.of_bound hcm.aestronglyMeasurable _
    (Eventually.of_forall hcb)
  have h1 : (∑' j, a j) T = ∫ ω, c (Φ ω) ∂ν := by
    change (ContinuousLinearMap.apply 𝕜 𝕜 T) (∑' j, a j) = _
    rw [((ContinuousLinearMap.apply 𝕜 𝕜 T).hasSum hasum.hasSum).tsum_eq.symm, ← integral_map hΦ.aemeasurable hcm.aestronglyMeasurable,
      integral_countable hc']
    congr 1 with j
    simp [a, c, RCLike.real_smul_eq_coe_mul]
  have hfi : Integrable (fun ω => β ω (T (α ω))) ν := Integrable.of_bound hT ‖T‖
    (Eventually.of_forall fun ω => (norm_apply_apply_le _ _ _).trans <| by
      calc ‖β ω‖ * ‖T‖ * ‖α ω‖ ≤ 1 * ‖T‖ * 1 := by gcongr <;> simp [hα, hβ]
        _ = ‖T‖ := by ring)
  have hci : Integrable (fun ω => c (Φ ω)) ν := Integrable.of_bound
    (hcm.comp hΦ).aestronglyMeasurable _ (Eventually.of_forall fun ω => hcb (Φ ω))
  rw [h1, ← integral_sub hfi hci]
  refine norm_integral_le_of_norm_le_const (C := ε * (2 + ε) * ‖T‖)
    (Eventually.of_forall fun ω => ?_)
  have hpω : ‖α ω - y (p ω)‖ ≤ ε := Nat.find_spec (hp ω)
  have hqω : ‖β ω - g (q ω)‖ ≤ ε := Nat.find_spec (hq ω)
  have hsplit : β ω (T (α ω)) - c (Φ ω) =
      β ω (T (α ω - y (p ω))) + (β ω - g (q ω)) (T (y (p ω))) := by
    simp only [c, Φ, map_sub, sub_apply]
    ring
  rw [hsplit]
  calc ‖β ω (T (α ω - y (p ω))) + (β ω - g (q ω)) (T (y (p ω)))‖
      ≤ ‖β ω (T (α ω - y (p ω)))‖ + ‖(β ω - g (q ω)) (T (y (p ω)))‖ := norm_add_le _ _
    _ ≤ ‖β ω‖ * ‖T‖ * ‖α ω - y (p ω)‖ + ‖β ω - g (q ω)‖ * ‖T‖ * ‖y (p ω)‖ :=
        add_le_add (norm_apply_apply_le _ _ _) (norm_apply_apply_le _ _ _)
    _ ≤ 1 * ‖T‖ * ε + ε * ‖T‖ * (1 + ε) := by
        gcongr
        · exact hβ ω
        · exact hy _
    _ = ε * (2 + ε) * ‖T‖ := by ring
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
open Filter Topology Set
namespace NormAttainment
variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
variable (𝕜 X) in
def weakBall : Set (WeakSpace 𝕜 X) := (toWeakSpace 𝕜 X).symm ⁻¹' Metric.closedBall 0 1
variable (𝕜 X) in
def weakStarBall : Set (WeakDual 𝕜 X) := WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 1
lemma mem_weakBall {x : WeakSpace 𝕜 X} : x ∈ weakBall 𝕜 X ↔ ‖(toWeakSpace 𝕜 X).symm x‖ ≤ 1 := by
  simp [weakBall]
lemma mem_weakStarBall {f : WeakDual 𝕜 X} :
    f ∈ weakStarBall 𝕜 X ↔ ‖WeakDual.toStrongDual f‖ ≤ 1 := by
  simp [weakStarBall]
lemma isCompact_weakBall (hX : IsReflexive 𝕜 X) : IsCompact (weakBall 𝕜 X) := by
  have h := isCompact_closedBall_weakSpace hX
  rwa [LinearEquiv.image_eq_preimage_symm] at h
lemma isCompact_weakStarBall : IsCompact (weakStarBall 𝕜 X) :=
  WeakDual.isCompact_closedBall 0 1
lemma zero_mem_weakBall : (0 : WeakSpace 𝕜 X) ∈ weakBall 𝕜 X := by
  simp [mem_weakBall]
lemma zero_mem_weakStarBall : (0 : WeakDual 𝕜 X) ∈ weakStarBall 𝕜 X := by
  simp [mem_weakStarBall]
variable (𝕜 X) in
abbrev Omega : Type _ := weakBall 𝕜 X × weakStarBall 𝕜 X × Bool
lemma compactSpace_omega (hX : IsReflexive 𝕜 X) : CompactSpace (Omega 𝕜 X) := by
  have : CompactSpace (weakBall 𝕜 X) := isCompact_iff_compactSpace.mp (isCompact_weakBall hX)
  have : CompactSpace (weakStarBall 𝕜 X) := isCompact_iff_compactSpace.mp isCompact_weakStarBall
  infer_instance
example : T2Space (Omega 𝕜 X) := inferInstance
lemma continuous_apply_toWeakSpace_symm (f : StrongDual 𝕜 X) :
    Continuous fun x : WeakSpace 𝕜 X => f ((toWeakSpace 𝕜 X).symm x) := by
  exact WeakBilin.eval_continuous (topDualPairing 𝕜 X).flip f
lemma isClosed_setOf_norm_sub_le (y : X) (r : ℝ) :
    IsClosed {x : WeakSpace 𝕜 X | ‖(toWeakSpace 𝕜 X).symm x - y‖ ≤ r} := by
  have : {x : WeakSpace 𝕜 X | ‖(toWeakSpace 𝕜 X).symm x - y‖ ≤ r} =
      ⋂ f ∈ {f : StrongDual 𝕜 X | ‖f‖ ≤ 1},
        {x : WeakSpace 𝕜 X | ‖f ((toWeakSpace 𝕜 X).symm x) - f y‖ ≤ r} := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter]
    constructor
    · intro hx f hf
      rw [← map_sub]
      calc ‖f ((toWeakSpace 𝕜 X).symm x - y)‖ ≤ ‖f‖ * ‖(toWeakSpace 𝕜 X).symm x - y‖ :=
            f.le_opNorm _
        _ ≤ 1 * r := mul_le_mul hf hx (norm_nonneg _) zero_le_one
        _ = r := one_mul r
    · intro hx
      obtain ⟨g, hg, hgv⟩ := exists_dual_vector'' 𝕜 ((toWeakSpace 𝕜 X).symm x - y)
      have := hx g hg
      rwa [← map_sub, hgv, RCLike.norm_ofReal, abs_norm] at this
  rw [this]
  exact isClosed_biInter fun f _ =>
    isClosed_le ((continuous_apply_toWeakSpace_symm f).sub continuous_const).norm continuous_const
lemma continuous_compactOperator_weakBall {K : X →L[𝕜] X} (hK : IsCompactOperator K) :
    Continuous fun x : weakBall 𝕜 X => K ((toWeakSpace 𝕜 X).symm x) := by
  set L := closure (K '' Metric.closedBall (0 : X) 1)
  have hL : IsCompact L := hK.isCompact_closure_image_closedBall 1
  have hmem : ∀ x : weakBall 𝕜 X, K ((toWeakSpace 𝕜 X).symm x) ∈ L := fun x =>
    subset_closure ⟨_, mem_closedBall_zero_iff.mpr (mem_weakBall.mp x.2), rfl⟩
  have : CompactSpace L := isCompact_iff_compactSpace.mp hL
  have hcws : Continuous (toWeakSpace 𝕜 X) :=
    WeakBilin.continuous_of_continuous_eval (topDualPairing 𝕜 X).flip fun f => f.continuous
  have he : IsClosedEmbedding fun v : L => toWeakSpace 𝕜 X (v : X) :=
    (hcws.comp continuous_subtype_val).isClosedEmbedding
      fun v w h => Subtype.ext ((toWeakSpace 𝕜 X).injective h)
  let g : weakBall 𝕜 X → L := fun x => ⟨K ((toWeakSpace 𝕜 X).symm x), hmem x⟩
  have hg : Continuous g := by
    rw [he.isEmbedding.continuous_iff]
    have : Continuous fun x : weakBall 𝕜 X => WeakSpace.map K (x : WeakSpace 𝕜 X) :=
      (WeakSpace.map K).continuous.comp continuous_subtype_val
    exact this.congr fun x => WeakSpace.map_apply K _
  exact continuous_subtype_val.comp hg
lemma continuous_eval_weakStarBall :
    Continuous fun p : X × weakStarBall 𝕜 X => (p.2 : WeakDual 𝕜 X) p.1 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨v₀, f₀⟩
  have h1 : Continuous fun p : X × weakStarBall 𝕜 X => (p.2 : WeakDual 𝕜 X) v₀ :=
    Continuous.comp (g := fun f : WeakDual 𝕜 X => f v₀)
      (WeakBilin.eval_continuous (topDualPairing 𝕜 X) v₀) (continuous_subtype_val.comp continuous_snd)
  have h2 : Tendsto (fun p : X × weakStarBall 𝕜 X => (p.2 : WeakDual 𝕜 X) (p.1 - v₀))
      (𝓝 (v₀, f₀)) (𝓝 0) := by
    refine squeeze_zero_norm (a := fun p : X × weakStarBall 𝕜 X => ‖p.1 - v₀‖) (fun p => ?_) ?_
    · have hp : ‖WeakDual.toStrongDual (p.2 : WeakDual 𝕜 X)‖ ≤ 1 := mem_weakStarBall.mp p.2.2
      calc ‖(p.2 : WeakDual 𝕜 X) (p.1 - v₀)‖
          = ‖WeakDual.toStrongDual (p.2 : WeakDual 𝕜 X) (p.1 - v₀)‖ := rfl
        _ ≤ ‖WeakDual.toStrongDual (p.2 : WeakDual 𝕜 X)‖ * ‖p.1 - v₀‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 * ‖p.1 - v₀‖ := by gcongr
        _ = ‖p.1 - v₀‖ := one_mul _
    · have : Continuous fun p : X × weakStarBall 𝕜 X => ‖p.1 - v₀‖ :=
        (continuous_fst.sub continuous_const).norm
      simpa using this.tendsto (v₀, f₀)
  have h3 := (h1.tendsto (v₀, f₀)).add h2
  rw [add_zero] at h3
  refine h3.congr fun p => ?_
  simp [map_sub]
end NormAttainment
end
section
noncomputable section
open MeasureTheory Filter Topology Set
namespace NormAttainment
universe u v
variable {𝕜 : Type u} [RCLike 𝕜] {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
namespace Omega
def pt (ω : Omega 𝕜 X) : X := (toWeakSpace 𝕜 X).symm ω.1
def fnW (ω : Omega 𝕜 X) : WeakDual 𝕜 X := ((boolSign ω.2.2 : ℝ) : 𝕜) • (ω.2.1 : WeakDual 𝕜 X)
def fn (ω : Omega 𝕜 X) : StrongDual 𝕜 X := WeakDual.toStrongDual ω.fnW
lemma fn_apply (ω : Omega 𝕜 X) (v : X) :
    ω.fn v = ((boolSign ω.2.2 : ℝ) : 𝕜) * (ω.2.1 : WeakDual 𝕜 X) v :=
  rfl
lemma norm_pt_le (ω : Omega 𝕜 X) : ‖ω.pt‖ ≤ 1 := mem_weakBall.mp ω.1.2
lemma norm_fn_le (ω : Omega 𝕜 X) : ‖ω.fn‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  have hf : ‖WeakDual.toStrongDual (ω.2.1 : WeakDual 𝕜 X)‖ ≤ 1 := mem_weakStarBall.mp ω.2.1.2
  rw [fn_apply, norm_mul, RCLike.norm_ofReal, abs_boolSign, one_mul]
  calc ‖(ω.2.1 : WeakDual 𝕜 X) v‖ = ‖WeakDual.toStrongDual (ω.2.1 : WeakDual 𝕜 X) v‖ := rfl
    _ ≤ ‖WeakDual.toStrongDual (ω.2.1 : WeakDual 𝕜 X)‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * ‖v‖ := by gcongr
lemma continuous_sign : Continuous fun ω : Omega 𝕜 X => ((boolSign ω.2.2 : ℝ) : 𝕜) :=
  (continuous_of_discreteTopology (f := fun s : Bool => ((boolSign s : ℝ) : 𝕜))).comp
    (continuous_snd.comp continuous_snd)
lemma continuous_fnW : Continuous (fnW : Omega 𝕜 X → WeakDual 𝕜 X) :=
  continuous_sign.smul (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))
lemma isClosed_setOf_norm_pt_sub_le (y : X) (r : ℝ) :
    IsClosed {ω : Omega 𝕜 X | ‖ω.pt - y‖ ≤ r} :=
  (isClosed_setOf_norm_sub_le y r).preimage (continuous_subtype_val.comp continuous_fst)
lemma isClosed_setOf_norm_fn_sub_le (g : StrongDual 𝕜 X) (r : ℝ) :
    IsClosed {ω : Omega 𝕜 X | ‖ω.fn - g‖ ≤ r} := by
  have := (WeakDual.isClosed_closedBall g r).preimage continuous_fnW
  convert this using 1
  ext ω
  simp only [Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm]
  rfl
lemma continuous_fn_apply_pt {K : X →L[𝕜] X} (hK : IsCompactOperator K) :
    Continuous fun ω : Omega 𝕜 X => ω.fn (K ω.pt) := by
  have h1 : Continuous fun ω : Omega 𝕜 X => (K ω.pt, ω.2.1) :=
    ((continuous_compactOperator_weakBall hK).comp continuous_fst).prodMk
      (continuous_fst.comp continuous_snd)
  have h2 := continuous_eval_weakStarBall.comp h1
  exact (continuous_sign.mul h2).congr fun ω => (fn_apply ω _).symm
def mk (x : X) (hx : ‖x‖ ≤ 1) (f : StrongDual 𝕜 X) (hf : ‖f‖ ≤ 1) (s : Bool) : Omega 𝕜 X :=
  (⟨toWeakSpace 𝕜 X x, mem_weakBall.mpr (by simpa using hx)⟩,
    ⟨StrongDual.toWeakDual f, mem_weakStarBall.mpr (by simpa using hf)⟩, s)
@[simp] lemma pt_mk (x : X) (hx : ‖x‖ ≤ 1) (f : StrongDual 𝕜 X) (hf : ‖f‖ ≤ 1) (s : Bool) :
    (mk x hx f hf s).pt = x := by
  simp [mk, pt]
lemma fn_mk_apply (x : X) (hx : ‖x‖ ≤ 1) (f : StrongDual 𝕜 X) (hf : ‖f‖ ≤ 1) (s : Bool)
    (v : X) : (mk x hx f hf s).fn v = ((boolSign s : ℝ) : 𝕜) * f v := by
  rw [fn_apply]
  rfl
end Omega
theorem exists_measure_compactOperator (hX : IsReflexive 𝕜 X) (φ : StrongDual 𝕜 (X →L[𝕜] X)) :
    ∃ (Ω : Type (max u v)) (_ : MeasurableSpace Ω) (ν : Measure Ω) (α : Ω → X)
      (β : Ω → StrongDual 𝕜 X), IsFiniteMeasure ν ∧ (∀ ω, ‖α ω‖ ≤ 1) ∧ (∀ ω, ‖β ω‖ ≤ 1) ∧
      (∀ y r, MeasurableSet {ω | ‖α ω - y‖ ≤ r}) ∧
      (∀ g r, MeasurableSet {ω | ‖β ω - g‖ ≤ r}) ∧
      ∀ K : X →L[𝕜] X, IsCompactOperator K →
        AEStronglyMeasurable (fun ω => β ω (K (α ω))) ν ∧ φ K = ∫ ω, β ω (K (α ω)) ∂ν := by
  let _ : MeasurableSpace (Omega 𝕜 X) := borel _
  have _ : BorelSpace (Omega 𝕜 X) := ⟨rfl⟩
  have _ : CompactSpace (Omega 𝕜 X) := compactSpace_omega hX
  let _ : Module ℝ (compactOperator (RingHom.id 𝕜) X X) :=
    Module.compHom (compactOperator (RingHom.id 𝕜) X X) (algebraMap ℝ 𝕜)
  have hsmul : ∀ (r : ℝ) (K : compactOperator (RingHom.id 𝕜) X X),
      ((r • K : compactOperator (RingHom.id 𝕜) X X) : X →L[𝕜] X) = (r : 𝕜) • (K : X →L[𝕜] X) :=
    fun r K => rfl
  let A : compactOperator (RingHom.id 𝕜) X X →ₗ[ℝ] C(Omega 𝕜 X, ℝ) :=
    { toFun := fun K => ⟨fun ω => RCLike.re (ω.fn ((K : X →L[𝕜] X) ω.pt)),
        RCLike.continuous_re.comp (Omega.continuous_fn_apply_pt K.2)⟩
      map_add' := fun K K' => by
        ext ω
        change RCLike.re (ω.fn ((K : X →L[𝕜] X) ω.pt + (K' : X →L[𝕜] X) ω.pt)) = RCLike.re (ω.fn ((K : X →L[𝕜] X) ω.pt)) + RCLike.re (ω.fn ((K' : X →L[𝕜] X) ω.pt))
        rw [map_add, map_add]
      map_smul' := fun r K => by
        ext ω
        simp [hsmul] }
  let ℓ : compactOperator (RingHom.id 𝕜) X X →ₗ[ℝ] ℝ :=
    { toFun := fun K => RCLike.re (φ K)
      map_add' := fun K K' => by simp only [Submodule.coe_add, map_add]
      map_smul' := fun r K => by simp [hsmul] }
  have hA : ∀ K ω, A K ω = RCLike.re (ω.fn ((K : X →L[𝕜] X) ω.pt)) := fun K ω => rfl
  have hpos : ∀ K c, (∀ ω, 0 ≤ A K ω + c) → 0 ≤ ℓ K + c * ‖φ‖ := by
    intro K c hKc
    have hle : ∀ x : X, ‖x‖ ≤ 1 → ‖(K : X →L[𝕜] X) x‖ ≤ c := by
      intro x hx
      obtain ⟨f, hf, hfx⟩ := exists_dual_vector'' 𝕜 ((K : X →L[𝕜] X) x)
      have h1 := hKc (Omega.mk x hx f hf false)
      rw [hA, Omega.pt_mk, Omega.fn_mk_apply, hfx] at h1
      simp only [boolSign_false, RCLike.ofReal_one, neg_mul, one_mul, map_neg,
        RCLike.ofReal_re] at h1
      linarith
    have hc : 0 ≤ c := (norm_nonneg _).trans (hle 0 (by simp))
    have hK : ‖(K : X →L[𝕜] X)‖ ≤ c :=
      ContinuousLinearMap.opNorm_le_of_unit_norm hc fun x hx => hle x hx.le
    have h2 : -RCLike.re (φ K) ≤ ‖φ‖ * c :=
      calc -RCLike.re (φ K) ≤ |RCLike.re (φ K)| := neg_le_abs _
        _ ≤ ‖φ K‖ := RCLike.abs_re_le_norm _
        _ ≤ ‖φ‖ * ‖(K : X →L[𝕜] X)‖ := φ.le_opNorm _
        _ ≤ ‖φ‖ * c := by gcongr
    change 0 ≤ RCLike.re (φ K) + c * ‖φ‖
    linarith
  obtain ⟨ν, hν, -, hνA⟩ := exists_measure_of_nonneg A ℓ ‖φ‖ hpos
  refine ⟨Omega 𝕜 X, borel _, ν, Omega.pt, Omega.fn, hν, Omega.norm_pt_le, Omega.norm_fn_le,
    fun y r => (Omega.isClosed_setOf_norm_pt_sub_le y r).measurableSet,
    fun g r => (Omega.isClosed_setOf_norm_fn_sub_le g r).measurableSet, fun K hK => ?_⟩
  have hcont := Omega.continuous_fn_apply_pt (𝕜 := 𝕜) hK
  refine ⟨hcont.aestronglyMeasurable, ?_⟩
  have hint : Integrable (fun ω : Omega 𝕜 X => ω.fn (K ω.pt)) ν :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hre : ∀ K' : X →L[𝕜] X, IsCompactOperator K' →
      ∫ ω, RCLike.re ((ω : Omega 𝕜 X).fn (K' ω.pt)) ∂ν = RCLike.re (φ K') :=
    fun K' hK' => hνA ⟨K', hK'⟩
  have hIK : IsCompactOperator (-(RCLike.I : 𝕜) • K) := hK.smul _
  apply RCLike.ext
  · rw [← integral_re hint, hre K hK]
  · rw [← integral_im hint]
    have := hre _ hIK
    simp only [smul_apply, map_smul, smul_eq_mul, neg_mul, map_neg, RCLike.I_mul_re,
      neg_neg] at this
    rw [this]
end NormAttainment
end
section
noncomputable section
open MeasureTheory Filter Topology Set
namespace NormAttainment
variable {𝕜 : Type*} [RCLike 𝕜]
theorem projTensor_eq_top {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [TopologicalSpace.SeparableSpace X] (hX : IsReflexive 𝕜 X) (hT : IsScalarPlusCompact 𝕜 X)
    (hz : HasScalarTrace 𝕜 X) : projTensor 𝕜 X = ⊤ := by
  have := separableSpace_dual_of_isReflexive hX
  obtain ⟨z, hzmem, hzI, hzK⟩ := hz
  set I := ContinuousLinearMap.id 𝕜 X
  have hKT : ∀ T : X →L[𝕜] X, IsCompactOperator (T - z T • I) := by
    intro T
    obtain ⟨c, K, hK, rfl⟩ := hT T
    have : z (c • I + K) = c := by
      rw [map_add, map_smul, hzI, hzK K hK, smul_eq_mul, mul_one, add_zero]
    rw [this, add_sub_cancel_left]
    exact hK
  have hnormKT : ∀ T : X →L[𝕜] X, ‖T - z T • I‖ ≤ (1 + ‖z‖) * ‖T‖ := by
    intro T
    calc ‖T - z T • I‖ ≤ ‖T‖ + ‖z T • I‖ := norm_sub_le _ _
      _ ≤ ‖T‖ + ‖z T‖ * ‖I‖ := by gcongr; exact ContinuousLinearMap.opNorm_smul_le _ _
      _ ≤ ‖T‖ + ‖z‖ * ‖T‖ * 1 := by
          gcongr
          · exact z.le_opNorm T
          · exact ContinuousLinearMap.norm_id_le
      _ = (1 + ‖z‖) * ‖T‖ := by ring
  rw [eq_top_iff]
  intro φ _
  suffices hχ : φ - φ I • z ∈ projTensor 𝕜 X by
    simpa using add_mem hχ (Submodule.smul_mem _ (φ I) hzmem)
  obtain ⟨Ω, _, ν, α, β, hν, hα, hβ, hαm, hβm, hrep⟩ := exists_measure_compactOperator hX φ
  rw [← SetLike.mem_coe, ← isClosed_projTensor.closure_eq]
  refine (Metric.mem_closure_iff (α := StrongDual 𝕜 (X →L[𝕜] X))).mpr fun δ hδ => ?_
  set C := 3 * (1 + ‖z‖) * (ν.real univ + 1)
  have hC : 0 < C := by positivity
  set ε := min 1 (δ / (2 * C))
  have hε : 0 < ε := lt_min one_pos (div_pos hδ (by positivity))
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεC : ε * C ≤ δ / 2 := by
    calc ε * C ≤ δ / (2 * C) * C := by gcongr; exact min_le_right _ _
      _ = δ / 2 := by field_simp
  obtain ⟨w, hw, hwT⟩ := exists_mem_projTensor_norm_integral_sub_le ν α β hα hβ hαm hβm hε
  refine ⟨w - w I • z, sub_mem hw (Submodule.smul_mem _ _ hzmem), ?_⟩
  have key : ∀ T : X →L[𝕜] X, ‖((φ - φ I • z) - (w - w I • z)) T‖ ≤
      ε * (2 + ε) * (1 + ‖z‖) * ν.real univ * ‖T‖ := by
    intro T
    obtain ⟨hmeas, hφ⟩ := hrep _ (hKT T)
    have h1 : ((φ - φ I • z) - (w - w I • z)) T = φ (T - z T • I) - w (T - z T • I) := by
      simp only [sub_apply, smul_apply, smul_eq_mul, map_sub, map_smul]
      ring
    rw [h1, hφ]
    calc ‖∫ ω, β ω ((T - z T • I) (α ω)) ∂ν - w (T - z T • I)‖
        ≤ ε * (2 + ε) * ‖T - z T • I‖ * ν.real univ := hwT _ hmeas
      _ ≤ ε * (2 + ε) * ((1 + ‖z‖) * ‖T‖) * ν.real univ := by gcongr; exact hnormKT T
      _ = ε * (2 + ε) * (1 + ‖z‖) * ν.real univ * ‖T‖ := by ring
  refine (dist_eq_norm (E := StrongDual 𝕜 (X →L[𝕜] X)) _ _).trans_lt ?_
  calc ‖(φ - φ I • z) - (w - w I • z)‖ ≤ ε * (2 + ε) * (1 + ‖z‖) * ν.real univ :=
        ContinuousLinearMap.opNorm_le_bound _ (by positivity) key
    _ ≤ ε * C := by
        have h3 : 2 + ε ≤ 3 := by linarith
        have h4 : ν.real univ ≤ ν.real univ + 1 := by linarith
        calc ε * (2 + ε) * (1 + ‖z‖) * ν.real univ ≤ ε * 3 * (1 + ‖z‖) * (ν.real univ + 1) := by
              gcongr
          _ = ε * C := by ring
    _ ≤ δ / 2 := hεC
    _ < δ := by linarith
theorem isReflexive_opSpace {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] [TopologicalSpace.SeparableSpace X] (hX : IsReflexive 𝕜 X)
    (hT : IsScalarPlusCompact 𝕜 X) (hz : HasScalarTrace 𝕜 X) :
    IsReflexive 𝕜 (X →L[𝕜] X) :=
  isReflexive_opSpace_of_projTensor_eq_top hX (projTensor_eq_top hX hT hz)
end NormAttainment
end
section
noncomputable section
open Filter Topology
namespace NormAttainment
variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
theorem WeakTendsto.prodMk {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {u : ℕ → E}
    {v : ℕ → F} {x : E} {y : F} (hu : WeakTendsto 𝕜 u x) (hv : WeakTendsto 𝕜 v y) :
    WeakTendsto 𝕜 (fun n => (u n, v n)) (x, y) := by
  intro ψ
  have h : ∀ (a : E) (b : F), ψ (a, b) = ψ.comp (ContinuousLinearMap.inl 𝕜 E F) a +
      ψ.comp (ContinuousLinearMap.inr 𝕜 E F) b := by
    intro a b
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← map_add]
    simp
  simp only [h]
  exact (hu _).add (hv _)
theorem exists_convexCombination_sum_norm_le {a : ℕ → E} (ha : WeakTendsto 𝕜 a 0) (k₀ : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Finset ℕ) (w : ℕ → ℝ), (∀ k ∈ S, k₀ ≤ k) ∧ (∀ k, 0 ≤ w k) ∧ ∑ k ∈ S, w k = 1 ∧
      ∀ ψ : StrongDual 𝕜 E, ∑ k ∈ S, w k * ‖ψ (a k)‖ ≤ ε * ‖ψ‖ := by
  classical
  obtain ⟨M, hM⟩ := ha.exists_norm_le
  let K : Set (WeakDual 𝕜 E) := WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 1
  have : CompactSpace K := isCompact_iff_compactSpace.mp (WeakDual.isCompact_closedBall 0 1)
  have hK : ∀ φ : K, ‖WeakDual.toStrongDual (φ : WeakDual 𝕜 E)‖ ≤ 1 := fun φ => by
    have h := φ.2
    rwa [Set.mem_preimage, mem_closedBall_zero_iff] at h
  let f : ℕ → C(K, ℝ) := fun k =>
    ⟨fun φ => ‖(φ : WeakDual 𝕜 E) (a k)‖,
      ((WeakBilin.eval_continuous (topDualPairing 𝕜 E) (a k)).comp continuous_subtype_val).norm⟩
  have hfapp : ∀ k φ, f k φ = ‖WeakDual.toStrongDual (φ : WeakDual 𝕜 E) (a k)‖ :=
    fun k φ => rfl
  have hf : WeakTendsto ℝ f 0 := by
    refine weakTendsto_zero_of_tendsto_pointwise (C := max M 0) (fun k => ?_) fun φ => ?_
    · refine (ContinuousMap.norm_le _ (le_max_right _ _)).2 fun φ => ?_
      rw [hfapp, norm_norm]
      calc ‖WeakDual.toStrongDual (φ : WeakDual 𝕜 E) (a k)‖
          ≤ ‖WeakDual.toStrongDual (φ : WeakDual 𝕜 E)‖ * ‖a k‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 * max M 0 :=
            mul_le_mul (hK φ) ((hM k).trans (le_max_left _ _)) (norm_nonneg _) zero_le_one
        _ = max M 0 := one_mul _
    · have := (ha (WeakDual.toStrongDual (φ : WeakDual 𝕜 E))).norm
      simpa [hfapp] using this
  obtain ⟨s, w, hs, hw0, hw1, hsmall⟩ := exists_convexCombination_norm_lt hf k₀ hε
  have hsum : ∀ ψ' : StrongDual 𝕜 E, ‖ψ'‖ ≤ 1 → ∑ k ∈ s, w k * ‖ψ' (a k)‖ ≤ ε := by
    intro ψ' hψ'
    let φ : K := ⟨StrongDual.toWeakDual ψ', by simpa [K] using hψ'⟩
    have h1 := (ContinuousMap.norm_coe_le_norm _ φ).trans hsmall.le
    have h2 : (∑ n ∈ s, ((w n : ℝ) : ℝ) • f n) φ = ∑ k ∈ s, w k * ‖ψ' (a k)‖ := by
      simp [hfapp, φ]
    simp only [RCLike.ofReal_real_eq_id, id_eq] at h1
    rw [h2] at h1
    exact (Real.le_norm_self _).trans h1
  refine ⟨s, fun k => if k ∈ s then w k else 0, hs, fun k => ?_, ?_, fun ψ => ?_⟩
  · dsimp only
    split_ifs with h
    exacts [hw0 k h, le_rfl]
  · rw [← hw1]
    exact Finset.sum_congr rfl fun k hk => by simp [hk]
  · have hsum' : ∑ k ∈ s, (if k ∈ s then w k else 0) * ‖ψ (a k)‖ =
        ∑ k ∈ s, w k * ‖ψ (a k)‖ :=
      Finset.sum_congr rfl fun k hk => by simp [hk]
    rw [hsum']
    rcases eq_or_ne ψ 0 with rfl | hψ
    · simp
    have hψpos : 0 < ‖ψ‖ := norm_pos_iff.2 hψ
    have h := hsum (((‖ψ‖⁻¹ : ℝ) : 𝕜) • ψ) (by
      rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hψpos),
        inv_mul_cancel₀ hψpos.ne'])
    have h' : ∑ k ∈ s, w k * ‖(((‖ψ‖⁻¹ : ℝ) : 𝕜) • ψ) (a k)‖ =
        ‖ψ‖⁻¹ * ∑ k ∈ s, w k * ‖ψ (a k)‖ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_apply, smul_eq_mul, norm_mul, RCLike.norm_ofReal,
        abs_of_pos (inv_pos.2 hψpos)]
      ring
    rw [h', inv_mul_le_iff₀ hψpos] at h
    linarith
theorem exists_convexCombination_sum_norm_le_three {F G : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G] {a : ℕ → E}
    {b : ℕ → StrongDual 𝕜 F} {c : ℕ → StrongDual 𝕜 G} (ha : WeakTendsto 𝕜 a 0)
    (hb : WeakTendsto 𝕜 b 0) (hc : WeakTendsto 𝕜 c 0) (k₀ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Finset ℕ) (w : ℕ → ℝ), (∀ k ∈ S, k₀ ≤ k) ∧ (∀ k, 0 ≤ w k) ∧ ∑ k ∈ S, w k = 1 ∧
      (∀ g : StrongDual 𝕜 E, ∑ k ∈ S, w k * ‖g (a k)‖ ≤ ε * ‖g‖) ∧
      (∀ y : F, ∑ k ∈ S, w k * ‖b k y‖ ≤ ε * ‖y‖) ∧
      (∀ t : G, ∑ k ∈ S, w k * ‖c k t‖ ≤ ε * ‖t‖) := by
  obtain ⟨S, w, hS, hw0, hw1, hsum⟩ :=
    exists_convexCombination_sum_norm_le (ha.prodMk (hb.prodMk hc)) k₀ hε
  refine ⟨S, w, hS, hw0, hw1, fun g => ?_, fun y => ?_, fun t => ?_⟩
  · let ψ : StrongDual 𝕜 (E × StrongDual 𝕜 F × StrongDual 𝕜 G) :=
      g.comp (ContinuousLinearMap.fst 𝕜 E _)
    have hn : ‖ψ‖ ≤ ‖g‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun q =>
      (g.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_fst_le q) (norm_nonneg _))
    exact (hsum ψ).trans (mul_le_mul_of_nonneg_left hn hε.le)
  · let ψ : StrongDual 𝕜 (E × StrongDual 𝕜 F × StrongDual 𝕜 G) :=
      (NormedSpace.inclusionInDoubleDual 𝕜 F y).comp
        ((ContinuousLinearMap.fst 𝕜 _ _).comp (ContinuousLinearMap.snd 𝕜 E _))
    have hn : ‖ψ‖ ≤ ‖y‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun q => by
      rw [mul_comm]
      exact (q.2.1.le_opNorm _).trans (mul_le_mul_of_nonneg_right
        ((norm_fst_le q.2).trans (norm_snd_le q)) (norm_nonneg _))
    exact (hsum ψ).trans (mul_le_mul_of_nonneg_left hn hε.le)
  · let ψ : StrongDual 𝕜 (E × StrongDual 𝕜 F × StrongDual 𝕜 G) :=
      (NormedSpace.inclusionInDoubleDual 𝕜 G t).comp
        ((ContinuousLinearMap.snd 𝕜 _ _).comp (ContinuousLinearMap.snd 𝕜 E _))
    have hn : ‖ψ‖ ≤ ‖t‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun q => by
      rw [mul_comm]
      exact (q.2.2.le_opNorm _).trans (mul_le_mul_of_nonneg_right
        ((norm_snd_le q.2).trans (norm_snd_le q)) (norm_nonneg _))
    exact (hsum ψ).trans (mul_le_mul_of_nonneg_left hn hε.le)
end NormAttainment
end
section
noncomputable section
open Filter Topology
namespace NormAttainment
theorem exists_strictMono_pairwise {S : ℕ → Prop} (hS : ∀ᶠ k in atTop, S k)
    {Q : ℕ → ℕ → Prop} (hQ : ∀ j, ∀ᶠ k in atTop, Q j k ∧ Q k j) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ i, S (φ i)) ∧ ∀ i j, i ≠ j → Q (φ i) (φ j) := by
  classical
  have h : ∀ F : Finset ℕ, ∃ k, S k ∧ ∀ j ∈ F, j < k ∧ Q j k ∧ Q k j := fun F =>
    (hS.and ((eventually_all_finset F).2 fun j _ =>
      (eventually_gt_atTop j).and (hQ j))).exists
  choose next hnext using h
  let F : ℕ → Finset ℕ := fun n =>
    Nat.rec (motive := fun _ => Finset ℕ) ∅ (fun _ F => insert (next F) F) n
  have hF : ∀ n, F (n + 1) = insert (next (F n)) (F n) := fun n => rfl
  have hmem : ∀ i j, i < j → next (F i) ∈ F j := by
    intro i j hij
    induction j with
    | zero => omega
    | succ j ih =>
      rw [hF]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hij with h | h
      · exact Finset.mem_insert_of_mem (ih h)
      · subst h
        exact Finset.mem_insert_self _ _
  have key : ∀ i j, i < j → next (F i) < next (F j) ∧ Q (next (F i)) (next (F j)) ∧
      Q (next (F j)) (next (F i)) := fun i j hij => (hnext (F j)).2 _ (hmem i j hij)
  refine ⟨fun n => next (F n), fun i j hij => (key i j hij).1, fun i => (hnext (F i)).1,
    fun i j hij => ?_⟩
  rcases lt_or_gt_of_ne hij with h | h
  · exact (key i j h).2.1
  · exact (key j i h).2.2
section Accum
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
def accum (step : ℕ → Finset α × Finset β → Finset α × Finset β) : ℕ → Finset α × Finset β
  | 0 => (∅, ∅)
  | n + 1 => ((accum step n).1 ∪ (step n (accum step n)).1,
      (accum step n).2 ∪ (step n (accum step n)).2)
theorem accum_mono (step : ℕ → Finset α × Finset β → Finset α × Finset β) {m n : ℕ}
    (h : m ≤ n) : (accum step m).1 ⊆ (accum step n).1 ∧ (accum step m).2 ⊆ (accum step n).2 := by
  induction h with
  | refl => exact ⟨subset_rfl, subset_rfl⟩
  | step _ ih => exact ⟨ih.1.trans Finset.subset_union_left, ih.2.trans Finset.subset_union_left⟩
theorem step_subset_accum (step : ℕ → Finset α × Finset β → Finset α × Finset β) {m n : ℕ}
    (h : m < n) : (step m (accum step m)).1 ⊆ (accum step n).1 ∧
      (step m (accum step m)).2 ⊆ (accum step n).2 := by
  have h1 := accum_mono step (Nat.succ_le_of_lt h)
  exact ⟨Finset.subset_union_right.trans h1.1, Finset.subset_union_right.trans h1.2⟩
end Accum
theorem exists_accum_choice {α β : Type*} {Fam : ℕ → Finset α × Finset β → Type*}
    (hne : ∀ n s, Nonempty (Fam n s)) (out : ∀ n s, Fam n s → Finset α × Finset β) :
    ∃ (st : ℕ → Finset α × Finset β) (G : ∀ n, Fam n (st n)), ∀ m n, m < n →
      (out m (st m) (G m)).1 ⊆ (st n).1 ∧ (out m (st m) (G m)).2 ⊆ (st n).2 := by
  classical
  let step : ℕ → Finset α × Finset β → Finset α × Finset β := fun n s =>
    out n s (Classical.choice (hne n s))
  exact ⟨accum step, fun n => Classical.choice (hne n (accum step n)),
    fun m n h => step_subset_accum step h⟩
theorem exists_forall_norm_le_of_denseRange {E G ι : Type*} [PseudoMetricSpace E]
    [SeminormedAddCommGroup G] {I : ℕ → ι → Prop} {L : ℕ → ι → E → G} {C : ℝ}
    (hL : ∀ n i, I n i → ∀ x y, ‖L n i x - L n i y‖ ≤ C * dist x y) {d : ℕ → E}
    (hd : DenseRange d) (hsmall : ∀ n i, I n i → ∀ j ≤ n, ‖L n i (d j)‖ ≤ 1 / ((n : ℝ) + 1))
    (x : E) {ε : ℝ} (hε : 0 < ε) : ∃ n₀, ∀ n ≥ n₀, ∀ i, I n i → ‖L n i x‖ ≤ ε := by
  have hC : 0 < |C| + 1 := by positivity
  obtain ⟨j, hj⟩ := hd.exists_dist_lt x (show 0 < ε / (2 * (|C| + 1)) by positivity)
  obtain ⟨n₁, hn₁⟩ := exists_nat_one_div_lt (show 0 < ε / 2 by positivity)
  refine ⟨max j n₁, fun n hn i hi => ?_⟩
  have h1 := hsmall n i hi j (le_of_max_le_left hn)
  have h2 := hL n i hi x (d j)
  have h3 : 1 / ((n : ℝ) + 1) ≤ 1 / ((n₁ : ℝ) + 1) := by
    gcongr
    exact_mod_cast le_of_max_le_right hn
  have h4 : C * dist x (d j) ≤ ε / 2 := by
    calc C * dist x (d j) ≤ (|C| + 1) * dist x (d j) :=
          mul_le_mul_of_nonneg_right ((le_abs_self C).trans (by linarith)) dist_nonneg
      _ ≤ (|C| + 1) * (ε / (2 * (|C| + 1))) := by gcongr
      _ = ε / 2 := by field_simp
  calc ‖L n i x‖ ≤ ‖L n i x - L n i (d j)‖ + ‖L n i (d j)‖ := norm_le_norm_sub_add _ _
    _ ≤ ε := by linarith
end NormAttainment
end
section
noncomputable section
open Filter Topology
namespace NormAttainment
variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
theorem exists_partition [TopologicalSpace.SeparableSpace X] (hX : IsReflexive 𝕜 X)
    (N : EquivNorm 𝕜 X) (ρ : ℝ) {r d : ℝ} (hr : 0 < r) (hd : 0 < d) :
    Nonempty (Partition N ρ r d) := by
  classical
  have := separableSpace_dual_of_isReflexive hX
  obtain ⟨q, hq⟩ := TopologicalSpace.exists_dense_seq (X × StrongDual 𝕜 X × 𝕜)
  let q' : ℕ → Param 𝕜 X := fun n => ⟨(q n).1, (q n).2.1, (q n).2.2⟩
  have hdense : ∀ (p : Param 𝕜 X) {ε : ℝ}, 0 < ε → ∃ n, Param.D N p (q' n) < ε := by
    intro p ε hε
    have hu := N.upper_pos
    have hu' := N.dual.upper_pos
    set L := N.upper + N.dual.upper + 1 with hLdef
    have hL : 0 < L := by positivity
    obtain ⟨n, hn⟩ := hq.exists_dist_lt (p.x, p.f, p.a) (div_pos hε hL)
    rw [Prod.dist_eq, Prod.dist_eq, dist_eq_norm, dist_eq_norm, dist_eq_norm] at hn
    have h1 : ‖p.x - (q n).1‖ < ε / L := (le_max_left _ _).trans_lt hn
    have h2 : ‖p.f - (q n).2.1‖ < ε / L :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hn
    have h3 : ‖p.a - (q n).2.2‖ < ε / L :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hn
    refine ⟨n, ?_⟩
    calc Param.D N p (q' n)
        = N (p.x - (q n).1) + N.dual (p.f - (q n).2.1) + ‖p.a - (q n).2.2‖ := rfl
      _ ≤ N.upper * ‖p.x - (q n).1‖ + N.dual.upper * ‖p.f - (q n).2.1‖ +
          ‖p.a - (q n).2.2‖ := by
        gcongr
        · exact N.le_upper_mul _
        · exact N.dual.le_upper_mul _
      _ < N.upper * (ε / L) + N.dual.upper * (ε / L) + ε / L := by gcongr
      _ = ε := by rw [hLdef]; field_simp
  let reg : Param 𝕜 X → ℕ := fun p => Nat.find (hdense p (half_pos hr))
  let cel : Param 𝕜 X → ℕ := fun p => Nat.find (hdense p (half_pos hd))
  have hreg : ∀ p, Param.D N p (q' (reg p)) < r / 2 := fun p =>
    Nat.find_spec (hdense p (half_pos hr))
  have hreg_min : ∀ p i, i < reg p → ¬ Param.D N p (q' i) < r / 2 := fun p i hi =>
    Nat.find_min (hdense p (half_pos hr)) hi
  have hcel : ∀ p, Param.D N p (q' (cel p)) < d / 2 := fun p =>
    Nat.find_spec (hdense p (half_pos hd))
  let active : ℕ → ℕ → Prop := fun n m =>
    ∃ p : Param 𝕜 X, p.IsGood N ρ ∧ reg p = n ∧ cel p = m
  let rep : ℕ → ℕ → Param 𝕜 X := fun n m => if h : active n m then h.choose else ⟨0, 0, 0⟩
  have hrep : ∀ n m, active n m →
      (rep n m).IsGood N ρ ∧ reg (rep n m) = n ∧ cel (rep n m) = m := by
    intro n m h
    simp only [rep, dite_eq_left h]
    exact h.choose_spec
  let base : ℕ → Param 𝕜 X := fun n =>
    if h : ∃ m, active n m then rep n h.choose else ⟨0, 0, 0⟩
  have hbase : ∀ n m, active n m → (base n).IsGood N ρ ∧ reg (base n) = n := by
    intro n m h
    have h' : ∃ m, active n m := ⟨m, h⟩
    simp only [base, dite_eq_left h']
    exact ⟨(hrep n _ h'.choose_spec).1, (hrep n _ h'.choose_spec).2.1⟩
  refine ⟨⟨active, rep, base, fun n m => ?_, fun n => ?_, fun p hp => ?_,
    fun n m h => (hrep n m h).1, fun n m h => (hbase n m h).1, fun n m h => ?_, fun q₀ => ?_⟩⟩
  · by_cases h : active n m
    · exact (hrep n m h).1.isParam
    · simp only [rep, dite_eq_right h]
      exact Param.IsParam.zero
  · by_cases h : ∃ m, active n m
    · simp only [base, dite_eq_left h]
      exact (hrep n _ h.choose_spec).1.isParam
    · simp only [base, dite_eq_right h]
      exact Param.IsParam.zero
  · have hact : active (reg p) (cel p) := ⟨p, hp, rfl, rfl⟩
    refine ⟨reg p, cel p, hact, ?_⟩
    have h1 := hcel p
    have h2 := hcel (rep (reg p) (cel p))
    rw [(hrep _ _ hact).2.2] at h2
    have h3 := Param.D_triangle (N := N) p (q' (cel p)) (rep (reg p) (cel p))
    rw [Param.D_comm (q' _)] at h3
    linarith
  · have h1 := hreg (rep n m)
    rw [(hrep n m h).2.1] at h1
    have h2 := hreg (base n)
    rw [(hbase n m h).2] at h2
    have h3 := Param.D_triangle (N := N) (rep n m) (q' n) (base n)
    rw [Param.D_comm (q' n)] at h3
    linarith
  · obtain ⟨i, hi⟩ := hdense q₀ (show 0 < r / 4 by positivity)
    refine ⟨i + 1, fun n m h hn => ?_⟩
    have hlt : i < reg (rep n m) := by
      rw [(hrep n m h).2.1]
      omega
    have h1 := not_lt.1 (hreg_min (rep n m) i hlt)
    have h2 := Param.D_triangle (N := N) (rep n m) q₀ (q' i)
    linarith
structure ResidualFamily (N : EquivNorm 𝕜 X) (z : StrongDual 𝕜 (X →L[𝕜] X)) (p : Param 𝕜 X)
    (ε : ℝ) (xs : Finset X) (fs : Finset (StrongDual 𝕜 X)) where
  R : Finset ℕ
  u : ℕ → X
  v : ℕ → StrongDual 𝕜 X
  w : ℕ → ℝ
  norm_add_u : ∀ k ∈ R, N (p.x + u k) ≤ 1
  dual_add_v : ∀ k ∈ R, N.dual (p.f + v k) ≤ 1
  diag : ∀ k ∈ R, ‖v k (u k) - p.c‖ ≤ ε
  offdiag : ∀ k ∈ R, ∀ k' ∈ R, k ≠ k' → ‖v k' (u k)‖ ≤ ε
  head : ∀ k ∈ R, ‖p.f (u k)‖ ≤ ε ∧ ‖v k p.x‖ ≤ ε
  test_x : ∀ k ∈ R, ∀ x ∈ xs, ‖v k x‖ ≤ ε
  test_f : ∀ k ∈ R, ∀ φ ∈ fs, ‖φ (u k)‖ ≤ ε
  w_nonneg : ∀ k, 0 ≤ w k
  w_sum : ∑ k ∈ R, w k = 1
  mazur_u : N (∑ k ∈ R, ((w k : ℝ) : 𝕜) • u k) ≤ ε
  mazur_v : N.dual (∑ k ∈ R, ((w k : ℝ) : 𝕜) • v k) ≤ ε
  mazur_uv : ∀ T : X →L[𝕜] X,
    ‖∑ k ∈ R, ((w k : ℝ) : 𝕜) * v k (T (u k)) - p.c * z T‖ ≤ ε * N.opNorm T
  abs_u : ∀ g : StrongDual 𝕜 X, N.dual g ≤ 1 → ∑ k ∈ R, w k * ‖g (u k)‖ ≤ ε ^ 2
  abs_v : ∀ y : X, N y ≤ 1 → ∑ k ∈ R, w k * ‖v k y‖ ≤ ε ^ 2
theorem exists_residual_seq [TopologicalSpace.SeparableSpace X] (hX : IsReflexive 𝕜 X)
    (hT : IsScalarPlusCompact 𝕜 X) {N : EquivNorm 𝕜 X} {z : StrongDual 𝕜 (X →L[𝕜] X)}
    (hz1 : z (ContinuousLinearMap.id 𝕜 X) = 1)
    (hzK : ∀ K : X →L[𝕜] X, IsCompactOperator K → z K = 0) {p : Param 𝕜 X}
    (hp : p.IsParam N) (xs : Finset X) (fs : Finset (StrongDual 𝕜 X)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (u : ℕ → X) (v : ℕ → StrongDual 𝕜 X), (∀ k, N (p.x + u k) ≤ 1) ∧
      (∀ k, N.dual (p.f + v k) ≤ 1) ∧ WeakTendsto 𝕜 u 0 ∧ WeakStarTendsto v 0 ∧
      (∀ T : X →L[𝕜] X, Tendsto (fun k => v k (T (u k))) atTop (𝓝 (p.c * z T))) ∧
      (∀ k, ‖v k (u k) - p.c‖ ≤ ε) ∧ (∀ k k', k ≠ k' → ‖v k' (u k)‖ ≤ ε) ∧
      (∀ k, ‖p.f (u k)‖ ≤ ε ∧ ‖v k p.x‖ ≤ ε) ∧ (∀ k, ∀ x ∈ xs, ‖v k x‖ ≤ ε) ∧
      (∀ k, ∀ φ ∈ fs, ‖φ (u k)‖ ≤ ε) := by
  obtain ⟨y, g, hy, hg, hyx, hgf, ha⟩ := hp
  set u : ℕ → X := fun k => y k - p.x with hudef
  set v : ℕ → StrongDual 𝕜 X := fun k => g k - p.f with hvdef
  have hu0 : WeakTendsto 𝕜 u 0 := weakTendsto_sub_iff.1 hyx
  have hv0 : WeakStarTendsto v 0 := by
    simpa [hvdef] using hgf.sub (WeakStarTendsto.const p.f)
  have huv : ∀ T : X →L[𝕜] X, Tendsto (fun k => v k (T (u k))) atTop (𝓝 (p.c * z T)) := by
    intro T
    have h1 := Param.tendsto_apply_of_defining hT hz1 hzK hg hyx hgf ha T
    have h2 : Tendsto (fun k => g k (T p.x)) atTop (𝓝 (p.f (T p.x))) := hgf (T p.x)
    have h3 : Tendsto (fun k => p.f (T (y k))) atTop (𝓝 (p.f (T p.x))) := hyx (p.f.comp T)
    have h4 := ((h1.sub h2).sub h3).add_const (p.f (T p.x))
    have hlim : p.W z T - p.f (T p.x) - p.f (T p.x) + p.f (T p.x) = p.c * z T := by
      rw [Param.W_apply]
      ring
    rw [hlim] at h4
    refine h4.congr fun k => ?_
    simp only [hudef, hvdef, map_sub, sub_apply]
    ring
  have hdiag : Tendsto (fun k => v k (u k)) atTop (𝓝 p.c) := by
    simpa [hz1] using huv (ContinuousLinearMap.id 𝕜 X)
  have hev : ∀ {t : ℕ → 𝕜} {c : 𝕜}, Tendsto t atTop (𝓝 c) → ∀ᶠ k in atTop, ‖t k - c‖ ≤ ε :=
    fun h => (h.eventually (Metric.closedBall_mem_nhds _ hε)).mono fun k hk => by
      rwa [dist_eq_norm] at hk
  have hev0 : ∀ {t : ℕ → 𝕜}, Tendsto t atTop (𝓝 0) → ∀ᶠ k in atTop, ‖t k‖ ≤ ε :=
    fun h => (hev h).mono fun k hk => by rwa [sub_zero] at hk
  have hu0' : ∀ φ : StrongDual 𝕜 X, Tendsto (fun k => φ (u k)) atTop (𝓝 0) := fun φ => by
    simpa using hu0 φ
  have hv0' : ∀ x : X, Tendsto (fun k => v k x) atTop (𝓝 0) := fun x => by
    simpa using hv0 x
  have hS : ∀ᶠ k in atTop, ‖v k (u k) - p.c‖ ≤ ε ∧ (‖p.f (u k)‖ ≤ ε ∧ ‖v k p.x‖ ≤ ε) ∧
      (∀ x ∈ xs, ‖v k x‖ ≤ ε) ∧ ∀ φ ∈ fs, ‖φ (u k)‖ ≤ ε :=
    (hev hdiag).and (((hev0 (hu0' p.f)).and (hev0 (hv0' p.x))).and
      (((eventually_all_finset xs).2 fun x _ => hev0 (hv0' x)).and
        ((eventually_all_finset fs).2 fun φ _ => hev0 (hu0' φ))))
  have hQ : ∀ j, ∀ᶠ k in atTop, ‖v k (u j)‖ ≤ ε ∧ ‖v j (u k)‖ ≤ ε := fun j =>
    (hev0 (hv0' (u j))).and (hev0 (hu0' (v j)))
  obtain ⟨χ, hχ, hSχ, hQχ⟩ :=
    exists_strictMono_pairwise hS (Q := fun a b => ‖v b (u a)‖ ≤ ε) hQ
  refine ⟨fun k => u (χ k), fun k => v (χ k), fun k => ?_, fun k => ?_,
    hu0.comp_strictMono hχ, hv0.comp_strictMono hχ, fun T => (huv T).comp hχ.tendsto_atTop,
    fun k => (hSχ k).1, fun k k' hkk' => hQχ k k' hkk', fun k => (hSχ k).2.1,
    fun k => (hSχ k).2.2.1, fun k => (hSχ k).2.2.2⟩
  · simpa only [hudef, add_sub_cancel] using hy (χ k)
  · simpa only [hvdef, add_sub_cancel] using hg (χ k)
theorem exists_mazur [CompleteSpace X] [TopologicalSpace.SeparableSpace X] (hX : IsReflexive 𝕜 X)
    (hT : IsScalarPlusCompact 𝕜 X) (hz : HasScalarTrace 𝕜 X) (N : EquivNorm 𝕜 X)
    {u : ℕ → X} {v : ℕ → StrongDual 𝕜 X} {B : ℝ} (hu : ∀ k, N (u k) ≤ B)
    (hv : ∀ k, N.dual (v k) ≤ B) (hu0 : WeakTendsto 𝕜 u 0) (hv0 : WeakStarTendsto v 0)
    {Φ : StrongDual 𝕜 (X →L[𝕜] X)} (huv : ∀ T, Tendsto (fun k => v k (T (u k))) atTop (𝓝 (Φ T)))
    (k₀ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Finset ℕ) (w : ℕ → ℝ), (∀ k ∈ S, k₀ ≤ k) ∧ (∀ k, 0 ≤ w k) ∧ ∑ k ∈ S, w k = 1 ∧
      N (∑ k ∈ S, ((w k : ℝ) : 𝕜) • u k) ≤ ε ∧ N.dual (∑ k ∈ S, ((w k : ℝ) : 𝕜) • v k) ≤ ε ∧
      (∀ T : X →L[𝕜] X, ‖∑ k ∈ S, ((w k : ℝ) : 𝕜) * v k (T (u k)) - Φ T‖ ≤ ε * N.opNorm T) ∧
      (∀ g : StrongDual 𝕜 X, N.dual g ≤ 1 → ∑ k ∈ S, w k * ‖g (u k)‖ ≤ ε) ∧
      (∀ y : X, N y ≤ 1 → ∑ k ∈ S, w k * ‖v k y‖ ≤ ε) := by
  have hL : IsReflexive 𝕜 (X →L[𝕜] X) := isReflexive_opSpace hX hT hz
  have hlam : WeakTendsto 𝕜 (fun k => ev (u k) (v k) - Φ) 0 := by
    refine weakTendsto_of_weakStarTendsto hL fun T => ?_
    simpa [ev] using (huv T).sub_const (Φ T)
  have hl₁ := N.dual.lower_pos
  have hl₂ := N.lower_pos
  have hl₃ := N.upper_pos
  set C : ℝ := N.dual.lower⁻¹ + N.lower⁻¹ + N.upper * N.lower⁻¹ + 1 with hCdef
  have hC : 0 < C := by positivity
  have hC₀ : 0 ≤ N.lower⁻¹ := inv_nonneg.2 hl₂.le
  have hC₀' : 0 ≤ N.upper * N.lower⁻¹ := mul_nonneg hl₃.le hC₀
  have hC₁ : N.dual.lower⁻¹ ≤ C := by rw [hCdef]; linarith
  have hC₂ : N.lower⁻¹ ≤ C := by rw [hCdef]; linarith [inv_nonneg.2 hl₁.le]
  have hC₃ : N.upper * N.lower⁻¹ ≤ C := by rw [hCdef]; linarith [inv_nonneg.2 hl₁.le]
  have hεC : ∀ a, 0 ≤ a → a ≤ C → ε / C * a ≤ ε := fun a ha0 haC => by
    rw [div_mul_eq_mul_div, div_le_iff₀ hC]
    nlinarith
  obtain ⟨S, w, hS, hw0, hw1, hg, hy, hT'⟩ := exists_convexCombination_sum_norm_le_three hu0
    (weakTendsto_of_weakStarTendsto hX hv0) hlam k₀ (div_pos hε hC)
  simp only [sub_apply, ev, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply] at hT'
  have hsumle : ∀ c : ℕ → 𝕜, ‖∑ k ∈ S, ((w k : ℝ) : 𝕜) * c k‖ ≤ ∑ k ∈ S, w k * ‖c k‖ :=
    fun c => (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun k _ => by
      rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (hw0 k)]))
  refine ⟨S, w, hS, hw0, hw1, ?_, ?_, fun T => ?_, fun g hg1 => ?_, fun y hy1 => ?_⟩
  · obtain ⟨g, hg1, hgx⟩ := N.exists_dual_le_one (∑ k ∈ S, ((w k : ℝ) : 𝕜) • u k)
    have hgn : ‖g‖ ≤ N.dual.lower⁻¹ := (N.dual.norm_le_mul g).trans
      (mul_le_of_le_one_right (inv_nonneg.2 hl₁.le) hg1)
    calc N (∑ k ∈ S, ((w k : ℝ) : 𝕜) • u k) = ‖g (∑ k ∈ S, ((w k : ℝ) : 𝕜) • u k)‖ := by
          rw [hgx, RCLike.norm_ofReal, abs_of_nonneg (N.nonneg _)]
      _ = ‖∑ k ∈ S, ((w k : ℝ) : 𝕜) * g (u k)‖ := by simp [map_sum, map_smul]
      _ ≤ ∑ k ∈ S, w k * ‖g (u k)‖ := hsumle _
      _ ≤ ε / C * ‖g‖ := hg g
      _ ≤ ε / C * N.dual.lower⁻¹ := mul_le_mul_of_nonneg_left hgn (div_pos hε hC).le
      _ ≤ ε := hεC _ (inv_nonneg.2 hl₁.le) hC₁
  · refine N.dual_le hε.le fun x => ?_
    calc ‖(∑ k ∈ S, ((w k : ℝ) : 𝕜) • v k) x‖ = ‖∑ k ∈ S, ((w k : ℝ) : 𝕜) * v k x‖ := by
          simp
      _ ≤ ∑ k ∈ S, w k * ‖v k x‖ := hsumle _
      _ ≤ ε / C * ‖x‖ := hy x
      _ ≤ ε / C * (N.lower⁻¹ * N x) :=
          mul_le_mul_of_nonneg_left (N.norm_le_mul x) (div_pos hε hC).le
      _ = ε / C * N.lower⁻¹ * N x := by ring
      _ ≤ ε * N x := mul_le_mul_of_nonneg_right
          (hεC _ hC₀ hC₂)
          (N.nonneg x)
  · have hsplit : ∑ k ∈ S, ((w k : ℝ) : 𝕜) * v k (T (u k)) - Φ T =
        ∑ k ∈ S, ((w k : ℝ) : 𝕜) * (v k (T (u k)) - Φ T) := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← RCLike.ofReal_sum, hw1,
        RCLike.ofReal_one, one_mul]
    rw [hsplit]
    calc _ ≤ ∑ k ∈ S, w k * ‖v k (T (u k)) - Φ T‖ := hsumle _
      _ ≤ ε / C * ‖T‖ := hT' T
      _ ≤ ε / C * (N.upper * N.lower⁻¹ * N.opNorm T) :=
          mul_le_mul_of_nonneg_left (N.norm_le_opNorm_mul T) (div_pos hε hC).le
      _ = ε / C * (N.upper * N.lower⁻¹) * N.opNorm T := by ring
      _ ≤ ε * N.opNorm T := mul_le_mul_of_nonneg_right
          (hεC _ hC₀' hC₃)
          (N.opNorm_nonneg T)
  · have hgn : ‖g‖ ≤ N.dual.lower⁻¹ := (N.dual.norm_le_mul g).trans
      (mul_le_of_le_one_right (inv_nonneg.2 hl₁.le) hg1)
    calc _ ≤ ε / C * ‖g‖ := hg g
      _ ≤ ε / C * N.dual.lower⁻¹ := mul_le_mul_of_nonneg_left hgn (div_pos hε hC).le
      _ ≤ ε := hεC _ (inv_nonneg.2 hl₁.le) hC₁
  · have hyn : ‖y‖ ≤ N.lower⁻¹ := (N.norm_le_mul y).trans
      (mul_le_of_le_one_right (inv_nonneg.2 hl₂.le) hy1)
    calc _ ≤ ε / C * ‖y‖ := hy y
      _ ≤ ε / C * N.lower⁻¹ := mul_le_mul_of_nonneg_left hyn (div_pos hε hC).le
      _ ≤ ε := hεC _ hC₀ hC₂
theorem exists_residualFamily [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    (hX : IsReflexive 𝕜 X) (hT : IsScalarPlusCompact 𝕜 X) (hz : HasScalarTrace 𝕜 X)
    {N : EquivNorm 𝕜 X} {z : StrongDual 𝕜 (X →L[𝕜] X)}
    (hz1 : z (ContinuousLinearMap.id 𝕜 X) = 1)
    (hzK : ∀ K : X →L[𝕜] X, IsCompactOperator K → z K = 0) {p : Param 𝕜 X}
    (hp : p.IsParam N) (xs : Finset X) (fs : Finset (StrongDual 𝕜 X)) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) : Nonempty (ResidualFamily N z p ε xs fs) := by
  obtain ⟨u, v, hu1, hv1, hu0, hv0, huv, hdiag, hoff, hhead, htx, htf⟩ :=
    exists_residual_seq hX hT hz1 hzK hp xs fs hε
  obtain ⟨hpx, hpf, -⟩ := hp.bounds
  have hu2 : ∀ k, N (u k) ≤ 2 := fun k => by
    have h := map_sub_le_add N (p.x + u k) p.x
    rw [add_sub_cancel_left] at h
    linarith [hu1 k]
  have hv2 : ∀ k, N.dual (v k) ≤ 2 := fun k => by
    have h := map_sub_le_add N.dual (p.f + v k) p.f
    rw [add_sub_cancel_left] at h
    linarith [hv1 k]
  have huv' : ∀ T : X →L[𝕜] X, Tendsto (fun k => v k (T (u k))) atTop (𝓝 ((p.c • z) T)) :=
    fun T => by simpa using huv T
  obtain ⟨S, w, -, hw0, hw1, hmu, hmv, hmuv, habsu, habsv⟩ :=
    exists_mazur hX hT hz N hu2 hv2 hu0 hv0 huv' 0 (pow_pos hε 2)
  have hεε : ε ^ 2 ≤ ε := by nlinarith
  refine ⟨⟨S, u, v, w, fun k _ => hu1 k, fun k _ => hv1 k, fun k _ => hdiag k,
    fun k _ k' _ hkk' => hoff k k' hkk', fun k _ => hhead k, fun k _ => htx k, fun k _ => htf k,
    hw0, hw1, hmu.trans hεε, hmv.trans hεε, fun T => ?_, habsu, habsv⟩⟩
  have h := hmuv T
  rw [smul_apply, smul_eq_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right hεε (N.opNorm_nonneg T))
theorem sum_ofReal_mul_sub_eq {S : Finset ℕ} {w : ℕ → ℝ} (hw : ∑ k ∈ S, w k = 1) (b : ℕ → 𝕜)
    (c : 𝕜) : ∑ k ∈ S, ((w k : ℝ) : 𝕜) * (b k - c) = ∑ k ∈ S, ((w k : ℝ) : 𝕜) * b k - c := by
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← RCLike.ofReal_sum, hw,
    RCLike.ofReal_one, one_mul]
theorem seminorm_sum_filter_le {E : Type*} [AddCommGroup E] [Module 𝕜 E] {F : Type*}
    [FunLike F E ℝ] [SeminormClass F 𝕜 E] (ν : F) (R : Finset ℕ) (p : ℕ → Prop)
    [DecidablePred p] {w : ℕ → ℝ} (hw : ∀ k, 0 ≤ w k) (a : ℕ → E) {α β t : ℝ} (ht : 0 < t)
    (hα : ν (∑ k ∈ R, ((w k : ℝ) : 𝕜) • a k) ≤ α) (hβ : ∀ k ∈ R, ¬ p k → ν (a k) ≤ β) :
    ν (∑ k ∈ R.filter p, ((t⁻¹ * w k : ℝ) : 𝕜) • a k) ≤
      t⁻¹ * (α + β * ∑ k ∈ R.filter (fun k => ¬ p k), w k) := by
  have heq : ∑ k ∈ R.filter p, ((t⁻¹ * w k : ℝ) : 𝕜) • a k = ((t⁻¹ : ℝ) : 𝕜) •
      (∑ k ∈ R, ((w k : ℝ) : 𝕜) • a k -
        ∑ k ∈ R.filter (fun k => ¬ p k), ((w k : ℝ) : 𝕜) • a k) := by
    rw [← Finset.sum_filter_add_sum_filter_not R p, add_sub_cancel_right, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [RCLike.ofReal_mul, mul_smul]
  have hD : ν (∑ k ∈ R.filter (fun k => ¬ p k), ((w k : ℝ) : 𝕜) • a k) ≤
      β * ∑ k ∈ R.filter (fun k => ¬ p k), w k := by
    have hms : ∀ s : Finset _, ν (∑ k ∈ s, ((w k : ℝ) : 𝕜) • a k) ≤ ∑ k ∈ s, ν (((w k : ℝ) : 𝕜) • a k) := by
      intro s; induction s using Finset.induction with
      | empty => simp
      | insert i s hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi]
        exact (map_add_le_add ν _ _).trans (add_le_add le_rfl ih)
    refine (hms _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    obtain ⟨hkR, hkp⟩ := Finset.mem_filter.1 hk
    rw [map_smul_eq_mul, RCLike.norm_ofReal, abs_of_nonneg (hw k), mul_comm β]
    exact mul_le_mul_of_nonneg_left (hβ k hkR hkp) (hw k)
  rw [heq, map_smul_eq_mul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 ht)]
  exact mul_le_mul_of_nonneg_left ((map_sub_le_add ν _ _).trans (add_le_add hα hD))
    (inv_nonneg.2 ht.le)
theorem ResidualFamily.exists_allowed {N : EquivNorm 𝕜 X} {z : StrongDual 𝕜 (X →L[𝕜] X)}
    (hzN : ∀ T : X →L[𝕜] X, ‖z T‖ ≤ N.opNorm T) {p : Param 𝕜 X} (hp : p.IsParam N) {ε : ℝ}
    {xs : Finset X} {fs : Finset (StrongDual 𝕜 X)} (F : ResidualFamily N z p ε xs fs)
    (hε : 0 < ε) (hε' : ε ≤ 1 / 4) {x : X} {f : StrongDual 𝕜 X} (hx : N x ≤ 1)
    (hf : N.dual f ≤ 1) :
    ∃ (R' : Finset ℕ) (w' : ℕ → ℝ), R' ⊆ F.R ∧ (∀ k, 0 ≤ w' k) ∧ ∑ k ∈ R', w' k = 1 ∧
      (∀ k ∈ R', ‖f (F.u k)‖ ≤ ε ∧ ‖F.v k x‖ ≤ ε) ∧
      N (∑ k ∈ R', ((w' k : ℝ) : 𝕜) • F.u k) ≤ 26 * ε ∧
      N.dual (∑ k ∈ R', ((w' k : ℝ) : 𝕜) • F.v k) ≤ 26 * ε ∧
      ∀ T : X →L[𝕜] X,
        ‖∑ k ∈ R', ((w' k : ℝ) : 𝕜) * F.v k (T (F.u k)) - p.c * z T‖ ≤ 26 * ε * N.opNorm T := by
  classical
  obtain ⟨hpx, hpf, hpa⟩ := hp.bounds
  have hu2 : ∀ k ∈ F.R, N (F.u k) ≤ 2 := fun k hk => by
    have h := map_sub_le_add N (p.x + F.u k) p.x
    rw [add_sub_cancel_left] at h
    linarith [F.norm_add_u k hk]
  have hv2 : ∀ k ∈ F.R, N.dual (F.v k) ≤ 2 := fun k hk => by
    have h := map_sub_le_add N.dual (p.f + F.v k) p.f
    rw [add_sub_cancel_left] at h
    linarith [F.dual_add_v k hk]
  have hc2 : ‖p.c‖ ≤ 2 := by
    have h1 := N.norm_apply_le_dual_mul p.f p.x
    have h2 : N.dual p.f * N p.x ≤ 1 * 1 := mul_le_mul hpf hpx (N.nonneg _) zero_le_one
    calc ‖p.c‖ = ‖p.a - p.f p.x‖ := rfl
      _ ≤ ‖p.a‖ + ‖p.f p.x‖ := norm_sub_le _ _
      _ ≤ 2 := by linarith
  let good : ℕ → Prop := fun k => ‖f (F.u k)‖ ≤ ε ∧ ‖F.v k x‖ ≤ ε
  set m := ∑ k ∈ F.R.filter (fun k => ¬ good k), F.w k with hmdef
  have hm0 : 0 ≤ m := Finset.sum_nonneg fun k _ => F.w_nonneg k
  have hsplit : ∑ k ∈ F.R.filter good, F.w k = 1 - m := by
    rw [← F.w_sum, ← Finset.sum_filter_add_sum_filter_not F.R good]
    ring
  have hmarkov : ε * m ≤ 2 * ε ^ 2 := by
    rw [hmdef, Finset.mul_sum]
    calc ∑ k ∈ F.R.filter (fun k => ¬ good k), ε * F.w k
        ≤ ∑ k ∈ F.R.filter (fun k => ¬ good k), (F.w k * ‖f (F.u k)‖ + F.w k * ‖F.v k x‖) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk' := (Finset.mem_filter.1 hk).2
          have : ε ≤ ‖f (F.u k)‖ + ‖F.v k x‖ := by
            simp only [good, not_and_or, not_le] at hk'
            rcases hk' with h | h <;> linarith [norm_nonneg (f (F.u k)), norm_nonneg (F.v k x)]
          nlinarith [F.w_nonneg k]
      _ ≤ ∑ k ∈ F.R, (F.w k * ‖f (F.u k)‖ + F.w k * ‖F.v k x‖) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ => by
            have := F.w_nonneg k
            positivity
      _ = ∑ k ∈ F.R, F.w k * ‖f (F.u k)‖ + ∑ k ∈ F.R, F.w k * ‖F.v k x‖ :=
          Finset.sum_add_distrib
      _ ≤ ε ^ 2 + ε ^ 2 := add_le_add (F.abs_u f hf) (F.abs_v x hx)
      _ = 2 * ε ^ 2 := by ring
  have hm : m ≤ 2 * ε := by nlinarith
  set t := 1 - m with htdef
  have htpos : 0 < t := by linarith
  have htinv : t⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ htpos two_pos]
    linarith
  have hw' : ∑ k ∈ F.R.filter good, t⁻¹ * F.w k = 1 := by
    rw [← Finset.mul_sum, hsplit, inv_mul_cancel₀ htpos.ne']
  refine ⟨F.R.filter good, fun k => t⁻¹ * F.w k, Finset.filter_subset _ _,
    fun k => mul_nonneg (inv_nonneg.2 htpos.le) (F.w_nonneg k), hw',
    fun k hk => (Finset.mem_filter.1 hk).2, ?_, ?_, fun T => ?_⟩
  · have h := seminorm_sum_filter_le N F.R good F.w_nonneg F.u htpos F.mazur_u
      (fun k hk _ => hu2 k hk)
    calc _ ≤ t⁻¹ * (ε + 2 * m) := h
      _ ≤ 2 * (ε + 2 * (2 * ε)) := by gcongr
      _ ≤ 26 * ε := by linarith
  · have h := seminorm_sum_filter_le N.dual F.R good F.w_nonneg F.v htpos F.mazur_v
      (fun k hk _ => hv2 k hk)
    calc _ ≤ t⁻¹ * (ε + 2 * m) := h
      _ ≤ 2 * (ε + 2 * (2 * ε)) := by gcongr
      _ ≤ 26 * ε := by linarith
  · have hT := N.opNorm_nonneg T
    have ha6 : ∀ k ∈ F.R, ‖F.v k (T (F.u k)) - p.c * z T‖ ≤ 6 * N.opNorm T := by
      intro k hk
      have h1 : ‖F.v k (T (F.u k))‖ ≤ 4 * N.opNorm T :=
        calc ‖F.v k (T (F.u k))‖ ≤ N.dual (F.v k) * N (T (F.u k)) := N.norm_apply_le_dual_mul _ _
          _ ≤ 2 * (N.opNorm T * 2) := mul_le_mul (hv2 k hk)
              ((N.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left (hu2 k hk) hT))
              (N.nonneg _) zero_le_two
          _ = 4 * N.opNorm T := by ring
      have h2 : ‖p.c * z T‖ ≤ 2 * N.opNorm T := by
        rw [norm_mul]
        exact mul_le_mul hc2 (hzN T) (norm_nonneg _) zero_le_two
      calc _ ≤ ‖F.v k (T (F.u k))‖ + ‖p.c * z T‖ := norm_sub_le _ _
        _ ≤ 6 * N.opNorm T := by linarith
    have hα : ‖∑ k ∈ F.R, ((F.w k : ℝ) : 𝕜) • (F.v k (T (F.u k)) - p.c * z T)‖ ≤
        ε * N.opNorm T := by
      simp only [smul_eq_mul]
      rw [sum_ofReal_mul_sub_eq F.w_sum]
      exact F.mazur_uv T
    have h := seminorm_sum_filter_le (normSeminorm 𝕜 𝕜) F.R good F.w_nonneg
      (fun k => F.v k (T (F.u k)) - p.c * z T) htpos hα (fun k hk _ => ha6 k hk)
    simp only [coe_normSeminorm, smul_eq_mul] at h
    rw [← sum_ofReal_mul_sub_eq hw']
    calc _ ≤ t⁻¹ * (ε * N.opNorm T + 6 * N.opNorm T * m) := h
      _ ≤ 2 * (ε * N.opNorm T + 6 * N.opNorm T * (2 * ε)) := by gcongr
      _ = 26 * ε * N.opNorm T := by ring
structure CodeFamily (N : EquivNorm 𝕜 X) (z : StrongDual 𝕜 (X →L[𝕜] X)) (ε : ℝ)
    (xs : Finset X) (fs : Finset (StrongDual 𝕜 X)) where
  Q : Finset ℕ
  e : ℕ → X
  e' : ℕ → StrongDual 𝕜 X
  w : ℕ → ℝ
  norm_e : ∀ j ∈ Q, N (e j) ≤ 3
  dual_e' : ∀ j ∈ Q, N.dual (e' j) ≤ 3
  e'_e : ∀ j ∈ Q, e' j (e j) = 1
  offdiag : ∀ j ∈ Q, ∀ j' ∈ Q, j ≠ j' → ‖e' j' (e j)‖ ≤ ε
  test_x : ∀ j ∈ Q, ∀ x ∈ xs, ‖e' j x‖ ≤ ε
  test_f : ∀ j ∈ Q, ∀ φ ∈ fs, ‖φ (e j)‖ ≤ ε
  w_nonneg : ∀ j, 0 ≤ w j
  w_sum : ∑ j ∈ Q, w j = 1
  mazur : ∀ T : X →L[𝕜] X, ‖∑ j ∈ Q, ((w j : ℝ) : 𝕜) * e' j (T (e j)) - z T‖ ≤ ε * N.opNorm T
theorem exists_code_seq [TopologicalSpace.SeparableSpace X] (hX : IsReflexive 𝕜 X)
    (hinf : ¬ FiniteDimensional 𝕜 X) (N : EquivNorm 𝕜 X) (xs : Finset X)
    (fs : Finset (StrongDual 𝕜 X)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (e : ℕ → X) (e' : ℕ → StrongDual 𝕜 X), (∀ j, N (e j) ≤ 3) ∧ (∀ j, N.dual (e' j) ≤ 3) ∧
      (∀ j, e' j (e j) = 1) ∧ WeakTendsto 𝕜 e 0 ∧ WeakStarTendsto e' 0 ∧
      (∀ j j', j ≠ j' → ‖e' j' (e j)‖ ≤ ε) ∧ (∀ j, ∀ x ∈ xs, ‖e' j x‖ ≤ ε) ∧
      (∀ j, ∀ φ ∈ fs, ‖φ (e j)‖ ≤ ε) := by
  obtain ⟨u₀, hu₀1, hu₀⟩ := exists_unit_weakTendsto_zero hX hinf
  have hu₀ne : ∀ n, u₀ n ≠ 0 := fun n h => by
    have := hu₀1 n
    rw [h, norm_zero] at this
    exact zero_ne_one this
  have hNpos : ∀ n, 0 < N (u₀ n) := fun n => N.pos_of_ne_zero (hu₀ne n)
  set w : ℕ → X := fun n => (((N (u₀ n))⁻¹ : ℝ) : 𝕜) • u₀ n with hwdef
  have hNw : ∀ n, N (w n) = 1 := fun n => by
    rw [hwdef, N.apply_ofReal_smul (inv_nonneg.2 (hNpos n).le), inv_mul_cancel₀ (hNpos n).ne']
  have hw0 : WeakTendsto 𝕜 w 0 := by
    refine hu₀.smul_zero_of_bounded (A := N.lower⁻¹) fun n => ?_
    rw [RCLike.norm_ofReal, abs_of_pos (inv_pos.2 (hNpos n))]
    have h := N.lower_mul_le (u₀ n)
    rw [hu₀1 n, mul_one] at h
    exact inv_anti₀ N.lower_pos h
  have hwne : ∀ n, w n ≠ 0 := fun n h => by
    have := hNw n
    rw [h, map_zero] at this
    exact zero_ne_one this
  choose φ hφ1 hφw using fun n => N.exists_dual_eq_one (hwne n)
  have hφb : ∀ n, ‖φ n‖ ≤ N.dual.lower⁻¹ := fun n => by
    simpa [hφ1 n] using N.dual.norm_le_mul (φ n)
  obtain ⟨ψ, φ₀, hψ, hφ₀, -⟩ := exists_weakStarTendsto_subseq hφb
  have hNφ₀ : N.dual φ₀ ≤ 1 :=
    N.dual_le_of_weakStarTendsto hφ₀ (Eventually.of_forall fun n => (hφ1 (ψ n)).le)
  have hw'0 : WeakTendsto 𝕜 (fun n => w (ψ n)) 0 := hw0.comp_strictMono hψ
  have hc0 : Tendsto (fun n => φ₀ (w (ψ n))) atTop (𝓝 0) := by simpa using hw'0 φ₀
  set c : ℕ → 𝕜 := fun n => (1 - φ₀ (w (ψ n)))⁻¹ with hcdef
  have hc1 : Tendsto c atTop (𝓝 1) := by
    have := ((tendsto_const_nhds (x := (1 : 𝕜))).sub hc0).inv₀ (by simp)
    simpa [hcdef] using this
  set e' : ℕ → StrongDual 𝕜 X := fun n => c n • (φ (ψ n) - φ₀) with he'def
  have he'0 : WeakStarTendsto e' 0 := by
    have h1 : WeakStarTendsto (fun n => φ (ψ n) - φ₀) 0 := by
      simpa using hφ₀.sub (WeakStarTendsto.const φ₀)
    simpa [he'def] using h1.smul hc1
  have hckey : ∀ n, ‖φ₀ (w (ψ n))‖ ≤ 1 / 3 → ‖c n‖ ≤ 3 / 2 ∧ c n * (1 - φ₀ (w (ψ n))) = 1 := by
    intro n hn
    have h1 : 2 / 3 ≤ ‖1 - φ₀ (w (ψ n))‖ := by
      have := norm_sub_norm_le (1 : 𝕜) (φ₀ (w (ψ n)))
      rw [norm_one] at this
      linarith
    have hne : 1 - φ₀ (w (ψ n)) ≠ 0 := fun h => by
      rw [h, norm_zero] at h1
      linarith
    refine ⟨?_, inv_mul_cancel₀ hne⟩
    rw [hcdef, norm_inv]
    calc ‖1 - φ₀ (w (ψ n))‖⁻¹ ≤ (2 / 3)⁻¹ := inv_anti₀ (by norm_num) h1
      _ = 3 / 2 := by norm_num
  have hev0 : ∀ {t : ℕ → 𝕜}, Tendsto t atTop (𝓝 0) → ∀ᶠ k in atTop, ‖t k‖ ≤ ε :=
    fun h => (h.eventually (Metric.closedBall_mem_nhds _ hε)).mono fun k hk => by
      rwa [dist_zero_right] at hk
  have he'0' : ∀ x : X, Tendsto (fun n => e' n x) atTop (𝓝 0) := fun x => by simpa using he'0 x
  have hw'0' : ∀ f : StrongDual 𝕜 X, Tendsto (fun n => f (w (ψ n))) atTop (𝓝 0) := fun f => by
    simpa using hw'0 f
  have hS : ∀ᶠ n in atTop, ‖φ₀ (w (ψ n))‖ ≤ 1 / 3 ∧ (∀ x ∈ xs, ‖e' n x‖ ≤ ε) ∧
      ∀ f ∈ fs, ‖f (w (ψ n))‖ ≤ ε :=
    ((hc0.eventually (Metric.closedBall_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 3))).mono
      fun n hn => by rwa [dist_zero_right] at hn).and
      (((eventually_all_finset xs).2 fun x _ => hev0 (he'0' x)).and
        ((eventually_all_finset fs).2 fun f _ => hev0 (hw'0' f)))
  have hQ : ∀ j, ∀ᶠ k in atTop, ‖e' k (w (ψ j))‖ ≤ ε ∧ ‖e' j (w (ψ k))‖ ≤ ε := fun j =>
    (hev0 (he'0' (w (ψ j)))).and (hev0 (hw'0' (e' j)))
  obtain ⟨χ, hχ, hSχ, hQχ⟩ :=
    exists_strictMono_pairwise hS (Q := fun a b => ‖e' b (w (ψ a))‖ ≤ ε) hQ
  refine ⟨fun j => w (ψ (χ j)), fun j => e' (χ j), fun j => ?_, fun j => ?_, fun j => ?_,
    hw'0.comp_strictMono hχ, he'0.comp_strictMono hχ, fun j j' hjj' => hQχ j j' hjj',
    fun j => (hSχ j).2.1, fun j => (hSχ j).2.2⟩
  · rw [hNw]
    norm_num
  · obtain ⟨hc, -⟩ := hckey _ (hSχ j).1
    calc N.dual (e' (χ j)) = ‖c (χ j)‖ * N.dual (φ (ψ (χ j)) - φ₀) := map_smul_eq_mul _ _ _
      _ ≤ 3 / 2 * (1 + 1) := mul_le_mul hc ((map_sub_le_add _ _ _).trans
          (add_le_add (hφ1 _).le hNφ₀)) (N.dual.nonneg _) (by norm_num)
      _ = 3 := by norm_num
  · obtain ⟨-, hc⟩ := hckey _ (hSχ j).1
    have h1 : φ (ψ (χ j)) (w (ψ (χ j))) = 1 := by
      rw [hφw, hNw, RCLike.ofReal_one]
    calc e' (χ j) (w (ψ (χ j))) = c (χ j) * (φ (ψ (χ j)) (w (ψ (χ j))) - φ₀ (w (ψ (χ j)))) := by
          rw [he'def]
          simp only [smul_apply, sub_apply, smul_eq_mul]
      _ = 1 := by rw [h1, hc]
theorem exists_codeFamily [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    (hinf : ¬ FiniteDimensional 𝕜 X) (hX : IsReflexive 𝕜 X) (hT : IsScalarPlusCompact 𝕜 X)
    (hz : HasScalarTrace 𝕜 X) (N : EquivNorm 𝕜 X) {z : StrongDual 𝕜 (X →L[𝕜] X)}
    (hz1 : z (ContinuousLinearMap.id 𝕜 X) = 1)
    (hzK : ∀ K : X →L[𝕜] X, IsCompactOperator K → z K = 0) (xs : Finset X)
    (fs : Finset (StrongDual 𝕜 X)) {ε : ℝ} (hε : 0 < ε) :
    Nonempty (CodeFamily N z ε xs fs) := by
  obtain ⟨e, e', hne, hne', hee', he0, he'0, hoff, htx, htf⟩ :=
    exists_code_seq hX hinf N xs fs hε
  have hconv : ∀ T : X →L[𝕜] X, Tendsto (fun j => e' j (T (e j))) atTop (𝓝 (z T)) := by
    intro T
    obtain ⟨c, K, hK, rfl⟩ := hT T
    have hzT : z (c • ContinuousLinearMap.id 𝕜 X + K) = c := by
      rw [map_add, map_smul, hz1, hzK K hK, smul_eq_mul, mul_one, add_zero]
    rw [hzT]
    have hKe : Tendsto (fun j => N (K (e j))) atTop (𝓝 0) := by
      have := tendsto_of_isCompactOperator_of_weakTendsto hK he0
      rw [map_zero] at this
      exact N.tendsto_zero_of_tendsto_zero this
    have hK' : Tendsto (fun j => e' j (K (e j))) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun j => ?_) (by simpa using hKe.const_mul 3)
      exact (N.norm_apply_le_dual_mul _ _).trans
        (mul_le_mul_of_nonneg_right (hne' j) (N.nonneg _))
    have := hK'.const_add c
    rw [add_zero] at this
    refine this.congr fun j => ?_
    simp [hee']
  obtain ⟨S, w, -, hw0, hw1, -, -, hmaz, -, -⟩ :=
    exists_mazur hX hT hz N hne hne' he0 he'0 hconv 0 hε
  exact ⟨⟨S, e, e', w, fun j _ => hne j, fun j _ => hne' j, fun j _ => hee' j,
    fun j _ j' _ hjj' => hoff j j' hjj', fun j _ => htx j, fun j _ => htf j, hw0, hw1, hmaz⟩⟩
theorem exists_forall_norm_apply_le {ι : Type*} {I : ℕ → ι → Prop} {a : ℕ → ι → X} {C : ℝ}
    (ha : ∀ n i, I n i → ‖a n i‖ ≤ C) {φs : ℕ → StrongDual 𝕜 X} (hφs : DenseRange φs)
    (hsmall : ∀ n i, I n i → ∀ j ≤ n, ‖φs j (a n i)‖ ≤ 1 / ((n : ℝ) + 1))
    (φ : StrongDual 𝕜 X) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀, ∀ n ≥ n₀, ∀ i, I n i → ‖φ (a n i)‖ ≤ ε :=
  exists_forall_norm_le_of_denseRange (L := fun n i ψ => ψ (a n i)) (C := C)
    (fun n i hi ψ ψ' => by
      have h := (ψ - ψ').le_opNorm (a n i)
      rw [sub_apply] at h
      rw [dist_eq_norm, mul_comm]
      exact h.trans (mul_le_mul_of_nonneg_left (ha n i hi) (norm_nonneg _)))
    hφs hsmall φ hε
theorem exists_forall_norm_apply_le' {ι : Type*} {I : ℕ → ι → Prop}
    {b : ℕ → ι → StrongDual 𝕜 X} {C : ℝ} (hb : ∀ n i, I n i → ‖b n i‖ ≤ C) {ws : ℕ → X}
    (hws : DenseRange ws) (hsmall : ∀ n i, I n i → ∀ j ≤ n, ‖b n i (ws j)‖ ≤ 1 / ((n : ℝ) + 1))
    (w : X) {ε : ℝ} (hε : 0 < ε) : ∃ n₀, ∀ n ≥ n₀, ∀ i, I n i → ‖b n i w‖ ≤ ε :=
  exists_forall_norm_le_of_denseRange (L := fun n i x => b n i x) (C := C)
    (fun n i hi x y => by
      have h := (b n i).le_opNorm (x - y)
      rw [map_sub] at h
      rw [dist_eq_norm]
      exact h.trans (mul_le_mul_of_nonneg_right (hb n i hi) (norm_nonneg _)))
    hws hsmall w hε
theorem exists_residual_regions [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    (hX : IsReflexive 𝕜 X) (hT : IsScalarPlusCompact 𝕜 X) (hz : HasScalarTrace 𝕜 X)
    {N : EquivNorm 𝕜 X} {z : StrongDual 𝕜 (X →L[𝕜] X)}
    (hz1 : z (ContinuousLinearMap.id 𝕜 X) = 1)
    (hzK : ∀ K : X →L[𝕜] X, IsCompactOperator K → z K = 0)
    (hzN : ∀ T : X →L[𝕜] X, ‖z T‖ ≤ N.opNorm T) {ρ r d : ℝ} (P : Partition N ρ r d) {η : ℝ}
    (hη : 0 < η) :
    ∃ (R : ℕ → Finset ℕ) (u : ℕ → ℕ → X) (v : ℕ → ℕ → StrongDual 𝕜 X)
      (Ra : ℕ → ℕ → Finset ℕ) (wa : ℕ → ℕ → ℕ → ℝ),
      (∀ n, ∀ k ∈ R n, N ((P.base n).x + u n k) ≤ 1) ∧
      (∀ n, ∀ k ∈ R n, N.dual ((P.base n).f + v n k) ≤ 1) ∧
      (∀ n, ∀ k ∈ R n, ‖v n k (u n k) - (P.base n).c‖ ≤ η) ∧
      (∀ n, ∀ k ∈ R n, ∀ n', ∀ k' ∈ R n', (n, k) ≠ (n', k') → ‖v n' k' (u n k)‖ ≤ η) ∧
      (∀ n, ∀ k ∈ R n, ∀ n' ≤ n, ‖(P.base n').f (u n k)‖ ≤ η) ∧
      (∀ n, ∀ k ∈ R n, ∀ n' ≤ n, ‖v n k (P.base n').x‖ ≤ η) ∧
      (∀ φ : StrongDual 𝕜 X, ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ k ∈ R n, ‖φ (u n k)‖ ≤ ε) ∧
      (∀ w : X, ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ k ∈ R n, ‖v n k w‖ ≤ ε) ∧
      (∀ n m, Ra n m ⊆ R n) ∧ (∀ n m k, 0 ≤ wa n m k) ∧
      (∀ n m, ∑ k ∈ Ra n m, wa n m k = 1) ∧
      (∀ n m, ∀ k ∈ Ra n m, ‖(P.rep n m).f (u n k)‖ ≤ η) ∧
      (∀ n m, ∀ k ∈ Ra n m, ‖v n k (P.rep n m).x‖ ≤ η) ∧
      (∀ n m, N (∑ k ∈ Ra n m, ((wa n m k : ℝ) : 𝕜) • u n k) ≤ η) ∧
      (∀ n m, N.dual (∑ k ∈ Ra n m, ((wa n m k : ℝ) : 𝕜) • v n k) ≤ η) ∧
      ∀ n m (T : X →L[𝕜] X),
        ‖∑ k ∈ Ra n m, ((wa n m k : ℝ) : 𝕜) * v n k (T (u n k)) - (P.base n).c * z T‖ ≤
          η * N.opNorm T := by
  classical
  have := separableSpace_dual_of_isReflexive hX
  obtain ⟨φs, hφs⟩ := TopologicalSpace.exists_dense_seq (StrongDual 𝕜 X)
  obtain ⟨ws, hws⟩ := TopologicalSpace.exists_dense_seq X
  obtain ⟨τ, hτ0, hτη, hτn⟩ : ∃ τ : ℕ → ℝ, (∀ n, 0 < τ n) ∧ (∀ n, 26 * τ n ≤ η) ∧
      ∀ n, 4 * τ n ≤ 1 / ((n : ℝ) + 1) := by
    refine ⟨fun n => min (η / 26) (1 / (4 * ((n : ℝ) + 1))), fun n => lt_min (by positivity)
      (by positivity), fun n => ?_, fun n => ?_⟩
    · linarith [min_le_left (η / 26) (1 / (4 * ((n : ℝ) + 1)))]
    · have h := min_le_right (η / 26) (1 / (4 * ((n : ℝ) + 1)))
      calc 4 * min (η / 26) (1 / (4 * ((n : ℝ) + 1))) ≤ 4 * (1 / (4 * ((n : ℝ) + 1))) := by
            linarith
        _ = 1 / ((n : ℝ) + 1) := by field_simp
  have hn1 : ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 1 := fun n => by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hτη' : ∀ n, τ n ≤ η := fun n => by linarith [hτ0 n, hτη n]
  have hτ4 : ∀ n, τ n ≤ 1 / 4 := fun n => by linarith [hτn n, hn1 n]
  have hτn' : ∀ n, τ n ≤ 1 / ((n : ℝ) + 1) := fun n => by linarith [hτn n, hτ0 n]
  have hrange : ∀ n i, i ≤ n → i ∈ Finset.range (n + 1) := fun n i hi =>
    Finset.mem_range.2 (Nat.lt_succ_of_le hi)
  obtain ⟨st, G, hG⟩ := exists_accum_choice
    (Fam := fun n s => ResidualFamily N z (P.base n) (τ n)
      (s.1 ∪ (Finset.range (n + 1)).image ws) (s.2 ∪ (Finset.range (n + 1)).image φs))
    (fun n s => exists_residualFamily hX hT hz hz1 hzK (P.base_isParam n) _ _ (hτ0 n)
      ((hτ4 n).trans (by norm_num)))
    (fun n s F => (insert (P.base n).x (F.R.image F.u), insert (P.base n).f (F.R.image F.v)))
  have hcross : ∀ n' n, n' < n → (P.base n').x ∈ (st n).1 ∧ (P.base n').f ∈ (st n).2 ∧
      ∀ k ∈ (G n').R, (G n').u k ∈ (st n).1 ∧ (G n').v k ∈ (st n).2 := by
    intro n' n h
    obtain ⟨h1, h2⟩ := hG n' n h
    exact ⟨h1 (Finset.mem_insert_self _ _), h2 (Finset.mem_insert_self _ _), fun k hk =>
      ⟨h1 (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hk)),
        h2 (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hk))⟩⟩
  have hu2 : ∀ n, ∀ k ∈ (G n).R, ‖(G n).u k‖ ≤ N.lower⁻¹ * 2 := fun n k hk => by
    have h := map_sub_le_add N ((P.base n).x + (G n).u k) (P.base n).x
    rw [add_sub_cancel_left] at h
    have h2 : N ((G n).u k) ≤ 2 := by
      linarith [(G n).norm_add_u k hk, (P.base_isParam n).bounds.1]
    exact (N.norm_le_mul _).trans (mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 N.lower_pos.le))
  have hv2 : ∀ n, ∀ k ∈ (G n).R, ‖(G n).v k‖ ≤ N.dual.lower⁻¹ * 2 := fun n k hk => by
    have h := map_sub_le_add N.dual ((P.base n).f + (G n).v k) (P.base n).f
    rw [add_sub_cancel_left] at h
    have h2 : N.dual ((G n).v k) ≤ 2 := by
      linarith [(G n).dual_add_v k hk, (P.base_isParam n).bounds.2.1]
    exact (N.dual.norm_le_mul _).trans
      (mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 N.dual.lower_pos.le))
  choose Ra wa hRa hwa0 hwa1 hA1 hA2u hA2v hA2uv using fun n m =>
    (G n).exists_allowed hzN (P.base_isParam n) (hτ0 n) (hτ4 n)
      (P.rep_isParam n m).bounds.1 (P.rep_isParam n m).bounds.2.1
  refine ⟨fun n => (G n).R, fun n => (G n).u, fun n => (G n).v, Ra, wa,
    fun n k hk => (G n).norm_add_u k hk, fun n k hk => (G n).dual_add_v k hk,
    fun n k hk => ((G n).diag k hk).trans (hτη' n), ?_, ?_, ?_, ?_, ?_, hRa, hwa0, hwa1,
    fun n m k hk => (hA1 n m k hk).1.trans (hτη' n),
    fun n m k hk => (hA1 n m k hk).2.trans (hτη' n),
    fun n m => (hA2u n m).trans (hτη n), fun n m => (hA2v n m).trans (hτη n),
    fun n m T => (hA2uv n m T).trans (mul_le_mul_of_nonneg_right (hτη n) (N.opNorm_nonneg T))⟩
  ·
    intro n k hk n' k' hk' hne
    rcases lt_trichotomy n n' with h | rfl | h
    · exact ((G n').test_x k' hk' _
        (Finset.mem_union_left _ ((hcross n n' h).2.2 k hk).1)).trans (hτη' n')
    · exact ((G _).offdiag k hk k' hk' fun h => hne (by rw [h])).trans (hτη' _)
    · exact ((G n).test_f k hk _
        (Finset.mem_union_left _ ((hcross n' n h).2.2 k' hk').2)).trans (hτη' n)
  ·
    intro n k hk n' hn'
    rcases hn'.lt_or_eq with h | rfl
    · exact ((G n).test_f k hk _ (Finset.mem_union_left _ (hcross n' n h).2.1)).trans (hτη' n)
    · exact ((G _).head k hk).1.trans (hτη' _)
  · intro n k hk n' hn'
    rcases hn'.lt_or_eq with h | rfl
    · exact ((G n).test_x k hk _ (Finset.mem_union_left _ (hcross n' n h).1)).trans (hτη' n)
    · exact ((G _).head k hk).2.trans (hτη' _)
  ·
    intro φ ε hε
    exact exists_forall_norm_apply_le (I := fun n k => k ∈ (G n).R)
      (a := fun n k => (G n).u k) hu2 hφs
      (fun n k hk i hi => ((G n).test_f k hk _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (hrange n i hi)))).trans (hτn' n)) φ hε
  · intro w ε hε
    exact exists_forall_norm_apply_le' (I := fun n k => k ∈ (G n).R)
      (b := fun n k => (G n).v k) hv2 hws
      (fun n k hk i hi => ((G n).test_x k hk _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (hrange n i hi)))).trans (hτn' n)) w hε
theorem exists_code_cells [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    (hinf : ¬ FiniteDimensional 𝕜 X) (hX : IsReflexive 𝕜 X) (hT : IsScalarPlusCompact 𝕜 X)
    (hz : HasScalarTrace 𝕜 X) {N : EquivNorm 𝕜 X} {z : StrongDual 𝕜 (X →L[𝕜] X)}
    (hz1 : z (ContinuousLinearMap.id 𝕜 X) = 1)
    (hzK : ∀ K : X →L[𝕜] X, IsCompactOperator K → z K = 0) {ρ r d : ℝ}
    (P : Partition N ρ r d) (R : ℕ → Finset ℕ) (u : ℕ → ℕ → X) (v : ℕ → ℕ → StrongDual 𝕜 X)
    {η : ℝ} (hη : 0 < η) :
    ∃ (Q : ℕ → ℕ → Finset ℕ) (wc : ℕ → ℕ → ℕ → ℝ) (e : ℕ → ℕ → ℕ → X)
      (e' : ℕ → ℕ → ℕ → StrongDual 𝕜 X),
      (∀ n m j, 0 ≤ wc n m j) ∧ (∀ n m, ∑ j ∈ Q n m, wc n m j = 1) ∧
      (∀ n m, ∀ j ∈ Q n m, N (e n m j) ≤ 3) ∧ (∀ n m, ∀ j ∈ Q n m, N.dual (e' n m j) ≤ 3) ∧
      (∀ n m, ∀ j ∈ Q n m, e' n m j (e n m j) = 1) ∧
      (∀ n m (T : X →L[𝕜] X),
        ‖∑ j ∈ Q n m, ((wc n m j : ℝ) : 𝕜) * e' n m j (T (e n m j)) - z T‖ ≤ η * N.opNorm T) ∧
      (∀ n m, ∀ j ∈ Q n m, ∀ n' m', ∀ j' ∈ Q n' m', (n, m, j) ≠ (n', m', j') →
        ‖e' n' m' j' (e n m j)‖ ≤ η) ∧
      (∀ n m, ∀ j ∈ Q n m, ‖e' n m j (P.base n).x‖ ≤ η ∧ ‖(P.base n).f (e n m j)‖ ≤ η) ∧
      (∀ n m, ∀ j ∈ Q n m, ∀ k ∈ R n, ‖e' n m j (u n k)‖ ≤ η ∧ ‖v n k (e n m j)‖ ≤ η) ∧
      (∀ n m, ∀ j ∈ Q n m, ‖e' n m j (P.rep n m).x‖ ≤ η ∧ ‖(P.rep n m).f (e n m j)‖ ≤ η) ∧
      (∀ φ : StrongDual 𝕜 X, ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ m, ∀ j ∈ Q n m, ‖φ (e n m j)‖ ≤ ε) ∧
      ∀ w : X, ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ m, ∀ j ∈ Q n m, ‖e' n m j w‖ ≤ ε := by
  classical
  have := separableSpace_dual_of_isReflexive hX
  obtain ⟨φs, hφs⟩ := TopologicalSpace.exists_dense_seq (StrongDual 𝕜 X)
  obtain ⟨ws, hws⟩ := TopologicalSpace.exists_dense_seq X
  obtain ⟨σ, hσ0, hση, hσn⟩ : ∃ σ : ℕ → ℝ, (∀ n, 0 < σ n) ∧ (∀ n, σ n ≤ η) ∧
      ∀ n, σ n ≤ 1 / ((n : ℝ) + 1) :=
    ⟨fun n => min η (1 / ((n : ℝ) + 1)), fun n => lt_min hη (by positivity),
      fun n => min_le_left _ _, fun n => min_le_right _ _⟩
  have hrange : ∀ n i, i ≤ n → i ∈ Finset.range (n + 1) := fun n i hi =>
    Finset.mem_range.2 (Nat.lt_succ_of_le hi)
  obtain ⟨CX, hCX⟩ : ∃ CX : ℕ × ℕ → Finset X, ∀ n m, (P.base n).x ∈ CX (n, m) ∧
      (P.rep n m).x ∈ CX (n, m) ∧ (∀ k ∈ R n, u n k ∈ CX (n, m)) ∧
      ∀ i ≤ n, ws i ∈ CX (n, m) :=
    ⟨fun c => insert (P.base c.1).x (insert (P.rep c.1 c.2).x
      ((R c.1).image (u c.1) ∪ (Finset.range (c.1 + 1)).image ws)), fun n m =>
      ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
        fun k hk => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hk))),
        fun i hi => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hrange n i hi))))⟩⟩
  obtain ⟨CF, hCF⟩ : ∃ CF : ℕ × ℕ → Finset (StrongDual 𝕜 X), ∀ n m, (P.base n).f ∈ CF (n, m) ∧
      (P.rep n m).f ∈ CF (n, m) ∧ (∀ k ∈ R n, v n k ∈ CF (n, m)) ∧
      ∀ i ≤ n, φs i ∈ CF (n, m) :=
    ⟨fun c => insert (P.base c.1).f (insert (P.rep c.1 c.2).f
      ((R c.1).image (v c.1) ∪ (Finset.range (c.1 + 1)).image φs)), fun n m =>
      ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
        fun k hk => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hk))),
        fun i hi => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hrange n i hi))))⟩⟩
  obtain ⟨ct, H, hH⟩ := exists_accum_choice
    (Fam := fun t s => CodeFamily N z (σ (Nat.unpair t).1) (s.1 ∪ CX (Nat.unpair t))
      (s.2 ∪ CF (Nat.unpair t)))
    (fun t s => exists_codeFamily hinf hX hT hz N hz1 hzK _ _ (hσ0 _))
    (fun t s F => (F.Q.image F.e, F.Q.image F.e'))
  have hσt : ∀ n m, σ (Nat.unpair (Nat.pair n m)).1 = σ n := fun n m => by
    rw [Nat.unpair_pair]
  have htx : ∀ n m, ∀ j ∈ (H (Nat.pair n m)).Q, ∀ x,
      x ∈ (ct (Nat.pair n m)).1 ∨ x ∈ CX (n, m) → ‖(H (Nat.pair n m)).e' j x‖ ≤ σ n := by
    intro n m j hj x hx
    refine ((H (Nat.pair n m)).test_x j hj x (Finset.mem_union.2 ?_)).trans (hσt n m).le
    rwa [Nat.unpair_pair]
  have htf : ∀ n m, ∀ j ∈ (H (Nat.pair n m)).Q, ∀ φ,
      φ ∈ (ct (Nat.pair n m)).2 ∨ φ ∈ CF (n, m) → ‖φ ((H (Nat.pair n m)).e j)‖ ≤ σ n := by
    intro n m j hj φ hφ
    refine ((H (Nat.pair n m)).test_f j hj φ (Finset.mem_union.2 ?_)).trans (hσt n m).le
    rwa [Nat.unpair_pair]
  have hcross : ∀ t' t, t' < t → ∀ j ∈ (H t').Q, (H t').e j ∈ (ct t).1 ∧ (H t').e' j ∈ (ct t).2 :=
    fun t' t h j hj => ⟨(hH t' t h).1 (Finset.mem_image_of_mem _ hj),
      (hH t' t h).2 (Finset.mem_image_of_mem _ hj)⟩
  have he3 : ∀ n (i : ℕ × ℕ), i.2 ∈ (H (Nat.pair n i.1)).Q →
      ‖(H (Nat.pair n i.1)).e i.2‖ ≤ N.lower⁻¹ * 3 := fun n i hi =>
    (N.norm_le_mul _).trans (mul_le_mul_of_nonneg_left ((H _).norm_e _ hi)
      (inv_nonneg.2 N.lower_pos.le))
  have he'3 : ∀ n (i : ℕ × ℕ), i.2 ∈ (H (Nat.pair n i.1)).Q →
      ‖(H (Nat.pair n i.1)).e' i.2‖ ≤ N.dual.lower⁻¹ * 3 := fun n i hi =>
    (N.dual.norm_le_mul _).trans (mul_le_mul_of_nonneg_left ((H _).dual_e' _ hi)
      (inv_nonneg.2 N.dual.lower_pos.le))
  refine ⟨fun n m => (H (Nat.pair n m)).Q, fun n m => (H (Nat.pair n m)).w,
    fun n m => (H (Nat.pair n m)).e, fun n m => (H (Nat.pair n m)).e',
    fun n m => (H (Nat.pair n m)).w_nonneg, fun n m => (H (Nat.pair n m)).w_sum,
    fun n m => (H (Nat.pair n m)).norm_e, fun n m => (H (Nat.pair n m)).dual_e',
    fun n m => (H (Nat.pair n m)).e'_e, fun n m T => ?_, ?_,
    fun n m j hj => ⟨(htx n m j hj _ (Or.inr (hCX n m).1)).trans (hση n),
      (htf n m j hj _ (Or.inr (hCF n m).1)).trans (hση n)⟩,
    fun n m j hj k hk => ⟨(htx n m j hj _ (Or.inr ((hCX n m).2.2.1 k hk))).trans (hση n),
      (htf n m j hj _ (Or.inr ((hCF n m).2.2.1 k hk))).trans (hση n)⟩,
    fun n m j hj => ⟨(htx n m j hj _ (Or.inr (hCX n m).2.1)).trans (hση n),
      (htf n m j hj _ (Or.inr (hCF n m).2.1)).trans (hση n)⟩,
    fun φ ε hε => ?_, fun w ε hε => ?_⟩
  ·
    exact ((H (Nat.pair n m)).mazur T).trans (mul_le_mul_of_nonneg_right
      ((hσt n m).le.trans (hση n)) (N.opNorm_nonneg T))
  ·
    intro n m j hj n' m' j' hj' hne
    by_cases hc : n = n' ∧ m = m'
    · obtain ⟨rfl, rfl⟩ := hc
      exact ((H _).offdiag j hj j' hj' fun h => hne (by rw [h])).trans
        ((hσt _ _).le.trans (hση _))
    · have hp : Nat.pair n m ≠ Nat.pair n' m' := fun h => hc (Nat.pair_eq_pair.1 h)
      rcases lt_or_gt_of_ne hp with h | h
      · exact (htx n' m' j' hj' _ (Or.inl (hcross _ _ h j hj).1)).trans (hση n')
      · exact (htf n m j hj _ (Or.inl (hcross _ _ h j' hj').2)).trans (hση n)
  ·
    obtain ⟨n₀, hn₀⟩ := exists_forall_norm_apply_le
      (I := fun n (i : ℕ × ℕ) => i.2 ∈ (H (Nat.pair n i.1)).Q)
      (a := fun n i => (H (Nat.pair n i.1)).e i.2) he3 hφs
      (fun n i hi k hk => (htf n i.1 i.2 hi _ (Or.inr ((hCF n i.1).2.2.2 k hk))).trans (hσn n))
      φ hε
    exact ⟨n₀, fun n hn m j hj => hn₀ n hn (m, j) hj⟩
  · obtain ⟨n₀, hn₀⟩ := exists_forall_norm_apply_le'
      (I := fun n (i : ℕ × ℕ) => i.2 ∈ (H (Nat.pair n i.1)).Q)
      (b := fun n i => (H (Nat.pair n i.1)).e' i.2) he'3 hws
      (fun n i hi k hk => (htx n i.1 i.2 hi _ (Or.inr ((hCX n i.1).2.2.2 k hk))).trans (hσn n))
      w hε
    exact ⟨n₀, fun n hn m j hj => hn₀ n hn (m, j) hj⟩
theorem exists_families [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    (hinf : ¬ FiniteDimensional 𝕜 X) (hX : IsReflexive 𝕜 X) (hT : IsScalarPlusCompact 𝕜 X)
    (hz : HasScalarTrace 𝕜 X) {N : EquivNorm 𝕜 X} {z : StrongDual 𝕜 (X →L[𝕜] X)}
    (hz1 : z (ContinuousLinearMap.id 𝕜 X) = 1)
    (hzK : ∀ K : X →L[𝕜] X, IsCompactOperator K → z K = 0)
    (hzN : ∀ T : X →L[𝕜] X, ‖z T‖ ≤ N.opNorm T) {ρ r d : ℝ} (P : Partition N ρ r d) {η : ℝ}
    (hη : 0 < η) : Nonempty (Families N z P η) := by
  obtain ⟨R, u, v, Ra, wa, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    h16⟩ := exists_residual_regions hX hT hz hz1 hzK hzN P hη
  obtain ⟨Q, wc, e, e', c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12⟩ :=
    exists_code_cells hinf hX hT hz hz1 hzK P R u v hη
  exact ⟨⟨R, u, v, Ra, wa, Q, wc, e, e', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
    h14, h15, h16, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12⟩⟩
end NormAttainment
end
section
noncomputable section
namespace NormAttainment
variable {𝕜 : Type*} [RCLike 𝕜]
theorem exists_near_not_isBad {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    (hinf : ¬ FiniteDimensional 𝕜 X) (hX : IsReflexive 𝕜 X) (hT : IsScalarPlusCompact 𝕜 X)
    (hz : HasScalarTrace 𝕜 X) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    (J : X →L[𝕜] H) (hJc : IsCompactOperator J) (hJi : Function.Injective J)
    (N : EquivNorm 𝕜 X) (hN₁ : IsUKK N (WeakTendsto 𝕜)) (hN₂ : IsUKK N.dual WeakStarTendsto)
    (hN₃ : N.IsRotund J) (hN₀ : dist N (EquivNorm.ref 𝕜 X) < Real.log 2)
    {b : ℝ} (hb₀ : 0 < b) (hb : b < 1 / 10) {a₀ : ℝ} (ha₀ : 0 < a₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ N' : EquivNorm 𝕜 X, dist N' N < ε ∧
      ∃ ξ > 0, ∀ M : EquivNorm 𝕜 X, dist M N' < ξ → ¬ M.IsBad J b a₀ := by
  obtain ⟨z, -, hz1, hzK⟩ := id hz
  have hzN : ∀ T : X →L[𝕜] X, ‖z T‖ ≤ N.opNorm T := by
    intro T
    obtain ⟨c, K, hK, rfl⟩ := hT T
    rw [map_add, map_smul, hz1, hzK K hK, smul_eq_mul, mul_one, add_zero]
    exact norm_le_opNorm hX hinf N c hK
  obtain ⟨θ, hθ, hθ4, hloc₁⟩ := exists_localTest₁ N hN₁ hb₀
  obtain ⟨s, hs, hsb, hsθ, ρ, hρ, hρθ, hloc₂⟩ :=
    exists_localTest₂ (J := J) hN₂ hN₃ hN₀ hz1 hzK hb₀ ha₀ hθ
  set δ : ℝ := min (ρ * θ * s / 1000) (ε / 2) with hδdef
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  set γ : ℝ := (δ * ρ / 1000) ^ 2 with hγdef
  have hγ : 0 < γ := by positivity
  set r : ℝ := γ * ρ ^ 2 / 1000 with hrdef
  have hr : 0 < r := by positivity
  obtain ⟨κ₀, hκ₀, hdrop⟩ := exists_drop N hN₁ hN₂ hr
  set κ : ℝ := min κ₀ (1 / 100) with hκdef
  have hκ : 0 < κ := lt_min hκ₀ (by norm_num)
  set d : ℝ := δ * κ * γ * ρ ^ 2 / 10000 with hddef
  have hd : 0 < d := by positivity
  have hC : Choice θ s ρ δ γ r κ d d d :=
    { θ_pos := hθ, θ_le := hθ4, s_pos := hs, s_le := hsθ, ρ_pos := hρ, ρ_le := hρθ,
      δ_pos := hδ, δ_le := min_le_left _ _, γ_pos := hγ,
      sqrt_γ_le := by rw [hγdef, Real.sqrt_sq (by positivity)],
      r_pos := hr, r_le := le_rfl, κ_pos := hκ, κ_le := min_le_right _ _,
      d_pos := hd, d_le := le_rfl, η_pos := hd, η_le := le_rfl, ξ_pos := hd, ξ_le := le_rfl }
  obtain ⟨P⟩ := exists_partition hX N ρ hr hd
  obtain ⟨F⟩ := exists_families hinf hX hT hz hz1 hzK hzN P hd
  refine ⟨F.newNorm δ γ, ?_, d, hd, fun M hM hbad => ?_⟩
  · calc dist (F.newNorm δ γ) N ≤ Real.log (1 + 11 / 10 * δ) := F.dist_newNorm_le hC
      _ ≤ 11 / 10 * δ := by
          have := Real.log_le_sub_one_of_pos (show 0 < 1 + 11 / 10 * δ by positivity)
          linarith
      _ < ε := by
          have := min_le_right (ρ * θ * s / 1000) (ε / 2)
          linarith
  ·
    obtain ⟨c, K, hbad⟩ := hbad
    exact Standing.not_isBadFor (F := F) (J := J) (b := b) (a₀ := a₀) (θ := θ) (s := s)
      (δ := δ) (γ := γ) (κ := κ) (ξ := d)
      { reflexive := hX, scalarPlusCompact := hT, choice := hC, z_id := hz1,
        z_compact := hzK, norm_z_le := hzN, test₁ := hloc₁ s hs.le hsb, test₂ := hloc₂,
        drop := hdrop.mono (min_le_left _ _) } hM hbad
end NormAttainment
end
section
noncomputable section
namespace NormAttainment
universe u
variable {𝕜 : Type*} [RCLike 𝕜]
abbrev localBall (𝕜 : Type*) [RCLike 𝕜] (X : Type*) [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
    Set (EquivNorm 𝕜 X) :=
  Metric.ball (EquivNorm.ref 𝕜 X) (Real.log 2)
theorem dense_notBad {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X] (hinf : ¬ FiniteDimensional 𝕜 X) (hX : IsReflexive 𝕜 X)
    (hT : IsScalarPlusCompact 𝕜 X) (hz : HasScalarTrace 𝕜 X) {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (J : X →L[𝕜] H) (hJc : IsCompactOperator J)
    (hJi : Function.Injective J) {U : ℕ → Set (EquivNorm 𝕜 X)} (hUo : ∀ n, IsOpen (U n))
    (hUd : ∀ n, Dense (U n))
    (hU : ∀ N : EquivNorm 𝕜 X, (∀ n, N ∈ U n) →
      IsUKK N (WeakTendsto 𝕜) ∧ IsUKK N.dual WeakStarTendsto ∧ N.IsRotund J)
    {b : ℝ} (hb₀ : 0 < b) (hb : b < 1 / 10) {a₀ : ℝ} (ha₀ : 0 < a₀) :
    Dense (interior {M : EquivNorm 𝕜 X | ¬ M.IsBad J b a₀} ∪ (closure (localBall 𝕜 X))ᶜ) := by
  have hG : Dense (⋂ n, U n) := dense_iInter_of_isOpen_nat hUo hUd
  rw [Metric.dense_iff]
  intro N₀ r hr
  by_cases hN₀ : N₀ ∈ closure (localBall 𝕜 X)
  · obtain ⟨N₁, hN₁, hN₀₁⟩ := Metric.mem_closure_iff.1 hN₀ (r / 3) (by positivity)
    obtain ⟨N, ⟨hN𝒰, hNball⟩, hNG⟩ := hG.inter_open_nonempty _
      (Metric.isOpen_ball.inter Metric.isOpen_ball)
      ⟨N₁, hN₁, Metric.mem_ball_self (show 0 < r / 3 by positivity)⟩
    obtain ⟨hN1, hN2, hN3⟩ := hU N (Set.mem_iInter.1 hNG)
    obtain ⟨N', hN'N, ξ, hξ, hfree⟩ := exists_near_not_isBad hinf hX hT hz J hJc hJi N hN1 hN2 hN3
      hN𝒰 hb₀ hb ha₀ (show 0 < r / 3 by positivity)
    refine ⟨N', ?_, Or.inl ?_⟩
    · rw [Metric.mem_ball] at hNball ⊢
      have h1 := dist_triangle N' N N₁
      have h2 := dist_triangle N' N₁ N₀
      rw [dist_comm] at hN₀₁
      linarith
    · rw [mem_interior]
      exact ⟨Metric.ball N' ξ, fun M hM => hfree M (Metric.mem_ball.1 hM), Metric.isOpen_ball,
        Metric.mem_ball_self hξ⟩
  · exact ⟨N₀, Metric.mem_ball_self hr, Or.inr hN₀⟩
theorem exists_renorming_attaining {X : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] [TopologicalSpace.SeparableSpace X] (hinf : ¬ FiniteDimensional 𝕜 X)
    (hX : IsReflexive 𝕜 X) (hT : IsScalarPlusCompact 𝕜 X) (hz : HasScalarTrace 𝕜 X)
    (h₁ : HasEquivUKKNorm 𝕜 X (WeakTendsto 𝕜))
    (h₂ : HasEquivUKKNorm 𝕜 (StrongDual 𝕜 X) WeakStarTendsto) :
    ∃ (Y : Type u) (_ : NormedAddCommGroup Y) (_ : NormedSpace 𝕜 Y) (_ : X ≃L[𝕜] Y),
      ∀ T : Y →L[𝕜] Y, ∃ y : Y, ‖y‖ = 1 ∧ ‖T y‖ = ‖T‖ := by
  obtain ⟨J, hJc, hJi⟩ := exists_compact_injective_l2 𝕜 X
  obtain ⟨U, hUo, hUd, hU⟩ := exists_generic hX h₁ h₂ J
  set V : ℕ × ℕ → Set (EquivNorm 𝕜 X) := fun jk =>
    interior {M : EquivNorm 𝕜 X | ¬ M.IsBad J (1 / ((jk.1 : ℝ) + 11)) (1 / ((jk.2 : ℝ) + 1))} ∪
      (closure (localBall 𝕜 X))ᶜ with hV
  have hVo : ∀ jk, IsOpen (V jk) := fun jk => isOpen_interior.union isClosed_closure.isOpen_compl
  have hVd : ∀ jk, Dense (V jk) := fun jk =>
    dense_notBad hinf hX hT hz J hJc hJi hUo hUd hU (by positivity)
      (one_div_lt_one_div_of_lt (by norm_num) (by linarith [(jk.1.cast_nonneg : (0 : ℝ) ≤ jk.1)]))
      (by positivity)
  set W : ℕ ⊕ (ℕ × ℕ) → Set (EquivNorm 𝕜 X) := Sum.elim U V with hW
  have hWo : ∀ i, IsOpen (W i) := fun i => by
    cases i with
    | inl n => exact hUo n
    | inr jk => exact hVo jk
  have hWd : ∀ i, Dense (W i) := fun i => by
    cases i with
    | inl n => exact hUd n
    | inr jk => exact hVd jk
  obtain ⟨N, hN𝒰, hNW⟩ := (dense_iInter_of_isOpen hWo hWd).inter_open_nonempty (localBall 𝕜 X)
    Metric.isOpen_ball ⟨_, Metric.mem_ball_self (Real.log_pos one_lt_two)⟩
  rw [Set.mem_iInter] at hNW
  obtain ⟨-, hN2, -⟩ := hU N fun n => hNW (Sum.inl n)
  have hnotbad : ∀ j k : ℕ, ¬ N.IsBad J (1 / ((j : ℝ) + 11)) (1 / ((k : ℝ) + 1)) := by
    intro j k
    rcases hNW (Sum.inr (j, k)) with h | h
    · exact interior_subset h
    · exact absurd (subset_closure hN𝒰) h
  refine ⟨N.Space, inferInstance, inferInstance, N.equiv, fun T => ?_⟩
  obtain ⟨x, hx, hTx⟩ :=
    EquivNorm.isAttaining_of_forall_not_isBad hinf hX hT hz hJc hJi N hN2 hnotbad (N.conj.symm T)
  refine ⟨N.equiv x, by rw [EquivNorm.norm_equiv, hx], ?_⟩
  have h : T (N.equiv x) = N.equiv (N.conj.symm T x) := by
    rw [EquivNorm.conj_symm_apply_apply, ContinuousLinearEquiv.apply_symm_apply]
  rw [h, EquivNorm.norm_equiv, hTx, EquivNorm.opNorm_conj_symm]
end NormAttainment
end

theorem OMA.solution : OMA.R_mo_232291_R1_H1_R1.H1 := by
  intro X _ _ _ _ hinf hR hS hT h1 h2
  exact NormAttainment.exists_renorming_attaining (𝕜 := ℝ) hinf hR hS hT h1 h2
