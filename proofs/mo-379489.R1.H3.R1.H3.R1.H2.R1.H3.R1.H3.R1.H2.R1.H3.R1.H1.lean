import OMAReductions.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

open NormedSpace

open OMA.S_mo_379489 OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1
open Set Metric MeasureTheory
open scoped ENNReal

private abbrev E := Space 3

private theorem extend_one (e : E) (he : ‖e‖ = 1) :
    ∃ b : OrthonormalBasis (Fin 3) ℝ E, b 0 = e := by
  have ho : Orthonormal ℝ (({0} : Set (Fin 3)).domRestrict (fun _ => e)) := by
    refine ⟨fun _ => he, ?_⟩
    rintro ⟨i, hi⟩ ⟨j, hj⟩ hne
    exact (hne (Subtype.ext (hi.trans hj.symm))).elim
  obtain ⟨b, hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq
    (show Module.finrank ℝ E = Fintype.card (Fin 3) by simp [E, Space])
  exact ⟨b, hb 0 (Set.mem_singleton 0)⟩

private theorem extend_two (e f : E) (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : inner ℝ e f = 0) :
    ∃ b : OrthonormalBasis (Fin 3) ℝ E, b 0 = e ∧ b 1 = f := by
  let A : Set (Fin 3) := {0, 1}
  let g : Fin 3 → E := fun i => if i = 0 then e else f
  have ho : Orthonormal ℝ (A.domRestrict g) := by
    refine ⟨fun i => by change ‖g i‖ = 1; simp [g, apply_ite, he, hf], ?_⟩
    rintro ⟨i, hi⟩ ⟨j, hj⟩ hne
    change inner ℝ (g i) (g j) = 0
    have hij : i ≠ j := fun h => hne (Subtype.ext h)
    have hfe := (real_inner_comm e f).trans hef
    simp only [A, mem_insert_iff, mem_singleton_iff] at hi hj
    unfold g
    split_ifs <;> first | assumption | omega
  obtain ⟨b, hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq
    (show Module.finrank ℝ E = Fintype.card (Fin 3) by simp [E, Space])
  exact ⟨b, by simpa [g] using hb 0 (by simp [A]),
    by simpa [g] using hb 1 (by simp [A])⟩

private theorem parallelepiped_lower {K : Set E} (hK : Convex ℝ K) {c : E} (hc : c ∈ K)
    (b : OrthonormalBasis (Fin 3) ℝ E) (p : Fin 3 → E) (hp : ∀ i, p i ∈ K)
    (h10 : inner ℝ (b 1) (p 0 - c) = 0)
    (h20 : inner ℝ (b 2) (p 0 - c) = 0)
    (h21 : inner ℝ (b 2) (p 1 - c) = 0) :
    ENNReal.ofReal (|inner ℝ (b 0) (p 0 - c) * inner ℝ (b 1) (p 1 - c) *
      inner ℝ (b 2) (p 2 - c)| / 27) ≤ volume K := by
  let v : Fin 3 → E := fun i => (1 / 3 : ℝ) • (p i - c)
  have hsubset : parallelepiped v ⊆ (fun x : E => x + c) ⁻¹' K := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := (mem_parallelepiped_iff v x).mp hx
    let a : Fin 4 → ℝ := ![t 0 / 3, t 1 / 3, t 2 / 3, 1 - (t 0 + t 1 + t 2) / 3]
    let q : Fin 4 → E := ![p 0, p 1, p 2, c]
    have hq : ∀ i : Fin 4, q i ∈ K := by
      intro i
      fin_cases i <;> simp [q, hp, hc]
    have h₀ : ∀ i : Fin 3, 0 ≤ t i := ht.1
    have h₁ : ∀ i : Fin 3, t i ≤ 1 := ht.2
    have ha : ∀ i : Fin 4, 0 ≤ a i := by
      intro i
      fin_cases i <;> simp [a] <;>
        linarith [h₀ 0, h₀ 1, h₀ 2, h₁ 0, h₁ 1, h₁ 2]
    have hsum : ∑ i, a i = 1 := by
      simp [a, Fin.sum_univ_four]
      ring
    have hh := hK.sum_mem (t := Finset.univ) (fun i _ => ha i) hsum (fun i _ => hq i)
    change (∑ i, t i • v i) + c ∈ K
    convert hh using 1
    simp [a, q, v, Fin.sum_univ_three, Fin.sum_univ_four]
    module
  have hvol := measure_mono (μ := volume) hsubset
  rw [measure_preimage_add_right, ← b.addHaar_eq_volume,
    Measure.addHaar_parallelepiped, b.addHaar_eq_volume] at hvol
  have hdet : b.toBasis.det v =
      inner ℝ (b 0) (p 0 - c) * inner ℝ (b 1) (p 1 - c) * inner ℝ (b 2) (p 2 - c) / 27 := by
    rw [Module.Basis.det_apply, Matrix.det_fin_three]
    simp only [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply, v, inner_smul_right, h10, h20, h21]
    ring
  simpa [hdet, abs_div] using hvol

theorem OMA.solution : OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1.H1 := by
  refine ⟨216, by norm_num, ?_⟩
  intro K hKcompact hK hball
  obtain ⟨c, r, hr, hball⟩ := hball
  have hc : c ∈ K := hball (mem_closedBall_self hr.le)
  let v : E → E := fun x => x - c
  have hvr : ∀ e : E, ‖e‖ = 1 → c + r • e ∈ K := by
    intro e he
    apply hball
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, he, mul_one,
      Real.norm_eq_abs, abs_of_nonneg hr.le]
  obtain ⟨p₀, hp₀, hmax₀⟩ := hKcompact.exists_isMaxOn ⟨c, hc⟩
    (f := fun x => ‖v x‖) (by dsimp [v]; fun_prop)
  let d₀ := ‖v p₀‖
  let e := normalize (v p₀)
  have hd₀ : 0 < d₀ := by
    have h := isMaxOn_iff.mp hmax₀ _ (hvr (EuclideanSpace.single 0 1) (by simp))
    dsimp [v] at h
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr.le] at h
    exact hr.trans_le (by simpa using h)
  have hre : ‖e‖ = 1 := norm_normalize_eq_one_iff.mpr (norm_pos_iff.mp hd₀)
  have hev : v p₀ = d₀ • e := (norm_smul_normalize _).symm
  let w : E → E := fun x => v x - inner ℝ e (v x) • e
  have horth : ∀ x : E, inner ℝ e (w x) = 0 := by
    intro x
    simp [w, inner_sub_right, inner_smul_right, hre]
  obtain ⟨p₁, hp₁, hmax₁⟩ := hKcompact.exists_isMaxOn ⟨c, hc⟩
    (f := fun x => ‖w x‖) (by dsimp [w, v]; fun_prop)
  let d₁ := ‖w p₁‖
  have hd₁ : 0 < d₁ := by
    obtain ⟨a, ha⟩ := extend_one e hre
    have h := isMaxOn_iff.mp hmax₁ _ (hvr (a 1) (a.orthonormal.1 1))
    have hoe : inner ℝ e (a 1) = 0 := by
      rw [← ha]
      exact a.orthonormal.2 (by decide)
    dsimp [w, v] at h
    rw [add_sub_cancel_left, inner_smul_right, hoe, mul_zero, zero_smul, sub_zero,
      norm_smul, a.orthonormal.1, mul_one, Real.norm_eq_abs, abs_of_nonneg hr.le] at h
    exact hr.trans_le h
  let f := normalize (w p₁)
  have hrf : ‖f‖ = 1 := norm_normalize_eq_one_iff.mpr (norm_pos_iff.mp hd₁)
  have hfw : w p₁ = d₁ • f := (norm_smul_normalize _).symm
  have hef : inner ℝ e f = 0 := by simp [f, NormedSpace.normalize, inner_smul_right, horth]
  obtain ⟨b, hb₀, hb₁⟩ := extend_two e f hre hrf hef
  obtain ⟨p₂, hp₂, hmax₂⟩ := hKcompact.exists_isMaxOn ⟨c, hc⟩
    (f := fun x => |inner ℝ (b 2) (v x)|) (by dsimp [v]; fun_prop)
  let d₂ := |inner ℝ (b 2) (v p₂)|
  have hselfb (i : Fin 3) : inner ℝ (b i) (b i) = 1 := by
    rw [real_inner_self_eq_norm_sq, b.orthonormal.1, one_pow]
  have hd₂ : 0 < d₂ := by
    have h := isMaxOn_iff.mp hmax₂ _ (hvr (b 2) (b.orthonormal.1 2))
    dsimp [v] at h
    rw [add_sub_cancel_left, inner_smul_right, hselfb, mul_one, abs_of_nonneg hr.le] at h
    exact hr.trans_le h
  have hor (i : Fin 3) (hi : i ≠ 0) : inner ℝ (b i) e = 0 :=
    hb₀ ▸ b.orthonormal.2 hi
  have ht0 (i : Fin 3) (hi : i ≠ 0) : inner ℝ (b i) (v p₀) = 0 := by
    rw [hev, inner_smul_right, hor i hi, mul_zero]
  have hrew (i : Fin 3) (hi : i ≠ 0) (x : E) :
      inner ℝ (b i) (v x) = inner ℝ (b i) (w x) := by
    simp [w, inner_sub_right, inner_smul_right, hor i hi]
  have hdiag₀ : inner ℝ (b 0) (v p₀) = d₀ := by
    rw [hev, ← hb₀, inner_smul_right, hselfb, mul_one]
  have hdiag₁ : inner ℝ (b 1) (v p₁) = d₁ := by
    rw [hrew 1 (by decide), hfw, ← hb₁, inner_smul_right, hselfb, mul_one]
  have htri : inner ℝ (b 2) (v p₁) = 0 := by
    rw [hrew 2 (by decide), hfw, ← hb₁, inner_smul_right,
      b.orthonormal.2 (show (2 : Fin 3) ≠ 1 by decide), mul_zero]
  have hvolume : ENNReal.ofReal (d₀ * d₁ * d₂ / 27) ≤ volume K := by
    let p : Fin 3 → E := ![p₀, p₁, p₂]
    have hp : ∀ i, p i ∈ K := by intro i; fin_cases i <;> simpa [p]
    have hh := parallelepiped_lower hK hc b p hp
      (ht0 1 (by decide)) (ht0 2 (by decide)) htri
    simpa [p, v, hdiag₀, hdiag₁, abs_mul, abs_of_pos hd₀, abs_of_pos hd₁, d₂] using hh
  let shift : E := WithLp.toLp 2 ![-d₀, -d₁, -d₂]
  refine ⟨b.repr.symm, c + b.repr.symm shift, 2 * d₀, 2 * d₁, 2 * d₂,
    by positivity, by positivity, by positivity, ?_, ?_⟩
  · intro x hx
    have hbound₀ : |b.repr (v x) 0| ≤ d₀ := by
      rw [b.repr_apply_apply]
      exact (abs_real_inner_le_norm _ _).trans (by
        simpa [b.orthonormal.1] using isMaxOn_iff.mp hmax₀ x hx)
    have hbound₁ : |b.repr (v x) 1| ≤ d₁ := by
      rw [b.repr_apply_apply, hrew 1 (by decide)]
      exact (abs_real_inner_le_norm _ _).trans (by
        simpa [b.orthonormal.1] using isMaxOn_iff.mp hmax₁ x hx)
    have hbound₂ : |b.repr (v x) 2| ≤ d₂ := by
      rw [b.repr_apply_apply]
      exact isMaxOn_iff.mp hmax₂ x hx
    refine ⟨b.repr (v x) - shift, ?_, ?_⟩
    · have bound (a d : ℝ) (h : |a| ≤ d) : a - -d ∈ Set.Icc 0 (2 * d) := by
        obtain ⟨hl, hu⟩ := abs_le.mp h
        exact ⟨by linarith, by linarith⟩
      exact ⟨bound _ _ hbound₀, bound _ _ hbound₁, bound _ _ hbound₂⟩
    · change b.repr.symm (b.repr (v x) - shift) + (c + b.repr.symm shift) = x
      rw [map_sub, b.repr.symm_apply_apply]
      dsimp [v]
      abel
  · rw [show 2 * d₀ * (2 * d₁) * (2 * d₂) = 216 * (d₀ * d₁ * d₂ / 27) by ring,
      ENNReal.ofReal_mul (by norm_num)]
    gcongr
