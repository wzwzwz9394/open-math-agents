import OMAReductions.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! A three-dimensional lattice covering bound from successive orthogonal slices. -/

namespace OMA.P_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2

open Module LinearMap
open scoped InnerProductSpace

private noncomputable abbrev realBilin (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    LinearMap.BilinForm ℝ E := innerₗ E

private noncomputable abbrev dual (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : Submodule ℤ E) := BilinForm.dualSubmodule (realBilin E) L

private theorem mem_dual {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : Submodule ℤ E} {w : E} :
    w ∈ dual E L ↔ ∀ z ∈ L, ∃ k : ℤ, (k : ℝ) = ⟪w, z⟫_ℝ := by
  simp only [dual, BilinForm.mem_dualSubmodule, Submodule.mem_one, realBilin, innerₗ_apply_apply]
  rfl

private theorem inner_nondegenerate (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    (realBilin E).Nondegenerate := by
  constructor <;> intro x h <;> simpa using h x

private theorem exists_shortest_dual {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (hE : 0 < finrank ℝ E) :
    ∃ w ∈ dual E L, w ≠ 0 ∧ ∀ w' ∈ dual E L, w' ≠ 0 → ‖w‖ ≤ ‖w'‖ := by
  classical
  let b := (Module.Free.chooseBasis ℤ L).ofZLatticeBasis ℝ L
  let db := BilinForm.dualBasis (realBilin E) (inner_nondegenerate E) b
  have hD : dual E L = Submodule.span ℤ (Set.range db) := by
    change BilinForm.dualSubmodule (realBilin E) L = _
    nth_rw 1 [← (Module.Free.chooseBasis ℤ L).ofZLatticeBasis_span ℝ L]
    exact BilinForm.dualSubmodule_span_of_basis _ (inner_nondegenerate E) b
  let : Fintype (Module.Free.ChooseBasisIndex ℤ L) := Fintype.ofFinite _
  have hI : Nonempty (Module.Free.ChooseBasisIndex ℤ L) := by
    apply Fintype.card_pos_iff.mp
    rwa [← finrank_eq_card_basis b]
  let w₀ := db (Classical.choice hI)
  let C : Set E := {w | w ∈ dual E L ∧ w ≠ 0 ∧ ‖w‖ ≤ ‖w₀‖}
  have hC : C.Finite := by
    apply (ZSpan.setFinite_inter db (Metric.isBounded_closedBall (x := (0 : E)) (r := ‖w₀‖))).subset
    intro w hw
    exact ⟨by simpa [dist_zero_right] using hw.2.2, by simpa [← hD] using hw.1⟩
  have hw₀ : w₀ ∈ C := by
    refine ⟨?_, db.ne_zero _, le_rfl⟩
    rw [hD]
    exact Submodule.subset_span ⟨_, rfl⟩
  obtain ⟨w, hw, hmin⟩ := C.exists_min_image norm hC ⟨w₀, hw₀⟩
  refine ⟨w, hw.1, hw.2.1, ?_⟩
  intro w' hw' hw'₀
  by_cases hbound : ‖w'‖ ≤ ‖w₀‖
  · exact hmin w' ⟨hw', hw'₀, hbound⟩
  · exact hw.2.2.trans (le_of_not_ge hbound)

private theorem primitive_shortest {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {w : E} (hw : w ∈ dual E L) (hw₀ : w ≠ 0)
    (hmin : ∀ z ∈ dual E L, z ≠ 0 → ‖w‖ ≤ ‖z‖) :
    ∃ v ∈ L, ⟪w, v⟫_ℝ = 1 := by
  let p : L →ₗ[ℤ] ℤ := BilinForm.dualSubmoduleToDual (realBilin E) L ⟨w, hw⟩
  have hp (v : L) : (p v : ℝ) = ⟪w, (v : E)⟫_ℝ :=
    BilinForm.dualSubmoduleParing_spec (realBilin E) ⟨w, hw⟩ v
  let d := Submodule.IsPrincipal.generator p.range
  have hdmem : d ∈ p.range := Submodule.IsPrincipal.generator_mem p.range
  obtain ⟨v, hv⟩ := LinearMap.mem_range.mp hdmem
  have hd₀ : d ≠ 0 := by
    intro hd₀
    apply hw₀
    have hh : innerₗ E w = 0 := by
      apply LinearMap.ext_on (IsZLattice.span_top (K := ℝ) (L := L))
      intro z hz
      obtain ⟨j, hj⟩ := (Submodule.IsPrincipal.mem_iff_eq_smul_generator p.range).mp
        (LinearMap.mem_range_self p ⟨z, hz⟩)
      change ⟪w, z⟫_ℝ = 0
      rw [← hp ⟨z, hz⟩]
      have hzero : p ⟨z, hz⟩ = 0 := by
        change p ⟨z, hz⟩ = j • d at hj
        simpa [hd₀] using hj
      simp [hzero]
    exact (inner_nondegenerate E).1 w (fun z => LinearMap.congr_fun hh z)
  have hdabs : |(d : ℝ)| ≤ 1 := by
    let w' : E := (d : ℝ)⁻¹ • w
    have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd₀
    have hw' : w' ∈ dual E L := by
      rw [mem_dual]
      intro z hz
      obtain ⟨j, hj⟩ := (Submodule.IsPrincipal.mem_iff_eq_smul_generator p.range).mp
        (LinearMap.mem_range_self p ⟨z, hz⟩)
      refine ⟨j, ?_⟩
      have hj' : p ⟨z, hz⟩ = j * d := by simpa [d, zsmul_eq_mul] using hj
      rw [show ⟪w', z⟫_ℝ = (d : ℝ)⁻¹ * ⟪w, z⟫_ℝ by simp [w', real_inner_smul_left],
        ← hp ⟨z, hz⟩, hj', Int.cast_mul]
      field_simp [hdR]
    have hw'₀ : w' ≠ 0 := smul_ne_zero (inv_ne_zero hdR) hw₀
    have hcompare := hmin w' hw' hw'₀
    rw [show ‖w'‖ = ‖w‖ / |(d : ℝ)| by simp [w', norm_smul, Real.norm_eq_abs, div_eq_inv_mul]] at hcompare
    have hm := (le_div_iff₀ (abs_pos.mpr hdR)).mp hcompare
    exact (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hw₀)).mp (by simpa [mul_comm] using hm)
  have hdint : |d| ≤ 1 := by
    exact_mod_cast hdabs
  have hv' : ⟪w, (v : E)⟫_ℝ = (d : ℝ) := by rw [← hp, hv]
  have hc := abs_le.mp hdint
  obtain hd | hd : d = 1 ∨ d = -1 := by omega
  · exact ⟨v, v.property, by simp [hv', hd]⟩
  · exact ⟨-(v : E), L.neg_mem v.property, by simp [hv', hd]⟩

private noncomputable def planeBound : ℕ → ℝ
  | 0 => 0
  | n + 1 => 1 / 2 + (5 / 4) * planeBound n

universe u

private theorem lattice_near (n : ℕ) :
    ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L],
    finrank ℝ E = n → ∀ s : ℝ, 0 < s →
    (∀ w ∈ dual E L, w ≠ 0 → s ≤ ‖w‖) →
    ∀ x : E, ∃ y ∈ L, ‖x - y‖ * s ≤ planeBound n := by
  induction n with
  | zero =>
    intro E _ _ _ L _ _ hdim s hs hshort x
    let : Subsingleton E := Module.finrank_zero_iff.mp hdim
    exact ⟨0, L.zero_mem, by simp [Subsingleton.elim x 0, planeBound]⟩
  | succ n ih =>
    intro E _ _ _ L _ _ hdim s hs hshort x
    obtain ⟨w, hw, hw₀, hmin⟩ := exists_shortest_dual L (by omega)
    obtain ⟨v, hv, hv₁⟩ := primitive_shortest L hw hw₀ hmin
    have hwp : 0 < ‖w‖ := norm_pos_iff.mpr hw₀
    have hsw := hshort w hw hw₀
    -- The shortest dual vector defines parallel slices of the lattice.
    let P := (ℝ ∙ w)ᗮ
    let L₀ := ZLattice.comap ℝ L P.subtype
    let : DiscreteTopology L₀ :=
      ZLattice.comap_discreteTopology ℝ L continuous_subtype_val Subtype.val_injective
    let proj : E →ₗ[ℝ] P :=
      (LinearMap.id - (LinearMap.toSpanSingleton ℝ E v).comp (innerₗ E w)).codRestrict P
        (fun z => by
          change z - ⟪w, z⟫_ℝ • v ∈ (ℝ ∙ w)ᗮ
          simp [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
            real_inner_smul_right, hv₁])
    have hproj (z : E) : (proj z : E) = z - ⟪w, z⟫_ℝ • v := rfl
    have hprojL (z : E) (hz : z ∈ L) : proj z ∈ L₀ := by
      obtain ⟨j, hj⟩ := mem_dual.mp hw z hz
      change (proj z : E) ∈ L
      rw [hproj, ← hj, Int.cast_smul_eq_zsmul ℝ]
      exact L.sub_mem hz (L.smul_mem j hv)
    have hpfix (z : P) : proj (z : E) = z := by
      apply Subtype.ext
      rw [hproj, Submodule.mem_orthogonal_singleton_iff_inner_right.mp z.property, zero_smul, sub_zero]
    let : IsZLattice ℝ L₀ := ⟨by
      apply top_unique
      intro z _
      have hz : (z : E) ∈ Submodule.span ℝ (L : Set E) := by
        rw [IsZLattice.span_top (K := ℝ) (L := L)]
        trivial
      have hout : proj (z : E) ∈ (Submodule.span ℝ (L : Set E)).map proj :=
        Submodule.mem_map.mpr ⟨z, hz, rfl⟩
      rw [hpfix, Submodule.map_span] at hout
      exact (Submodule.span_mono (by
        rintro _ ⟨y, hy, rfl⟩
        exact hprojL y hy)) hout⟩
    have hdimP : finrank ℝ P = n := by
      let : Fact (finrank ℝ E = n + 1) := ⟨hdim⟩
      exact Submodule.finrank_orthogonal_span_singleton hw₀
    -- Lift each dual vector of the central slice and round its normal coefficient.
    have hdualP : ∀ z ∈ dual P L₀, z ≠ 0 → 4 / 5 * s ≤ ‖z‖ := by
      intro z hz hz₀
      let k := round ⟪(z : E), v⟫_ℝ
      let a := (k : ℝ) - ⟪(z : E), v⟫_ℝ
      let Z := (z : E) + a • w
      have ha : |a| ≤ 1 / 2 := by
        dsimp [a, k]
        rw [abs_sub_comm]
        exact abs_sub_round _
      have hZ : Z ∈ dual E L := by
        rw [mem_dual]
        intro y hy
        obtain ⟨j, hj⟩ := mem_dual.mp hw y hy
        obtain ⟨m, hm⟩ := mem_dual.mp hz (proj y) (hprojL y hy)
        change (m : ℝ) = ⟪(z : E), (proj y : E)⟫_ℝ at hm
        refine ⟨m + j * k, ?_⟩
        rw [hproj, inner_sub_right, real_inner_smul_right] at hm
        push_cast
        rw [hm]
        simp only [Z, a, inner_add_left, real_inner_smul_left, ← hj]
        ring
      have horth : ⟪(z : E), w⟫_ℝ = 0 :=
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp z.property
      have hZsq : ‖Z‖ ^ 2 = ‖z‖ ^ 2 + (|a| * ‖w‖) ^ 2 := by
        change ‖(z : E) + a • w‖ ^ 2 = _
        rw [norm_add_sq_real, real_inner_smul_right, horth, norm_smul, Real.norm_eq_abs]
        simp
      have hZ₀ : Z ≠ 0 := by
        intro hzero
        have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz₀
        rw [hzero, norm_zero] at hZsq
        nlinarith only [hZsq, sq_nonneg (|a| * ‖w‖), mul_pos hzpos hzpos]
      have h1 := pow_le_pow_left₀ (norm_nonneg w) (hmin Z hZ hZ₀) 2
      have h2 := pow_le_pow_left₀ (by positivity : 0 ≤ |a| * ‖w‖)
        (mul_le_mul_of_nonneg_right ha (norm_nonneg w)) 2
      rw [hZsq] at h1
      have h3 : (4 / 5 : ℝ) * ‖w‖ ≤ ‖z‖ := by
        by_contra! hlt
        have hh := pow_lt_pow_left₀ hlt (norm_nonneg z) (by decide : (2 : ℕ) ≠ 0)
        nlinarith only [h1, h2, hh, sq_nonneg ‖w‖]
      exact (mul_le_mul_of_nonneg_left hsw (by norm_num)).trans h3
    -- Round to a slice and apply the covering estimate inside that slice.
    let j := round ⟪w, x⟫_ℝ
    let y := x - j • v
    let b := ⟪w, y⟫_ℝ / ‖w‖ ^ 2
    have hb : |⟪w, y⟫_ℝ| ≤ 1 / 2 := by
      simpa [y, j, inner_sub_right, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right, hv₁]
        using abs_sub_round ⟪w, x⟫_ℝ
    let y₀ : P := ⟨y - b • w, by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
        real_inner_smul_right, real_inner_self_eq_norm_sq]
      dsimp [b]
      field_simp [hwp.ne']
      ring⟩
    obtain ⟨z, hz, hdist⟩ :=
      ih P L₀ hdimP (4 / 5 * s) (by positivity) hdualP y₀
    have hzL : (z : E) ∈ L := hz
    have hnormal : ‖b • w‖ * s ≤ 1 / 2 := by
      have he : ‖b • w‖ = |⟪w, y⟫_ℝ| / ‖w‖ := by
        rw [norm_smul, Real.norm_eq_abs, show b = ⟪w, y⟫_ℝ / ‖w‖ ^ 2 from rfl,
          abs_div, abs_of_pos (sq_pos_of_pos hwp)]
        field_simp [hwp.ne']
      rw [he]
      calc
        |⟪w, y⟫_ℝ| / ‖w‖ * s ≤ |⟪w, y⟫_ℝ| / ‖w‖ * ‖w‖ :=
          mul_le_mul_of_nonneg_left hsw (by positivity)
        _ = |⟪w, y⟫_ℝ| := div_mul_cancel₀ _ hwp.ne'
        _ ≤ 1 / 2 := hb
    have hsplit :
        x - (j • v + (z : E)) = ((y₀ : E) - (z : E)) + b • w := by
      change x - (j • v + (z : E)) = x - j • v - b • w - (z : E) + b • w
      abel
    refine ⟨j • v + (z : E), L.add_mem (L.smul_mem j hv) hzL, ?_⟩
    rw [hsplit, planeBound]
    have htri := mul_le_mul_of_nonneg_right (norm_add_le ((y₀ : E) - (z : E)) (b • w)) hs.le
    change ‖(y₀ : E) - (z : E)‖ * (4 / 5 * s) ≤ planeBound n at hdist
    linarith only [htri, hnormal, hdist]

open Matrix
open scoped Matrix

theorem box_flatness (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : M.det ≠ 0)
    (t : Fin 3 → ℝ)
    (hempty : ∀ n : Fin 3 → ℤ, ∃ i, 1 < |(M *ᵥ (fun j => (n j : ℝ))) i - t i|) :
    ∃ d : Fin 3 → ℝ, (∃ i, d i ≠ 0) ∧ (∀ i, |d i| ≤ 2) ∧
      ∀ j, ∃ c : ℤ, (d ᵥ* M) j = (c : ℝ) := by
  classical
  let E := EuclideanSpace ℝ (Fin 3)
  let e : (Fin 3 → ℝ) ≃ₗ[ℝ] E :=
    (Matrix.toLinearEquiv' M (M.invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr hM))).trans
      (EuclideanSpace.equiv (Fin 3) ℝ).symm.toLinearEquiv
  have he (f : Fin 3 → ℝ) (i : Fin 3) : e f i = (M *ᵥ f) i := by
    rfl
  let b := (Pi.basisFun ℝ (Fin 3)).map e
  let L := Submodule.span ℤ (Set.range b)
  have hE : finrank ℝ E = 3 := by simp [E, EuclideanSpace]
  by_contra h
  have hshort : ∀ w ∈ dual E L, w ≠ 0 → (2 : ℝ) ≤ ‖w‖ := by
    intro w hw hw₀
    by_contra! hlt
    apply h
    refine ⟨fun i => w i, ?_, ?_, ?_⟩
    · by_contra! hz
      apply hw₀
      ext i
      exact hz i
    · intro i
      exact (PiLp.norm_apply_le w i).trans (le_of_lt hlt)
    · intro j
      obtain ⟨c, hc⟩ := mem_dual.mp hw (b j) (Submodule.subset_span ⟨j, rfl⟩)
      refine ⟨c, ?_⟩
      rw [hc]
      have hcol (i : Fin 3) : b j i = M i j := by
        change e (Pi.basisFun ℝ (Fin 3) j) i = M i j
        rw [he]
        simp [Matrix.mulVec, dotProduct, Pi.basisFun_apply, Pi.single_apply]
      change (w.ofLp ᵥ* M) j = ⟪(w : EuclideanSpace ℝ (Fin 3)), (b j : EuclideanSpace ℝ (Fin 3))⟫_ℝ
      rw [PiLp.inner_apply]
      simp [Matrix.vecMul, dotProduct, hcol, mul_comm]
  let x : E := (EuclideanSpace.equiv (Fin 3) ℝ).symm t
  obtain ⟨y, hy, hnear⟩ := lattice_near 3 E L hE 2 (by norm_num) hshort x
  have hnear' : ‖x - y‖ ≤ 1 := by
    norm_num [planeBound] at hnear
    linarith
  have hrepr := (b.mem_span_iff_repr_mem ℤ y).mp hy
  choose n hn using hrepr
  have hy_eq : y = e (fun i => (n i : ℝ)) := by
    apply b.repr.injective
    ext i
    simp only [b, Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, Pi.basisFun_repr]
    exact (hn i).symm
  obtain ⟨i, hi⟩ := hempty n
  have hh := PiLp.norm_apply_le (x - y) i
  apply (not_lt_of_ge (hh.trans hnear')) ?_
  change 1 < |t i - y i|
  rw [abs_sub_comm, hy_eq, he]
  exact hi

end OMA.P_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
  exact OMA.P_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2.box_flatness
