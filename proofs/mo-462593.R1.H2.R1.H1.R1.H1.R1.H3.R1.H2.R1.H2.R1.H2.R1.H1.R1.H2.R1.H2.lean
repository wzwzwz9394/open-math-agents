import OMAReductions.R_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open MeasureTheory Set Topology Filter
open scoped Pointwise ENNReal

theorem OMA.solution : OMA.R_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  classical
  intro A gA tA tgA lc sc t2 mA bA Γ hcount mQ bQ s hs hsright hK
  let q : A → A ⧸ Γ := QuotientGroup.mk
  have hqm : Measurable q := QuotientGroup.continuous_mk.measurable
  have hsq (z : A ⧸ Γ) : q (s z) = z := hsright z
  let rightHaar : Measure A := (Measure.haar : Measure A).inv
  letI : rightHaar.IsMulRightInvariant := by dsimp [rightHaar]; infer_instance
  letI : SMulInvariantMeasure Γ.op A rightHaar :=
    ⟨fun ⟨g, _⟩ _ h => SMulInvariantMeasure.measure_preimage_smul (μ := rightHaar) g h⟩
  have measurableRange (u : (A ⧸ Γ) → A) (hu : Measurable u)
      (huq : Function.RightInverse u q) : MeasurableSet (Set.range u) := by
    have hset : Set.range u = {x | u (q x) = x} := by
      ext x
      constructor
      · rintro ⟨z, rfl⟩
        exact congrArg u (huq z)
      · exact fun h => ⟨q x, h⟩
    rw [hset]
    exact measurableSet_eq_fun (hu.comp hqm) measurable_id
  have fund (u : (A ⧸ Γ) → A) (hu : Measurable u) (huq : Function.RightInverse u q) :
      IsFundamentalDomain Γ.op (Set.range u) rightHaar := by
    apply IsFundamentalDomain.mk' (measurableRange u hu huq).nullMeasurableSet
    · intro x
      have hmem : x⁻¹ * u (q x) ∈ Γ :=
        QuotientGroup.eq.mp (huq (q x)).symm
      refine ⟨⟨MulOpposite.op (x⁻¹ * u (q x)), hmem⟩, ?_, ?_⟩
      · change x * (x⁻¹ * u (q x)) ∈ Set.range u
        exact ⟨q x, by simp⟩
      · rintro ⟨a, ha⟩ ⟨z, hz⟩
        change u z = x * a.unop at hz
        have hzq : z = q x := by
          rw [← huq z, hz]
          exact QuotientGroup.mk_mul_of_mem x ha
        apply Subtype.ext
        apply MulOpposite.unop_injective
        rw [hzq] at hz
        change a.unop = x⁻¹ * u (q x)
        rw [hz, inv_mul_cancel_left]
  let D := Set.range s
  have hD : IsFundamentalDomain Γ.op D rightHaar := fund s hs hsright
  have hfinite : rightHaar D ≠ ∞ := by
    obtain ⟨K, hKc, hKsub⟩ := hK
    apply ne_of_lt
    calc
      rightHaar D ≤ rightHaar K := measure_mono hKsub
      _ = Measure.haar (K⁻¹) := Measure.inv_apply _ K
      _ < ∞ := hKc.inv.measure_lt_top
  have hpositive : rightHaar D ≠ 0 := by
    intro hzero
    have hu := hD.measure_zero_of_invariant Set.univ (by simp) (by simpa using hzero)
    have hhaar : (Measure.haar : Measure A) Set.univ = 0 := by
      simpa [rightHaar, Measure.inv_apply] using hu
    exact NeZero.ne (Measure.haar : Measure A) (Measure.measure_univ_eq_zero.mp hhaar)
  have translateFund (a : A) : IsFundamentalDomain Γ.op ((a * ·) '' D) rightHaar := by
    let u : (A ⧸ Γ) → A := fun x => a * s (a⁻¹ • x)
    have hu : Measurable u := measurable_const.mul (hs.comp (measurable_const_smul _))
    have huq (x : A ⧸ Γ) : q (u x) = x := by
      change a • q (s (a⁻¹ • x)) = x
      rw [hsq, smul_inv_smul]
    have hr : Set.range u = (a * ·) '' D := by
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨s (a⁻¹ • x), mem_range_self _, rfl⟩
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
        exact ⟨a • x, by simp [u]⟩
    rw [← hr]
    exact fund u hu huq
  have scaling (a : A) : rightHaar.map (a * ·) = Measure.modularCharacterFun a⁻¹ • rightHaar := by
    change ((Measure.haar : Measure A).map Inv.inv).map (a * ·) = _
    rw [Measure.map_map (measurable_const_mul _) measurable_inv]
    have hcomp : (a * ·) ∘ (Inv.inv : A → A) = Inv.inv ∘ (· * a⁻¹) := by
      funext x
      simp
    rw [hcomp, ← Measure.map_map measurable_inv (measurable_mul_const _),
      Measure.map_right_mul_eq_modularCharacterFun_smul, Measure.map_smul] <;> rfl
  -- A translate has the same fundamental-domain mass, so the modular scalar is one.
  have map_eq (a : A) : rightHaar.map (a * ·) = rightHaar := by
    have hmass : rightHaar ((a * ·) ⁻¹' D) = rightHaar D := by
      change rightHaar ((a • ·) ⁻¹' D) = rightHaar D
      rw [Set.preimage_smul]
      exact (translateFund a⁻¹).measure_eq hD
    have hDmeas : MeasurableSet D := measurableRange s hs hsq
    have ha := congrArg (fun (m : Measure A) => m D) (scaling a)
    rw [Measure.map_apply (measurable_const_mul _) hDmeas, hmass] at ha
    change rightHaar D = (Measure.modularCharacterFun a⁻¹ : ℝ≥0∞) * rightHaar D at ha
    have hscl : (Measure.modularCharacterFun a⁻¹ : ℝ≥0∞) = 1 := by
      exact (ENNReal.mul_left_inj hpositive hfinite).mp (by simpa only [one_mul] using ha.symm)
    rw [scaling, ENNReal.coe_eq_one.mp hscl, one_smul]
  letI : rightHaar.IsMulLeftInvariant := ⟨map_eq⟩
  let ρ : Measure (A ⧸ Γ) := (rightHaar D)⁻¹ • (rightHaar.restrict D).map q
  have hρ : IsProbabilityMeasure ρ := ⟨by
    simp [ρ, Measure.map_apply hqm MeasurableSet.univ,
      ENNReal.inv_mul_cancel hpositive hfinite]⟩
  refine ⟨⟨ρ, hρ⟩, ?_⟩
  have hν : SMulInvariantMeasure A (A ⧸ Γ) ((rightHaar.restrict D).map q) := by
    constructor
    intro a E hE
    have hEq : q ⁻¹' ((a • ·) ⁻¹' E) = (a * ·) ⁻¹' (q ⁻¹' E) := rfl
    have hm : MeasurableSet (q ⁻¹' ((a • ·) ⁻¹' E)) :=
      (hE.preimage (measurable_const_smul a)).preimage hqm
    rw [Measure.map_apply hqm (hE.preimage (measurable_const_smul a)), Measure.map_apply hqm hE,
      Measure.restrict_apply hm, Measure.restrict_apply (hE.preimage hqm), hEq]
    have hpre : (a * ·) ⁻¹' (q ⁻¹' E) ∩ D =
        (a * ·) ⁻¹' ((q ⁻¹' E) ∩ (a * ·) '' D) := by
      rw [Set.preimage_inter, (mul_right_injective a).preimage_image]
    rw [hpre, measure_preimage_mul]
    apply (translateFund a).measure_set_eq hD (hE.preimage hqm)
    intro γ
    ext x
    change q (x * γ.val.unop) ∈ E ↔ q x ∈ E
    rw [show q (x * γ.val.unop) = q x from QuotientGroup.mk_mul_of_mem x γ.property]
  letI := hν
  change SMulInvariantMeasure A (A ⧸ Γ) ρ
  dsimp [ρ]
  infer_instance
