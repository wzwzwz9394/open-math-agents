import OMAReductions.R_mo_449928_R1_H2_R1
import Mathlib

namespace MO449928H2

open scoped Real
open MeasureTheory

private noncomputable def avgTorus {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] : ∀ k : ℕ, ((Fin k → Circle) → E) → E
  | 0, g => g Fin.elim0
  | k + 1, g =>
      (2 * π)⁻¹ • ∫ θ in (0 : ℝ)..(2 * π),
        avgTorus k (fun r => g (Fin.cons (Circle.exp θ) r))

private lemma continuous_avgTorus {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] :
    ∀ (k : ℕ) (F : X × (Fin k → Circle) → E),
      Continuous F → Continuous (fun x : X => avgTorus k (fun z => F (x, z)))
  | 0, F, hF => hF.comp (continuous_id.prodMk continuous_const)
  | k + 1, F, hF => by
      have hcons : Continuous (fun q : (X × ℝ) × (Fin k → Circle) =>
          (q.1.1, Fin.cons (α := fun _ => Circle) (Circle.exp q.1.2) q.2)) := by
        refine (continuous_fst.comp continuous_fst).prodMk (continuous_pi fun i => ?_)
        refine Fin.cases ?_ ?_ i
        · exact Circle.exp.continuous.comp (continuous_snd.comp continuous_fst)
        · intro j
          exact (continuous_apply j).comp continuous_snd
      have hI : Continuous (fun q : X × ℝ =>
          avgTorus k (fun r => F (q.1, Fin.cons (Circle.exp q.2) r))) :=
        continuous_avgTorus k
          (fun q : (X × ℝ) × (Fin k → Circle) =>
            F (q.1.1, Fin.cons (α := fun _ => Circle) (Circle.exp q.1.2) q.2))
          (hF.comp hcons)
      have hparam : Continuous (fun x : X => ∫ θ in (0 : ℝ)..(2 * π),
          avgTorus k (fun r => F (x, Fin.cons (Circle.exp θ) r))) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun x θ => avgTorus k (fun r => F (x, Fin.cons (Circle.exp θ) r)))
          hI 0 (2 * π)
      exact continuous_const.smul hparam

private lemma continuous_avgTorus_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (k : ℕ) (g : (Fin (k + 1) → Circle) → E) (hg : Continuous g) :
    Continuous (fun θ : ℝ => avgTorus k (fun r => g (Fin.cons (Circle.exp θ) r))) := by
  have hcons : Continuous (fun q : ℝ × (Fin k → Circle) =>
      Fin.cons (α := fun _ => Circle) (Circle.exp q.1) q.2) := by
    refine continuous_pi fun i => ?_
    refine Fin.cases ?_ ?_ i
    · exact Circle.exp.continuous.comp continuous_fst
    · intro j
      exact (continuous_apply j).comp continuous_snd
  exact continuous_avgTorus k (fun q : ℝ × (Fin k → Circle) => g (Fin.cons (Circle.exp q.1) q.2))
    (hg.comp hcons)

private lemma avgTorus_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (L : E →L[ℝ] E) (b : E) :
    ∀ (k : ℕ) (g : (Fin k → Circle) → E), Continuous g →
      avgTorus k (fun z => L (g z) + b) = L (avgTorus k g) + b
  | 0, _, _ => rfl
  | k + 1, g, hg => by
      have hstep : ∀ θ : ℝ,
          avgTorus k (fun r => L (g (Fin.cons (Circle.exp θ) r)) + b) =
          L (avgTorus k (fun r => g (Fin.cons (Circle.exp θ) r))) + b := by
        intro θ
        have hslice_cont : Continuous (fun r : Fin k → Circle =>
            g (Fin.cons (Circle.exp θ) r)) :=
          hg.comp (continuous_pi fun i =>
            Fin.cases continuous_const (fun j => continuous_apply j) i)
        exact avgTorus_affine L b k _ hslice_cont
      have hcont : Continuous (fun θ : ℝ =>
          avgTorus k (fun r => g (Fin.cons (Circle.exp θ) r))) :=
        continuous_avgTorus_slice k g hg
      have hint : IntervalIntegrable
          (fun θ : ℝ => avgTorus k (fun r => g (Fin.cons (Circle.exp θ) r)))
          volume 0 (2 * π) :=
        hcont.intervalIntegrable 0 (2 * π)
      have hintL : IntervalIntegrable
          (fun θ : ℝ => L (avgTorus k (fun r => g (Fin.cons (Circle.exp θ) r))))
          volume 0 (2 * π) :=
        (L.continuous.comp hcont).intervalIntegrable 0 (2 * π)
      have h2pi : (2 * π : ℝ) ≠ 0 := by positivity
      dsimp only [avgTorus]
      simp_rw [hstep]
      rw [intervalIntegral.integral_add hintL intervalIntegrable_const,
        L.intervalIntegral_comp_comm hint,
        intervalIntegral.integral_const, sub_zero, smul_add, smul_smul,
        inv_mul_cancel₀ h2pi, one_smul, map_smul]

private lemma avgTorus_mul_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] :
    ∀ (k : ℕ) (g : (Fin k → Circle) → E), Continuous g →
      ∀ w : Fin k → Circle, avgTorus k (fun z => g (w * z)) = avgTorus k g
  | 0, g, _, w => by
      have h : w * Fin.elim0 = (Fin.elim0 : Fin 0 → Circle) := Subsingleton.elim _ _
      simp only [avgTorus, h]
  | k + 1, g, hg, w => by
      obtain ⟨α, hα⟩ := Circle.exp_surjective (w 0)
      have hcons_mul : ∀ (θ : ℝ) (r : Fin k → Circle),
          w * Fin.cons (Circle.exp θ) r =
          Fin.cons (Circle.exp (θ + α)) (Fin.tail w * r) := by
        intro θ r
        ext i
        refine Fin.cases ?_ ?_ i
        · simp [Circle.exp_add, hα, mul_comm]
        · intro j
          simp [Fin.tail]
      have hstep : ∀ θ : ℝ,
          avgTorus k (fun r => g (w * Fin.cons (Circle.exp θ) r)) =
          avgTorus k (fun r => g (Fin.cons (Circle.exp (θ + α)) r)) := by
        intro θ
        simp_rw [hcons_mul θ]
        have hslice_cont : Continuous (fun r : Fin k → Circle =>
            g (Fin.cons (Circle.exp (θ + α)) r)) :=
          hg.comp (continuous_pi fun i =>
            Fin.cases continuous_const (fun j => continuous_apply j) i)
        exact avgTorus_mul_left k _ hslice_cont (Fin.tail w)
      let H : ℝ → E := fun θ => avgTorus k (fun r => g (Fin.cons (Circle.exp θ) r))
      have hH_per : Function.Periodic H (2 * π) := by
        intro θ
        simp only [H, Circle.periodic_exp θ]
      dsimp only [avgTorus]
      simp_rw [hstep]
      congr 1
      calc (∫ θ in (0 : ℝ)..(2 * π), H (θ + α))
          = ∫ θ in (0 + α)..(2 * π + α), H θ := intervalIntegral.integral_comp_add_right H α
        _ = ∫ θ in α..(α + 2 * π), H θ := by rw [zero_add, add_comm (2 * π) α]
        _ = ∫ θ in (0 : ℝ)..(0 + 2 * π), H θ := hH_per.intervalIntegral_add_eq α 0
        _ = ∫ θ in (0 : ℝ)..(2 * π), H θ := by rw [zero_add]

end MO449928H2

theorem OMA.solution : OMA.R_mo_449928_R1_H2_R1.H2 := by
  intro n T _ htor haff _
  obtain ⟨k, e, hcont⟩ := htor
  let g : (Fin k → Circle) → (Fin n → ℂ) := fun z => (e z : Equiv.Perm (Fin n → ℂ)) 0
  have hg_cont : Continuous g := hcont.comp (continuous_id.prodMk continuous_const)
  let p : Fin n → ℂ := MO449928H2.avgTorus k g
  refine ⟨p, Equiv.refl _, ⟨differentiable_id, differentiable_id⟩, ?_, ?_⟩
  · intro t
    obtain ⟨l, b, hlb⟩ := haff t
    let L : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) :=
      LinearMap.toContinuousLinearMap (l.toLinearMap.restrictScalars ℝ)
    have hL_eq : ∀ x : Fin n → ℂ, (t : Equiv.Perm (Fin n → ℂ)) x = L x + b := fun x => hlb x
    rw [hL_eq p, ← MO449928H2.avgTorus_affine L b k g hg_cont]
    have hfun : (fun z : Fin k → Circle => L (g z) + b) = fun z => g (e.symm t * z) := by
      funext z
      rw [← hL_eq (g z)]
      change (t : Equiv.Perm (Fin n → ℂ)) ((e z : Equiv.Perm (Fin n → ℂ)) 0) =
        (e (e.symm t * z) : Equiv.Perm (Fin n → ℂ)) 0
      rw [map_mul, e.apply_symm_apply]
      rfl
    rw [hfun]
    exact MO449928H2.avgTorus_mul_left k g hg_cont (e.symm t)
  · intro t
    obtain ⟨l, b, hlb⟩ := haff t
    exact ⟨l, b, fun x => hlb x⟩
