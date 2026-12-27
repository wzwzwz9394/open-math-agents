import OMAReductions.R_hartree_fock_binds_a_negative_atomic_ion_R1_H3_R1
import Mathlib

-- By @yizhizhangxiu with Codex. Based on the supplied neutral-fluorine
-- calculation, sections 2 through 4, at c = 1.06 and mu = 0.135.
-- Split off a direction in a fixed rank-ten reference space annihilated
-- by all nine occupied orbitals. Its first two spatial populations are
-- a,b, its p population is p, and the real s coherence is d.
-- The first step asks for the hole-dependent estimate, the second for
-- positivity of an explicit quartic on the unit sphere in complex dimension ten.
-- Coefficients are scaled by 16 times 10^13. Allow 200 units for template
-- error and 10^(-6) Hartree for integral storage. The first step remains
-- an analytic and computational problem, not an assumption on spin sectors.

namespace OMA.R_hartree_fock_binds_a_negative_atomic_ion_R1_H3_R1_H1_R1
open OMA.S_hartree_fock_binds_a_negative_atomic_ion

def H1 : Prop :=
  let modes : Set (E3 → ℂ) := {f | ∃ (a : ℕ) (p : E3 → ℝ),
    ((a ∈ ([1366,2056,5656,8540,14439,210,570] : List ℕ) ∧ p = fun _ => 1) ∨
     (a ∈ ([855,1520,2731,4687,10484,120,400] : List ℕ) ∧
       ∃ i : Fin 3, p = fun x => x i) ∨
     (a ∈ ([330,1180,3600] : List ℕ) ∧
       ∃ i j : Fin 3, i ≠ j ∧
         (p = (fun x => x i * x j) ∨ p = fun x => (x i)^2 - (x j)^2)) ∨
     (a ∈ ([450,2300] : List ℕ) ∧
       (p = (fun x => x 0 * x 1 * x 2) ∨
        ∃ i j : Fin 3, i ≠ j ∧ p = fun x => x i * ((x i)^2 - 3*(x j)^2)))) ∧
    f = fun x => ((p x * Real.exp (-((a : ℝ)/1000)*‖x‖) : ℝ) : ℂ)}
  ∀ (ψ : Fin 9 → E3 → Fin 2 → ℂ) (h : Fin 9 → Fin 2 → Fin 3 → E3 → ℂ),
  IsAdmissible ψ h → (∀ i σ, (fun x => ψ i x σ) ∈ Submodule.span ℂ modes) →
  let e (a : ℝ) (x : E3) := Real.exp (-a*‖x‖/1000)
  let unit (g : E3 → ℝ) (x : E3) := g x / Real.sqrt (∫ y, (g y)^2)
  let s := unit fun x => 984*e 2056 x+142080*e 5656 x+4537339*e 8540 x+491254*e 14439 x
  let t (x : E3) := -77284*e 1366 x-536477*e 2056 x+1451930*e 5656 x+241076*e 8540 x+149342*e 14439 x
  let u := unit fun x => t x-s x*(∫ y, s y*t y)
  let v (i : Fin 3) := unit fun x => x i*(-249*e 855 x+133585*e 1520 x+612227*e 2731 x+904416*e 4687 x+246929*e 10484 x)
  let f := ![s,u,v 0,v 1,v 2]
  ∀ q : Fin 2 × Fin 5 → ℂ, ∑ i, Complex.normSq (q i) = 1 →
  (∀ j, ∑ i : Fin 2 × Fin 5, (∫ x, starRingEnd ℂ (ψ j x i.1) * (f i.2 x : ℂ)) * q i = 0) →
  let a := ∑ i, Complex.normSq (q (i,0))
  let b := ∑ i, Complex.normSq (q (i,1))
  let p := 1-a-b
  let d := ∑ i, (starRingEnd ℂ (q (i,0))*q (i,1)).re
  3889642828539612*a^2+46283300273064*b^2+4057749426871216*a*b
    -30889925371872*a*d+39213712672704*b*d+4159963027992*p^2
    +2*p*(2013286304090392*a+28614282053336*d+5599270502264*b) ≤ 160000000000000*(hfEnergy 9 ψ h+99.459201)+200

def H2 : Prop :=
  ∀ q : Fin 2 × Fin 5 → ℂ, ∑ i, Complex.normSq (q i) = 1 →
  let a := ∑ i, Complex.normSq (q (i,0))
  let b := ∑ i, Complex.normSq (q (i,1))
  let p := 1-a-b
  let d := ∑ i, (starRingEnd ℂ (q (i,0))*q (i,1)).re
  4134560000200 ≤ 3889642828539612*a^2+46283300273064*b^2+4057749426871216*a*b
    -30889925371872*a*d+39213712672704*b*d+4159963027992*p^2
    +2*p*(2013286304090392*a+28614282053336*d+5599270502264*b)

lemma unit_null (F : (Fin 2 × Fin 5 → ℂ) →ₗ[ℂ] (Fin 9 → ℂ)) :
    ∃ q : (Fin 2 × Fin 5 → ℂ), F q = 0 ∧ ∑ i, Complex.normSq (q i) = 1 := by
  have h : LinearMap.ker F ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    simp)
  obtain ⟨x,hx,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  let u := ∑ i, Complex.normSq (x i)
  have pos : 0 < u := by
    apply lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
    intro z
    apply ne
    have t := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
      (fun i _ => Complex.normSq_nonneg (x i))).mp z.symm
    funext i
    exact Complex.normSq_eq_zero.mp (t i (Finset.mem_univ _))
  let c : ℂ := ((Real.sqrt u)⁻¹ : ℝ)
  refine ⟨c • x, by rw [map_smul,LinearMap.mem_ker.mp hx,smul_zero],?_⟩
  have e : Complex.normSq c = u⁻¹ := by
    rw [show c = ((Real.sqrt u)⁻¹ : ℝ) by rfl,Complex.normSq_ofReal,
        ← mul_inv,Real.mul_self_sqrt pos.le]
  simp only [Pi.smul_apply,smul_eq_mul,map_mul,e,← Finset.mul_sum]
  exact inv_mul_cancel₀ pos.ne'


lemma direction (W : Fin 9 → Fin 2 × Fin 5 → ℂ) :
    ∃ q : Fin 2 × Fin 5 → ℂ, (∑ i, Complex.normSq (q i)) = 1 ∧
      ∀ j, ∑ i, W j i * q i = 0 := by
  let F : (Fin 2 × Fin 5 → ℂ) →ₗ[ℂ] (Fin 9 → ℂ) :=
    { toFun := fun q j => ∑ i, W j i * q i
      map_add' := by
        intro x y
        funext j
        simp [mul_add,Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        funext j
        simp [Finset.mul_sum,mul_left_comm] }
  obtain ⟨q,z,n⟩ := unit_null F
  exact ⟨q,n,fun j => congrFun z j⟩

theorem main : H1 → H2 → OMA.R_hartree_fock_binds_a_negative_atomic_ion_R1_H3_R1.H1 := by
  intro estimate positivity ψ h adm mem
  have estimateAt := estimate ψ h adm mem
  let e (a : ℝ) (x : E3) := Real.exp (-a*‖x‖/1000)
  let unit (g : E3 → ℝ) (x : E3) := g x / Real.sqrt (∫ y, (g y)^2)
  let s := unit fun x => 984*e 2056 x+142080*e 5656 x+4537339*e 8540 x+491254*e 14439 x
  let t (x : E3) := -77284*e 1366 x-536477*e 2056 x+1451930*e 5656 x+241076*e 8540 x+149342*e 14439 x
  let u := unit fun x => t x-s x*(∫ y, s y*t y)
  let v (i : Fin 3) := unit fun x => x i*(-249*e 855 x+133585*e 1520 x+612227*e 2731 x+904416*e 4687 x+246929*e 10484 x)
  let f := ![s,u,v 0,v 1,v 2]
  
  obtain ⟨q,n,z⟩ := direction (fun j i => ∫ x, starRingEnd ℂ (ψ j x i.1) * (f i.2 x : ℂ))
  have upper := estimateAt q n z
  have lower := positivity q n
  have bound := le_trans lower upper
  linarith only [bound]

end OMA.R_hartree_fock_binds_a_negative_atomic_ion_R1_H3_R1_H1_R1
