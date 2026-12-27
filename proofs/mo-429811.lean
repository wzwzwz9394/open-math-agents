import OMAStatements.S_mo_429811
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Logic.Denumerable
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.Tactic

-- Problem: Automorphisms of algebraic Clifford algebra of a Hilbert space
-- Upstream: formal-conjectures statements/mo-429811.lean:0 (declaration OMA.S_mo_429811.main)
-- Credit: solver
-- Prove EXACTLY this target.

open OMA.S_mo_429811
open scoped TensorProduct RealInnerProductSpace

namespace OMA

lemma pairedBasis (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] (hi : ¬FiniteDimensional ℝ H) :
    Nonempty (HilbertBasis (Bool × ℕ) ℝ H) := by
  classical
  obtain ⟨s, b, _⟩ := exists_hilbertBasis ℝ H
  have : Infinite s := not_finite_iff_infinite.mp (fun hf => hi (by
    let _ := Fintype.ofFinite s
    exact FiniteDimensional.of_finite_basis b.toOrthonormalBasis.toBasis (Set.toFinite s)))
  have hdis : Pairwise (Function.onFun Disjoint (fun i : s => Metric.ball (b i) (1/2))) := by
    intro i j hij
    apply Metric.ball_disjoint_ball
    have h := norm_sub_sq_real (b i) (b j)
    rw [b.orthonormal.2 hij, b.orthonormal.1 i, b.orthonormal.1 j] at h
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (b i - b j)]
  have : Countable s := hdis.countable_of_isOpen_disjoint (fun _ => Metric.isOpen_ball)
    (fun _ => ⟨_, Metric.mem_ball_self (by norm_num)⟩)
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := s) (β := Bool × ℕ)
  refine ⟨HilbertBasis.mk (b.orthonormal.comp e.symm e.symm.injective) ?_⟩
  rw [e.symm.surjective.range_comp, b.dense_span]

lemma pairedRotation {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (b : HilbertBasis (Bool × ℕ) ℝ H) :
    ∃ J : H ≃ₗᵢ[ℝ] H, (∀ x, J (J x) = -x) ∧ (∀ n, J (b (false,n)) = b (true,n)) := by
  classical
  let v : Bool × ℕ → H := fun (ε,n) => if ε then -b (false,n) else b (true,n)
  have hv : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro ⟨i,n⟩ ⟨j,m⟩
    have h := (orthonormal_iff_ite.mp b.orthonormal)
    cases i <;> cases j <;> simp [v, h]
  have hd : ⊤ ≤ (Submodule.span ℝ (Set.range v)).topologicalClosure := by
    rw [← b.dense_span]
    apply Submodule.topologicalClosure_mono
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,n⟩, rfl⟩
    cases i
    · have h := Submodule.subset_span (R := ℝ) (Set.mem_range_self (f := v) (true,n))
      simpa [v] using (Submodule.span ℝ (Set.range v)).neg_mem h
    · exact Submodule.subset_span (Set.mem_range.mpr ⟨(false,n), rfl⟩)
  let d := HilbertBasis.mk hv hd
  let J := b.repr.trans d.repr.symm
  have hj : ∀ i, J (b i) = v i := by
    intro i
    change d.repr.symm (b.repr (b i)) = v i
    rw [b.repr_self, d.repr_symm_single]
    exact congrFun (HilbertBasis.coe_mk hv hd) i
  refine ⟨J, ?_, fun n => hj (false,n)⟩
  have hEq : Set.EqOn (fun x => J (J x)) (fun x => -x) (Set.range b) := by
    rintro _ ⟨⟨i,n⟩,rfl⟩
    cases i <;> simp [hj, v]
  have hspan : Set.EqOn (fun x => J (J x)) (fun x => -x) (Submodule.span ℝ (Set.range b)) :=
    LinearMap.eqOn_span (f := J.toLinearEquiv.toLinearMap.comp J.toLinearEquiv.toLinearMap)
      (g := -(LinearMap.id : H →ₗ[ℝ] H)) hEq
  intro x
  apply hspan.closure (J.continuous.comp J.continuous) continuous_neg
  change x ∈ (Submodule.span ℝ (Set.range b)).topologicalClosure
  rw [b.dense_span]
  trivial

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

noncomputable abbrev clQ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] : QuadraticForm ℝ H :=
  LinearMap.BilinMap.toQuadraticMap (innerₗ H)

noncomputable abbrev clInc : CliffordAlgebra (clQ H) →ₐ[ℝ] ComplexClifford H :=
  Algebra.TensorProduct.includeRight (A := ℂ)

noncomputable abbrev genL : H →ₗ[ℝ] ComplexClifford H :=
  clInc.toLinearMap.comp (CliffordAlgebra.ι (clQ H))

lemma genL_anti (x y : H) : genL x * genL y + genL y * genL x =
    algebraMap ℝ (ComplexClifford H) (2 * ⟪x,y⟫) := by
  change clInc _ * clInc _ + clInc _ * clInc _ = _
  rw [← map_mul clInc, ← map_mul clInc, ← map_add clInc, CliffordAlgebra.ι_mul_ι_add_swap, AlgHom.commutes]
  congr 1
  change ⟪x + y,x + y⟫ - ⟪x,x⟫ - ⟪y,y⟫ = 2 * ⟪x,y⟫
  simp only [inner_add_left, inner_add_right, real_inner_comm y x]
  ring

lemma genL_sq (x : H) : genL x * genL x = algebraMap ℝ (ComplexClifford H) ⟪x,x⟫ := by
  change clInc _ * clInc _ = _
  rw [← map_mul clInc, CliffordAlgebra.ι_sq_scalar, AlgHom.commutes]
  rfl

lemma cl_ext {f g : ComplexClifford H →ₐ[ℂ] ComplexClifford H} (h : ∀ x : H, f (genL x) = g (genL x)) : f = g := by
  apply Algebra.TensorProduct.ext
  · ext
  · apply CliffordAlgebra.hom_ext
    ext x
    exact h x

lemma cl_lift (L : H →ₗ[ℝ] ComplexClifford H)
    (hL : ∀ x, L x * L x = algebraMap ℝ (ComplexClifford H) ⟪x,x⟫) :
    ∃ f : ComplexClifford H →ₐ[ℂ] ComplexClifford H, ∀ x : H, f (genL x) = L x := by
  let g := CliffordAlgebra.lift (clQ H) ⟨L, hL⟩
  let k := Algebra.ofId ℂ (ComplexClifford H)
  have hc (z : ℂ) (a : CliffordAlgebra (clQ H)) : Commute (k z) (g a) :=
    Algebra.commutes z (g a)
  let f : ComplexClifford H →ₐ[ℂ] ComplexClifford H := Algebra.TensorProduct.lift k g hc
  refine ⟨f, fun x => ?_⟩
  have hh := DFunLike.congr_fun (Algebra.TensorProduct.lift_comp_includeRight k g hc)
    (CliffordAlgebra.ι (clQ H) x)
  exact hh.trans (CliffordAlgebra.lift_ι_apply _ _ _)

lemma boost (J : H ≃ₗᵢ[ℝ] H) (hJ : ∀ x, J (J x) = -x) (t : ℂ)
    (ht : (5/4 : ℂ) * (5/4) + t*t = 1) :
    ∃ f : ComplexClifford H →ₐ[ℂ] ComplexClifford H,
      ∀ x : H, f (genL x) = (5/4 : ℂ) • genL x + t • genL (J x) := by
  let L : H →ₗ[ℝ] ComplexClifford H := (5/4 : ℂ) • genL + t • genL.comp J.toLinearEquiv.toLinearMap
  have hL (x : H) : L x = (5/4 : ℂ) • genL x + t • genL (J x) := rfl
  refine cl_lift L (fun x => ?_)
  have hOrth : ⟪x,J x⟫ = 0 := by
    have h := J.inner_map_map x (J x)
    rw [hJ, inner_neg_right, real_inner_comm (J x) x] at h
    rw [real_inner_comm (J x) x]
    linarith
  have ha := genL_anti x (J x)
  rw [hOrth, mul_zero, map_zero] at ha
  rw [hL, add_mul, mul_add, mul_add]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, genL_sq, J.inner_map_map]
  calc
    _ = ((5/4 : ℂ) * (5/4) + t*t) • algebraMap ℝ (ComplexClifford H) ⟪x,x⟫ +
        ((5/4 : ℂ) * t) • (genL x * genL (J x) + genL (J x) * genL x) := by module
    _ = _ := by rw [ha, ht, smul_zero, add_zero, one_smul]

lemma boost_inv (J : H ≃ₗᵢ[ℝ] H) (hJ : ∀ x, J (J x) = -x) (t : ℂ)
    (ht : (5/4 : ℂ) * (5/4) + t*t = 1)
    (f g : ComplexClifford H →ₐ[ℂ] ComplexClifford H)
    (hf : ∀ x : H, f (genL x) = (5/4 : ℂ) • genL x + t • genL (J x))
    (hg : ∀ x : H, g (genL x) = (5/4 : ℂ) • genL x + (-t) • genL (J x)) :
    f.comp g = AlgHom.id ℂ _ := by
  apply cl_ext
  intro x
  simp only [AlgHom.comp_apply, AlgHom.id_apply, hg, map_add, map_smul, hf, hJ, map_neg]
  calc
    _ = ((5/4 : ℂ) * (5/4) + t*t) • genL x := by module
    _ = _ := by rw [ht, one_smul]

lemma boostEquiv (J : H ≃ₗᵢ[ℝ] H) (hJ : ∀ x, J (J x) = -x) :
    ∃ f : ComplexClifford H ≃ₐ[ℂ] ComplexClifford H,
      ∀ x : H, f (genL x) = (5/4 : ℂ) • genL x + ((3/4 : ℂ) * Complex.I) • genL (J x) := by
  let t : ℂ := (3/4) * Complex.I
  have ht : (5/4 : ℂ) * (5/4) + t*t = 1 := by
    dsimp [t]
    calc
      _ = (25/16 : ℂ) + (9/16) * Complex.I^2 := by ring
      _ = _ := by rw [Complex.I_sq]; norm_num
  have hnt : (5/4 : ℂ) * (5/4) + (-t)*(-t) = 1 := by simpa only [neg_mul_neg] using ht
  obtain ⟨f,hf⟩ := boost J hJ t ht
  obtain ⟨g,hg⟩ := boost J hJ (-t) hnt
  refine ⟨AlgEquiv.ofAlgHom f g (boost_inv J hJ t ht f g hf hg) (boost_inv J hJ (-t) hnt g f hg ?_), hf⟩
  simpa only [neg_neg] using hf

lemma pairedProducts [CompleteSpace H] (b : HilbertBasis (Bool × ℕ) ℝ H)
    (J : H ≃ₗᵢ[ℝ] H) (hJ : ∀ x, J (J x) = -x) (hj : ∀ n, J (b (false,n)) = b (true,n))
    (f : ComplexClifford H ≃ₐ[ℂ] ComplexClifford H)
    (hf : ∀ x : H, f (genL x) = (5/4 : ℂ) • genL x + ((3/4 : ℂ) * Complex.I) • genL (J x)) :
    ∀ n : ℕ, ∃ z : ComplexClifford H, z ≠ 0 ∧ f z = (2 : ℂ)^n • z := by
  let a (i : ℕ) := genL (b (false,i))
  let d (i : ℕ) := genL (b (true,i))
  let p (i : ℕ) := a i + Complex.I • d i
  have hfd (i : ℕ) : J (b (true,i)) = -b (false,i) := by rw [← hj i, hJ]
  have hp (i : ℕ) : f (p i) = (2 : ℂ) • p i := by
    simp only [p, a, d, map_add, map_smul, hf, hj, hfd, map_neg]
    have hI : Complex.I * ((3/4 : ℂ) * Complex.I) = -(3/4 : ℂ) := by
      rw [mul_left_comm, ← sq, Complex.I_sq, mul_neg_one]
    calc
      _ = ((5/4 : ℂ) - Complex.I * ((3/4 : ℂ) * Complex.I)) • a i +
          (((3/4 : ℂ) * Complex.I) + Complex.I * (5/4)) • d i := by module
      _ = _ := by rw [hI]; module
  have ha (i j : ℕ) : a i * p j + p j * a i = a i * a j + a j * a i := by
    have h := genL_anti (b (false,i)) (b (true,j))
    have hne : (false,i) ≠ (true,j) := by simp
    rw [b.orthonormal.2 hne, mul_zero, map_zero] at h
    change a i * d j + d j * a i = 0 at h
    simp only [p, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
    calc
      _ = (a i * a j + a j * a i) + Complex.I • (a i * d j + d j * a i) := by module
      _ = _ := by rw [h, smul_zero, add_zero]
  have hoff (i j : ℕ) (hne : i ≠ j) : a i * p j = -(p j * a i) := by
    rw [← add_eq_zero_iff_eq_neg, ha]
    have h := genL_anti (b (false,i)) (b (false,j))
    rw [b.orthonormal.2 (by simpa using hne), mul_zero, map_zero] at h
    exact h
  have hdiag (i : ℕ) : a i * p i + p i * a i = (2 : ComplexClifford H) := by
    rw [ha]
    have h := genL_anti (b (false,i)) (b (false,i))
    rw [real_inner_self_eq_norm_sq, b.orthonormal.1, one_pow, mul_one, map_ofNat] at h
    exact h
  let z : ℕ → ComplexClifford H := Nat.rec 1 (fun i u => p i * u)
  have hz (n : ℕ) : z (n+1) = p n * z n := rfl
  have hc (n i : ℕ) (hni : n ≤ i) : ∃ y, a i * z n = z n * y := by
    induction n with
    | zero => exact ⟨a i, by simp [z]⟩
    | succ n ih =>
      obtain ⟨y,hy⟩ := ih (by omega)
      refine ⟨-y, ?_⟩
      rw [hz, ← mul_assoc, hoff i n (by omega)]
      calc
        _ = -((p n * a i) * z n) := neg_mul (p n * a i) (z n)
        _ = -(p n * (z n * y)) := by rw [mul_assoc, hy]
        _ = _ := by rw [← mul_assoc]; exact (mul_neg (p n * z n) y).symm
  intro n
  refine ⟨z n, ?_⟩
  induction n with
  | zero => exact ⟨one_ne_zero, by simp [z]⟩
  | succ n ih =>
    rw [hz]
    refine ⟨?_, ?_⟩
    · intro h0
      obtain ⟨y,hy⟩ := hc n n le_rfl
      have h0' : p n * (a n * z n) = 0 := by rw [hy, ← mul_assoc, h0, zero_mul]
      have hh := congrArg (fun w => w * z n) (hdiag n)
      simp only [add_mul, mul_assoc, h0, h0', mul_zero, add_zero] at hh
      have ht : (2 : ℂ) • z n = 0 := calc
        _ = (algebraMap ℂ (ComplexClifford H) 2) * z n := Algebra.smul_def (2 : ℂ) (z n)
        _ = 0 := by rw [map_ofNat]; exact hh.symm
      exact ih.1 ((smul_eq_zero.mp ht).resolve_left (by norm_num))
    · rw [map_mul, hp, ih.2, smul_mul_assoc, mul_smul_comm, smul_smul, pow_succ']

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_429811.main := by
  intro H _ _ _ _ hi K _ _ _ ρ hρ _
  obtain ⟨b⟩ := OMA.pairedBasis H hi
  obtain ⟨J, hJ, hj⟩ := OMA.pairedRotation b
  obtain ⟨α, hα⟩ := OMA.boostEquiv J hJ
  refine ⟨α, fun C => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt C
  have hbound (m : ℕ) : (m : ℝ) + 1 ≤ (2 : ℝ)^m := by
    induction m with
    | zero => norm_num
    | succ m hm =>
      rw [Nat.cast_succ, pow_succ]
      linarith [show (0 : ℝ) ≤ (m : ℝ) from Nat.cast_nonneg m]
  have hn' : (n : ℝ) < (2 : ℝ)^n := by linarith [hbound n]
  obtain ⟨z, hz, he⟩ := OMA.pairedProducts b J hJ hj α hα n
  refine ⟨z, ?_⟩
  have hpos : 0 < ‖ρ z‖ := norm_pos_iff.mpr (fun h => hz (hρ (h.trans ρ.map_zero.symm)))
  rw [he, map_smul, norm_smul, norm_pow]
  have hnorm : ‖(2 : ℂ)‖ = (2 : ℝ) := by norm_num
  rw [hnorm]
  exact mul_lt_mul_of_pos_right (hn.trans hn') hpos