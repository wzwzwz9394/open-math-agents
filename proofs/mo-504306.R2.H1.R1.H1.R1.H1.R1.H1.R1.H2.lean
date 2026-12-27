import OMAReductions.R_mo_504306_R2_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open Polynomial NumberField Module
open scoped BigOperators Polynomial NumberField Matrix

namespace OMA.P_mo_504306_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2

def twoGeneratorIdeal {K : Type} [Field K] (θ : 𝓞 K) (p : ℕ) (x : ℤ) : Ideal (𝓞 K) :=
  Ideal.span {(p : 𝓞 K), θ - (x : 𝓞 K)}

theorem integral_charpoly {K : Type} [Field K] [NumberField K]
    (f : ℤ[X]) (θ : 𝓞 K) (hf : f.Monic)
    (hmin : minpoly ℚ (θ : K) = f.map (Int.castRingHom ℚ))
    (hdegree : Module.finrank ℚ K = f.natDegree) :
    (Algebra.leftMulMatrix (RingOfIntegers.basis K) θ).charpoly = f := by
  let M := Algebra.leftMulMatrix (RingOfIntegers.basis K) θ
  let N := Algebra.leftMulMatrix (integralBasis K) (θ : K)
  have hMN : M.map (Int.castRingHom ℚ) = N := by
    ext i j
    change (Int.castRingHom ℚ) (M i j) = N i j
    rw [show M i j = _ from Algebra.leftMulMatrix_eq_repr_mul _ _ _ _,
      show N i j = _ from Algebra.leftMulMatrix_eq_repr_mul _ _ _ _,
      integralBasis_apply]
    rw [← map_mul]
    exact (integralBasis_repr_apply K (θ * RingOfIntegers.basis K j) i).symm
  apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  change M.charpoly.map _ = _
  rw [← Matrix.charpoly_map, hMN]
  dsimp only [N]
  rw [Algebra.leftMulMatrix_apply, LinearMap.charpoly_toMatrix]
  let F := (Algebra.lmul ℚ K (θ : K)).charpoly
  have hdvd : f.map (Int.castRingHom ℚ) ∣ F :=
    hmin ▸ minpoly.dvd ℚ (θ : K) (Algebra.aeval_self_charpoly_lmul _)
  symm
  apply Polynomial.eq_of_dvd_of_natDegree_le_of_leadingCoeff hdvd
  · rw [show F.natDegree = Module.finrank ℚ K from LinearMap.charpoly_natDegree _,
      hdegree, hf.natDegree_map]
  · rw [(hf.map _).leadingCoeff, (LinearMap.charpoly_monic _).leadingCoeff]

theorem local_norm {K : Type} [Field K] [NumberField K] (f : ℤ[X]) (θ : 𝓞 K)
    (hf : f.Monic) (hmin : minpoly ℚ (θ : K) = f.map (Int.castRingHom ℚ))
    (hdegree : Module.finrank ℚ K = f.natDegree) (p : ℕ) [Fact p.Prime] (x : ℤ) :
    Ideal.absNorm (twoGeneratorIdeal θ p x) ≤
      p ^ ((f.map (Int.castRingHom (ZMod p))).roots).count (x : ZMod p) := by
  classical
  let J := twoGeneratorIdeal θ p x
  let S := (𝓞 K) ⧸ J
  let q : (𝓞 K) →+* S := Ideal.Quotient.mk J
  have hpJ : (p : 𝓞 K) ∈ J := Ideal.subset_span (Set.mem_insert _ _)
  have hθJ : θ - (x : 𝓞 K) ∈ J := Ideal.subset_span (by simp)
  have hp0 : (p : S) = 0 := by
    rw [← map_natCast q]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hpJ
  have hx0 : q θ = (x : S) := by
    rw [← map_intCast q x, ← sub_eq_zero, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hθJ
  let g : ZMod p →+* S := ZMod.castHom (ringChar.dvd hp0) S
  letI : Algebra (ZMod p) S := g.toAlgebra
  let b := RingOfIntegers.basis K
  let V := Module.Free.ChooseBasisIndex ℤ (𝓞 K) → ZMod p
  let e : Basis (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) (ZMod p) V := Pi.basisFun _ _
  let F : V →ₗ[ZMod p] S := e.constr (ZMod p) (fun i => q (b i))
  let red (u : 𝓞 K) : V := fun i => (b.repr u i : ZMod p)
  have hF (u : 𝓞 K) : F (red u) = q u := by
    change ((e.constr (ZMod p) (fun i => q (b i)) : V →ₗ[ZMod p] S) (red u)) = q u
    rw [Basis.constr_apply_fintype]
    conv_rhs => rw [← b.sum_repr u, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    change g ((b.repr u i : ℤ) : ZMod p) * q (b i) = q ((b.repr u i : ℤ) • b i)
    simp only [map_intCast, zsmul_eq_mul, map_mul]
  have hsurj : Function.Surjective F := by
    intro y
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨red u, hF u⟩
  letI : Module.Finite (ZMod p) S := Module.Finite.of_surjective F hsurj
  let M := Algebra.leftMulMatrix b θ
  let T : Module.End (ZMod p) V := Matrix.toLin' (M.map (Int.castRingHom (ZMod p)))
  have hT (u : 𝓞 K) : T (red u) = red (θ * u) := by
    funext i
    have h := congrFun (Algebra.leftMulMatrix_mulVec_repr b θ u) i
    change (T (red u)) i = ((b.repr (θ * u) i : ℤ) : ZMod p)
    rw [← h]
    change (∑ j, (M i j : ZMod p) * (b.repr u j : ZMod p)) =
      (((∑ j, M i j * b.repr u j) : ℤ) : ZMod p)
    simp only [Int.cast_sum, Int.cast_mul]
  have hred : Function.Surjective red := by
    intro v
    let u := b.equivFun.symm (fun i => ((v i).val : ℤ))
    refine ⟨u, ?_⟩
    funext i
    have hi : b.repr u i = ((v i).val : ℤ) :=
      congrFun (b.equivFun.apply_symm_apply (fun j => ((v j).val : ℤ))) i
    simp [red, hi, ZMod.natCast_val]
  have hcomp : LinearMap.range (T - (x : ZMod p) • 1) ≤ LinearMap.ker F := by
    rintro _ ⟨v, rfl⟩
    obtain ⟨u, rfl⟩ := hred v
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
      map_sub, map_smul, hT, hF]
    change q (θ * u) - g (x : ZMod p) * q u = 0
    rw [map_mul, hx0, map_intCast, sub_self]
  have hdim : Module.finrank (ZMod p) S ≤ Module.finrank (ZMod p) (T.eigenspace (x : ZMod p)) := by
    rw [Module.End.eigenspace_def]
    have h1 := (T - (x : ZMod p) • 1).finrank_range_add_finrank_ker
    have h2 := F.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at h2
    have h3 := Submodule.finrank_mono hcomp
    omega
  have hchar : T.charpoly = f.map (Int.castRingHom (ZMod p)) := by
    rw [show T.charpoly = _ from Matrix.charpoly_toLin' _, Matrix.charpoly_map,
      integral_charpoly f θ hf hmin hdegree]
  have hmul := hdim.trans (T.finrank_eigenspace_le (x : ZMod p))
  rw [hchar, ← Polynomial.count_roots] at hmul
  change Ideal.absNorm J ≤ _
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Module.natCard_eq_pow_finrank (K := ZMod p),
    Nat.card_zmod]
  exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos hmul

end OMA.P_mo_504306_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2

theorem OMA.solution : OMA.R_mo_504306_R2_H1_R1_H1_R1_H1_R1_H1_R1.H2 := OMA.P_mo_504306_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2.local_norm
