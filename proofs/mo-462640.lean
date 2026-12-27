import OMAStatements.S_mo_462640
import Mathlib.RingTheory.TensorProduct.Basic

open scoped TensorProduct
open RingHom (fst snd)
open Algebra.TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_462640.main := fun A B X _ _ _ f g hf hg => by
  let S := (f.comp (fst A B)).eqLocus (g.comp (snd A B))
  let l : S →+* A := (fst A B).comp S.subtype
  let r : S →+* B := (snd A B).comp S.subtype
  let : Algebra S A := l.toAlgebra
  let : Algebra S B := r.toAlgebra
  let : Module S X := Module.compHom X (f.comp l)
  let p : A ⊗[S] B →ₗ[S] X := TensorProduct.lift (LinearMap.mk₂ S (fun a b => f a * g b)
    (fun _ _ _ => by simp [add_mul]) (fun c a b => by change f (l c * a) * g b = f (l c) * (f a * g b); simp [mul_assoc])
    (fun _ _ _ => by simp [mul_add]) (fun c a b => by
      change f a * g (r c * b) = f (l c) * (f a * g b)
      rw [map_mul, show g (r c) = f (l c) from c.2.symm, ← mul_assoc, ← mul_assoc, ← map_mul, mul_comm a, map_mul]))
  have hi (a : A) : p (includeLeftRingHom a) = f a := by simp [p]
  have hj (b : B) : p (includeRight.toRingHom b) = g b := by simp [p]
  refine ⟨A ⊗[S] B, inferInstance, includeLeftRingHom, includeRight.toRingHom,
    fun _ _ h => hf (by simpa only [hi] using congrArg p h), fun _ _ h => hg (by simpa only [hj] using congrArg p h),
    fun a b => ⟨fun h => by simpa only [hi, hj] using congrArg p h, fun h => ?_⟩⟩
  let c : S := ⟨(a, b), h⟩
  have ha : c • (1 : A) = a := mul_one a
  have hb : c • (1 : B) = b := mul_one b
  change a ⊗ₜ[S] (1 : B) = (1 : A) ⊗ₜ[S] b; rw [← ha, ← hb]; exact TensorProduct.smul_tmul c 1 1
