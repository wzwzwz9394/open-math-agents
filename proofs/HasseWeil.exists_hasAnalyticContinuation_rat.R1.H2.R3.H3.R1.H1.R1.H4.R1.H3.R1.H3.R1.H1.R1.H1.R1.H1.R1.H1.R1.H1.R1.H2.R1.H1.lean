import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @drdedge

open CongruenceSubgroup ModularGroup
open scoped MatrixGroups nonZeroDivisors

namespace KummerLabels

private def character {G A : Type} [Group G] [AddCommGroup A]
    (x : G → A) (h : ∀ g k, x (g*k) = x g + x k) : G →* Multiplicative A where
  toFun g := Multiplicative.ofAdd (x g)
  map_one' := by
    have e := h 1 1
    rw [one_mul] at e
    have z : x 1 = 0 := add_left_cancel (e.symm.trans (add_zero _).symm)
    exact congrArg Multiplicative.ofAdd z
  map_mul' g k := congrArg Multiplicative.ofAdd (h g k)

/-- A single integer kills the torsion of the abelianisation.
All characters modulo larger primes factor through its free quotient. -/
private theorem labels (G : Type) [Group G] [Group.FG G] :
    ∃ c : ℕ, ∀ (l : ℕ) [Fact l.Prime], c < l →
    ∃ (X : AddSubgroup (G → ZMod l)) (_ : Finite X),
    (∀ x, x ∈ X ↔ ∃ a : G → ℤ, (∀ g h, a (g*h) = a g + a h) ∧
      ∀ g, x g = (a g : ZMod l)) ∧
    (∀ x, x ∈ X ↔ ∀ g h, x (g*h) = x g + x h) := by
  classical
  have onto : Function.Surjective (Abelianization.of : G →* Abelianization G) :=
    QuotientGroup.mk'_surjective (commutator G)
  haveI : Group.FG (Abelianization G) := Group.fg_of_surjective onto
  let M := Additive (Abelianization G)
  haveI : Module.Finite ℤ M := Module.Finite.iff_addGroup_fg.mpr inferInstance
  let N := Submodule.torsion ℤ M
  let V := M ⧸ N
  have tor : Module.IsTorsion ℤ N := @Submodule.torsion_isTorsion ℤ M _ _ _
  obtain ⟨a, ha, ha0⟩ := Submodule.annihilator_top_inter_nonZeroDivisors tor
  have an : a ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp ha0
  refine ⟨a.natAbs, ?_⟩
  intro l hl h
  have unit : (a : ZMod l) ≠ 0 := by
    intro hz
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd a l).mp hz
    exact (not_le.mpr h) <| Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr an))
      (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hd))
  let X : AddSubgroup (G → ZMod l) :=
    { carrier := {x | ∀ g k, x (g*k) = x g + x k}
      zero_mem' := fun _ _ => (zero_add _).symm
      add_mem' := by
        intro x y hx hy g k
        change x (g*k) + y (g*k) = x g + y g + (x k + y k)
        rw [hx g k, hy g k, add_add_add_comm]
      neg_mem' := by
        intro x hx g k
        change -(x (g*k)) = -(x g) + -(x k)
        rw [hx g k, neg_add] }
  obtain ⟨S, hs, fs⟩ := Group.fg_iff.mp (inferInstance : Group.FG G)
  haveI : Finite S := fs.to_subtype
  have fin : Finite X := by
    apply Finite.of_injective (fun x : X => fun g : S => x.val g.val)
    intro x y hxy
    have eq : character x.val x.property = character y.val y.property := by
      apply MonoidHom.eq_of_eqOn_dense hs
      intro g hg
      exact congrArg Multiplicative.ofAdd (congrFun hxy (⟨g,hg⟩ : S))
    exact Subtype.ext (funext fun g => congrArg (fun f : G →* Multiplicative (ZMod l) =>
      (f g).toAdd) eq)
  refine ⟨X, fin, ?_, fun _ => Iff.rfl⟩
  intro x
  constructor
  · intro hx
    let f : M →ₗ[ℤ] ZMod l :=
      (MonoidHom.toAdditiveLeft (Abelianization.lift (character x hx))).toIntLinearMap
    have kill : N ≤ LinearMap.ker f := by
      intro v hv
      have zero : a • (⟨v,hv⟩ : N) = 0 :=
        Submodule.mem_annihilator.mp ha _ Submodule.mem_top
      have eq : a • v = 0 := congrArg Subtype.val zero
      have key := congrArg f eq
      rw [map_smul, map_zero, zsmul_eq_mul] at key
      exact LinearMap.mem_ker.mpr ((mul_eq_zero.mp key).resolve_left unit)
    let ρ : ℤ →ₗ[ℤ] ZMod l := (Int.castRingHom (ZMod l)).toAddMonoidHom.toIntLinearMap
    have surj : Function.Surjective ρ := by
      intro z
      refine ⟨z.val, ?_⟩
      change ((z.val : ℤ) : ZMod l) = z
      simp
    let F : V →ₗ[ℤ] ZMod l := N.liftQ f kill
    obtain ⟨u, hu⟩ := Module.projective_lifting_property ρ F surj
    let p (g : G) : V := N.mkQ (Additive.ofMul (Abelianization.of g))
    refine ⟨fun g => u (p g), ?_, ?_⟩
    · intro g k
      have hmk : p (g*k) = p g + p k :=
        map_add N.mkQ (Additive.ofMul (Abelianization.of g)) (Additive.ofMul (Abelianization.of k))
      exact (congrArg u hmk).trans (map_add u _ _)
    · intro g
      exact (LinearMap.congr_fun hu (p g)).symm
  · rintro ⟨u, hu, he⟩ g k
    rw [he, hu, Int.cast_add, he, he]

end KummerLabels

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro m hm
  haveI : NeZero m := ⟨hm.ne'⟩
  haveI : Group.FG (SL(2, ℤ)) := Group.fg_iff.mpr
    ⟨{S, T}, SpecialLinearGroup.SL2Z_generators, (Set.finite_singleton T).insert S⟩
  exact KummerLabels.labels (Gamma0 m)
