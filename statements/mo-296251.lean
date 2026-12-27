import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE

/-!
# Philosophical question on the role of motivic cohomology

Source: https://mathoverflow.net/questions/296251 (Wenzhe, CC BY-SA)
Credit: @PianothShaveck

What can one learn from motivic cohomology without first constructing
an abelian category of mixed motives? And when do just ordinary maps
and extensions in such a category suffice?

As François Brunault points out in the comments, a motive is an object
and motivic cohomology a group. Following Dustin Clausen's answer to
the linked question https://mathoverflow.net/questions/102839,
use cohomological conventions. For a smooth projective variety over a
number field, take its rational cohomological motive, twist by j and
shift by i to obtain X. The group in bidegree (i,j) is Hom(U,X), U the
unit. Equivalently one can map the homological motive into U(j)[i].
These groups make sense in the triangulated theory independently of
the general conjecture on a motivic heart. Realization acts on the
maps themselves. There is no need to rank the two notions.

Here is a precise two-way criterion explaining the role of extensions.
It applies to any t-structure with U in the heart. Write L = τ<0 X
and R = τ≥0 X. The three canonical maps below give
  0 → Hom(U,H⁻¹(X)[1]) → Hom(U,X) → Hom(U,H⁰(X)) → 0
for every X exactly under the indicated amplitude bound on Hom(U,-).
In detail, τ<1 R is the degree-zero object, and τ≥-1 L is the
degree-minus-one object shifted by one. The first arrow in the short
exact sequence uses the inverse of the last bijection in the theorem.
The shifted Hom is Yoneda Ext¹ in the heart. No functorial splitting
or equivalence with the derived category of the heart is required.

For a bounded motivic t-structure the bound follows by successive
truncation if maps from U to heart objects shifted by at least two
vanish. This distinction matters even for special theories: compare
Scholbach, Mixed Artin-Tate motives over number rings, arXiv:1003.1267,
Prop. 4.4 (dimensions one for Tate and two for Artin-Tate).

For the arithmetic application see J. Nekovář, Beilinson's conjectures,
§9.1–9.3, especially (B) of Scholl's formulation. For a mixed motive E
over the integers the predicted order at zero involves the dimension
of Ext¹ from the unit to the twisted dual E∨(1) minus that of Hom
to the same object. The integral condition matters. Realization on
extensions supplies regulators, whose determinants enter special-value
formulas. Thus the conjectures ask for numerical information naturally
attached to these groups. Neither the general motivic t-structure nor
a special-value conjecture is asserted here. Lean proves the categorical
criterion explaining exactly when this two-term description works.
-/

namespace OMA.S_mo_296251

open CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated

universe v u

theorem main : ∀ (C : Type u) [Category.{v} C] [Preadditive C] [HasZeroObject C]
    [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    (t : TStructure C) (U : C) [t.IsLE U 0] [t.IsGE U 0],
    (∀ Y : C, t.IsLE Y (-2) → ∀ f : U ⟶ Y, f = 0) ↔
    ∀ X : C,
      let L := (t.truncLT 0).obj X
      let R := (t.truncGE 0).obj X
      Function.Bijective (fun g : U ⟶ (t.truncLT 1).obj R =>
        g ≫ (t.truncLTι 1).app R) ∧
      Function.Surjective (fun f : U ⟶ X => f ≫ (t.truncGEπ 0).app X) ∧
      (∀ f : U ⟶ X, f ≫ (t.truncGEπ 0).app X = 0 ↔
        ∃! g : U ⟶ L, g ≫ (t.truncLTι 0).app X = f) ∧
      Function.Bijective (fun g : U ⟶ L => g ≫ (t.truncGEπ (-1)).app L) := by
  sorry

end OMA.S_mo_296251
