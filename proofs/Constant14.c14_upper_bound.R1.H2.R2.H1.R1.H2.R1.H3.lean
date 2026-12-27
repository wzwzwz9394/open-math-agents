import OMAReductions.R_Constant14_c14_upper_bound_R1_H2_R2_H1_R1_H2_R1
import Mathlib

/-!
# From a definable K calculus to a structure with classes

Build the Henkin extension inside the ambient model. Verify substitution and
the class operations on its own codes, including the nonstandard ones.
-/

section
/- Glazer's calculus over arbitrary codes. The row statements follow @bigdegenenergy's
reduction in Inter. The condensed detachments below translate Glazer's rocqlogic/CD230.v. -/
namespace KLogic
open OMA.R_Constant14_c14_upper_bound_R1_H2_R2_H1_R1_H2_R1
variable {W : Type}
abbrev im (g : Fin 4 → W → W → W) := g 0
abbrev el (g : Fin 4 → W → W → W) := g 1
abbrev al (g : Fin 4 → W → W → W) := g 2
abbrev eq (g : Fin 4 → W → W → W) := g 3
variable (g : Fin 4 → W → W → W) (o : W) (D : W → Prop)
abbrev f := el g o o
abbrev n (x : W) := im g x (f g o)
abbrev an (x y : W) := n g o (im g x (n g o y))
abbrev ex (v x : W) := n g o (al g v (n g o x))
abbrev dis (x y : W) := im g (n g o x) y
structure KHilbert : Prop where
  truth : D o
  consistent : ¬ D (f g o)
  mp : ∀ {a b}, D (im g a b) → D a → D b
  gen : ∀ i {a}, D a → D (al g i a)
  row1 : ∀ a b, D (n g o (al g a (n g o (eq g a b))))
  row2 : ∀ a b c, D (im g (al g a (im g b c)) (im g (al g a b) (al g a c)))
  row3 : ∀ a b c, D (im g (eq g a b) (im g (el g c a) (el g c b)))
  row4 : ∀ a b c, D (im g (al g a (al g b c)) (al g b (al g a c)))
  row5 : ∀ a b c, D (im g (eq g c a) (im g (el g c b) (el g a b)))
  row6 : ∀ a c, D (im g (n g o (al g a (n g o (al g a c)))) c)
  row7 : ∀ a b c, D (im g (eq g c a) (im g (eq g c b) (eq g a b)))
  row8 : ∀ a b c u, D (im g (im g (im g c u) a) (im g (im g a c) (im g b c)))
  row9 : ∀ a b c, c ≠ a → c ≠ b → D (an g o (ex g o c (an g o (im g c (el g b c)) (al g b (im g (el g b c) (ex g o a (an g o c (al g a (im g (al g c (im g (el g c a) (el g c b)))
          (al g b (im g c (ex g o b (an g o c (el g b c)))))))))))))
          (an g o (im g (el g a b) (al g c (el g a b))) (im g (eq g a b) (al g c (eq g a b)))))

variable {g o D}
lemma extract {lt : W → W → Prop} (h : exCal.choose lt g D) :
    ∃ o, KHilbert g o D := by
  obtain ⟨o,_,_,_,ho,hf,hm,hg,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := (exCal.choose_spec lt g D).mp h
  exact ⟨o,ho,hf,fun {a b} => hm a b,fun i {a} => hg i a,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩

namespace KHilbert

lemma cd_0 (L : KHilbert g o D) (v0 v1 v2 v3 : W) : D (im g (im g (im g v0 v1) v2) (im g (im g v2 v0) (im g v3 v0))) :=
  L.row8 v2 v3 v0 v1
lemma cd_1 (L : KHilbert g o D) (v0 v1 v2 v3 v4 : W) : D (im g (im g (im g (im g v0 v1) (im g v2 v1)) (im g v1 v3)) (im g v4 (im g v1 v3))) :=
  L.mp (L.cd_0 (im g v1 v3) v0 (im g (im g v0 v1) (im g v2 v1)) v4) (L.cd_0 v1 v3 v0 v2)
lemma cd_2 (L : KHilbert g o D) (v0 v1 v2 : W) : D (im g v0 (im g (im g v1 v2) (im g v2 (im g v1 v2)))) :=
  L.mp (L.cd_1 (im g o v2) (im g v1 v2) v2 (im g v2 (im g v1 v2)) v0) (L.cd_1 o v2 v1 (im g v1 v2) (im g v1 v2))
lemma cd_3 (L : KHilbert g o D) (v0 v1 : W) : D (im g (im g v0 v1) (im g v1 (im g v0 v1))) :=
  L.mp (L.cd_2 (im g (im g (im g o o) o) (im g (im g o o) (im g o o))) v0 v1) (L.cd_0 o o o o)
lemma cd_4 (L : KHilbert g o D) (v0 v1 v2 : W) : D (im g (im g (im g v0 (im g v1 v0)) v1) (im g v2 v1)) :=
  L.mp (L.cd_0 v1 v0 (im g v0 (im g v1 v0)) v2) (L.cd_3 v1 v0)
lemma cd_5 (L : KHilbert g o D) (v0 v1 v2 v3 : W) : D (im g (im g (im g v0 v1) (im g v2 (im g v1 v2))) (im g v3 (im g v2 (im g v1 v2)))) :=
  L.mp (L.cd_0 (im g v2 (im g v1 v2)) v1 (im g v0 v1) v3) (L.cd_4 v2 v1 v0)
lemma cd_6 (L : KHilbert g o D) (v0 v1 : W) : D (im g v0 (im g v1 (im g v1 v1))) :=
  L.mp (L.cd_5 v1 v1 v1 v0) (L.cd_3 v1 v1)
lemma cd_7 (L : KHilbert g o D) (v0 v1 v2 : W) : D (im g (im g (im g v0 (im g v0 v0)) v1) (im g v2 v1)) :=
  L.mp (L.cd_0 v1 o (im g v0 (im g v0 v0)) v2) (L.cd_6 (im g v1 o) v0)
lemma cd_8 (L : KHilbert g o D) (v0 v1 v2 : W) : D (im g v0 (im g (im g v1 v1) (im g v2 (im g v1 v1)))) :=
  L.mp (L.cd_1 v1 (im g v1 v1) v2 (im g v2 (im g v1 v1)) v0) (L.cd_7 v1 (im g v2 (im g v1 v1)) (im g v1 v1))
lemma cd_9 (L : KHilbert g o D) (v0 v1 : W) : D (im g (im g v0 v0) (im g v1 (im g v0 v0))) :=
  L.mp (L.cd_8 (im g (im g (im g o o) o) (im g (im g o o) (im g o o))) v0 v1) (L.cd_0 o o o o)
lemma cd_10 (L : KHilbert g o D) (v0 v1 v2 : W) : D (im g (im g (im g v0 (im g v1 v1)) v1) (im g v2 v1)) :=
  L.mp (L.cd_0 v1 v1 (im g v0 (im g v1 v1)) v2) (L.cd_9 v1 v0)
lemma cd_11 (L : KHilbert g o D) (v0 v1 v2 v3 : W) : D (im g (im g (im g v0 v1) (im g v2 (im g v1 v1))) (im g v3 (im g v2 (im g v1 v1)))) :=
  L.mp (L.cd_0 (im g v2 (im g v1 v1)) v1 (im g v0 v1) v3) (L.cd_10 v2 v1 v0)
lemma cd_12 (L : KHilbert g o D) (v0 v1 v2 : W) : D (im g v0 (im g v1 (im g v2 v2))) :=
  L.mp (L.cd_11 v2 v2 v1 v0) (L.cd_9 v2 v1)
lemma cd_13 (L : KHilbert g o D) (v0 v1 : W) : D (im g v0 (im g v1 v1)) :=
  L.mp (L.cd_12 (im g (im g (im g o o) o) (im g (im g o o) (im g o o))) v0 v1) (L.cd_0 o o o o)
lemma cd_14 (L : KHilbert g o D) (v0 v1 v2 : W) : D (im g (im g (im g v0 v0) v1) (im g v2 v1)) :=
  L.mp (L.cd_0 v1 o (im g v0 v0) v2) (L.cd_13 (im g v1 o) v0)
lemma cd_15 (L : KHilbert g o D) (v0 v1 v2 : W) : D (im g v0 (im g v1 (im g v2 v1))) :=
  L.mp (L.cd_1 v1 v1 v2 (im g v2 v1) v0) (L.cd_14 v1 (im g v2 v1) v1)
lemma cd_16 (L : KHilbert g o D) (v0 v1 : W) : D (im g v0 (im g v1 v0)) :=
  L.mp (L.cd_15 (im g (im g (im g o o) o) (im g (im g o o) (im g o o))) v0 v1) (L.cd_0 o o o o)
lemma cd_17 (L : KHilbert g o D) (v0 : W) : D (im g v0 v0) :=
  L.mp (L.cd_13 (im g (im g (im g o o) o) (im g (im g o o) (im g o o))) v0) (L.cd_0 o o o o)
lemma cd_18 (L : KHilbert g o D) (v0 v1 v2 : W) : D (im g (im g (im g v0 v1) v0) (im g v2 v0)) :=
  L.mp (L.cd_0 v0 v1 (im g v0 v1) v2) (L.cd_17 (im g v0 v1))
lemma cd_19 (L : KHilbert g o D) (v0 v1 v2 v3 : W) : D (im g (im g (im g v0 v1) (im g v1 v2)) (im g v3 (im g v1 v2))) :=
  L.mp (L.cd_0 (im g v1 v2) v1 (im g v0 v1) v3) (L.cd_18 v1 v2 v0)
lemma cd_20 (L : KHilbert g o D) (v0 v1 v2 v3 v4 : W) : D (im g (im g (im g v0 (im g v1 v2)) (im g v3 v1)) (im g v4 (im g v3 v1))) :=
  L.mp (L.cd_0 (im g v3 v1) (im g v1 v2) (im g v0 (im g v1 v2)) v4) (L.cd_19 v3 v1 v2 v0)
lemma cd_21 (L : KHilbert g o D) (v0 v1 v2 v3 : W) : D (im g v0 (im g (im g (im g (im g v1 v2) v3) v2) (im g v1 v2))) :=
  L.mp (L.cd_20 (im g v2 o) (im g v1 v2) v3 (im g (im g (im g v1 v2) v3) v2) v0) (L.cd_0 v2 o (im g (im g v1 v2) v3) v1)
lemma cd_22 (L : KHilbert g o D) (v0 v1 v2 : W) : D (im g (im g (im g (im g v0 v1) v2) v1) (im g v0 v1)) :=
  L.mp (L.cd_21 (im g (im g (im g o o) o) (im g (im g o o) (im g o o))) v0 v1 v2) (L.cd_0 o o o o)
lemma cd_23 (L : KHilbert g o D) (v0 v1 v2 v3 : W) : D (im g (im g (im g v0 v1) (im g (im g v0 v1) v2)) (im g v3 (im g (im g v0 v1) v2))) :=
  L.mp (L.cd_0 (im g (im g v0 v1) v2) v1 (im g v0 v1) v3) (L.cd_22 v0 v1 v2)
lemma cd_24 (L : KHilbert g o D) (v0 v1 v2 : W) : D (im g v0 (im g (im g (im g v1 v2) v1) v1)) :=
  L.mp (L.cd_23 (im g v1 v2) v1 v1 v0) (L.cd_18 v1 v2 (im g (im g v1 v2) v1))
lemma cd_25 (L : KHilbert g o D) (v0 v1 : W) : D (im g (im g (im g v0 v1) v0) v0) :=
  L.mp (L.cd_24 (im g (im g (im g o o) o) (im g (im g o o) (im g o o))) v0 v1) (L.cd_0 o o o o)
lemma cd_26 (L : KHilbert g o D) (v0 v1 v2 : W) : D (im g (im g v0 (im g v0 v1)) (im g v2 (im g v0 v1))) :=
  L.mp (L.cd_0 (im g v0 v1) v0 v0 v2) (L.cd_25 v0 v1)
lemma cd_27 (L : KHilbert g o D) (v0 v1 v2 : W) : D (im g v0 (im g (im g v1 (im g v1 v2)) (im g v1 v2))) :=
  L.mp (L.cd_23 v1 (im g v1 v2) (im g v1 v2) v0) (L.cd_26 v1 v2 (im g v1 (im g v1 v2)))
lemma cd_28 (L : KHilbert g o D) (v0 v1 : W) : D (im g (im g v0 (im g v0 v1)) (im g v0 v1)) :=
  L.mp (L.cd_27 (im g (im g (im g o o) o) (im g (im g o o) (im g o o))) v0 v1) (L.cd_0 o o o o)
lemma cd_29 (L : KHilbert g o D) (v0 v1 v2 : W) : D (im g (im g (im g v0 v1) (im g v1 v2)) (im g v1 v2)) :=
  L.mp (L.cd_28 (im g (im g v0 v1) (im g v1 v2)) (im g v1 v2)) (L.cd_19 v0 v1 v2 (im g (im g v0 v1) (im g v1 v2)))
lemma cd_30 (L : KHilbert g o D) (v0 v1 v2 v3 : W) : D (im g (im g (im g v0 v1) (im g v2 v0)) (im g v3 (im g v2 v0))) :=
  L.mp (L.cd_0 (im g v2 v0) (im g v0 v1) (im g v0 v1) v3) (L.cd_29 v2 v0 v1)
lemma cd_31 (L : KHilbert g o D) (v0 v1 v2 : W) : D (im g v0 (im g v1 (im g v2 v0))) :=
  L.mp (L.cd_22 v0 (im g v1 (im g v2 v0)) (im g v2 v0)) (L.cd_30 v0 (im g v1 (im g v2 v0)) v2 v1)
lemma cd_32 (L : KHilbert g o D) (v0 v1 v2 v3 v4 : W) : D (im g (im g (im g v0 (im g v1 (im g v2 v3))) v2) (im g v4 v2)) :=
  L.mp (L.cd_0 v2 v3 (im g v0 (im g v1 (im g v2 v3))) v4) (L.cd_31 (im g v2 v3) v0 v1)
lemma cd_33 (L : KHilbert g o D) (v0 v1 v2 v3 : W) : D (im g (im g (im g v0 (im g v1 (im g v2 v3))) v2) v2) :=
  L.mp (L.cd_28 (im g (im g v0 (im g v1 (im g v2 v3))) v2) v2) (L.cd_32 v0 v1 v2 v3 (im g (im g v0 (im g v1 (im g v2 v3))) v2))
lemma cd_34 (L : KHilbert g o D) (v0 v1 v2 v3 v4 : W) : D (im g (im g v0 (im g v1 (im g v2 (im g v0 v3)))) (im g v4 (im g v1 (im g v2 (im g v0 v3))))) :=
  L.mp (L.cd_0 (im g v1 (im g v2 (im g v0 v3))) v0 v0 v4) (L.cd_33 v1 v2 v0 v3)
lemma cd_35 (L : KHilbert g o D) (v0 v1 v2 v3 : W) : D (im g (im g v0 (im g v1 (im g v2 (im g v0 v3)))) (im g v1 (im g v2 (im g v0 v3)))) :=
  L.mp (L.cd_28 (im g v0 (im g v1 (im g v2 (im g v0 v3)))) (im g v1 (im g v2 (im g v0 v3)))) (L.cd_34 v0 v1 v2 v3 (im g v0 (im g v1 (im g v2 (im g v0 v3)))))
lemma cd_36 (L : KHilbert g o D) (v0 v1 v2 v3 : W) : D (im g (im g (im g (im g v0 v1) (im g v1 (im g v0 v1))) v2) (im g v3 v2)) :=
  L.mp (L.cd_0 v2 o (im g (im g v0 v1) (im g v1 (im g v0 v1))) v3) (L.cd_2 (im g v2 o) v0 v1)
lemma cd_37 (L : KHilbert g o D) (v0 v1 v2 v3 : W) : D (im g v0 (im g (im g (im g v1 (im g v2 v1)) v2) (im g v3 v2))) :=
  L.mp (L.cd_36 v2 v1 (im g (im g (im g v1 (im g v2 v1)) v2) (im g v3 v2)) v0) (L.cd_0 v2 v1 (im g v1 (im g v2 v1)) v3)
lemma cd_38 (L : KHilbert g o D) (v0 v1 v2 v3 v4 : W) : D (im g (im g (im g (im g (im g v0 (im g v1 v0)) v1) (im g v2 v1)) v3) (im g v4 v3)) :=
  L.mp (L.cd_0 v3 o (im g (im g (im g v0 (im g v1 v0)) v1) (im g v2 v1)) v4) (L.cd_37 (im g v3 o) v0 v1 v2)
lemma cd_39 (L : KHilbert g o D) (v0 v1 v2 v3 : W) : D (im g v0 (im g (im g v1 v2) (im g v3 (im g v1 v2)))) :=
  L.mp (L.cd_1 (im g (im g o (im g v2 o)) v2) (im g v1 v2) v3 (im g v3 (im g v1 v2)) v0) (L.cd_38 o v2 v1 (im g v3 (im g v1 v2)) (im g v1 v2))
lemma cd_40 (L : KHilbert g o D) (v0 v1 v2 : W) : D (im g (im g v0 v1) (im g v2 (im g v0 v1))) :=
  L.mp (L.cd_39 (im g (im g (im g o o) o) (im g (im g o o) (im g o o))) v0 v1 v2) (L.cd_0 o o o o)
lemma cd_41 (L : KHilbert g o D) (v0 v1 v2 v3 : W) : D (im g (im g (im g v0 (im g v1 v2)) v1) (im g v3 v1)) :=
  L.mp (L.cd_0 v1 v2 (im g v0 (im g v1 v2)) v3) (L.cd_40 v1 v2 v0)
lemma cd_42 (L : KHilbert g o D) (v0 v1 v2 v3 : W) : D (im g v0 (im g (im g (im g v1 (im g v2 v3)) v2) v2)) :=
  L.mp (L.cd_23 (im g v1 (im g v2 v3)) v2 v2 v0) (L.cd_41 v1 v2 v3 (im g (im g v1 (im g v2 v3)) v2))
lemma cd_43 (L : KHilbert g o D) (v0 v1 v2 : W) : D (im g (im g (im g v0 (im g v1 v2)) v1) v1) :=
  L.mp (L.cd_42 (im g (im g (im g o o) o) (im g (im g o o) (im g o o))) v0 v1 v2) (L.cd_0 o o o o)
lemma cd_44 (L : KHilbert g o D) (v0 v1 v2 v3 : W) : D (im g (im g v0 (im g v1 (im g v0 v2))) (im g v3 (im g v1 (im g v0 v2)))) :=
  L.mp (L.cd_0 (im g v1 (im g v0 v2)) v0 v0 v3) (L.cd_43 v1 v0 v2)
lemma cd_45 (L : KHilbert g o D) (v0 v1 v2 : W) : D (im g (im g v0 (im g v1 (im g v0 v2))) (im g v1 (im g v0 v2))) :=
  L.mp (L.cd_28 (im g v0 (im g v1 (im g v0 v2))) (im g v1 (im g v0 v2))) (L.cd_44 v0 v1 v2 (im g v0 (im g v1 (im g v0 v2))))
lemma cd_46 (L : KHilbert g o D) (v0 v1 v2 v3 : W) : D (im g v0 (im g (im g v1 v2) (im g (im g (im g v2 v3) v1) v2))) :=
  L.mp (L.cd_44 (im g (im g v2 v3) v1) (im g v1 v2) v2 v0) (L.cd_0 v2 v3 v1 (im g (im g v2 v3) v1))
lemma cd_47 (L : KHilbert g o D) (v0 v1 v2 : W) : D (im g (im g v0 v1) (im g (im g (im g v1 v2) v0) v1)) :=
  L.mp (L.cd_46 (im g (im g (im g o o) o) (im g (im g o o) (im g o o))) v0 v1 v2) (L.cd_0 o o o o)
lemma cd_48 (L : KHilbert g o D) (v0 v1 v2 v3 v4 v5 : W) : D (im g (im g (im g v0 (im g v1 v2)) (im g v3 (im g v2 v4))) (im g v5 (im g v3 (im g v2 v4)))) :=
  L.mp (L.cd_0 (im g v3 (im g v2 v4)) (im g v1 v2) (im g v0 (im g v1 v2)) v5) (L.cd_20 v3 v2 v4 v1 v0)
lemma cd_49 (L : KHilbert g o D) (v0 v1 v2 v3 : W) : D (im g v0 (im g (im g (im g v1 v2) v3) (im g v2 v3))) :=
  L.mp (L.cd_48 (im g v3 o) v1 v2 (im g (im g v1 v2) v3) v3 v0) (L.cd_0 v3 o (im g v1 v2) v2)
lemma cd_50 (L : KHilbert g o D) (v0 v1 v2 : W) : D (im g (im g (im g v0 v1) v2) (im g v1 v2)) :=
  L.mp (L.cd_49 (im g (im g (im g o o) o) (im g (im g o o) (im g o o))) v0 v1 v2) (L.cd_0 o o o o)
lemma cd_51 (L : KHilbert g o D) (v0 v1 v2 : W) : D (im g v0 (im g (im g v0 v1) (im g v2 v1))) :=
  L.mp (L.cd_50 (im g v1 o) v0 (im g (im g v0 v1) (im g v2 v1))) (L.cd_0 v1 o v0 v2)
lemma cd_52 (L : KHilbert g o D) (v0 v1 v2 v3 : W) : D (im g (im g (im g (im g (im g v0 v1) (im g v2 v1)) v3) v0) (im g (im g v0 v1) (im g v2 v1))) :=
  L.mp (L.cd_47 v0 (im g (im g v0 v1) (im g v2 v1)) v3) (L.cd_51 v0 v1 v2)
lemma cd_53 (L : KHilbert g o D) (v0 v1 v2 v3 : W) : D (im g (im g (im g (im g v0 v1) v2) (im g (im g v1 v3) v1)) (im g v0 v1)) :=
  L.mp (L.cd_47 (im g (im g v1 v3) v1) (im g v0 v1) v2) (L.cd_18 v1 v3 v0)
lemma cd_54 (L : KHilbert g o D) (v0 v1 v2 v3 v4 : W) : D (im g (im g (im g (im g v0 v1) v2) (im g (im g v3 (im g v1 v4)) v1)) (im g v0 v1)) :=
  L.mp (L.cd_47 (im g (im g v3 (im g v1 v4)) v1) (im g v0 v1) v2) (L.cd_41 v3 v1 v4 v0)
lemma cd_55 (L : KHilbert g o D) (v0 v1 v2 v3 v4 : W) : D (im g (im g (im g (im g (im g v0 v1) v2) (im g v3 v2)) v0) (im g v4 v0)) :=
  L.mp (L.cd_0 v0 v1 (im g (im g (im g v0 v1) v2) (im g v3 v2)) v4) (L.cd_51 (im g v0 v1) v2 v3)
lemma cd_56 (L : KHilbert g o D) (v0 v1 v2 v3 : W) : D (im g (im g (im g (im g (im g v0 v1) v2) (im g v3 v2)) v0) v0) :=
  L.mp (L.cd_28 (im g (im g (im g (im g v0 v1) v2) (im g v3 v2)) v0) v0) (L.cd_55 v0 v1 v2 v3 (im g (im g (im g (im g v0 v1) v2) (im g v3 v2)) v0))
lemma cd_57 (L : KHilbert g o D) (v0 v1 v2 v3 v4 : W) : D (im g (im g (im g (im g (im g v0 (im g (im g v1 v2) v3)) (im g v1 v2)) v4) v2) (im g v1 v2)) :=
  L.mp (L.cd_54 (im g (im g (im g (im g v0 (im g (im g v1 v2) v3)) (im g v1 v2)) v4) v2) (im g v1 v2) (im g (im g v0 (im g (im g v1 v2) v3)) (im g v1 v2)) v0 v3) (L.cd_56 (im g (im g v0 (im g (im g v1 v2) v3)) (im g v1 v2)) v4 v2 v1)
lemma cd_58 (L : KHilbert g o D) (v0 v1 v2 v3 : W) : D (im g (im g (im g v0 (im g (im g (im g v1 v2) v1) v3)) (im g (im g v1 v2) v1)) v1) :=
  L.mp (L.cd_53 (im g (im g v0 (im g (im g (im g v1 v2) v1) v3)) (im g (im g v1 v2) v1)) v1 v1 v2) (L.cd_57 v0 (im g v1 v2) v1 v3 v1)
lemma cd_59 (L : KHilbert g o D) (v0 v1 v2 : W) : D (im g (im g v0 v1) (im g (im g (im g v0 v2) v0) v1)) :=
  L.mp (L.cd_52 v0 v1 (im g (im g v0 v2) v0) (im g (im g v0 v2) v0)) (L.cd_58 (im g v0 v1) v0 v2 v1)
lemma cd_60 (L : KHilbert g o D) (v0 v1 v2 v3 : W) : D (im g (im g (im g (im g v0 (im g v1 v2)) v3) (im g v1 (im g v1 v2))) (im g v0 (im g v1 v2))) :=
  L.mp (L.cd_47 (im g v1 (im g v1 v2)) (im g v0 (im g v1 v2)) v3) (L.cd_26 v1 v2 v0)
lemma cd_61 (L : KHilbert g o D) (v0 v1 v2 v3 : W) : D (im g (im g (im g v0 v1) v0) (im g (im g v0 v2) (im g v3 v2))) :=
  L.mp (L.cd_59 v0 (im g (im g v0 v2) (im g v3 v2)) v1) (L.cd_51 v0 v2 v3)
lemma cd_62 (L : KHilbert g o D) (v0 v1 : W) : D (im g v0 (im g (im g v0 v1) v1)) :=
  L.mp (L.cd_60 v0 (im g v0 v1) v1 v0) (L.cd_61 v0 (im g (im g v0 v1) v1) v1 (im g v0 v1))
lemma cd_63 (L : KHilbert g o D) (v0 v1 v2 : W) : D (im g (im g (im g v0 v1) v0) (im g (im g v0 v2) v2)) :=
  L.mp (L.cd_59 v0 (im g (im g v0 v2) v2) v1) (L.cd_62 v0 v2)
lemma cd_64 (L : KHilbert g o D) (v0 v1 v2 v3 : W) : D (im g (im g (im g (im g v0 v1) v1) (im g v0 v2)) (im g v3 (im g v0 v2))) :=
  L.mp (L.cd_0 (im g v0 v2) v0 (im g (im g v0 v1) v1) v3) (L.cd_63 v0 v2 v1)
lemma cd_65 (L : KHilbert g o D) (v0 v1 v2 : W) : D (im g (im g (im g (im g v0 v1) v1) (im g v0 v2)) (im g v0 v2)) :=
  L.mp (L.cd_28 (im g (im g (im g v0 v1) v1) (im g v0 v2)) (im g v0 v2)) (L.cd_64 v0 v1 v2 (im g (im g (im g v0 v1) v1) (im g v0 v2)))
lemma cd_66 (L : KHilbert g o D) (v0 v1 v2 v3 : W) : D (im g (im g (im g (im g v0 (im g v1 v2)) v3) v2) (im g v0 (im g v1 v2))) :=
  L.mp (L.cd_47 v2 (im g v0 (im g v1 v2)) v3) (L.cd_31 v2 v0 v1)
lemma cd_67 (L : KHilbert g o D) (v0 v1 v2 v3 : W) : D (im g v0 (im g v1 (im g (im g v0 v2) (im g v3 v2)))) :=
  L.mp (L.cd_66 v0 v1 (im g (im g v0 v2) (im g v3 v2)) v0) (L.cd_61 v0 (im g v1 (im g (im g v0 v2) (im g v3 v2))) v2 v3)
lemma cd_68 (L : KHilbert g o D) (v0 v1 v2 v3 : W) : D (im g v0 (im g (im g (im g (im g v0 v1) v1) v2) (im g v3 v2))) :=
  L.mp (L.cd_65 v0 v1 (im g (im g (im g (im g v0 v1) v1) v2) (im g v3 v2))) (L.cd_67 (im g (im g v0 v1) v1) v0 v2 v3)
lemma cd_69 (L : KHilbert g o D) (v0 v1 v2 : W) : D (im g (im g (im g (im g v0 v1) v1) v2) (im g v0 v2)) :=
  L.mp (L.cd_45 v0 (im g (im g (im g v0 v1) v1) v2) v2) (L.cd_68 v0 v1 v2 v0)
lemma cd_70 (L : KHilbert g o D) (v0 v1 v2 v3 v4 : W) : D (im g (im g (im g v0 v1) (im g v2 (im g v1 v3))) (im g v4 (im g v2 (im g v1 v3)))) :=
  L.mp (L.cd_0 (im g v2 (im g v1 v3)) v1 (im g v0 v1) v4) (L.cd_41 v2 v1 v3 v0)
lemma cd_71 (L : KHilbert g o D) (v0 v1 v2 v3 : W) : D (im g (im g (im g v0 v1) (im g v2 (im g v1 v3))) (im g v2 (im g v1 v3))) :=
  L.mp (L.cd_28 (im g (im g v0 v1) (im g v2 (im g v1 v3))) (im g v2 (im g v1 v3))) (L.cd_70 v0 v1 v2 v3 (im g (im g v0 v1) (im g v2 (im g v1 v3))))
lemma cd_72 (L : KHilbert g o D) (v0 v1 v2 v3 v4 : W) : D (im g v0 (im g v1 (im g (im g (im g v2 v0) v3) (im g v4 v3)))) :=
  L.mp (L.cd_50 v2 v0 (im g v1 (im g (im g (im g v2 v0) v3) (im g v4 v3)))) (L.cd_67 (im g v2 v0) v1 v3 v4)
lemma cd_73 (L : KHilbert g o D) (v0 v1 v2 v3 v4 : W) : D (im g v0 (im g (im g (im g v1 (im g (im g v0 v2) v2)) v3) (im g v4 v3))) :=
  L.mp (L.cd_65 v0 v2 (im g (im g (im g v1 (im g (im g v0 v2) v2)) v3) (im g v4 v3))) (L.cd_72 (im g (im g v0 v2) v2) v0 v1 v3 v4)
lemma cd_74 (L : KHilbert g o D) (v0 v1 v2 v3 v4 : W) : D (im g (im g (im g v0 (im g (im g (im g v1 v2) v3) v3)) v4) (im g v2 v4)) :=
  L.mp (L.cd_71 v1 v2 (im g (im g v0 (im g (im g (im g v1 v2) v3) v3)) v4) v4) (L.cd_73 (im g v1 v2) v0 v3 v4 v2)
lemma cd_75 (L : KHilbert g o D) (v0 v1 v2 v3 : W) : D (im g (im g (im g v0 v1) v2) (im g (im g (im g v3 v0) v2) v2)) :=
  L.mp (L.cd_52 (im g v0 v1) v2 (im g (im g v3 v0) v2) v1) (L.cd_74 (im g (im g v0 v1) v2) v3 v0 v2 v1)
lemma cd_76 (L : KHilbert g o D) (v0 v1 v2 : W) : D (im g (im g (im g (im g (im g v0 v1) v1) v2) v0) (im g (im g v0 v1) v1)) :=
  L.mp (L.cd_47 v0 (im g (im g v0 v1) v1) v2) (L.cd_62 v0 v1)
lemma cd_77 (L : KHilbert g o D) (v0 v1 v2 : W) : D (im g (im g (im g v0 v1) (im g v2 v0)) (im g v2 v0)) :=
  L.mp (L.cd_28 (im g (im g v0 v1) (im g v2 v0)) (im g v2 v0)) (L.cd_30 v0 v1 v2 (im g (im g v0 v1) (im g v2 v0)))
lemma cd_78 (L : KHilbert g o D) (v0 v1 v2 : W) : D (im g v0 (im g v1 (im g (im g v0 v2) v2))) :=
  L.mp (L.cd_66 v0 v1 (im g (im g v0 v2) v2) v0) (L.cd_63 v0 (im g v1 (im g (im g v0 v2) v2)) v2)
lemma cd_79 (L : KHilbert g o D) (v0 v1 v2 v3 : W) : D (im g v0 (im g v1 (im g (im g (im g v2 v0) v3) v3))) :=
  L.mp (L.cd_50 v2 v0 (im g v1 (im g (im g (im g v2 v0) v3) v3))) (L.cd_78 (im g v2 v0) v1 v3)
lemma cd_80 (L : KHilbert g o D) (v0 v1 v2 v3 : W) : D (im g v0 (im g (im g (im g v1 (im g (im g v0 v2) v2)) v3) v3)) :=
  L.mp (L.cd_65 v0 v2 (im g (im g (im g v1 (im g (im g v0 v2) v2)) v3) v3)) (L.cd_79 (im g (im g v0 v2) v2) v0 v1 v3)
lemma cd_81 (L : KHilbert g o D) (v0 v1 v2 v3 : W) : D (im g (im g (im g v0 (im g (im g (im g v1 v2) v3) v3)) v1) v1) :=
  L.mp (L.cd_77 v1 v2 (im g (im g v0 (im g (im g (im g v1 v2) v3) v3)) v1)) (L.cd_80 (im g v1 v2) v0 v3 v1)
lemma cd_82 (L : KHilbert g o D) (v0 v1 v2 : W) : D (im g (im g v0 (im g (im g (im g v0 v1) v2) v2)) (im g (im g (im g v0 v1) v2) v2)) :=
  L.mp (L.cd_76 v0 (im g (im g (im g v0 v1) v2) v2) v0) (L.cd_81 (im g v0 (im g (im g (im g v0 v1) v2) v2)) v0 v1 v2)
lemma cd_83 (L : KHilbert g o D) (v0 v1 v2 v3 : W) : D (im g (im g (im g v0 (im g v1 v2)) (im g v3 v1)) (im g v3 v1)) :=
  L.mp (L.cd_28 (im g (im g v0 (im g v1 v2)) (im g v3 v1)) (im g v3 v1)) (L.cd_20 v0 v1 v2 v3 (im g (im g v0 (im g v1 v2)) (im g v3 v1)))
lemma cd_84 (L : KHilbert g o D) (v0 v1 v2 v3 v4 : W) : D (im g (im g (im g v0 (im g (im g (im g v1 (im g v2 v3)) v4) v4)) v2) v2) :=
  L.mp (L.cd_83 v1 v2 v3 (im g (im g v0 (im g (im g (im g v1 (im g v2 v3)) v4) v4)) v2)) (L.cd_80 (im g v1 (im g v2 v3)) v0 v4 v2)
lemma cd_85 (L : KHilbert g o D) (v0 v1 v2 v3 : W) : D (im g (im g v0 v1) (im g (im g (im g v2 (im g v0 v3)) v1) v1)) :=
  L.mp (L.cd_52 v0 v1 (im g (im g v2 (im g v0 v3)) v1) v0) (L.cd_84 (im g v0 v1) v2 v0 v3 v1)
lemma cd_86 (L : KHilbert g o D) (v0 v1 v2 : W) : D (im g (im g (im g (im g v0 v1) (im g v0 v2)) v1) v1) :=
  L.mp (L.cd_82 (im g v0 v1) (im g v0 v2) v1) (L.cd_85 v0 v1 (im g v0 v1) v2)
lemma cd_87 (L : KHilbert g o D) (v0 v1 v2 v3 : W) : D (im g (im g (im g v0 (im g (im g v1 v2) (im g v1 v3))) v2) v2) :=
  L.mp (L.cd_75 (im g (im g v1 v2) (im g v1 v3)) v2 v2 v0) (L.cd_86 v1 v2 v3)
lemma cd_88 (L : KHilbert g o D) (v0 v1 v2 : W) : D (im g (im g v0 (im g v1 v2)) (im g (im g v1 v0) (im g v1 v2))) :=
  L.mp (L.cd_52 v0 (im g v1 v2) (im g v1 v0) v0) (L.cd_87 (im g v0 (im g v1 v2)) v1 v0 v2)
lemma cd_89 (L : KHilbert g o D) (v0 v1 v2 v3 : W) : D (im g (im g v0 v1) (im g v0 (im g (im g v1 v2) (im g v3 v2)))) :=
  L.mp (L.cd_88 v1 v0 (im g (im g v1 v2) (im g v3 v2))) (L.cd_67 v1 v0 v2 v3)
lemma cd_90 (L : KHilbert g o D) (v0 v1 v2 v3 : W) : D (im g v0 (im g (im g v0 v1) (im g (im g v1 v2) (im g v3 v2)))) :=
  L.mp (L.cd_69 v0 v1 (im g (im g v0 v1) (im g (im g v1 v2) (im g v3 v2)))) (L.cd_89 (im g v0 v1) v1 v2 v3)
lemma cd_91 (L : KHilbert g o D) (v0 v1 v2 : W) : D (im g (im g v0 v1) (im g (im g v1 v2) (im g v0 v2))) :=
  L.mp (L.cd_35 v0 (im g v0 v1) (im g v1 v2) v2) (L.cd_90 v0 v1 v2 v0)
lemma cd_92 (L : KHilbert g o D) (v0 v1 v2 : W) : D (im g v0 (im g (im g (im g v1 v0) v2) v2)) :=
  L.mp (L.cd_50 v1 v0 (im g (im g (im g v1 v0) v2) v2)) (L.cd_62 (im g v1 v0) v2)
lemma cd_93 (L : KHilbert g o D) (v0 v1 v2 v3 v4 : W) : D (im g (im g (im g (im g (im g v0 (im g v1 v2)) v3) v3) v1) (im g v4 v1)) :=
  L.mp (L.cd_0 v1 v2 (im g (im g (im g v0 (im g v1 v2)) v3) v3) v4) (L.cd_92 (im g v1 v2) v0 v3)
lemma cd_94 (L : KHilbert g o D) (v0 v1 v2 v3 : W) : D (im g (im g (im g (im g (im g v0 (im g v1 v2)) v3) v3) v1) v1) :=
  L.mp (L.cd_28 (im g (im g (im g (im g v0 (im g v1 v2)) v3) v3) v1) v1) (L.cd_93 v0 v1 v2 v3 (im g (im g (im g (im g v0 (im g v1 v2)) v3) v3) v1))
lemma cd_95 (L : KHilbert g o D) (v0 v1 v2 v3 v4 : W) : D (im g (im g (im g v0 (im g (im g (im g v1 (im g v2 v3)) v2) v4)) v2) v2) :=
  L.mp (L.cd_54 (im g (im g v0 (im g (im g (im g v1 (im g v2 v3)) v2) v4)) v2) v2 (im g (im g v1 (im g v2 v3)) v2) v1 v3) (L.cd_94 v0 (im g (im g v1 (im g v2 v3)) v2) v4 v2)
lemma cd_96 (L : KHilbert g o D) (v0 v1 v2 v3 : W) : D (im g (im g v0 v1) (im g (im g (im g v2 (im g v0 v3)) v0) v1)) :=
  L.mp (L.cd_52 v0 v1 (im g (im g v2 (im g v0 v3)) v0) v0) (L.cd_95 (im g v0 v1) v2 v0 v3 v1)
lemma cd_97 (L : KHilbert g o D) (v0 v1 v2 v3 v4 : W) : D (im g (im g (im g v0 (im g v1 v2)) v1) (im g (im g v1 v3) (im g v4 v3))) :=
  L.mp (L.cd_96 v1 (im g (im g v1 v3) (im g v4 v3)) v0 v2) (L.cd_51 v1 v3 v4)
lemma cd_98 (L : KHilbert g o D) (v0 v1 v2 v3 : W) : D (im g (im g (im g (im g v0 v1) (im g v2 v1)) v3) (im g v0 v3)) :=
  L.mp (L.cd_52 (im g (im g v0 v1) (im g v2 v1)) v3 v0 v0) (L.cd_97 (im g (im g (im g v0 v1) (im g v2 v1)) v3) v0 v3 v1 v2)
lemma cd_99 (L : KHilbert g o D) (v0 v1 v2 : W) : D (im g (im g v0 v1) (im g v0 (im g v2 v1))) :=
  L.mp (L.cd_98 (im g v0 v1) v1 v2 (im g v0 (im g v2 v1))) (L.cd_69 v0 v1 (im g v2 v1))
lemma cd_100 (L : KHilbert g o D) (v0 v1 v2 v3 : W) : D (im g (im g v0 v1) (im g v2 (im g v0 (im g v3 v1)))) :=
  L.mp (L.cd_99 (im g v0 v1) (im g v0 (im g v3 v1)) v2) (L.cd_99 v0 v1 v3)
lemma cd_101 (L : KHilbert g o D) (v0 v1 v2 v3 : W) : D (im g (im g v0 (im g v1 v2)) (im g v0 (im g v1 (im g v3 v2)))) :=
  L.mp (L.cd_88 (im g v1 v2) v0 (im g v1 (im g v3 v2))) (L.cd_100 v1 v2 v0 v3)
lemma cd_102 (L : KHilbert g o D) (v0 v1 v2 v3 : W) : D (im g v0 (im g (im g v0 (im g v1 v2)) (im g v1 (im g v3 v2)))) :=
  L.mp (L.cd_69 v0 (im g v1 v2) (im g (im g v0 (im g v1 v2)) (im g v1 (im g v3 v2)))) (L.cd_101 (im g v0 (im g v1 v2)) v1 v2 v3)
lemma cd_103 (L : KHilbert g o D) (v0 v1 v2 : W) : D (im g (im g v0 (im g v1 v2)) (im g v1 (im g v0 v2))) :=
  L.mp (L.cd_35 v0 (im g v0 (im g v1 v2)) v1 v2) (L.cd_102 v0 v1 v2 v0)
lemma cd_104 (L : KHilbert g o D) (v0 v1 v2 v3 : W) : D (im g (im g (im g (im g v0 v1) (im g v2 v1)) v3) (im g (im g v2 v0) v3)) :=
  L.mp (L.cd_91 (im g v2 v0) (im g (im g v0 v1) (im g v2 v1)) v3) (L.cd_91 v2 v0 v1)
lemma cd_105 (L : KHilbert g o D) (v0 v1 v2 : W) : D (im g (im g v0 v1) (im g (im g v0 (im g v1 v2)) (im g v0 v2))) :=
  L.mp (L.cd_104 v1 v2 v0 (im g (im g v0 (im g v1 v2)) (im g v0 v2))) (L.cd_88 (im g v1 v2) v0 v2)
lemma cd_106 (L : KHilbert g o D) (v0 v1 v2 : W) : D (im g (im g v0 (im g v1 v2)) (im g (im g v0 v1) (im g v0 v2))) :=
  L.mp (L.cd_103 (im g v0 v1) (im g v0 (im g v1 v2)) (im g v0 v2)) (L.cd_105 v0 v1 v2)
lemma thm_K (L : KHilbert g o D) (p q : W) : D (im g p (im g q p)) :=
  L.cd_16 p q
lemma thm_P (L : KHilbert g o D) (p q : W) : D (im g (im g (im g p q) p) p) :=
  L.cd_25 p q
lemma thm_B (L : KHilbert g o D) (p q r : W) : D (im g (im g p q) (im g (im g q r) (im g p r))) :=
  L.cd_91 p q r
lemma thm_S (L : KHilbert g o D) (p q r : W) : D (im g (im g p (im g q r)) (im g (im g p q) (im g p r))) :=
  L.cd_106 p q r
end KHilbert
end KLogic
end

section
/- Natural deduction for Glazer's calculus, adapted from rocqlogic/Comp_Prop230.v.
Generalization is available only on closed theorems. -/
namespace KLogic
variable {W : Type} {g : Fin 4 → W → W → W} {o : W} {D : W → Prop}
inductive Der (g : Fin 4 → W → W → W) (D : W → Prop) (G : List W) : W → Prop where
  | hyp {a} : a ∈ G → Der g D G a
  | th {a} : D a → Der g D G a
  | mp {a b} : Der g D G (im g a b) → Der g D G a → Der g D G b

variable {G H : List W} {a b c : W}
namespace Der
lemma weak (p : Der g D G a) (h : G ⊆ H) : Der g D H a := by
  induction p with
  | hyp e => exact .hyp (h e)
  | th e => exact .th e
  | mp _ _ i j => exact .mp i j
lemma push (p : Der g D G a) : Der g D (b :: G) a :=
  p.weak (fun _ h => List.mem_cons_of_mem _ h)
lemma here : Der g D (a :: G) a := .hyp List.mem_cons_self
end Der

namespace KHilbert
lemma ident (L : KHilbert g o D) (a : W) : D (im g a a) :=
  L.mp (L.mp (L.thm_S a (im g a a) a) (L.thm_K a (im g a a))) (L.thm_K a a)
lemma trans (L : KHilbert g o D) (p : D (im g a b)) (q : D (im g b c)) : D (im g a c) :=
  L.mp (L.mp (L.thm_B a b c) p) q
lemma ded (L : KHilbert g o D) (p : Der g D (a :: G) b) : Der g D G (im g a b) := by
  generalize h : a :: G = J at p
  induction p with
  | @hyp x hx =>
    subst J
    rcases List.mem_cons.mp hx with rfl | e
    · exact .th (L.ident _)
    · exact .mp (.th (L.thm_K _ _)) (.hyp e)
  | th e => exact .mp (.th (L.thm_K _ _)) (.th e)
  | mp _ _ i j => exact .mp (.mp (.th (L.thm_S _ _ _)) i) j
lemma close (L : KHilbert g o D) (p : Der g D [] a) : D a := by
  induction p with
  | hyp e => simp at e
  | th e => exact e
  | mp _ _ i j => exact L.mp i j
lemma prove (L : KHilbert g o D) (p : Der g D [a] b) : D (im g a b) :=
  L.close (L.ded p)
lemma explosion (L : KHilbert g o D) (a : W) : D (im g (f g o) a) :=
  L.trans (L.thm_K _ _) (L.row6 o a)
lemma dne (L : KHilbert g o D) (a : W) : D (im g (n g o (n g o a)) a) :=
  L.prove (.mp (.th (L.thm_P a (f g o))) (L.ded
    (.mp (.th (L.explosion a)) (.mp Der.here.push .here))))
lemma dni (L : KHilbert g o D) (a : W) : D (im g a (n g o (n g o a))) :=
  L.prove (L.ded (.mp .here Der.here.push))
lemma contra (L : KHilbert g o D) (p : D (im g a b)) : D (im g (n g o b) (n g o a)) :=
  L.prove (L.ded (.mp Der.here.push (.mp (.th p) .here)))
lemma left (L : KHilbert g o D) (a b : W) : D (im g (an g o a b) a) :=
  L.prove (.mp (.th (L.dne a)) (L.ded (.mp Der.here.push
    (L.ded (L.ded (.mp Der.here.push.push Der.here.push))))))
lemma right (L : KHilbert g o D) (a b : W) : D (im g (an g o a b) b) :=
  L.prove (.mp (.th (L.dne b)) (L.ded (.mp Der.here.push (L.ded Der.here.push))))
lemma pair (L : KHilbert g o D) (p : Der g D G a) (q : Der g D G b) : Der g D G (an g o a b) :=
  L.ded (.mp (.mp .here p.push) q.push)
lemma both (L : KHilbert g o D) (p : D a) (q : D b) : D (an g o a b) :=
  L.close (L.pair (.th p) (.th q))
lemma inl (L : KHilbert g o D) (a b : W) : D (im g a (dis g o a b)) :=
  L.prove (L.ded (.mp (.th (L.explosion b)) (.mp .here Der.here.push)))
lemma inr (L : KHilbert g o D) (a b : W) : D (im g b (dis g o a b)) :=
  L.thm_K _ _
lemma split (L : KHilbert g o D) (p : Der g D G (dis g o a b))
    (q : Der g D (a :: G) c) (r : Der g D (b :: G) c) : Der g D G c := by
  apply Der.mp (.th (L.dne c))
  apply L.ded
  have na : Der g D (n g o c :: G) (n g o a) :=
    L.ded (.mp Der.here.push (.mp (L.ded q).push.push .here))
  exact .mp .here (.mp (L.ded r).push (.mp p.push na))
lemma em (L : KHilbert g o D) (a : W) : D (dis g o a (n g o a)) := L.ident _
end KHilbert
end KLogic
end

section
/- Quantifier rules. Stability is a derivable implication, with no syntax assumption. -/
namespace KLogic
variable {W : Type} {g : Fin 4 → W → W → W} {o : W} {D : W → Prop}
abbrev Stable (g : Fin 4 → W → W → W) (D : W → Prop) (i a : W) := D (im g a (al g i a))
namespace KHilbert
variable {a b i : W}
lemma boxMono (L : KHilbert g o D) (i : W) (p : D (im g a b)) :
    D (im g (al g i a) (al g i b)) := L.mp (L.row2 i a b) (L.gen i p)
lemma diaMono (L : KHilbert g o D) (i : W) (p : D (im g a b)) :
    D (im g (ex g o i a) (ex g o i b)) := L.contra (L.boxMono i (L.contra p))
lemma stableEl (L : KHilbert g o D) (a b i : W) (ha : i ≠ a) (hb : i ≠ b) :
    Stable g D i (el g a b) :=
  L.mp (L.left _ _) (L.mp (L.right _ _) (L.row9 a b i ha hb))
lemma stableEq (L : KHilbert g o D) (a b i : W) (ha : i ≠ a) (hb : i ≠ b) :
    Stable g D i (eq g a b) :=
  L.mp (L.right _ _) (L.mp (L.right _ _) (L.row9 a b i ha hb))
lemma diaOut (L : KHilbert g o D) (p : Stable g D i a) :
    D (im g (ex g o i a) a) := L.trans (L.diaMono i p) (L.row6 i a)
lemma stableNeg (L : KHilbert g o D) (p : Stable g D i a) : Stable g D i (n g o a) :=
  L.trans (L.contra (L.diaOut p)) (L.dne _)
lemma stableBox (L : KHilbert g o D) (j : W) (p : Stable g D i a) :
    Stable g D i (al g j a) := L.trans (L.boxMono j p) (L.row4 j i a)
lemma stableDia (L : KHilbert g o D) (j : W) (p : Stable g D i a) :
    Stable g D i (ex g o j a) := L.stableNeg (L.stableBox j (L.stableNeg p))
lemma stableImp (L : KHilbert g o D) (p : Stable g D i a) (q : Stable g D i b) :
    Stable g D i (im g a b) := by
  apply L.prove
  apply L.split (.th (L.em a))
  · exact .mp (.th (L.boxMono i (L.thm_K b a))) (.mp (.th q) (.mp Der.here.push .here))
  · have h : D (im g (n g o a) (im g a b)) :=
      L.prove (L.ded (.mp (.th (L.explosion b)) (.mp Der.here.push .here)))
    exact .mp (.th (L.boxMono i h)) (.mp (.th (L.stableNeg p)) .here)
lemma stableAnd (L : KHilbert g o D) (p : Stable g D i a) (q : Stable g D i b) :
    Stable g D i (an g o a b) := L.stableNeg (L.stableImp p (L.stableNeg q))
lemma serial (L : KHilbert g o D) (i a : W) : D (im g (al g i a) (ex g o i a)) := by
  have nf : D (n g o (al g i (f g o))) :=
    L.prove (.mp (.th (L.row1 i i)) (.mp (.th (L.boxMono i (L.explosion _))) .here))
  exact L.prove (L.ded (.mp (.th nf) (.mp (.mp (.th (L.row2 _ _ _)) .here) Der.here.push)))
lemma boxOut (L : KHilbert g o D) (p : Stable g D i a) :
    D (im g (al g i a) a) := L.trans (L.serial i a) (L.diaOut p)
lemma diaIn (L : KHilbert g o D) (p : Stable g D i a) :
    D (im g a (ex g o i a)) := L.trans p (L.serial i a)
lemma symmetry (L : KHilbert g o D) (i a : W) : D (im g a (al g i (ex g o i a))) :=
  L.trans (L.dni a) (L.trans (L.contra (L.row6 i (n g o a))) (L.dne _))
lemma positive (L : KHilbert g o D) (p : Stable g D i a) :
    D (im g (al g i a) (al g i (al g i a))) := L.stableBox i p
lemma negative (L : KHilbert g o D) (p : Stable g D i a) :
    D (im g (n g o (al g i a)) (al g i (n g o (al g i a)))) :=
  L.stableNeg (L.stableBox i p)
lemma collapse (L : KHilbert g o D) (p : Stable g D i a) :
    D (im g (al g i (al g i a)) (al g i a)) := L.boxMono i (L.boxOut p)
lemma witness (L : KHilbert g o D) (p : Stable g D i a)
    (q : D (im g b a)) (e : D (ex g o i b)) : D a :=
  L.mp (L.diaOut p) (L.mp (L.diaMono i q) e)
lemma eqRefl (L : KHilbert g o D) (a : W) : D (eq g a a) := by
  obtain ⟨j,hj⟩ : ∃ j, j ≠ a := by
    by_cases h : o = a
    · exact ⟨f g o,fun e => L.consistent ((h.trans e.symm) ▸ L.truth)⟩
    · exact ⟨o,h⟩
  exact L.witness (L.stableEq a a j hj hj)
    (L.prove (.mp (.mp (.th (L.row7 a a j)) .here) .here)) (L.row1 j a)
lemma eqSymm (L : KHilbert g o D) (a b : W) : D (im g (eq g a b) (eq g b a)) :=
  L.prove (.mp (.mp (.th (L.row7 b a a)) .here) (.th (L.eqRefl a)))
lemma eqTrans (L : KHilbert g o D) (a b c : W) :
    D (im g (eq g a b) (im g (eq g b c) (eq g a c))) :=
  L.trans (L.eqSymm a b) (L.row7 a c b)
lemma irreflexive (L : KHilbert g o D) (a : W) : D (n g o (el g a a)) := by
  by_cases h : o = a
  · subst a
    exact L.ident _
  apply L.witness (L.stableNeg (L.stableEl a a o h h)) _ (L.row1 o a)
  apply L.prove
  apply L.ded
  have e : Der g D [el g a a,eq g o a] (eq g a o) :=
    .mp (.th (L.eqSymm o a)) Der.here.push
  exact .mp (.mp (.th (L.row3 a o o)) e) (.mp (.mp (.th (L.row5 o a a)) e) .here)
end KHilbert
end KLogic
end

section
/- Local Henkin steps on single conjunction codes, independent of an enumeration. -/
namespace KLogic
variable {W : Type} {g : Fin 4 → W → W → W} {o : W} {D : W → Prop}
abbrev Live (g : Fin 4 → W → W → W) (o : W) (D : W → Prop) (a : W) :=
  ¬ D (n g o a)
namespace KHilbert
variable {a b c i : W}
lemma adj (L : KHilbert g o D) (i a b : W) :
    D (im g (ex g o i a) b) ↔ D (im g a (al g i b)) :=
  ⟨fun p => L.trans (L.symmetry i a) (L.boxMono i p),
   fun p => L.trans (L.diaMono i p) (L.row6 i b)⟩
lemma commute (L : KHilbert g o D) (i j a : W) :
    D (im g (ex g o i (ex g o j a)) (ex g o j (ex g o i a))) := by
  rw [L.adj,L.adj]
  exact L.trans (L.trans (L.symmetry i a) (L.boxMono i (L.symmetry j _))) (L.row4 _ _ _)
lemma elim (L : KHilbert g o D) (s : Stable g D i b) (p : D (im g a b)) :
    D (im g (ex g o i a) b) := (L.adj _ _ _).mpr (L.trans p s)
lemma project (L : KHilbert g o D) (s : Stable g D i c) (a : W) :
    D (im g (ex g o i (an g o c a)) (an g o c (ex g o i a))) :=
  L.prove (L.pair (.mp (.th (L.elim s (L.left _ _))) .here)
    (.mp (.th (L.diaMono i (L.right _ _))) .here))
lemma combine (L : KHilbert g o D) (s : Stable g D i c) (a : W) :
    D (im g (an g o c (ex g o i a)) (ex g o i (an g o c a))) := by
  have aux : D (im g (n g o (an g o c a)) (im g c (n g o a))) :=
    L.prove (L.ded (L.ded (.mp Der.here.push.push (L.pair Der.here.push .here))))
  apply L.prove
  have hc := L.trans (L.left c (ex g o i a)) s
  exact L.ded (.mp (.mp (.th (L.right _ _)) Der.here.push)
    (.mp (.mp (.th (L.row2 _ _ _)) (.mp (.th (L.boxMono i aux)) .here))
      (.mp (.th hc) Der.here.push)))
lemma liveMono (L : KHilbert g o D) (p : D (im g a b)) (h : Live g o D a) :
    Live g o D b := fun e => h (L.mp (L.contra p) e)
lemma start (L : KHilbert g o D) : Live g o D o :=
  fun e => L.consistent (L.mp e L.truth)
lemma extend (L : KHilbert g o D) (h : Live g o D c) (p : D a) :
    Live g o D (an g o c a) := L.liveMono (L.prove (L.pair .here (.th p))) h
lemma decideStep (L : KHilbert g o D) (h : Live g o D c) (a : W) :
    Live g o D (an g o c a) ∨ Live g o D (an g o c (n g o a)) := by
  by_cases p : D (n g o (an g o c a))
  · exact .inr (L.liveMono (L.mp (L.dne _) p |> fun q =>
      L.prove (L.pair .here (.mp (.th q) .here))) h)
  · exact .inl p
lemma liveDia (L : KHilbert g o D) (h : Live g o D (ex g o i a)) : Live g o D a :=
  fun e => h (L.mp (L.dni _) (L.gen i e))
lemma realize (L : KHilbert g o D) (s : Stable g D i c)
    (h : Live g o D (an g o c (ex g o i a))) : Live g o D (an g o c a) :=
  L.liveDia (L.liveMono (L.combine s a) h)
lemma nameStep (L : KHilbert g o D) (s : Stable g D i c) (h : Live g o D c) (b : W) :
    Live g o D (an g o c (eq g i b)) := L.realize s (L.extend h (L.row1 i b))
end KHilbert
end KLogic
end

section
/- Truth rules at a complete consistent extension. No generalization at a point. -/
namespace KLogic
variable {W : Type} {g : Fin 4 → W → W → W} {o : W} {D P : W → Prop}
structure Point (g : Fin 4 → W → W → W) (o : W) (D P : W → Prop) : Prop where
  laws : KHilbert g o D
  base : ∀ {a}, D a → P a
  mp : ∀ {a b}, P (im g a b) → P a → P b
  proper : ¬ P (f g o)
  total : ∀ a, P a ∨ P (n g o a)
namespace Point
variable {a b c d : W}
lemma neg (M : Point g o D P) (a : W) : P (n g o a) ↔ ¬ P a :=
  ⟨fun h e => M.proper (M.mp h e),fun h => (M.total a).resolve_left h⟩
lemma imp (M : Point g o D P) (a b : W) : P (im g a b) ↔ (P a → P b) := by
  refine ⟨M.mp,fun h => ?_⟩
  rcases M.total a with p | p
  · exact M.mp (M.base (M.laws.thm_K b a)) (h p)
  · exact M.mp (M.base (M.laws.prove (M.laws.ded
      (.mp (.th (M.laws.explosion b)) (.mp Der.here.push .here))))) p
lemma conj (M : Point g o D P) (a b : W) : P (an g o a b) ↔ P a ∧ P b := by
  change P (n g o (im g a (n g o b))) ↔ _
  rw [M.neg,M.imp,M.neg]
  tauto
lemma either (M : Point g o D P) (a b : W) : P (dis g o a b) ↔ P a ∨ P b := by
  unfold dis
  rw [M.imp,M.neg]
  tauto
lemma equivRel (M : Point g o D P) : Equivalence (fun a b => P (eq g a b)) :=
  ⟨fun a => M.base (M.laws.eqRefl a),fun h => M.mp (M.base (M.laws.eqSymm _ _)) h,
    fun p q => M.mp (M.mp (M.base (M.laws.eqTrans _ _ _)) p) q⟩
lemma transport (M : Point g o D P) (p : P (eq g a b)) (q : P (eq g c d)) :
    P (el g a c) → P (el g b d) :=
  fun r => M.mp (M.mp (M.base (M.laws.row3 c d b)) q)
    (M.mp (M.mp (M.base (M.laws.row5 b c a)) p) r)
lemma congr (M : Point g o D P) (p : P (eq g a b)) (q : P (eq g c d)) :
    P (el g a c) ↔ P (el g b d) :=
  ⟨M.transport p q,M.transport (M.equivRel.symm p) (M.equivRel.symm q)⟩
lemma noLoop (M : Point g o D P) (a : W) : ¬ P (el g a a) :=
  (M.neg _).mp (M.base (M.laws.irreflexive a))
end Point
end KLogic
end

section
-- Credit: @bigdegenenergy
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/881c7ef338b220fdd3c1e5b675d73c907bf9c5b8/reductions/Constant14.c14_upper_bound.R1.H2.R1.H2.R1.H2.R1.lean#L1-L1001 (via LTS Wiki)
namespace RegZF
open C14Cert FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped Classical
lemma zf_rep {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ)
    (φ : SetTheorySemiproposition 2) (ε : ℕ → V)
    (hfunc : ∀ x : V, ∃! y : V, exEv.choose mem ![x, y] ε φ) (X : V) :
    ∃ Y : V, ∀ y : V, mem y Y ↔ ∃ x : V, mem x X ∧ exEv.choose mem ![x, y] ε φ := by
  obtain ⟨v0, _⟩ := zf_empty hZF
  have h := hZF (Axiom.replacementSchema φ) (ZermeloFraenkel.axiom_of_replacement φ)
  unfold Axiom.replacementSchema at h
  have h1 := (ev_univCl_iff mem v0 _).mp h ε; rw [ev_imp] at h1
  have hdom : exEv.choose mem Fin.elim0 ε “∀ x, ∃! y, !φ x y” := by
    rw [ev_all]; intro x; rw [ev_existsUnique]
    obtain ⟨y, hy, huniq⟩ := hfunc x
    refine ⟨y, ?_, fun z hz => ?_⟩
    · dsimp only; rw [ev_subst]; refine (ev_congr mem φ ?_ rfl).mpr hy
      funext i; fin_cases i <;> exact tv_bvar _ _ _
    · dsimp only at hz; rw [ev_subst] at hz; apply huniq z
      refine (ev_congr mem φ ?_ rfl).mp hz
      funext i; fin_cases i <;> exact tv_bvar _ _ _
  have h2 := h1 hdom; rw [ev_all] at h2; have h3 := h2 X; rw [ev_exs] at h3
  obtain ⟨Y, hY⟩ := h3; refine ⟨Y, fun y => ?_⟩; rw [ev_all] at hY; have hy := hY y
  rw [ev_iff, ev_mem_op, ev_bexsMem, tv_bvar, tv_bvar, tv_bvar] at hy
  refine hy.trans (exists_congr fun x => and_congr Iff.rfl ?_)
  rw [ev_subst]; refine ev_congr mem φ ?_ rfl
  funext i; fin_cases i <;> exact tv_bvar _ _ _

lemma no_two_cycle {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ) {x y : V} (hxy : mem x y) :
    ¬ mem y x := by
  obtain ⟨d, hd⟩ := zf_pair hZF x y
  obtain ⟨m, hmd, hmMin⟩ := zf_found hZF d ⟨x, (hd x).mpr (Or.inl rfl)⟩
  rcases (hd m).mp hmd with rfl | rfl
  · exact hmMin y ((hd y).mpr (Or.inr rfl))
  · exact False.elim (hmMin x ((hd x).mpr (Or.inl rfl)) hxy)

lemma exists_insert {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ) (a A : V) :
    ∃ B : V, ∀ z : V, mem z B ↔ z = a ∨ mem z A := by
  obtain ⟨s, hs⟩ := zf_pair hZF a a
  obtain ⟨d, hd⟩ := zf_pair hZF s A
  obtain ⟨B, hB⟩ := zf_union hZF d
  refine ⟨B, fun z => ?_⟩; rw [hB]
  constructor
  · rintro ⟨w, hwd, hzw⟩
    rcases (hd w).mp hwd with rfl | rfl
    · rcases (hs z).mp hzw with rfl | rfl <;> exact Or.inl rfl
    · exact Or.inr hzw
  · rintro (rfl | hzA)
    · exact ⟨s, (hd s).mpr (Or.inl rfl), (hs _).mpr (Or.inl rfl)⟩
    · exact ⟨A, (hd A).mpr (Or.inr rfl), hzA⟩

end RegZF
end

section
-- Credit: @bigdegenenergy
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/881c7ef338b220fdd3c1e5b675d73c907bf9c5b8/proofs/Constant14.c14_upper_bound.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.lean#L1-L1012 (via LTS Wiki)
namespace RegArithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped Classical
open C14Cert RegZF
/- ## Definability -/
/-- uniform parameter-free definability -/
def Un (k : ℕ) (R : ∀ (V : Type) (_ : V → V → Prop), (Fin k → V) → Prop) : Prop :=
  ∃ φ : SetTheorySemisentence k, ∀ V m e, exEv.choose m e Empty.elim φ ↔ R V m e

/-- terms: a variable or a parameter -/
def Tm {V : Type} {k : ℕ} (t : (Fin k → V) → V) : Prop :=
  (∃ i, t = fun e => e i) ∨ ∃ c, t = fun _ => c

/-- definability with parameters in a structure -/
def Df {V : Type} (m : V → V → Prop) {k : ℕ} (R : (Fin k → V) → Prop) : Prop :=
  ∃ (φ : SetTheorySemiproposition k) (ε : ℕ → V), ∀ e, exEv.choose m e ε φ ↔ R e

lemma cons_eta {V : Type} {k : ℕ} (e : Fin (k + 1) → V) : (e 0 :> fun i => e i.succ) = e := by
  funext i; cases i using Fin.cases <;> rfl

lemma Un.and {k R S} (h1 : Un k R) (h2 : Un k S) : Un k (fun V m e => R V m e ∧ S V m e) := by
  obtain ⟨a, ha⟩ := h1; obtain ⟨b, hb⟩ := h2
  exact ⟨a ⋏ b, fun V m e => by rw [ev_and, ha, hb]⟩
lemma Un.or {k R S} (h1 : Un k R) (h2 : Un k S) : Un k (fun V m e => R V m e ∨ S V m e) := by
  obtain ⟨a, ha⟩ := h1; obtain ⟨b, hb⟩ := h2
  exact ⟨a ⋎ b, fun V m e => by rw [ev_or, ha, hb]⟩
lemma Un.imp {k R S} (h1 : Un k R) (h2 : Un k S) : Un k (fun V m e => R V m e → S V m e) := by
  obtain ⟨a, ha⟩ := h1; obtain ⟨b, hb⟩ := h2
  exact ⟨a 🡒 b, fun V m e => by rw [ev_imp, ha, hb]⟩
lemma Un.iff {k R S} (h1 : Un k R) (h2 : Un k S) : Un k (fun V m e => R V m e ↔ S V m e) := by
  obtain ⟨a, ha⟩ := h1; obtain ⟨b, hb⟩ := h2
  exact ⟨a 🡘 b, fun V m e => by rw [ev_iff, ha, hb]⟩
lemma Un.not {k R} (h1 : Un k R) : Un k (fun V m e => ¬ R V m e) := by
  obtain ⟨a, ha⟩ := h1
  exact ⟨∼a, fun V m e => by rw [ev_neg, ha]⟩
lemma Un.fls {k} : Un k (fun _ _ _ => False) := ⟨⊥, fun V m e => by rw [ev_falsum]⟩
lemma Un.tru {k} : Un k (fun _ _ _ => True) := ⟨⊤, fun V m e => by rw [ev_verum]⟩
lemma Un.mem {k} (i j : Fin k) : Un k (fun _ m e => m (e i) (e j)) :=
  ⟨Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#i, #j], fun V m e => by
    rw [ev_mem_op, tv_bvar, tv_bvar]⟩
lemma Un.eq {k} (i j : Fin k) : Un k (fun _ _ e => e i = e j) :=
  ⟨Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![#i, #j], fun V m e => by
    rw [ev_eq_op, tv_bvar, tv_bvar]⟩
lemma Un.all {k} {R : ∀ (V : Type) (_ : V → V → Prop), V → (Fin k → V) → Prop}
    (h : Un (k + 1) (fun V m e => R V m (e 0) (fun i => e i.succ))) :
    Un k (fun V m e => ∀ d, R V m d e) := by
  obtain ⟨a, ha⟩ := h
  exact ⟨∀¹ a, fun V m e => by rw [ev_all]; exact forall_congr' fun d => ha V m (d :> e)⟩
lemma Un.ex {k} {R : ∀ (V : Type) (_ : V → V → Prop), V → (Fin k → V) → Prop}
    (h : Un (k + 1) (fun V m e => R V m (e 0) (fun i => e i.succ))) :
    Un k (fun V m e => ∃ d, R V m d e) := by
  obtain ⟨a, ha⟩ := h
  exact ⟨∃¹ a, fun V m e => by rw [ev_exs]; exact exists_congr fun d => ha V m (d :> e)⟩
lemma Un.exFin {k} : ∀ {n : ℕ} {R : Fin n → ∀ (V : Type) (_ : V → V → Prop), (Fin k → V) → Prop},
    (∀ i, Un k (R i)) → Un k (fun V m e => ∃ i, R i V m e)
  | 0, R, _ => ⟨⊥, fun V m e => by rw [ev_falsum]; simp⟩
  | n + 1, R, h => by
    obtain ⟨a, ha⟩ := (h 0).or (Un.exFin (R := fun i => R i.succ) fun i => h i.succ)
    exact ⟨a, fun V m e => (ha V m e).trans (Fin.exists_fin_succ (P := fun i => R i V m e)).symm⟩
lemma Un.allFin {k} {n : ℕ} {R : Fin n → ∀ (V : Type) (_ : V → V → Prop), (Fin k → V) → Prop}
    (h : ∀ i, Un k (R i)) : Un k (fun V m e => ∀ i, R i V m e) := by
  obtain ⟨a, ha⟩ := (Un.exFin fun i => (h i).not).not
  exact ⟨a, fun V m e => by rw [ha]; push Not; rfl⟩
lemma Un.rw {k n} {R} (h : Un n R) (s : Fin n → Fin k) : Un k (fun V m e => R V m (fun i => e (s i))) := by
  obtain ⟨a, ha⟩ := h
  exact ⟨a ⇜ (fun i => #(s i)), fun V m e => by
    refine (ev_subst _ _ _ _ _).trans (Iff.trans ?_ (ha _ _ _)); exact ev_congr m a (funext fun i => tv_bvar _ _ _) rfl⟩
lemma Un.of {k R S} (h : Un k R) (he : ∀ V m e, R V m e ↔ S V m e) : Un k S := by
  obtain ⟨a, ha⟩ := h
  exact ⟨a, fun V m e => (ha V m e).trans (he V m e)⟩

section
variable {V : Type} {m : V → V → Prop}
lemma Tm.v {k} (i : Fin k) : Tm (fun e : Fin k → V => e i) := Or.inl ⟨i, rfl⟩
lemma Tm.c {k} (c : V) : Tm (fun _ : Fin k → V => c) := Or.inr ⟨c, rfl⟩
lemma Df.two {k} {R S : (Fin k → V) → Prop} (h1 : Df m R) (h2 : Df m S) :
    ∃ (φ ψ : SetTheorySemiproposition k) (ε : ℕ → V),
      (∀ e, exEv.choose m e ε φ ↔ R e) ∧ ∀ e, exEv.choose m e ε ψ ↔ S e := by
  obtain ⟨a, x, ha⟩ := h1; obtain ⟨b, y, hb⟩ := h2
  refine ⟨(Rew.bind (fun i => #i) (fun n => &(2 * n)) : Rew ℒₛₑₜ ℕ k ℕ k) ▹ a,
    (Rew.bind (fun i => #i) (fun n => &(2 * n + 1)) : Rew ℒₛₑₜ ℕ k ℕ k) ▹ b,
    fun n => if n % 2 = 0 then x (n / 2) else y (n / 2), fun e => ?_, fun e => ?_⟩
  · rw [ev_rew, ← ha]
    refine ev_congr m a (funext fun i => ?_) (funext fun n => ?_)
    · exact tv_bvar _ _ _
    · refine (tv_fvar _ _ _).trans ?_; rw [if_pos (by omega)]; congr 1; omega
  · rw [ev_rew, ← hb]
    refine ev_congr m b (funext fun i => ?_) (funext fun n => ?_)
    · exact tv_bvar _ _ _
    · refine (tv_fvar _ _ _).trans ?_; rw [if_neg (by omega)]; congr 1; omega
lemma Df.and {k} {R S : (Fin k → V) → Prop} (h1 : Df m R) (h2 : Df m S) : Df m (fun e => R e ∧ S e) := by
  obtain ⟨a, b, ε, ha, hb⟩ := h1.two h2
  exact ⟨a ⋏ b, ε, fun e => by rw [ev_and, ha, hb]⟩
lemma Df.or {k} {R S : (Fin k → V) → Prop} (h1 : Df m R) (h2 : Df m S) : Df m (fun e => R e ∨ S e) := by
  obtain ⟨a, b, ε, ha, hb⟩ := h1.two h2
  exact ⟨a ⋎ b, ε, fun e => by rw [ev_or, ha, hb]⟩
lemma Df.imp {k} {R S : (Fin k → V) → Prop} (h1 : Df m R) (h2 : Df m S) : Df m (fun e => R e → S e) := by
  obtain ⟨a, b, ε, ha, hb⟩ := h1.two h2
  exact ⟨a 🡒 b, ε, fun e => by rw [ev_imp, ha, hb]⟩
lemma Df.iff {k} {R S : (Fin k → V) → Prop} (h1 : Df m R) (h2 : Df m S) : Df m (fun e => R e ↔ S e) := by
  obtain ⟨a, b, ε, ha, hb⟩ := h1.two h2
  exact ⟨a 🡘 b, ε, fun e => by rw [ev_iff, ha, hb]⟩
lemma Df.not {k} {R : (Fin k → V) → Prop} (h1 : Df m R) : Df m (fun e => ¬ R e) := by
  obtain ⟨a, ε, ha⟩ := h1
  exact ⟨∼a, ε, fun e => by rw [ev_neg, ha]⟩
lemma Df.all {k} {R : V → (Fin k → V) → Prop}
    (h : Df m (fun e : Fin (k + 1) → V => R (e 0) (fun i => e i.succ))) :
    Df m (fun e => ∀ d, R d e) := by
  obtain ⟨a, ε, ha⟩ := h
  exact ⟨∀¹ a, ε, fun e => by rw [ev_all]; exact forall_congr' fun d => ha (d :> e)⟩
lemma Df.ex {k} {R : V → (Fin k → V) → Prop}
    (h : Df m (fun e : Fin (k + 1) → V => R (e 0) (fun i => e i.succ))) :
    Df m (fun e => ∃ d, R d e) := by
  obtain ⟨a, ε, ha⟩ := h
  exact ⟨∃¹ a, ε, fun e => by rw [ev_exs]; exact exists_congr fun d => ha (d :> e)⟩
lemma Un.df [Nonempty V] {n k} {R} (h : Un n R) (t : Fin n → (Fin k → V) → V) (ht : ∀ i, Tm (t i)) :
    Df m (fun e => R V m (fun i => t i e)) := by
  obtain ⟨a, ha⟩ := h
  have : ∃ (τ : Fin n → Semiterm ℒₛₑₜ ℕ k) (ε : ℕ → V), ∀ i e, exTv.choose e ε (τ i) = t i e := by
    refine ⟨fun i => if h : ∃ j, t i = fun e => e j then #h.choose else &i.val,
      fun x => if h : ∃ (hx : x < n) (c : V), t ⟨x, hx⟩ = fun _ => c then h.choose_spec.choose
        else Classical.arbitrary V, fun i e => ?_⟩
    by_cases h : ∃ j, t i = fun e => e j
    · dsimp only; rw [dif_pos h, tv_bvar]; exact (congrFun h.choose_spec e).symm
    · dsimp only; rw [dif_neg h, tv_fvar]
      have h' : ∃ (hx : i.val < n) (c : V), t ⟨i.val, hx⟩ = fun _ => c := ⟨i.2, (ht i).resolve_left h⟩
      rw [dif_pos h']; exact (congrFun h'.choose_spec.choose_spec e).symm
  obtain ⟨τ, ε, hτ⟩ := this
  refine ⟨(Rew.bind τ Empty.elim : Rew ℒₛₑₜ Empty n ℕ k) ▹ a, ε, fun e => ?_⟩
  rw [ev_rew]; refine Iff.trans ?_ (ha _ _ _)
  refine ev_congr m a (funext fun i => ?_) (funext fun x => x.elim)
  exact hτ i e
/-- substitution into a definable relation -/
lemma Df.sub {n k} {R : (Fin n → V) → Prop} (h : Df m R) (t : Fin n → (Fin k → V) → V) (ht : ∀ i, Tm (t i)) :
    Df m (fun e => R (fun i => t i e)) := by
  obtain ⟨a, δ, ha⟩ := h
  have : ∃ (τ : Fin n → Semiterm ℒₛₑₜ ℕ k) (ε : ℕ → V), (∀ x, ε (x + n) = δ x) ∧
      ∀ i e, exTv.choose e ε (τ i) = t i e := by
    refine ⟨fun i => if h : ∃ j, t i = fun e => e j then #h.choose else &i.val,
      fun x => if h : ∃ (hx : x < n) (c : V), t ⟨x, hx⟩ = fun _ => c then h.choose_spec.choose
        else δ (x - n), fun x => ?_, fun i e => ?_⟩
    · have : ¬ ∃ (hx : x + n < n) (c : V), t ⟨x + n, hx⟩ = fun _ => c := by rintro ⟨hx, -⟩; omega
      dsimp only; rw [dif_neg this, Nat.add_sub_cancel]
    by_cases h : ∃ j, t i = fun e => e j
    · dsimp only; rw [dif_pos h, tv_bvar]; exact (congrFun h.choose_spec e).symm
    · dsimp only; rw [dif_neg h, tv_fvar]
      have h' : ∃ (hx : i.val < n) (c : V), t ⟨i.val, hx⟩ = fun _ => c := ⟨i.2, (ht i).resolve_left h⟩
      rw [dif_pos h']; exact (congrFun h'.choose_spec.choose_spec e).symm
  obtain ⟨τ, ε, hδ, hτ⟩ := this
  refine ⟨(Rew.bind τ (fun x => &(x + n)) : Rew ℒₛₑₜ ℕ n ℕ k) ▹ a, ε, fun e => ?_⟩
  rw [ev_rew]; refine Iff.trans ?_ (ha _)
  refine ev_congr m a (funext fun i => ?_) (funext fun x => ?_)
  · exact hτ i e
  · exact (tv_fvar _ _ _).trans (hδ x)
lemma Df.sub1 {k} {R : V → Prop} (h : Df m (fun e : Fin 1 → V => R (e 0)))
    {a : (Fin k → V) → V} (ha : Tm a) : Df m (fun e => R (a e)) :=
  h.sub ![a] (by intro i; fin_cases i; exact ha)
lemma Df.sub2 {k} {R : V → V → Prop} (h : Df m (fun e : Fin 2 → V => R (e 0) (e 1)))
    {a b : (Fin k → V) → V} (ha : Tm a) (hb : Tm b) : Df m (fun e => R (a e) (b e)) :=
  h.sub ![a, b] (by intro i; fin_cases i <;> assumption)
variable [Nonempty V]
lemma Df.cst {k} (p : Prop) : Df m (fun _ : Fin k → V => p) := by
  by_cases h : p
  · exact ⟨⊤, fun _ => Classical.arbitrary V, fun e => by rw [ev_verum]; simp [h]⟩
  · exact ⟨⊥, fun _ => Classical.arbitrary V, fun e => by rw [ev_falsum]; simp [h]⟩
lemma Un.df1 {k} {p : ∀ (V : Type) (_ : V → V → Prop), V → Prop} (h : Un 1 (fun V m e => p V m (e 0)))
    {a : (Fin k → V) → V} (ha : Tm a) : Df m (fun e => p V m (a e)) :=
  h.df ![a] (by intro i; fin_cases i; exact ha)
lemma Un.df2 {k} {p : ∀ (V : Type) (_ : V → V → Prop), V → V → Prop} (h : Un 2 (fun V m e => p V m (e 0) (e 1)))
    {a b : (Fin k → V) → V} (ha : Tm a) (hb : Tm b) : Df m (fun e => p V m (a e) (b e)) :=
  h.df ![a, b] (by intro i; fin_cases i <;> assumption)
lemma Df.mem {k} {s t : (Fin k → V) → V} (h1 : Tm s) (h2 : Tm t) : Df m (fun e => m (s e) (t e)) :=
  Un.df2 (p := fun _ m a b => m a b) (Un.mem 0 1) h1 h2
lemma Df.eq {k} {s t : (Fin k → V) → V} (h1 : Tm s) (h2 : Tm t) : Df m (fun e => s e = t e) :=
  Un.df2 (p := fun _ _ a b => a = b) (Un.eq 0 1) h1 h2
lemma Un.df3 {k} {p : ∀ (V : Type) (_ : V → V → Prop), V → V → V → Prop} (h : Un 3 (fun V m e => p V m (e 0) (e 1) (e 2)))
    {a b c : (Fin k → V) → V} (ha : Tm a) (hb : Tm b) (hc : Tm c) : Df m (fun e => p V m (a e) (b e) (c e)) :=
  h.df ![a, b, c] (by intro i; fin_cases i <;> assumption)
lemma Un.df4 {k} {p : ∀ (V : Type) (_ : V → V → Prop), V → V → V → V → Prop} (h : Un 4 (fun V m e => p V m (e 0) (e 1) (e 2) (e 3)))
    {a b c d : (Fin k → V) → V} (ha : Tm a) (hb : Tm b) (hc : Tm c) (hd : Tm d) : Df m (fun e => p V m (a e) (b e) (c e) (d e)) :=
  h.df ![a, b, c, d] (by intro i; fin_cases i <;> assumption)

/-- `𝗭𝗙` holds in `(V, m)` -/
def Z (V : Type) (m : V → V → Prop) : Prop := ∀ ψ ∈ 𝗭𝗙, exEv.choose m Fin.elim0 Empty.elim ψ

end

/- ## Set theory inside a model -/
/-- `q` is the Kuratowski pair of `a`, `b` -/
def isP {V : Type} (m : V → V → Prop) (q a b : V) : Prop :=
  ∃ s d, (∀ w, m w s ↔ w = a) ∧ (∀ w, m w d ↔ w = a ∨ w = b) ∧ ∀ w, m w q ↔ w = s ∨ w = d

lemma un_isP : Un 3 (fun _ m e => isP m (e 0) (e 1) (e 2)) := by
  unfold isP; repeat (first | with_reducible refine Un.mem _ _ | with_reducible refine Un.eq _ _ | with_reducible refine Un.and ?_ ?_ | with_reducible refine Un.or ?_ ?_ | with_reducible refine Un.not ?_ | with_reducible refine Un.iff ?_ ?_ | with_reducible refine Un.imp ?_ ?_ | with_reducible refine Un.all ?_ | with_reducible refine Un.ex ?_ | with_reducible refine Un.pair _ _ _ | with_reducible refine Un.Rl _ _ _)
lemma Un.pair {k} (i j l : Fin k) : Un k (fun _ m e => isP m (e i) (e j) (e l)) := un_isP.rw ![i, j, l]
lemma Df.pair {V : Type} {m : V → V → Prop} [Nonempty V] {k} {a b c : (Fin k → V) → V} (ha : Tm a) (hb : Tm b) (hc : Tm c) :
    Df m (fun e => isP m (a e) (b e) (c e)) := un_isP.df3 (p := fun _ m => isP m) ha hb hc

lemma Z.ne {V : Type} {m : V → V → Prop} (h : Z V m) : Nonempty V := (zf_empty h).nonempty
lemma Z.kp {V : Type} {m : V → V → Prop} (h : Z V m) {q a b : V} :
    exEv.choose m ![q, a, b] Empty.elim SetTheory.kpair.dfn ↔ isP m q a b := kpair_eval_iff h q a b

section
variable {V : Type} {m : V → V → Prop} (h : Z V m)
lemma Z.pex (h : Z V m) (a b : V) : ∃ q, isP m q a b := by
  obtain ⟨q, hq⟩ := kpair_exists h a b; exact ⟨q, h.kp.1 hq⟩
lemma Z.pinj (h : Z V m) {q a b c d : V} (h1 : isP m q a b) (h2 : isP m q c d) : a = c ∧ b = d :=
  kpair_inj h (h.kp.2 h1) (h.kp.2 h2)
lemma Z.puq (h : Z V m) {q r a b : V} (h1 : isP m q a b) (h2 : isP m r a b) : q = r :=
  kpair_uniq h (h.kp.2 h1) (h.kp.2 h2)
lemma Z.ext (h : Z V m) {x y : V} (hh : ∀ z, m z x ↔ m z y) : x = y := (zf_ext h x y).2 hh
lemma Z.irr (h : Z V m) (x : V) : ¬ m x x := no_self_mem h x
lemma Z.sep (h : Z V m) {p : V → Prop} (hp : Df m (fun e : Fin 1 → V => p (e 0))) (x : V) :
    ∃ y, ∀ z, m z y ↔ m z x ∧ p z := by
  obtain ⟨φ, ε, hφ⟩ := hp
  obtain ⟨y, hy⟩ := zf_sep h φ ε x
  exact ⟨y, fun z => (hy z).trans (and_congr Iff.rfl (hφ ![z]))⟩
/-- a definable class inside a set is a set -/
lemma Z.sep' (h : Z V m) {p : V → Prop} (hp : Df m (fun e : Fin 1 → V => p (e 0))) (x : V) (hx : ∀ z, p z → m z x) :
    ∃ y, ∀ z, m z y ↔ p z := by
  obtain ⟨y, hy⟩ := h.sep hp x
  exact ⟨y, fun z => (hy z).trans ⟨fun a => a.2, fun a => ⟨hx z a, a⟩⟩⟩
lemma Z.rep (h : Z V m) {p : V → V → Prop} (hp : Df m (fun e : Fin 2 → V => p (e 0) (e 1))) (hf : ∀ x, ∃! y, p x y) (X : V) :
    ∃ Y, ∀ y, m y Y ↔ ∃ x, m x X ∧ p x y := by
  obtain ⟨φ, ε, hφ⟩ := hp
  obtain ⟨Y, hY⟩ := zf_rep h φ ε (fun x => by
    obtain ⟨y, h1, h2⟩ := hf x
    exact ⟨y, (hφ ![x, y]).2 h1, fun z hz => h2 z ((hφ ![x, z]).1 hz)⟩) X
  exact ⟨Y, fun y => (hY y).trans (exists_congr fun x => and_congr Iff.rfl (hφ ![x, y]))⟩
lemma Z.un2 (h : Z V m) (a b : V) : ∃ c, ∀ z, m z c ↔ m z a ∨ m z b := by
  obtain ⟨d, hd⟩ := zf_pair h a b
  obtain ⟨c, hc⟩ := zf_union h d
  refine ⟨c, fun z => (hc z).trans ⟨?_, ?_⟩⟩
  · rintro ⟨w, hw, hz⟩; rcases (hd w).1 hw with rfl | rfl
    · exact Or.inl hz
    · exact Or.inr hz
  · rintro (hz | hz)
    · exact ⟨a, (hd a).2 (Or.inl rfl), hz⟩
    · exact ⟨b, (hd b).2 (Or.inr rfl), hz⟩
/-- a set containing all components of the pairs in `a` -/
lemma Z.comp (h : Z V m) (a : V) : ∃ u, ∀ q x y, m q a → isP m q x y → m x u ∧ m y u := by
  obtain ⟨b, hb⟩ := zf_union h a
  obtain ⟨u, hu⟩ := zf_union h b
  refine ⟨u, fun q x y hq hp => ?_⟩
  obtain ⟨s, d, hs, hd, hw⟩ := hp
  have : m d b := (hb d).2 ⟨q, hq, (hw d).2 (Or.inr rfl)⟩
  exact ⟨(hu x).2 ⟨d, this, (hd x).2 (Or.inl rfl)⟩, (hu y).2 ⟨d, this, (hd y).2 (Or.inr rfl)⟩⟩
lemma Z.pow (h : Z V m) (x : V) : ∃ y, ∀ z, m z y ↔ ∀ w, m w z → m w x := by
  have h0 := h Axiom.power ZermeloFraenkel.axiom_of_power_set
  unfold Axiom.power at h0; rw [ev_all] at h0
  have h1 := h0 x; rw [ev_exs] at h1; obtain ⟨y, hy⟩ := h1
  refine ⟨y, fun z => ?_⟩; rw [ev_all] at hy; have hz := hy z
  unfold isSubsetOf at hz
  rw [ev_iff, ev_mem_op, ev_subst, ev_ballMem, tv_bvar, tv_bvar, tv_bvar] at hz
  refine hz.trans (forall_congr' fun w => ?_)
  rw [ev_mem_op, tv_bvar, tv_bvar]
  change m w (exTv.choose _ _ #0) → m w (exTv.choose _ _ #2) ↔ _
  rw [tv_bvar, tv_bvar]; exact Iff.rfl
end

section
variable {V : Type} {m : V → V → Prop} (h : Z V m)
lemma Z.prod (h : Z V m) (a b : V) : ∃ c, ∀ q, m q c ↔ ∃ x y, m x a ∧ m y b ∧ isP m q x y := by
  have := h.ne
  obtain ⟨u, hu⟩ := h.un2 a b
  obtain ⟨p, hp⟩ := h.pow u
  obtain ⟨r, hr⟩ := h.pow p
  refine h.sep' (p := fun q => ∃ x y, m x a ∧ m y b ∧ isP m q x y) (by repeat (first | with_reducible exact Tm.v _ | with_reducible exact Tm.c _ | with_reducible refine Df.pair ?_ ?_ ?_ | with_reducible refine Df.Rl ?_ ?_ ?_ | with_reducible refine Df.mem ?_ ?_ | with_reducible refine Df.eq ?_ ?_ | with_reducible refine Df.and ?_ ?_ | with_reducible refine Df.or ?_ ?_ | with_reducible refine Df.not ?_ | with_reducible refine Df.iff ?_ ?_ | with_reducible refine Df.imp ?_ ?_ | with_reducible refine Df.all ?_ | with_reducible refine Df.ex ?_ | with_reducible refine Df.cst _)) r ?_
  rintro q ⟨x, y, hx, hy, s, d, hs, hd, hw⟩
  rw [hr]; intro w hq; rw [hp]; intro t ht
  rcases (hw w).1 hq with rfl | rfl
  · rw [(hs t).1 ht]; exact (hu x).2 (Or.inl hx)
  · rcases (hd t).1 ht with rfl | rfl
    · exact (hu _).2 (Or.inl hx)
    · exact (hu _).2 (Or.inr hy)
end

lemma Df.of {k} {R S : (Fin k → V) → Prop} (hR : Df m R) (hh : ∀ e, R e ↔ S e) : Df m S := by
  rwa [← funext fun e => propext (hh e)]
section
variable {V : Type} {m : V → V → Prop}
/-- the numbers of a structure -/
def Nn (m : V → V → Prop) (x : V) : Prop := ∀ I, (∀ e, (∀ z, ¬ m z e) → m e I) →
      (∀ x y, m x I → (∀ z, m z y ↔ m z x ∨ z = x) → m y I) → m x I
lemma un_Nn : Un 1 (fun _ m e => Nn m (e 0)) := by
  unfold Nn; repeat (first | with_reducible refine Un.mem _ _ | with_reducible refine Un.eq _ _ | with_reducible refine Un.and ?_ ?_ | with_reducible refine Un.or ?_ ?_ | with_reducible refine Un.not ?_ | with_reducible refine Un.iff ?_ ?_ | with_reducible refine Un.imp ?_ ?_ | with_reducible refine Un.all ?_ | with_reducible refine Un.ex ?_ | with_reducible refine Un.pair _ _ _ | with_reducible refine Un.Rl _ _ _)
lemma Un.nn {k} (i : Fin k) : Un k (fun _ m e => Nn m (e i)) := un_Nn.rw ![i]
lemma Df.nn [Nonempty V] {k} {a : (Fin k → V) → V} (ha : Tm a) : Df m (fun e => Nn m (a e)) := un_Nn.df1 ha

lemma Nn.zero {e : V} (he : ∀ z, ¬ m z e) : Nn m e := fun _ h _ => h e he
lemma Nn.succ {x y : V} (hx : Nn m x) (hy : ∀ z, m z y ↔ m z x ∨ z = x) : Nn m y := fun I h1 h2 => h2 x y (hx I h1 h2) hy

variable (h : Z V m)
lemma Z.ind (h : Z V m) {R : V → Prop} (hR : Df m (fun e : Fin 1 → V => R (e 0))) (h0 : ∀ e, (∀ z, ¬ m z e) → R e)
    (hs : ∀ x y, Nn m x → R x → (∀ z, m z y ↔ m z x ∨ z = x) → R y) {x : V} (hx : Nn m x) : R x := by
  have := h.ne
  have h0' := h Axiom.infinity ZermeloFraenkel.axiom_of_infinity
  have hI : ∃ I, (∀ e, (∀ z, ¬ m z e) → m e I) ∧ (∀ x y, m x I → (∀ z, m z y ↔ m z x ∨ z = x) → m y I) := by
    unfold Axiom.infinity at h0'; rw [ev_exs] at h0'; obtain ⟨I, hI⟩ := h0'
    rw [ev_and, ev_all, ev_ballMem] at hI
    refine ⟨I, fun e he => ?_, fun x y hx hy => ?_⟩
    · have := hI.1 e; rw [ev_imp, ev_isEmpty, ev_mem_op, tv_bvar, tv_bvar] at this; exact this he
    · have := hI.2 x (by rw [tv_bvar]; exact hx)
      rw [ev_all] at this; have := this y
      rw [ev_imp, ev_isSucc, ev_mem_op, tv_bvar, tv_bvar, tv_bvar] at this
      exact this fun z => (hy z).trans or_comm
  obtain ⟨I, hI1, hI2⟩ := hI
  obtain ⟨J, hJ⟩ := h.sep (p := fun z => Nn m z ∧ R z) (Df.and (Df.nn (Tm.v _)) hR) I
  exact ((hJ x).1 (hx J (fun e he => (hJ e).2 ⟨hI1 e he, .zero he, h0 e he⟩) fun x y hx hy =>
    (hJ y).2 ⟨hI2 x y ((hJ x).1 hx).1 hy, ((hJ x).1 hx).2.1.succ hy, hs x y ((hJ x).1 hx).2.1 ((hJ x).1 hx).2.2 hy⟩)).2.2
lemma Z.ntr (h : Z V m) {x : V} (hx : Nn m x) : ∀ y, m y x → Nn m y ∧ ∀ z, m z y → m z x := by
  have := h.ne
  refine h.ind (R := fun x => ∀ y, m y x → Nn m y ∧ ∀ z, m z y → m z x) ?_ (fun e he y hy => (he y hy).elim) ?_ hx
  · repeat first | with_reducible refine Df.nn ?_ | (first | with_reducible exact Tm.v _ | with_reducible exact Tm.c _ | with_reducible refine Df.pair ?_ ?_ ?_ | with_reducible refine Df.Rl ?_ ?_ ?_ | with_reducible refine Df.mem ?_ ?_ | with_reducible refine Df.eq ?_ ?_ | with_reducible refine Df.and ?_ ?_ | with_reducible refine Df.or ?_ ?_ | with_reducible refine Df.not ?_ | with_reducible refine Df.iff ?_ ?_ | with_reducible refine Df.imp ?_ ?_ | with_reducible refine Df.all ?_ | with_reducible refine Df.ex ?_ | with_reducible refine Df.cst _)
  · intro x y hx ih hy z hz
    rcases (hy z).1 hz with h1 | rfl
    · exact ⟨(ih z h1).1, fun u hu => (hy u).2 (Or.inl ((ih z h1).2 u hu))⟩
    · exact ⟨hx, fun u hu => (hy u).2 (Or.inl hu)⟩
/-- strong induction -/
lemma Z.sind (h : Z V m) {R : V → Prop} (hR : Df m (fun e : Fin 1 → V => R (e 0)))
    (hs : ∀ x, Nn m x → (∀ y, m y x → R y) → R x) {x : V} (hx : Nn m x) : R x := by
  have := h.ne
  refine hs x hx (h.ind (R := fun x => ∀ y, m y x → R y) ?_ (fun e he y hy => (he y hy).elim) ?_ hx)
  · repeat first | with_reducible refine hR.sub1 ?_ | (first | with_reducible exact Tm.v _ | with_reducible exact Tm.c _ | with_reducible refine Df.pair ?_ ?_ ?_ | with_reducible refine Df.Rl ?_ ?_ ?_ | with_reducible refine Df.mem ?_ ?_ | with_reducible refine Df.eq ?_ ?_ | with_reducible refine Df.and ?_ ?_ | with_reducible refine Df.or ?_ ?_ | with_reducible refine Df.not ?_ | with_reducible refine Df.iff ?_ ?_ | with_reducible refine Df.imp ?_ ?_ | with_reducible refine Df.all ?_ | with_reducible refine Df.ex ?_ | with_reducible refine Df.cst _)
  · intro x y hx ih hy z hz
    rcases (hy z).1 hz with h1 | rfl
    · exact ih z h1
    · exact hs _ hx ih
end

/- ## Recursion on the numbers of a model -/
/-- `k` is the successor of `j` -/
def sc {V : Type} (m : V → V → Prop) (k j : V) : Prop := ∀ z, m z k ↔ m z j ∨ z = j
/-- the relation that recursion with the start `B` and the step `G` gives -/
def Rc {V : Type} (m : V → V → Prop) (B : V → Prop) (G : V → V → Prop) (n c : V) : Prop :=
  ∃ f, (∀ q, m q f → ∃ k y, isP m q k y ∧ (((∀ z, ¬ m z k) ∧ B y) ∨
    ∃ j z r, sc m k j ∧ G z y ∧ isP m r j z ∧ m r f)) ∧ ∃ q, isP m q n c ∧ m q f

section
variable {V : Type} {m : V → V → Prop} (h : Z V m) {B : V → Prop} {G : V → V → Prop}
lemma sc_inj (h : Z V m) {k j j' : V} (h1 : sc m k j) (h2 : sc m k j') : j = j' := by
  rcases (h2 j).1 ((h1 j).2 (Or.inr rfl)) with e | e
  · rcases (h1 j').1 ((h2 j').2 (Or.inr rfl)) with e' | e'
    · exact absurd e' (no_two_cycle h e)
    · exact e'.symm
  · exact e
lemma Rc.ins (h : Z V m) {f n c : V} (hA : ∀ q, m q f → ∃ k y, isP m q k y ∧ (((∀ z, ¬ m z k) ∧ B y) ∨
    ∃ j z r, sc m k j ∧ G z y ∧ isP m r j z ∧ m r f))
    (hc : ((∀ z, ¬ m z n) ∧ B c) ∨ ∃ j z r, sc m n j ∧ G z c ∧ isP m r j z ∧ m r f) : Rc m B G n c := by
  obtain ⟨p, hp⟩ := h.pex n c
  obtain ⟨f', hf'⟩ := exists_insert h p f
  refine ⟨f', fun q hq => ?_, p, hp, (hf' p).2 (Or.inl rfl)⟩
  rcases (hf' q).1 hq with rfl | hq
  · refine ⟨n, c, hp, hc.imp id ?_⟩
    rintro ⟨j, z, r, h1, h2, h3, h4⟩; exact ⟨j, z, r, h1, h2, h3, (hf' r).2 (Or.inr h4)⟩
  · obtain ⟨k, y, h1, h2⟩ := hA q hq
    refine ⟨k, y, h1, h2.imp id ?_⟩
    rintro ⟨j, z, r, h1, h2, h3, h4⟩; exact ⟨j, z, r, h1, h2, h3, (hf' r).2 (Or.inr h4)⟩
lemma Rc.zero (h : Z V m) {e c : V} (he : ∀ z, ¬ m z e) (hc : B c) : Rc m B G e c := by
  obtain ⟨o, ho⟩ := zf_empty h
  exact Rc.ins h (f := o) (fun p hp => absurd hp (ho p)) (Or.inl ⟨he, hc⟩)
lemma Rc.succ (h : Z V m) {n n' c d : V} (h1 : Rc m B G n c) (hs : sc m n' n) (hg : G c d) : Rc m B G n' d := by
  obtain ⟨f, hA, p, hp, hpf⟩ := h1
  exact Rc.ins h hA (Or.inr ⟨n, c, p, hs, hg, hp, hpf⟩)
lemma Rc.inv (h : Z V m) {n c : V} (h1 : Rc m B G n c) : ((∀ z, ¬ m z n) ∧ B c) ∨ ∃ j z, sc m n j ∧ G z c ∧ Rc m B G j z := by
  obtain ⟨f, hA, p, hp, hpf⟩ := h1
  obtain ⟨k, y, h1, h2⟩ := hA p hpf
  obtain ⟨rfl, rfl⟩ := h.pinj hp h1
  refine h2.imp id ?_
  rintro ⟨j, z, r, h3, h4, h5, h6⟩; exact ⟨j, z, h3, h4, f, hA, r, h5, h6⟩
lemma Z.rc (h : Z V m) (dB : Df m (fun e : Fin 1 → V => B (e 0))) (dG : Df m (fun e : Fin 2 → V => G (e 0) (e 1)))
    (hB : ∃ c, Nn m c ∧ B c ∧ ∀ c', B c' → c' = c)
    (hG : ∀ z, Nn m z → ∃ c, Nn m c ∧ G z c ∧ ∀ c', G z c' → c' = c) {n : V} (hn : Nn m n) :
    ∃ c, Nn m c ∧ Rc m B G n c ∧ ∀ c', Rc m B G n c' → c' = c := by
  have := h.ne
  refine h.ind (R := fun n => ∃ c, Nn m c ∧ Rc m B G n c ∧ ∀ c', Rc m B G n c' → c' = c) ?_ ?_ ?_ hn
  · unfold Rc sc
    repeat first | with_reducible refine Df.nn ?_ | with_reducible refine dB.sub1 ?_ | with_reducible refine dG.sub2 ?_ ?_ | (first | with_reducible exact Tm.v _ | with_reducible exact Tm.c _ | with_reducible refine Df.pair ?_ ?_ ?_ | with_reducible refine Df.Rl ?_ ?_ ?_ | with_reducible refine Df.mem ?_ ?_ | with_reducible refine Df.eq ?_ ?_ | with_reducible refine Df.and ?_ ?_ | with_reducible refine Df.or ?_ ?_ | with_reducible refine Df.not ?_ | with_reducible refine Df.iff ?_ ?_ | with_reducible refine Df.imp ?_ ?_ | with_reducible refine Df.all ?_ | with_reducible refine Df.ex ?_ | with_reducible refine Df.cst _)
  · intro e he
    obtain ⟨c, h1, h2, h3⟩ := hB
    refine ⟨c, h1, Rc.zero h he h2, fun c' h4 => ?_⟩
    rcases Rc.inv h h4 with h5 | ⟨j, z, h5, -⟩
    · exact h3 _ h5.2
    · exact (he j ((h5 j).2 (Or.inr rfl))).elim
  · rintro x y hx ⟨c, h1, h2, h3⟩ hy
    obtain ⟨d, h4, h5, h6⟩ := hG c h1
    refine ⟨d, h4, h2.succ h hy h5, fun d' h7 => ?_⟩
    rcases Rc.inv h h7 with h8 | ⟨j, z, h8, h9, h10⟩
    · exact (h8.1 x ((hy x).2 (Or.inr rfl))).elim
    · obtain rfl := sc_inj h hy h8
      obtain rfl := h3 _ h10
      exact h6 _ h9
end

/-- the graph of addition -/
def aG {V : Type} (m : V → V → Prop) (p n c : V) : Prop := Rc m (fun y => y = p) (fun z y => sc m y z) n c
/-- the graph of multiplication -/
def mG {V : Type} (m : V → V → Prop) (p n c : V) : Prop :=
  Rc m (fun y => ∀ z, ¬ m z y) (fun z y => aG m z p y) n c
lemma un_aG : Un 3 (fun _ m e => aG m (e 0) (e 1) (e 2)) := by
  unfold aG Rc sc; repeat (first | with_reducible refine Un.mem _ _ | with_reducible refine Un.eq _ _ | with_reducible refine Un.and ?_ ?_ | with_reducible refine Un.or ?_ ?_ | with_reducible refine Un.not ?_ | with_reducible refine Un.iff ?_ ?_ | with_reducible refine Un.imp ?_ ?_ | with_reducible refine Un.all ?_ | with_reducible refine Un.ex ?_ | with_reducible refine Un.pair _ _ _ | with_reducible refine Un.Rl _ _ _)
lemma un_mG : Un 3 (fun _ m e => mG m (e 0) (e 1) (e 2)) := by
  have ih : ∀ {n : ℕ} (i j l : Fin n), Un n (fun _ m e => aG m (e i) (e j) (e l)) := fun i j l => un_aG.rw ![i, j, l]
  unfold mG Rc sc; repeat first | with_reducible exact ih _ _ _ | (first | with_reducible refine Un.mem _ _ | with_reducible refine Un.eq _ _ | with_reducible refine Un.and ?_ ?_ | with_reducible refine Un.or ?_ ?_ | with_reducible refine Un.not ?_ | with_reducible refine Un.iff ?_ ?_ | with_reducible refine Un.imp ?_ ?_ | with_reducible refine Un.all ?_ | with_reducible refine Un.ex ?_ | with_reducible refine Un.pair _ _ _ | with_reducible refine Un.Rl _ _ _)

/-- the numbers of a structure, as a type -/
abbrev Wn {V : Type} (m : V → V → Prop) : Type := {x // Nn m x}

section
variable {V : Type} {m : V → V → Prop} (h : Z V m)
lemma Z.scx (h : Z V m) (x : V) : ∃ y, sc m y x := by
  obtain ⟨y, hy⟩ := exists_succ h x
  exact ⟨y, fun z => (hy z).trans or_comm⟩
lemma sc_uniq (h : Z V m) {x y y' : V} (h1 : sc m y x) (h2 : sc m y' x) : y' = y := h.ext fun z => (h2 z).trans (h1 z).symm
lemma Z.adx (h : Z V m) (p n : Wn m) : ∃ c, Nn m c ∧ aG m p.1 n.1 c ∧ ∀ c', aG m p.1 n.1 c' → c' = c := by
  have := h.ne
  refine h.rc (B := fun y => y = p.1) (G := fun z y => sc m y z) (Df.eq (Tm.v _) (Tm.c _)) (by unfold sc; repeat (first | with_reducible exact Tm.v _ | with_reducible exact Tm.c _ | with_reducible refine Df.pair ?_ ?_ ?_ | with_reducible refine Df.Rl ?_ ?_ ?_ | with_reducible refine Df.mem ?_ ?_ | with_reducible refine Df.eq ?_ ?_ | with_reducible refine Df.and ?_ ?_ | with_reducible refine Df.or ?_ ?_ | with_reducible refine Df.not ?_ | with_reducible refine Df.iff ?_ ?_ | with_reducible refine Df.imp ?_ ?_ | with_reducible refine Df.all ?_ | with_reducible refine Df.ex ?_ | with_reducible refine Df.cst _)) ⟨p.1, p.2, rfl, fun _ h => h⟩ (fun z hz => ?_) n.2
  obtain ⟨y, hy⟩ := h.scx z
  exact ⟨y, hz.succ hy, hy, fun c' h1 => sc_uniq h hy h1⟩
noncomputable def zo : Wn m := ⟨(zf_empty h).choose, .zero (zf_empty h).choose_spec⟩
noncomputable def zs (x : Wn m) : Wn m := ⟨(h.scx x.1).choose, x.2.succ (h.scx x.1).choose_spec⟩
noncomputable def zadd (p n : Wn m) : Wn m := ⟨(h.adx p n).choose, (h.adx p n).choose_spec.1⟩
lemma Z.mdx (h : Z V m) (p n : Wn m) : ∃ c, Nn m c ∧ mG m p.1 n.1 c ∧ ∀ c', mG m p.1 n.1 c' → c' = c := by
  have := h.ne
  refine h.rc (B := fun y => ∀ z, ¬ m z y) (G := fun z y => aG m z p.1 y) (by repeat (first | with_reducible exact Tm.v _ | with_reducible exact Tm.c _ | with_reducible refine Df.pair ?_ ?_ ?_ | with_reducible refine Df.Rl ?_ ?_ ?_ | with_reducible refine Df.mem ?_ ?_ | with_reducible refine Df.eq ?_ ?_ | with_reducible refine Df.and ?_ ?_ | with_reducible refine Df.or ?_ ?_ | with_reducible refine Df.not ?_ | with_reducible refine Df.iff ?_ ?_ | with_reducible refine Df.imp ?_ ?_ | with_reducible refine Df.all ?_ | with_reducible refine Df.ex ?_ | with_reducible refine Df.cst _)) (un_aG.df3 (p := fun _ m => aG m) (Tm.v _) (Tm.c _) (Tm.v _)) ⟨(zo h).1, (zo h).2, (zf_empty h).choose_spec, fun c' h1 => ?_⟩
    (fun z hz => h.adx ⟨z, hz⟩ p) n.2
  exact h.ext fun z => iff_of_false (h1 z) ((zf_empty h).choose_spec z)
noncomputable def zmul (p n : Wn m) : Wn m := ⟨(h.mdx p n).choose, (h.mdx p n).choose_spec.1⟩

lemma zo_iff (x : Wn m) : x = zo h ↔ ∀ z, ¬ m z x.1 :=
  ⟨fun e => e ▸ (zf_empty h).choose_spec, fun h1 => Subtype.ext (h.ext fun z => iff_of_false (h1 z) ((zf_empty h).choose_spec z))⟩
lemma zs_iff (y x : Wn m) : y = zs h x ↔ sc m y.1 x.1 :=
  ⟨fun e => e ▸ (h.scx x.1).choose_spec, fun h1 => Subtype.ext (sc_uniq h (h.scx x.1).choose_spec h1)⟩
lemma zadd_iff (c p n : Wn m) : c = zadd h p n ↔ aG m p.1 n.1 c.1 :=
  ⟨fun e => e ▸ (h.adx p n).choose_spec.2.1, fun h1 => Subtype.ext ((h.adx p n).choose_spec.2.2 _ h1)⟩
lemma zmul_iff (c p n : Wn m) : c = zmul h p n ↔ mG m p.1 n.1 c.1 :=
  ⟨fun e => e ▸ (h.mdx p n).choose_spec.2.1, fun h1 => Subtype.ext ((h.mdx p n).choose_spec.2.2 _ h1)⟩

lemma zadd_o (p : Wn m) : zadd h p (zo h) = p := ((zadd_iff h _ _ _).2 (Rc.zero h ((zo_iff h _).1 rfl) rfl)).symm
lemma zadd_s (p n : Wn m) : zadd h p (zs h n) = zs h (zadd h p n) :=
  ((zadd_iff h _ _ _).2 (Rc.succ h ((zadd_iff h _ _ _).1 rfl) ((zs_iff h _ _).1 rfl) ((zs_iff h _ _).1 rfl))).symm
lemma zmul_o (p : Wn m) : zmul h p (zo h) = zo h := ((zmul_iff h _ _ _).2 (Rc.zero h ((zo_iff h _).1 rfl) ((zo_iff h _).1 rfl))).symm
lemma zmul_s (p n : Wn m) : zmul h p (zs h n) = zadd h (zmul h p n) p :=
  ((zmul_iff h _ _ _).2 (Rc.succ h ((zmul_iff h _ _ _).1 rfl) ((zs_iff h _ _).1 rfl) ((zadd_iff h _ _ _).1 rfl))).symm
lemma zs_inj {x y : Wn m} (e : zs h x = zs h y) : x = y :=
  Subtype.ext (sc_inj h ((zs_iff h _ _).1 rfl) ((zs_iff h _ _).1 e))
lemma lt_o (x : Wn m) : ¬ m x.1 (zo h).1 := (zo_iff h _).1 rfl x.1
lemma lt_s (x z : Wn m) : m z.1 (zs h x).1 ↔ m z.1 x.1 ∨ z = x :=
  ((zs_iff h _ _).1 rfl z.1).trans (or_congr Iff.rfl Subtype.ext_iff.symm)
end

/- ## Uniform definability on the numbers -/
/-- a relation on the numbers with one definition for all models -/
def UW (k : ℕ) (R : ∀ (V : Type) (m : V → V → Prop) (_ : Z V m), (Fin k → Wn m) → Prop) : Prop :=
  ∃ φ : SetTheorySemisentence k, ∀ V m h (e : Fin k → Wn m), exEv.choose m (fun i => (e i).1) Empty.elim φ ↔ R V m h e
/-- a function on the numbers with one definition for all models -/
def UF (k : ℕ) (t : ∀ (V : Type) (m : V → V → Prop) (_ : Z V m), (Fin k → Wn m) → Wn m) : Prop :=
  UW (k + 1) (fun V m h e => e 0 = t V m h (fun i => e i.succ))

lemma UW.of {k R S} (h : UW k R) (he : ∀ V m h e, R V m h e ↔ S V m h e) : UW k S := by
  obtain ⟨a, ha⟩ := h; exact ⟨a, fun V m h e => (ha V m h e).trans (he V m h e)⟩
lemma UW.un {k R} (h : Un k R) : UW k (fun V m _ e => R V m (fun i => (e i).1)) := by
  obtain ⟨a, ha⟩ := h; exact ⟨a, fun V m h e => ha V m _⟩
lemma UW.and {k R S} (h1 : UW k R) (h2 : UW k S) : UW k (fun V m h e => R V m h e ∧ S V m h e) := by
  obtain ⟨a, ha⟩ := h1; obtain ⟨b, hb⟩ := h2
  exact ⟨a ⋏ b, fun V m h e => by rw [ev_and, ha V m h, hb V m h]⟩
lemma UW.not {k R} (h1 : UW k R) : UW k (fun V m h e => ¬ R V m h e) := by
  obtain ⟨a, ha⟩ := h1
  exact ⟨∼a, fun V m h e => by rw [ev_neg, ha V m h]⟩
lemma UW.or {k R S} (h1 : UW k R) (h2 : UW k S) : UW k (fun V m h e => R V m h e ∨ S V m h e) :=
  (h1.not.and h2.not).not.of fun _ _ _ _ => by tauto
lemma UW.imp {k R S} (h1 : UW k R) (h2 : UW k S) : UW k (fun V m h e => R V m h e → S V m h e) :=
  (h1.and h2.not).not.of fun _ _ _ _ => by tauto
lemma UW.iff {k R S} (h1 : UW k R) (h2 : UW k S) : UW k (fun V m h e => R V m h e ↔ S V m h e) :=
  ((h1.imp h2).and (h2.imp h1)).of fun _ _ _ _ => by tauto
lemma UW.ex {k} {R : ∀ (V : Type) (m : V → V → Prop) (_ : Z V m), Wn m → (Fin k → Wn m) → Prop}
    (h : UW (k + 1) (fun V m h e => R V m h (e 0) (fun i => e i.succ))) :
    UW k (fun V m h e => ∃ d, R V m h d e) := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := Un.nn (0 : Fin (k + 1))
  refine ⟨∃¹ (b ⋏ a), fun V m h e => ?_⟩
  rw [ev_exs]
  have key : ∀ d : Wn m, exEv.choose m (d.1 :> fun i => (e i).1) Empty.elim a ↔ R V m h d e := fun d => by
    refine Iff.trans ?_ (ha V m h (d :> e))
    exact ev_congr m a (funext fun i => by cases i using Fin.cases <;> rfl) rfl
  constructor
  · rintro ⟨d, hd⟩; rw [ev_and, hb] at hd; exact ⟨⟨d, hd.1⟩, (key ⟨d, hd.1⟩).1 hd.2⟩
  · rintro ⟨d, hd⟩; refine ⟨d.1, ?_⟩; rw [ev_and, hb]; exact ⟨d.2, (key d).2 hd⟩
lemma UW.all {k} {R : ∀ (V : Type) (m : V → V → Prop) (_ : Z V m), Wn m → (Fin k → Wn m) → Prop}
    (h : UW (k + 1) (fun V m h e => R V m h (e 0) (fun i => e i.succ))) :
    UW k (fun V m h e => ∀ d, R V m h d e) :=
  (UW.ex (R := fun V m h d e => ¬ R V m h d e) h.not).not.of fun _ _ _ _ => by push Not; rfl
lemma UW.rw {k n} {R} (h : UW n R) (s : Fin n → Fin k) : UW k (fun V m h e => R V m h (fun i => e (s i))) := by
  obtain ⟨a, ha⟩ := h
  exact ⟨a ⇜ (fun i => #(s i)), fun V m h e => by
    refine (ev_subst _ _ _ _ _).trans (Iff.trans ?_ (ha _ _ _ _)); exact ev_congr m a (funext fun i => tv_bvar _ _ _) rfl⟩

lemma UF.v {k} (i : Fin k) : UF k (fun _ _ _ e => e i) :=
  (UW.un (Un.eq 0 i.succ)).of fun _ _ _ _ => Subtype.ext_iff.symm
/-- a relation of one term -/
lemma UW.s1 {k} {R : ∀ (V : Type) (m : V → V → Prop) (_ : Z V m), Wn m → Prop} {a}
    (hR : UW 1 (fun V m h e => R V m h (e 0))) (ha : UF k a) : UW k (fun V m h e => R V m h (a V m h e)) :=
  (UW.ex (R := fun V m h x e => x = a V m h e ∧ R V m h x) (UW.and ha (hR.rw ![0]))).of
    fun _ _ _ _ => ⟨fun ⟨_, h1, h2⟩ => h1 ▸ h2, fun h => ⟨_, rfl, h⟩⟩
/-- a relation of a variable and a term -/
lemma UW.s1' {k} {R : ∀ (V : Type) (m : V → V → Prop) (_ : Z V m), Wn m → (Fin k → Wn m) → Prop} {a}
    (hR : UW (k + 1) (fun V m h e => R V m h (e 0) (fun i => e i.succ))) (ha : UF k a) :
    UW k (fun V m h e => R V m h (a V m h e) e) :=
  (UW.ex (R := fun V m h x e => x = a V m h e ∧ R V m h x e) (UW.and ha hR)).of
    fun _ _ _ _ => ⟨fun ⟨_, h1, h2⟩ => h1 ▸ h2, fun h => ⟨_, rfl, h⟩⟩
lemma UF.wk {k a} (ha : UF k a) : UF (k + 1) (fun V m h e => a V m h (fun i => e i.succ)) :=
  UW.rw ha (Fin.cons 0 fun i => i.succ.succ)
lemma UW.s2 {k} {R : ∀ (V : Type) (m : V → V → Prop) (_ : Z V m), Wn m → Wn m → Prop} {a b}
    (hR : UW 2 (fun V m h e => R V m h (e 0) (e 1))) (ha : UF k a) (hb : UF k b) :
    UW k (fun V m h e => R V m h (a V m h e) (b V m h e)) :=
  UW.s1' (R := fun V m h x e => R V m h x (b V m h e))
    (UW.s1' (R := fun V m h y e => R V m h (e 0) y) (hR.rw ![1, 0]) hb.wk) ha
lemma UW.eq {k a b} (ha : UF k a) (hb : UF k b) : UW k (fun V m h e => a V m h e = b V m h e) :=
  UW.s2 (R := fun _ _ _ x y => x = y) (UF.v (k := 1) 0) ha hb
lemma UW.mem {k a b} (ha : UF k a) (hb : UF k b) : UW k (fun V m h e => m (a V m h e).1 (b V m h e).1) :=
  UW.s2 (R := fun _ m _ x y => m x.1 y.1) (UW.un (Un.mem 0 1)) ha hb
lemma UF.f1 {k} {f : ∀ (V : Type) (m : V → V → Prop) (_ : Z V m), Wn m → Wn m} {a}
    (hf : UW 2 (fun V m h e => e 0 = f V m h (e 1))) (ha : UF k a) : UF k (fun V m h e => f V m h (a V m h e)) :=
  UW.s2 (R := fun V m h x y => x = f V m h y) hf (UF.v 0) ha.wk
lemma UF.f2 {k} {f : ∀ (V : Type) (m : V → V → Prop) (_ : Z V m), Wn m → Wn m → Wn m} {a b}
    (hf : UW 3 (fun V m h e => e 0 = f V m h (e 1) (e 2))) (ha : UF k a) (hb : UF k b) :
    UF k (fun V m h e => f V m h (a V m h e) (b V m h e)) :=
  UW.s1' (R := fun V m h x e => e 0 = f V m h x (b V m h fun i => e i.succ))
    (UW.s1' (R := fun V m h y e => e 1 = f V m h (e 0) y) (hf.rw ![2, 1, 0]) hb.wk.wk) ha.wk
lemma UF.zo {k} : UF k (fun _ _ h _ => zo h) :=
  (UW.un (R := fun _ m e => ∀ z, ¬ m z (e 0)) (by repeat (first | with_reducible refine Un.mem _ _ | with_reducible refine Un.eq _ _ | with_reducible refine Un.and ?_ ?_ | with_reducible refine Un.or ?_ ?_ | with_reducible refine Un.not ?_ | with_reducible refine Un.iff ?_ ?_ | with_reducible refine Un.imp ?_ ?_ | with_reducible refine Un.all ?_ | with_reducible refine Un.ex ?_ | with_reducible refine Un.pair _ _ _ | with_reducible refine Un.Rl _ _ _))).of fun _ _ h _ => (zo_iff h _).symm
lemma UF.zs {k a} (ha : UF k a) : UF k (fun V m h e => zs h (a V m h e)) :=
  UF.f1 (f := fun _ _ h => RegArithmetic.zs h) ((UW.un (R := fun _ m e => sc m (e 0) (e 1)) (by unfold sc; repeat (first | with_reducible refine Un.mem _ _ | with_reducible refine Un.eq _ _ | with_reducible refine Un.and ?_ ?_ | with_reducible refine Un.or ?_ ?_ | with_reducible refine Un.not ?_ | with_reducible refine Un.iff ?_ ?_ | with_reducible refine Un.imp ?_ ?_ | with_reducible refine Un.all ?_ | with_reducible refine Un.ex ?_ | with_reducible refine Un.pair _ _ _ | with_reducible refine Un.Rl _ _ _))).of fun _ _ h _ => (zs_iff h _ _).symm) ha
lemma UF.zadd {k a b} (ha : UF k a) (hb : UF k b) : UF k (fun V m h e => zadd h (a V m h e) (b V m h e)) :=
  UF.f2 (f := fun _ _ h => RegArithmetic.zadd h) ((UW.un (un_aG.rw ![1, 2, 0])).of fun _ _ h _ => (zadd_iff h _ _ _).symm) ha hb
lemma UF.zmul {k a b} (ha : UF k a) (hb : UF k b) : UF k (fun V m h e => zmul h (a V m h e) (b V m h e)) :=
  UF.f2 (f := fun _ _ h => RegArithmetic.zmul h) ((UW.un (un_mG.rw ![1, 2, 0])).of fun _ _ h _ => (zmul_iff h _ _ _).symm) ha hb
lemma UF.ite {k R a b} {i : ∀ V m h e, Decidable (R V m h e)} (hR : UW k R) (ha : UF k a) (hb : UF k b) :
    UF k (fun V m h e => if R V m h e then a V m h e else b V m h e) :=
  UW.of (((hR.rw Fin.succ).and ha).or ((hR.rw Fin.succ).not.and hb)) fun V m h e => by
    dsimp only; split_ifs with h1 <;> simp [h1]

/-- induction on the numbers of a model -/
lemma UW.ind {k R} (hR : UW (k + 1) R) {V : Type} {m : V → V → Prop} (h : Z V m) (e : Fin k → Wn m)
    (h0 : R V m h (RegArithmetic.zo h :> e)) (hs : ∀ x, R V m h (x :> e) → R V m h (RegArithmetic.zs h x :> e)) (x : Wn m) : R V m h (x :> e) := by
  have := h.ne
  obtain ⟨a, ha⟩ := hR
  have key : ∀ d : Wn m, exEv.choose m (d.1 :> fun i => (e i).1) Empty.elim a ↔ R V m h (d :> e) := fun d => by
    refine Iff.trans ?_ (ha V m h (d :> e))
    exact ev_congr m a (funext fun i => by cases i using Fin.cases <;> rfl) rfl
  refine (key x).1 (h.ind (R := fun x => exEv.choose m (x :> fun i => (e i).1) Empty.elim a) ?_ ?_ ?_ x.2)
  · refine (Un.df (m := m) (R := fun _ m e => exEv.choose m e Empty.elim a) ⟨a, fun _ _ _ => Iff.rfl⟩
      (Fin.cons (fun e => e 0) fun i _ => (e i).1) (fun i => ?_)).of fun e => ev_congr m a (funext fun i => ?_) rfl
    · cases i using Fin.cases
      · exact Tm.v _
      · exact Tm.c _
    · cases i using Fin.cases <;> rfl
  · intro z hz
    obtain rfl : z = (RegArithmetic.zo h).1 := congrArg Subtype.val ((zo_iff h ⟨z, .zero hz⟩).2 hz)
    exact (key _).2 h0
  · intro x y hx h1 hy
    obtain rfl : y = (RegArithmetic.zs h ⟨x, hx⟩).1 := congrArg Subtype.val ((zs_iff h ⟨y, hx.succ hy⟩ ⟨x, hx⟩).2 hy)
    exact (key _).2 (hs ⟨x, hx⟩ ((key ⟨x, hx⟩).1 h1))

/- ## Cantor pairing in a semiring with an order from induction -/
section
variable {A : Type} [CommSemiring A] {lt : A → A → Prop}
/-- the algebraic facts that the induction gives -/
structure Ar (A : Type) [CommSemiring A] (lt : A → A → Prop) : Prop where
  z0 : ∀ x, ¬ lt x 0
  ls : ∀ x z, lt z (x + 1) ↔ lt z x ∨ z = x
  tr : ∀ x y z, lt x y → lt y z → lt x z
  cs : ∀ x : A, x = 0 ∨ ∃ y, x = y + 1
  ca : ∀ a b c : A, a + c = b + c → a = b
  la : ∀ a d, lt a (a + d + 1)
  tt : ∀ x y : A, (∃ d, y = x + d) ∨ ∃ d, x = y + d + 1
  ev : ∀ n : A, ∃ t, 2 * t = n * (n + 1)

variable (H : Ar A lt)
lemma Ar.ne (H : Ar A lt) (d : A) : d + 1 ≠ 0 := fun e => H.z0 d (e ▸ (H.ls d d).2 (Or.inr rfl))
lemma Ar.ca' (H : Ar A lt) {a b c : A} (h : c + a = c + b) : a = b := H.ca a b c (by rw [add_comm a, add_comm b, h])
lemma Ar.az (H : Ar A lt) {a b : A} (h : a + b = 0) : a = 0 ∧ b = 0 := by
  rcases H.cs b with rfl | ⟨c, rfl⟩
  · exact ⟨by simpa using h, rfl⟩
  · exact (H.ne (a + c) (by rw [← h]; ring)).elim
lemma Ar.two (H : Ar A lt) {x y : A} (h : 2 * x = 2 * y) : x = y := by
  have key : ∀ x d : A, 2 * x ≠ 2 * (x + d + 1) := fun x d e =>
    H.ne (2 * d + 1) (H.ca' (c := 2 * x) ((by ring : 2 * x + ((2 * d + 1) + 1) = 2 * (x + d + 1)).trans (e.symm.trans (add_zero _).symm)))
  rcases H.tt x y with ⟨d, rfl⟩ | ⟨d, rfl⟩
  · rcases H.cs d with rfl | ⟨e, rfl⟩
    · rw [add_zero]
    · exact (key x e (by rw [h]; ring)).elim
  · exact (key y d h.symm).elim
lemma Ar.le (H : Ar A lt) {x y : A} (d : A) (h : y = x + d) : x = y ∨ lt x y := by
  subst h
  rcases H.cs d with rfl | ⟨e, rfl⟩
  · left; rw [add_zero]
  · right; have := H.la x e; rwa [show x + (e + 1) = x + e + 1 by ring]
lemma Ar.pr (H : Ar A lt) (a b : A) : ∃ c, 2 * c = (a + b) * (a + b + 1) + 2 * b := by
  obtain ⟨t, ht⟩ := H.ev (a + b)
  exact ⟨t + b, by rw [mul_add, ht]⟩
/-- a pair code is not smaller than the sum of its parts plus nothing -/
lemma Ar.tri (H : Ar A lt) (n : A) : ∃ t, 2 * (n + t) = n * (n + 1) := by
  rcases H.cs n with rfl | ⟨k, rfl⟩
  · exact ⟨0, by ring⟩
  · obtain ⟨t, ht⟩ := H.ev k
    refine ⟨t, ?_⟩
    rw [mul_add, ht]; ring
variable {P : A → A → A} (hP : ∀ a b, 2 * P a b = (a + b) * (a + b + 1) + 2 * b)
lemma Ar.pge (H : Ar A lt) (hP : ∀ a b, 2 * P a b = (a + b) * (a + b + 1) + 2 * b) (a b : A) : ∃ t, P a b = a + b + t + b := by
  obtain ⟨t, ht⟩ := H.tri (a + b)
  exact ⟨t, H.two (by rw [hP, ← ht]; ring)⟩
lemma Ar.p2 (H : Ar A lt) (hP : ∀ a b, 2 * P a b = (a + b) * (a + b + 1) + 2 * b) (a b : A) : b = P a b ∨ lt b (P a b) := by
  obtain ⟨t, ht⟩ := H.pge hP a b
  exact H.le (a + b + t) (by rw [ht]; ring)
lemma Ar.ps (H : Ar A lt) (hP : ∀ a b, 2 * P a b = (a + b) * (a + b + 1) + 2 * b) {z a b : A} (h : P a b = z) : ∃ a' b', P a' b' = z + 1 := by
  subst h
  rcases H.cs a with rfl | ⟨c, rfl⟩
  · exact ⟨b + 1, 0, H.two (by rw [mul_add, hP, hP]; ring)⟩
  · exact ⟨c, b + 1, H.two (by rw [mul_add, hP, hP]; ring)⟩
lemma Ar.p0 (H : Ar A lt) (hP : ∀ a b, 2 * P a b = (a + b) * (a + b + 1) + 2 * b) : P 0 0 = 0 := H.two (by rw [hP]; ring)
end

/- ## The semiring of the numbers of a model -/
section
variable {V : Type} {m : V → V → Prop} (h : Z V m)
lemma zo_add (x : Wn m) : zadd h (zo h) x = x :=
  UW.ind (k := 0) (R := fun V m h e => zadd h (zo h) (e 0) = e 0) (by repeat (first | with_reducible refine UF.v _ | with_reducible refine UF.zo | with_reducible refine UF.zs ?_ | with_reducible refine UF.zadd ?_ ?_ | with_reducible refine UF.zmul ?_ ?_ | with_reducible refine UW.and ?_ ?_ | with_reducible refine UW.or ?_ ?_ | with_reducible refine UW.not ?_ | with_reducible refine UW.imp ?_ ?_ | with_reducible refine UW.iff ?_ ?_ | with_reducible refine UW.all ?_ | with_reducible refine UW.ex ?_ | with_reducible refine UW.mem ?_ ?_ | with_reducible refine UW.eq ?_ ?_)) h ![]
    (zadd_o h _) (fun x ih => (zadd_s h _ _).trans (congrArg (zs h) ih)) x
lemma zs_add (x y : Wn m) : zadd h (zs h x) y = zs h (zadd h x y) :=
  UW.ind (k := 1) (R := fun V m h e => zadd h (zs h (e 1)) (e 0) = zs h (zadd h (e 1) (e 0))) (by repeat (first | with_reducible refine UF.v _ | with_reducible refine UF.zo | with_reducible refine UF.zs ?_ | with_reducible refine UF.zadd ?_ ?_ | with_reducible refine UF.zmul ?_ ?_ | with_reducible refine UW.and ?_ ?_ | with_reducible refine UW.or ?_ ?_ | with_reducible refine UW.not ?_ | with_reducible refine UW.imp ?_ ?_ | with_reducible refine UW.iff ?_ ?_ | with_reducible refine UW.all ?_ | with_reducible refine UW.ex ?_ | with_reducible refine UW.mem ?_ ?_ | with_reducible refine UW.eq ?_ ?_)) h ![x]
    ((zadd_o h _).trans (congrArg (zs h) (zadd_o h _).symm))
    (fun y ih => (zadd_s h _ _).trans (congrArg (zs h) (Eq.trans ih (zadd_s h _ _).symm))) y
lemma zadd_comm (x y : Wn m) : zadd h x y = zadd h y x :=
  UW.ind (k := 1) (R := fun V m h e => zadd h (e 1) (e 0) = zadd h (e 0) (e 1)) (by repeat (first | with_reducible refine UF.v _ | with_reducible refine UF.zo | with_reducible refine UF.zs ?_ | with_reducible refine UF.zadd ?_ ?_ | with_reducible refine UF.zmul ?_ ?_ | with_reducible refine UW.and ?_ ?_ | with_reducible refine UW.or ?_ ?_ | with_reducible refine UW.not ?_ | with_reducible refine UW.imp ?_ ?_ | with_reducible refine UW.iff ?_ ?_ | with_reducible refine UW.all ?_ | with_reducible refine UW.ex ?_ | with_reducible refine UW.mem ?_ ?_ | with_reducible refine UW.eq ?_ ?_)) h ![x]
    ((zadd_o h _).trans (zo_add h _).symm)
    (fun y ih => (zadd_s h _ _).trans ((congrArg (zs h) ih).trans (zs_add h _ _).symm)) y
lemma zadd_assoc (x y z : Wn m) : zadd h (zadd h x y) z = zadd h x (zadd h y z) :=
  UW.ind (k := 2) (R := fun V m h e => zadd h (zadd h (e 1) (e 2)) (e 0) = zadd h (e 1) (zadd h (e 2) (e 0)))
    (by repeat (first | with_reducible refine UF.v _ | with_reducible refine UF.zo | with_reducible refine UF.zs ?_ | with_reducible refine UF.zadd ?_ ?_ | with_reducible refine UF.zmul ?_ ?_ | with_reducible refine UW.and ?_ ?_ | with_reducible refine UW.or ?_ ?_ | with_reducible refine UW.not ?_ | with_reducible refine UW.imp ?_ ?_ | with_reducible refine UW.iff ?_ ?_ | with_reducible refine UW.all ?_ | with_reducible refine UW.ex ?_ | with_reducible refine UW.mem ?_ ?_ | with_reducible refine UW.eq ?_ ?_)) h ![x, y]
    ((zadd_o h _).trans (congrArg (zadd h x) (zadd_o h y).symm))
    (fun z ih => by
      change zadd h (zadd h x y) (zs h z) = zadd h x (zadd h y (zs h z))
      rw [zadd_s, zadd_s, zadd_s]; exact congrArg (zs h) ih) z
lemma zo_mul (x : Wn m) : zmul h (zo h) x = zo h :=
  UW.ind (k := 0) (R := fun V m h e => zmul h (zo h) (e 0) = zo h) (by repeat (first | with_reducible refine UF.v _ | with_reducible refine UF.zo | with_reducible refine UF.zs ?_ | with_reducible refine UF.zadd ?_ ?_ | with_reducible refine UF.zmul ?_ ?_ | with_reducible refine UW.and ?_ ?_ | with_reducible refine UW.or ?_ ?_ | with_reducible refine UW.not ?_ | with_reducible refine UW.imp ?_ ?_ | with_reducible refine UW.iff ?_ ?_ | with_reducible refine UW.all ?_ | with_reducible refine UW.ex ?_ | with_reducible refine UW.mem ?_ ?_ | with_reducible refine UW.eq ?_ ?_)) h ![]
    (zmul_o h _) (fun x ih => by
      change zmul h (zo h) (zs h x) = zo h
      rw [zmul_s, zadd_o]; exact ih) x
lemma zmul_add (a b c : Wn m) : zmul h a (zadd h b c) = zadd h (zmul h a b) (zmul h a c) :=
  UW.ind (k := 2) (R := fun V m h e => zmul h (e 1) (zadd h (e 2) (e 0)) = zadd h (zmul h (e 1) (e 2)) (zmul h (e 1) (e 0)))
    (by repeat (first | with_reducible refine UF.v _ | with_reducible refine UF.zo | with_reducible refine UF.zs ?_ | with_reducible refine UF.zadd ?_ ?_ | with_reducible refine UF.zmul ?_ ?_ | with_reducible refine UW.and ?_ ?_ | with_reducible refine UW.or ?_ ?_ | with_reducible refine UW.not ?_ | with_reducible refine UW.imp ?_ ?_ | with_reducible refine UW.iff ?_ ?_ | with_reducible refine UW.all ?_ | with_reducible refine UW.ex ?_ | with_reducible refine UW.mem ?_ ?_ | with_reducible refine UW.eq ?_ ?_)) h ![a, b]
    (by change zmul h a (zadd h b (zo h)) = zadd h (zmul h a b) (zmul h a (zo h)); rw [zadd_o, zmul_o, zadd_o])
    (fun c ih => by
      change zmul h a (zadd h b (zs h c)) = zadd h (zmul h a b) (zmul h a (zs h c))
      rw [zadd_s, zmul_s, zmul_s, ← zadd_assoc]; exact congrArg (fun t => zadd h t a) ih) c
lemma zmul_assoc (a b c : Wn m) : zmul h (zmul h a b) c = zmul h a (zmul h b c) :=
  UW.ind (k := 2) (R := fun V m h e => zmul h (zmul h (e 1) (e 2)) (e 0) = zmul h (e 1) (zmul h (e 2) (e 0)))
    (by repeat (first | with_reducible refine UF.v _ | with_reducible refine UF.zo | with_reducible refine UF.zs ?_ | with_reducible refine UF.zadd ?_ ?_ | with_reducible refine UF.zmul ?_ ?_ | with_reducible refine UW.and ?_ ?_ | with_reducible refine UW.or ?_ ?_ | with_reducible refine UW.not ?_ | with_reducible refine UW.imp ?_ ?_ | with_reducible refine UW.iff ?_ ?_ | with_reducible refine UW.all ?_ | with_reducible refine UW.ex ?_ | with_reducible refine UW.mem ?_ ?_ | with_reducible refine UW.eq ?_ ?_)) h ![a, b]
    (by change zmul h (zmul h a b) (zo h) = zmul h a (zmul h b (zo h)); rw [zmul_o, zmul_o, zmul_o])
    (fun c ih => by
      change zmul h (zmul h a b) (zs h c) = zmul h a (zmul h b (zs h c))
      rw [zmul_s, zmul_s, zmul_add]; exact congrArg (fun t => zadd h t (zmul h a b)) ih) c
lemma zs_mul (x y : Wn m) : zmul h (zs h x) y = zadd h (zmul h x y) y :=
  UW.ind (k := 1) (R := fun V m h e => zmul h (zs h (e 1)) (e 0) = zadd h (zmul h (e 1) (e 0)) (e 0)) (by repeat (first | with_reducible refine UF.v _ | with_reducible refine UF.zo | with_reducible refine UF.zs ?_ | with_reducible refine UF.zadd ?_ ?_ | with_reducible refine UF.zmul ?_ ?_ | with_reducible refine UW.and ?_ ?_ | with_reducible refine UW.or ?_ ?_ | with_reducible refine UW.not ?_ | with_reducible refine UW.imp ?_ ?_ | with_reducible refine UW.iff ?_ ?_ | with_reducible refine UW.all ?_ | with_reducible refine UW.ex ?_ | with_reducible refine UW.mem ?_ ?_ | with_reducible refine UW.eq ?_ ?_)) h ![x]
    (by change zmul h (zs h x) (zo h) = zadd h (zmul h x (zo h)) (zo h); rw [zmul_o, zmul_o, zadd_o])
    (fun y ih => by
      change zmul h (zs h x) (zs h y) = zadd h (zmul h x (zs h y)) (zs h y)
      have ih' : zmul h (zs h x) y = zadd h (zmul h x y) y := ih
      rw [zmul_s, zmul_s, zadd_s, zadd_s, ih', zadd_assoc, zadd_assoc, zadd_comm h y x]) y
lemma zmul_comm (x y : Wn m) : zmul h x y = zmul h y x :=
  UW.ind (k := 1) (R := fun V m h e => zmul h (e 1) (e 0) = zmul h (e 0) (e 1)) (by repeat (first | with_reducible refine UF.v _ | with_reducible refine UF.zo | with_reducible refine UF.zs ?_ | with_reducible refine UF.zadd ?_ ?_ | with_reducible refine UF.zmul ?_ ?_ | with_reducible refine UW.and ?_ ?_ | with_reducible refine UW.or ?_ ?_ | with_reducible refine UW.not ?_ | with_reducible refine UW.imp ?_ ?_ | with_reducible refine UW.iff ?_ ?_ | with_reducible refine UW.all ?_ | with_reducible refine UW.ex ?_ | with_reducible refine UW.mem ?_ ?_ | with_reducible refine UW.eq ?_ ?_)) h ![x]
    ((zmul_o h _).trans (zo_mul h _).symm)
    (fun y ih => by
      change zmul h x (zs h y) = zmul h (zs h y) x
      rw [zmul_s, zs_mul]; exact congrArg (fun t => zadd h t x) ih) y
lemma zone_mul (x : Wn m) : zmul h (zs h (zo h)) x = x := by rw [zs_mul, zo_mul, zo_add]
end

/-- the semiring of the numbers -/
noncomputable abbrev sr {V : Type} {m : V → V → Prop} (h : Z V m) : CommSemiring (Wn m) where
  add := zadd h
  zero := zo h
  mul := zmul h
  one := zs h (zo h)
  add_assoc := zadd_assoc h
  zero_add := zo_add h
  add_zero := zadd_o h
  add_comm := zadd_comm h
  nsmul := @nsmulRec _ ⟨zo h⟩ ⟨zadd h⟩
  mul_assoc := zmul_assoc h
  one_mul := zone_mul h
  mul_one x := (zmul_comm h _ _).trans (zone_mul h x)
  zero_mul := zo_mul h
  mul_zero := zmul_o h
  left_distrib := zmul_add h
  right_distrib a b c := by
    change zmul h (zadd h a b) c = zadd h (zmul h a c) (zmul h b c)
    rw [zmul_comm h (zadd h a b) c, zmul_add, zmul_comm h c a, zmul_comm h c b]
  mul_comm := zmul_comm h
section
variable {V : Type} {m : V → V → Prop} (h : Z V m)
lemma zs_eq (x : Wn m) : letI := sr h; zs h x = x + 1 := by
  let := sr h
  exact ((zadd_s h x (zo h)).trans (congrArg (zs h) (zadd_o h x))).symm
lemma n2 : letI := sr h; zs h (zs h (zo h)) = 2 := by
  let := sr h
  rw [zs_eq h (zs h (zo h))]; exact one_add_one_eq_two
lemma n4 : letI := sr h; zs h (zs h (zs h (zs h (zo h)))) = 4 := by
  let := sr h
  rw [zs_eq h (zs h (zs h (zs h (zo h)))), zs_eq h (zs h (zs h (zo h))), n2 h]; norm_num
lemma arW : letI := sr h; Ar (Wn m) (fun x y => m x.1 y.1) := by
  let := sr h
  refine ⟨lt_o h, fun x z => ?_, fun x y z h1 h2 => (h.ntr z.2 y.1 h2).2 x.1 h1, fun x => ?_, fun a b c => ?_, fun a d => ?_, fun x y => ?_, fun n => ?_⟩
  · rw [← zs_eq h]; exact lt_s h x z
  · have := UW.ind (k := 0) (R := fun V m h e => e 0 = zo h ∨ ∃ y, e 0 = zs h y) (by repeat (first | with_reducible refine UF.v _ | with_reducible refine UF.zo | with_reducible refine UF.zs ?_ | with_reducible refine UF.zadd ?_ ?_ | with_reducible refine UF.zmul ?_ ?_ | with_reducible refine UW.and ?_ ?_ | with_reducible refine UW.or ?_ ?_ | with_reducible refine UW.not ?_ | with_reducible refine UW.imp ?_ ?_ | with_reducible refine UW.iff ?_ ?_ | with_reducible refine UW.all ?_ | with_reducible refine UW.ex ?_ | with_reducible refine UW.mem ?_ ?_ | with_reducible refine UW.eq ?_ ?_)) h ![]
      (Or.inl rfl) (fun x _ => Or.inr ⟨x, rfl⟩) x
    exact this.imp id fun ⟨y, hy⟩ => ⟨y, hy.trans (zs_eq h y)⟩
  · refine UW.ind (k := 2) (R := fun V m h e => zadd h (e 1) (e 0) = zadd h (e 2) (e 0) → e 1 = e 2) (by repeat (first | with_reducible refine UF.v _ | with_reducible refine UF.zo | with_reducible refine UF.zs ?_ | with_reducible refine UF.zadd ?_ ?_ | with_reducible refine UF.zmul ?_ ?_ | with_reducible refine UW.and ?_ ?_ | with_reducible refine UW.or ?_ ?_ | with_reducible refine UW.not ?_ | with_reducible refine UW.imp ?_ ?_ | with_reducible refine UW.iff ?_ ?_ | with_reducible refine UW.all ?_ | with_reducible refine UW.ex ?_ | with_reducible refine UW.mem ?_ ?_ | with_reducible refine UW.eq ?_ ?_)) h ![a, b]
      (fun e => ?_) (fun c ih e => ih ?_) c
    · exact (zadd_o h a).symm.trans (Eq.trans e (zadd_o h b))
    · exact zs_inj h ((zadd_s h a c).symm.trans (Eq.trans e (zadd_s h b c)))
  · rw [← zs_eq h]
    refine UW.ind (k := 1) (R := fun V m h e => m (e 1).1 (zs h (zadd h (e 1) (e 0))).1) (by repeat (first | with_reducible refine UF.v _ | with_reducible refine UF.zo | with_reducible refine UF.zs ?_ | with_reducible refine UF.zadd ?_ ?_ | with_reducible refine UF.zmul ?_ ?_ | with_reducible refine UW.and ?_ ?_ | with_reducible refine UW.or ?_ ?_ | with_reducible refine UW.not ?_ | with_reducible refine UW.imp ?_ ?_ | with_reducible refine UW.iff ?_ ?_ | with_reducible refine UW.all ?_ | with_reducible refine UW.ex ?_ | with_reducible refine UW.mem ?_ ?_ | with_reducible refine UW.eq ?_ ?_)) h ![a] ?_ (fun d ih => ?_) d
    · change m a.1 (zs h (zadd h a (zo h))).1
      rw [zadd_o]; exact (lt_s h _ _).2 (Or.inr rfl)
    · change m a.1 (zs h (zadd h a (zs h d))).1
      rw [zadd_s]; exact (lt_s h _ _).2 (Or.inl ih)
  · have := UW.ind (k := 1) (R := fun V m h e => (∃ d, e 1 = zadd h (e 0) d) ∨ ∃ d, e 0 = zs h (zadd h (e 1) d)) (by repeat (first | with_reducible refine UF.v _ | with_reducible refine UF.zo | with_reducible refine UF.zs ?_ | with_reducible refine UF.zadd ?_ ?_ | with_reducible refine UF.zmul ?_ ?_ | with_reducible refine UW.and ?_ ?_ | with_reducible refine UW.or ?_ ?_ | with_reducible refine UW.not ?_ | with_reducible refine UW.imp ?_ ?_ | with_reducible refine UW.iff ?_ ?_ | with_reducible refine UW.all ?_ | with_reducible refine UW.ex ?_ | with_reducible refine UW.mem ?_ ?_ | with_reducible refine UW.eq ?_ ?_)) h ![y]
      (Or.inl ⟨y, (zo_add h y).symm⟩) (fun x ih => ?_) x
    · exact this.imp id fun ⟨d, hd⟩ => ⟨d, Eq.trans hd (zs_eq h _)⟩
    · change (∃ d, y = zadd h (zs h x) d) ∨ ∃ d, zs h x = zs h (zadd h y d)
      have ih' : (∃ d, y = zadd h x d) ∨ ∃ d, x = zs h (zadd h y d) := ih
      rcases ih' with ⟨d, hd⟩ | ⟨d, hd⟩
      · have cs := UW.ind (k := 0) (R := fun V m h e => e 0 = zo h ∨ ∃ y, e 0 = zs h y) (by repeat (first | with_reducible refine UF.v _ | with_reducible refine UF.zo | with_reducible refine UF.zs ?_ | with_reducible refine UF.zadd ?_ ?_ | with_reducible refine UF.zmul ?_ ?_ | with_reducible refine UW.and ?_ ?_ | with_reducible refine UW.or ?_ ?_ | with_reducible refine UW.not ?_ | with_reducible refine UW.imp ?_ ?_ | with_reducible refine UW.iff ?_ ?_ | with_reducible refine UW.all ?_ | with_reducible refine UW.ex ?_ | with_reducible refine UW.mem ?_ ?_ | with_reducible refine UW.eq ?_ ?_)) h ![]
          (Or.inl rfl) (fun x _ => Or.inr ⟨x, rfl⟩) d
        rcases cs with e | ⟨d', e⟩
        · right; refine ⟨zo h, ?_⟩
          obtain rfl : d = zo h := e
          rw [zadd_o] at hd ⊢; rw [hd]
        · left; refine ⟨d', ?_⟩
          obtain rfl : d = zs h d' := e
          rw [hd, zadd_s, zs_add]
      · right; exact ⟨zs h d, by rw [zadd_s, ← hd]⟩
  · have := UW.ind (k := 0) (R := fun V m h e => ∃ t, zmul h (zs h (zs h (zo h))) t = zmul h (e 0) (zs h (e 0))) (by repeat (first | with_reducible refine UF.v _ | with_reducible refine UF.zo | with_reducible refine UF.zs ?_ | with_reducible refine UF.zadd ?_ ?_ | with_reducible refine UF.zmul ?_ ?_ | with_reducible refine UW.and ?_ ?_ | with_reducible refine UW.or ?_ ?_ | with_reducible refine UW.not ?_ | with_reducible refine UW.imp ?_ ?_ | with_reducible refine UW.iff ?_ ?_ | with_reducible refine UW.all ?_ | with_reducible refine UW.ex ?_ | with_reducible refine UW.mem ?_ ?_ | with_reducible refine UW.eq ?_ ?_)) h ![]
      ⟨zo h, (zmul_o h _).trans (zo_mul h _).symm⟩ (fun n ih => ?_) n
    · obtain ⟨t, ht⟩ := this
      refine ⟨t, ?_⟩; rw [← n2 h, ← zs_eq h]; exact ht
    · obtain ⟨t, ht⟩ := ih
      refine ⟨zadd h t (zs h n), ?_⟩
      have ht' : zmul h (zs h (zs h (zo h))) t = zmul h n (zs h n) := ht
      rw [n2 h, zs_eq h] at ht'
      change zmul h (zs h (zs h (zo h))) (zadd h t (zs h n)) = zmul h (zs h n) (zs h (zs h n))
      rw [n2 h, zs_eq h (zs h n), zs_eq h n]
      change 2 * t = n * (n + 1) at ht'
      change 2 * (t + (n + 1)) = (n + 1) * (n + 1 + 1)
      rw [mul_add, ht']; ring
lemma Px (a b : Wn m) : ∃ c, zmul h (zs h (zs h (zo h))) c =
    zadd h (zmul h (zadd h a b) (zs h (zadd h a b))) (zmul h (zs h (zs h (zo h))) b) := by
  let := sr h
  obtain ⟨c, hc⟩ := (arW h).pr a b
  exact ⟨c, by rw [n2 h, zs_eq h]; exact hc⟩
/-- the pair code -/
noncomputable def zP (a b : Wn m) : Wn m := (Px h a b).choose
lemma zP_s (a b : Wn m) : zmul h (zs h (zs h (zo h))) (zP h a b) =
    zadd h (zmul h (zadd h a b) (zs h (zadd h a b))) (zmul h (zs h (zs h (zo h))) b) := (Px h a b).choose_spec
lemma zP_r (a b : Wn m) : letI := sr h; 2 * zP h a b = (a + b) * (a + b + 1) + 2 * b := by
  let := sr h
  have := zP_s h a b
  rw [n2 h, zs_eq h] at this; exact this
lemma zP_iff (c a b : Wn m) : c = zP h a b ↔ zmul h (zs h (zs h (zo h))) c =
    zadd h (zmul h (zadd h a b) (zs h (zadd h a b))) (zmul h (zs h (zs h (zo h))) b) := by
  let := sr h
  refine ⟨fun e => e ▸ zP_s h a b, fun e => (arW h).two ?_⟩
  have := Eq.trans e (zP_s h a b).symm
  rwa [n2 h] at this
end
lemma UF.zP {k a b} (ha : UF k a) (hb : UF k b) : UF k (fun V m h e => zP h (a V m h e) (b V m h e)) :=
  UF.f2 (f := fun _ _ h => RegArithmetic.zP h) (UW.of (R := fun V m h e => RegArithmetic.zmul h (RegArithmetic.zs h (RegArithmetic.zs h (RegArithmetic.zo h))) (e 0) =
    RegArithmetic.zadd h (RegArithmetic.zmul h (RegArithmetic.zadd h (e 1) (e 2)) (RegArithmetic.zs h (RegArithmetic.zadd h (e 1) (e 2)))) (RegArithmetic.zmul h (RegArithmetic.zs h (RegArithmetic.zs h (RegArithmetic.zo h))) (e 2)))
    (by repeat (first | with_reducible refine UF.v _ | with_reducible refine UF.zo | with_reducible refine UF.zs ?_ | with_reducible refine UF.zadd ?_ ?_ | with_reducible refine UF.zmul ?_ ?_ | with_reducible refine UW.and ?_ ?_ | with_reducible refine UW.or ?_ ?_ | with_reducible refine UW.not ?_ | with_reducible refine UW.imp ?_ ?_ | with_reducible refine UW.iff ?_ ?_ | with_reducible refine UW.all ?_ | with_reducible refine UW.ex ?_ | with_reducible refine UW.mem ?_ ?_ | with_reducible refine UW.eq ?_ ?_)) fun _ _ h _ => (zP_iff h _ _ _).symm) ha hb
section
variable {V : Type} {m : V → V → Prop} (h : Z V m)
lemma zP_su (z : Wn m) : ∃ a b, zP h a b = z := by
  let := sr h
  refine UW.ind (k := 0) (R := fun V m h e => ∃ a b, zP h a b = e 0) (by repeat first | with_reducible refine UF.zP ?_ ?_ | (first | with_reducible refine UF.v _ | with_reducible refine UF.zo | with_reducible refine UF.zs ?_ | with_reducible refine UF.zadd ?_ ?_ | with_reducible refine UF.zmul ?_ ?_ | with_reducible refine UW.and ?_ ?_ | with_reducible refine UW.or ?_ ?_ | with_reducible refine UW.not ?_ | with_reducible refine UW.imp ?_ ?_ | with_reducible refine UW.iff ?_ ?_ | with_reducible refine UW.all ?_ | with_reducible refine UW.ex ?_ | with_reducible refine UW.mem ?_ ?_ | with_reducible refine UW.eq ?_ ?_)) h ![]
    ⟨zo h, zo h, (arW h).p0 (zP_r h)⟩ (fun z ih => ?_) z
  obtain ⟨a, b, hab⟩ := ih
  obtain ⟨a', b', h1⟩ := (arW h).ps (zP_r h) hab
  exact ⟨a', b', h1.trans (zs_eq h z).symm⟩
end
end RegArithmetic
end

section
namespace Counter
open RegArithmetic
open scoped Classical
variable {V : Type} {m : V → V → Prop} (h : Z V m)
theorem pairInj {a b c d : Wn m} (e : zP h a b = zP h c d) : a = c ∧ b = d := by
  let := sr h
  have H := arW h
  have lt (x y u v t : Wn m) (ht : u + v = x+y+t+1) (he : zP h x y = zP h u v) : False := by
    have bad : 2*zP h x y + (2*x + 1 + t*(2*(x+y)+t+3) + 2*v + 1) = 2*zP h x y + 0 := by
      rw [add_zero,show 2*zP h x y + (2*x + 1 + t*(2*(x+y)+t+3) + 2*v + 1) = 2*zP h u v by
        rw [zP_r h,zP_r h,ht]; ring,he]
    exact H.ne _ (H.ca' bad)
  have eq : a+b = c+d := by
    rcases H.tt (a+b) (c+d) with ⟨t,ht⟩ | ⟨t,ht⟩
    · rcases H.cs t with rfl | ⟨u,rfl⟩
      · simpa using ht.symm
      · exact (lt a b c d u (by rw [ht]; ring) e).elim
    · exact (lt c d a b t ht e.symm).elim
  have h2 := congrArg (fun z => 2*z) e
  rw [zP_r h,zP_r h,eq] at h2
  have hb : b = d := H.two (H.ca' h2)
  subst d
  exact ⟨H.ca _ _ _ eq,rfl⟩

noncomputable def unP (x : Wn m) : Wn m × Wn m :=
  ((zP_su h x).choose,(zP_su h x).choose_spec.choose)
lemma pair_unP (x : Wn m) : zP h (unP h x).1 (unP h x).2 = x :=
  (zP_su h x).choose_spec.choose_spec
lemma unP_pair (a b : Wn m) : unP h (zP h a b) = (a,b) := by
  obtain ⟨h1,h2⟩ := pairInj h (pair_unP h (zP h a b))
  exact Prod.ext h1 h2
end Counter
end

section
/- Parameter-definability on the internal naturals. -/
namespace PWPoint
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory C14Cert RegArithmetic
open scoped Classical
variable {V : Type} {m : V → V → Prop}

def DW (m : V → V → Prop) (k : ℕ) (P : (Fin k → Wn m) → Prop) :=
  ∃ p : (Fin k → V) → Prop, Df m p ∧ ∀ e, p (fun i => (e i).val) ↔ P e

def FW (m : V → V → Prop) (k : ℕ) (t : (Fin k → Wn m) → Wn m) :=
  DW m (k+1) (fun e => e 0 = t (fun i => e i.succ))

lemma DW.of {k R S} (h : DW m k R) (he : ∀ e, R e ↔ S e) : DW m k S := by
  rwa [← funext fun e => propext (he e)]

variable [Nonempty V]
lemma DW.form {k} (φ : SetTheorySemisentence k) :
    DW m k (fun e => exEv.choose m (fun i => (e i).val) Empty.elim φ) :=
  ⟨_,Un.df (m := m) (R := fun _ m e => exEv.choose m e Empty.elim φ)
    ⟨φ,fun _ _ _ => Iff.rfl⟩ (fun i e => e i) (fun i => Tm.v i),fun _ => Iff.rfl⟩

lemma DW.uniform {k R} (h : Z V m) (u : UW k R) : DW m k (R V m h) := by
  obtain ⟨φ,t⟩ := u
  exact (DW.form φ).of (t V m h)

omit [Nonempty V] in
lemma DW.and {k R S} (a : DW m k R) (b : DW m k S) : DW m k (fun e => R e ∧ S e) := by
  obtain ⟨p,d,u⟩ := a; obtain ⟨q,f,v⟩ := b
  exact ⟨_,d.and f,fun e => and_congr (u e) (v e)⟩
omit [Nonempty V] in
lemma DW.not {k R} (a : DW m k R) : DW m k (fun e => ¬R e) := by
  obtain ⟨p,d,u⟩ := a
  exact ⟨_,d.not,fun e => not_congr (u e)⟩
omit [Nonempty V] in
lemma DW.or {k R S} (a : DW m k R) (b : DW m k S) : DW m k (fun e => R e ∨ S e) :=
  (a.not.and b.not).not.of fun _ => by tauto
omit [Nonempty V] in
lemma DW.imp {k R S} (a : DW m k R) (b : DW m k S) : DW m k (fun e => R e → S e) :=
  (a.and b.not).not.of fun _ => by tauto
lemma DW.ex {k} {R : Wn m → (Fin k → Wn m) → Prop}
    (h : DW m (k+1) (fun e => R (e 0) (fun i => e i.succ))) :
    DW m k (fun e => ∃ d, R d e) := by
  obtain ⟨p,d,u⟩ := h
  refine ⟨fun e => ∃ x, Nn m x ∧ p (x :> e), Df.ex ?_,?_⟩
  · exact (Df.nn (Tm.v 0)).and (d.of fun e => by rw [cons_eta])
  · intro e
    have key (x : Wn m) : p (x.val :> fun i => (e i).val) ↔ R x e := by
      have eq : (x.val :> fun i => (e i).val) = fun i => ((x :> e) i).val := by
        funext i; cases i using Fin.cases <;> rfl
      rw [eq]; exact u (x :> e)
    exact ⟨fun ⟨x,hx,t⟩ => ⟨⟨x,hx⟩,(key ⟨x,hx⟩).mp t⟩,
      fun ⟨x,t⟩ => ⟨x.val,x.property,(key x).mpr t⟩⟩
lemma DW.all {k} {R : Wn m → (Fin k → Wn m) → Prop}
    (h : DW m (k+1) (fun e => R (e 0) (fun i => e i.succ))) :
    DW m k (fun e => ∀ d, R d e) :=
  (DW.ex (R := fun d e => ¬R d e) h.not).not.of fun _ => by simp
omit [Nonempty V] in
lemma DW.rw {k n R} (h : DW m n R) (s : Fin n → Fin k) : DW m k (fun e => R (fun i => e (s i))) := by
  obtain ⟨p,d,u⟩ := h
  exact ⟨_,d.sub (fun i e => e (s i)) (fun i => Tm.v _),fun e => u _⟩

lemma FW.v {k} (i : Fin k) : FW m k (fun e => e i) :=
  ⟨_,Df.eq (Tm.v 0) (Tm.v i.succ),fun _ => Subtype.ext_iff.symm⟩
lemma FW.c {k} (x : Wn m) : FW m k (fun _ => x) :=
  ⟨_,Df.eq (Tm.v 0) (Tm.c x.val),fun _ => Subtype.ext_iff.symm⟩
-- Credit: @bigdegenenergy
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/881c7ef338b220fdd3c1e5b675d73c907bf9c5b8/proofs/Constant14.c14_upper_bound.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.lean#L1-L1012 (via LTS Wiki)
/-- a relation of one term -/
lemma DW.s1 {k} {R : Wn m → Prop} {a}
    (hR : DW m 1 (fun e => R (e 0))) (ha : FW m k a) : DW m k (fun e => R (a e)) :=
  (DW.ex (R := fun x e => x = a e ∧ R x) (DW.and ha (hR.rw ![0]))).of
    fun _ => ⟨fun ⟨_, h1, h2⟩ => h1 ▸ h2, fun h => ⟨_, rfl, h⟩⟩
/-- a relation of a variable and a term -/
lemma DW.s1' {k} {R : Wn m → (Fin k → Wn m) → Prop} {a}
    (hR : DW m (k + 1) (fun e => R (e 0) (fun i => e i.succ))) (ha : FW m k a) :
    DW m k (fun e => R (a e) e) :=
  (DW.ex (R := fun x e => x = a e ∧ R x e) (DW.and ha hR)).of
    fun _ => ⟨fun ⟨_, h1, h2⟩ => h1 ▸ h2, fun h => ⟨_, rfl, h⟩⟩
omit [Nonempty V] in
lemma FW.wk {k a} (ha : FW m k a) : FW m (k + 1) (fun e => a (fun i => e i.succ)) :=
  DW.rw ha (Fin.cons 0 fun i => i.succ.succ)
lemma DW.s2 {k} {R : Wn m → Wn m → Prop} {a b}
    (hR : DW m 2 (fun e => R (e 0) (e 1))) (ha : FW m k a) (hb : FW m k b) :
    DW m k (fun e => R (a e) (b e)) :=
  DW.s1' (R := fun x e => R x (b e))
    (DW.s1' (R := fun y e => R (e 0) y) (hR.rw ![1, 0]) hb.wk) ha
lemma DW.eq {k a b} (ha : FW m k a) (hb : FW m k b) : DW m k (fun e => a e = b e) :=
  DW.s2 (R := fun x y => x = y) (FW.v (k := 1) 0) ha hb
lemma DW.mem {k a b} (ha : FW m k a) (hb : FW m k b) : DW m k (fun e => m (a e).1 (b e).1) :=
  DW.s2 (R := fun x y => m x.1 y.1) ⟨_,Df.mem (Tm.v 0) (Tm.v 1),fun _ => Iff.rfl⟩ ha hb
lemma FW.f1 {k} {f : Wn m → Wn m} {a}
    (hf : DW m 2 (fun e => e 0 = f (e 1))) (ha : FW m k a) : FW m k (fun e => f (a e)) :=
  DW.s2 (R := fun x y => x = f y) hf (FW.v 0) ha.wk
lemma FW.f2 {k} {f : Wn m → Wn m → Wn m} {a b}
    (hf : DW m 3 (fun e => e 0 = f (e 1) (e 2))) (ha : FW m k a) (hb : FW m k b) :
    FW m k (fun e => f (a e) (b e)) :=
  DW.s1' (R := fun x e => e 0 = f x (b fun i => e i.succ))
    (DW.s1' (R := fun y e => e 1 = f (e 0) y) (hf.rw ![2, 1, 0]) hb.wk.wk) ha.wk
end PWPoint
end

section
/- Least witnesses and iteration over all internal numbers. -/
namespace PWPoint
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory C14Cert RegArithmetic
open scoped Classical
variable {V : Type} {m : V → V → Prop} [Nonempty V] (h : Z V m)

omit [Nonempty V] in
lemma unary {P : Wn m → Prop} (d : DW m 1 (fun e => P (e 0))) :
    ∃ p : V → Prop, Df m (fun e : Fin 1 → V => p (e 0)) ∧ ∀ x : Wn m, P x ↔ p x.val := by
  obtain ⟨p,hp,t⟩ := d
  exact ⟨fun x => p ![x],hp.of fun e => iff_of_eq (congrArg p (by funext i; fin_cases i; rfl)),
    fun x => (t ![x]).symm.trans (iff_of_eq (congrArg p (by funext i; fin_cases i; rfl)))⟩

omit [Nonempty V] in
lemma inductionW (h : Z V m) {P : Wn m → Prop} (d : DW m 1 (fun e => P (e 0))) (b : P (zo h))
    (s : ∀ x, P x → P (zs h x)) (x : Wn m) : P x := by
  obtain ⟨p,dp,t⟩ := unary (P := P) d
  refine (t x).mpr (h.ind (R := p) dp ?_ ?_ x.property)
  · intro z hz
    have e := (zo_iff h ⟨z,.zero hz⟩).mpr hz
    exact (t ⟨z,.zero hz⟩).mp (e.symm ▸ b)
  · intro a y ha ih hy
    have e := (zs_iff h ⟨y,ha.succ hy⟩ ⟨a,ha⟩).mpr hy
    exact (t ⟨y,ha.succ hy⟩).mp (e.symm ▸ s ⟨a,ha⟩ ((t ⟨a,ha⟩).mpr ih))

omit [Nonempty V] in
lemma tri (h : Z V m) (a b : Wn m) : m a.val b.val ∨ a = b ∨ m b.val a.val := by
  let := sr h
  have H := arW h
  rcases H.tt a b with ⟨d,rfl⟩ | ⟨d,rfl⟩
  · rcases H.cs d with rfl | ⟨c,rfl⟩
    · exact .inr (.inl (add_zero _).symm)
    · rw [← add_assoc]; exact .inl (H.la a c)
  · exact .inr (.inr (H.la b d))

omit [Nonempty V] in
lemma minimumW (h : Z V m) {P : Wn m → Prop} (d : DW m 1 (fun e => P (e 0))) (hp : ∃ x, P x) :
    ∃! x, P x ∧ ∀ y : Wn m, m y.val x.val → ¬P y := by
  have ht : ∃ x, P x ∧ ∀ y : Wn m, m y.val x.val → ¬P y := by
    by_contra bad
    obtain ⟨p,dp,t⟩ := unary (P := P) d
    obtain ⟨x,hx⟩ := hp
    refine h.sind (R := fun a => ¬p a) dp.not ?_ x.property ((t x).mp hx)
    intro a ha ih pa
    exact bad ⟨⟨a,ha⟩,(t ⟨a,ha⟩).mpr pa,fun y hy py => ih _ hy ((t y).mp py)⟩
  obtain ⟨x,hx,ux⟩ := ht
  refine ⟨x,⟨hx,ux⟩,fun y hy => ?_⟩
  rcases tri h y x with e|e|e
  · exact (ux y e hy.1).elim
  · exact e
  · exact (hy.2 x e hx).elim

lemma iterateW (h : Z V m) {G : Wn m → Wn m → Prop} (d : DW m 2 (fun e => G (e 0) (e 1)))
    (tot : ∀ x, ∃! y, G x y) (a : Wn m) :
    ∃ f : Wn m → Wn m, DW m 2 (fun e => e 0 = f (e 1)) ∧ f (zo h) = a ∧
      ∀ x, G (f x) (f (zs h x)) := by
  obtain ⟨p,dp,t⟩ := d
  let B := fun c => c = a.val
  let T := fun x y => Nn m y ∧ p ![x,y]
  have db : Df m (fun e : Fin 1 → V => B (e 0)) := Df.eq (Tm.v _) (Tm.c _)
  have dt : Df m (fun e : Fin 2 → V => T (e 0) (e 1)) :=
    (Df.nn (Tm.v 1)).and (dp.of fun e => iff_of_eq (congrArg p (by funext i; fin_cases i <;> rfl)))
  have key (x y : Wn m) : T x.val y.val ↔ G x y := by
    refine (and_iff_right y.property).trans (Iff.trans ?_ (t ![x,y]))
    exact iff_of_eq (congrArg p (by funext i; fin_cases i <;> rfl))
  have step : ∀ z, Nn m z → ∃ c, Nn m c ∧ T z c ∧ ∀ c', T z c' → c' = c := by
    intro z hz
    obtain ⟨y,hy,uy⟩ := tot ⟨z,hz⟩
    exact ⟨_,y.property,(key ⟨z,hz⟩ y).mpr hy,fun c hc =>
      congrArg Subtype.val (uy ⟨c,hc.1⟩ ((key ⟨z,hz⟩ ⟨c,hc.1⟩).mp hc))⟩
  have recu (x : Wn m) := h.rc (B := B) (G := T) db dt ⟨_,a.property,rfl,fun _ e => e⟩ step x.property
  choose v hv tr uq using recu
  let f := fun x => (⟨v x,hv x⟩ : Wn m)
  refine ⟨f,⟨fun e => Rc m B T (e 1) (e 0),?_,?_⟩,?_,?_⟩
  · unfold Rc sc
    repeat first | with_reducible refine Df.nn ?_ | with_reducible refine db.sub1 ?_ | with_reducible refine dt.sub2 ?_ ?_ | (first | with_reducible exact Tm.v _ | with_reducible exact Tm.c _ | with_reducible refine Df.pair ?_ ?_ ?_ | with_reducible refine Df.Rl ?_ ?_ ?_ | with_reducible refine Df.mem ?_ ?_ | with_reducible refine Df.eq ?_ ?_ | with_reducible refine Df.and ?_ ?_ | with_reducible refine Df.or ?_ ?_ | with_reducible refine Df.not ?_ | with_reducible refine Df.iff ?_ ?_ | with_reducible refine Df.imp ?_ ?_ | with_reducible refine Df.all ?_ | with_reducible refine Df.ex ?_ | with_reducible refine Df.cst _)
  · intro e
    exact ⟨fun hc => Subtype.ext (uq _ _ hc),fun he => by change Rc m B T (e 1).val (e 0).val; rw [he]; exact tr _⟩
  · exact Subtype.ext (uq _ _ (Rc.zero h ((zo_iff h _).mp rfl) (show B a.val from rfl))).symm
  · intro x
    obtain ⟨y,hy,_⟩ := tot (f x)
    have e : y = f (zs h x) := Subtype.ext (uq _ _ (Rc.succ h (tr x)
      ((zs_iff h _ _).mp rfl) ((key _ _).mpr hy)))
    exact e ▸ hy
end PWPoint
end

section
/- Definable nondeterministic iteration via least choices. -/
namespace PWPoint
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory C14Cert RegArithmetic Counter
open scoped Classical
variable {V : Type} {m : V → V → Prop} [Nonempty V] (h : Z V m)

lemma FW.pair {k a b} (ha : FW m k a) (hb : FW m k b) :
    FW m k (fun e => zP h (a e) (b e)) :=
  FW.f2 (f := zP h) (DW.uniform h (UF.zP (UF.v (k := 2) 0) (UF.v 1))) ha hb
lemma FW.succ {k a} (ha : FW m k a) : FW m k (fun e => zs h (a e)) :=
  FW.f1 (f := zs h) (DW.uniform h (UF.zs (UF.v (k := 1) 0))) ha

lemma FW.fst {k a} (ha : FW m k a) : FW m k (fun e => (unP h (a e)).1) := by
  refine FW.f1 (f := fun x => (unP h x).1) ?_ ha
  refine (DW.ex (k := 2) (R := fun y e => zP h (e 0) y = e 1)
    (DW.eq (FW.pair h (FW.v 1) (FW.v 0)) (FW.v 2))).of ?_
  intro e
  exact ⟨fun ⟨y,hy⟩ => (pairInj h (hy.trans (pair_unP h _).symm)).1,
    fun t => ⟨(unP h (e 1)).2,by rw [t,pair_unP]⟩⟩

lemma FW.snd {k a} (ha : FW m k a) : FW m k (fun e => (unP h (a e)).2) := by
  refine FW.f1 (f := fun x => (unP h x).2) ?_ ha
  refine (DW.ex (k := 2) (R := fun y e => zP h y (e 0) = e 1)
    (DW.eq (FW.pair h (FW.v 0) (FW.v 1)) (FW.v 2))).of ?_
  intro e
  exact ⟨fun ⟨y,hy⟩ => (pairInj h (hy.trans (pair_unP h _).symm)).2,
    fun t => ⟨(unP h (e 1)).1,by rw [t,pair_unP]⟩⟩

lemma run {G : Wn m → Wn m → Prop} (d : DW m 2 (fun e => G (e 0) (e 1)))
    (tot : ∀ x, ∃ y, G x y) (a : Wn m) :
    ∃ f : Wn m → Wn m, DW m 2 (fun e => e 0 = f (e 1)) ∧ f (zo h) = a ∧
      ∀ x, G (f x) (f (zs h x)) := by
  let T := fun x y => G x y ∧ ∀ z : Wn m, m z.val y.val → ¬ G x z
  have dt : DW m 2 (fun e => T (e 0) (e 1)) :=
    d.and (DW.all (R := fun z e => m z.val (e 1).val → ¬G (e 0) z)
      ((DW.mem (FW.v 0) (FW.v 2)).imp (d.rw ![1,0]).not))
  have tt (x) : ∃! y, T x y :=
    minimumW h (P := G x) (DW.s2 (R := G) d (FW.c x) (FW.v 0)) (tot x)
  obtain ⟨f,df,b,s⟩ := iterateW h (G := T) dt tt a
  exact ⟨f,df,b,fun x => (s x).1⟩
end PWPoint
end

section
/- Stage obligations and the definable transition relation. -/
namespace PWPoint
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory C14Cert RegArithmetic Counter KLogic
open scoped Classical
variable {V : Type} {m : V → V → Prop} (h : Z V m)
    {g : Fin 4 → Wn m → Wn m → Wn m} {o : Wn m} {D : Wn m → Prop}

structure Data (g : Fin 4 → Wn m → Wn m → Wn m) (D : Wn m → Prop) : Prop where
  app : ∀ i, DW m 3 (fun e => e 0 = g i (e 1) (e 2))
  th : DW m 1 (fun e => D (e 0))

lemma dataOf [Nonempty V] (κ : Fin 4 → SetTheorySemisentence 3) (θ : SetTheorySemisentence 1)
    (hg : ∀ i a b c, g i a b = c ↔ exEv.choose m ![a.val,b.val,c.val] Empty.elim (κ i)) :
    Data g (fun a => exEv.choose m ![a.val] Empty.elim θ) := by
  constructor
  · intro i
    refine ((DW.form (m := m) (κ i)).rw ![1,2,0]).of fun e => ?_
    refine Iff.trans ?_ ((hg i (e 1) (e 2) (e 0)).symm.trans eq_comm)
    exact ev_congr m _ (by funext j; fin_cases j <;> rfl) rfl
  · exact (DW.form θ).of fun _ => ev_congr m _ (by funext j; fin_cases j; rfl) rfl

lemma Data.op [Nonempty V] (d : Data g D) {k a b} (i : Fin 4) (ha : FW m k a) (hb : FW m k b) :
    FW m k (fun e => g i (a e) (b e)) := FW.f2 (f := g i) (d.app i) ha hb
lemma Data.pred [Nonempty V] (d : Data g D) {k a} (ha : FW m k a) :
    DW m k (fun e => D (a e)) := DW.s1 (R := D) d.th ha

def WRule (g : Fin 4 → Wn m → Wn m → Wn m) (o : Wn m) (D : Wn m → Prop) :=
  ∀ c, Live g o D c → ∀ i a (k : Wn m), ∃ j : Wn m, m k.val j.val ∧
    Live g o D (an g o c (im g (ex g o i a) (ex g o i (an g o (eq g i j) a))))

def Ready (g : Fin 4 → Wn m → Wn m → Wn m) (o : Wn m) (D : Wn m → Prop)
    (t c d : Wn m) :=
  Live g o D c → Live g o D d ∧ D (im g d c) ∧
    (D (im g d t) ∨ D (im g d (n g o t))) ∧
    ∀ i a k, zP h i (zP h a k) = t → ∃ j : Wn m, m k.val j.val ∧
      D (im g d (im g (ex g o i a) (ex g o i (an g o (eq g i j) a))))

lemma readyExists (L : KHilbert g o D) (w : WRule g o D) (t c : Wn m) :
    ∃ d, Ready h g o D t c d := by
  by_cases hc : Live g o D c
  · obtain ⟨u,hu,hu1,hu2⟩ : ∃ u, Live g o D u ∧ D (im g u c) ∧
        (D (im g u t) ∨ D (im g u (n g o t))) := by
      rcases L.decideStep hc t with p|p
      · exact ⟨_,p,L.left _ _,.inl (L.right _ _)⟩
      · exact ⟨_,p,L.left _ _,.inr (L.right _ _)⟩
    obtain ⟨i,b,rfl⟩ := zP_su h t
    obtain ⟨a,k,rfl⟩ := zP_su h b
    obtain ⟨j,hj,hv⟩ := w u hu i a k
    refine ⟨_,fun _ => ⟨hv,L.trans (L.left _ _) hu1,
      hu2.imp (L.trans (L.left _ _)) (L.trans (L.left _ _)),?_⟩⟩
    intro i' a' k' e
    obtain ⟨rfl,e'⟩ := pairInj h e
    obtain ⟨rfl,rfl⟩ := pairInj h e'
    exact ⟨j,hj,L.right _ _⟩
  · exact ⟨c,fun p => (hc p).elim⟩

def Advance (g : Fin 4 → Wn m → Wn m → Wn m) (o : Wn m) (D : Wn m → Prop)
    (x y : Wn m) :=
  (unP h y).1 = zs h (unP h x).1 ∧ Ready h g o D (unP h x).1 (unP h x).2 (unP h y).2

set_option maxHeartbeats 1800000 in
lemma advanceDef [Nonempty V] (d : Data g D) (o : Wn m) :
    DW m 2 (fun e => Advance h g o D (e 0) (e 1)) := by
  unfold Advance Ready Live n an ex
  simp only [n,f,im,eq,el,al]
  repeat first
    | with_reducible refine DW.and ?_ ?_
    | with_reducible refine DW.or ?_ ?_
    | with_reducible refine DW.not ?_
    | with_reducible refine DW.imp ?_ ?_
    | with_reducible refine DW.all ?_
    | with_reducible refine DW.ex ?_
    | with_reducible refine DW.eq ?_ ?_
    | with_reducible refine DW.mem ?_ ?_
    | with_reducible refine d.pred ?_
    | with_reducible refine d.op _ ?_ ?_
    | with_reducible refine FW.fst h ?_
    | with_reducible refine FW.snd h ?_
    | with_reducible refine FW.pair h ?_ ?_
    | with_reducible refine FW.succ h ?_
    | with_reducible exact FW.v _
    | with_reducible exact FW.c _
end PWPoint
end

section
/- A definable chain of live conditions. -/
namespace PWPoint
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory C14Cert RegArithmetic Counter KLogic
open scoped Classical
variable {V : Type} {m : V → V → Prop} [Nonempty V] (h : Z V m)
    {g : Fin 4 → Wn m → Wn m → Wn m} {o : Wn m} {D : Wn m → Prop}

structure Chain (h : Z V m) (g : Fin 4 → Wn m → Wn m → Wn m) (o : Wn m)
    (D : Wn m → Prop) (C : Wn m → Wn m) : Prop where
  graph : DW m 2 (fun e => e 0 = C (e 1))
  live : ∀ t, Live g o D (C t)
  step : ∀ t, Ready h g o D t (C t) (C (zs h t))

omit [Nonempty V] in
lemma advanceTotal (L : KHilbert g o D) (w : WRule g o D) (x : Wn m) :
    ∃ y, Advance h g o D x y := by
  obtain ⟨y,hy⟩ := readyExists h L w (unP h x).1 (unP h x).2
  refine ⟨zP h (zs h (unP h x).1) y,?_⟩
  unfold Advance
  rw [unP_pair]
  exact ⟨rfl,hy⟩

lemma indexOk (q : Wn m → Wn m) (dq : DW m 2 (fun e => e 0 = q (e 1)))
    (b : q (zo h) = zP h (zo h) o) (s : ∀ x, Advance h g o D (q x) (q (zs h x))) :
    ∀ t, (unP h (q t)).1 = t := by
  refine inductionW h (P := fun t => (unP h (q t)).1 = t)
    (DW.eq (FW.fst h (FW.f1 (f := q) dq (FW.v 0))) (FW.v 0)) ?_ ?_
  · exact congrArg Prod.fst ((congrArg (unP h) b).trans (unP_pair h _ _))
  · intro x ih
    exact (s x).1.trans (congrArg (zs h) ih)

lemma liveChain (L : KHilbert g o D) (d : Data g D) (C : Wn m → Wn m)
    (dc : DW m 2 (fun e => e 0 = C (e 1))) (b : C (zo h) = o)
    (step : ∀ t, Ready h g o D t (C t) (C (zs h t))) : Chain h g o D C := by
  refine ⟨dc,?_,step⟩
  refine inductionW h (P := fun t => Live g o D (C t)) ?_ ?_ (fun t ht => (step t ht).1)
  · exact (d.pred (d.op 0 (FW.f1 (f := C) dc (FW.v 0)) (FW.c (f g o)))).not
  · rw [b]; exact L.start

lemma makeChain (L : KHilbert g o D) (d : Data g D) (w : WRule g o D) :
    ∃ C, Chain h g o D C := by
  obtain ⟨q,dq,b,s⟩ := run h (G := Advance h g o D) (advanceDef h d o)
    (advanceTotal h L w) (zP h (zo h) o)
  have idx := indexOk h q dq b s
  let C := fun t => (unP h (q t)).2
  have dc : DW m 2 (fun e => e 0 = C (e 1)) :=
    DW.eq (FW.v 0) (FW.snd h (FW.f1 (f := q) dq (FW.v 1)))
  refine ⟨C,liveChain h L d C dc ?_ ?_⟩
  · exact congrArg Prod.snd ((congrArg (unP h) b).trans (unP_pair h _ _))
  · intro t
    have p := (s t).2
    rw [idx] at p; exact p

variable {C : Wn m → Wn m}
lemma persist (L : KHilbert g o D) (d : Data g D) (q : Chain h g o D C)
    (i t : Wn m) (hi : m i.val t.val) : D (im g (C t) (C i)) := by
  refine inductionW h (P := fun t => m i.val t.val → D (im g (C t) (C i)))
    ((DW.mem (FW.c i) (FW.v 0)).imp (d.pred (d.op 0 (FW.f1 (f := C) q.graph (FW.v 0))
      (FW.c (C i))))) (fun h0 => (lt_o h i h0).elim) ?_ t hi
  intro x ih hx
  have e := (q.step x (q.live x)).2.1
  rcases (lt_s h x i).mp hx with u|rfl
  · exact L.trans e (ih u)
  · exact e
end PWPoint
end

section
/- Definable complete Henkin point, conditional only on the fresh witness rule. -/
namespace PWPoint
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory C14Cert RegArithmetic KLogic
open scoped Classical
variable {V : Type} {m : V → V → Prop} (h : Z V m)
    {g : Fin 4 → Wn m → Wn m → Wn m} {o : Wn m} {D : Wn m → Prop}

def Witness (g : Fin 4 → Wn m → Wn m → Wn m) (o : Wn m) (P : Wn m → Prop) :=
  ∀ (i a k : Wn m), P (ex g o i a) → ∃ j : Wn m, m k.val j.val ∧
    P (ex g o i (an g o (eq g i j) a))

lemma build (h : Z V m) (L : KHilbert g o D) (d : Data g D) (w : WRule g o D) :
    ∃ P : Wn m → Prop, Point g o D P ∧
      (∃ p : (Fin 1 → V) → Prop, Df m p ∧ ∀ a : Wn m, P a ↔ p ![a.val]) ∧ Witness g o P := by
  have := h.ne
  obtain ⟨C,q⟩ := makeChain h L d w
  let P := fun a => ∃ t, D (im g (C t) a)
  have pt : Point g o D P := by
    refine ⟨L,?_,?_,?_,?_⟩
    · intro a ha
      exact ⟨o,L.mp (L.thm_K a _) ha⟩
    · rintro a b ⟨s,hs⟩ ⟨t,ht⟩
      rcases tri h s t with e|e|e
      · exact ⟨t,L.mp (L.mp (L.thm_S _ _ _) (L.trans (persist h L d q s t e) hs)) ht⟩
      · subst s; exact ⟨t,L.mp (L.mp (L.thm_S _ _ _) hs) ht⟩
      · exact ⟨s,L.mp (L.mp (L.thm_S _ _ _) hs) (L.trans (persist h L d q t s e) ht)⟩
    · rintro ⟨t,ht⟩; exact q.live t ht
    · intro a
      exact (q.step a (q.live a)).2.2.1.imp (fun t => ⟨zs h a,t⟩) (fun t => ⟨zs h a,t⟩)
  refine ⟨P,pt,?_,?_⟩
  · have dp : DW m 1 (fun e => P (e 0)) :=
      DW.ex (R := fun t e => D (im g (C t) (e 0)))
        (d.pred (d.op 0 (FW.f1 (f := C) q.graph (FW.v 0)) (FW.v 1)))
    obtain ⟨p,hp,t⟩ := unary (P := P) dp
    exact ⟨fun e => p (e 0),hp,t⟩
  · intro i a k ha
    let t := zP h i (zP h a k)
    obtain ⟨j,hj,hp⟩ := (q.step t (q.live t)).2.2.2 i a k rfl
    exact ⟨j,hj,pt.mp ⟨zs h t,hp⟩ ha⟩

theorem henkin (h : Z V m) (κ : Fin 4 → SetTheorySemisentence 3) (θ : SetTheorySemisentence 1)
    (hg : ∀ i a b c, g i a b = c ↔ exEv.choose m ![a.val,b.val,c.val] Empty.elim (κ i))
    (L : KHilbert g o (fun a => exEv.choose m ![a.val] Empty.elim θ))
    (w : WRule g o (fun a => exEv.choose m ![a.val] Empty.elim θ)) :
    ∃ P : Wn m → Prop, Point g o (fun a => exEv.choose m ![a.val] Empty.elim θ) P ∧
      (∃ p : (Fin 1 → V) → Prop, Df m p ∧ ∀ a : Wn m, P a ↔ p ![a.val]) ∧
      ∀ i a (k : Wn m), P (ex g o i a) → ∃ j : Wn m, m k.val j.val ∧
        P (ex g o i (an g o (eq g i j) a)) := by
  have := h.ne
  exact build h L (dataOf κ θ hg) w
end PWPoint
end

section
/- Fresh copies. Based on Glazer's pinned OldZF/L1_LMeta.v (leib, lspec,
lalpha and lalpha_back), expressed without a syntax tree. -/
namespace KLogic
variable {W : Type} {g : Fin 4 → W → W → W} {o : W} {D : W → Prop}
structure Link (g : Fin 4 → W → W → W) (D : W → Prop) (i j a b : W) : Prop where
  fw : D (im g (eq g i j) (im g a b))
  bw : D (im g (eq g i j) (im g b a))
structure Copy (g : Fin 4 → W → W → W) (D : W → Prop) (i j a b : W) : Prop extends
    Link g D i j a b where
  src : Stable g D j a
  dst : Stable g D i b
namespace KHilbert
variable {i j k a b c d : W}
lemma swapLink (L : KHilbert g o D) (p : Link g D i j a b) : Link g D j i b a :=
  ⟨L.trans (L.eqSymm j i) p.bw,L.trans (L.eqSymm j i) p.fw⟩
lemma swapCopy (L : KHilbert g o D) (p : Copy g D i j a b) : Copy g D j i b a :=
  ⟨L.swapLink p.toLink,p.dst,p.src⟩
lemma specLink (L : KHilbert g o D) (p : Link g D i j a b) (s : Stable g D i b) :
    D (im g (al g i a) b) := by
  have h : D (im g (n g o b) (im g a (n g o (eq g i j)))) :=
    L.prove (L.ded (L.ded (.mp Der.here.push.push
      (.mp (.mp (.th p.fw) .here) Der.here.push))))
  have q := L.trans (L.stableNeg s) (L.boxMono i h)
  apply L.prove
  apply Der.mp (.th (L.dne b))
  exact L.ded (.mp (.th (L.row1 i j))
    (.mp (.mp (.th (L.row2 _ _ _)) (.mp (.th q) .here)) Der.here.push))
lemma alpha (L : KHilbert g o D) (p : Copy g D i j a b) :
    D (im g (al g i a) (al g j b)) :=
  L.trans (L.stableBox i p.src) (L.boxMono j (L.specLink p.toLink p.dst))
lemma copyT (L : KHilbert g o D) (p : Copy g D i j a b) : D (im g (al g i a) a) :=
  L.trans (L.alpha p) (L.specLink (L.swapCopy p).toLink p.src)
lemma copyFour (L : KHilbert g o D) (p : Copy g D i j a b) : Stable g D i (al g i a) :=
  L.trans (L.alpha p) (L.trans (L.stableBox j p.dst) (L.boxMono i (L.alpha (L.swapCopy p))))
lemma reflLink (L : KHilbert g o D) (i j a : W) : Link g D i j a a := by
  have h := L.mp (L.thm_K _ (eq g i j)) (L.ident a)
  exact ⟨h,h⟩
lemma linkImpAux (L : KHilbert g o D) (p : D (im g c (im g b a)))
    {x y : W} (q : D (im g c (im g x y))) :
    D (im g c (im g (im g a x) (im g b y))) :=
  L.prove (L.ded (L.ded (.mp (.mp (.th q) Der.here.push.push)
    (.mp Der.here.push (.mp (.mp (.th p) Der.here.push.push) .here)))))
lemma linkImp (L : KHilbert g o D) (p : Link g D i j a b) (q : Link g D i j c d) :
    Link g D i j (im g a c) (im g b d) :=
  ⟨L.linkImpAux p.bw q.fw,L.linkImpAux p.fw q.bw⟩
lemma linkBoxAux (L : KHilbert g o D) (s : Stable g D k c) (p : D (im g c (im g a b))) :
    D (im g c (im g (al g k a) (al g k b))) :=
  L.trans (L.trans s (L.boxMono k p)) (L.row2 _ _ _)
lemma linkBox (L : KHilbert g o D) (s : Stable g D k (eq g i j)) (p : Link g D i j a b) :
    Link g D i j (al g k a) (al g k b) :=
  ⟨L.linkBoxAux s p.fw,L.linkBoxAux s p.bw⟩
end KHilbert
end KLogic
end

section
/- The filter may be the tails of a nonstandard order. -/
namespace KLogic
open Filter
variable {W : Type} {g : Fin 4 → W → W → W} {o : W} {D : W → Prop}
structure Supply (W : Type) where
  tail : Filter W
  live : tail.NeBot
  avoid : ∀ a, ∀ᶠ j in tail, j ≠ a
def Good (S : Supply W) (g : Fin 4 → W → W → W) (D : W → Prop) (a : W) :=
  ∀ i, ∀ᶠ j in S.tail, ∃ b, Copy g D i j a b
namespace KHilbert
variable {S : Supply W} {i j a b c d : W}
lemma fullT (L : KHilbert g o D) (p : Good S g D a) (i : W) : D (im g (al g i a) a) := by
  let := S.live
  obtain ⟨_,_,h⟩ := (p i).exists
  exact L.copyT h
lemma fullFour (L : KHilbert g o D) (p : Good S g D a) (i : W) : Stable g D i (al g i a) := by
  let := S.live
  obtain ⟨_,_,h⟩ := (p i).exists
  exact L.copyFour h
lemma fullFive (L : KHilbert g o D) (p : Good S g D a) (i : W) :
    Stable g D i (n g o (al g i a)) := L.stableNeg (L.fullFour p i)
lemma fullIntro (L : KHilbert g o D) (p : Good S g D a) (i : W) :
    D (im g a (ex g o i a)) :=
  L.trans (L.symmetry i a) (L.boxOut (L.stableNeg (L.fullFour (S := S)
    (a := n g o a) (by
      intro k
      filter_upwards [p k] with j hj
      obtain ⟨b,hb⟩ := hj
      exact ⟨n g o b,L.linkImp hb.toLink (L.reflLink _ _ _),
        L.stableNeg hb.src,L.stableNeg hb.dst⟩) i)))
lemma goodImp (L : KHilbert g o D) (p : Good S g D a) (q : Good S g D b) :
    Good S g D (im g a b) := by
  intro i
  filter_upwards [p i,q i] with j h k
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,hy⟩ := k
  exact ⟨im g x y,L.linkImp hx.toLink hy.toLink,L.stableImp hx.src hy.src,L.stableImp hx.dst hy.dst⟩
lemma goodBox (L : KHilbert g o D) (p : Good S g D a) (k : W) : Good S g D (al g k a) := by
  intro i
  filter_upwards [p i,S.avoid k] with j h hj
  obtain ⟨b,hb⟩ := h
  by_cases e : k = i
  · subst k
    exact ⟨_,L.reflLink i j _,L.stableBox i hb.src,L.copyFour hb⟩
  · exact ⟨_,L.linkBox (L.stableEq i j k e (Ne.symm hj)) hb.toLink,
      L.stableBox k hb.src,L.stableBox k hb.dst⟩
lemma coord (L : KHilbert g o D) (i j a : W) :
    ∃ x, i ≠ x ∧ D (im g (eq g i j) (eq g a x)) ∨ i = j := by
  by_cases e : i = j
  · exact ⟨a,.inr e⟩
  by_cases h : i = a
  · subst a
    exact ⟨j,.inl ⟨e,L.ident _⟩⟩
  · exact ⟨a,.inl ⟨h,L.mp (L.thm_K _ _) (L.eqRefl a)⟩⟩
lemma guardedSym (L : KHilbert g o D) (h : D (im g c (eq g a b))) :
    D (im g c (eq g b a)) := L.trans h (L.eqSymm a b)
lemma guardEl (L : KHilbert g o D) {r : W}
    (p : D (im g r (eq g a b))) (q : D (im g r (eq g c d))) :
    D (im g r (im g (el g a c) (el g b d))) :=
  L.prove (L.ded (.mp (.mp (.th (L.row3 c d b)) (.mp (.th q) Der.here.push))
    (.mp (.mp (.th (L.row5 b c a)) (.mp (.th p) Der.here.push)) .here)))
lemma guardEq (L : KHilbert g o D) {r : W}
    (p : D (im g r (eq g a b))) (q : D (im g r (eq g c d))) :
    D (im g r (im g (eq g a c) (eq g b d))) :=
  L.prove (L.ded (.mp (.mp (.th (L.eqTrans b c d))
    (.mp (.mp (.th (L.row7 b c a)) (.mp (.th p) Der.here.push)) .here))
    (.mp (.th q) Der.here.push)))
lemma goodEl (L : KHilbert g o D) (S : Supply W) (a b : W) : Good S g D (el g a b) := by
  intro i
  filter_upwards [S.avoid a,S.avoid b,S.avoid i] with j ha hb hi
  obtain ⟨x,⟨hx,p⟩ | e⟩ := L.coord i j a
  · obtain ⟨y,⟨hy,q⟩ | e⟩ := L.coord i j b
    · exact ⟨_,⟨L.guardEl p q,L.guardEl (L.guardedSym p) (L.guardedSym q)⟩,
        L.stableEl a b j ha hb,L.stableEl x y i hx hy⟩
    · exact (hi e.symm).elim
  · exact (hi e.symm).elim
lemma goodEq (L : KHilbert g o D) (S : Supply W) (a b : W) : Good S g D (eq g a b) := by
  intro i
  filter_upwards [S.avoid a,S.avoid b,S.avoid i] with j ha hb hi
  obtain ⟨x,⟨hx,p⟩ | e⟩ := L.coord i j a
  · obtain ⟨y,⟨hy,q⟩ | e⟩ := L.coord i j b
    · exact ⟨_,⟨L.guardEq p q,L.guardEq (L.guardedSym p) (L.guardedSym q)⟩,
        L.stableEq a b j ha hb,L.stableEq x y i hx hy⟩
    · exact (hi e.symm).elim
  · exact (hi e.symm).elim
end KHilbert
end KLogic
end

section
/- Single-coordinate replacement, including nonfresh targets. -/
namespace KLogic
variable {W : Type} {g : Fin 4 → W → W → W} {o : W} {D : W → Prop}
abbrev sub (g : Fin 4 → W → W → W) (o i j a : W) :=
  ex g o i (an g o (eq g i j) a)
structure Same (g : Fin 4 → W → W → W) (D : W → Prop) (a b : W) : Prop where
  fw : D (im g a b)
  bw : D (im g b a)
namespace KHilbert
variable {S : Supply W} {i j k a b c d : W}
lemma goodNeg (L : KHilbert g o D) (p : Good S g D a) : Good S g D (n g o a) :=
  L.goodImp p (L.goodEl S o o)
lemma goodAnd (L : KHilbert g o D) (p : Good S g D a) (q : Good S g D b) :
    Good S g D (an g o a b) := L.goodNeg (L.goodImp p (L.goodNeg q))
lemma goodDia (L : KHilbert g o D) (p : Good S g D a) (i : W) :
    Good S g D (ex g o i a) := L.goodNeg (L.goodBox (L.goodNeg p) i)
lemma goodSub (L : KHilbert g o D) (p : Good S g D a) (i j : W) :
    Good S g D (sub g o i j a) := L.goodDia (L.goodAnd (L.goodEq S i j) p) i
lemma subStable (L : KHilbert g o D) (p : Good S g D a) (i j : W) :
    Stable g D i (sub g o i j a) :=
  L.fullFive (L.goodNeg (L.goodAnd (L.goodEq S i j) p)) i
lemma subFresh (L : KHilbert g o D) (s : Stable g D k a) (hi : k ≠ i) (hj : k ≠ j) :
    Stable g D k (sub g o i j a) := L.stableDia i (L.stableAnd (L.stableEq i j k hi hj) s)
lemma guardedSub (L : KHilbert g o D) (p : Good S g D a) (i j : W) :
    D (im g (eq g i j) (im g a (sub g o i j a))) :=
  L.prove (L.ded (.mp (.th (L.fullIntro (L.goodAnd (L.goodEq S i j) p) i))
    (L.pair Der.here.push .here)))
lemma viaCopy (L : KHilbert g o D) (h : Copy g D i k a b) (hi : i ≠ k) (hj : i ≠ j) :
    D (im g (sub g o i j a) (im g (eq g k j) b)) := by
  apply L.elim (L.stableImp (L.stableEq k j i hi hj) h.dst)
  apply L.prove
  apply L.ded
  have e : Der g D [eq g k j,an g o (eq g i j) a] (eq g i k) :=
    .mp (.mp (.th (L.eqTrans i j k)) (.mp (.th (L.left _ _)) Der.here.push))
      (.mp (.th (L.eqSymm k j)) .here)
  exact .mp (.mp (.th h.fw) e) (.mp (.th (L.right _ _)) Der.here.push)
lemma subLink (L : KHilbert g o D) (p : Good S g D a) (h : i ≠ j) :
    Link g D i j a (sub g o i j a) := by
  let := S.live
  obtain ⟨k,⟨b,hb⟩,hi,hj⟩ := ((p i).and ((S.avoid i).and (S.avoid j))).exists
  refine ⟨L.guardedSub p i j,?_⟩
  apply L.witness (L.stableImp (L.stableEq i j k hi hj)
    (L.stableImp (L.subFresh hb.src hi hj) hb.src)) _ (L.row1 k j)
  apply L.prove
  apply L.ded
  apply L.ded
  have e : Der g D [sub g o i j a,eq g i j,eq g k j] (eq g i k) :=
    .mp (.mp (.th (L.eqTrans i j k)) Der.here.push)
      (.mp (.th (L.eqSymm k j)) Der.here.push.push)
  exact .mp (.mp (.th hb.bw) e)
    (.mp (.mp (.th (L.viaCopy hb hi.symm h)) .here) Der.here.push.push)
lemma subUnique (L : KHilbert g o D) (p : Good S g D a) (r : Link g D i j a b)
    (s : Stable g D i b) : Same g D (sub g o i j a) b := by
  constructor
  · exact L.elim s (L.prove (.mp (.mp (.th r.fw) (.mp (.th (L.left _ _)) .here))
      (.mp (.th (L.right _ _)) .here)))
  · apply L.witness (L.stableImp s (L.subStable p i j)) _ (L.row1 i j)
    exact L.prove (L.ded (.mp (.mp (.th (L.guardedSub p i j)) Der.here.push)
      (.mp (.mp (.th r.bw) Der.here.push) .here)))
lemma subImp (L : KHilbert g o D) (p : Good S g D a) (q : Good S g D b) (h : i ≠ j) :
    Same g D (sub g o i j (im g a b)) (im g (sub g o i j a) (sub g o i j b)) :=
  L.subUnique (L.goodImp p q) (L.linkImp (L.subLink p h) (L.subLink q h))
    (L.stableImp (L.subStable p i j) (L.subStable q i j))
lemma subBox (L : KHilbert g o D) (p : Good S g D a) (h : i ≠ j) (hi : k ≠ i) (hj : k ≠ j) :
    Same g D (sub g o i j (al g k a)) (al g k (sub g o i j a)) :=
  L.subUnique (L.goodBox p k) (L.linkBox (L.stableEq i j k hi hj) (L.subLink p h))
    (L.stableBox k (L.subStable p i j))
lemma subVac (L : KHilbert g o D) (p : Good S g D a) (s : Stable g D i a) (j : W) :
    Same g D (sub g o i j a) a := L.subUnique p (L.reflLink i j a) s
end KHilbert
end KLogic
end

section
namespace C14Cert
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped Classical
abbrev Sat {V : Type} (m : V → V → Prop) (φ : SetTheorySentence) :=
  exEv.choose m Fin.elim0 Empty.elim φ
abbrev Models {V : Type} (m : V → V → Prop) := ∀ ψ ∈ 𝗭𝗙𝗖, Sat m ψ
abbrev ZFM {V : Type} (m : V → V → Prop) := ∀ ψ ∈ 𝗭𝗙, Sat m ψ
abbrev Eval {V : Type} (m : V → V → Prop) {n : ℕ} (e : Fin n → V)
    (φ : SetTheorySemisentence n) := exEv.choose m e Empty.elim φ
abbrev Dom {V : Type} (m : V → V → Prop) (A : V) := {x // m x A}
def edge {V : Type} (m : V → V → Prop) (E x y : V) :=
  ∃ p, m p E ∧ Eval m ![p, x, y] kpair.dfn
def graph {V : Type} (m : V → V → Prop) (A E : V) (x y : Dom m A) :=
  edge m E x.val y.val
variable {V : Type} {m : V → V → Prop}

lemma cut (h : ZFM m) (a : V) {n : ℕ} (p : Fin n → V) (φ : SetTheorySemisentence (n+1)) :
    ∃ y, ∀ x, m x y ↔ m x a ∧ Eval m (x :> p) φ := by
  let ε := fun i : ℕ => if hi : i < n then p ⟨i,hi⟩ else a
  let ts : Fin (n+1) → Semiterm ℒₛₑₜ ℕ 1 := #0 :> fun i => &i.val
  obtain ⟨y,hy⟩ := zf_sep h ((Rewriting.emb φ : Semiproposition ℒₛₑₜ (n+1)) ⇜ ts) ε a
  refine ⟨y, fun x => (hy x).trans (and_congr Iff.rfl ?_)⟩
  rw [ev_subst]
  refine (ev_rew m _ _ Rew.emb _).trans (ev_congr m φ ?_ (funext fun i => i.elim))
  funext i
  refine (tv_bvar _ _ i).trans ?_
  cases i using Fin.cases with
  | zero => exact tv_bvar _ _ 0
  | succ j =>
    refine (tv_fvar _ _ j.val).trans ?_
    dsimp only [ε]; rw [dif_pos j.isLt]; rfl

end C14Cert
namespace C14Cert
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped Classical
variable {V : Type} {m : V → V → Prop}

def productRel (m : V → V → Prop) (W A p : V) :=
  ∃ i, m i W ∧ ∃ x, m x A ∧ Eval m ![p,i,x] kpair.dfn

lemma productEval (m : V → V → Prop) (P W A : V) :
    Eval m ![P,W,A] prod.dfn ↔ ∀ p, m p P ↔ productRel m W A p := by
  unfold Eval prod.dfn productRel
  simp only [ev_all,ev_iff,ev_mem_op,ev_bexsMem,call3,tv_bvar,Matrix.cons_val]

lemma productSet (h : ZFM m) (W A : V) :
    ∃ P, ∀ p, m p P ↔ productRel m W A p := by
  obtain ⟨d,hd⟩ := zf_pair h W A
  obtain ⟨u,hu⟩ := zf_union h d
  obtain ⟨q,hq⟩ := prod_ex h u
  let φ : SetTheorySemisentence 3 := “p W A. ∃ i ∈ W, ∃ x ∈ A, !kpair.dfn p i x”
  obtain ⟨P,hP⟩ := cut h q ![W,A] φ
  refine ⟨P,fun p => ?_⟩
  have he : Eval m ![p,W,A] φ ↔ productRel m W A p := by
    unfold Eval φ productRel
    simp only [ev_bexsMem,call3,tv_bvar,Matrix.cons_val]
  rw [hP,he]
  refine ⟨And.right,fun hp => ⟨(hq p).mpr ?_,hp⟩⟩
  obtain ⟨i,hi,x,hx,hk⟩ := hp
  exact ⟨i,(hu i).mpr ⟨W,(hd W).mpr (Or.inl rfl),hi⟩,
    x,(hu x).mpr ⟨A,(hd A).mpr (Or.inr rfl),hx⟩,hk⟩

end C14Cert
end

section
/- Elementary classes and total graphs. -/
namespace C14Cert
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped Classical

structure Elementary {D : Type} (R : D → D → Prop)
    (G : ∀ n : ℕ, ((Fin n → D) → Prop) → Prop) : Prop where
  atom : ∀ n (i j : Fin n), G n (fun e => e i = e j) ∧ G n (fun e => R (e i) (e j))
  nand : ∀ n (P Q : (Fin n → D) → Prop), G n P → G n Q → G n (fun e => ¬(P e ∧ Q e))
  ex : ∀ n (P : (Fin (n + 1) → D) → Prop), G (n + 1) P → G n (fun e => ∃ x, P (x :> e))
  sub : ∀ n k (P : (Fin n → D) → Prop), G n P → ∀ s : Fin n → Fin k ⊕ D,
    G k (fun e => P (fun i => Sum.elim e id (s i)))

namespace Elementary
variable {D : Type} {R : D → D → Prop} {G : ∀ n : ℕ, ((Fin n → D) → Prop) → Prop}
    (H : Elementary R G) {n : ℕ} {P Q : (Fin n → D) → Prop}

lemma cong (_H : Elementary R G) (hp : G n P) (h : ∀ e, P e ↔ Q e) : G n Q :=
  (show P = Q from funext fun e => propext (h e)) ▸ hp

lemma neg (H : Elementary R G) (hp : G n P) : G n (fun e => ¬P e) :=
  H.cong (H.nand n P P hp hp) fun _ => by tauto

lemma conj (H : Elementary R G) (hp : G n P) (hq : G n Q) : G n (fun e => P e ∧ Q e) :=
  H.cong (H.neg (H.nand n P Q hp hq)) fun _ => not_not

lemma disj (H : Elementary R G) (hp : G n P) (hq : G n Q) : G n (fun e => P e ∨ Q e) :=
  H.cong (H.nand n _ _ (H.neg hp) (H.neg hq)) fun _ => by tauto

lemma equiv (H : Elementary R G) (hp : G n P) (hq : G n Q) : G n (fun e => P e ↔ Q e) :=
  H.cong (H.disj (H.conj hp hq) (H.conj (H.neg hp) (H.neg hq))) fun _ => by tauto

lemma univ (H : Elementary R G) {p : (Fin (n+1) → D) → Prop} (hp : G (n+1) p) :
    G n (fun e => ∀ x, p (x :> e)) :=
  H.cong (H.neg (H.ex n _ (H.neg hp))) fun _ => by simp

lemma one (H : Elementary R G) {p : D → Prop} (hp : G 1 (fun e => p (e 0))) (i : Fin n) :
    G n (fun e => p (e i)) :=
  H.sub 1 n _ hp ![Sum.inl i]

lemma two (H : Elementary R G) {p : D → D → Prop} (hp : G 2 (fun e => p (e 0) (e 1))) (i j : Fin n) :
    G n (fun e => p (e i) (e j)) :=
  H.sub 2 n _ hp ![Sum.inl i,Sum.inl j]

lemma param (H : Elementary R G) (i : Fin n) (a : D) : G n (fun e => e i = a) :=
  H.sub 2 n _ (H.atom 2 0 1).1 ![Sum.inl i,Sum.inr a]

def upair (R : D → D → Prop) (p a b : D) := ∀ w, R w p ↔ w = a ∨ w = b
def kp (R : D → D → Prop) (p a b : D) :=
  ∃ s d, upair R s a a ∧ upair R d a b ∧ upair R p s d

lemma up (H : Elementary R G) (p a b : Fin n) : G n (fun e => upair R (e p) (e a) (e b)) :=
  H.univ (H.equiv (H.atom (n+1) 0 p.succ).2
    (H.disj (H.atom _ 0 a.succ).1 (H.atom _ 0 b.succ).1))

lemma pair (H : Elementary R G) (p a b : Fin n) : G n (fun e => kp R (e p) (e a) (e b)) :=
  H.ex n _ (H.ex (n+1) _ (H.conj (H.up 1 a.succ.succ a.succ.succ)
    (H.conj (H.up 0 a.succ.succ b.succ.succ) (H.up p.succ.succ 1 0))))

end Elementary
end C14Cert
end

section
namespace C14Cert
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped Classical
variable {V : Type} {m : V → V → Prop} {A E B U F : V}
    {G : ∀ n : ℕ, ((Fin n → Dom m A) → Prop) → Prop}

def pwUnary (m : V → V → Prop) (A B : V)
    (G : ∀ n : ℕ, ((Fin n → Dom m A) → Prop) → Prop) :=
  ∀ P, G 1 P ↔ ∃ u, m u B ∧ ∀ x : Dom m A, P ![x] ↔ m x.val u

def pwBinary (m : V → V → Prop) (A U : V)
    (G : ∀ n : ℕ, ((Fin n → Dom m A) → Prop) → Prop) :=
  ∀ P, G 2 P ↔ ∃ u, m u U ∧ ∀ x y : Dom m A, P ![x,y] ↔ edge m u x.val y.val

end C14Cert
end

section
/- The ambient quotient uses the internal sets of equivalent names. -/
namespace PWNames
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory C14Cert RegArithmetic KLogic PWPoint
open scoped Classical
variable {V : Type} {m : V → V → Prop} {A : V} {g : Fin 4 → Wn m → Wn m → Wn m}
    {o : Wn m} {D P : Wn m → Prop}

def DefPoint (P : Wn m → Prop) :=
  ∃ p : (Fin 1 → V) → Prop, Df m p ∧ ∀ a : Wn m, P a ↔ p ![a.val]

lemma holds [Nonempty V] (dp : DefPoint P) {k a} (da : FW m k a) :
    DW m k (fun e => P (a e)) := by
  obtain ⟨p,d,u⟩ := dp
  refine DW.s1 (R := P) ⟨p,d,?_⟩ da
  intro e
  exact (iff_of_eq (congrArg p (by funext i; fin_cases i; rfl :
    (fun i => (e i).val) = ![(e 0).val]))).trans (u _).symm

structure Fibers (μ : Wn m → Dom m A) : Prop where
  onto : Function.Surjective μ
  num : ∀ X : Dom m A, ∀ x, m x X.val → Nn m x
  name : ∀ (x : Wn m) (X : Dom m A), m x.val X.val ↔ μ x = X

-- Credit: @bigdegenenergy
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/881c7ef338b220fdd3c1e5b675d73c907bf9c5b8/proofs/Constant14.c14_upper_bound.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.lean#L1-L1012 (via LTS Wiki)
lemma numbers (h : Z V m) : ∃ W, ∀ x, m x W ↔ Nn m x := by
  have := h.ne
  have h0' := h Axiom.infinity ZermeloFraenkel.axiom_of_infinity
  have hI : ∃ I, (∀ e, (∀ z, ¬ m z e) → m e I) ∧ (∀ x y, m x I → (∀ z, m z y ↔ m z x ∨ z = x) → m y I) := by
    unfold Axiom.infinity at h0'; rw [ev_exs] at h0'; obtain ⟨I, hI⟩ := h0'
    rw [ev_and, ev_all, ev_ballMem] at hI
    refine ⟨I, fun e he => ?_, fun x y hx hy => ?_⟩
    · have := hI.1 e; rw [ev_imp, ev_isEmpty, ev_mem_op, tv_bvar, tv_bvar] at this; exact this he
    · have := hI.2 x (by rw [tv_bvar]; exact hx)
      rw [ev_all] at this; have := this y
      rw [ev_imp, ev_isSucc, ev_mem_op, tv_bvar, tv_bvar, tv_bvar] at this
      exact this fun z => (hy z).trans or_comm
  obtain ⟨I,hI1,hI2⟩ := hI
  exact h.sep' (p := Nn m) (Df.nn (Tm.v 0)) I (fun _ hx => hx I hI1 hI2)

lemma raw2 {R : Wn m → Wn m → Prop} (d : DW m 2 (fun e => R (e 0) (e 1))) :
    ∃ r : V → V → Prop, Df m (fun e : Fin 2 → V => r (e 0) (e 1)) ∧
      ∀ x y : Wn m, r x.val y.val ↔ R x y := by
  obtain ⟨p,dp,t⟩ := d
  refine ⟨fun x y => p ![x,y], dp.of fun e => ?_,fun x y => Iff.trans ?_ (t ![x,y])⟩
  · exact iff_of_eq (congrArg p (by funext i; fin_cases i <;> rfl))
  · exact iff_of_eq (congrArg p (by funext i; fin_cases i <;> rfl))

lemma quotient (h : Z V m) (M : Point g o D P) (d : Data g D) (dp : DefPoint P) :
    ∃ A, ∃ μ : Wn m → Dom m A, Fibers μ ∧ ∀ x y, μ x = μ y ↔ P (eq g x y) := by
  have := h.ne
  obtain ⟨r,dr,t⟩ := raw2 (R := fun x y => P (eq g x y))
    (holds dp (d.op 3 (FW.v 0) (FW.v 1)))
  obtain ⟨W,hw⟩ := numbers h
  let F := fun x X => ∀ y, m y X ↔ m y W ∧ r x y
  have df : Df m (fun e : Fin 2 → V => F (e 0) (e 1)) :=
    Df.all (R := fun y e => m y (e 1) ↔ m y W ∧ r (e 0) y)
      ((Df.mem (Tm.v 0) (Tm.v 2)).iff ((Df.mem (Tm.v 0) (Tm.c W)).and
        (dr.sub2 (Tm.v 1) (Tm.v 0))))
  have tot (x) : ∃! X, F x X := by
    obtain ⟨X,hX⟩ := h.sep (p := r x) (dr.sub2 (Tm.c x) (Tm.v 0)) W
    exact ⟨X,hX,fun Y hY => h.ext fun y => (hY y).trans (hX y).symm⟩
  obtain ⟨A,ha⟩ := h.rep (p := F) df tot W
  choose u hu using fun x => (tot x).exists
  let μ := fun x : Wn m => (⟨u x.val,(ha _).mpr ⟨_,(hw _).mpr x.property,hu _⟩⟩ : Dom m A)
  have onto : Function.Surjective μ := by
    intro X
    obtain ⟨x,hx,hX⟩ := (ha _).mp X.property
    exact ⟨⟨x,(hw _).mp hx⟩,Subtype.ext ((tot x).unique (hu x) hX)⟩
  have mem (x y : Wn m) : m y.val (μ x).val ↔ P (eq g x y) :=
    (hu x.val y.val).trans ((and_iff_right ((hw _).mpr y.property)).trans (t x y))
  have eqv (x y) : μ x = μ y ↔ P (eq g x y) := by
    constructor
    · intro e; rw [← mem,e]; exact (mem y y).mpr (M.equivRel.refl y)
    · intro e
      apply Subtype.ext
      apply h.ext
      intro z
      rw [show (μ x).val = u x.val from rfl,show (μ y).val = u y.val from rfl,hu,hu]
      refine ⟨fun p => ⟨p.1,?_⟩,fun p => ⟨p.1,?_⟩⟩
      · let b : Wn m := ⟨z,(hw z).mp p.1⟩
        exact (t y b).mpr (M.equivRel.trans (M.equivRel.symm e) ((t x b).mp p.2))
      · let b : Wn m := ⟨z,(hw z).mp p.1⟩
        exact (t x b).mpr (M.equivRel.trans e ((t y b).mp p.2))
  refine ⟨A,μ,⟨onto,?_,?_⟩,eqv⟩
  · intro X x hx
    obtain ⟨y,rfl⟩ := onto X
    exact (hw x).mp ((hu y.val x).mp hx).1
  · intro x X
    obtain ⟨y,rfl⟩ := onto X
    exact (mem y x).trans ((eqv y x).symm.trans eq_comm)
end PWNames
end

section
/- Ambient relations obtained by separation on the square of the quotient. -/
namespace PWNames
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory C14Cert RegArithmetic KLogic PWPoint
open scoped Classical
variable {V : Type} {m : V → V → Prop} {A : V} {g : Fin 4 → Wn m → Wn m → Wn m}
    {o : Wn m} {D P : Wn m → Prop} {μ : Wn m → Dom m A}

lemma relSet (h : Z V m) (A : V) (r : V → V → Prop)
    (dr : Df m (fun e : Fin 2 → V => r (e 0) (e 1))) :
    ∃ E, (∀ p, m p E → productRel m A A p) ∧
      ∀ X Y : Dom m A, graph m A E X Y ↔ r X.val Y.val := by
  have := h.ne
  obtain ⟨T,ht⟩ := productSet h A A
  let p := fun q => ∃ X Y, isP m q X Y ∧ r X Y
  have dd : Df m (fun e : Fin 1 → V => p (e 0)) := by
    unfold p
    repeat first
      | with_reducible exact Tm.v _
      | with_reducible exact Tm.c _
      | with_reducible refine Df.pair ?_ ?_ ?_
      | with_reducible refine Df.mem ?_ ?_
      | with_reducible refine Df.eq ?_ ?_
      | with_reducible refine Df.and ?_ ?_
      | with_reducible refine Df.iff ?_ ?_
      | with_reducible refine Df.or ?_ ?_
      | with_reducible refine Df.not ?_
      | with_reducible refine Df.imp ?_ ?_
      | with_reducible refine Df.ex ?_
      | with_reducible refine Df.all ?_
      | with_reducible refine Df.nn ?_
      | with_reducible refine dr.sub2 ?_ ?_
  obtain ⟨E,he⟩ := h.sep (p := p) dd T
  refine ⟨E,fun q hq => (ht q).mp ((he q).mp hq).1,fun X Y => ?_⟩
  constructor
  · rintro ⟨q,hq,hk⟩
    obtain ⟨x,y,t,u⟩ := ((he q).mp hq).2
    obtain ⟨rfl,rfl⟩ := h.pinj (h.kp.mp hk) t
    exact u
  · intro t
    obtain ⟨q,hq⟩ := h.pex X.val Y.val
    exact ⟨q,(he q).mpr ⟨(ht q).mpr ⟨_,X.property,_,Y.property,h.kp.mpr hq⟩,
      _,_,hq,t⟩,h.kp.mpr hq⟩

lemma ambient (h : Z V m) (M : Point g o D P) (d : Data g D) (dp : DefPoint P) :
    ∃ A E, ∃ μ : Wn m → Dom m A, Fibers μ ∧
      (∀ i j, μ i = μ j ↔ P (eq g i j)) ∧
      (∀ i j, graph m A E (μ i) (μ j) ↔ P (el g i j)) ∧
      ∀ p, m p E → productRel m A A p := by
  have := h.ne
  obtain ⟨A,μ,H,q⟩ := quotient h M d dp
  obtain ⟨r,dr,t⟩ := raw2 (R := fun x y => P (el g x y))
    (holds dp (d.op 1 (FW.v 0) (FW.v 1)))
  let R := fun X Y => ∃ x y, m x X ∧ m y Y ∧ r x y
  have dd : Df m (fun e : Fin 2 → V => R (e 0) (e 1)) := by
    unfold R
    repeat first
      | with_reducible exact Tm.v _
      | with_reducible exact Tm.c _
      | with_reducible refine Df.pair ?_ ?_ ?_
      | with_reducible refine Df.mem ?_ ?_
      | with_reducible refine Df.eq ?_ ?_
      | with_reducible refine Df.and ?_ ?_
      | with_reducible refine Df.iff ?_ ?_
      | with_reducible refine Df.or ?_ ?_
      | with_reducible refine Df.not ?_
      | with_reducible refine Df.imp ?_ ?_
      | with_reducible refine Df.ex ?_
      | with_reducible refine Df.all ?_
      | with_reducible refine Df.nn ?_
      | with_reducible refine dr.sub2 ?_ ?_
  obtain ⟨E,he,hr⟩ := relSet h A R dd
  refine ⟨A,E,μ,H,q,fun i j => (hr _ _).trans ?_,he⟩
  constructor
  · rintro ⟨x,y,hx,hy,u⟩
    let a : Wn m := ⟨x,H.num _ _ hx⟩
    let b : Wn m := ⟨y,H.num _ _ hy⟩
    exact M.transport ((q a i).mp ((H.name a _).mp hx))
      ((q b j).mp ((H.name b _).mp hy)) ((t a b).mp u)
  · exact fun u => ⟨_,_,(H.name i _).mpr rfl,(H.name j _).mpr rfl,(t i j).mpr u⟩
end PWNames
end

section
/- Definability of applying one or two substitutions to a name. -/
namespace PWNames
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory C14Cert RegArithmetic KLogic PWPoint
open scoped Classical
variable {V : Type} {m : V → V → Prop} {A : V} {g : Fin 4 → Wn m → Wn m → Wn m}
    {o : Wn m} {D P : Wn m → Prop} {μ : Wn m → Dom m A}

def Names1 (g : Fin 4 → Wn m → Wn m → Wn m) (o : Wn m)
    (μ : Wn m → Dom m A) (P : Wn m → Prop) (Q : (Fin 1 → Dom m A) → Prop) :=
  ∃ i a, ∀ x, x ≠ i → (P (sub g o i x a) ↔ Q ![μ x])

def Names2 (g : Fin 4 → Wn m → Wn m → Wn m) (o : Wn m)
    (μ : Wn m → Dom m A) (P : Wn m → Prop) (Q : (Fin 2 → Dom m A) → Prop) :=
  ∃ i k a, i ≠ k ∧ ∀ x y, x ≠ i → x ≠ k → y ≠ i → y ≠ k →
    (P (sub g o i x (sub g o k y a)) ↔ Q ![μ x,μ y])

def Many (μ : Wn m → Dom m A) :=
  ∀ (y : Dom m A) (i k : Wn m), ∃ x, x ≠ i ∧ x ≠ k ∧ μ x = y

lemma subTerm [Nonempty V] (d : Data g D) (o : Wn m) {k i x a}
    (di : FW m k i) (dx : FW m k x) (da : FW m k a) :
    FW m k (fun e => sub g o (i e) (x e) (a e)) := by
  have df : FW m k (fun _ => f g o) := FW.c _
  exact d.op 0 (d.op 2 di (d.op 0 (d.op 0 (d.op 0 (d.op 3 di dx) (d.op 0 da df)) df) df)) df

lemma raw3 {R : Wn m → Wn m → Wn m → Prop} (d : DW m 3 (fun e => R (e 0) (e 1) (e 2))) :
    ∃ r : V → V → V → Prop, Df m (fun e : Fin 3 → V => r (e 0) (e 1) (e 2)) ∧
      ∀ i a x : Wn m, r i.val a.val x.val ↔ R i a x := by
  obtain ⟨p,dp,t⟩ := d
  refine ⟨fun i a x => p ![i,a,x], dp.of fun e => ?_,fun i a x => Iff.trans ?_ (t ![i,a,x])⟩
  · exact iff_of_eq (congrArg p (by funext i; fin_cases i <;> rfl))
  · exact iff_of_eq (congrArg p (by funext i; fin_cases i <;> rfl))

lemma use3 [Nonempty V] {r : V → V → V → Prop}
    (d : Df m (fun e : Fin 3 → V => r (e 0) (e 1) (e 2))) {l : ℕ}
    {i a x : (Fin l → V) → V} (hi : Tm i) (ha : Tm a) (hx : Tm x) :
    Df m (fun e => r (i e) (a e) (x e)) :=
  d.sub ![i,a,x] (by intro j; fin_cases j <;> assumption)

lemma raw5 {R : Wn m → Wn m → Wn m → Wn m → Wn m → Prop} (d : DW m 5 (fun e => R (e 0) (e 1) (e 2) (e 3) (e 4))) :
    ∃ r : V → V → V → V → V → Prop, Df m (fun e : Fin 5 → V => r (e 0) (e 1) (e 2) (e 3) (e 4)) ∧
      ∀ i k a x y : Wn m, r i.val k.val a.val x.val y.val ↔ R i k a x y := by
  obtain ⟨p,dp,t⟩ := d
  refine ⟨fun i k a x y => p ![i,k,a,x,y], dp.of fun e => ?_,fun i k a x y => Iff.trans ?_ (t ![i,k,a,x,y])⟩
  · exact iff_of_eq (congrArg p (by funext i; fin_cases i <;> rfl))
  · exact iff_of_eq (congrArg p (by funext i; fin_cases i <;> rfl))

lemma use5 [Nonempty V] {r : V → V → V → V → V → Prop}
    (d : Df m (fun e : Fin 5 → V => r (e 0) (e 1) (e 2) (e 3) (e 4))) {l : ℕ}
    {i k a x y : (Fin l → V) → V} (hi : Tm i) (hk : Tm k) (ha : Tm a) (hx : Tm x) (hy : Tm y) :
    Df m (fun e => r (i e) (k e) (a e) (x e) (y e)) :=
  d.sub ![i,k,a,x,y] (by intro j; fin_cases j <;> assumption)

end PWNames
end

section
/- Separation of exactly the unary predicates admitting names. -/
namespace PWNames
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory C14Cert RegArithmetic KLogic PWPoint
open scoped Classical
variable {V : Type} {m : V → V → Prop} {A : V} {g : Fin 4 → Wn m → Wn m → Wn m}
    {o : Wn m} {D P : Wn m → Prop} {μ : Wn m → Dom m A}

variable {G : ∀ n : ℕ, ((Fin n → Dom m A) → Prop) → Prop}

lemma one (h : Z V m) (d : Data g D) (dp : DefPoint P) (H : Fibers μ) (many : Many μ)
    (names : ∀ Q, G 1 Q ↔ Names1 g o μ P Q) : ∃ B, pwUnary m A B G := by
  have := h.ne
  obtain ⟨r,dr,t⟩ := raw3 (R := fun i a x => P (sub g o i x a))
    (holds dp (subTerm d o (FW.v 0) (FW.v 2) (FW.v 1)))
  let OK := fun U => ∃ i a, Nn m i ∧ Nn m a ∧
    ∀ X, m X A → ∀ x, m x X → ¬ x = i → (r i a x ↔ m X U)
  have dok : Df m (fun e : Fin 1 → V => OK (e 0)) := by
    unfold OK
    repeat first
      | with_reducible exact Tm.v _
      | with_reducible exact Tm.c _
      | with_reducible refine Df.pair ?_ ?_ ?_
      | with_reducible refine Df.mem ?_ ?_
      | with_reducible refine Df.eq ?_ ?_
      | with_reducible refine Df.and ?_ ?_
      | with_reducible refine Df.iff ?_ ?_
      | with_reducible refine Df.or ?_ ?_
      | with_reducible refine Df.not ?_
      | with_reducible refine Df.imp ?_ ?_
      | with_reducible refine Df.ex ?_
      | with_reducible refine Df.all ?_
      | with_reducible refine Df.nn ?_
      | with_reducible refine use3 dr ?_ ?_ ?_
  obtain ⟨T,ht⟩ := h.pow A
  obtain ⟨B,hb⟩ := h.sep (p := OK) dok T
  refine ⟨B,fun Q => (names Q).trans ?_⟩
  constructor
  · rintro ⟨i,a,q⟩
    let R := fun X => ∃ x, m x X ∧ ¬ x = i.val ∧ r i.val a.val x
    have dd : Df m (fun e : Fin 1 → V => R (e 0)) := by
      unfold R
      repeat first
        | with_reducible exact Tm.v _
        | with_reducible exact Tm.c _
        | with_reducible refine Df.pair ?_ ?_ ?_
        | with_reducible refine Df.mem ?_ ?_
        | with_reducible refine Df.eq ?_ ?_
        | with_reducible refine Df.and ?_ ?_
        | with_reducible refine Df.iff ?_ ?_
        | with_reducible refine Df.or ?_ ?_
        | with_reducible refine Df.not ?_
        | with_reducible refine Df.imp ?_ ?_
        | with_reducible refine Df.ex ?_
        | with_reducible refine Df.all ?_
        | with_reducible refine Df.nn ?_
        | with_reducible refine use3 dr ?_ ?_ ?_
    obtain ⟨U,hu⟩ := h.sep (p := R) dd A
    have key (X : Dom m A) : Q ![X] ↔ m X.val U := by
      rw [hu,and_iff_right X.property]
      constructor
      · intro p
        obtain ⟨x,xi,_,e⟩ := many X i i
        exact ⟨_,(H.name x X).mpr e,fun z => xi (Subtype.ext z),
          (t i a x).mpr ((q x xi).mpr (by rw [e];exact p))⟩
      · rintro ⟨x,hx,xi,u⟩
        let b : Wn m := ⟨x,H.num X x hx⟩
        have z := (q b (fun e => xi (congrArg Subtype.val e))).mp ((t i a b).mp u)
        rwa [(H.name b X).mp hx] at z
    refine ⟨U,(hb U).mpr ⟨(ht U).mpr (fun X u => ((hu X).mp u).1),
      i.val,a.val,i.property,a.property,?_⟩,key⟩
    intro X hX x hx xi
    let Y : Dom m A := ⟨X,hX⟩
    let b : Wn m := ⟨x,H.num Y x hx⟩
    refine (t i a b).trans ((q b (fun e => xi (congrArg Subtype.val e))).trans ?_)
    rw [(H.name b Y).mp hx]; exact key Y
  · rintro ⟨U,u,key⟩
    obtain ⟨i,a,hi,ha,v⟩ := ((hb U).mp u).2
    refine ⟨⟨i,hi⟩,⟨a,ha⟩,fun x xi => ?_⟩
    exact (t ⟨i,hi⟩ ⟨a,ha⟩ x).symm.trans ((v _ (μ x).property _ ((H.name x _).mpr rfl)
      (fun e => xi (Subtype.ext e))).trans (key _).symm)
end PWNames
end

section
/- Binary names interpreted by sets of ambient ordered pairs. -/
namespace PWNames
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory C14Cert RegArithmetic KLogic PWPoint
open scoped Classical
variable {V : Type} {m : V → V → Prop} {A : V} {g : Fin 4 → Wn m → Wn m → Wn m}
    {o : Wn m} {D P : Wn m → Prop} {μ : Wn m → Dom m A}

variable {G : ∀ n : ℕ, ((Fin n → Dom m A) → Prop) → Prop}

set_option maxHeartbeats 1200000 in
lemma two (h : Z V m) (d : Data g D) (dp : DefPoint P) (H : Fibers μ) (many : Many μ)
    (names : ∀ Q, G 2 Q ↔ Names2 g o μ P Q) : ∃ F, pwBinary m A F G := by
  have := h.ne
  obtain ⟨r,dr,t⟩ := raw5 (R := fun i k a x y => P (sub g o i x (sub g o k y a)))
    (holds dp (subTerm d o (FW.v 0) (FW.v 3) (subTerm d o (FW.v 1) (FW.v 4) (FW.v 2))))
  let OK := fun U => ∃ i k a, Nn m i ∧ Nn m k ∧ Nn m a ∧ ¬ i = k ∧
    ∀ X Y, m X A → m Y A → ∀ x y, m x X → m y Y → ¬ x = i → ¬ x = k →
      ¬ y = i → ¬ y = k → (r i k a x y ↔ ∃ p, m p U ∧ isP m p X Y)
  have dok : Df m (fun e : Fin 1 → V => OK (e 0)) := by
    unfold OK
    repeat first
      | with_reducible exact Tm.v _
      | with_reducible exact Tm.c _
      | with_reducible refine Df.pair ?_ ?_ ?_
      | with_reducible refine Df.mem ?_ ?_
      | with_reducible refine Df.eq ?_ ?_
      | with_reducible refine Df.and ?_ ?_
      | with_reducible refine Df.iff ?_ ?_
      | with_reducible refine Df.or ?_ ?_
      | with_reducible refine Df.not ?_
      | with_reducible refine Df.imp ?_ ?_
      | with_reducible refine Df.ex ?_
      | with_reducible refine Df.all ?_
      | with_reducible refine Df.nn ?_
      | with_reducible refine use5 dr ?_ ?_ ?_ ?_ ?_
  have ee (U X Y : V) : (∃ p, m p U ∧ isP m p X Y) ↔ edge m U X Y :=
    exists_congr fun _ => and_congr Iff.rfl h.kp.symm
  obtain ⟨T,ht⟩ := productSet h A A
  obtain ⟨S,hs⟩ := h.pow T
  obtain ⟨F,hf⟩ := h.sep (p := OK) dok S
  refine ⟨F,fun Q => (names Q).trans ?_⟩
  constructor
  · rintro ⟨i,k,a,ik,q⟩
    let R := fun X Y => ∃ x y, m x X ∧ m y Y ∧ ¬ x = i.val ∧ ¬ x = k.val ∧
      ¬ y = i.val ∧ ¬ y = k.val ∧ r i.val k.val a.val x y
    have dd : Df m (fun e : Fin 2 → V => R (e 0) (e 1)) := by
      unfold R
      repeat first
        | with_reducible exact Tm.v _
        | with_reducible exact Tm.c _
        | with_reducible refine Df.pair ?_ ?_ ?_
        | with_reducible refine Df.mem ?_ ?_
        | with_reducible refine Df.eq ?_ ?_
        | with_reducible refine Df.and ?_ ?_
        | with_reducible refine Df.iff ?_ ?_
        | with_reducible refine Df.or ?_ ?_
        | with_reducible refine Df.not ?_
        | with_reducible refine Df.imp ?_ ?_
        | with_reducible refine Df.ex ?_
        | with_reducible refine Df.all ?_
        | with_reducible refine Df.nn ?_
        | with_reducible refine use5 dr ?_ ?_ ?_ ?_ ?_
    obtain ⟨U,hu,hr⟩ := relSet h A R dd
    have key (X Y : Dom m A) : Q ![X,Y] ↔ edge m U X.val Y.val := by
      refine Iff.trans ?_ (hr X Y).symm
      constructor
      · intro p
        obtain ⟨x,xi,xk,e⟩ := many X i k
        obtain ⟨y,yi,yk,f⟩ := many Y i k
        exact ⟨_,_,(H.name x X).mpr e,(H.name y Y).mpr f,fun z => xi (Subtype.ext z),
          fun z => xk (Subtype.ext z),fun z => yi (Subtype.ext z),fun z => yk (Subtype.ext z),
          (t i k a x y).mpr ((q x y xi xk yi yk).mpr (by rw [e,f];exact p))⟩
      · rintro ⟨x,y,hx,hy,xi,xk,yi,yk,u⟩
        let b : Wn m := ⟨x,H.num X x hx⟩
        let c : Wn m := ⟨y,H.num Y y hy⟩
        have z := (q b c (fun e => xi (congrArg Subtype.val e)) (fun e => xk (congrArg Subtype.val e))
          (fun e => yi (congrArg Subtype.val e)) (fun e => yk (congrArg Subtype.val e))).mp
          ((t i k a b c).mp u)
        rwa [(H.name b X).mp hx,(H.name c Y).mp hy] at z
    refine ⟨U,(hf U).mpr ⟨(hs U).mpr (fun p u => (ht p).mpr (hu p u)),
      i.val,k.val,a.val,i.property,k.property,a.property,fun e => ik (Subtype.ext e),?_⟩,key⟩
    intro X Y hX hY x y hx hy xi xk yi yk
    let J : Dom m A := ⟨X,hX⟩
    let K : Dom m A := ⟨Y,hY⟩
    let b : Wn m := ⟨x,H.num J x hx⟩
    let c : Wn m := ⟨y,H.num K y hy⟩
    refine (t i k a b c).trans ((q b c (fun e => xi (congrArg Subtype.val e))
      (fun e => xk (congrArg Subtype.val e)) (fun e => yi (congrArg Subtype.val e))
      (fun e => yk (congrArg Subtype.val e))).trans ?_)
    rw [(H.name b J).mp hx,(H.name c K).mp hy]
    exact (key J K).trans (ee U X Y).symm
  · rintro ⟨U,u,key⟩
    obtain ⟨i,k,a,hi,hk,ha,ik,v⟩ := ((hf U).mp u).2
    refine ⟨⟨i,hi⟩,⟨k,hk⟩,⟨a,ha⟩,fun e => ik (congrArg Subtype.val e),?_⟩
    intro x y xi xk yi yk
    exact (t ⟨i,hi⟩ ⟨k,hk⟩ ⟨a,ha⟩ x y).symm.trans
      ((v _ _ (μ x).property (μ y).property _ _ ((H.name x _).mpr rfl) ((H.name y _).mpr rfl)
        (fun e => xi (Subtype.ext e)) (fun e => xk (Subtype.ext e))
        (fun e => yi (Subtype.ext e)) (fun e => yk (Subtype.ext e))).trans
        ((ee U _ _).trans (key _ _).symm))
end PWNames
end

section
/-
# H3 ambient coding

Use PWNames.build h M d dp, where M is the point, d is PWPoint.Data and dp
is the definability conjunct of PWPoint.henkin. The conclusion below gives
the exact interface. Destructure it as ⟨A,E,μ,onto,eqμ,edgeμ,codes⟩.
After supplying many and the arity-one and arity-two equivalences, use
codes G many names1 names2 to obtain ⟨⟨B,hB⟩,⟨F,hF⟩⟩.
For the stronger fiber and product properties use PWNames.ambient followed
by PWNames.one and PWNames.two. The original membership relation m is used
for all ambient sets. No well-foundedness or external countability is needed.
-/
namespace PWNames
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory C14Cert RegArithmetic KLogic PWPoint
open scoped Classical
variable {V : Type} {m : V → V → Prop} {A : V} {g : Fin 4 → Wn m → Wn m → Wn m}
    {o : Wn m} {D P : Wn m → Prop} {μ : Wn m → Dom m A}

theorem build (h : Z V m) (M : Point g o D P) (d : Data g D)
    (dp : ∃ p : (Fin 1 → V) → Prop, Df m p ∧ ∀ a : Wn m, P a ↔ p ![a.val]) :
    ∃ A E, ∃ μ : Wn m → Dom m A, Function.Surjective μ ∧
      (∀ i j, μ i = μ j ↔ P (eq g i j)) ∧
      (∀ i j, graph m A E (μ i) (μ j) ↔ P (el g i j)) ∧
      ∀ G : ∀ n : ℕ, ((Fin n → Dom m A) → Prop) → Prop,
        (∀ (y : Dom m A) (i k : Wn m), ∃ x, x ≠ i ∧ x ≠ k ∧ μ x = y) →
        (∀ Q, G 1 Q ↔ Names1 g o μ P Q) →
        (∀ Q, G 2 Q ↔ Names2 g o μ P Q) →
        (∃ B, pwUnary m A B G) ∧ ∃ F, pwBinary m A F G := by
  obtain ⟨A,E,μ,H,q,r,_⟩ := ambient h M d dp
  exact ⟨A,E,μ,H.onto,q,r,fun _ many n1 n2 =>
    ⟨one h d dp H many n1,two h d dp H many n2⟩⟩
end PWNames
end

section
/- Replacement composition. Same-coordinate updates use the identity branch of changeAt. -/
namespace KLogic
variable {W : Type} {g : Fin 4 → W → W → W} {o : W} {D : W → Prop}
abbrev updateName [DecidableEq W] (i j x : W) := if i = x then j else x
abbrev changeAt [DecidableEq W] (g : Fin 4 → W → W → W) (o i j a : W) :=
  if i = j then a else sub g o i j a
namespace KHilbert
variable {S : Supply W} {i j k l a b c d : W}
lemma sameRefl (L : KHilbert g o D) (a : W) : Same g D a a := ⟨L.ident _,L.ident _⟩
lemma changeSelf [DecidableEq W] (L : KHilbert g o D) (i a : W) : Same g D (changeAt g o i i a) a := by
  simpa [changeAt] using L.sameRefl a
lemma linkNeg (L : KHilbert g o D) (p : Link g D i j a b) :
    Link g D i j (n g o a) (n g o b) := L.linkImp p (L.reflLink _ _ _)
lemma linkAnd (L : KHilbert g o D) (p : Link g D i j a b) (q : Link g D i j c d) :
    Link g D i j (an g o a c) (an g o b d) := L.linkNeg (L.linkImp p (L.linkNeg q))
lemma linkDia (L : KHilbert g o D) (s : Stable g D k (eq g i j)) (p : Link g D i j a b) :
    Link g D i j (ex g o k a) (ex g o k b) := L.linkNeg (L.linkBox s (L.linkNeg p))
lemma updated [DecidableEq W] (L : KHilbert g o D) (i j a : W) :
    D (im g (eq g i j) (eq g a (updateName i j a))) := by
  unfold updateName
  split
  · subst a
    exact L.ident _
  · exact L.mp (L.thm_K _ _) (L.eqRefl _)
lemma updatedNe [DecidableEq W] (i j a : W) (h : i ≠ j) : i ≠ updateName i j a := by
  unfold updateName
  split <;> assumption
lemma updatedEq [DecidableEq W] (L : KHilbert g o D) (i j a b : W) :
    Link g D i j (eq g a b) (eq g (updateName i j a) (updateName i j b)) :=
  ⟨L.guardEq (L.updated i j a) (L.updated i j b),
   L.guardEq (L.guardedSym (L.updated i j a)) (L.guardedSym (L.updated i j b))⟩
lemma changeEq [DecidableEq W] (L : KHilbert g o D) (S : Supply W) (i j a b : W) :
    Same g D (changeAt g o i j (eq g a b)) (eq g (updateName i j a) (updateName i j b)) := by
  by_cases h : i = j
  · subst j
    have e : ∀ x, updateName i i x = x := by intro x; unfold updateName; split <;> simp_all
    rw [e,e]; exact L.changeSelf _ _
  rw [changeAt,if_neg h]
  exact L.subUnique (L.goodEq S a b) (L.updatedEq i j a b)
    (L.stableEq _ _ _ (updatedNe i j a h) (updatedNe i j b h))
lemma changeEl [DecidableEq W] (L : KHilbert g o D) (S : Supply W) (i j a b : W) :
    Same g D (changeAt g o i j (el g a b)) (el g (updateName i j a) (updateName i j b)) := by
  by_cases h : i = j
  · subst j
    have e : ∀ x, updateName i i x = x := by intro x; unfold updateName; split <;> simp_all
    rw [e,e]; exact L.changeSelf _ _
  rw [changeAt,if_neg h]
  exact L.subUnique (L.goodEl S a b)
    ⟨L.guardEl (L.updated i j a) (L.updated i j b),
     L.guardEl (L.guardedSym (L.updated i j a)) (L.guardedSym (L.updated i j b))⟩
    (L.stableEl _ _ _ (updatedNe i j a h) (updatedNe i j b h))
lemma compose [DecidableEq W] (L : KHilbert g o D) (p : Good S g D a) (h : k ≠ l)
    (hi : i ≠ k) (hl : i ≠ l) (j : W) :
    Same g D (sub g o k l (sub g o i j a))
      (sub g o i (updateName k l j) (sub g o k l a)) := by
  have r := L.updatedEq k l i j
  rw [updateName,if_neg hi.symm] at r
  exact L.subUnique (L.goodSub p i j)
    (L.linkDia (L.stableEq k l i hi hl) (L.linkAnd r (L.subLink p h)))
    (L.subFresh (L.subStable p k l) hi.symm (updatedNe k l j h))
lemma interchange [DecidableEq W] (L : KHilbert g o D) (p : Good S g D a) (h : k ≠ l)
    (hi : i ≠ k) (hl : i ≠ l) (hj : k ≠ j) :
    Same g D (sub g o k l (sub g o i j a)) (sub g o i j (sub g o k l a)) := by
  simpa [updateName,hj] using L.compose p h hi hl j
lemma overwrite (L : KHilbert g o D) (p : Good S g D a) (i j k : W) :
    Same g D (sub g o i k (sub g o i j a)) (sub g o i j a) :=
  L.subVac (L.goodSub p i j) (L.subStable p i j) k
lemma instantiate [DecidableEq W] (L : KHilbert g o D) (p : Good S g D a) (i j : W) :
    D (im g (al g i a) (changeAt g o i j a)) := by
  unfold changeAt
  split
  · exact L.fullT p i
  · exact L.specLink (L.subLink p (by assumption)) (L.subStable p i j)
lemma introduce [DecidableEq W] (L : KHilbert g o D) (p : Good S g D a) (i j : W) :
    D (im g (changeAt g o i j a) (ex g o i a)) := by
  unfold changeAt
  split
  · exact L.fullIntro p i
  · exact L.diaMono i (L.right _ _)
end KHilbert
end KLogic
end

section
/- Definability of the fresh-copy test over the numbers of the model. -/
namespace KLogic.Internal
open RegArithmetic C14Cert FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OMA.R_Constant14_c14_upper_bound_R1_H2_R2_H1_R1_H2_R1
open scoped Classical
variable {V : Type} {m : V → V → Prop} {k : ℕ}
abbrev Num (m : V → V → Prop) := {x // exN.choose m x}
abbrev Holds (m : V → V → Prop) (θ : SetTheorySemisentence 1) (a : Num m) :=
  exEv.choose m ![a.val] Empty.elim θ
def Val (a : (Fin k → V) → Num m) :=
  Df m (fun e : Fin (k+1) → V => (a (fun i => e i.succ)).val = e 0)
abbrev proj [DecidablePred (exN.choose m)] (o : Num m) (x : V) : Num m :=
  if h : exN.choose m x then ⟨x,h⟩ else o
lemma projVal (o x : Num m) : proj o x.val = x := by simp [proj,x.property]
variable [Nonempty V]
lemma valVar (o : Num m) (i : Fin k) : Val (fun e => proj o (e i)) := by
  have p := Df.nn (m := m) (Tm.v i.succ)
  refine Df.of ((p.and (Df.eq (Tm.v i.succ) (Tm.v 0))).or
    (p.not.and (Df.eq (Tm.c o.val) (Tm.v 0)))) ?_
  intro e
  change _ ↔ (proj o (e i.succ)).val = e 0
  have h : exN.choose m (e i.succ) ↔ Nn m (e i.succ) := exN.choose_spec m _
  by_cases q : exN.choose m (e i.succ)
  · simp [proj,q,h.mp q]
  · simp [proj,q,mt h.mpr q]
omit [Nonempty V] in
lemma valRel {a : (Fin k → V) → Num m} (ha : Val a) {n}
    (t : Fin k → (Fin n → V) → V) (ht : ∀ i, Tm (t i)) (j : Fin n) :
    Df m (fun e => (a (fun i => t i e)).val = e j) := by
  unfold Val at ha
  exact ha.sub ((fun e => e j) :> t) (by
    intro i; cases i using Fin.cases with
    | zero => exact Tm.v j
    | succ i => exact ht i)
variable {g : Fin 4 → Num m → Num m → Num m}
def DefOps (g : Fin 4 → Num m → Num m → Num m) :=
  ∃ κ : Fin 4 → SetTheorySemisentence 3, ∀ i a b c, g i a b = c ↔
    exEv.choose m ![a.val,b.val,c.val] Empty.elim (κ i)
lemma valOp (G : DefOps g) (i : Fin 4) {a b : (Fin k → V) → Num m}
    (ha : Val a) (hb : Val b) : Val (fun e => g i (a e) (b e)) := by
  obtain ⟨κ,hκ⟩ := G
  let t := fun (j : Fin k) (e : Fin (k+3) → V) => e j.succ.succ.succ
  have ht : ∀ j, Tm (t j) := fun _ => Tm.v _
  have u : Un 3 (fun _ r e => exEv.choose r ![e 0,e 1,e 2] Empty.elim (κ i)) := by
    refine ⟨(κ i),fun _ _ e => ?_⟩
    have he : ![e 0,e 1,e 2] = e := by funext j; fin_cases j <;> rfl
    dsimp only; rw [he]
  have r : Df m (fun e : Fin (k+3) → V => exEv.choose m ![e 1,e 0,e 2] Empty.elim (κ i)) :=
    Un.df3 (p := fun _ r x y z => exEv.choose r ![x,y,z] Empty.elim (κ i)) u (Tm.v 1) (Tm.v 0) (Tm.v 2)
  unfold Val
  refine Df.of (R := fun e : Fin (k+1) → V => ∃ x y,
    (a (fun j => e j.succ)).val = x ∧ (b (fun j => e j.succ)).val = y ∧
    Nn m (e 0) ∧ exEv.choose m ![x,y,e 0] Empty.elim (κ i)) ?_ ?_
  · apply Df.ex
    apply Df.ex
    exact (valRel ha t ht 1).and ((valRel hb t ht 0).and ((Df.nn (Tm.v 2)).and r))
  · intro e
    let x := a (fun j => e j.succ)
    let y := b (fun j => e j.succ)
    constructor
    · rintro ⟨_,_,rfl,rfl,hn,h⟩
      exact congrArg Subtype.val ((hκ i x y ⟨e 0,(exN.choose_spec m _).mpr hn⟩).mpr h)
    · intro h
      change (g i x y).val = e 0 at h
      refine ⟨_,_,rfl,rfl,?_,?_⟩
      · rw [← h]; exact (exN.choose_spec m _).mp (g i x y).property
      · rw [← h]; exact (hκ i x y _).mp rfl
lemma valHolds (θ : SetTheorySemisentence 1) {a : (Fin k → V) → Num m} (ha : Val a) :
    Df m (fun e => Holds m θ (a e)) := by
  have u : Un 1 (fun _ r e => exEv.choose r ![e 0] Empty.elim θ) := by
    refine ⟨θ,fun _ _ e => ?_⟩
    have he : ![e 0] = e := by funext j; fin_cases j; rfl
    dsimp only; rw [he]
  refine Df.of (R := fun e => ∃ x, (a e).val = x ∧ exEv.choose m ![x] Empty.elim θ) ?_ ?_
  · apply Df.ex
    exact Df.and ha (Un.df1 (p := fun _ r x => exEv.choose r ![x] Empty.elim θ) u (Tm.v 0))
  · intro e; simp [Holds]
end KLogic.Internal
end

section
/- The tail filter is defined by an internal bound, even for nonstandard numbers. -/
namespace KLogic.Internal
open RegArithmetic C14Cert FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Filter
open OMA.R_Constant14_c14_upper_bound_R1_H2_R2_H1_R1_H2_R1
open scoped Classical
variable {V : Type} {m : V → V → Prop} {k : ℕ} {g : Fin 4 → Num m → Num m → Num m}
abbrev LtN (a b : Num m) := m a.val b.val
lemma tails (h : Z V m) (o : Num m) (up : ∀ a b : Num m, ∃ c, LtN a c ∧ LtN b c) :
    ∃ S : Supply (Num m), ∀ P : Num m → Prop,
      (∀ᶠ j in S.tail, P j) ↔ ∃ x, ∀ j, LtN x j → P j := by
  have := h.ne
  have tr : ∀ a b c : Num m, LtN a b → LtN b c → LtN a c :=
    fun a b c u v => (h.ntr ((exN.choose_spec m _).mp c.property) _ v).2 _ u
  have irr : ∀ a : Num m, ¬ LtN a a := fun a =>
    h.sind (R := fun x => ¬ m x x) (Df.mem (Tm.v 0) (Tm.v 0)).not
      (fun x _ ih hx => ih x hx hx) ((exN.choose_spec m _).mp a.property)
  let F : Filter (Num m) := {
    sets := {s | ∃ x, ∀ j, LtN x j → j ∈ s}
    univ_sets := ⟨o,fun _ _ => trivial⟩
    sets_of_superset := by
      rintro s t ⟨x,hx⟩ sub
      exact ⟨x,fun j hj => sub (hx j hj)⟩
    inter_sets := by
      rintro s t ⟨x,hx⟩ ⟨y,hy⟩
      obtain ⟨z,xz,yz⟩ := up x y
      exact ⟨z,fun j hj => ⟨hx j (tr _ _ _ xz hj),hy j (tr _ _ _ yz hj)⟩⟩ }
  have live : F.NeBot := by
    refine ⟨fun he => ?_⟩
    have emp : (∅ : Set (Num m)) ∈ F := by rw [he]; simp
    obtain ⟨x,hx⟩ := emp
    obtain ⟨z,hz,_⟩ := up x x
    exact hx z hz
  exact ⟨⟨F,live,fun a => ⟨a,fun j hj e => irr a (e ▸ hj)⟩⟩,fun _ => Iff.rfl⟩

variable [Nonempty V]
lemma dfCopy (G : DefOps g) (θ : SetTheorySemisentence 1)
    {i j a b : (Fin k → V) → Num m} (hi : Val i) (hj : Val j) (ha : Val a) (hb : Val b) :
    Df m (fun e => Copy g (Holds m θ) (i e) (j e) (a e) (b e)) := by
  have r := valOp G 3 hi hj
  refine Df.of (((valHolds θ (valOp G 0 r (valOp G 0 ha hb))).and
    (valHolds θ (valOp G 0 r (valOp G 0 hb ha)))).and
    ((valHolds θ (valOp G 0 ha (valOp G 2 hj ha))).and
    (valHolds θ (valOp G 0 hb (valOp G 2 hi hb))))) ?_
  intro e
  exact ⟨fun p => ⟨⟨p.1.1,p.1.2⟩,p.2.1,p.2.2⟩,fun p => ⟨⟨p.fw,p.bw⟩,p.src,p.dst⟩⟩
lemma dfGood (G : DefOps g) (θ : SetTheorySemisentence 1) (o : Num m)
    (S : Supply (Num m)) (tail : ∀ P : Num m → Prop,
      (∀ᶠ j in S.tail, P j) ↔ ∃ x, ∀ j, LtN x j → P j) :
    Df m (fun e : Fin 1 → V => Good S g (Holds m θ) (proj o (e 0))) := by
  refine Df.of (R := fun e : Fin 1 → V => ∀ i : V, ∃ x, Nn m x ∧
    ∀ j, Nn m j → m x j → ∃ b, Copy g (Holds m θ) (proj o i) (proj o j)
      (proj o (e 0)) (proj o b)) ?_ ?_
  · apply Df.all
    apply Df.ex
    apply Df.and (Df.nn (Tm.v 0))
    apply Df.all
    apply Df.imp (Df.nn (Tm.v 0))
    apply Df.imp (Df.mem (Tm.v 1) (Tm.v 0))
    apply Df.ex
    exact dfCopy G θ (valVar o 3) (valVar o 1) (valVar o 4) (valVar o 0)
  · intro e
    constructor
    · intro p i
      obtain ⟨x,hx,r⟩ := p i.val
      rw [projVal] at r
      apply (tail _).mpr
      refine ⟨⟨x,(exN.choose_spec m x).mpr hx⟩,fun j hj => ?_⟩
      obtain ⟨b,hb⟩ := r j.val ((exN.choose_spec m _).mp j.property) hj
      rw [projVal] at hb
      exact ⟨_,hb⟩
    · intro p i
      obtain ⟨x,hx⟩ := (tail _).mp (p (proj o i))
      refine ⟨x.val,(exN.choose_spec m _).mp x.property,fun j hn hj => ?_⟩
      let y : Num m := ⟨j,(exN.choose_spec m _).mpr hn⟩
      obtain ⟨b,hb⟩ := hx y hj
      refine ⟨b.val,?_⟩
      rw [projVal,show proj o j = y from projVal o y]
      exact hb
end KLogic.Internal
end

section
/- Every code of the H3 calculus admits arbitrarily fresh copies. -/
namespace KLogic.Internal
open RegArithmetic C14Cert FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Filter
open OMA.R_Constant14_c14_upper_bound_R1_H2_R2_H1_R1_H2_R1
open scoped Classical
variable {V : Type} {m : V → V → Prop} {g : Fin 4 → Num m → Num m → Num m}
theorem allGood (h : Z V m) (G : DefOps g) (θ : SetTheorySemisentence 1)
    (cal : exCal.choose LtN g (Holds m θ)) :
    ∃ o S, KHilbert g o (Holds m θ) ∧ (∀ a, Good S g (Holds m θ) a) ∧
      ∀ P : Num m → Prop, (∀ᶠ j in S.tail, P j) ↔ ∃ x, ∀ j, LtN x j → P j := by
  have := h.ne
  obtain ⟨o,_,gr,cov,ho,hf,hm,hg,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ :=
    (exCal.choose_spec _ _ _).mp cal
  have L : KHilbert g o (Holds m θ) :=
    ⟨ho,hf,fun {a b} => hm a b,fun i {a} => hg i a,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩
  have up : ∀ a b : Num m, ∃ c, LtN a c ∧ LtN b c := by
    intro a b
    exact ⟨g 1 a b,(gr 1 a b).resolve_right (fun p => one_ne_zero p.1)⟩
  obtain ⟨S,tail⟩ := tails h o up
  refine ⟨o,S,L,?_,tail⟩
  have base : Good S g (Holds m θ) o := by
    have st : ∀ i, Stable g (Holds m θ) i o :=
      fun i => L.mp (L.thm_K _ _) (L.gen i L.truth)
    exact fun i => Eventually.of_forall fun j => ⟨o,L.reflLink i j o,st j,st i⟩
  let R := fun x => Good S g (Holds m θ) (proj o x)
  have step : ∀ x, Nn m x → (∀ y, m y x → R y) → R x := by
    intro x hx ih
    let a : Num m := ⟨x,(exN.choose_spec m x).mpr hx⟩
    have pred : ∀ b, LtN b a → Good S g (Holds m θ) b := by
      intro b hb
      have u := ih b.val hb
      unfold R at u
      rwa [projVal] at u
    change Good S g (Holds m θ) (proj o a.val)
    rw [projVal]
    obtain ⟨i,b,c,e⟩ := cov a
    rw [← e] at pred ⊢
    rcases gr i b c with ⟨hb,hc⟩ | ⟨_,_,_,he⟩
    · have pb := pred b hb
      have pc := pred c hc
      fin_cases i
      · exact L.goodImp pb pc
      · exact L.goodEl S b c
      · exact L.goodBox pc b
      · exact L.goodEq S b c
    · rwa [he]
  intro a
  have z := h.sind (R := R) (dfGood G θ o S tail) step ((exN.choose_spec m _).mp a.property)
  unfold R at z
  rwa [projVal] at z
end KLogic.Internal
end

section
/- Pointwise assignment change and the exact witness premise for quantifier truth. -/
namespace KLogic
variable {W : Type} {g : Fin 4 → W → W → W} {o : W} {D P : W → Prop}
namespace Point
lemma same (M : Point g o D P) {a b : W} (p : Same g D a b) : P a ↔ P b :=
  ⟨M.mp (M.base p.fw),M.mp (M.base p.bw)⟩
variable [DecidableEq W] {S : Supply W}
def Witnessed (g : Fin 4 → W → W → W) (o : W) (P : W → Prop) :=
  ∀ i a, P (ex g o i a) → ∃ j, P (changeAt g o i j a)
lemma shift (M : Point g o D P) (good : ∀ a, Good S g D a) (i j : W) :
    Point g o D (fun a => P (changeAt g o i j a)) := by
  by_cases e : i = j
  · subst j
    simpa [changeAt] using M
  have L := M.laws
  have imp' : ∀ a b, P (changeAt g o i j (im g a b)) ↔
      (P (changeAt g o i j a) → P (changeAt g o i j b)) := by
    intro a b
    simp only [changeAt,if_neg e]
    exact (M.same (L.subImp (good a) (good b) e)).trans (M.imp _ _)
  have ff : ¬ P (changeAt g o i j (f g o)) := by
    simp only [changeAt,if_neg e]
    exact fun h => M.proper ((M.same (L.subVac (good _) (L.explosion _) j)).mp h)
  refine ⟨L,fun {a} h => M.base (L.mp (L.instantiate (good a) i j) (L.gen i h)),
    fun {a b} => (imp' a b).mp,ff,?_⟩
  intro a
  by_cases h : P (changeAt g o i j a)
  · exact .inl h
  · exact .inr ((imp' a _).mpr (fun u => (h u).elim))
lemma exTruth (M : Point g o D P) (good : ∀ a, Good S g D a)
    (w : Witnessed g o P) (i a : W) :
    P (ex g o i a) ↔ ∃ j, P (changeAt g o i j a) :=
  ⟨w i a,fun ⟨j,h⟩ => M.mp (M.base (M.laws.introduce (good a) i j)) h⟩
lemma allTruth (M : Point g o D P) (good : ∀ a, Good S g D a)
    (w : Witnessed g o P) (i a : W) :
    P (al g i a) ↔ ∀ j, P (changeAt g o i j a) := by
  refine ⟨fun h j => M.mp (M.base (M.laws.instantiate (good a) i j)) h,?_⟩
  intro h
  by_contra hn
  have p : P (ex g o i (n g o a)) :=
    (M.neg _).mpr (fun u => hn (M.mp (M.base (M.laws.boxMono i (M.laws.dne a))) u))
  obtain ⟨j,hj⟩ := w _ _ p
  exact ((M.shift good i j).neg a).mp hj (h j)
end Point
end KLogic
end

section
/- Cofinal fresh Henkin steps for the internal iteration. -/
namespace KLogic.KHilbert
open Filter
variable {W : Type} {g : Fin 4 → W → W → W} {o : W} {D : W → Prop} {S : Supply W}
lemma freshEx (L : KHilbert g o D) {j a : W} (s : Stable g D j a) (i : W) :
    D (im g (ex g o i a) (ex g o j (sub g o i j a))) := by
  have h : D (im g a (ex g o j (an g o (eq g i j) a))) := by
    have e := L.mp (L.diaMono j (L.eqSymm j i)) (L.row1 j i)
    have t : D (im g (an g o a (eq g i j)) (an g o (eq g i j) a)) :=
      L.prove (L.pair (.mp (.th (L.right _ _)) .here) (.mp (.th (L.left _ _)) .here))
    exact L.trans (L.prove (L.pair .here (.th e))) (L.trans (L.combine s _) (L.diaMono j t))
  exact L.trans (L.diaMono i h) (L.commute i j _)
lemma witnessStep (L : KHilbert g o D) (good : ∀ a, Good S g D a) {lt : W → W → Prop}
    (tail : ∀ P : W → Prop, (∀ᶠ j in S.tail, P j) ↔ ∃ x, ∀ j, lt x j → P j)
    (c : W) (hc : Live g o D c) (i a k : W) :
    ∃ j, lt k j ∧ Live g o D (an g o c (im g (ex g o i a) (sub g o i j a))) := by
  have := S.live
  have up := (tail (lt k)).mpr ⟨k,fun _ h => h⟩
  obtain ⟨j,hj,⟨_,p⟩,_,q⟩ := (up.and ((good c i).and (good a i))).exists
  refine ⟨j,hj,?_⟩
  rcases L.decideStep hc (ex g o i a) with u | u
  · have v := L.liveMono (L.prove (L.pair (.mp (.th (L.left _ _)) .here)
      (.mp (.th (L.freshEx q.src i)) (.mp (.th (L.right _ _)) .here)))) u
    have w := L.realize p.src v
    exact L.liveMono (L.prove (L.pair (.mp (.th (L.left _ _)) .here)
      (L.ded (.mp (.th (L.right _ _)) Der.here.push)))) w
  · exact L.liveMono (L.prove (L.pair (.mp (.th (L.left _ _)) .here)
      (L.ded (.mp (.th (L.explosion _)) (.mp (.mp (.th (L.right _ _)) Der.here.push) .here))))) u
end KLogic.KHilbert
end

section
/- Complete points with an abundant supply of names and witnesses. -/
namespace KLogic
open Filter
open scoped Classical
variable {W A : Type}
def Rich (g : Fin 4 → W → W → W) (o : W) (P : W → Prop) :=
  ∀ i a, P (ex g o i a) → ∀ F : Finset W, ∃ j, j ∉ F ∧ P (sub g o i j a)
structure State (S : Supply W) (g : Fin 4 → W → W → W) (o : W) (D : W → Prop)
    (R : A → A → Prop) where
  P : W → Prop
  μ : W → A
  point : Point g o D P
  good : ∀ a, Good S g D a
  eqTruth : ∀ i j, P (eq g i j) ↔ μ i = μ j
  elTruth : ∀ i j, P (el g i j) ↔ R (μ i) (μ j)
  names : ∀ d, ∀ F : Finset W, ∃ j, j ∉ F ∧ μ j = d
  witnesses : Rich g o P
variable {S : Supply W} {g : Fin 4 → W → W → W} {o : W} {D P : W → Prop}
    {R : A → A → Prop}
lemma richOfTail {lt : W → W → Prop}
    (tail : ∀ Q : W → Prop, (∀ᶠ j in S.tail, Q j) ↔ ∃ x, ∀ j, lt x j → Q j)
    (w : ∀ i a k, P (ex g o i a) → ∃ j, lt k j ∧ P (sub g o i j a)) : Rich g o P := by
  intro i a h F
  have hf : ∀ᶠ j in S.tail, j ∉ F := by
    induction F using Finset.induction_on with
    | empty => exact Eventually.of_forall (by simp)
    | @insert x F _ ih =>
      filter_upwards [ih,S.avoid x] with j hj hx
      exact fun e => (Finset.mem_insert.mp e).elim hx hj
  obtain ⟨k,hk⟩ := (tail _).mp hf
  obtain ⟨j,hj,p⟩ := w i a k h
  exact ⟨j,hk j hj,p⟩
namespace Point
lemma abundant (M : Point g o D P) (S : Supply W) (w : Rich g o P) (μ : W → A)
    (sur : Function.Surjective μ) (E : ∀ i j, P (eq g i j) ↔ μ i = μ j)
    (d : A) (F : Finset W) : ∃ j, j ∉ F ∧ μ j = d := by
  obtain ⟨b,rfl⟩ := sur d
  have := S.live
  obtain ⟨i,hi⟩ := (S.avoid b).exists
  obtain ⟨j,hj,h⟩ := w i _ (M.base (M.laws.row1 i b)) (insert i F)
  obtain ⟨hji,hjf⟩ := not_or.mp (mt Finset.mem_insert.mpr hj)
  have e := M.laws.changeEq S i j i b
  simp only [changeAt,if_neg (Ne.symm hji),updateName,if_neg hi] at e
  exact ⟨j,hjf,(E j b).mp ((M.same e).mp h)⟩
lemma targetEq (M : Point g o D P) {i j l : W} (hj : i ≠ j) (hl : i ≠ l)
    (e : P (eq g j l)) (a : W) : P (sub g o i j a) ↔ P (sub g o i l a) := by
  have L := M.laws
  have r := L.mp (L.thm_K _ (eq g j l)) (L.eqRefl i)
  have t := L.ident (eq g j l)
  have z : Link g D j l (eq g i j) (eq g i l) :=
    ⟨L.guardEq r t,L.guardEq r (L.guardedSym t)⟩
  have u := L.linkDia (L.stableEq j l i hj hl) (L.linkAnd z (L.reflLink j l a))
  exact ⟨M.mp (M.mp (M.base u.fw) e),M.mp (M.mp (M.base u.bw) e)⟩
end Point
namespace State
lemma ext {s t : State S g o D R} (p : ∀ a, s.P a ↔ t.P a) (h : ∀ i, s.μ i = t.μ i) : s = t := by
  have ep : s.P = t.P := funext fun a => propext (p a)
  have em := funext h
  cases s; cases t; cases ep; cases em; rfl
variable (s : State S g o D R)
lemma chooseName (i k : W) (d : A) : ∃ j, i ≠ j ∧ k ≠ j ∧ s.μ j = d := by
  obtain ⟨j,hj,e⟩ := s.names d {i,k}
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hj
  exact ⟨j,Ne.symm hj.1,Ne.symm hj.2,e⟩
lemma subEq {i j l : W} (hj : i ≠ j) (hl : i ≠ l) (e : s.μ j = s.μ l) (a : W) :
    s.P (sub g o i j a) ↔ s.P (sub g o i l a) :=
  s.point.targetEq hj hl ((s.eqTruth _ _).mpr e) a
end State
end KLogic
end

section
/- A state update is defined relationally to avoid any choice of representatives. -/
namespace KLogic.State
open scoped Classical
variable {W A : Type} {S : Supply W} {g : Fin 4 → W → W → W} {o : W} {D : W → Prop}
    {R : A → A → Prop} (s : State S g o D R)
def atName (i : W) (d : A) (a : W) := ∃ j, i ≠ j ∧ s.μ j = d ∧ s.P (sub g o i j a)
lemma atSpec (i : W) (d : A) (j : W) (h : i ≠ j) (e : s.μ j = d) (a : W) :
    s.atName i d a ↔ s.P (sub g o i j a) := by
  refine ⟨?_,fun p => ⟨j,h,e,p⟩⟩
  rintro ⟨l,hl,el,p⟩
  exact (s.subEq hl h (el.trans e.symm) a).mp p
lemma richAt (i : W) (d : A) : Rich g o (s.atName i d) := by
  intro k a h F
  obtain ⟨j,hi,hk,e⟩ := s.chooseName i k d
  have u := (s.atSpec i d j hi e _).mp h
  have L := s.point.laws
  by_cases r : k = i
  · subst k
    have t := L.subVac (s.good (ex g o i a)) (L.fullFive (s.good (n g o a)) i) j
    obtain ⟨l,hl,p⟩ := s.witnesses i a ((s.point.same t).mp u) F
    exact ⟨l,hl,(s.atSpec i d j hi e _).mpr ((s.point.same (L.overwrite (s.good a) i l j)).mpr p)⟩
  · have t := L.subUnique (s.good (ex g o k a))
      (L.linkDia (L.stableEq i j k r hk) (L.subLink (s.good a) hi))
      (L.stableDia k (L.subStable (s.good a) i j))
    obtain ⟨l,hl,p⟩ := s.witnesses k _ ((s.point.same t).mp u) (insert i F)
    obtain ⟨hli,hlf⟩ := not_or.mp (mt Finset.mem_insert.mpr hl)
    exact ⟨l,hlf,(s.atSpec i d j hi e _).mpr
      ((s.point.same (L.interchange (s.good a) hi r hk (Ne.symm hli))).mpr p)⟩
variable [DecidableEq W]
lemma atChange (i : W) (d : A) (j : W) (h : i ≠ j) (e : s.μ j = d) :
    s.atName i d = fun a => s.P (changeAt g o i j a) := by
  funext a
  simp only [changeAt,if_neg h]
  exact propext (s.atSpec i d j h e a)
lemma newName (i : W) (d : A) (j : W) (e : s.μ j = d) (a : W) :
    s.μ (updateName i j a) = Function.update s.μ i d a := by
  by_cases h : i = a
  · subst a; simp [updateName,e]
  · simp [updateName,h,Ne.symm h]
def update (i : W) (d : A) : State S g o D R where
  P := s.atName i d
  μ := Function.update s.μ i d
  point := by
    obtain ⟨j,h,_,e⟩ := s.chooseName i i d
    rw [s.atChange i d j h e]
    exact s.point.shift s.good i j
  good := s.good
  eqTruth := by
    intro a b
    obtain ⟨j,h,_,e⟩ := s.chooseName i i d
    rw [s.atChange i d j h e]
    exact (s.point.same (s.point.laws.changeEq S i j a b)).trans
      (by rw [s.eqTruth,s.newName i d j e,s.newName i d j e])
  elTruth := by
    intro a b
    obtain ⟨j,h,_,e⟩ := s.chooseName i i d
    rw [s.atChange i d j h e]
    exact (s.point.same (s.point.laws.changeEl S i j a b)).trans
      (by rw [s.elTruth,s.newName i d j e,s.newName i d j e])
  names := by
    intro x F
    obtain ⟨l,hl,p⟩ := s.names x (insert i F)
    obtain ⟨hli,hlf⟩ := not_or.mp (mt Finset.mem_insert.mpr hl)
    exact ⟨l,hlf,by rw [Function.update_of_ne hli,p]⟩
  witnesses := s.richAt i d
lemma updateMu (i : W) (d : A) : (s.update i d).μ = Function.update s.μ i d := rfl
lemma updateP (i : W) (d : A) (j : W) (h : i ≠ j) (e : s.μ j = d) (a : W) :
    (s.update i d).P a ↔ s.P (sub g o i j a) := s.atSpec i d j h e a
end KLogic.State
end

section
/- The assignment laws hold as equalities of complete states. -/
namespace KLogic.State
variable {W A : Type} {S : Supply W} {g : Fin 4 → W → W → W} {o : W} {D : W → Prop}
    {R : A → A → Prop} (s : State S g o D R) [DecidableEq W]
lemma identity (i : W) : s.update i (s.μ i) = s := by
  obtain ⟨j,h,_,e⟩ := s.chooseName i i (s.μ i)
  apply State.ext
  · intro a
    rw [s.updateP i _ j h e]
    have r := s.point.laws.subLink (s.good a) h
    have t := (s.eqTruth i j).mpr e.symm
    exact ⟨s.point.mp (s.point.mp (s.point.base r.bw) t),
      s.point.mp (s.point.mp (s.point.base r.fw) t)⟩
  · intro k; simp [updateMu]
lemma overwrite (i : W) (d e : A) : (s.update i d).update i e = s.update i e := by
  obtain ⟨j,hj,_,u⟩ := s.chooseName i i d
  obtain ⟨l,hl,_,v⟩ := s.chooseName i i e
  have v' : (s.update i d).μ l = e := by rw [updateMu,Function.update_of_ne hl.symm,v]
  apply State.ext
  · intro a
    rw [(s.update i d).updateP i e l hl v',s.updateP i d j hj u,s.updateP i e l hl v]
    exact s.point.same (s.point.laws.overwrite (s.good a) i l j)
  · intro k; simp [updateMu]
lemma commute (i k : W) (d e : A) (hik : i ≠ k) :
    (s.update i d).update k e = (s.update k e).update i d := by
  obtain ⟨j,hj,kj,u⟩ := s.chooseName i k d
  obtain ⟨l,hl,il,v⟩ := s.chooseName k i e
  have v' : (s.update i d).μ l = e := by rw [updateMu,Function.update_of_ne il.symm,v]
  have u' : (s.update k e).μ j = d := by rw [updateMu,Function.update_of_ne kj.symm,u]
  apply State.ext
  · intro a
    rw [(s.update i d).updateP k e l hl v',s.updateP i d j hj u,
      (s.update k e).updateP i d j hj u',s.updateP k e l hl v]
    exact s.point.same (s.point.laws.interchange (s.good a) hj hik.symm kj il)
  · intro x
    by_cases h : x = i
    · subst x; simp [updateMu,hik]
    · by_cases r : x = k
      · subst x; simp [updateMu,hik.symm]
      · simp [updateMu,h,r]
lemma exTruth (i a : W) : s.P (ex g o i a) ↔ ∃ d, (s.update i d).P a := by
  constructor
  · intro h
    obtain ⟨j,hj,p⟩ := s.witnesses i a h {i}
    have hi : i ≠ j := fun e => hj (Finset.mem_singleton.mpr e.symm)
    exact ⟨s.μ j,(s.updateP i _ j hi rfl a).mpr p⟩
  · rintro ⟨d,h⟩
    obtain ⟨j,hj,_,e⟩ := s.chooseName i i d
    exact s.point.mp (s.point.base (s.point.laws.diaMono i (s.point.laws.right _ _)))
      ((s.updateP i d j hj e a).mp h)
end KLogic.State

namespace KLogic.State
open Filter
variable {W A : Type} {S : Supply W} {g : Fin 4 → W → W → W} {o : W} {D P : W → Prop}
    {R : A → A → Prop}
def initial (M : Point g o D P) (good : ∀ a, Good S g D a)
    {lt : W → W → Prop} (tail : ∀ Q : W → Prop,
      (∀ᶠ j in S.tail, Q j) ↔ ∃ x, ∀ j, lt x j → Q j)
    (w : ∀ i a k, P (ex g o i a) → ∃ j, lt k j ∧ P (sub g o i j a))
    (μ : W → A) (sur : Function.Surjective μ)
    (E : ∀ i j, P (eq g i j) ↔ μ i = μ j)
    (B : ∀ i j, P (el g i j) ↔ R (μ i) (μ j)) : State S g o D R :=
  ⟨P,μ,M,good,E,B,M.abundant S (richOfTail tail w) μ sur E,richOfTail tail w⟩
variable (s : State S g o D R) [DecidableEq W]
lemma allTruth (i a : W) : s.P (al g i a) ↔ ∀ d, (s.update i d).P a := by
  have w : Point.Witnessed g o s.P := by
    intro k b h
    obtain ⟨j,hj,p⟩ := s.witnesses k b h {k}
    have r : k ≠ j := fun e => hj (Finset.mem_singleton.mpr e.symm)
    exact ⟨j,by simpa only [changeAt,if_neg r] using p⟩
  rw [s.point.allTruth s.good w]
  constructor
  · intro h d
    obtain ⟨j,hj,_,e⟩ := s.chooseName i i d
    rw [s.updateP i d j hj e]
    simpa only [changeAt,if_neg hj] using h j
  · intro h j
    by_cases e : i = j
    · subst j
      simpa only [changeAt,if_true,eq_self,s.identity i] using h (s.μ i)
    · rw [changeAt,if_neg e]
      exact (s.updateP i _ j e rfl a).mp (h (s.μ j))
end KLogic.State
end

section
/- Transfer of the collection clause of Glazer's ninth row to binary relations. -/
namespace KLogic.State
variable {W A : Type} {S : Supply W} {g : Fin 4 → W → W → W} {o : W} {D : W → Prop}
    {R : A → A → Prop} (s : State S g o D R) [DecidableEq W]

lemma unaffected {i p : W} (h : Stable g D i p) (x : A) :
    (s.update i x).P p ↔ s.P p := by
  obtain ⟨j,hj,_,e⟩ := s.chooseName i i x
  exact (s.updateP i x j hj e p).trans (s.point.same (s.point.laws.subVac (s.good p) h j))

set_option maxHeartbeats 1000000 in
theorem schema
    (aux : ∀ i k p : W, ∃ c, c ≠ i ∧ c ≠ k ∧ Same g D c p ∧ Stable g D c c)
    (P : (Fin 2 → A) → Prop)
    (rep : ∃ i k p, i ≠ k ∧ ∀ x y, ((s.update i x).update k y).P p ↔ P ![x,y])
    (a b : A) : let F := fun x y => P ![x,y]
      ∃ C, (F a b → R b C) ∧ ∀ u, R u C → (∃ x, F x u) ∧
        ∀ x, (∀ z, R z x → R z u) → ∀ y, F x y → ∃ z, F x z ∧ R z C := by
  obtain ⟨i,k,p,hik,hp⟩ := rep
  obtain ⟨c,hi,hk,same,stable⟩ := aux i k p
  let t := fun x y C : A => ((s.update i x).update k y).update c C
  have tx (x y C z : A) : (t x y C).update i z = t z y C := by
    unfold t
    rw [commute _ c i C z hi,commute _ k i y z hik.symm,overwrite]
  have ty (x y C z : A) : (t x y C).update k z = t x z C := by
    unfold t
    rw [commute _ c k C z hk,overwrite]
  have rel (x y C : A) : (t x y C).P c ↔ P ![x,y] :=
    (unaffected _ stable C).trans
      ((((s.update i x).update k y).point.same same).trans (hp x y))
  have member (x y C : A) : (t x y C).P (el g k c) ↔ R y C := by
    rw [elTruth]
    simp [t,updateMu,hk.symm]
  have subset (x y C : A) (h : ∀ z, R z x → R z y) :
      (t x y C).P (al g c (im g (el g c i) (el g c k))) := by
    apply (allTruth _ _ _).mpr
    intro z
    unfold t
    rw [overwrite]
    apply (((s.update i x).update k y).update c z).point.imp _ _ |>.mpr
    simpa [elTruth,updateMu,hi.symm,hk.symm,hik] using h z
  let r := (s.update i a).update k b
  have row := r.point.base (r.point.laws.row9 i k c hi hk)
  obtain ⟨C,hC⟩ := (r.exTruth _ _).mp (((r.point.conj _ _).mp row).1)
  obtain ⟨start,step⟩ := ((t a b C).point.conj _ _).mp hC
  refine ⟨C,fun h => (member a b C).mp
    (((t a b C).point.imp _ _).mp start ((rel a b C).mpr h)),?_⟩
  intro u hu
  have atU := ((t a b C).allTruth _ _).mp step u
  rw [ty] at atU
  obtain ⟨v,hv⟩ := ((t a u C).exTruth _ _).mp
    (((t a u C).point.imp _ _).mp atU ((member a u C).mpr hu))
  rw [tx] at hv
  obtain ⟨fv,closed⟩ := ((t v u C).point.conj _ _).mp hv
  refine ⟨⟨v,(rel v u C).mp fv⟩,?_⟩
  intro x hx y hy
  have atX := ((t v u C).allTruth _ _).mp closed x
  rw [tx] at atX
  have atY := ((t x u C).allTruth _ _).mp
    (((t x u C).point.imp _ _).mp atX (subset x u C hx)) y
  rw [ty] at atY
  obtain ⟨z,hz⟩ := ((t x y C).exTruth _ _).mp
    (((t x y C).point.imp _ _).mp atY ((rel x y C).mpr hy))
  rw [ty] at hz
  obtain ⟨fz,mz⟩ := ((t x z C).point.conj _ _).mp hz
  exact ⟨z,(rel x z C).mp fz,(member x z C).mp mz⟩
end KLogic.State
end

section
/- Self-freshness and padding in Glazer's calculus.
Uses @bigdegenenergy's internal induction (RegArithmetic.Z.sind, wiki #3686376)
and the definable valuation and modal rules from HilbAll and its imports. -/
namespace KLogic.Internal
open RegArithmetic C14Cert FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OMA.R_Constant14_c14_upper_bound_R1_H2_R2_H1_R1_H2_R1
open scoped Classical
variable {V : Type} {m : V → V → Prop} {g : Fin 4 → Num m → Num m → Num m}

lemma freshTrans (h : Z V m) {a b c : Num m} (u : LtN a b) (v : LtN b c) : LtN a c :=
  (h.ntr ((exN.choose_spec m _).mp c.property) _ v).2 _ u

lemma freshIrrefl (h : Z V m) (a : Num m) : ¬ LtN a a := by
  have := h.ne
  exact h.sind (R := fun x => ¬ m x x) (Df.mem (Tm.v 0) (Tm.v 0)).not
    (fun x _ ih hx => ih x hx hx) ((exN.choose_spec m _).mp a.property)

theorem stableAbove (h : Z V m) (G : DefOps g) (θ : SetTheorySemisentence 1)
    (cal : exCal.choose LtN g (Holds m θ)) :
    ∀ c i, ¬ LtN i c → Stable g (Holds m θ) i c := by
  have := h.ne
  obtain ⟨o,_,gr,cov,ho,hf,hm,hg,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ :=
    (exCal.choose_spec _ _ _).mp cal
  have L : KHilbert g o (Holds m θ) :=
    ⟨ho,hf,fun {a b} => hm a b,fun i {a} => hg i a,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩
  intro c i
  let R := fun x => ¬ m i.val x → Stable g (Holds m θ) i (proj o x)
  have vi : Val (fun _ : Fin 1 → V => i) := Df.eq (Tm.c i.val) (Tm.v 0)
  have vx := valVar o (0 : Fin 1)
  have df : Df m (fun e : Fin 1 → V => R (e 0)) :=
    (Df.mem (Tm.c i.val) (Tm.v 0)).not.imp (valHolds θ (valOp G 0 vx (valOp G 2 vi vx)))
  have step : ∀ x, Nn m x → (∀ y, m y x → R y) → R x := by
    intro x hx ih hi
    let a : Num m := ⟨x,(exN.choose_spec m x).mpr hx⟩
    have pred : ∀ b, LtN b a → Stable g (Holds m θ) i b := by
      intro b hb
      have u := ih b.val hb (fun v => hi (freshTrans h (a:=i) (b:=b) v hb))
      rwa [projVal] at u
    have ne : ∀ b, LtN b a → i ≠ b := by
      intro b hb e
      exact hi (show LtN i a by rwa [e])
    change Stable g (Holds m θ) i (proj o a.val)
    rw [projVal]
    obtain ⟨j,b,d,e⟩ := cov a
    rw [← e] at pred ne ⊢
    rcases gr j b d with ⟨hb,hd⟩ | ⟨_,_,_,he⟩
    · have pb := pred b hb
      have pd := pred d hd
      have nb := ne b hb
      have nd := ne d hd
      fin_cases j
      · exact L.stableImp pb pd
      · exact L.stableEl b d i nb nd
      · exact L.stableBox b pd
      · exact L.stableEq b d i nb nd
    · rw [he]
      exact L.mp (L.thm_K _ _) (L.gen i L.truth)
  have u := h.sind (R:=R) df step ((exN.choose_spec m _).mp c.property)
  unfold R at u
  rwa [projVal] at u

theorem stableSelf (h : Z V m) (G : DefOps g) (θ : SetTheorySemisentence 1)
    (cal : exCal.choose LtN g (Holds m θ)) (c : Num m) :
    Stable g (Holds m θ) c c :=
  stableAbove h G θ cal c c (freshIrrefl h c)

abbrev freshCode (g : Fin 4 → Num m → Num m → Num m) (a b p : Num m) :=
  im g (im g (eq g a b) (eq g a b)) p

theorem freshCode_spec (h : Z V m) (θ : SetTheorySemisentence 1)
    (cal : exCal.choose LtN g (Holds m θ)) (a b p : Num m) :
    let c := freshCode g a b p
    Same g (Holds m θ) c p ∧ c ≠ a ∧ c ≠ b := by
  obtain ⟨o,lo,gr,_,ho,hf,hm,hg,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ :=
    (exCal.choose_spec _ _ _).mp cal
  have L : KHilbert g o (Holds m θ) :=
    ⟨ho,hf,fun {a b} => hm a b,fun i {a} => hg i a,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩
  let e := eq g a b
  let t := im g e e
  have ab : LtN a e ∧ LtN b e := (gr 3 a b).resolve_right (fun u => (by decide : (3 : Fin 4) ≠ 0) u.1)
  have grow : ∀ {x y : Num m}, LtN x y → ∀ z, LtN y (im g y z) := by
    intro x y hy z
    exact ((gr 0 y z).resolve_right (fun u => lo x (u.2.1 ▸ hy))).1
  have et : LtN e t := grow ab.1 e
  have ec : LtN e (freshCode g a b p) := freshTrans h et (grow et p)
  refine ⟨⟨L.prove (.mp .here (.th (L.ident e))),L.thm_K p t⟩,?_,?_⟩
  · intro ha
    have u := freshTrans h ab.1 ec; rw [ha] at u; exact freshIrrefl h a u
  · intro hb
    have u := freshTrans h ab.2 ec; rw [hb] at u; exact freshIrrefl h b u

theorem freshSame (h : Z V m) (θ : SetTheorySemisentence 1)
    (cal : exCal.choose LtN g (Holds m θ)) (a b p : Num m) :
    ∃ c, Same g (Holds m θ) c p ∧ c ≠ a ∧ c ≠ b :=
  ⟨_,freshCode_spec h θ cal a b p⟩
end KLogic.Internal
end

section
/- Assembly of the Glazer model from a finitary class interpretation. -/
namespace PWGlue
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory RegArithmetic C14Cert KLogic Filter
open OMA.R_Constant14_c14_upper_bound_R1_H2_R2_H1_R1_H2_R1
open scoped Classical

def Classes : Prop :=
  ∀ (V : Type) (m : V → V → Prop) (A E : V) (S : KLogic.Supply (Wn m))
    (g : Fin 4 → Wn m → Wn m → Wn m) (o : Wn m) (D : Wn m → Prop)
    (s : KLogic.State S g o D (graph m A E)),
    ∃ G : ∀ n : ℕ, ((Fin n → Dom m A) → Prop) → Prop,
      C14Cert.Elementary (graph m A E) G ∧
      (∀ Q, G 1 Q ↔ PWNames.Names1 g o s.μ s.P Q) ∧
      (∀ Q, G 2 Q ↔ PWNames.Names2 g o s.μ s.P Q) ∧
      ∀ Q, G 2 Q → ∃ i k a, i ≠ k ∧ ∀ x y, ((s.update i x).update k y).P a ↔ Q ![x,y]

lemma prepare {V : Type} {m : V → V → Prop} (h : Z V m)
    (κ : Fin 4 → SetTheorySemisentence 3) (θ : SetTheorySemisentence 1) :
    let W := {x // exN.choose m x}
    let lt := fun a b : W => m a.val b.val
    let D := fun a : W => exEv.choose m ![a.val] Empty.elim θ
    ∀ g : Fin 4 → W → W → W,
      (∀ i a b c, g i a b = c ↔ exEv.choose m ![a.val,b.val,c.val] Empty.elim (κ i)) →
      exCal.choose lt g D →
      ∃ o S, KHilbert g o D ∧ (∀ a, Good S g D a) ∧
        (∀ P : W → Prop, (∀ᶠ j in S.tail, P j) ↔ ∃ x, ∀ j, lt x j → P j) ∧
        ∀ i k p, ∃ c, c ≠ i ∧ c ≠ k ∧ Same g D c p ∧ Stable g D c c := by
  intro W lt D g hg cal
  have G : KLogic.Internal.DefOps g := ⟨κ,hg⟩
  obtain ⟨o,S,L,good,tail⟩ := KLogic.Internal.allGood h G θ cal
  refine ⟨o,S,L,good,tail,?_⟩
  intro i k p
  obtain ⟨c,hs,hi,hk⟩ := KLogic.Internal.freshSame h θ cal i k p
  exact ⟨c,hi,hk,hs,KLogic.Internal.stableSelf h G θ cal c⟩

-- The exN rewrite follows Gate.bridge, adapted from @bigdegenenergy.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/881c7ef338b220fdd3c1e5b675d73c907bf9c5b8/proofs/Constant14.c14_upper_bound.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.lean (via LTS Wiki)
set_option maxHeartbeats 1000000 in
theorem solve (classes : Classes) : OMA.R_Constant14_c14_upper_bound_R1_H2_R2_H1_R1_H2_R1.H3 := by
  have hn : @exN.choose = @Nn := by
    funext V m x; exact propext (exN.choose_spec m x)
  unfold H3
  rw [hn]
  intro T V m H κ θ g hg cal
  have h : Z V m := fun φ hφ => H φ (Or.inl hφ)
  have prep := prepare h κ θ
  rw [hn] at prep
  obtain ⟨o,S,L,good,tail,aux⟩ := prep g hg cal
  let D := fun a : Wn m => exEv.choose m ![a.val] Empty.elim θ
  let lt := fun a b : Wn m => m a.val b.val
  have rule : PWPoint.WRule g o D := L.witnessStep good (lt := lt) tail
  have := h.ne
  have d : PWPoint.Data g D := PWPoint.dataOf κ θ hg
  obtain ⟨P,M,dp,w⟩ := PWPoint.build h L d rule
  obtain ⟨A,E,μ,sur,he,hb,codes⟩ := PWNames.build h M d dp
  let s : KLogic.State S g o D (graph m A E) :=
    KLogic.State.initial M good (lt := lt) tail w μ sur (fun i j => (he i j).symm)
      (fun i j => (hb i j).symm)
  obtain ⟨G,el,n1,n2,rep⟩ := classes V m A E S g o D s
  have many : PWNames.Many μ := by
    intro y i k
    obtain ⟨j,hi,hk,e⟩ := s.chooseName i k y
    exact ⟨j,hi.symm,hk.symm,e⟩
  obtain ⟨b,f⟩ := codes G many n1 n2
  refine (exWorld.choose_spec m).mpr ⟨A,E,⟨μ o⟩,?_,G,el.atom,el.nand,el.ex,el.sub,b,f,
    fun Q hQ => s.schema aux Q (rep Q hQ)⟩
  intro x
  obtain ⟨i,rfl⟩ := sur x
  exact fun e => M.noLoop i ((hb i i).mp e)
end PWGlue
end

section
/- Interpreting a tuple of different coordinates of an internally completed point.
The tuple length is external. Its coordinate names may be nonstandard. -/
namespace Finitary
open KLogic Filter
open scoped Classical
variable {W A : Type} {S : Supply W} {g : Fin 4 → W → W → W} {o : W} {D : W → Prop}
  {R : A → A → Prop} [DecidableEq W] {n k : ℕ}
abbrev tl {B : Type} (v : Fin (n+1) → B) : Fin n → B := fun i => v i.succ

noncomputable def assign : {n : ℕ} → State S g o D R → (Fin n → W) → (Fin n → A) →
    State S g o D R
  | 0, s, _, _ => s
  | _+1, s, i, e => assign (s.update (i 0) (e 0)) (tl i) (tl e)

variable (s : State S g o D R)
theorem off (i : Fin n → W) (e : Fin n → A) (j : W) (h : ∀ t, j ≠ i t) :
    (assign s i e).μ j = s.μ j := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [assign,ih _ _ _ (fun t => h t.succ),State.updateMu,Function.update_of_ne (h 0)]

theorem coordinate (i : Fin n → W) (hi : Function.Injective i) (e : Fin n → A) (t : Fin n) :
    (assign s i e).μ (i t) = e t := by
  induction n generalizing s with
  | zero => exact Fin.elim0 t
  | succ n ih =>
    rw [assign]
    cases t using Fin.cases with
    | zero =>
      rw [off _ _ _ _ (fun j hj => Fin.succ_ne_zero j (hi hj.symm)), State.updateMu,
        Function.update_self]
    | succ j =>
      exact ih _ (tl i) (fun _ _ h => Fin.succ_injective _ (hi h)) (tl e) j

theorem commute (i : Fin n → W) (e : Fin n → A) (j : W) (d : A) (h : ∀ t, j ≠ i t) :
    (assign s i e).update j d = assign (s.update j d) i e := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [assign,assign,ih _ _ _ (fun t => h t.succ),s.commute _ _ _ _ (h 0).symm]

theorem exchange (i : Fin n → W) (e : Fin n → A) (j : Fin k → W) (d : Fin k → A)
    (h : ∀ x y, j y ≠ i x) : assign (assign s i e) j d = assign (assign s j d) i e := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [assign,assign,commute _ _ _ _ _ (fun x => h x 0)]
    exact ih _ _ _ (fun x y => h x y.succ)

theorem ignore (i : Fin n → W) (e : Fin n → A) (a : W) (h : ∀ t, Stable g D (i t) a) :
    (assign s i e).P a ↔ s.P a := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [assign,ih _ _ _ (fun t => h t.succ)]
    exact s.unaffected (h 0) _

def substMany (g : Fin 4 → W → W → W) (o : W) :
    {n : ℕ} → (Fin n → W) → (Fin n → W) → W → W
  | 0, _, _, a => a
  | _+1, i, j, a => sub g o (i 0) (j 0) (substMany g o (tl i) (tl j) a)

theorem instantiate (i j : Fin n → W) (a : W) (e : Fin n → A)
    (h : ∀ x y, j y ≠ i x) (hn : ∀ x, s.μ (j x) = e x) :
    s.P (substMany g o i j a) ↔ (assign s i e).P a := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [substMany,assign,← s.updateP (i 0) (e 0) (j 0) (h 0 0).symm (hn 0)]
    refine ih _ _ _ _ (fun x y => h x.succ y.succ) ?_
    intro t
    rw [State.updateMu, Function.update_of_ne (h 0 t.succ)]
    exact hn t.succ
end Finitary
end

section
/- Definable relations and capture-free changes of coordinates.
An external tuple can always be chosen fresh for a given internal formula. -/
namespace Finitary
open KLogic Filter FFL FFL.FirstOrder C14Cert
open scoped Classical
variable {W A : Type} {S : Supply W} {g : Fin 4 → W → W → W} {o : W} {D : W → Prop}
  {R : A → A → Prop} [DecidableEq W] {n k : ℕ}

omit [DecidableEq W] in
theorem select (S : Supply W) {P : W → Prop} (h : ∀ᶠ i in S.tail, P i)
    (n : ℕ) : ∃ x : Fin n → W, Function.Injective x ∧ ∀ i, P (x i) := by
  have := S.live
  induction n with
  | zero =>
    exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨x,hx,hp⟩ := ih
    have a : ∀ᶠ j in S.tail, ∀ i, j ≠ x i := eventually_all.mpr fun i => S.avoid _
    obtain ⟨j,hj,hnew⟩ := (h.and a).exists
    refine ⟨Fin.cons j x,Fin.cons_injective_iff.mpr ⟨?_,hx⟩,?_⟩
    · exact fun ⟨i,e⟩ => hnew i e.symm
    · intro i; cases i using Fin.cases with
      | zero => exact hj
      | succ i => exact hp i

variable (s : KLogic.State S g o D R)

def Rep (s : KLogic.State S g o D R) (n : ℕ) (Q : (Fin n → A) → Prop) :=
  ∃ i : Fin n → W, Function.Injective i ∧ ∃ a, ∀ e, (assign s i e).P a ↔ Q e

def Clear (g : Fin 4 → W → W → W) (D : W → Prop) (i : Fin n → W) (a j : W) : Prop :=
  (∀ x, j ≠ i x) ∧ Stable g D j a

omit [DecidableEq W] in
theorem fresh (s : KLogic.State S g o D R) (i : Fin n → W) (a : W) :
    ∀ᶠ j in S.tail, Clear g D i a j := by
  have av : ∀ᶠ j in S.tail, ∀ x, j ≠ i x := eventually_all.mpr fun x => S.avoid _
  exact av.and ((s.good a o).mono fun _ ⟨_,h⟩ => h.src)

theorem change (i : Fin n → W) (a : W) (j : Fin k → W)
    (h : ∀ t, Clear g D i a (j t)) (u : Fin n → W) (hu : ∀ x y, u y ≠ i x)
    (v : Fin k → A) (e : Fin n → A) (hv : ∀ x, (assign s j v).μ (u x) = e x) :
    (assign s j v).P (substMany g o i u a) ↔ (assign s i e).P a := by
  rw [instantiate _ i u a e hu hv, exchange _ _ _ _ _ (fun x y => ((h x).1 y).symm)]
  exact ignore _ _ _ _ (fun t => (h t).2)

theorem align (i : Fin n → W) (a : W) (j : Fin n → W) (hj : Function.Injective j)
    (h : ∀ t, Clear g D i a (j t)) (v : Fin n → A) :
    (assign s j v).P (substMany g o i j a) ↔ (assign s i v).P a :=
  change s i a j h j (fun x y => (h y).1 x) v v (coordinate s j hj v)

theorem atom (n : ℕ) (i j : Fin n) :
    Rep s n (fun e => e i = e j) ∧ Rep s n (fun e => R (e i) (e j)) := by
  obtain ⟨x,hx,_⟩ := select S (P := fun _ => True) (Eventually.of_forall fun _ => trivial) n
  refine ⟨⟨x,hx,eq g (x i) (x j),?_⟩,⟨x,hx,el g (x i) (x j),?_⟩⟩
  · intro e; rw [(assign s x e).eqTruth,coordinate s x hx,coordinate s x hx]
  · intro e; rw [(assign s x e).elTruth,coordinate s x hx,coordinate s x hx]

theorem nand (P Q : (Fin n → A) → Prop) (p : Rep s n P) (q : Rep s n Q) :
    Rep s n (fun e => ¬(P e ∧ Q e)) := by
  obtain ⟨i,_,a,ha⟩ := p
  obtain ⟨j,_,b,hb⟩ := q
  obtain ⟨x,hx,h⟩ := select S ((fresh s i a).and (fresh s j b)) n
  refine ⟨x,hx,KLogic.n g o (an g o (substMany g o i x a) (substMany g o j x b)),?_⟩
  intro e
  rw [(assign s x e).point.neg,(assign s x e).point.conj,align s i a x hx (fun t => (h t).1),
    align s j b x hx (fun t => (h t).2),ha,hb]

theorem project (P : (Fin (n+1) → A) → Prop) (p : Rep s (n+1) P) :
    Rep s n (fun e => ∃ x, P (x :> e)) := by
  obtain ⟨i,hi,a,ha⟩ := p
  refine ⟨tl i,fun _ _ e => Fin.succ_injective _ (hi e),ex g o (i 0) a,?_⟩
  intro e
  rw [(assign s (tl i) e).exTruth]
  refine exists_congr fun x => ?_
  rw [commute s (tl i) e (i 0) x (fun j h => Fin.succ_ne_zero j (hi h.symm))]
  exact ha (x :> e)

theorem reindex (P : (Fin n → A) → Prop) (p : Rep s n P) (f : Fin n → Fin k ⊕ A) :
    Rep s k (fun e => P (fun i => Sum.elim e id (f i))) := by
  obtain ⟨i,_,a,ha⟩ := p
  obtain ⟨j,hj,hc⟩ := select S (fresh s i a) k
  have name (t : Fin n) : ∃ u, (∀ x, u ≠ i x) ∧
      ∀ v : Fin k → A, (assign s j v).μ u = Sum.elim v id (f t) := by
    cases f t with
    | inl r =>
      exact ⟨j r,(hc r).1,fun v => coordinate s j hj v r⟩
    | inr d =>
      obtain ⟨u,hu,he⟩ := s.names d (Finset.univ.image i ∪ Finset.univ.image j)
      have h1 (x : Fin n) : u ≠ i x := fun h => hu
        (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,h.symm⟩))
      have h2 (y : Fin k) : u ≠ j y := fun h => hu
        (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y,Finset.mem_univ _,h.symm⟩))
      exact ⟨u,h1,fun v => (off s j v u h2).trans he⟩
  choose u hu he using name
  refine ⟨j,hj,substMany g o i u a,fun v => ?_⟩
  exact (change s i a j hc u (fun x y => hu y x) v _ (fun t => he t v)).trans (ha _)

theorem closed : Elementary R (Rep s) :=
  ⟨atom s, fun _ => nand s, fun _ => project s, fun _ _ => reindex s⟩
end Finitary
end

section
/- Coding the unary and binary fragments of the interpretation. -/
namespace Finitary
open KLogic C14Cert RegArithmetic
open scoped Classical
variable {V : Type} {m : V → V → Prop} {A E : V} {S : Supply (Wn m)}
  {g : Fin 4 → Wn m → Wn m → Wn m} {o : Wn m} {D : Wn m → Prop}
  (s : KLogic.State S g o D (graph m A E))

theorem one (Q : (Fin 1 → Dom m A) → Prop) : Rep s 1 Q ↔ PWNames.Names1 g o s.μ s.P Q := by
  constructor
  · rintro ⟨i,_,a,ha⟩
    refine ⟨i 0,a,fun x hx => ?_⟩
    exact (s.updateP _ _ x hx.symm rfl a).symm.trans (ha ![s.μ x])
  · rintro ⟨i,a,h⟩
    refine ⟨![i], fun _ _ _ => Subsingleton.elim _ _, a, ?_⟩
    intro e
    obtain ⟨x,hx,_,he⟩ := s.chooseName i i (e 0)
    have ev : ![s.μ x] = e := by funext j; fin_cases j; exact he
    have t := (s.updateP _ _ _ hx he a).trans (h x hx.symm)
    rw [ev] at t
    exact t

theorem pair (Q : (Fin 2 → Dom m A) → Prop) (p : Rep s 2 Q) :
    ∃ i k a, i ≠ k ∧ ∀ x y, ((s.update i x).update k y).P a ↔ Q ![x,y] := by
  obtain ⟨v,hv,a,ha⟩ := p
  refine ⟨v 0,v 1,a,fun h => (by decide : (0 : Fin 2) ≠ 1) (hv h),fun x y => ?_⟩
  exact ha ![x,y]

theorem readPair (i k x y a : Wn m) (d e : Dom m A) (hi : i ≠ x) (hk : k ≠ y)
    (hy : i ≠ y) (hx : s.μ x = d) (he : s.μ y = e) :
    ((s.update i d).update k e).P a ↔ s.P (sub g o i x (sub g o k y a)) := by
  have h : (s.update i d).μ y = e := by
    rw [State.updateMu,Function.update_of_ne hy.symm,he]
  exact ((s.update i d).updateP k e y hk h a).trans (s.updateP i d x hi hx _)

theorem two (Q : (Fin 2 → Dom m A) → Prop) : Rep s 2 Q ↔ PWNames.Names2 g o s.μ s.P Q := by
  constructor
  · intro h
    obtain ⟨i,k,a,hik,ha⟩ := pair s Q h
    refine ⟨i,k,a,hik,?_⟩
    intro x y hxi _ hyi hyk
    exact (readPair s i k x y a _ _ hxi.symm hyk.symm hyi.symm rfl rfl).symm.trans (ha _ _)
  · rintro ⟨i,k,a,hik,h⟩
    have hinj : Function.Injective (![i,k] : Fin 2 → Wn m) := by
      intro x y
      fin_cases x <;> fin_cases y <;> simp [hik,hik.symm]
    refine ⟨![i,k],hinj,a,?_⟩
    intro e
    obtain ⟨x,hxi,hxk,ex⟩ := s.chooseName i k (e 0)
    obtain ⟨y,hyi,hyk,ey⟩ := s.chooseName i k (e 1)
    have ev : ![s.μ x,s.μ y] = e := by
      funext j; fin_cases j
      · exact ex
      · exact ey
    have t := (readPair s i k x y a _ _ hxi hyk hyi ex ey).trans
      (h x y hxi.symm hxk.symm hyi.symm hyk.symm)
    rw [ev] at t
    exact t

theorem classes : PWGlue.Classes := by
  intro V m A E S g o D s
  exact ⟨Rep s,closed s,one s,two s,pair s⟩

theorem solved : OMA.R_Constant14_c14_upper_bound_R1_H2_R2_H1_R1_H2_R1.H3 :=
  PWGlue.solve classes
end Finitary
end

theorem OMA.solution : OMA.R_Constant14_c14_upper_bound_R1_H2_R2_H1_R1_H2_R1.H3 := by
  exact Finitary.solved
