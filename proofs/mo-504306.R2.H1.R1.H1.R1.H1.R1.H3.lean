import OMAReductions.R_mo_504306_R2_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @damred

-- Credit: @bigdegenenergy

open scoped BigOperators

theorem OMA.solution : OMA.R_mo_504306_R2_H1_R1_H1_R1_H1_R1.H3 := by
  classical
  intro z P p hp hz
  let r := (P.toPoly.map (Int.castRingHom (ZMod p))).roots
  let e : Fin 49 → ZMod p := fun i => z i
  change ∑ i, r.count (e i) ≤ 3
  have hinj : Function.Injective e := hz
  rw [← Finset.sum_image (f := fun a => r.count a) (s := Finset.univ) hinj.injOn]
  calc
    _ ≤ ∑ a : ZMod p, r.count a := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = r.card := Multiset.sum_count_eq_card (fun _ _ => Finset.mem_univ _)
    _ ≤ _ := (Polynomial.card_roots_map_le_natDegree (f := Int.castRingHom (ZMod p))
      P.toPoly).trans (by
        simpa only [Cubic.toPoly] using
          (Polynomial.natDegree_cubic_le (a := P.a) (b := P.b) (c := P.c) (d := P.d)))
