import OMAReductions.R_mo_251558_R1_H2_R2
import Mathlib

-- Step mo-251558.R1.H2.R2.H2: short 2- and 3-vertex reroutes
-- Credit: @bigdegenenergy

namespace OMA.P_mo_251558_R1_H2_R2_H2

open SimpleGraph.Walk

-- The new path is P[0..a], a bridge through an outside vertex, a reversed segment of P, another
-- bridge, and so on, ending with P[z..]. Its support is shown duplicate-free by `simp only`, which
-- turns every membership into an index of P (hm), every equality of two vertices of P into an
-- equality of clamped indices (hi) and rules out the outside vertices (ho); omega does the rest.
theorem reroute : OMA.R_mo_251558_R1_H2_R2.H2 := by
  intro V _ _ G _ s t P _ _ hP _ hsr
  have e (k : ℕ) : P.getVert k = P.getVert (min k P.length) := by
    rcases le_total k P.length with h | h <;> simp [h, getVert_of_length_le]
  have hi (i j : ℕ) : P.getVert i = P.getVert j ↔ min i P.length = min j P.length := by
    rw [e i, e j]
    exact hP.getVert_injOn.eq_iff (by simp) (by simp)
  have ho {o : V} (h : o ∉ P.support) (i : ℕ) : P.getVert i ≠ o :=
    fun h' => h (h' ▸ P.getVert_mem_support i)
  have hm {u v : V} (p : G.Walk u v) (w : V) :
      w ∈ p.support ↔ ∃ n, n ≤ p.length ∧ p.getVert n = w := by
    rw [mem_support_iff_exists_getVert]
    exact exists_congr fun _ => and_comm
  rcases hsr with
    ⟨a, y, x, z, o1, o2, hay, hyx, hxz, hz, hgap, ho1, ho2, ho12, h1, h2, h3, h4⟩ |
    ⟨a, y1, x1, y2, x2, z, o1, o2, o3, hay1, hy1x1, hx1y2, hy2x2, hx2z, hz, hgap,
      ho1, ho2, ho3, ho12, ho13, ho23, h1, h2, h3, h4, h5, h6⟩
  · refine ⟨(P.take a).append (.cons h1 (.cons h2 (((P.take x).drop y).reverse.append
      (.cons (by simpa [hyx.le] using h3) (.cons h4 (P.drop z)))))), IsPath.mk' ?_,
      by simp; omega⟩
    simp only [support_append, support_cons, List.tail_cons, support_reverse, List.nodup_append,
      List.nodup_cons, List.nodup_reverse, List.mem_append, List.mem_cons, List.mem_reverse, hm,
      take_getVert, drop_getVert, take_length, drop_length, ← isPath_def, IsPath.take, IsPath.drop,
      hP, hi, ho ho1, ho ho2, ho12, (by omega : min a P.length = a),
      (by omega : min x P.length = x), ne_eq, not_false_eq_true, true_and, and_true, and_false,
      exists_false, or_false, implies_true, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, forall_eq, or_imp, forall_and]
    and_intros <;> intros <;> omega
  · refine ⟨(P.take a).append (.cons h1 (.cons h2 (((P.take x1).drop y1).reverse.append
      (.cons (by simpa [hy1x1] using h3) (.cons h4 (((P.take x2).drop y2).reverse.append
      (.cons (by simpa [hy2x2] using h5) (.cons h6 (P.drop z))))))))), IsPath.mk' ?_,
      by simp; omega⟩
    simp only [support_append, support_cons, List.tail_cons, support_reverse, List.nodup_append,
      List.nodup_cons, List.nodup_reverse, List.mem_append, List.mem_cons, List.mem_reverse, hm,
      take_getVert, drop_getVert, take_length, drop_length, ← isPath_def, IsPath.take, IsPath.drop,
      hP, hi, ho ho1, ho ho2, ho ho3, ho12, ho13, ho23, (by omega : min a P.length = a),
      (by omega : min x1 P.length = x1), (by omega : min x2 P.length = x2), ne_eq,
      not_false_eq_true, true_and, and_true, and_false, exists_false, or_false, implies_true,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, forall_eq, or_imp, forall_and]
    and_intros <;> intros <;> omega

end OMA.P_mo_251558_R1_H2_R2_H2

theorem OMA.solution : OMA.R_mo_251558_R1_H2_R2.H2 := by
  exact OMA.P_mo_251558_R1_H2_R2_H2.reroute
