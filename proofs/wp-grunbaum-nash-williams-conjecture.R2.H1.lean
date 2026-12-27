import OMAReductions.R_wp_grunbaum_nash_williams_conjecture_R2

/-!
Adapted under the Apache License, Version 2.0 from
fireflySentinel-experiments/wp-open-math-problem-llm-experiment
(https://github.com/fireflySentinel-experiments/wp-open-math-problem-llm-experiment/tree/e82b1d1a946eb6dc9b2e9f09ea427e180d38e438/grunbaum-nash-williams/lean).
Original license: Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
Statement wp-grunbaum-nash-williams-conjecture credited to @Folqr.
Ported from Lean 4.35 to Lean 4.33.1 and partitioned into a closed atomic R2 reduction tree
(each file <= 524,288 B) proving OMA.S_wp_grunbaum_nash_williams_conjecture.main.
-/

section
namespace GNW.PGraph
open Classical
variable {V : Type*} (P : PGraph V)

private theorem _proof_1 {u0 v0 : V} {n : ℕ} (hC : P.IsFaceCycle u0 v0 n)
    (S : Finset V) {u w : V} (hw : w ∉ P.comp S u) {a b m t : ℕ}
    (ham : a < m) (hmb : m < b) (hbn : b < n) (htn : t < n)
    (ha : P.faceSeq u0 v0 a ∈ P.comp S u ∪ P.att S u)
    (hb : P.faceSeq u0 v0 b ∈ P.comp S u ∪ P.att S u)
    (hm : P.faceSeq u0 v0 m ∈ P.comp S w ∪ P.att S w)
    (ht : P.faceSeq u0 v0 t ∈ P.comp S w ∪ P.att S w) : a ≤ t ∧ t ≤ b := by

  have hd := P.comp_disjoint_of_not_mem hw
  by_contra hcon
  rcases Nat.lt_or_ge t a with h1 | h1
  · exact P.faceCycle_bridge_noCross_of_disjoint hC S hd.symm h1 ham hmb hbn ht hm ha hb
  · have h2 : b < t := by omega
    exact P.faceCycle_bridge_noCross_of_disjoint hC S hd ham hmb h2 htn ha hb hm ht

end GNW.PGraph
end

theorem OMA.solution : OMA.R_wp_grunbaum_nash_williams_conjecture_R2.H1 := by
  exact @GNW.PGraph._proof_1
