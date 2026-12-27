import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1
import Mathlib

/- H3 at 18541 in the 5503 arm. As in receipt 90272, each empty
   frontier is proved by the kernel. For nonempty frontiers we use the
   earlier blocks. A path only names a state. The verifier checks all cuts
   starting at the literal root, independently of the choice of names. -/
open private Profile267Arm1471.Covers Profile267Arm1471.table from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1

namespace Window18541

open Profile267Arm1471

private abbrev State := ℕ × ℕ × List ℕ × ℕ × ℕ
private abbrev Covers (s : State) : Prop := Profile267Arm1471.Covers s

private def step (s : State) (r : ℕ) : State :=
  (s.1 * (r+1), s.2.1 * r, r :: s.2.2.1.filter (fun t => (r+1) % t != 0),
    r, s.2.2.2.2 + (if (r+1) % 3 = 0 then 1 else 0))

private def walk (rs : List ℕ) : State :=
  rs.foldl step
    (17878312068653717084321015110862776857820460482560, 11161997821472998282100496156416158893591387249545, [18541, 12241, 8191, 6143, 5503, 1471, 31], 18541, 5)

private theorem empty : ∀ s ∈ ([] : List State), Covers s := by
  intro s h
  exact (List.not_mem_nil h).elim

private theorem cons {s : State} {ss : List State} (h : Covers s)
    (hs : ∀ t ∈ ss, Covers t) : ∀ t ∈ s :: ss, Covers t := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl | ht
  · exact h
  · exact hs t ht

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block0 : Covers (walk [24481, 131071, 253951, 262111, 524221, 4194271]) :=
  of_check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block1 : Covers (walk [24481, 131071, 253951, 262111, 524287, 4194271, 8126431, 12050431, 16777183, 24100861, 33554167]) :=
  of_check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block2 : Covers (walk [24481, 131071, 253951, 262111, 524287, 4194271, 8126431, 12050431, 12534271]) :=
  of_check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block3 : Covers (walk [24481, 131071, 253951, 262111, 524287, 4194271, 8126431, 12050431]) :=
  of_check (cons block2 (cons block1 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block4 : Covers (walk [24481, 131071, 253951, 262111, 524287, 4194271, 8126431]) :=
  of_check (cons block3 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block5 : Covers (walk [24481, 131071, 253951, 262111, 524287, 2373247]) :=
  of_check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block6 : Covers (walk [24481, 131071, 253951, 262111, 524287, 4194271]) :=
  of_check (cons block4 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block7 : Covers (walk [24481, 131071, 253951, 262111, 524287]) :=
  of_check (cons block5 (cons block6 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block8 : Covers (walk [24481, 131071, 253951, 507901, 524287, 1048447, 1048573]) :=
  of_check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block9 : Covers (walk [24481, 131071, 253951, 507901]) :=
  of_check (cons block8 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block10 : Covers (walk [24481, 131071, 253951]) :=
  of_check (cons block0 (cons block7 (cons block9 empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block11 : Covers (walk [24481, 131071, 262111]) :=
  of_check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block12 : Covers (walk [24571, 97927, 253951]) :=
  of_check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block13 : Covers (walk [24571, 131071, 253951, 262111, 524287, 2373247]) :=
  of_check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block14 : Covers (walk [24571, 131071, 253951, 262111, 524287]) :=
  of_check (cons block13 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block15 : Covers (walk [24571, 131071, 253951, 391711, 524287, 783421, 4194271]) :=
  of_check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block16 : Covers (walk [24571, 131071, 253951, 391711, 524287, 1048447, 1048573, 9492991]) :=
  of_check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block17 : Covers (walk [24571, 131071, 253951, 391711, 524287, 1048447, 2373247]) :=
  of_check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block18 : Covers (walk [24571, 131071, 253951, 391711, 524287, 1048447, 2096893]) :=
  of_check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block19 : Covers (walk [24571, 131071, 253951, 391711, 524287, 783421]) :=
  of_check (cons block15 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block20 : Covers (walk [24571, 131071, 253951, 391711, 524287, 786271]) :=
  of_check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block21 : Covers (walk [24571, 131071, 253951, 391711, 524287, 1048573]) :=
  of_check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block22 : Covers (walk [24571, 131071, 253951, 391711, 783421, 786271, 1048447, 6267367]) :=
  of_check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block23 : Covers (walk [24571, 131071, 253951, 391711, 783421, 786271]) :=
  of_check (cons block22 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block24 : Covers (walk [24571, 131071, 253951, 391711, 507901]) :=
  of_check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block25 : Covers (walk [24571, 131071, 253951, 507901, 524287, 786271, 1048447]) :=
  of_check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block26 : Covers (walk [24571, 131071, 253951, 507901, 524287, 1048447]) :=
  of_check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block27 : Covers (walk [24571, 131071, 253951, 524287, 786271, 1048447, 1048573, 1566847, 2096893]) :=
  of_check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block28 : Covers (walk [24571, 131071, 253951, 524287, 786271, 1048447, 1048573, 2096893]) :=
  of_check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block29 : Covers (walk [24571, 131071, 253951, 524287, 786271]) :=
  of_check (cons block27 (cons block28 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block30 : Covers (walk [24571, 131071, 253951, 391711]) :=
  of_check (cons block24 (cons block19 (cons block20 (cons block16 (cons block18 (cons block17 (cons block21 (cons block23 empty)))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block31 : Covers (walk [24571, 131071, 253951, 262111]) :=
  of_check (cons block14 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block32 : Covers (walk [24571, 131071, 262111, 391711, 524287, 783421, 2373247, 4746493]) :=
  of_check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block33 : Covers (walk [24571, 131071, 262111, 391711, 524287]) :=
  of_check (cons block32 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block34 : Covers (walk [24571, 131071, 262111, 524221, 524287, 786271]) :=
  of_check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block35 : Covers (walk [24571, 131071, 262111, 391711]) :=
  of_check (cons block33 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block36 : Covers (walk [24571, 131071, 253951]) :=
  of_check (cons block31 (cons block30 (cons block25 (cons block26 (cons block29 empty))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block37 : Covers (walk [24571, 131071, 391711]) :=
  of_check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block38 : Covers (walk [24571, 131071, 262111]) :=
  of_check (cons block35 (cons block34 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block39 : Covers (walk [24571, 131071, 146891]) :=
  of_check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block40 : Covers (walk [24571, 253951]) :=
  of_check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block41 : Covers (walk [24571, 131071]) :=
  of_check (cons block39 (cons block36 (cons block38 (cons block37 empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block42 : Covers (walk [24571, 97927]) :=
  of_check (cons block12 empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block43 : Covers (walk [36857]) :=
  of_check empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block44 : Covers (walk [24481]) :=
  of_check (cons block10 (cons block11 empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block45 : Covers (walk []) :=
  of_check (cons block44 (cons block42 (cons block41 (cons block40 (cons block43 empty))))) (by decide +kernel)

end Window18541

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
  intro p prime high mod3 far T allowed balance st member inv
  obtain rfl := List.mem_singleton.mp member
  exact Window18541.block45 p prime high mod3 far T allowed balance inv
