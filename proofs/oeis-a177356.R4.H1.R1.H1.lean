import OMAReductions.R_oeis_a177356_R4_H1_R1

open OMA.S_oeis_a177356 OMA.R_oeis_a177356_R4

-- Shift all starts to offset 300, then certify merges with smaller
-- starts there. The common-offset idea also appears in
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a177356.R1.H1.R1.H2.R1.H1.lean
private def walk300 (z j : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) z (fun t x => (2*x) % (t+1+300)) j

private theorem walk300_eq (z j : Nat) : walk300 z j = rumorSeq 2 300 z j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change 2 * walk300 z j % (j + 1 + 300) = _
    rw [ih, rs_succ]

-- In descending order of starting value, c = 300*j + y records a
-- merge at time j with the trajectory from y.
private def valid300 : Nat → List Nat → Bool
  | 0, _ => true
  | _ + 1, [] => false
  | t + 1, c :: cs =>
    decide (c % 300 ≤ t) &&
      decide (walk300 (t+1) (c / 300) = walk300 (c % 300) (c / 300)) &&
      valid300 t cs

private theorem valid300_sound (t : Nat) (cs : List Nat) (hc : valid300 t cs = true) :
    ∀ z, z ≤ t → ∃ j, rumorSeq 2 300 z j = 0 := by
  induction t generalizing cs with
  | zero =>
    intro z hz
    exact ⟨0, by rw [rs_zero]; omega⟩
  | succ t ih =>
    cases cs with
    | nil => contradiction
    | cons c cs =>
      simp only [valid300, Bool.and_eq_true, decide_eq_true_eq] at hc
      have prev := ih cs hc.2
      intro z hz
      by_cases hl : z ≤ t
      · exact prev z hl
      have he : z = t+1 := by omega
      subst z
      have hw := hc.1.2
      rw [walk300_eq, walk300_eq] at hw
      exact hit_of_merge hw (prev _ hc.1.1)

private def merges300 : List Nat := [
  673, 672, 671, 670, 669, 668, 667, 666, 665, 664, 663, 662, 661, 660, 659, 658,
  657, 656, 655, 654, 653, 652, 651, 650, 649, 648, 647, 646, 645, 644, 643, 642,
  641, 640, 639, 638, 637, 636, 635, 634, 633, 632, 631, 630, 629, 628, 627, 626,
  625, 624, 623, 622, 621, 620, 619, 618, 617, 616, 615, 614, 613, 612, 611, 610,
  609, 608, 607, 606, 605, 604, 603, 602, 601, 600, 750, 749, 748, 747, 746, 745,
  744, 743, 742, 741, 740, 739, 738, 737, 736, 735, 734, 733, 732, 731, 730, 729,
  728, 727, 726, 725, 724, 723, 722, 721, 720, 719, 718, 717, 716, 715, 714, 713,
  712, 711, 710, 709, 708, 707, 706, 705, 704, 703, 702, 701, 700, 699, 698, 697,
  696, 695, 694, 693, 692, 691, 690, 689, 688, 687, 686, 685, 684, 683, 682, 681,
  680, 679, 678, 677, 676, 1331, 1330, 1329, 1328, 1327, 1326, 1325, 1324, 1323, 1322, 1321,
  1320, 1319, 1318, 1317, 1316, 1315, 1314, 9013, 3615, 6001, 3007, 3618, 3611, 3606, 3656, 3090,
  3001, 3610, 5491, 27600, 3613, 3084, 5487, 6013, 8487, 6601, 1294, 1293, 1292, 1291, 1290, 1289,
  1288, 1287, 1286, 1285, 1284, 1283, 1282, 1281, 1280, 1279, 1278, 1277, 1276, 6656, 8491, 6044,
  43887, 3614, 3644, 63003, 73217, 3647, 3056, 3643, 3601, 3617, 3646, 3605, 3050, 6056, 3642, 9044,
  1256, 1255, 1254, 1253, 1252, 1251, 1250, 1249, 1248, 1247, 1246, 1245, 1244, 1243, 1242, 1241,
  1240, 1239, 1238, 8414, 9042, 13213, 5446, 3018, 3017, 5409, 18603, 5407, 6000, 34217, 15641, 13203,
  8401, 31800, 18009, 3006, 3005, 4216, 1218, 1217, 1216, 1215, 1214, 1213, 1212, 1211, 1210, 1209,
  1208, 1207, 1206, 1205, 1204, 1203, 1202, 1201, 1200, 27617, 678001, 15612, 9002, 46803, 18608, 18007,
  5404, 22809, 49201, 25200, 49203, 27605, 34204, 63602, 360601, 792601, 3579000
]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 50000 in
private theorem checked300 : valid300 299 merges300 = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a177356_R4_H1_R1.H1 := by
  intro n z hn _ _ hz _ _
  let j := 300 - n
  have he : n + j = 300 := by unfold j; omega
  have hw : rumorSeq 2 n z j ≤ 299 := by
    cases hj : j with
    | zero => rw [rs_zero]; omega
    | succ t =>
      rw [rs_succ]
      have h := Nat.mod_lt (2 * rumorSeq 2 n z t) (show 0 < t+1+n by omega)
      omega
  apply hit_from_tail (j := j)
  rw [he]
  exact valid300_sound _ _ checked300 _ hw
