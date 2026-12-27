import OMAReductions.R_oeis_a372030_R3

/-!
Certify the occurrence deadline for values through 512. The bit mask at each
stage records the values already used. OR-ing it with its parent-shifted copy
marks every blocked candidate smaller than the proposed new value.
-/

namespace OMA.R_oeis_a372030_R3_H1_R1

open OMA.S_oeis_a372030

-- Credit for the prefix and greedy-choice lemmas: @sn31122, PR #185175,
-- and the compiled versions in reductions/oeis-a372030.R2.lean.
private lemma terms_length (k : ℕ) : (terms k).length = 2 * k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [terms, List.length_append, List.length_cons, List.length_nil]
    omega

private lemma getD_append_left {l₁ l₂ : List ℕ} {i : ℕ} (hi : i < l₁.length) :
    (l₁ ++ l₂).getD i 0 = l₁.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private lemma terms_getD_succ {k i : ℕ} (hi : i < 2 * k + 1) :
    (terms (k + 1)).getD i 0 = (terms k).getD i 0 := by
  simp only [terms]
  exact getD_append_left (by rw [terms_length]; exact hi)

private lemma terms_getD_le {k k' i : ℕ} (hkk : k ≤ k') (hi : i < 2 * k + 1) :
    (terms k').getD i 0 = (terms k).getD i 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkk
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, terms_getD_succ (by omega), ih (by omega)]

private lemma a_eq_terms_getD {n k : ℕ} (hn : 1 ≤ n) (hnk : n ≤ 2 * k + 1) :
    a n = (terms k).getD (n - 1) 0 := by
  unfold a
  by_cases h : k ≤ n
  · exact terms_getD_le h (by omega)
  · exact (terms_getD_le (by omega) (by omega)).symm

private lemma certified_choice (l : List ℕ) (k x : ℕ)
    (hy : 0 < l.getD k 0) (hx : 0 < x)
    (h : x ∉ l) (h' : x + l.getD k 0 ∉ l)
    (hm : ∀ t ∈ List.range x, t = 0 ∨ t ∈ l ∨ t + l.getD k 0 ∈ l) :
    choose l (k+1) = x := by
  let S := {t : ℕ | 0 < t ∧ t ∉ l ∧ 0 < op t (l.getD k 0) ∧ op t (l.getD k 0) ∉ l ∧
    op t (l.getD k 0) ≠ t}
  have hh : x ∈ S := by
    refine ⟨hx,h,?_,h',?_⟩ <;> unfold op <;> omega
  unfold OMA.S_oeis_a372030.choose
  rw [Nat.add_sub_cancel]
  change sInf S = x
  apply le_antisymm (Nat.sInf_le hh)
  by_contra! hlt
  have hs : sInf S ∈ S := Nat.sInf_mem ⟨x,hh⟩
  rcases hm (sInf S) (List.mem_range.mpr hlt) with h0|h1|h2
  · exact hs.1.ne' h0
  · exact hs.2.1 h1
  · exact hs.2.2.2.1 h2


private def occupancy : List ℕ → ℕ
  | [] => 0
  | x :: xs => (2 ^ x) ||| occupancy xs

private theorem occupancy_spec (xs : List ℕ) (v : ℕ) :
    (occupancy xs).testBit v = true ↔ v ∈ xs := by
  induction xs with
  | nil => simp [occupancy]
  | cons x xs ih =>
    simp only [occupancy, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true_iff,
      decide_eq_true_eq, ih, List.mem_cons]
    exact or_congr eq_comm Iff.rfl

private theorem blocked_below {xs : List ℕ} {d x t : ℕ} (ht : t < x)
    (hc : ((occupancy xs ||| (occupancy xs >>> d)) ||| 1) % 2 ^ x = 2 ^ x - 1) :
    t = 0 ∨ t ∈ xs ∨ t + d ∈ xs := by
  have hb := congrArg (fun w : ℕ => w.testBit t) hc
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, ht, decide_true,
    Bool.true_and, Nat.testBit_or, Nat.testBit_shiftRight, Bool.or_eq_true_iff] at hb
  rcases hb with (hu | hv) | hz
  · exact Or.inr (Or.inl ((occupancy_spec xs t).mp hu))
  · rw [Nat.add_comm] at hv
    exact Or.inr (Or.inr ((occupancy_spec xs (t + d)).mp hv))
  · exact Or.inl (Nat.testBit_one_eq_true_iff_self_eq_zero.mp hz)

private def entries : List ℕ := [
  1, 2, 3, 4, 6, 5, 8, 7, 11, 9, 15, 12, 17, 10, 18, 13,
  20, 14, 25, 19, 28, 16, 31, 21, 33, 22, 39, 24, 34, 23, 41, 27,
  40, 26, 46, 29, 43, 30, 55, 32, 51, 35, 63, 36, 52, 37, 68, 38,
  59, 42, 75, 44, 66, 45, 84, 47, 71, 48, 82, 49, 72, 50, 91, 53,
  80, 54, 94, 57, 83, 56, 102, 58, 87, 60, 103, 62, 92, 61, 116, 64,
  96, 67, 118, 65, 100, 69, 132, 70, 106, 73, 125, 74, 111, 76, 144, 77,
  115, 78, 137, 79, 121, 81, 156, 85, 129, 86, 152, 88, 133, 89, 173, 93,
  140, 90, 161, 95, 143, 97, 179, 98, 147, 99, 171, 101, 151, 104, 195, 105,
  158, 107, 187, 108, 162, 109, 203, 110, 167, 113, 196, 112, 168, 114, 216, 117,
  175, 119, 206, 120, 180, 122, 225, 123, 185, 126, 218, 127, 188, 124, 240, 128,
  192, 130, 226, 131, 198, 134, 252, 135, 200, 136, 236, 138, 207, 139, 271, 141,
  211, 142, 248, 146, 219, 145, 270, 148, 222, 149, 260, 153, 229, 150, 294, 154,
  231, 157, 272, 155, 233, 159, 296, 160, 239, 163, 284, 164, 245, 165, 321, 166,
  251, 169, 298, 170, 256, 172, 324, 174, 262, 176, 309, 177, 266, 178, 351, 181,
  274, 182, 322, 183, 273, 184, 345, 186, 281, 189, 332, 190, 287, 191, 370, 193,
  291, 194, 341, 201, 300, 197, 368, 202, 303, 199, 350, 204, 308, 205, 400, 208,
  313, 209, 367, 210, 317, 212, 399, 215, 323, 213, 375, 217, 326, 214, 417, 220,
  330, 221, 388, 223, 336, 224, 420, 227, 339, 228, 396, 230, 344, 232, 448, 235,
  352, 234, 409, 237, 356, 238, 444, 241, 361, 242, 422, 243, 365, 244, 469, 246,
  369, 247, 432, 250, 376, 249, 467, 253, 380, 254, 442, 255, 379, 257, 497, 258,
  386, 259, 451, 261, 391, 263, 489, 264, 395, 265, 463, 267, 401, 268, 520, 269,
  404, 275, 475, 276, 412, 277, 513, 278, 416, 279, 486, 280, 419, 282, 553, 283,
  424, 285, 496, 286, 428, 288, 536, 289, 435, 290, 509, 292, 437, 293, 563, 295,
  443, 297, 519, 301, 450, 299, 559, 302, 455, 304, 533, 306, 456, 305, 599, 307,
  461, 310, 541, 311, 468, 312, 584, 315, 470, 314, 547, 318, 477, 316, 612, 319,
  479, 325, 564, 320, 483, 327, 611, 328, 492, 329, 574, 333, 498, 331, 652, 334,
  500, 335, 586, 337, 506, 338, 636, 340, 510, 342, 598, 343, 515, 346, 670, 347,
  521, 348, 610, 349, 525, 353, 662, 354, 531, 355, 621, 357, 535, 358, 709, 359,
  540, 360, 634, 362, 544, 363, 685, 366, 549, 364, 637, 371, 555, 372, 717, 374,
  560, 373, 654, 377, 566, 378, 710, 381, 571, 382, 669, 384, 575, 383, 753, 385,
  578, 387, 678, 389, 583, 390, 731, 392, 593, 393, 693, 394, 591, 397, 765, 398,
  600, 402, 705, 403, 602, 405, 755, 410, 614, 406, 714, 408, 613, 407, 807, 411,
  619, 413, 726, 414, 623, 415, 782, 418, 628, 421, 738, 423, 635, 425, 824, 426,
  641, 427, 750, 429, 642, 430, 805, 431, 648, 433, 759, 436, 650, 434, 851, 438,
  658, 439, 769, 440, 661, 441, 829, 445, 668, 447, 783, 449, 673, 446, 866, 452,
  679, 453, 792, 454, 682, 457, 853, 458, 688, 459, 803, 460, 692, 462, 910, 464,
  699, 465, 817, 466, 700, 471, 880, 474, 711, 472, 828, 478, 716, 473, 917, 480,
  721, 476, 837, 481, 723, 482, 904, 484, 727, 485, 850, 488, 732, 487, 956, 490,
  736, 491, 860, 493, 740, 494, 926, 495, 745, 499, 875, 502, 751, 501, 968, 503,
  756, 504, 884, 507, 761, 505, 947, 508, 763, 511, 890, 514, 771, 512, 1009]

private def validStage (k : ℕ) : Prop :=
  let l := entries.take (2 * k + 1)
  let d := l.getD k 0
  let x := entries.getD (2 * k + 1) 0
  let used := occupancy l
  0 < d ∧ 0 < x ∧ used.testBit x = false ∧ used.testBit (x + d) = false ∧
    ((used ||| (used >>> d)) ||| 1) % 2 ^ x = 2 ^ x - 1 ∧
    entries.take (2 * (k + 1) + 1) = l ++ [x, x + d]

private instance (k : ℕ) : Decidable (validStage k) := by
  unfold validStage
  infer_instance

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem checked_blocks (b : Fin 11) : ∀ i : Fin 29, validStage (29 * b.val + i.val) := by
  fin_cases b <;> decide +kernel

private theorem checked_stage {k : ℕ} (hk : k < 319) : validStage k := by
  have h := checked_blocks ⟨k / 29, by omega⟩ ⟨k % 29, by omega⟩
  simpa only [show 29 * (k / 29) + k % 29 = k by omega] using h

private theorem agrees (k : ℕ) (hk : k ≤ 319) : terms k = entries.take (2 * k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h := checked_stage (show k < 319 by omega)
    dsimp only [validStage] at h
    obtain ⟨hd, hx, hnew, hpartner, hblocked, hnext⟩ := h
    have hgreedy := certified_choice (entries.take (2 * k + 1)) k
      (entries.getD (2 * k + 1) 0) hd hx
      (fun hm => Bool.eq_false_iff.mp hnew ((occupancy_spec _ _).mpr hm))
      (fun hm => Bool.eq_false_iff.mp hpartner ((occupancy_spec _ _).mpr hm))
      (fun t ht => blocked_below (List.mem_range.mp ht) hblocked)
    rw [terms, ih (by omega), hgreedy]
    exact hnext.symm

set_option maxRecDepth 22000 in
set_option maxHeartbeats 2500000 in
private theorem covered : ∀ v : Fin 513, 1 ≤ v.val →
    v.val ∈ entries.take (min (7 * v.val / 5) 639) := by
  decide +kernel

private theorem entries_length : entries.length = 639 := by decide +kernel

/-- Each value through 512 occurs by index `⌊7v/5⌋` in the actual greedy sequence. -/
theorem bounded_deadline (v : ℕ) (hv : 1 ≤ v) (hle : v ≤ 512) :
    ∃ j : ℕ, 1 ≤ j ∧ 5 * j ≤ 7 * v ∧ a j = v := by
  obtain ⟨i, hi, hval⟩ := List.mem_iff_getElem.mp (covered ⟨v, by omega⟩ hv)
  have hi' : i < min (7 * v / 5) 639 := hi.trans_le (List.length_take_le _ _)
  have hiFull : i < entries.length := hi.trans_le (List.length_take_le' _ _)
  have hbase : terms 319 = entries := by
    exact (agrees 319 (by decide)).trans (List.take_of_length_le (by rw [entries_length]))
  refine ⟨i + 1, by omega, by omega, ?_⟩
  rw [a_eq_terms_getD (k := 319) (by omega) (by omega), hbase]
  rw [show i + 1 - 1 = i by omega, List.getD_eq_getElem _ _ hiFull]
  simpa only [List.getElem_take] using hval

/-- The deadline for larger even values. -/
def H1 : Prop :=
  ∀ v : ℕ, 512 < v → Even v → ∃ j : ℕ, 1 ≤ j ∧ j ≤ 2 * v ∧ a j = v

/-- The deadline for larger odd values. -/
def H2 : Prop :=
  ∀ v : ℕ, 512 < v → Odd v → ∃ j : ℕ, 1 ≤ j ∧ j ≤ 2 * v ∧ a j = v

theorem main : H1 → H2 → OMA.R_oeis_a372030_R3.H1 := by
  intro hEven hOdd v hv
  by_cases h : v ≤ 512
  · obtain ⟨j, hj, hbound, he⟩ := bounded_deadline v hv h
    exact ⟨j, hj, by omega, he⟩
  · rcases Nat.even_or_odd v with he | ho
    · exact hEven v (by omega) he
    · exact hOdd v (by omega) ho

end OMA.R_oeis_a372030_R3_H1_R1
