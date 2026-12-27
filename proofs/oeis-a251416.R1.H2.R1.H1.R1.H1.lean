import OMAReductions.R_oeis_a251416_R1_H2_R1_H1_R1

-- Source: https://oeis.org/A251416
-- Credit: Sudharsan Rajendiran

namespace OMA.P_oeis_a251416_R1_H2_R1_H1_R1_H1

open OMA.S_oeis_a251416

private def yTail : List ℕ :=
  [
    4, 9, 8, 15, 14, 5, 6, 25, 12, 35, 16, 7, 10, 21, 20, 27, 22, 39, 11, 13,
    33, 26, 45, 28, 51, 32, 17, 18, 85, 24, 55, 34, 65, 36, 91, 30, 49, 38, 63, 19,
    42, 95, 44, 57, 40, 69, 50, 23, 48, 115, 52, 75, 46, 81, 56, 87, 62, 29, 31, 58,
    93, 64, 99, 68, 77, 54, 119, 60, 133, 66, 161, 72, 175, 74, 105, 37, 70, 111, 76, 117,
    80, 123, 86, 41, 43, 82, 129, 88, 135, 92, 125, 78, 145, 84, 155, 94, 165, 47, 90, 329,
    96, 203, 100, 147, 104, 141, 98, 153, 106, 171, 53, 102, 265, 108, 185, 112, 195, 116, 143, 114,
    121, 118, 187, 59, 110, 177, 122, 159, 61, 120, 427, 124, 183, 128, 189, 130, 201, 136, 67, 126,
    335, 132, 205, 134, 215, 138, 235, 142, 225, 71, 140, 213, 146, 207, 73, 144, 365, 148, 219, 152,
    231, 158, 209, 79, 154, 237, 160, 243, 164, 249, 170, 83, 150, 581, 156, 217, 162, 245, 166, 255,
    172, 221, 168, 169, 174, 247, 176, 273, 178, 259, 89, 182, 267, 184, 261, 188, 279, 190, 291, 196,
    97, 180, 679, 186, 287, 192, 301, 194, 315, 202, 275, 101, 198, 505, 204, 295, 206, 285, 103, 200,
    309, 208, 297, 212, 253, 210, 299, 214, 325, 107, 220, 321, 218, 303, 109, 216, 545, 222, 305, 224,
    345, 226, 327, 113, 228, 565, 232, 339, 230, 333, 236, 351, 238, 363, 244, 319, 234, 341, 240, 403,
    242, 377, 246, 455, 248, 343, 250, 357, 254, 289, 127, 272, 381, 256, 369, 260, 387, 262, 375, 131,
    252, 655, 258, 355, 264, 395, 266, 405, 268, 385, 274, 371, 137, 280, 411, 278, 393, 139, 270, 973,
    276, 413, 282, 469, 284, 399, 286, 323, 288, 361, 290, 437, 292, 391, 294, 425, 296, 415, 298, 435,
    149, 300, 1043, 302, 441, 151, 306, 755, 304, 445, 308, 465, 314, 417, 157, 312, 785, 316, 471, 310,
    423, 320, 429, 322, 407, 318, 451, 324, 473, 326, 495, 163, 330, 1141, 328, 483, 332, 447, 334, 453,
    167, 336, 835, 338, 475, 344, 485, 342, 515, 346, 525, 173, 340, 519, 350, 459, 352, 477, 356, 489,
    358, 501, 179, 348, 895, 354, 535, 362, 555, 181, 360, 1267, 366, 497, 368, 511, 370, 539, 372, 517,
    364, 561, 376, 493, 378, 527, 380, 629, 382, 481, 191, 390, 1337, 374, 553, 384, 595, 386, 567, 193,
    392, 579, 388, 507, 394, 513, 197, 396, 985, 398, 575, 199, 400, 597, 404, 531, 406, 537, 410, 543,
    412, 549, 416, 573, 418, 585, 422, 533, 211, 442, 633, 424, 591, 428, 603, 430, 609, 436, 551, 402,
    589, 408, 665, 414, 605, 426, 583, 420, 649, 432, 671, 434, 627, 446, 615, 223, 438, 1115, 444, 625,
    448, 635, 452, 645, 454, 559, 227, 468, 1135, 456, 685, 458, 675, 229, 440, 687, 460, 639, 464, 621,
    466, 529, 233, 506, 699, 470, 651, 472, 623, 450, 637, 474, 611, 462, 689, 476, 715, 478, 663, 239,
    480, 1673, 482, 693, 241, 484, 723, 488, 657, 490, 669, 494, 681, 496, 705, 502, 695, 251, 500, 753,
    508, 711, 512, 717, 514, 729, 257, 486, 1285, 492, 725, 498, 667, 504, 713, 510, 851, 516, 703, 520,
    777, 524, 707, 522, 721, 526, 735, 263, 518, 789, 530, 741, 536, 747, 532, 759, 538, 737, 269, 528,
    1345, 534, 745, 542, 765, 271, 540, 1897, 544, 749, 548, 763, 550, 791, 552, 833, 554, 697, 277, 574,
    831, 556, 771, 560, 783, 562, 795, 281, 546, 1405, 558, 805, 564, 775, 566, 815, 283, 570, 1981, 568,
    819, 578, 767, 576, 793, 580, 871, 582, 845, 584, 825, 586, 781
  ]

private def yTable : List ℕ :=
  [
    1, 2, 3, 4, 9, 8, 15, 14, 5, 6, 25, 12, 35, 16, 7, 10, 21, 20, 27, 22,
    39, 11, 13, 33, 26, 45, 28, 51, 32, 17, 18, 85, 24, 55, 34, 65, 36, 91, 30, 49,
    38, 63, 19, 42, 95, 44, 57, 40, 69, 50, 23, 48, 115, 52, 75, 46, 81, 56, 87, 62,
    29, 31, 58, 93, 64, 99, 68, 77, 54, 119, 60, 133, 66, 161, 72, 175, 74, 105, 37, 70,
    111, 76, 117, 80, 123, 86, 41, 43, 82, 129, 88, 135, 92, 125, 78, 145, 84, 155, 94, 165,
    47, 90, 329, 96, 203, 100, 147, 104, 141, 98, 153, 106, 171, 53, 102, 265, 108, 185, 112, 195,
    116, 143, 114, 121, 118, 187, 59, 110, 177, 122, 159, 61, 120, 427, 124, 183, 128, 189, 130, 201,
    136, 67, 126, 335, 132, 205, 134, 215, 138, 235, 142, 225, 71, 140, 213, 146, 207, 73, 144, 365,
    148, 219, 152, 231, 158, 209, 79, 154, 237, 160, 243, 164, 249, 170, 83, 150, 581, 156, 217, 162,
    245, 166, 255, 172, 221, 168, 169, 174, 247, 176, 273, 178, 259, 89, 182, 267, 184, 261, 188, 279,
    190, 291, 196, 97, 180, 679, 186, 287, 192, 301, 194, 315, 202, 275, 101, 198, 505, 204, 295, 206,
    285, 103, 200, 309, 208, 297, 212, 253, 210, 299, 214, 325, 107, 220, 321, 218, 303, 109, 216, 545,
    222, 305, 224, 345, 226, 327, 113, 228, 565, 232, 339, 230, 333, 236, 351, 238, 363, 244, 319, 234,
    341, 240, 403, 242, 377, 246, 455, 248, 343, 250, 357, 254, 289, 127, 272, 381, 256, 369, 260, 387,
    262, 375, 131, 252, 655, 258, 355, 264, 395, 266, 405, 268, 385, 274, 371, 137, 280, 411, 278, 393,
    139, 270, 973, 276, 413, 282, 469, 284, 399, 286, 323, 288, 361, 290, 437, 292, 391, 294, 425, 296,
    415, 298, 435, 149, 300, 1043, 302, 441, 151, 306, 755, 304, 445, 308, 465, 314, 417, 157, 312, 785,
    316, 471, 310, 423, 320, 429, 322, 407, 318, 451, 324, 473, 326, 495, 163, 330, 1141, 328, 483, 332,
    447, 334, 453, 167, 336, 835, 338, 475, 344, 485, 342, 515, 346, 525, 173, 340, 519, 350, 459, 352,
    477, 356, 489, 358, 501, 179, 348, 895, 354, 535, 362, 555, 181, 360, 1267, 366, 497, 368, 511, 370,
    539, 372, 517, 364, 561, 376, 493, 378, 527, 380, 629, 382, 481, 191, 390, 1337, 374, 553, 384, 595,
    386, 567, 193, 392, 579, 388, 507, 394, 513, 197, 396, 985, 398, 575, 199, 400, 597, 404, 531, 406,
    537, 410, 543, 412, 549, 416, 573, 418, 585, 422, 533, 211, 442, 633, 424, 591, 428, 603, 430, 609,
    436, 551, 402, 589, 408, 665, 414, 605, 426, 583, 420, 649, 432, 671, 434, 627, 446, 615, 223, 438,
    1115, 444, 625, 448, 635, 452, 645, 454, 559, 227, 468, 1135, 456, 685, 458, 675, 229, 440, 687, 460,
    639, 464, 621, 466, 529, 233, 506, 699, 470, 651, 472, 623, 450, 637, 474, 611, 462, 689, 476, 715,
    478, 663, 239, 480, 1673, 482, 693, 241, 484, 723, 488, 657, 490, 669, 494, 681, 496, 705, 502, 695,
    251, 500, 753, 508, 711, 512, 717, 514, 729, 257, 486, 1285, 492, 725, 498, 667, 504, 713, 510, 851,
    516, 703, 520, 777, 524, 707, 522, 721, 526, 735, 263, 518, 789, 530, 741, 536, 747, 532, 759, 538,
    737, 269, 528, 1345, 534, 745, 542, 765, 271, 540, 1897, 544, 749, 548, 763, 550, 791, 552, 833, 554,
    697, 277, 574, 831, 556, 771, 560, 783, 562, 795, 281, 546, 1405, 558, 805, 564, 775, 566, 815, 283,
    570, 1981, 568, 819, 578, 767, 576, 793, 580, 871, 582, 845, 584, 825, 586, 781
  ]

private def MaskInv (L : List ℕ) (mask : ℕ) : Prop :=
  ∀ x : ℕ, x ∈ L ↔ mask.testBit x = true

private lemma maskInv_init : MaskInv [3, 2, 1] 14 := by
  intro x
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (rfl | rfl | rfl) <;> decide
  · intro h
    by_cases hx : x < 4
    · interval_cases x <;> simp_all
    · have hlt : 14 < 2 ^ x := by
        have h4 : 2 ^ 4 ≤ 2 ^ x := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hfalse : (14 : ℕ).testBit x = false := Nat.testBit_eq_false_of_lt hlt
      rw [hfalse] at h
      exact absurd h (by decide)

private lemma maskInv_cons {L : List ℕ} {mask : ℕ} (h : MaskInv L mask) (m : ℕ) :
    MaskInv (m :: L) (mask ||| (1 <<< m)) := by
  intro x
  rw [List.mem_cons, h x, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft]
  constructor
  · rintro (rfl | hx)
    · right
      simp
    · left; exact hx
  · rintro (hx | hx)
    · right; exact hx
    · left
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
      rcases hx with ⟨hle, h1⟩
      have h0 : x - m = 0 := by
        by_contra hne
        have hgt : 1 < 2 ^ (x - m) := by
          have : 2 ^ 1 ≤ 2 ^ (x - m) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        have hf := Nat.testBit_eq_false_of_lt hgt
        rw [hf] at h1
        exact absurd h1 (by decide)
      omega

private def allFail (a b mask : ℕ) : ℕ → Bool
  | 0 => true
  | x + 1 =>
    (if x = 0 then true
     else mask.testBit x || (Nat.gcd x b != 1) || (Nat.gcd x a <= 1)) &&
    allFail a b mask x

private lemma allFail_spec {a b mask : ℕ} :
    ∀ n : ℕ, allFail a b mask n = true →
      ∀ x : ℕ, 0 < x → x < n →
        mask.testBit x = true ∨ Nat.gcd x b ≠ 1 ∨ Nat.gcd x a ≤ 1
  | 0, _, _, _, hlt => by omega
  | n + 1, h, x, hx0, hxlt => by
      simp only [allFail, Bool.and_eq_true] at h
      by_cases hxn : x = n
      · subst hxn
        have hne : x ≠ 0 := by omega
        have h1 := h.1
        simp only [hne, ↓reduceIte, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at h1
        rcases h1 with (h11 | h12) | h13
        · left; exact h11
        · right; left; exact h12
        · right; right; exact h13
      · exact allFail_spec n h.2 x hx0 (by omega)

private def checkNext (a b mask m : ℕ) : Bool :=
  decide (0 < m) && !mask.testBit m && (Nat.gcd m b == 1) && decide (1 < Nat.gcd m a) &&
  allFail a b mask m

private lemma next_eq_of_checkNext {a b mask m : ℕ} {rest : List ℕ}
    (hinv : MaskInv (b :: a :: rest) mask) (hc : checkNext a b mask m = true) :
    next (b :: a :: rest) = m := by
  simp only [checkNext, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hc
  rcases hc with ⟨⟨⟨⟨hm0, hnotbit⟩, hgb⟩, hga⟩, hfail⟩
  have hnotmem : m ∉ b :: a :: rest := by
    intro hmem
    have := (hinv m).mp hmem
    rw [hnotbit] at this
    exact absurd this (by decide)
  have hmemS : m ∈ {x : ℕ | 0 < x ∧ x ∉ b :: a :: rest ∧
      Nat.gcd x ((b :: a :: rest).getD 0 0) = 1 ∧ 1 < Nat.gcd x ((b :: a :: rest).getD 1 0)} :=
    ⟨hm0, hnotmem, hgb, hga⟩
  unfold next
  apply le_antisymm
  · exact Nat.sInf_le hmemS
  · apply le_csInf ⟨m, hmemS⟩
    intro x hx
    rcases hx with ⟨hx0, hxnot, hxgb, hxga⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hxgb hxga
    by_contra hge
    have hlt : x < m := by omega
    rcases allFail_spec m hfail x hx0 hlt with hb | hnb | hna
    · exact hxnot ((hinv x).mpr hb)
    · exact hnb hxgb
    · exact absurd hxga (by omega)

private def checkChain : List ℕ → ℕ → ℕ → ℕ → Bool
  | [], _, _, _ => true
  | m :: tl, b, a, mask =>
    checkNext a b mask m && checkChain tl m b (mask ||| (1 <<< m))

private lemma checkChain_ok : checkChain yTail 3 2 14 = true := by decide +kernel

private lemma terms_eq_of_checkChain :
    ∀ (tl : List ℕ) (k b a mask : ℕ) (rest : List ℕ),
      terms k = b :: a :: rest →
      MaskInv (b :: a :: rest) mask →
      checkChain tl b a mask = true →
      terms (k + tl.length) = tl.reverse ++ (b :: a :: rest)
  | [], k, b, a, _, rest, htk, _, _ => by
      simp [htk]
  | m :: tl, k, b, a, mask, rest, htk, hinv, hc => by
      simp only [checkChain, Bool.and_eq_true] at hc
      have hnext : next (b :: a :: rest) = m := next_eq_of_checkNext hinv hc.1
      have htk1 : terms (k + 1) = m :: b :: a :: rest := by
        simp only [terms, htk, hnext]
      have hinv1 : MaskInv (m :: b :: a :: rest) (mask ||| (1 <<< m)) := maskInv_cons hinv m
      have ih := terms_eq_of_checkChain tl (k + 1) m b (mask ||| (1 <<< m)) (a :: rest) htk1 hinv1 hc.2
      have hlen : k + (m :: tl).length = (k + 1) + tl.length := by simp; omega
      rw [hlen, ih]
      simp [List.append_assoc]

private lemma terms_633_rev : (terms 633).reverse = yTable := by
  have h633 : terms (0 + yTail.length) = yTail.reverse ++ [3, 2, 1] :=
    terms_eq_of_checkChain yTail 0 3 2 14 [1] rfl maskInv_init checkChain_ok
  have hlen : yTail.length = 633 := by decide +kernel
  rw [hlen, zero_add] at h633
  rw [h633]
  have hrev : (yTail.reverse ++ [3, 2, 1]).reverse = yTable := by decide +kernel
  exact hrev

private lemma terms_rev_getD_mono :
    ∀ (d k i : ℕ), i < (terms k).length →
      (terms (k + d)).reverse.getD i 0 = (terms k).reverse.getD i 0
  | 0, _, _, _ => rfl
  | d + 1, k, i, hi => by
      have hstep : (terms (k + d + 1)).reverse = (terms (k + d)).reverse ++ [next (terms (k + d))] := by
        simp [terms]
      have hlen_le : ∀ t : ℕ, (terms k).length ≤ (terms (k + t)).length := by
        intro t
        induction t with
        | zero => exact le_rfl
        | succ t ih =>
          have : (terms (k + (t + 1))).length = (terms (k + t)).length + 1 := by simp [terms]
          omega
      have hi' : i < (terms (k + d)).reverse.length := by
        rw [List.length_reverse]
        exact lt_of_lt_of_le hi (hlen_le d)
      have hadd : k + (d + 1) = k + d + 1 := by omega
      rw [hadd, hstep]
      have happ : ((terms (k + d)).reverse ++ [next (terms (k + d))]).getD i 0 =
          (terms (k + d)).reverse.getD i 0 := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi']
      rw [happ]
      exact terms_rev_getD_mono d k i hi

private lemma terms_length (k : ℕ) : (terms k).length = k + 3 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih]

private lemma yellowstone_eq_yTable {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ 636) :
    yellowstone n = yTable.getD (n - 1) 0 := by
  unfold yellowstone
  by_cases hle : n ≤ 633
  · have hmono := terms_rev_getD_mono (633 - n) n (n - 1) (by rw [terms_length]; omega)
    have hadd : n + (633 - n) = 633 := by omega
    rw [hadd, terms_633_rev] at hmono
    exact hmono.symm
  · have hmono := terms_rev_getD_mono (n - 633) 633 (n - 1) (by rw [terms_length]; omega)
    have hadd : 633 + (n - 633) = n := by omega
    rw [hadd, terms_633_rev] at hmono
    exact hmono

private def firstIdxTable : List (ℕ × ℕ) :=
  [(211, 450), (223, 477), (227, 488), (229, 495), (233, 504), (239, 521), (241, 526), (251, 539), (257, 548), (263, 569), (269, 580), (271, 587), (277, 600), (281, 609), (283, 618), (293, 635)]

private lemma prime_mem_table :
    ∀ p : Fin 301, p.1.Prime → 199 < p.1 →
      ∃ e ∈ firstIdxTable, e.1 = p.1 := by
  decide +kernel

private lemma firstIdx_spec :
    ∀ e ∈ firstIdxTable,
      4 ≤ e.2 ∧ e.2 ≤ 635 ∧
      e.1 ∣ yTable.getD (e.2 - 1) 0 ∧
      ∀ j : Fin (e.2 - 1), ¬ e.1 ∣ yTable.getD j.1 0 := by
  decide +kernel

private lemma k_eq_firstIdx {p k idx : ℕ}
    (hmem : (p, idx) ∈ firstIdxTable)
    (hdvd : p ∣ yellowstone (k + 4))
    (hmin : ∀ i < k + 3, ¬ p ∣ yellowstone (i + 1)) :
    k + 4 = idx := by
  obtain ⟨h4, h635, hdiv_idx, hnone⟩ := firstIdx_spec (p, idx) hmem
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hy := yellowstone_eq_yTable (n := k + 4) (by omega) (by omega)
    rw [hy] at hdvd
    exact hnone ⟨k + 3, by omega⟩ hdvd
  · have hy := yellowstone_eq_yTable (n := idx) (by omega) (by omega)
    have h1 := hmin (idx - 1) (by omega)
    have heq : idx - 1 + 1 = idx := by omega
    rw [heq, hy] at h1
    exact h1 hdiv_idx

private def h1Table : List (ℕ × ℕ × List ℕ) :=
  [
    (211, 2, [223, 227, 237, 266, 308]),
    (211, 3, [160, 189, 210, 227]),
    (211, 5, [144, 146, 148]),
    (223, 2, [239, 248, 256, 260, 266]),
    (223, 3, [160, 189, 210, 233]),
    (223, 5, [146, 148, 179]),
    (227, 2, [246, 250, 256, 260, 266]),
    (227, 3, [160, 189, 210, 233]),
    (227, 5, [146, 179, 210]),
    (229, 2, [246, 250, 256, 260, 266]),
    (229, 3, [160, 189, 210, 233]),
    (229, 5, [146, 179, 210]),
    (233, 2, [250, 256, 260, 266, 282]),
    (233, 3, [167, 189, 210, 233]),
    (233, 5, [146, 179, 210]),
    (239, 2, [254, 260, 266, 282, 308]),
    (239, 3, [167, 189, 210, 233]),
    (239, 5, [179, 210, 215]),
    (241, 2, [254, 260, 266, 282, 308]),
    (241, 3, [167, 189, 210, 233]),
    (241, 5, [179, 210, 215]),
    (251, 2, [268, 282, 310, 345, 513]),
    (251, 3, [189, 194, 198, 210]),
    (251, 5, [179, 210, 215]),
    (257, 2, [275, 282, 300, 308, 345]),
    (257, 3, [189, 194, 198, 210]),
    (257, 5, [210, 215, 217]),
    (263, 2, [284, 295, 300, 308, 345]),
    (263, 3, [196, 198, 210, 233]),
    (263, 5, [210, 215, 217]),
    (269, 2, [290, 295, 308, 513, 553]),
    (269, 3, [196, 198, 210, 233]),
    (269, 5, [210, 215, 217]),
    (271, 2, [290, 295, 308, 513, 553]),
    (271, 3, [196, 198, 210, 233]),
    (271, 5, [210, 215, 217]),
    (277, 2, [295, 302, 308, 318, 345]),
    (277, 3, [196, 198, 233, 242]),
    (277, 5, [215, 217, 240]),
    (281, 2, [302, 308, 318, 339, 345]),
    (281, 3, [198, 222, 233, 242]),
    (281, 5, [215, 217, 240]),
    (283, 2, [304, 308, 318, 339, 345]),
    (283, 3, [198, 222, 233, 242]),
    (283, 5, [215, 217, 240]),
    (293, 2, [314, 318, 323, 339, 345]),
    (293, 3, [222, 233, 242, 249]),
    (293, 5, [215, 240, 242])
  ]

private lemma h1_find :
    ∀ p : Fin 301, p.1.Prime → 199 < p.1 →
      ∀ r : Fin 7, r.1.Prime → r.1 ^ 3 < p.1 →
        ∃ e ∈ h1Table, e.1 = p.1 ∧ e.2.1 = r.1 := by
  decide +kernel

private lemma h1_table_ok :
    ∀ e ∈ h1Table,
      let p := e.1
      let r := e.2.1
      let s := e.2.2
      let idx := (firstIdxTable.find? (fun x => x.1 == p)).map Prod.snd |>.getD 0
      s.Nodup ∧
      p ≤ r * (r + 1) ^ s.length ∧
      (∀ i ∈ s, i + 4 ≤ idx + 1 ∧ r ∣ yTable.getD (i + 1) 0 ∧ p ≤ yTable.getD (i + 3) 0) ∧
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.gcd (yTable.getD (i + 2) 0) (yTable.getD (j + 2) 0) ≤ r) := by
  decide +kernel

private lemma find_idx_eq :
    ∀ e ∈ firstIdxTable,
      ((firstIdxTable.find? (fun x => x.1 == e.1)).map Prod.snd).getD 0 = e.2 := by
  decide +kernel

end OMA.P_oeis_a251416_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a251416_R1_H2_R1_H1_R1.H1 := by
  intro p k hp_le hp_pr hp199 hdvd hmin r hr_pr hr3
  have hr_lt7 : r < 7 := by
    by_contra hge
    have h7 : 7 ≤ r := by omega
    have : 7 ^ 3 ≤ r ^ 3 := Nat.pow_le_pow_left h7 3
    omega
  obtain ⟨⟨p', idx⟩, hidx_mem, hp'_eq⟩ :=
    OMA.P_oeis_a251416_R1_H2_R1_H1_R1_H1.prime_mem_table ⟨p, by omega⟩ hp_pr hp199
  dsimp only at hp'_eq
  subst hp'_eq
  have hk_eq : k + 4 = idx :=
    OMA.P_oeis_a251416_R1_H2_R1_H1_R1_H1.k_eq_firstIdx hidx_mem hdvd hmin
  have hidx_le : idx ≤ 635 :=
    (OMA.P_oeis_a251416_R1_H2_R1_H1_R1_H1.firstIdx_spec (p', idx) hidx_mem).2.1
  obtain ⟨⟨p'', r'', s⟩, hs_mem, hp''_eq, hr''_eq⟩ :=
    OMA.P_oeis_a251416_R1_H2_R1_H1_R1_H1.h1_find ⟨p', by omega⟩ hp_pr hp199 ⟨r, hr_lt7⟩ hr_pr hr3
  dsimp only at hp''_eq hr''_eq
  subst hp''_eq; subst hr''_eq
  have hspec := OMA.P_oeis_a251416_R1_H2_R1_H1_R1_H1.h1_table_ok (p'', r'', s) hs_mem
  have hfind := OMA.P_oeis_a251416_R1_H2_R1_H1_R1_H1.find_idx_eq (p'', idx) hidx_mem
  dsimp only at hspec hfind
  rw [hfind] at hspec
  rcases hspec with ⟨hnodup, hcard, hi_ok, hgcd_ok⟩
  refine ⟨s.toFinset, ?_, ?_, ?_⟩
  · rw [List.toFinset_card_of_nodup hnodup]
    exact hcard
  · intro i hi
    have his : i ∈ s := List.mem_toFinset.mp hi
    rcases hi_ok i his with ⟨hle, hd2, hge4⟩
    have hy2 := OMA.P_oeis_a251416_R1_H2_R1_H1_R1_H1.yellowstone_eq_yTable (n := i + 2)
      (by omega) (by omega)
    have hy4 := OMA.P_oeis_a251416_R1_H2_R1_H1_R1_H1.yellowstone_eq_yTable (n := i + 4)
      (by omega) (by omega)
    refine ⟨by omega, ?_, ?_⟩
    · simpa [hy2] using hd2
    · simpa [hy4] using hge4
  · intro i hi j hj hij
    have his : i ∈ s := List.mem_toFinset.mp hi
    have hjs : j ∈ s := List.mem_toFinset.mp hj
    have hlei := (hi_ok i his).1
    have hlej := (hi_ok j hjs).1
    have hyi := OMA.P_oeis_a251416_R1_H2_R1_H1_R1_H1.yellowstone_eq_yTable (n := i + 3)
      (by omega) (by omega)
    have hyj := OMA.P_oeis_a251416_R1_H2_R1_H1_R1_H1.yellowstone_eq_yTable (n := j + 3)
      (by omega) (by omega)
    simpa [hyi, hyj] using hgcd_ok i his j hjs hij
