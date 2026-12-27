import OMAReductions.R_oeis_a251239_R2_H2_R1

/-!
Proof of `OMA.R_oeis_a251239_R2_H2_R1.H1`.

We verify the first 308 terms of the Yellowstone permutation `A098550` (`rowList k` for all
`k ≤ 305`) using a bitmask-tracked certificate checker that validates both feasibility and
minimality of `next (rowList k)` at each step. From the certified table we recover exact values
of `Y i` for `1 ≤ i ≤ 305` and `rowList (n + 2)` for `n ≤ 300`, compute `minFac (Y (n + 2))`
via a structurally recursive divisor search, and verify the target disjunction for every valid
`(n, p, x)` with `n ≤ 300`, `p.Prime`, `11 ≤ p`, `first p = n + 4`, `(Y (n + 2)).minFac ≠ 2`,
`x < p`, and `(Y (n + 2)).minFac ∣ x`.
-/

namespace OMA.P_oeis_a251239_R2_H2_R1_H1

open OMA.S_oeis_a251239 OMA.Yellowstone

private def certTail : List ℕ :=
[
  4, 9, 8, 15, 14, 5, 6, 25, 12, 35, 16, 7, 10, 21, 20,
  27, 22, 39, 11, 13, 33, 26, 45, 28, 51, 32, 17, 18, 85, 24,
  55, 34, 65, 36, 91, 30, 49, 38, 63, 19, 42, 95, 44, 57, 40,
  69, 50, 23, 48, 115, 52, 75, 46, 81, 56, 87, 62, 29, 31, 58,
  93, 64, 99, 68, 77, 54, 119, 60, 133, 66, 161, 72, 175, 74, 105,
  37, 70, 111, 76, 117, 80, 123, 86, 41, 43, 82, 129, 88, 135, 92,
  125, 78, 145, 84, 155, 94, 165, 47, 90, 329, 96, 203, 100, 147, 104,
  141, 98, 153, 106, 171, 53, 102, 265, 108, 185, 112, 195, 116, 143, 114,
  121, 118, 187, 59, 110, 177, 122, 159, 61, 120, 427, 124, 183, 128, 189,
  130, 201, 136, 67, 126, 335, 132, 205, 134, 215, 138, 235, 142, 225, 71,
  140, 213, 146, 207, 73, 144, 365, 148, 219, 152, 231, 158, 209, 79, 154,
  237, 160, 243, 164, 249, 170, 83, 150, 581, 156, 217, 162, 245, 166, 255,
  172, 221, 168, 169, 174, 247, 176, 273, 178, 259, 89, 182, 267, 184, 261,
  188, 279, 190, 291, 196, 97, 180, 679, 186, 287, 192, 301, 194, 315, 202,
  275, 101, 198, 505, 204, 295, 206, 285, 103, 200, 309, 208, 297, 212, 253,
  210, 299, 214, 325, 107, 220, 321, 218, 303, 109, 216, 545, 222, 305, 224,
  345, 226, 327, 113, 228, 565, 232, 339, 230, 333, 236, 351, 238, 363, 244,
  319, 234, 341, 240, 403, 242, 377, 246, 455, 248, 343, 250, 357, 254, 289,
  127, 272, 381, 256, 369, 260, 387, 262, 375, 131, 252, 655, 258, 355, 264,
  395, 266, 405, 268, 385, 274, 371, 137, 280, 411, 278, 393, 139, 270, 973,
  276, 413, 282, 469, 284
]

private def certSeq : List ℕ := [1, 2, 3] ++ certTail

private def checkLess (mask a b : ℕ) : ℕ → Bool
  | 0 => true
  | m + 1 =>
    (mask.testBit m || decide (Nat.gcd b m ≠ 1) || decide (Nat.gcd a m ≤ 1)) &&
    checkLess mask a b m

private def checkChain (mask a b : ℕ) : List ℕ → Bool
  | [] => true
  | c :: rest =>
    (!mask.testBit c) && decide (Nat.gcd b c = 1) && decide (1 < Nat.gcd a c) &&
    checkLess mask a b c &&
    checkChain (mask ||| (1 <<< c)) b c rest

private def firstDiv (y d : ℕ) : ℕ → ℕ
  | 0 => y
  | fuel + 1 => if y % d = 0 then d else firstDiv y (d + 1) fuel

private def noEarlierDiv (p : ℕ) : List ℕ → Bool
  | [] => true
  | v :: rest => decide (v % p ≠ 0) && noEarlierDiv p rest

private def checkX (row : List ℕ) (y5 mf : ℕ) : ℕ → Bool
  | 0 => true
  | x + 1 =>
    (decide (x % mf ≠ 0) || decide (x ∈ row) || decide (Nat.gcd y5 x ≠ 1)) &&
    checkX row y5 mf x

private def checkPForN (prefixPrev row : List ℕ) (y4 y5 mf : ℕ) : ℕ → Bool
  | 0 => true
  | p + 1 =>
    let ok :=
      if 11 ≤ p ∧ y4 % p = 0 ∧ firstDiv p 2 p = p ∧ noEarlierDiv p prefixPrev then
        checkX row y5 mf p
      else
        true
    ok && checkPForN prefixPrev row y4 y5 mf p

private def checkOneN (n : ℕ) : Bool :=
  let y2 := certSeq.getD (n + 1) 0
  let y4 := certSeq.getD (n + 3) 0
  let y5 := certSeq.getD (n + 4) 0
  if y2 < 2 || y2 % 2 = 0 then
    true
  else
    let mf := firstDiv y2 2 y2
    checkPForN (certSeq.take (n + 3)) (certSeq.take (n + 5)) y4 y5 mf (y4 + 1)

private def checkAllN : ℕ → Bool
  | 0 => true
  | k + 1 => checkOneN k && checkAllN k

private def checkGeTwo : List ℕ → Bool
  | [] => true
  | v :: rest => decide (2 ≤ v) && checkGeTwo rest

private theorem certTail_len : certTail.length = 305 := by decide +kernel

private theorem checkChain_ok : checkChain 14 2 3 certTail = true := by decide +kernel

private theorem checkGeTwo_ok : checkGeTwo certTail = true := by decide +kernel

private theorem checkAllN_ok : checkAllN 301 = true := by decide +kernel

private theorem testBit_one_shl (x m : ℕ) :
    (1 <<< x).testBit m = decide (x = m) := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]

private theorem checkLess_sound (mask a b : ℕ) :
    ∀ k, checkLess mask a b k = true →
      ∀ m < k, mask.testBit m = true ∨ Nat.gcd b m ≠ 1 ∨ Nat.gcd a m ≤ 1
  | 0, _, _, hm => absurd hm (Nat.not_lt_zero _)
  | k + 1, h, m, hm => by
    simp only [checkLess, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
    · exact checkLess_sound mask a b k h.2 m hlt
    · rcases h.1 with (h1 | h2) | h3
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)

private theorem next_eq_of_cert (L : List ℕ) (mask a b c : ℕ)
    (hmask : ∀ m, mask.testBit m = true ↔ m ∈ L)
    (ha : L.dropLast.getLastD 0 = a)
    (hb : L.getLastD 0 = b)
    (hc_not : mask.testBit c = false)
    (hc_g1 : Nat.gcd b c = 1)
    (hc_g2 : 1 < Nat.gcd a c)
    (hless : checkLess mask a b c = true) :
    next L = c := by
  unfold next
  rw [ha, hb]
  set S : Set ℕ := {m : ℕ | m ∉ L ∧ Nat.gcd b m = 1 ∧ 1 < Nat.gcd a m}
  have hcS : c ∈ S := by
    refine ⟨?_, hc_g1, hc_g2⟩
    intro hmem
    have := (hmask c).mpr hmem
    rw [hc_not] at this
    cases this
  apply le_antisymm
  · exact Nat.sInf_le hcS
  · apply le_csInf ⟨c, hcS⟩
    intro m hm
    by_contra hlt
    push Not at hlt
    rcases checkLess_sound mask a b c hless m hlt with h1 | h2 | h3
    · exact hm.1 ((hmask m).mp h1)
    · exact h2 hm.2.1
    · have := hm.2.2
      omega

private theorem getLastD_append_singleton : ∀ (L : List ℕ) (c : ℕ),
    (L ++ [c]).getLastD 0 = c
  | [], _ => rfl
  | [_], _ => rfl
  | _ :: y :: ys, c => getLastD_append_singleton (y :: ys) c

private theorem dropLast_append_singleton (L : List ℕ) (c : ℕ) :
    (L ++ [c]).dropLast = L := by
  simp

private theorem checkChain_sound :
    ∀ (ts : List ℕ) (k : ℕ) (L : List ℕ) (mask a b : ℕ),
      rowList k = L →
      (∀ m, mask.testBit m = true ↔ m ∈ L) →
      L.dropLast.getLastD 0 = a →
      L.getLastD 0 = b →
      checkChain mask a b ts = true →
      ∀ j ≤ ts.length, rowList (k + j) = L ++ ts.take j
  | [], k, L, _, _, _, hL, _, _, _, _, j, hj => by
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
    subst hj0
    simp [hL]
  | c :: rest, k, L, mask, a, b, hL, hmask, ha, hb, hchk, j, hj => by
    simp only [checkChain, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hchk
    obtain ⟨⟨⟨⟨hc_not, hc_g1⟩, hc_g2⟩, hless⟩, hrest⟩ := hchk
    cases j with
    | zero => simp [hL]
    | succ j' =>
      have hnext : next L = c :=
        next_eq_of_cert L mask a b c hmask ha hb hc_not hc_g1 hc_g2 hless
      have hrow1 : rowList (k + 1) = L ++ [c] := by
        change rowList k ++ [next (rowList k)] = L ++ [c]
        rw [hL, hnext]
      have hmask' : ∀ m, (mask ||| (1 <<< c)).testBit m = true ↔ m ∈ L ++ [c] := by
        intro m
        rw [Nat.testBit_or, testBit_one_shl, Bool.or_eq_true, decide_eq_true_eq,
          hmask m, List.mem_append, List.mem_singleton, eq_comm]
      have ha' : (L ++ [c]).dropLast.getLastD 0 = b := by
        rw [dropLast_append_singleton, hb]
      have hb' : (L ++ [c]).getLastD 0 = c := getLastD_append_singleton L c
      have ih := checkChain_sound rest (k + 1) (L ++ [c]) (mask ||| (1 <<< c)) b c
        hrow1 hmask' ha' hb' hrest j' (Nat.le_of_succ_le_succ hj)
      rw [show k + (j' + 1) = (k + 1) + j' by omega, ih, List.take_succ_cons, List.append_assoc]
      rfl

private theorem rowList_eq_cert (k : ℕ) (hk : k ≤ 305) :
    rowList k = certSeq.take (k + 3) := by
  have hmask0 : ∀ m, (14 : ℕ).testBit m = true ↔ m ∈ ([1, 2, 3] : List ℕ) := by
    intro m
    by_cases hm : m < 4
    · interval_cases m <;> decide
    · have hfalse : (14 : ℕ).testBit m = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 14 < 2 ^ 4)
          (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [hfalse]
      omega
  have h := checkChain_sound certTail 0 [1, 2, 3] 14 2 3 rfl hmask0 rfl rfl checkChain_ok
    k (by rw [certTail_len]; exact hk)
  rw [zero_add] at h
  rw [h]
  unfold certSeq
  rfl

private theorem getD_take_of_lt {α : Type*} (l : List α) (n i : ℕ) (d : α) (h : i < n) :
    (l.take n).getD i d = l.getD i d := by
  induction l generalizing n i with
  | nil => simp
  | cons x xs ih =>
    cases n with
    | zero => omega
    | succ n' =>
      cases i with
      | zero => rfl
      | succ i' => exact ih n' i' (by omega)

private theorem Y_eq_cert (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ 305) :
    Y i = certSeq.getD (i - 1) 0 := by
  unfold Y
  rw [rowList_eq_cert i hi2]
  exact getD_take_of_lt certSeq (i + 3) (i - 1) 0 (by omega)

private theorem firstDiv_spec (y : ℕ) :
    ∀ (fuel d : ℕ), 2 ≤ d → d ≤ y → y ≤ d + fuel →
      let r := firstDiv y d fuel
      d ≤ r ∧ r ∣ y ∧ ∀ k, d ≤ k → k < r → ¬ (k ∣ y)
  | 0, d, _, hdy, hle => by
    simp only [firstDiv]
    refine ⟨hdy, dvd_refl y, ?_⟩
    intro k hk1 hk2
    omega
  | fuel + 1, d, hd, hdy, hle => by
    simp only [firstDiv]
    split_ifs with hmod
    · refine ⟨le_refl d, Nat.dvd_of_mod_eq_zero hmod, ?_⟩
      intro k hk1 hk2
      omega
    · have hne_dy : d ≠ y := by
        intro heq
        subst heq
        exact hmod (Nat.mod_self d)
      have ih := firstDiv_spec y fuel (d + 1) (by omega) (by omega) (by omega)
      refine ⟨le_trans (Nat.le_succ d) ih.1, ih.2.1, ?_⟩
      intro k hk1 hk2
      rcases eq_or_lt_of_le hk1 with rfl | hgt
      · exact fun hdvd => hmod (Nat.mod_eq_zero_of_dvd hdvd)
      · exact ih.2.2 k (Nat.succ_le_of_lt hgt) hk2

private theorem firstDiv_eq_minFac (y : ℕ) (hy : 2 ≤ y) :
    firstDiv y 2 y = y.minFac := by
  have hs := firstDiv_spec y y 2 (le_refl 2) hy (by omega)
  apply le_antisymm
  · by_contra hlt
    push Not at hlt
    have hmp := Nat.minFac_prime (by omega : y ≠ 1)
    exact hs.2.2 y.minFac hmp.two_le hlt (Nat.minFac_dvd y)
  · exact Nat.minFac_le_of_dvd hs.1 hs.2.1

private theorem checkGeTwo_sound :
    ∀ (l : List ℕ), checkGeTwo l = true → ∀ v ∈ l, 2 ≤ v
  | [], _, _, hv => by cases hv
  | x :: xs, h, v, hv => by
    simp only [checkGeTwo, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hv with rfl | hmem
    · exact h.1
    · exact checkGeTwo_sound xs h.2 v hmem

private theorem certSeq_getD_ge_two (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ 307) :
    2 ≤ certSeq.getD i 0 := by
  have hlen : certSeq.length = 308 := by
    simp [certSeq, certTail_len]
  have hmem : certSeq.getD i 0 ∈ certSeq := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    exact List.getElem_mem (by omega)
  rcases i with _ | i'
  · omega
  · have : certSeq.getD (i' + 1) 0 ∈ ([2, 3] ++ certTail) := by
      change (([1, 2, 3] ++ certTail).getD (i' + 1) 0) ∈ ([2, 3] ++ certTail)
      change (([2, 3] ++ certTail).getD i' 0) ∈ ([2, 3] ++ certTail)
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [certTail_len]; omega)]
      exact List.getElem_mem (by simp [certTail_len]; omega)
    rcases List.mem_append.mp this with h12 | ht
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h12
      omega
    · exact checkGeTwo_sound certTail checkGeTwo_ok _ ht

private theorem noEarlierDiv_of_forall (p : ℕ) :
    ∀ (l : List ℕ), (∀ v ∈ l, ¬ (p ∣ v)) → noEarlierDiv p l = true
  | [], _ => rfl
  | v :: rest, h => by
    simp only [noEarlierDiv, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨?_, noEarlierDiv_of_forall p rest (fun u hu => h u (List.mem_cons_of_mem _ hu))⟩
    intro hmod
    exact h v (List.mem_cons_self ..) (Nat.dvd_of_mod_eq_zero hmod)

private theorem checkX_sound (row : List ℕ) (y5 mf : ℕ) :
    ∀ k, checkX row y5 mf k = true →
      ∀ x < k, mf ∣ x → x ∈ row ∨ ¬ y5.Coprime x
  | 0, _, _, hx, _ => absurd hx (Nat.not_lt_zero _)
  | k + 1, h, x, hx, hdvd => by
    simp only [checkX, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hlt | rfl
    · exact checkX_sound row y5 mf k h.2 x hlt hdvd
    · rcases h.1 with (h1 | h2) | h3
      · exact False.elim (h1 (Nat.mod_eq_zero_of_dvd hdvd))
      · exact Or.inl h2
      · exact Or.inr h3

private theorem checkPForN_sound (prefixPrev row : List ℕ) (y4 y5 mf : ℕ) :
    ∀ k, checkPForN prefixPrev row y4 y5 mf k = true →
      ∀ p < k, 11 ≤ p → y4 % p = 0 → firstDiv p 2 p = p → noEarlierDiv p prefixPrev = true →
        checkX row y5 mf p = true
  | 0, _, _, hp, _, _, _, _ => absurd hp (Nat.not_lt_zero _)
  | k + 1, h, p, hp, h11, hmod, hfd, hno => by
    simp only [checkPForN, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hlt | rfl
    · exact checkPForN_sound prefixPrev row y4 y5 mf k h.2 p hlt h11 hmod hfd hno
    · have hcond : 11 ≤ p ∧ y4 % p = 0 ∧ firstDiv p 2 p = p ∧ noEarlierDiv p prefixPrev = true :=
        ⟨h11, hmod, hfd, hno⟩
      simpa [hcond] using h.1

private theorem checkAllN_sound :
    ∀ k, checkAllN k = true → ∀ n < k, checkOneN n = true
  | 0, _, _, hn => absurd hn (Nat.not_lt_zero _)
  | k + 1, h, n, hn => by
    simp only [checkAllN, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | rfl
    · exact checkAllN_sound k h.2 n hlt
    · exact h.1

private theorem mem_take_imp_exists_index {α : Type*} (l : List α) (m : ℕ) (hm : m ≤ l.length)
    (v : α) (hv : v ∈ l.take m) :
    ∃ j, j < m ∧ l.getD j v = v := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
  have hjm : j < m := by
    rw [List.length_take, Nat.min_eq_left hm] at hj
    exact hj
  refine ⟨j, hjm, ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), List.getElem_take]
  rfl

private theorem H1_proof : OMA.R_oeis_a251239_R2_H2_R1.H1 := by
  intro n p x hn hp hp11 hfirst hmf2 hxp hdvd
  have hne : {i | 1 ≤ i ∧ p ∣ Y i}.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have h0 : first p = 0 := by simp [first, hemp]
    omega
  have hmem4 : 1 ≤ n + 4 ∧ p ∣ Y (n + 4) := by
    have hsm := Nat.sInf_mem hne
    have hsf : sInf {i | 1 ≤ i ∧ p ∣ Y i} = n + 4 := hfirst
    rw [hsf] at hsm
    exact hsm
  have hno_earlier : ∀ j, 1 ≤ j → j < n + 4 → ¬ (p ∣ Y j) := by
    intro j hj1 hj2 hd
    have hle : first p ≤ j := Nat.sInf_le ⟨hj1, hd⟩
    omega
  have hy2_eq : Y (n + 2) = certSeq.getD (n + 1) 0 := Y_eq_cert (n + 2) (by omega) (by omega)
  have hy4_eq : Y (n + 4) = certSeq.getD (n + 3) 0 := Y_eq_cert (n + 4) (by omega) (by omega)
  have hy5_eq : Y (n + 5) = certSeq.getD (n + 4) 0 := Y_eq_cert (n + 5) (by omega) (by omega)
  have hrow_eq : rowList (n + 2) = certSeq.take (n + 5) := rowList_eq_cert (n + 2) (by omega)
  have hy2_ge2 : 2 ≤ certSeq.getD (n + 1) 0 := certSeq_getD_ge_two (n + 1) (by omega) (by omega)
  have hy4_ge2 : 2 ≤ certSeq.getD (n + 3) 0 := certSeq_getD_ge_two (n + 3) (by omega) (by omega)
  have hy2_odd : certSeq.getD (n + 1) 0 % 2 ≠ 0 := by
    intro hev
    have hd2 : 2 ∣ Y (n + 2) := by
      rw [hy2_eq]
      exact Nat.dvd_of_mod_eq_zero hev
    have hmf_eq : (Y (n + 2)).minFac = 2 := by
      apply le_antisymm
      · exact Nat.minFac_le_of_dvd (le_refl 2) hd2
      · exact (Nat.minFac_prime (by rw [hy2_eq]; omega)).two_le
    exact hmf2 hmf_eq
  have hmf_val : (Y (n + 2)).minFac = firstDiv (certSeq.getD (n + 1) 0) 2 (certSeq.getD (n + 1) 0) := by
    rw [hy2_eq, firstDiv_eq_minFac _ hy2_ge2]
  have hp_dvd_y4 : p ∣ certSeq.getD (n + 3) 0 := by
    rw [← hy4_eq]
    exact hmem4.2
  have hp_le_y4 : p ≤ certSeq.getD (n + 3) 0 := Nat.le_of_dvd (by omega) hp_dvd_y4
  have hfd_p : firstDiv p 2 p = p := by
    rw [firstDiv_eq_minFac p hp.two_le, hp.minFac_eq]
  have hno_bool : noEarlierDiv p (certSeq.take (n + 3)) = true := by
    apply noEarlierDiv_of_forall
    intro v hv
    have hlen : certSeq.length = 308 := by simp [certSeq, certTail_len]
    obtain ⟨j, hj, hjv⟩ := mem_take_imp_exists_index certSeq (n + 3) (by omega) v hv
    have hj_eq : Y (j + 1) = v := by
      rw [Y_eq_cert (j + 1) (by omega) (by omega)]
      simp only [Nat.add_sub_cancel]
      have : certSeq.getD j 0 = certSeq.getD j v := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega)]
        rfl
      rw [this, hjv]
    rw [← hj_eq]
    exact hno_earlier (j + 1) (by omega) (by omega)
  have hone := checkAllN_sound 301 checkAllN_ok n (by omega)
  unfold checkOneN at hone
  have hguard : (certSeq.getD (n + 1) 0 < 2 || certSeq.getD (n + 1) 0 % 2 = 0) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    exact ⟨by omega, hy2_odd⟩
  simp only [hguard, Bool.false_eq_true, ↓reduceIte] at hone
  have hcx := checkPForN_sound (certSeq.take (n + 3)) (certSeq.take (n + 5))
    (certSeq.getD (n + 3) 0) (certSeq.getD (n + 4) 0)
    (firstDiv (certSeq.getD (n + 1) 0) 2 (certSeq.getD (n + 1) 0))
    (certSeq.getD (n + 3) 0 + 1) hone p (by omega) hp11
    (Nat.mod_eq_zero_of_dvd hp_dvd_y4) hfd_p hno_bool
  rw [hrow_eq, hy5_eq]
  rw [hmf_val] at hdvd
  exact checkX_sound (certSeq.take (n + 5)) (certSeq.getD (n + 4) 0)
    (firstDiv (certSeq.getD (n + 1) 0) 2 (certSeq.getD (n + 1) 0)) p hcx x hxp hdvd

end OMA.P_oeis_a251239_R2_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a251239_R2_H2_R1.H1 :=
  OMA.P_oeis_a251239_R2_H2_R1_H1.H1_proof
