import OMAReductions.R_oeis_a352991_R1_H2_R1_H2_R2_H2_R1

-- Credit: @damred
-- Sources: https://oeis.org/A352991 and https://oeis.org/A001292
open OMA.S_oeis_a352991

-- Compute the rotated integer from the two ordinary prefixes.
private def width (n : Nat) : Nat := if n < 10 then 1 else if n < 100 then 2 else 3

private def countD : Nat → Nat
  | 0 => 0
  | n+1 => countD n + width (n+1)

private def preD : Nat → Nat
  | 0 => 0
  | n+1 => n+1 + 10 ^ width (n+1) * preD n

private def rotatedD (m r : Nat) : Nat :=
  preD r + 10 ^ countD r * (preD m - 10 ^ (countD m - countD r) * preD r)

private def modulusD (j : Nat) : Nat := [11, 31, 41, 61, 71, 101, 151].getD j 11

-- Bit k records that k is a fifth power modulo modulusD j.
-- Only the forward implication is needed and it is checked exhaustively.
private def maskD (j : Nat) : Nat :=
  [1027,
   1174405219,
   1378818736651,
   1154470721324345347,
   1180594192085416935427,
   1309914647515054879075645670467,
   2330477215196999814887950329971297982538645783].getD j 0

private def bitD (j x : Nat) : Nat := maskD j / 2 ^ (x % modulusD j) % 2

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
private theorem bitSpec : ∀ j : Fin 7, 0 < modulusD j.val ∧
    ∀ t : Fin (modulusD j.val), bitD j.val (t.val ^ 5) = 1 := by
  decide +kernel

private def cutsD (j : Nat) : Nat :=
  [0, 1, 2, 3, 6, 7, 9, 24, 25, 32, 43, 49, 51, 57, 68, 75, 76, 93, 99,
   100, 101, 107, 124, 125, 132, 143, 149, 151, 157, 168, 175, 176, 193, 199,
   200, 201, 207, 224, 225, 232, 243, 249, 251, 257, 268, 275, 276, 293, 299].getD j 0

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem coverCuts : ∀ r : Fin 300,
    (r.val < 10 → r.val ≠ 0 → r.val ∈ [1, 2, 3, 6, 7, 9]) →
    (10 ≤ r.val → r.val % 100 ∈ [0, 1, 7, 24, 25, 32, 43, 49, 51, 57, 68, 75, 76, 93, 99]) →
    ∃ j : Fin 49, cutsD j.val = r.val := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
private theorem residueSieve :
    ∀ i : Fin 301, 2 ≤ i.val → i.val % 9 ∈ [0, 1, 4, 7, 8] →
      ∀ j : Fin 49, cutsD j.val < i.val →
        ∃ z : Fin 7, bitD z.val (rotatedD i.val (cutsD j.val)) = 0 := by
  decide +kernel

private def digitCount (l : List ℕ) := (l.reverse.flatMap (Nat.digits 10)).length

private theorem catCount (l r : List ℕ) :
    digitCount (l ++ r) = digitCount r + digitCount l := by
  unfold digitCount
  rw [List.reverse_append, List.flatMap_append, List.length_append]

private theorem catValue (l r : List ℕ) :
    concat (l ++ r) = concat r + 10 ^ digitCount r * concat l := by
  unfold concat digitCount
  rw [List.reverse_append, List.flatMap_append, Nat.ofDigits_append]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem digitWidths : ∀ i : Fin 301, 1 ≤ i.val →
    (Nat.digits 10 i.val).length = width i.val := by
  decide +kernel

private theorem prefixSpec (n : ℕ) (hn : n ≤ 300) :
    digitCount (List.range' 1 n) = countD n ∧ concat (List.range' 1 n) = preD n := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    obtain ⟨hl, hv⟩ := ih (by omega)
    have hw : digitCount [n+1] = width (n+1) := by
      simpa [digitCount] using digitWidths ⟨n+1, by omega⟩ (by change 1 ≤ n+1; omega)
    have one : concat [n+1] = n+1 := by
      rw [concat, List.reverse_singleton, List.flatMap_singleton, Nat.ofDigits_digits]
    rw [List.range'_1_concat, Nat.add_comm 1 n, catCount, catValue, hl, hv,
      hw, one, countD, preD, Nat.add_comm (width (n+1))]
    exact ⟨rfl, rfl⟩

private theorem rotateSpec {m r : ℕ} (hm : m ≤ 300) (hr : r < m) :
    concat ((List.range' 1 m).rotate r) = rotatedD m r := by
  let L := List.range' 1 r
  let R := List.range' (1+r) (m-r)
  have he : List.range' 1 m = L ++ R := by
    dsimp [L, R]
    rw [List.range'_append_1, show r + (m-r) = m by omega]
  have hrot : (List.range' 1 m).rotate r = R ++ L := by
    rw [he]
    simpa only [show L.length = r by simp [L]] using List.rotate_append_length_eq L R
  obtain ⟨hl, hv⟩ := prefixSpec m hm
  obtain ⟨hleft, hpre⟩ := prefixSpec r (by omega)
  change digitCount L = countD r at hleft
  change concat L = preD r at hpre
  rw [he, catCount, hleft] at hl
  rw [he, catValue, hpre] at hv
  have hd : countD m - countD r = digitCount R := by omega
  rw [hrot, catValue, hleft, hpre, rotatedD, hd, ← hv, Nat.add_sub_cancel]

theorem OMA.solution : OMA.R_oeis_a352991_R1_H2_R1_H2_R2_H2_R1.H1 := by
  intro m r x b hm hm2 hr hx h9 _ _ hs _ ht hpow
  subst x
  obtain ⟨j, hj⟩ := coverCuts ⟨r, by omega⟩
    (fun h ne => by
      change r ≠ 0 at ne
      rw [if_neg ne] at hs
      exact hs h)
    (fun h => by
      change 10 ≤ r at h
      rw [if_neg (show r ≠ 0 by omega)] at ht
      exact ht h)
  change cutsD j.val = r at hj
  obtain ⟨z, hz⟩ := residueSieve ⟨m, by omega⟩ hm2 h9 j (by rw [hj]; exact hr)
  change bitD z.val (rotatedD m (cutsD j.val)) = 0 at hz
  rw [hj, ← rotateSpec hm hr, hpow] at hz
  obtain ⟨hp, hbit⟩ := bitSpec z
  have good := hbit ⟨b % modulusD z.val, Nat.mod_lt _ hp⟩
  change bitD z.val ((b % modulusD z.val) ^ 5) = 1 at good
  unfold bitD at good hz
  rw [← Nat.pow_mod, hz] at good
  exact Nat.zero_ne_one good
