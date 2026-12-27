import OMAReductions.R_OeisA2_density_one_R1_H1_R1_H2_R1
/-
Kolakoski prefix estimates from a four-level expansion.
The run-length and counting lemmas through discrepancy_eq_D_sub_one are
adapted from @emirhanbakir, proofs/OeisA2.density_one.R3.H1.lean.
-/
open Finset OeisA2
namespace KolBounds
private lemma wordPrefix_prefix_succ (n : ℕ) :
    wordPrefix n <+: wordPrefix (n + 1) := by
  exact List.prefix_append _ _

private lemma wordPrefix_prefix_of_le {m n : ℕ} (h : m ≤ n) :
    wordPrefix m <+: wordPrefix n := by
  induction h with
  | refl => exact List.prefix_refl _
  | @step k _ ih => exact ih.trans (wordPrefix_prefix_succ k)

private lemma a_succ_eq_getElem {k n : ℕ} (hk : k < (wordPrefix n).length) :
    a (k + 1) = (wordPrefix n)[k] := by
  have hk' : k < (wordPrefix k).length := by
    have := prefix_length k
    omega
  rw [a, List.getD_eq_getElem _ _ hk']
  rcases le_total k n with hkn | hnk
  · exact List.IsPrefix.getElem (wordPrefix_prefix_of_le hkn) hk'
  · exact (List.IsPrefix.getElem (wordPrefix_prefix_of_le hnk) hk).symm

private lemma wordPrefix_succ_eq (n : ℕ) :
    wordPrefix (n + 1) =
      wordPrefix n ++ List.replicate (a (n + 3)) (if n % 2 = 0 then 1 else 2) := by
  change wordPrefix n ++
      List.replicate (if (wordPrefix n).getD (n + 2) 1 = 2 then 2 else 1)
        (if n % 2 = 0 then 1 else 2) = _
  have hlt := cursor_lt_prefix_length n
  have hget : (wordPrefix n).getD (n + 2) 1 = a (n + 3) := by
    rw [List.getD_eq_getElem _ _ hlt, ← a_succ_eq_getElem hlt]
  rw [hget]
  rcases a_one_or_two (show 0 < n + 3 by omega) with h1 | h2
  · simp [h1]
  · simp [h2]

/-- Total length of the first `m` runs of the Kolakoski sequence. -/
private def L (m : ℕ) : ℕ :=
  ∑ r ∈ range m, a (r + 1)

private lemma L_zero : L 0 = 0 := by simp [L]

private lemma L_succ (m : ℕ) : L (m + 1) = L m + a (m + 1) := by
  simp [L, sum_range_succ]

private lemma L_ge (m : ℕ) : m ≤ L m := by
  induction m with
  | zero => simp [L]
  | succ m ih =>
    rw [L_succ]
    rcases a_one_or_two (Nat.succ_pos m) with h | h <;> rw [h] <;> omega

private lemma L_mono : Monotone L := by
  intro m n hmn
  induction hmn with
  | refl => exact le_rfl
  | @step k _ ih =>
    rw [L_succ]
    omega

private lemma wordPrefix_length_eq_L (n : ℕ) :
    (wordPrefix n).length = L (n + 2) := by
  induction n with
  | zero =>
    simp [wordPrefix, L, sum_range_succ, a_1, a_2]
  | succ n ih =>
    rw [wordPrefix_succ_eq, List.length_append, List.length_replicate, ih]
    exact (L_succ (n + 2)).symm

private lemma a_in_run (r t : ℕ) (ht : t < a (r + 1)) :
    a (L r + t + 1) = if r % 2 = 0 then 1 else 2 := by
  cases r with
  | zero =>
    rw [a_1] at ht
    obtain rfl : t = 0 := by omega
    simp [L, a_1]
  | succ r' =>
    cases r' with
    | zero =>
      rw [a_2] at ht
      have hL1 : L 1 = 1 := by simp [L, a_1]
      rw [hL1]
      interval_cases t
      · simp [a_2]
      · simp [a_3]
    | succ n =>
      have ht' : t < a (n + 3) := ht
      have hlen : (wordPrefix n).length = L (n + 2) := wordPrefix_length_eq_L n
      have hlt : L (n + 2) + t < (wordPrefix (n + 1)).length := by
        rw [wordPrefix_succ_eq, List.length_append, List.length_replicate, hlen]
        omega
      rw [a_succ_eq_getElem hlt]
      have hge : (wordPrefix n).length ≤ L (n + 2) + t := by omega
      have hget : (wordPrefix (n + 1))[L (n + 2) + t]'hlt =
          (List.replicate (a (n + 3)) (if n % 2 = 0 then 1 else 2))[t]'(by simp; omega) := by
        simp only [wordPrefix_succ_eq]
        rw [List.getElem_append_right (by omega)]
        congr 1
        omega
      rw [hget, List.getElem_replicate]
      have hmod : (n + 2) % 2 = n % 2 := by omega
      simp [hmod]

/-- Signed discrepancy `#1s - #2s` in `a 1, ..., a N`. -/
private def D (N : ℕ) : ℤ :=
  ∑ n ∈ range N, if a (n + 1) = 1 then (1 : ℤ) else -1

private lemma abs_D_sub_le {N M : ℕ} (hMN : M ≤ N) :
    |D N - D M| ≤ ((N - M : ℕ) : ℤ) := by
  have hEq : M + (N - M) = N := Nat.add_sub_of_le hMN
  rw [← hEq, D, sum_range_add, ← D, add_sub_cancel_left, Nat.add_sub_cancel_left]
  calc |∑ x ∈ range (N - M), if a (M + x + 1) = 1 then (1 : ℤ) else -1|
      ≤ ∑ x ∈ range (N - M), |if a (M + x + 1) = 1 then (1 : ℤ) else -1| := abs_sum_le_sum_abs _ _
    _ = ∑ _x ∈ range (N - M), (1 : ℤ) := by
        refine sum_congr rfl fun x _ => ?_
        split_ifs <;> norm_num
    _ = ((N - M : ℕ) : ℤ) := by simp

private lemma ncard_ones_eq (N : ℕ) :
    (({n : ℕ | a n = 1} ∩ Set.Iio (N + 1)).ncard : ℤ) =
      (((range N).filter (fun n => a (n + 1) = 1)).card : ℤ) := by
  have hset : ({n : ℕ | a n = 1} ∩ Set.Iio (N + 1)) =
      (((range N).filter (fun n => a (n + 1) = 1)).image Nat.succ : Set ℕ) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Iio, coe_image, Set.mem_image,
      mem_coe, mem_filter, mem_range]
    constructor
    · rintro ⟨hx1, hxlt⟩
      cases x with
      | zero => rw [a_0] at hx1; omega
      | succ n => exact ⟨n, ⟨by omega, hx1⟩, rfl⟩
    · rintro ⟨n, ⟨hn, hn1⟩, rfl⟩
      exact ⟨hn1, by omega⟩
  rw [hset, Set.ncard_coe_finset, card_image_of_injective _ Nat.succ_injective]

private lemma discrepancy_eq_D_sub_one (N : ℕ) :
    2 * ((({n : ℕ | a n = 1} ∩ Set.Iio (N + 1)).ncard : ℕ) : ℤ) - ((N + 1 : ℕ) : ℤ) =
      D N - 1 := by
  rw [ncard_ones_eq]
  have hD : D N = 2 * (((range N).filter (fun n => a (n + 1) = 1)).card : ℤ) - (N : ℤ) := by
    induction N with
    | zero => simp [D]
    | succ N ih =>
      rw [D, sum_range_succ, ← D, ih, range_add_one, filter_insert]
      by_cases h1 : a (N + 1) = 1
      · rw [if_pos h1, if_pos h1, card_insert_of_notMem (by simp)]
        push_cast; ring
      · rw [if_neg h1, if_neg h1]
        push_cast; ring
  push_cast
  linarith


-- Expand the first m symbols into runs d times. The d low bits of state
-- store the parities of the successive prefix lengths, shortest first.
private def endPt : ℕ → ℕ → ℕ
  | 0, m => m
  | d + 1, m => endPt d (L m)

private def state : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d + 1, m => 2 * state d (L m) + m % 2

-- The result records the next state, block length, and excess of ones over twos.
private def step : ℕ → ℕ → ℕ → ℕ × ℕ × ℤ
  | 0, _, x => (0, 1, if x = 1 then 1 else -1)
  | d+1, s, x =>
    let p := s % 2
    let u := step d (s / 2) (p+1)
    if x = 1 then (2*u.1 + (1-p), u.2.1, u.2.2)
    else
      let v := step d u.1 (p+1)
      (2*v.1 + (1-p), u.2.1 + v.2.1, u.2.2 + v.2.2)

-- These weights make eleven times the excess minus the length telescope.
-- Toggling the highest parity bit gives the bound with signs reversed.
private def pot (s : ℕ) : ℤ :=
  ([14,8,22,8,22,24,6,16,4,8,0,2,0,0,4,0] : List ℤ)[s]?.getD 0

private def negPot (s : ℕ) : ℤ := pot ((s+8)%16)


private lemma endPt_mono (d : ℕ) : Monotone (endPt d) := by
  induction d with
  | zero => exact fun _ _ h => h
  | succ d ih => exact fun _ _ h => ih (L_mono h)

private lemma endPt_ge (d m : ℕ) : m ≤ endPt d m := by
  induction d generalizing m with
  | zero => exact le_rfl
  | succ d ih => exact (L_ge m).trans (ih (L m))

private lemma jump (d m : ℕ) :
    step d (state d m) (a (m+1)) =
    (state d (m+1), endPt d (m+1) - endPt d m,
      D (endPt d (m+1)) - D (endPt d m)) := by
  induction d generalizing m with
  | zero => simp [state, endPt, step, D, sum_range_succ]
  | succ d ih =>
    have hp : (2 * state d (L m) + m % 2) % 2 = m % 2 := by omega
    have hs : (2 * state d (L m) + m % 2) / 2 = state d (L m) := by omega
    have hf : 1 - m % 2 = (m + 1) % 2 := by omega
    have run (t : ℕ) (ht : t < a (m + 1)) :
        step d (state d (L m + t)) (m % 2 + 1) =
          (state d (L m + t + 1), endPt d (L m + t + 1) - endPt d (L m + t),
            D (endPt d (L m + t + 1)) - D (endPt d (L m + t))) := by
      have hx : a (L m + t + 1) = m % 2 + 1 := by
        rw [a_in_run m t ht]
        split <;> omega
      rw [← hx]
      exact ih (L m + t)
    have ha : a (m + 1) = 1 ∨ a (m + 1) = 2 := a_one_or_two (Nat.succ_pos m)
    have h0 := run 0 (by rcases ha with h | h <;> rw [h] <;> decide)
    simp only [Nat.add_zero] at h0
    simp only [step, state, endPt, hp, hs, hf, L_succ, h0]
    rcases ha with h | h
    · simp [h]
    · have h1 := run 1 (by rw [h]; decide)
      have hl : endPt d (L m) ≤ endPt d (L m + 1) := endPt_mono d (Nat.le_succ _)
      have hr : endPt d (L m + 1) ≤ endPt d (L m + 2) := endPt_mono d (Nat.le_succ _)
      simp [h, h1]
      have telescope (x y z : ℕ) (hxy : x ≤ y) (hyz : y ≤ z) :
          y - x + (z - y) = z - x := by omega
      exact telescope _ _ _ hl hr


private def blockOK (s : ℕ) (t : ℕ × ℕ × ℤ) : Prop :=
  0 ≤ pot s ∧ 0 ≤ negPot s ∧ t.2.1 ≤ 9 ∧
  11 * t.2.2 - (t.2.1 : ℤ) + pot t.1 ≤ pot s ∧
  -11 * t.2.2 - (t.2.1 : ℤ) + negPot t.1 ≤ negPot s

private lemma prefix_step (m : ℕ) :
    blockOK (state 4 m) (state 4 (m+1), endPt 4 (m+1) - endPt 4 m,
      D (endPt 4 (m+1)) - D (endPt 4 m)) := by
  have table : ∀ i : Fin 16, blockOK i.val (step 4 i.val 1) ∧
      blockOK i.val (step 4 i.val 2) := by
    unfold blockOK
    decide +kernel
  have hs : state 4 m < 16 := by
    simp only [state]
    omega
  have h := table ⟨state 4 m, hs⟩
  rw [← jump]
  rcases a_one_or_two (Nat.succ_pos m) with hx | hx
  · rw [hx]
    exact h.1
  · rw [hx]
    exact h.2

private lemma endPt_gap (m : ℕ) : endPt 4 (m+1) ≤ endPt 4 m + 9 := by
  have h : endPt 4 (m+1) - endPt 4 m ≤ 9 := (prefix_step m).2.2.1
  omega

private lemma prefix_bound (m : ℕ) :
    11 * |D (endPt 4 m)| ≤ (endPt 4 m : ℤ) + 14 := by
  have inv : ∀ n : ℕ,
      11 * D (endPt 4 n) + pot (state 4 n) ≤ (endPt 4 n : ℤ) + 14 ∧
      -11 * D (endPt 4 n) + negPot (state 4 n) ≤ (endPt 4 n : ℤ) + 14 := by
    intro n
    induction n with
    | zero =>
      simp only [endPt, state, L_zero, D, range_zero, sum_empty]
      decide +kernel
    | succ n ih =>
      have h := prefix_step n
      dsimp only [blockOK] at h
      have hle : endPt 4 n ≤ endPt 4 (n+1) := endPt_mono 4 (Nat.le_succ n)
      omega
  have hi := inv m
  have hp := (prefix_step m).1
  have hn := (prefix_step m).2.1
  rcases le_total 0 (D (endPt 4 m)) with h | h
  · rw [abs_of_nonneg h]
    omega
  · rw [abs_of_nonpos h]
    omega


private lemma frequency (b : ℕ) (hb : 1120 ≤ b) :
    9 * b ≤ 20 * ((range b).filter (fun n => a n = 1)).card ∧
    20 * ((range b).filter (fun n => a n = 1)).card ≤ 11 * b := by
  cases b with
  | zero => omega
  | succ N =>
    have hex : ∃ m : ℕ, N < endPt 4 (m+1) := ⟨N, endPt_ge 4 (N+1)⟩
    let m := Nat.find hex
    have hu : N < endPt 4 (m+1) := Nat.find_spec hex
    have hl : endPt 4 m ≤ N := by
      cases h : m with
      | zero => simp [endPt, L_zero]
      | succ t =>
        have hmin := Nat.find_min hex (show t < m by omega)
        omega
    have hg := endPt_gap m
    have he := prefix_bound m
    have hd := abs_D_sub_le hl
    have hc := discrepancy_eq_D_sub_one N
    have hs : {n : ℕ | a n = 1} ∩ Set.Iio (N+1) =
        ((range (N+1)).filter (fun n => a n = 1) : Set ℕ) := by
      ext x
      simp [and_comm]
    rw [hs, Set.ncard_coe_finset] at hc
    have hpd := le_abs_self (D (endPt 4 m))
    have hnd := neg_le_abs (D (endPt 4 m))
    have hpa := le_abs_self (D N - D (endPt 4 m))
    have hna := neg_le_abs (D N - D (endPt 4 m))
    omega

end KolBounds

theorem OMA.solution : OMA.R_OeisA2_density_one_R1_H1_R1_H2_R1.H1 := by
  intro k _ hk
  refine ⟨1120, ?_⟩
  intro b hb
  have h := Nat.mul_le_mul_left k (KolBounds.frequency b hb).2
  have hkb := Nat.mul_le_mul_right b hk
  nlinarith only [h, hkb]
