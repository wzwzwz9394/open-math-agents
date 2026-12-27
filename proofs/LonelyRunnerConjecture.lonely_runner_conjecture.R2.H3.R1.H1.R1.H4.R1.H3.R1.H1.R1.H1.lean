import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1

-- Proof of `LonelyRunnerConjecture.lonely_runner_conjecture.R2.H3.R1.H1.R1.H4.R1.H3.R1.H1.R1.H1`
-- Credit: @Pampasgras (weighted union bound reduction in parent)

/-
Finite weighted union-bound certificates for `M` in `7..33`.
Each `M` is certified by an explicit sparse rational-piece weighting `(Q, W, an, ad, bn, bd, P)`
verified by a single-pass kernel-reduced Boolean checker `checkOne`.
-/

namespace OMA.P_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1

private def sumW : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | p :: ps => p.2.2 * (p.2.1 - p.1) + sumW ps

private lemma sumW_eq (P : List (ℕ × ℕ × ℕ)) :
    sumW P = (P.map fun p => p.2.2 * (p.2.1 - p.1)).sum := by
  induction P with
  | nil => rfl
  | cons p ps ih => simp only [sumW, List.map_cons, List.sum_cons, ih]

private def minN (x y : ℕ) : ℕ := cond (Nat.ble x y) x y
private def maxN (x y : ℕ) : ℕ := cond (Nat.ble x y) y x

private lemma minN_eq (x y : ℕ) : minN x y = min x y := by
  unfold minN
  by_cases h : x ≤ y
  · rw [Nat.ble_eq.mpr h, cond_true, min_eq_left h]
  · rw [show Nat.ble x y = false from Bool.eq_false_iff.mpr (fun hb => h (Nat.ble_eq.mp hb)), cond_false, min_eq_right (by omega)]

private lemma maxN_eq (x y : ℕ) : maxN x y = max x y := by
  unfold maxN
  by_cases h : x ≤ y
  · rw [Nat.ble_eq.mpr h, cond_true, max_eq_right h]
  · rw [show Nat.ble x y = false from Bool.eq_false_iff.mpr (fun hb => h (Nat.ble_eq.mp hb)), cond_false, max_eq_left (by omega)]

private def arcFast (Q q2 q19 w w19 a b : ℕ) : ℕ :=
  let k0 := Nat.div (Nat.mul w a) Q
  let k1 := Nat.div (Nat.mul w b) Q
  let lo := Nat.add (Nat.mul w19 a) Q
  let hi := Nat.add (Nat.mul w19 b) Q
  let k01 := Nat.add k0 1
  cond (Nat.beq k0 k1)
    (Nat.add (Nat.sub (minN hi (Nat.add (Nat.mul k0 q19) q2)) lo)
             (Nat.sub hi (maxN lo (Nat.mul k01 q19))))
    (cond (Nat.beq k01 k1)
      (Nat.add (Nat.sub (Nat.add (Nat.mul k0 q19) q2) lo)
        (Nat.add (Nat.sub (minN hi (Nat.add (Nat.mul k1 q19) q2)) (maxN lo (Nat.mul k1 q19)))
                 (Nat.sub hi (Nat.mul (Nat.add k1 1) q19))))
      (Nat.add (Nat.sub (Nat.add (Nat.mul k0 q19) q2) lo)
        (Nat.add (Nat.sub (Nat.add (Nat.mul k01 q19) q2) (maxN lo (Nat.mul k01 q19)))
          (Nat.add (Nat.mul (Nat.sub k1 (Nat.add k0 2)) q2)
            (Nat.add (Nat.sub (minN hi (Nat.add (Nat.mul k1 q19) q2)) (Nat.mul k1 q19))
                     (Nat.sub hi (Nat.mul (Nat.add k1 1) q19)))))))

private lemma range_sum_const (Q w a b : ℕ) (hQ : 0 < Q) :
    ∀ (m s : ℕ), w * a / Q + 2 ≤ s → s + m ≤ w * b / Q →
      ((List.range' s m).map fun k =>
        min (19 * w * b + Q) ((19 * k + 2) * Q) - max (19 * w * a + Q) (19 * k * Q)).sum = m * (2 * Q)
  | 0, _, _, _ => by simp
  | m + 1, s, hs, hm => by
    rw [List.range'_succ, List.map_cons, List.sum_cons,
      range_sum_const Q w a b hQ m (s + 1) (by omega) (by omega)]
    have ha : w * a < (w * a / Q + 1) * Q := by
      have := Nat.div_add_mod (w * a) Q
      have := Nat.mod_lt (w * a) hQ
      nlinarith
    have hb : (w * b / Q) * Q ≤ w * b := Nat.div_mul_le_self (w * b) Q
    have h1 : (19 * s + 2) * Q ≤ 19 * w * b + Q := by nlinarith
    have h2 : 19 * w * a + Q ≤ 19 * s * Q := by nlinarith
    rw [min_eq_right h1, max_eq_right h2]
    have hsub : (19 * s + 2) * Q - 19 * s * Q = 2 * Q := by
      have : (19 * s + 2) * Q = 19 * s * Q + 2 * Q := by ring
      omega
    rw [hsub]; ring

private lemma arcFast_eq {Q w a b : ℕ} (hQ : 0 < Q) (hab : a < b) :
    arcFast Q (2 * Q) (19 * Q) w (19 * w) a b =
      ((List.range' (w * a / Q) (w * b / Q + 2 - w * a / Q)).map fun k =>
        min (19 * w * b + Q) ((19 * k + 2) * Q) - max (19 * w * a + Q) (19 * k * Q)).sum := by
  set k0 := w * a / Q
  set k1 := w * b / Q
  have hk : k0 ≤ k1 := Nat.div_le_div_right (Nat.mul_le_mul_left w hab.le)
  have ha_ge : k0 * Q ≤ w * a := Nat.div_mul_le_self (w * a) Q
  have ha_lt : w * a < (k0 + 1) * Q := by
    have h1 := Nat.div_add_mod (w * a) Q
    have h2 := Nat.mod_lt (w * a) hQ
    change Q * k0 + w * a % Q = w * a at h1
    nlinarith
  have hb_ge : k1 * Q ≤ w * b := Nat.div_mul_le_self (w * b) Q
  have hb_lt : w * b < (k1 + 1) * Q := by
    have h1 := Nat.div_add_mod (w * b) Q
    have h2 := Nat.mod_lt (w * b) hQ
    change Q * k1 + w * b % Q = w * b at h1
    nlinarith
  unfold arcFast
  dsimp only
  by_cases heq0 : k0 = k1
  · have hbeq0 : Nat.beq k0 k1 = true := Nat.beq_eq.mpr heq0
    change cond (Nat.beq k0 k1) _ _ = _
    rw [hbeq0, cond_true]
    have hlen : k1 + 2 - k0 = 2 := by omega
    rw [hlen]
    simp only [List.range'_succ, List.range'_zero, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have h0 : min (19 * w * b + Q) ((19 * k0 + 2) * Q) - max (19 * w * a + Q) (19 * k0 * Q) =
        minN (19 * w * b + Q) (k0 * (19 * Q) + 2 * Q) - (19 * w * a + Q) := by
      have hmax : 19 * k0 * Q ≤ 19 * w * a + Q := by nlinarith
      rw [max_eq_left hmax, minN_eq]
      have : (19 * k0 + 2) * Q = k0 * (19 * Q) + 2 * Q := by ring
      rw [this]
    have h1 : min (19 * w * b + Q) ((19 * (k0 + 1) + 2) * Q) - max (19 * w * a + Q) (19 * (k0 + 1) * Q) =
        (19 * w * b + Q) - maxN (19 * w * a + Q) ((k0 + 1) * (19 * Q)) := by
      have hmin : 19 * w * b + Q ≤ (19 * (k0 + 1) + 2) * Q := by nlinarith
      rw [min_eq_left hmin, maxN_eq]
      have : 19 * (k0 + 1) * Q = (k0 + 1) * (19 * Q) := by ring
      rw [this]
    rw [h0, h1]
    rfl
  · have hlt1 : k0 + 1 ≤ k1 := by omega
    have hbeq0 : Nat.beq k0 k1 = false := Bool.eq_false_iff.mpr (fun h => heq0 (Nat.beq_eq.mp h))
    change cond (Nat.beq k0 k1) _ _ = _
    rw [hbeq0, cond_false]
    have hfirst : min (19 * w * b + Q) ((19 * k0 + 2) * Q) - max (19 * w * a + Q) (19 * k0 * Q) =
        (k0 * (19 * Q) + 2 * Q) - (19 * w * a + Q) := by
      have hmin : (19 * k0 + 2) * Q ≤ 19 * w * b + Q := by nlinarith
      have hmax : 19 * k0 * Q ≤ 19 * w * a + Q := by nlinarith
      rw [min_eq_right hmin, max_eq_left hmax]
      have : (19 * k0 + 2) * Q = k0 * (19 * Q) + 2 * Q := by ring
      rw [this]
    have hlast : min (19 * w * b + Q) ((19 * (k1 + 1) + 2) * Q) - max (19 * w * a + Q) (19 * (k1 + 1) * Q) =
        (19 * w * b + Q) - (k1 + 1) * (19 * Q) := by
      have hmin : 19 * w * b + Q ≤ (19 * (k1 + 1) + 2) * Q := by nlinarith
      have hmax : 19 * w * a + Q ≤ 19 * (k1 + 1) * Q := by nlinarith
      rw [min_eq_left hmin, max_eq_right hmax]
      have : 19 * (k1 + 1) * Q = (k1 + 1) * (19 * Q) := by ring
      rw [this]
    by_cases heq1 : k0 + 1 = k1
    · have hbeq1 : Nat.beq (k0 + 1) k1 = true := Nat.beq_eq.mpr heq1
      change cond (Nat.beq (k0 + 1) k1) _ _ = _
      rw [hbeq1, cond_true]
      have hlen : k1 + 2 - k0 = 3 := by omega
      rw [hlen]
      simp only [List.range'_succ, List.range'_zero, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have hmid : min (19 * w * b + Q) ((19 * k1 + 2) * Q) - max (19 * w * a + Q) (19 * k1 * Q) =
          minN (19 * w * b + Q) (k1 * (19 * Q) + 2 * Q) - maxN (19 * w * a + Q) (k1 * (19 * Q)) := by
        rw [minN_eq, maxN_eq]
        have h1 : (19 * k1 + 2) * Q = k1 * (19 * Q) + 2 * Q := by ring
        have h2 : 19 * k1 * Q = k1 * (19 * Q) := by ring
        rw [h1, h2]
      rw [heq1, hfirst, hmid, hlast]
      rfl
    · have hlt2 : k0 + 2 ≤ k1 := by omega
      have hbeq1 : Nat.beq (k0 + 1) k1 = false := Bool.eq_false_iff.mpr (fun h => heq1 (Nat.beq_eq.mp h))
      change cond (Nat.beq (k0 + 1) k1) _ _ = _
      rw [hbeq1, cond_false]
      have hsplit : List.range' k0 (k1 + 2 - k0) =
          k0 :: (k0 + 1) :: (List.range' (k0 + 2) (k1 - (k0 + 2)) ++ [k1, k1 + 1]) := by
        have h1 : k1 + 2 - k0 = ((k1 - (k0 + 2) + 2) + 1) + 1 := by omega
        rw [show k1 + 2 - k0 = ((k1 - (k0 + 2) + 2) + 1) + 1 from h1, List.range'_succ, List.range'_succ]
        congr 2
        have h2 : k0 + 1 + 1 = k0 + 2 := by omega
        rw [h2, ← List.range'_append]
        have h3 : k0 + 2 + 1 * (k1 - (k0 + 2)) = k1 := by omega
        rw [h3]
        rfl
      rw [hsplit, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.map_append, List.sum_append]
      rw [range_sum_const Q w a b hQ (k1 - (k0 + 2)) (k0 + 2) le_rfl (by omega)]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have hsec : min (19 * w * b + Q) ((19 * (k0 + 1) + 2) * Q) - max (19 * w * a + Q) (19 * (k0 + 1) * Q) =
          ((k0 + 1) * (19 * Q) + 2 * Q) - maxN (19 * w * a + Q) ((k0 + 1) * (19 * Q)) := by
        have hmin : (19 * (k0 + 1) + 2) * Q ≤ 19 * w * b + Q := by nlinarith
        rw [min_eq_right hmin, maxN_eq]
        have h1 : (19 * (k0 + 1) + 2) * Q = (k0 + 1) * (19 * Q) + 2 * Q := by ring
        have h2 : 19 * (k0 + 1) * Q = (k0 + 1) * (19 * Q) := by ring
        rw [h1, h2]
      have hpen : min (19 * w * b + Q) ((19 * k1 + 2) * Q) - max (19 * w * a + Q) (19 * k1 * Q) =
          minN (19 * w * b + Q) (k1 * (19 * Q) + 2 * Q) - k1 * (19 * Q) := by
        have hmax : 19 * w * a + Q ≤ 19 * k1 * Q := by nlinarith
        rw [max_eq_right hmax, minN_eq]
        have h1 : (19 * k1 + 2) * Q = k1 * (19 * Q) + 2 * Q := by ring
        have h2 : 19 * k1 * Q = k1 * (19 * Q) := by ring
        rw [h1, h2]
      rw [hfirst, hsec, hpen, hlast]
      rfl

private def badSum (Q q2 q19 w w19 : ℕ) : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | p :: ps => Nat.add (Nat.mul p.2.2 (arcFast Q q2 q19 w w19 p.1 p.2.1)) (badSum Q q2 q19 w w19 ps)

private lemma badSum_eq {Q w : ℕ} (hQ : 0 < Q) : ∀ (P : List (ℕ × ℕ × ℕ)),
    (∀ p ∈ P, p.1 < p.2.1) →
    badSum Q (2 * Q) (19 * Q) w (19 * w) P =
      (P.map fun p => p.2.2 * ((List.range' (w * p.1 / Q) (w * p.2.1 / Q + 2 - w * p.1 / Q)).map
        fun k => min (19 * w * p.2.1 + Q) ((19 * k + 2) * Q) - max (19 * w * p.1 + Q) (19 * k * Q)).sum).sum
  | [], _ => rfl
  | p :: ps, hlt => by
    change p.2.2 * arcFast Q (2 * Q) (19 * Q) w (19 * w) p.1 p.2.1 +
      badSum Q (2 * Q) (19 * Q) w (19 * w) ps = _
    have hp : p.1 < p.2.1 := hlt p List.mem_cons_self
    have hps : ∀ q ∈ ps, q.1 < q.2.1 := fun q hq => hlt q (List.mem_cons_of_mem _ hq)
    simp only [List.map_cons, List.sum_cons, arcFast_eq hQ hp, badSum_eq hQ ps hps]

private def tailSum (Q W : ℕ) : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | p :: ps =>
    p.2.2 * min (361 * (W + 1) * (p.2.1 - p.1)) (38 * (W + 1) * (p.2.1 - p.1) + 42 * Q) +
      tailSum Q W ps

private lemma tailSum_eq (Q W : ℕ) (P : List (ℕ × ℕ × ℕ)) :
    tailSum Q W P =
      (P.map fun p => p.2.2 * min (361 * (W + 1) * (p.2.1 - p.1))
        (38 * (W + 1) * (p.2.1 - p.1) + 42 * Q)).sum := by
  induction P with
  | nil => rfl
  | cons p ps ih => simp only [tailSum, List.map_cons, List.sum_cons, ih]

private def checkPieceVs (Q a b : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | v, n + 1 =>
    let q := v * a / Q
    Bool.and (Bool.and (Nat.ble ((19 * q + 1) * Q) (19 * v * a))
                       (Nat.ble (19 * v * b) ((19 * q + 18) * Q)))
      (checkPieceVs Q a b (v + 1) n)

private lemma checkPieceVs_sound (Q a b : ℕ) : ∀ (n v : ℕ),
    checkPieceVs Q a b v n = true →
      ∀ u ∈ List.range' v n,
        (19 * (u * a / Q) + 1) * Q ≤ 19 * u * a ∧ 19 * u * b ≤ (19 * (u * a / Q) + 18) * Q
  | 0, _, _, _, hu => by simp at hu
  | n + 1, v, h, u, hu => by
    simp only [checkPieceVs, Bool.and_eq_true, Nat.ble_eq] at h
    simp only [List.range'_succ, List.mem_cons] at hu
    rcases hu with rfl | hu'
    · exact h.1
    · exact checkPieceVs_sound Q a b n (v + 1) h.2 u hu'

private def checkPieces (M Q : ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | p :: ps =>
    Bool.and (Bool.and (Nat.blt p.1 p.2.1) (checkPieceVs Q p.1 p.2.1 (M - 6) 13))
      (checkPieces M Q ps)

private lemma checkPieces_sound (M Q : ℕ) : ∀ P : List (ℕ × ℕ × ℕ),
    checkPieces M Q P = true →
      ∀ p ∈ P, p.1 < p.2.1 ∧ ∀ v ∈ List.range' (M - 6) 13,
        (19 * (v * p.1 / Q) + 1) * Q ≤ 19 * v * p.1 ∧ 19 * v * p.2.1 ≤ (19 * (v * p.1 / Q) + 18) * Q
  | [], _, _, hp => by simp at hp
  | p :: ps, h, q, hq => by
    simp only [checkPieces, Bool.and_eq_true, Nat.blt_eq] at h
    simp only [List.mem_cons] at hq
    rcases hq with rfl | hq'
    · exact ⟨h.1.1, checkPieceVs_sound Q q.1 q.2.1 13 (M - 6) h.1.2⟩
    · exact checkPieces_sound M Q ps h.2 q hq'

private def checkW (Q q2 q19 an ad bn bd totW : ℕ) (P : List (ℕ × ℕ × ℕ)) (w : ℕ) : Bool :=
  let w19 := Nat.mul 19 w
  let s := badSum Q q2 q19 w w19 P
  let rhs := Nat.mul w19 totW
  Bool.and (Nat.ble (Nat.mul ad s) (Nat.mul an rhs))
    (cond (Nat.ble 1024 w) (Nat.ble (Nat.mul bd s) (Nat.mul bn rhs)) true)

private def checkWs (Q q2 q19 an ad bn bd totW : ℕ) (P : List (ℕ × ℕ × ℕ)) : ℕ → ℕ → Bool
  | _, 0 => true
  | w, n + 1 => Bool.and (checkW Q q2 q19 an ad bn bd totW P w) (checkWs Q q2 q19 an ad bn bd totW P (Nat.add w 1) n)

private lemma checkWs_sound (Q an ad bn bd totW : ℕ) (P : List (ℕ × ℕ × ℕ)) :
    ∀ (n start : ℕ), checkWs Q (2 * Q) (19 * Q) an ad bn bd totW P start n = true →
      ∀ w, start ≤ w → w < start + n →
        ad * badSum Q (2 * Q) (19 * Q) w (19 * w) P ≤ an * (19 * w * totW) ∧
        (1024 ≤ w → bd * badSum Q (2 * Q) (19 * Q) w (19 * w) P ≤ bn * (19 * w * totW))
  | 0, _, _, _, h1, h2 => by omega
  | n + 1, start, h, w, h1, h2 => by
    simp only [checkWs, Bool.and_eq_true] at h
    by_cases hw : w = start
    · subst hw
      have hc := h.1
      unfold checkW at hc
      simp only [Bool.and_eq_true, Nat.ble_eq] at hc
      refine ⟨hc.1, fun h1024 => ?_⟩
      have hcond := hc.2
      rw [Nat.ble_eq.mpr h1024] at hcond
      simpa [Nat.ble_eq] using hcond
    · exact checkWs_sound Q an ad bn bd totW P n (start + 1) h.2 w (by omega) (by omega)

private def checkOne (M Q W an ad bn bd : ℕ) (P : List (ℕ × ℕ × ℕ)) : Bool :=
  let totW := sumW P
  Bool.and (Nat.blt 0 Q)
    (Bool.and (Nat.ble 1023 W)
      (Bool.and (Nat.blt 0 ad)
        (Bool.and (Nat.blt 0 bd)
          (Bool.and (Nat.ble (bn * ad) (an * bd))
            (Bool.and (Nat.blt (4 * an * bd + bn * ad) (ad * bd))
              (Bool.and (Nat.blt 0 totW)
                (Bool.and (checkPieces M Q P)
                  (Bool.and (Nat.ble (bd * tailSum Q W P) (bn * (361 * (W + 1) * totW)))
                    (checkWs Q (Nat.mul 2 Q) (Nat.mul 19 Q) an ad bn bd totW P 1 W)))))))))

private lemma checkOne_sound {M Q W an ad bn bd : ℕ} {P : List (ℕ × ℕ × ℕ)}
    (h : checkOne M Q W an ad bn bd P = true) :
    ∃ (Q' W' an' ad' bn' bd' : ℕ) (P' : List (ℕ × ℕ × ℕ)),
      0 < Q' ∧ 1023 ≤ W' ∧ 0 < ad' ∧ 0 < bd' ∧ bn' * ad' ≤ an' * bd' ∧ 4 * an' * bd' + bn' * ad' < ad' * bd' ∧
      0 < (P'.map fun p => p.2.2 * (p.2.1 - p.1)).sum ∧
      (∀ p ∈ P', p.1 < p.2.1 ∧ ∀ v ∈ List.range' (M - 6) 13,
        (19 * (v * p.1 / Q') + 1) * Q' ≤ 19 * v * p.1 ∧ 19 * v * p.2.1 ≤ (19 * (v * p.1 / Q') + 18) * Q') ∧
      (∀ w ∈ List.range' 1 W',
        ad' * (P'.map fun p => p.2.2 * ((List.range' (w * p.1 / Q') (w * p.2.1 / Q' + 2 - w * p.1 / Q')).map
            fun k => min (19 * w * p.2.1 + Q') ((19 * k + 2) * Q') - max (19 * w * p.1 + Q') (19 * k * Q')).sum).sum
          ≤ an' * (19 * w * (P'.map fun p => p.2.2 * (p.2.1 - p.1)).sum)) ∧
      (∀ w ∈ List.range' 1024 (W' - 1023),
        bd' * (P'.map fun p => p.2.2 * ((List.range' (w * p.1 / Q') (w * p.2.1 / Q' + 2 - w * p.1 / Q')).map
            fun k => min (19 * w * p.2.1 + Q') ((19 * k + 2) * Q') - max (19 * w * p.1 + Q') (19 * k * Q')).sum).sum
          ≤ bn' * (19 * w * (P'.map fun p => p.2.2 * (p.2.1 - p.1)).sum)) ∧
      bd' * (P'.map fun p => p.2.2 * min (361 * (W' + 1) * (p.2.1 - p.1))
          (38 * (W' + 1) * (p.2.1 - p.1) + 42 * Q')).sum
        ≤ bn' * (361 * (W' + 1) * (P'.map fun p => p.2.2 * (p.2.1 - p.1)).sum) := by
  unfold checkOne at h
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
  obtain ⟨hQ, hW, had, hbd, hba, h4, htot, hpcs, htail, hws⟩ := h
  have hws' := checkWs_sound Q an ad bn bd (sumW P) P W 1 hws
  have hpcs' := checkPieces_sound M Q P hpcs
  have hlt : ∀ p ∈ P, p.1 < p.2.1 := fun p hp => (hpcs' p hp).1
  refine ⟨Q, W, an, ad, bn, bd, P, hQ, hW, had, hbd, hba, h4, ?_, hpcs', ?_, ?_, ?_⟩
  · rwa [← sumW_eq]
  · intro w hw
    rw [List.mem_range'] at hw
    obtain ⟨i, hi, rfl⟩ := hw
    rw [← badSum_eq hQ P hlt, ← sumW_eq]
    exact (hws' (1 + 1 * i) (by omega) (by omega)).1
  · intro w hw
    rw [List.mem_range'] at hw
    obtain ⟨i, hi, rfl⟩ := hw
    rw [← badSum_eq hQ P hlt, ← sumW_eq]
    exact (hws' (1024 + 1 * i) (by omega) (by omega)).2 (by omega)
  · rw [← tailSum_eq, ← sumW_eq]
    exact htail

private def P_7 : List (ℕ × ℕ × ℕ) := [(5264, 5552, 20), (6999, 7287, 4), (11696, 11842, 10), (13158, 13345, 19), (13346, 13533, 13), (17544, 17703, 13), (21053, 21345, 9), (23482, 23684, 15), (26316, 26555, 1), (26556, 26794, 10), (31175, 31376, 10), (31377, 31578, 3), (35088, 35353, 11), (35620, 35885, 22), (38867, 38947, 50), (43610, 43859, 28), (46559, 46828, 4)]
set_option maxHeartbeats 4000000 in
private lemma ok_7 : checkOne 7 100000 1024 2073 10000 1625 10000 P_7 = true := by decide +kernel
private def P_8 : List (ℕ × ℕ × ℕ) := [(1776, 2005, 13), (2235, 2464, 11), (2465, 2694, 53), (2695, 2923, 14), (6579, 6766, 59), (8772, 8851, 51), (9331, 9473, 22), (11741, 11842, 27), (13158, 13397, 13), (14662, 14736, 15), (15588, 15789, 5), (17544, 17669, 35), (19434, 19473, 200), (21805, 21929, 82), (23482, 23684, 1)]
set_option maxHeartbeats 4000000 in
private lemma ok_8 : checkOne 8 50000 1024 2067 10000 1545 10000 P_8 = true := by decide +kernel
private def P_9 : List (ℕ × ℕ × ℕ) := [(1562, 1789, 2), (1790, 2017, 3), (2018, 2245, 1), (2474, 2701, 14), (2702, 2929, 1), (5848, 5921, 2), (8772, 8851, 18), (9331, 9473, 10), (11741, 11842, 5), (13876, 13909, 9), (14662, 14736, 2), (17544, 17669, 7), (19434, 19473, 50), (20527, 20614, 3), (21805, 21929, 17), (23718, 23925, 5), (23926, 24133, 2), (24134, 24342, 10)]
set_option maxHeartbeats 4000000 in
private lemma ok_9 : checkOne 9 50000 1024 2091 10000 1578 10000 P_9 = true := by decide +kernel
private def P_10 : List (ℕ × ℕ × ℕ) := [(1810, 2039, 5), (2270, 2500, 5), (2500, 2730, 19), (5848, 5921, 7), (8772, 8851, 4), (11741, 11842, 2), (13876, 13909, 30), (14662, 14736, 23), (16009, 16228, 2), (17106, 17293, 13), (17294, 17481, 11), (17482, 17669, 1), (19434, 19473, 50), (20527, 20614, 18), (23509, 23717, 2), (23926, 24133, 12), (24134, 24342, 11)]
set_option maxHeartbeats 4000000 in
private lemma ok_10 : checkOne 10 50000 1024 2062 10000 1558 10000 P_10 = true := by decide +kernel
private def P_11 : List (ℕ × ℕ × ℕ) := [(1431, 1656, 5), (1883, 2108, 3), (2109, 2334, 4), (2335, 2560, 4), (2561, 2786, 21), (11920, 12045, 30), (12829, 12993, 3), (16009, 16228, 7), (17106, 17298, 6), (17299, 17492, 12), (19434, 19473, 50), (23685, 23903, 4), (24123, 24342, 16), (24343, 24561, 4)]
set_option maxHeartbeats 4000000 in
private lemma ok_11 : checkOne 11 50000 1024 2121 10000 1441 10000 P_11 = true := by decide +kernel
private def P_12 : List (ℕ × ℕ × ℕ) := [(1414, 1656, 6), (1901, 2144, 32), (2145, 2387, 10), (2388, 2631, 8), (9540, 9736, 35), (12046, 12171, 50), (12829, 12993, 22), (12994, 13157, 23), (15790, 16008, 33), (17106, 17298, 33), (20264, 20433, 40), (23685, 23903, 35), (24123, 24342, 28)]
set_option maxHeartbeats 4000000 in
private lemma ok_12 : checkOne 12 50000 1024 2022 10000 1350 10000 P_12 = true := by decide +kernel
private def P_13 : List (ℕ × ℕ × ℕ) := [(1317, 1552, 19), (2258, 2493, 44), (8034, 8114, 47), (8553, 8668, 45), (9540, 9736, 2), (11920, 12045, 37), (12046, 12171, 10), (12829, 13019, 17), (15928, 16151, 22), (16152, 16374, 4), (16960, 17136, 27), (17315, 17492, 24), (19591, 19736, 40), (20264, 20433, 50), (23823, 24034, 1), (24035, 24246, 30), (24247, 24458, 27), (24459, 24671, 12)]
set_option maxHeartbeats 4000000 in
private lemma ok_13 : checkOne 13 50000 1024 1923 10000 1391 10000 P_13 = true := by decide +kernel
private def P_14 : List (ℕ × ℕ × ℕ) := [(1462, 1688, 4), (1689, 1915, 9), (1916, 2141, 1), (2142, 2368, 13), (6843, 6954, 6), (8034, 8114, 3), (8553, 8668, 18), (9540, 9736, 7), (11920, 12045, 20), (12046, 12171, 4), (12829, 13019, 3), (14036, 14097, 15), (14474, 14551, 27), (15928, 16151, 4), (16152, 16374, 7), (16960, 17163, 18), (19591, 19736, 6), (20264, 20433, 23), (21192, 21240, 50), (23823, 24034, 8), (24247, 24458, 19), (24459, 24671, 1)]
set_option maxHeartbeats 4000000 in
private lemma ok_14 : checkOne 14 50000 1024 1696 10000 1471 10000 P_14 = true := by decide +kernel
private def P_15 : List (ℕ × ℕ × ℕ) := [(1029, 1274, 8), (1275, 1519, 25), (1765, 2010, 16), (6038, 6085, 45), (6415, 6491, 50), (6843, 6954, 47), (8034, 8114, 5), (8553, 8668, 35), (9650, 9736, 4), (12156, 12280, 22), (12720, 12869, 30), (14036, 14097, 29), (14474, 14551, 37), (15928, 16151, 15), (16152, 16374, 19), (16960, 17163, 23), (19591, 19736, 39), (20264, 20433, 37), (21192, 21240, 48), (23935, 24135, 20), (24336, 24536, 16), (24537, 24736, 10)]
set_option maxHeartbeats 4000000 in
private lemma ok_15 : checkOne 15 50000 1024 1633 10000 1491 10000 P_15 = true := by decide +kernel
private def P_16 : List (ℕ × ℕ × ℕ) := [(1209, 2153, 6), (5702, 5727, 50), (6038, 6085, 12), (7331, 7368, 18), (9650, 9736, 5), (10264, 10387, 19), (10903, 10964, 5), (12031, 12280, 1), (12720, 13019, 10), (14036, 14097, 20), (14474, 14551, 4), (16029, 16447, 7), (16886, 17368, 6), (19591, 19736, 12), (20264, 20334, 18), (21192, 21240, 35), (21617, 21710, 21), (22040, 22076, 30), (23935, 24736, 6)]
set_option maxHeartbeats 4000000 in
private lemma ok_16 : checkOne 16 50000 1024 1699 10000 1525 10000 P_16 = true := by decide +kernel
private def P_17 : List (ℕ × ℕ × ℕ) := [(1150, 2059, 9), (5702, 5727, 23), (6038, 6085, 30), (7331, 7368, 46), (8034, 8114, 8), (10176, 10387, 14), (12031, 12280, 5), (12720, 12929, 16), (14036, 14097, 33), (14474, 14551, 34), (16029, 16447, 3), (16886, 17276, 19), (19680, 19824, 18), (20176, 20334, 18), (21192, 21240, 34), (22040, 22076, 50), (24028, 24780, 9)]
set_option maxHeartbeats 4000000 in
private lemma ok_17 : checkOne 17 50000 1024 1770 10000 1482 10000 P_17 = true := by decide +kernel
private def P_18 : List (ℕ × ℕ × ℕ) := [(1097, 1973, 6), (5702, 5727, 18), (7331, 7368, 38), (8034, 8114, 15), (9650, 9824, 5), (10176, 10307, 8), (12031, 12280, 4), (12720, 12929, 10), (14036, 14097, 25), (16029, 16447, 3), (16886, 17276, 10), (18046, 18062, 50), (19680, 19824, 11), (20176, 20334, 11), (21192, 21240, 35), (22040, 22076, 14), (24028, 24780, 5)]
set_option maxHeartbeats 4000000 in
private lemma ok_18 : checkOne 18 50000 1024 1776 10000 1560 10000 P_18 = true := by decide +kernel
private def P_19 : List (ℕ × ℕ × ℕ) := [(1049, 1894, 6), (5702, 5727, 12), (7331, 7368, 50), (8106, 8187, 5), (9650, 9824, 8), (10176, 10307, 7), (12106, 12335, 2), (12665, 12929, 8), (16106, 16491, 9), (16843, 17276, 3), (18560, 18585, 5), (19680, 19824, 7), (20176, 20334, 10), (21192, 21240, 47), (24106, 24812, 5)]
set_option maxHeartbeats 4000000 in
private lemma ok_19 : checkOne 19 50000 1024 1993 10000 1459 10000 P_19 = true := by decide +kernel
private def P_20 : List (ℕ × ℕ × ℕ) := [(1005, 1821, 4), (6938, 6954, 50), (7331, 7368, 38), (8106, 8187, 3), (10176, 10307, 11), (12106, 12335, 1), (12665, 12929, 6), (16106, 16491, 2), (16843, 17206, 7), (18560, 18585, 14), (20176, 20334, 12), (24106, 24812, 3)]
set_option maxHeartbeats 4000000 in
private lemma ok_20 : checkOne 20 50000 1024 2021 10000 1569 10000 P_20 = true := by decide +kernel
private def P_21 : List (ℕ × ℕ × ℕ) := [(965, 1754, 12), (6938, 7017, 41), (8480, 8581, 29), (9717, 9824, 2), (10176, 10307, 50), (10665, 10755, 26), (12106, 12335, 26), (12665, 12865, 19), (14412, 14473, 48), (16106, 16491, 13), (16843, 17206, 13), (17802, 17894, 10), (19680, 19824, 10), (20176, 20272, 17), (21554, 21624, 17)]
set_option maxHeartbeats 4000000 in
private lemma ok_21 : checkOne 21 50000 1024 1881 10000 1415 10000 P_21 = true := by decide +kernel
private def P_22 : List (ℕ × ℕ × ℕ) := [(929, 1691, 9), (3290, 3477, 7), (6637, 6698, 50), (6938, 7017, 36), (8106, 8187, 8), (9717, 9868, 13), (10132, 10307, 16), (12106, 12335, 12), (12665, 12865, 10), (14106, 14160, 38), (16166, 16520, 1), (16813, 17206, 16), (20132, 20272, 14), (21256, 21303, 16), (21554, 21624, 14), (24172, 24835, 4)]
set_option maxHeartbeats 4000000 in
private lemma ok_22 : checkOne 22 50000 1024 1748 10000 1436 10000 P_22 = true := by decide +kernel
private def P_23 : List (ℕ × ℕ × ℕ) := [(895, 1633, 8), (3096, 3357, 9), (6106, 6140, 25), (6360, 6407, 10), (6637, 6698, 10), (7269, 7309, 4), (8106, 8187, 3), (9717, 9868, 13), (10132, 10254, 12), (12160, 12368, 8), (12632, 12865, 13), (13297, 13360, 18), (14106, 14160, 27), (14412, 14473, 21), (15608, 15650, 6), (16166, 16520, 10), (16813, 17150, 8), (19737, 19868, 18), (20132, 20272, 1), (21256, 21303, 19), (21554, 21624, 32), (21854, 21894, 50), (24229, 24853, 2)]
set_option maxHeartbeats 4000000 in
private lemma ok_23 : checkOne 23 50000 1024 1645 10000 1543 10000 P_23 = true := by decide +kernel
private def P_24 : List (ℕ × ℕ × ℕ) := [(863, 1578, 10), (2924, 3245, 18), (6988, 7017, 47), (7269, 7309, 8), (8480, 8529, 1), (9717, 9868, 17), (12160, 12368, 17), (12632, 12865, 5), (14106, 14160, 26), (14412, 14473, 43), (14693, 14717, 50), (16166, 16520, 13), (16813, 17150, 6), (17632, 17763, 7), (19737, 19868, 17), (20132, 20272, 14), (21256, 21303, 5), (21854, 21894, 19), (23422, 23545, 2), (24229, 24853, 4)]
set_option maxHeartbeats 4000000 in
private lemma ok_24 : checkOne 24 50000 1024 1679 10000 1492 10000 P_24 = true := by decide +kernel
private def P_25 : List (ℕ × ℕ × ℕ) := [(834, 1528, 8), (2771, 3140, 18), (6988, 7017, 38), (7269, 7309, 24), (8811, 8834, 1), (9763, 9868, 10), (10132, 10254, 12), (10984, 11013, 27), (12160, 12368, 6), (12632, 12818, 15), (13884, 13894, 31), (14106, 14160, 6), (14412, 14431, 50), (15608, 15650, 11), (16214, 16541, 6), (16792, 17150, 9), (19737, 19868, 9), (20132, 20272, 12), (21256, 21303, 6), (21854, 21894, 28), (22106, 22124, 15), (24279, 24868, 3)]
set_option maxHeartbeats 4000000 in
private lemma ok_25 : checkOne 25 50000 1024 1617 10000 1611 10000 P_25 = true := by decide +kernel
private def P_26 : List (ℕ × ℕ × ℕ) := [(806, 1480, 9), (2632, 3042, 20), (6106, 6140, 8), (6988, 7017, 50), (7269, 7309, 34), (9763, 9868, 16), (10132, 10254, 17), (10527, 10620, 9), (12160, 12368, 13), (12632, 12818, 12), (14412, 14431, 44), (15708, 15789, 1), (16214, 16541, 8), (16792, 17105, 9), (19737, 19868, 9), (20132, 20230, 9), (20575, 20598, 10), (21256, 21303, 33), (24279, 24868, 3)]
set_option maxHeartbeats 4000000 in
private lemma ok_26 : checkOne 26 50000 1024 1679 10000 1513 10000 P_26 = true := by decide +kernel
private def P_27 : List (ℕ × ℕ × ℕ) := [(781, 1435, 4), (2507, 2950, 14), (6988, 7017, 19), (7269, 7309, 30), (8443, 8529, 3), (9763, 9894, 16), (10106, 10254, 11), (12201, 12390, 13), (12610, 12818, 6), (13158, 13245, 3), (14412, 14431, 50), (14693, 14717, 21), (15708, 15789, 8), (16214, 16541, 9), (16792, 17105, 3), (17506, 17657, 6), (19777, 19894, 5), (21292, 21303, 50), (22106, 22124, 6), (24323, 24880, 2)]
set_option maxHeartbeats 4000000 in
private lemma ok_27 : checkOne 27 50000 1024 1723 10000 1624 10000 P_27 = true := by decide +kernel
private def P_28 : List (ℕ × ℕ × ℕ) := [(757, 1393, 2), (2393, 2863, 10), (5654, 5668, 50), (6988, 7048, 11), (7237, 7275, 4), (8150, 8223, 1), (8443, 8529, 2), (9458, 9514, 2), (9763, 9894, 7), (10106, 10216, 5), (12201, 12390, 2), (12610, 12818, 15), (14145, 14191, 16), (14380, 14431, 10), (15708, 15789, 14), (16254, 16557, 10), (16777, 17105, 1), (17506, 17569, 5), (18616, 18640, 9), (19440, 19450, 9), (19777, 19894, 10), (20106, 20230, 10), (21292, 21334, 25), (21523, 21578, 15), (24323, 24880, 1)]
set_option maxHeartbeats 4000000 in
private lemma ok_28 : checkOne 28 50000 1024 1683 10000 1636 10000 P_28 = true := by decide +kernel
private def P_29 : List (ℕ × ℕ × ℕ) := [(734, 1353, 2), (2289, 2781, 5), (6755, 6805, 11), (6988, 7048, 6), (7237, 7275, 3), (8150, 8223, 11), (8443, 8496, 3), (9763, 9894, 6), (12201, 12390, 3), (12610, 12781, 9), (13884, 13894, 4), (14145, 14191, 17), (15790, 15894, 9), (16254, 16557, 2), (16777, 17067, 3), (17506, 17569, 4), (19440, 19450, 50), (19777, 19894, 11), (20106, 20230, 5), (20468, 20510, 6), (21523, 21578, 22), (23607, 23798, 3), (24361, 24890, 2)]
set_option maxHeartbeats 4000000 in
private lemma ok_29 : checkOne 29 50000 1024 1803 10000 1691 10000 P_29 = true := by decide +kernel
private def P_30 : List (ℕ × ℕ × ℕ) := [(713, 1315, 5), (2193, 2704, 8), (6537, 6578, 29), (6755, 6805, 8), (7237, 7275, 20), (8150, 8223, 23), (8443, 8496, 11), (9458, 9514, 6), (10106, 10216, 4), (10809, 10855, 41), (12201, 12390, 13), (12610, 12781, 11), (14145, 14191, 6), (14380, 14431, 25), (15790, 15894, 24), (16254, 16557, 2), (16777, 17067, 8), (17409, 17569, 1), (19777, 19894, 21), (20106, 20230, 24), (20468, 20510, 9), (21523, 21578, 35), (21755, 21792, 50), (23685, 23894, 6), (24361, 24890, 4)]
set_option maxHeartbeats 4000000 in
private lemma ok_30 : checkOne 30 50000 1024 1682 10000 1630 10000 P_30 = true := by decide +kernel
private def P_31 : List (ℕ × ℕ × ℕ) := [(693, 1280, 3), (2106, 2631, 7), (6141, 6167, 33), (6333, 6366, 28), (7018, 7048, 3), (7237, 7275, 13), (8180, 8245, 19), (8422, 8496, 3), (9796, 9894, 6), (10106, 10216, 16), (10436, 10526, 17), (12234, 12406, 13), (12594, 12781, 2), (13061, 13157, 6), (14145, 14191, 23), (14380, 14431, 23), (14602, 14628, 29), (15790, 15894, 13), (16288, 16569, 3), (16765, 17067, 5), (17409, 17496, 12), (19777, 19894, 10), (20106, 20199, 4), (21755, 21792, 50), (23685, 23894, 7), (24396, 24898, 4)]
set_option maxHeartbeats 4000000 in
private lemma ok_31 : checkOne 31 50000 1024 1760 10000 1700 10000 P_31 = true := by decide +kernel
private def P_32 : List (ℕ × ℕ × ℕ) := [(674, 1246, 2), (2025, 2562, 8), (6141, 6167, 17), (6333, 6366, 16), (7237, 7275, 13), (8180, 8245, 12), (8422, 8496, 3), (9796, 9912, 13), (10088, 10216, 5), (12234, 12406, 10), (12594, 12781, 12), (14145, 14191, 16), (14602, 14628, 48), (15859, 15977, 15), (16288, 16569, 2), (16765, 17036, 10), (17952, 17982, 50), (19807, 19912, 15), (20088, 20199, 12), (20468, 20510, 14), (21292, 21334, 6), (21755, 21792, 44), (21958, 21981, 20), (23754, 23976, 12), (24396, 24898, 4)]
set_option maxHeartbeats 4000000 in
private lemma ok_32 : checkOne 32 50000 1024 1808 10000 1705 10000 P_32 = true := by decide +kernel
private def P_33 : List (ℕ × ℕ × ℕ) := [(657, 1214, 1), (1950, 2496, 6), (5960, 5980, 7), (6141, 6167, 21), (7018, 7048, 15), (8180, 8245, 4), (8422, 8496, 13), (8712, 8746, 2), (9796, 9912, 2), (10088, 10188, 9), (10436, 10457, 29), (12234, 12406, 7), (12594, 12753, 5), (14602, 14628, 12), (15859, 15977, 7), (16288, 16569, 4), (17333, 17496, 8), (18647, 18667, 10), (19807, 19912, 11), (20088, 20199, 7), (21292, 21334, 25), (21958, 21981, 50), (23754, 23976, 6), (24427, 24906, 4)]
set_option maxHeartbeats 4000000 in
private lemma ok_33 : checkOne 33 50000 1024 1853 10000 1765 10000 P_33 = true := by decide +kernel

end OMA.P_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1

open OMA.P_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1 in
theorem OMA.solution : OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1.H1 := by
  intro M h0 h1 h2
  by_cases h_7_20 : M ≤ 20
  ·
    by_cases h_7_13 : M ≤ 13
    ·
      by_cases h_7_10 : M ≤ 10
      ·
        by_cases h_7_8 : M ≤ 8
        ·
          by_cases h_7_7 : M ≤ 7
          ·
            have hM : M = 7 := by omega
            subst hM
            exact checkOne_sound ok_7
          ·
            have hM : M = 8 := by omega
            subst hM
            exact checkOne_sound ok_8
        ·
          by_cases h_9_9 : M ≤ 9
          ·
            have hM : M = 9 := by omega
            subst hM
            exact checkOne_sound ok_9
          ·
            have hM : M = 10 := by omega
            subst hM
            exact checkOne_sound ok_10
      ·
        by_cases h_11_12 : M ≤ 12
        ·
          by_cases h_11_11 : M ≤ 11
          ·
            have hM : M = 11 := by omega
            subst hM
            exact checkOne_sound ok_11
          ·
            have hM : M = 12 := by omega
            subst hM
            exact checkOne_sound ok_12
        ·
          have hM : M = 13 := by omega
          subst hM
          exact checkOne_sound ok_13
    ·
      by_cases h_14_17 : M ≤ 17
      ·
        by_cases h_14_15 : M ≤ 15
        ·
          by_cases h_14_14 : M ≤ 14
          ·
            have hM : M = 14 := by omega
            subst hM
            exact checkOne_sound ok_14
          ·
            have hM : M = 15 := by omega
            subst hM
            exact checkOne_sound ok_15
        ·
          by_cases h_16_16 : M ≤ 16
          ·
            have hM : M = 16 := by omega
            subst hM
            exact checkOne_sound ok_16
          ·
            have hM : M = 17 := by omega
            subst hM
            exact checkOne_sound ok_17
      ·
        by_cases h_18_19 : M ≤ 19
        ·
          by_cases h_18_18 : M ≤ 18
          ·
            have hM : M = 18 := by omega
            subst hM
            exact checkOne_sound ok_18
          ·
            have hM : M = 19 := by omega
            subst hM
            exact checkOne_sound ok_19
        ·
          have hM : M = 20 := by omega
          subst hM
          exact checkOne_sound ok_20
  ·
    by_cases h_21_27 : M ≤ 27
    ·
      by_cases h_21_24 : M ≤ 24
      ·
        by_cases h_21_22 : M ≤ 22
        ·
          by_cases h_21_21 : M ≤ 21
          ·
            have hM : M = 21 := by omega
            subst hM
            exact checkOne_sound ok_21
          ·
            have hM : M = 22 := by omega
            subst hM
            exact checkOne_sound ok_22
        ·
          by_cases h_23_23 : M ≤ 23
          ·
            have hM : M = 23 := by omega
            subst hM
            exact checkOne_sound ok_23
          ·
            have hM : M = 24 := by omega
            subst hM
            exact checkOne_sound ok_24
      ·
        by_cases h_25_26 : M ≤ 26
        ·
          by_cases h_25_25 : M ≤ 25
          ·
            have hM : M = 25 := by omega
            subst hM
            exact checkOne_sound ok_25
          ·
            have hM : M = 26 := by omega
            subst hM
            exact checkOne_sound ok_26
        ·
          have hM : M = 27 := by omega
          subst hM
          exact checkOne_sound ok_27
    ·
      by_cases h_28_30 : M ≤ 30
      ·
        by_cases h_28_29 : M ≤ 29
        ·
          by_cases h_28_28 : M ≤ 28
          ·
            have hM : M = 28 := by omega
            subst hM
            exact checkOne_sound ok_28
          ·
            have hM : M = 29 := by omega
            subst hM
            exact checkOne_sound ok_29
        ·
          have hM : M = 30 := by omega
          subst hM
          exact checkOne_sound ok_30
      ·
        by_cases h_31_32 : M ≤ 32
        ·
          by_cases h_31_31 : M ≤ 31
          ·
            have hM : M = 31 := by omega
            subst hM
            exact checkOne_sound ok_31
          ·
            have hM : M = 32 := by omega
            subst hM
            exact checkOne_sound ok_32
        ·
          have hM : M = 33 := by omega
          subst hM
          exact checkOne_sound ok_33
