import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1

-- Proof of `LonelyRunnerConjecture.lonely_runner_conjecture.R2.H3.R1.H1.R1.H4.R1.H3.R1.H1.R1.H2`
-- Credit: @Pampasgras (weighted union bound reduction in parent)

/-
Finite weighted union-bound certificates for `M` in `34..60`.
Each `M` is certified by an explicit sparse rational-piece weighting `(Q, W, an, ad, bn, bd, P)`
verified by a single-pass kernel-reduced Boolean checker `checkOne`.
-/

namespace OMA.P_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2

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

private def P_34 : List (ℕ × ℕ × ℕ) := [(640, 1184, 1), (1880, 2434, 7), (3666, 3684, 50), (6141, 6167, 11), (7018, 7048, 28), (7237, 7275, 18), (8180, 8245, 8), (10088, 10188, 4), (11020, 11038, 17), (12234, 12406, 8), (12594, 12753, 8), (14602, 14628, 32), (15859, 15977, 7), (16755, 17036, 9), (17333, 17434, 5), (18647, 18667, 21), (19807, 19912, 17), (20088, 20199, 12), (20395, 20445, 10), (23816, 24047, 10), (24427, 24906, 3)]
set_option maxHeartbeats 4000000 in
private lemma ok_34 : checkOne 34 50000 1024 1885 10000 1745 10000 P_34 = true := by decide +kernel
private def P_35 : List (ℕ × ℕ × ℕ) := [(624, 1155, 2), (1815, 2374, 7), (5790, 5804, 9), (8422, 8472, 12), (9280, 9292, 2), (9531, 9592, 4), (9821, 9912, 19), (10088, 10188, 10), (10686, 10739, 44), (12260, 12417, 10), (12583, 12753, 5), (12989, 13088, 7), (14361, 14404, 28), (15918, 16044, 8), (16316, 16578, 7), (16755, 17008, 4), (17333, 17434, 2), (18647, 18667, 50), (18833, 18847, 7), (20088, 20199, 12), (20395, 20445, 5), (21316, 21353, 11), (21504, 21550, 7), (22137, 22149, 27), (23816, 24047, 10), (24455, 24912, 3)]
set_option maxHeartbeats 4000000 in
private lemma ok_35 : checkOne 35 50000 1024 1857 10000 1714 10000 P_35 = true := by decide +kernel
private def P_36 : List (ℕ × ℕ × ℕ) := [(608, 1127, 1), (1755, 2318, 12), (3422, 3508, 14), (6828, 6871, 50), (7018, 7067, 18), (8422, 8472, 25), (9280, 9292, 44), (10088, 10188, 30), (10372, 10457, 23), (12260, 12417, 10), (12583, 12753, 14), (14171, 14210, 31), (15918, 16044, 8), (16316, 16578, 5), (16755, 17008, 9), (17270, 17434, 15), (18647, 18667, 48), (19807, 19912, 14), (20088, 20175, 4), (20395, 20445, 12), (21316, 21353, 37), (21504, 21550, 38), (23873, 24108, 15), (24455, 24912, 7)]
set_option maxHeartbeats 4000000 in
private lemma ok_36 : checkOne 36 50000 1024 1723 10000 1683 10000 P_36 = true := by decide +kernel
private def P_37 : List (ℕ × ℕ × ℕ) := [(594, 1101, 1), (1698, 2264, 12), (3311, 3427, 12), (6649, 6685, 30), (6828, 6871, 33), (7219, 7252, 42), (8201, 8260, 11), (8407, 8472, 13), (9821, 9924, 12), (10076, 10188, 7), (10372, 10403, 50), (12260, 12417, 17), (12583, 12729, 7), (14171, 14210, 37), (14361, 14404, 24), (15918, 16044, 11), (16341, 16586, 3), (16747, 17008, 8), (17270, 17380, 25), (19577, 19617, 12), (20076, 20175, 13), (20395, 20445, 42), (21504, 21550, 48), (23318, 23355, 9), (23873, 24108, 13), (24480, 24917, 9)]
set_option maxHeartbeats 4000000 in
private lemma ok_37 : checkOne 37 50000 1024 1742 10000 1698 10000 P_37 = true := by decide +kernel
private def P_38 : List (ℕ × ℕ × ℕ) := [(1645, 2212, 11), (3208, 3349, 15), (7219, 7252, 42), (8201, 8260, 5), (9587, 9649, 19), (9821, 9924, 15), (10076, 10167, 12), (10372, 10403, 50), (12260, 12417, 15), (12583, 12729, 7), (14171, 14210, 30), (14361, 14404, 14), (14543, 14569, 33), (15969, 16099, 4), (16341, 16586, 7), (16747, 16985, 8), (17270, 17380, 20), (17725, 17794, 19), (19577, 19617, 18), (19829, 19924, 3), (21316, 21353, 31), (21693, 21727, 12), (23924, 24162, 14), (24480, 24917, 7)]
set_option maxHeartbeats 4000000 in
private lemma ok_38 : checkOne 38 50000 1024 1695 10000 1668 10000 P_38 = true := by decide +kernel
private def P_39 : List (ℕ × ℕ × ℕ) := [(1595, 2163, 13), (3111, 3274, 24), (7038, 7067, 35), (7219, 7252, 49), (8201, 8260, 16), (9587, 9649, 19), (10076, 10167, 4), (10372, 10403, 21), (10882, 10911, 9), (12281, 12426, 9), (12574, 12729, 13), (12933, 13032, 2), (14171, 14210, 18), (15969, 16099, 6), (16341, 16586, 8), (16747, 16985, 5), (17219, 17380, 20), (19577, 19617, 16), (19829, 19924, 7), (20076, 20175, 21), (20342, 20394, 28), (21316, 21353, 50), (21693, 21727, 32), (23924, 24162, 15), (24503, 24922, 9)]
set_option maxHeartbeats 4000000 in
private lemma ok_39 : checkOne 39 50000 1024 1687 10000 1636 10000 P_39 = true := by decide +kernel
private def P_40 : List (ℕ × ℕ × ℕ) := [(1548, 2116, 10), (3019, 3203, 17), (6316, 6342, 18), (7038, 7067, 47), (7219, 7252, 24), (9587, 9649, 18), (10076, 10167, 13), (10372, 10403, 4), (10596, 10651, 21), (12014, 12091, 2), (12281, 12426, 10), (12574, 12729, 10), (14015, 14035, 2), (14543, 14569, 27), (15969, 16099, 5), (16740, 16985, 14), (17219, 17334, 14), (19829, 19924, 6), (20076, 20175, 20), (20342, 20394, 19), (21316, 21353, 50), (23971, 24210, 13), (24503, 24922, 7)]
set_option maxHeartbeats 4000000 in
private lemma ok_40 : checkOne 40 50000 1024 1691 10000 1639 10000 P_40 = true := by decide +kernel
private def P_41 : List (ℕ × ℕ × ℕ) := [(1504, 2071, 9), (2933, 3135, 18), (7038, 7067, 27), (7219, 7252, 34), (10076, 10167, 17), (10324, 10403, 9), (12281, 12426, 13), (12574, 12709, 4), (14015, 14035, 15), (14361, 14385, 50), (14543, 14569, 29), (16014, 16145, 8), (16362, 16593, 10), (16740, 16965, 2), (17219, 17334, 11), (17639, 17719, 19), (19623, 19667, 2), (19829, 19924, 15), (20076, 20156, 12), (20342, 20394, 7), (23971, 24210, 10), (24525, 24926, 7)]
set_option maxHeartbeats 4000000 in
private lemma ok_41 : checkOne 41 50000 1024 1659 10000 1632 10000 P_41 = true := by decide +kernel
private def P_42 : List (ℕ × ℕ × ℕ) := [(1462, 2028, 12), (2851, 3070, 30), (7038, 7080, 24), (8407, 8454, 4), (9631, 9649, 19), (10066, 10167, 23), (10324, 10361, 2), (12281, 12426, 15), (12574, 12709, 7), (12888, 12986, 5), (14015, 14035, 45), (14188, 14223, 7), (14349, 14385, 6), (15680, 15720, 18), (16014, 16145, 8), (16362, 16593, 7), (16740, 16965, 9), (17175, 17334, 12), (19847, 19934, 12), (20066, 20156, 18), (20342, 20394, 23), (21333, 21365, 3), (21492, 21531, 50), (24014, 24253, 15), (24525, 24926, 8)]
set_option maxHeartbeats 4000000 in
private lemma ok_42 : checkOne 42 50000 1024 1624 10000 1567 10000 P_42 = true := by decide +kernel
private def P_43 : List (ℕ × ℕ × ℕ) := [(1423, 1987, 13), (2774, 3007, 24), (6016, 6033, 6), (7038, 7080, 17), (9631, 9691, 29), (9840, 9934, 37), (10066, 10150, 16), (12014, 12091, 9), (12299, 12434, 12), (12566, 12709, 12), (14015, 14035, 31), (14188, 14223, 16), (16014, 16145, 10), (16381, 16599, 12), (16735, 16965, 6), (17175, 17293, 12), (17639, 17653, 15), (18666, 18684, 50), (19623, 19667, 6), (19847, 19934, 7), (21170, 21184, 29), (21492, 21531, 47), (23524, 23614, 19), (24014, 24253, 17), (24544, 24930, 9)]
set_option maxHeartbeats 4000000 in
private lemma ok_43 : checkOne 43 50000 1024 1654 10000 1627 10000 P_43 = true := by decide +kernel
private def P_44 : List (ℕ × ℕ × ℕ) := [(1386, 1947, 14), (2701, 2947, 19), (6726, 6758, 12), (6878, 6915, 16), (7206, 7236, 19), (9430, 9461, 50), (9631, 9691, 37), (9840, 9934, 31), (10066, 10150, 31), (10777, 10812, 44), (12299, 12434, 12), (12566, 12709, 14), (14188, 14223, 13), (16053, 16184, 6), (16381, 16599, 11), (16735, 16947, 7), (17175, 17293, 19), (17566, 17653, 21), (19623, 19667, 1), (20066, 20156, 2), (21170, 21184, 5), (21492, 21531, 42), (21651, 21681, 12), (23524, 23614, 23), (24053, 24291, 15), (24544, 24930, 11)]
set_option maxHeartbeats 4000000 in
private lemma ok_44 : checkOne 44 50000 1024 1617 10000 1608 10000 P_44 = true := by decide +kernel
private def P_45 : List (ℕ × ℕ × ℕ) := [(1350, 1909, 12), (2632, 2889, 13), (7053, 7080, 22), (7206, 7236, 19), (9430, 9461, 3), (9631, 9691, 5), (10066, 10150, 10), (10324, 10361, 5), (10527, 10582, 38), (12053, 12130, 2), (12299, 12434, 15), (12566, 12693, 5), (14188, 14223, 36), (16053, 16184, 10), (16381, 16599, 4), (16735, 16947, 16), (17138, 17293, 7), (19847, 19934, 9), (20066, 20156, 33), (20301, 20354, 32), (21333, 21365, 9), (21651, 21681, 50), (23582, 23684, 26), (24053, 24291, 18), (24562, 24934, 7)]
set_option maxHeartbeats 4000000 in
private lemma ok_45 : checkOne 45 50000 1024 1633 10000 1600 10000 P_45 = true := by decide +kernel
private def P_46 : List (ℕ × ℕ × ℕ) := [(1316, 1872, 7), (2566, 2834, 17), (6579, 6608, 26), (7206, 7236, 13), (9856, 9934, 4), (10066, 10150, 20), (10288, 10361, 24), (12299, 12434, 7), (12566, 12693, 9), (12852, 12947, 1), (14188, 14223, 22), (15738, 15789, 13), (16053, 16184, 15), (16397, 16604, 6), (16730, 16947, 5), (17138, 17257, 5), (17920, 17947, 10), (19847, 19934, 10), (20301, 20354, 4), (21651, 21681, 10), (21797, 21820, 50), (23582, 23684, 8), (24090, 24326, 10), (24562, 24934, 7)]
set_option maxHeartbeats 4000000 in
private lemma ok_46 : checkOne 46 50000 1024 1647 10000 1619 10000 P_46 = true := by decide +kernel
private def P_47 : List (ℕ × ℕ × ℕ) := [(1284, 1837, 6), (2504, 2780, 9), (6305, 6326, 12), (7053, 7080, 24), (10059, 10150, 2), (10288, 10327, 12), (12053, 12130, 15), (12314, 12440, 5), (12560, 12693, 6), (12852, 12947, 7), (14349, 14372, 8), (15738, 15789, 3), (16088, 16217, 4), (16397, 16604, 5), (16730, 16931, 11), (17138, 17257, 6), (19660, 19706, 9), (19861, 19941, 15), (20059, 20141, 13), (20301, 20354, 20), (21333, 21365, 50), (21797, 21820, 25), (23635, 23746, 17), (24090, 24326, 8), (24578, 24937, 3)]
set_option maxHeartbeats 4000000 in
private lemma ok_47 : checkOne 47 50000 1024 1720 10000 1694 10000 P_47 = true := by decide +kernel
private def P_48 : List (ℕ × ℕ × ℕ) := [(1254, 1803, 6), (2444, 2729, 4), (3635, 3654, 8), (7053, 7080, 14), (8217, 8270, 7), (8396, 8440, 7), (9666, 9725, 18), (9856, 9941, 17), (10288, 10327, 2), (10927, 10947, 15), (12086, 12163, 21), (12314, 12440, 6), (12560, 12693, 3), (14053, 14073, 13), (14201, 14223, 14), (14349, 14372, 50), (16088, 16217, 6), (16397, 16604, 9), (16730, 16931, 2), (17106, 17257, 7), (19861, 19941, 3), (20059, 20141, 12), (23635, 23746, 19), (24123, 24357, 5), (24578, 24937, 3)]
set_option maxHeartbeats 4000000 in
private lemma ok_48 : checkOne 48 50000 1024 1806 10000 1732 10000 P_48 = true := by decide +kernel
private def P_49 : List (ℕ × ℕ × ℕ) := [(1224, 1770, 7), (2387, 2679, 6), (3550, 3588, 26), (6177, 6195, 1), (8230, 8278, 3), (8567, 8603, 6), (9666, 9725, 19), (9856, 9941, 22), (10288, 10327, 24), (12086, 12163, 18), (12314, 12440, 15), (13101, 13157, 29), (14201, 14232, 10), (15790, 15849, 14), (16088, 16217, 4), (16412, 16608, 9), (16726, 16931, 11), (17837, 17874, 24), (19861, 19941, 3), (20059, 20141, 10), (20515, 20536, 15), (21483, 21517, 50), (21930, 21947, 8), (23685, 23803, 10), (24123, 24357, 15)]
set_option maxHeartbeats 4000000 in
private lemma ok_49 : checkOne 49 50000 1024 1775 10000 1728 10000 P_49 = true := by decide +kernel
private def P_50 : List (ℕ × ℕ × ℕ) := [(1197, 1738, 9), (2333, 2631, 8), (3469, 3524, 36), (6915, 6947, 45), (8230, 8278, 16), (8389, 8440, 24), (9666, 9725, 3), (10288, 10327, 29), (10472, 10526, 31), (12086, 12163, 5), (12314, 12440, 13), (12560, 12679, 5), (12822, 12914, 4), (13101, 13157, 41), (14201, 14232, 43), (15790, 15849, 8), (16119, 16247, 29), (16412, 16608, 15), (19861, 19941, 29), (20059, 20141, 20), (20269, 20321, 4), (21483, 21517, 50), (21930, 21947, 2), (23685, 23803, 7), (24155, 24385, 18), (24594, 24940, 3)]
set_option maxHeartbeats 4000000 in
private lemma ok_50 : checkOne 50 50000 1024 1758 10000 1737 10000 P_50 = true := by decide +kernel
private def P_51 : List (ℕ × ℕ × ℕ) := [(1170, 1708, 9), (2281, 2585, 6), (3392, 3462, 35), (6915, 6947, 38), (8230, 8278, 8), (8389, 8440, 11), (8567, 8603, 4), (9484, 9518, 7), (10258, 10327, 17), (12327, 12445, 9), (12555, 12679, 20), (12822, 12914, 17), (14201, 14232, 21), (15836, 15901, 7), (16119, 16247, 27), (16412, 16608, 10), (17078, 17224, 5), (19690, 19736, 47), (19861, 19941, 23), (20059, 20129, 15), (21483, 21517, 31), (21621, 21648, 50), (23731, 23855, 20), (24155, 24385, 7), (24608, 24942, 3)]
set_option maxHeartbeats 4000000 in
private lemma ok_51 : checkOne 51 50000 1024 1768 10000 1726 10000 P_51 = true := by decide +kernel
private def P_52 : List (ℕ × ℕ × ℕ) := [(1145, 1678, 4), (2232, 2540, 16), (3319, 3402, 50), (7064, 7089, 5), (7197, 7224, 4), (8230, 8278, 37), (8389, 8440, 2), (9869, 9947, 11), (10258, 10299, 37), (11867, 11899, 25), (12327, 12445, 6), (12555, 12679, 19), (14340, 14372, 42), (14474, 14497, 41), (15836, 15901, 10), (16119, 16247, 26), (16425, 16611, 8), (17078, 17196, 15), (17764, 17810, 16), (19690, 19736, 50), (20053, 20129, 16), (20269, 20321, 23), (20462, 20488, 4), (21346, 21374, 8), (24184, 24412, 20), (24608, 24942, 6)]
set_option maxHeartbeats 4000000 in
private lemma ok_52 : checkOne 52 50000 1024 1756 10000 1741 10000 P_52 = true := by decide +kernel
private def P_53 : List (ℕ × ℕ × ℕ) := [(1120, 1650, 11), (2184, 2497, 13), (3248, 3345, 50), (7197, 7224, 5), (8230, 8278, 35), (9696, 9752, 43), (9869, 9947, 42), (10258, 10299, 47), (10836, 10861, 41), (12115, 12191, 22), (12327, 12445, 37), (12555, 12667, 7), (14082, 14101, 15), (14201, 14232, 46), (15836, 15901, 5), (16147, 16272, 26), (16722, 16904, 11), (17078, 17196, 28), (17401, 17497, 7), (19690, 19736, 40), (19873, 19947, 2), (21346, 21374, 45), (21621, 21648, 21), (21748, 21770, 32), (23774, 23903, 23), (24184, 24412, 11), (24621, 24945, 6)]
set_option maxHeartbeats 4000000 in
private lemma ok_53 : checkOne 53 50000 1024 1794 10000 1744 10000 P_53 = true := by decide +kernel
private def P_54 : List (ℕ × ℕ × ℕ) := [(1097, 1622, 2), (2139, 2456, 16), (3180, 3289, 26), (7064, 7089, 6), (8230, 8278, 14), (8389, 8429, 22), (9529, 9564, 17), (9696, 9752, 12), (9869, 9947, 31), (10258, 10299, 22), (10628, 10667, 46), (12115, 12191, 9), (12327, 12445, 28), (12797, 12885, 2), (14082, 14101, 50), (15878, 15947, 5), (16147, 16272, 18), (16722, 16904, 7), (17053, 17196, 16), (19690, 19736, 17), (19873, 19947, 1), (20053, 20129, 1), (20243, 20294, 9), (20462, 20488, 8), (21346, 21374, 13), (23774, 23903, 11), (24211, 24436, 17), (24621, 24945, 1)]
set_option maxHeartbeats 4000000 in
private lemma ok_54 : checkOne 54 50000 1024 1748 10000 1730 10000 P_54 = true := by decide +kernel
private def P_55 : List (ℕ × ℕ × ℕ) := [(2095, 2415, 26), (3115, 3235, 30), (8240, 8284, 38), (8383, 8429, 11), (9529, 9564, 32), (10258, 10299, 19), (10428, 10480, 17), (12115, 12191, 22), (12339, 12449, 23), (12551, 12667, 8), (14082, 14101, 50), (14340, 14362, 20), (16147, 16272, 20), (16437, 16615, 2), (16719, 16904, 12), (17053, 17169, 28), (17699, 17752, 47), (19716, 19761, 27), (19873, 19947, 40), (20053, 20129, 19), (21748, 21770, 33), (23814, 23947, 13), (24211, 24436, 25), (24634, 24947, 3)]
set_option maxHeartbeats 4000000 in
private lemma ok_55 : checkOne 55 50000 1024 1736 10000 1710 10000 P_55 = true := by decide +kernel
private def P_56 : List (ℕ × ℕ × ℕ) := [(2053, 2376, 17), (3053, 3183, 33), (7064, 7095, 1), (8240, 8284, 19), (8383, 8429, 12), (9529, 9564, 2), (9880, 9947, 7), (10053, 10124, 20), (10234, 10299, 29), (12140, 12214, 19), (12339, 12449, 7), (14082, 14101, 21), (14211, 14238, 2), (14333, 14362, 8), (15878, 15947, 13), (16172, 16295, 7), (16437, 16615, 14), (17359, 17456, 12), (19716, 19761, 4), (19873, 19947, 13), (20243, 20294, 8), (21355, 21381, 50), (21476, 21506, 20), (23814, 23947, 1), (24236, 24458, 19), (24634, 24947, 3)]
set_option maxHeartbeats 4000000 in
private lemma ok_56 : checkOne 56 50000 1024 1714 10000 1693 10000 P_56 = true := by decide +kernel
private def P_57 : List (ℕ × ℕ × ℕ) := [(1032, 1545, 1), (2013, 2339, 20), (2993, 3132, 30), (6942, 6971, 50), (8383, 8429, 22), (9880, 9952, 12), (10048, 10124, 24), (10234, 10275, 10), (11947, 11988, 10), (12140, 12214, 9), (12339, 12449, 23), (13012, 13071, 10), (14211, 14238, 40), (15915, 15988, 5), (16172, 16295, 19), (16437, 16615, 14), (16719, 16893, 4), (17031, 17169, 9), (19716, 19761, 21), (20048, 20118, 19), (20243, 20294, 34), (21476, 21506, 47), (23430, 23477, 10), (23852, 23987, 15), (24236, 24458, 17), (24645, 24949, 3)]
set_option maxHeartbeats 4000000 in
private lemma ok_57 : checkOne 57 50000 1024 1723 10000 1704 10000 P_57 = true := by decide +kernel
private def P_58 : List (ℕ × ℕ × ℕ) := [(1013, 1521, 4), (1974, 2302, 16), (2936, 3083, 34), (6942, 6971, 17), (8240, 8284, 20), (8383, 8429, 4), (9720, 9774, 33), (9880, 9952, 36), (10048, 10115, 7), (10762, 10789, 39), (12339, 12449, 14), (12551, 12656, 15), (12776, 12860, 2), (13012, 13071, 17), (15915, 15988, 3), (16172, 16295, 23), (16716, 16893, 14), (17031, 17146, 14), (17642, 17699, 15), (19716, 19761, 14), (19884, 19952, 25), (21476, 21506, 50), (23479, 23535, 21), (23852, 23987, 10), (24260, 24478, 22)]
set_option maxHeartbeats 4000000 in
private lemma ok_58 : checkOne 58 50000 1024 1706 10000 1671 10000 P_58 = true := by decide +kernel
private def P_59 : List (ℕ × ℕ × ℕ) := [(994, 1497, 4), (1937, 2267, 16), (2880, 3036, 40), (6825, 6851, 1), (8240, 8284, 5), (8383, 8421, 16), (9720, 9774, 28), (9880, 9952, 9), (10048, 10115, 6), (10573, 10612, 49), (12140, 12214, 15), (12349, 12453, 8), (12547, 12656, 25), (14211, 14238, 3), (14333, 14362, 41), (16195, 16315, 15), (16716, 16882, 13), (17031, 17146, 18), (17321, 17418, 15), (19884, 19952, 3), (20048, 20118, 26), (20222, 20271, 50), (20420, 20448, 14), (21598, 21622, 32), (23479, 23535, 7), (23887, 24025, 17), (24260, 24478, 9), (24656, 24951, 6)]
set_option maxHeartbeats 4000000 in
private lemma ok_59 : checkOne 59 50000 1024 1727 10000 1682 10000 P_59 = true := by decide +kernel
private def P_60 : List (ℕ × ℕ × ℕ) := [(975, 1475, 6), (1901, 2232, 7), (2827, 2990, 29), (8383, 8421, 12), (9566, 9602, 13), (9720, 9774, 16), (10048, 10115, 1), (10391, 10441, 23), (12162, 12234, 33), (12349, 12453, 21), (13205, 13240, 22), (15949, 16024, 2), (16195, 16315, 8), (16448, 16617, 10), (16716, 16882, 4), (17012, 17146, 11), (17321, 17384, 9), (19737, 19782, 14), (20048, 20118, 28), (20222, 20271, 6), (21598, 21622, 50), (21711, 21731, 27), (23887, 24025, 17), (24656, 24951, 3)]
set_option maxHeartbeats 4000000 in
private lemma ok_60 : checkOne 60 50000 1024 1736 10000 1719 10000 P_60 = true := by decide +kernel

end OMA.P_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2

open OMA.P_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2 in
theorem OMA.solution : OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1.H2 := by
  intro M h0 h1
  by_cases h_34_47 : M ≤ 47
  ·
    by_cases h_34_40 : M ≤ 40
    ·
      by_cases h_34_37 : M ≤ 37
      ·
        by_cases h_34_35 : M ≤ 35
        ·
          by_cases h_34_34 : M ≤ 34
          ·
            have hM : M = 34 := by omega
            subst hM
            exact checkOne_sound ok_34
          ·
            have hM : M = 35 := by omega
            subst hM
            exact checkOne_sound ok_35
        ·
          by_cases h_36_36 : M ≤ 36
          ·
            have hM : M = 36 := by omega
            subst hM
            exact checkOne_sound ok_36
          ·
            have hM : M = 37 := by omega
            subst hM
            exact checkOne_sound ok_37
      ·
        by_cases h_38_39 : M ≤ 39
        ·
          by_cases h_38_38 : M ≤ 38
          ·
            have hM : M = 38 := by omega
            subst hM
            exact checkOne_sound ok_38
          ·
            have hM : M = 39 := by omega
            subst hM
            exact checkOne_sound ok_39
        ·
          have hM : M = 40 := by omega
          subst hM
          exact checkOne_sound ok_40
    ·
      by_cases h_41_44 : M ≤ 44
      ·
        by_cases h_41_42 : M ≤ 42
        ·
          by_cases h_41_41 : M ≤ 41
          ·
            have hM : M = 41 := by omega
            subst hM
            exact checkOne_sound ok_41
          ·
            have hM : M = 42 := by omega
            subst hM
            exact checkOne_sound ok_42
        ·
          by_cases h_43_43 : M ≤ 43
          ·
            have hM : M = 43 := by omega
            subst hM
            exact checkOne_sound ok_43
          ·
            have hM : M = 44 := by omega
            subst hM
            exact checkOne_sound ok_44
      ·
        by_cases h_45_46 : M ≤ 46
        ·
          by_cases h_45_45 : M ≤ 45
          ·
            have hM : M = 45 := by omega
            subst hM
            exact checkOne_sound ok_45
          ·
            have hM : M = 46 := by omega
            subst hM
            exact checkOne_sound ok_46
        ·
          have hM : M = 47 := by omega
          subst hM
          exact checkOne_sound ok_47
  ·
    by_cases h_48_54 : M ≤ 54
    ·
      by_cases h_48_51 : M ≤ 51
      ·
        by_cases h_48_49 : M ≤ 49
        ·
          by_cases h_48_48 : M ≤ 48
          ·
            have hM : M = 48 := by omega
            subst hM
            exact checkOne_sound ok_48
          ·
            have hM : M = 49 := by omega
            subst hM
            exact checkOne_sound ok_49
        ·
          by_cases h_50_50 : M ≤ 50
          ·
            have hM : M = 50 := by omega
            subst hM
            exact checkOne_sound ok_50
          ·
            have hM : M = 51 := by omega
            subst hM
            exact checkOne_sound ok_51
      ·
        by_cases h_52_53 : M ≤ 53
        ·
          by_cases h_52_52 : M ≤ 52
          ·
            have hM : M = 52 := by omega
            subst hM
            exact checkOne_sound ok_52
          ·
            have hM : M = 53 := by omega
            subst hM
            exact checkOne_sound ok_53
        ·
          have hM : M = 54 := by omega
          subst hM
          exact checkOne_sound ok_54
    ·
      by_cases h_55_57 : M ≤ 57
      ·
        by_cases h_55_56 : M ≤ 56
        ·
          by_cases h_55_55 : M ≤ 55
          ·
            have hM : M = 55 := by omega
            subst hM
            exact checkOne_sound ok_55
          ·
            have hM : M = 56 := by omega
            subst hM
            exact checkOne_sound ok_56
        ·
          have hM : M = 57 := by omega
          subst hM
          exact checkOne_sound ok_57
      ·
        by_cases h_58_59 : M ≤ 59
        ·
          by_cases h_58_58 : M ≤ 58
          ·
            have hM : M = 58 := by omega
            subst hM
            exact checkOne_sound ok_58
          ·
            have hM : M = 59 := by omega
            subst hM
            exact checkOne_sound ok_59
        ·
          have hM : M = 60 := by omega
          subst hM
          exact checkOne_sound ok_60
