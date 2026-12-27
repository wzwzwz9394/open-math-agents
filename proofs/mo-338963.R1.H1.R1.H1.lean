import OMAReductions.R_mo_338963_R1_H1_R1

namespace OMA.MO338963Fin300

open Finset

private def lhsVal (n k j : ℕ) : ℕ :=
  (k - 1) * n * (∏ t ∈ Finset.Icc (k + 1) j, t)

private def rhsVal (n k j : ℕ) : ℕ :=
  (n - 1) * (n - k) * (∏ t ∈ Finset.Icc (k + 2) j, (n - t))

private lemma lhsVal_base (n k : ℕ) :
    lhsVal n k (k + 2) = (k - 1) * n * (k + 1) * (k + 2) := by
  unfold lhsVal
  rw [Finset.prod_Icc_succ_top (by omega : k + 1 ≤ k + 2), Finset.Icc_self, Finset.prod_singleton]
  ring

private lemma rhsVal_base (n k : ℕ) :
    rhsVal n k (k + 2) = (n - 1) * (n - k) * (n - (k + 2)) := by
  unfold rhsVal
  rw [Finset.Icc_self, Finset.prod_singleton]

private lemma lhsVal_succ {n k j : ℕ} (hj : k + 2 ≤ j) :
    lhsVal n k (j + 1) = lhsVal n k j * (j + 1) := by
  unfold lhsVal
  rw [Finset.prod_Icc_succ_top (by omega : k + 1 ≤ j + 1)]
  ring

private lemma rhsVal_succ {n k j : ℕ} (hj : k + 2 ≤ j) :
    rhsVal n k (j + 1) = rhsVal n k j * (n - (j + 1)) := by
  unfold rhsVal
  rw [Finset.prod_Icc_succ_top (by omega : k + 2 ≤ j + 1)]
  ring

private lemma lhs_lt_rhs_mono {n k j₀ : ℕ} (hj₀ : k + 2 ≤ j₀)
    (hlt : lhsVal n k j₀ < rhsVal n k j₀) :
    ∀ j, j₀ ≤ j → 2 * j ≤ n - 1 → lhsVal n k j < rhsVal n k j := by
  intro j hge hjn
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases hEq : j₀ = j + 1
    · subst hEq; exact hlt
    · have hj_ge : j₀ ≤ j := by omega
      have hkj : k + 2 ≤ j := le_trans hj₀ hj_ge
      have hprev := ih hj_ge (by omega)
      rw [lhsVal_succ hkj, rhsVal_succ hkj]
      have hstep : j + 1 < n - (j + 1) := by omega
      have hpos : 0 < n - (j + 1) := by omega
      calc
        lhsVal n k j * (j + 1) ≤ lhsVal n k j * (n - (j + 1)) :=
          Nat.mul_le_mul_left _ hstep.le
        _ < rhsVal n k j * (n - (j + 1)) :=
          Nat.mul_lt_mul_of_pos_right hprev hpos

private def walkJ (n j lhs rhs : ℕ) : ℕ → Bool
  | 0 => decide (lhs ≠ rhs)
  | fuel + 1 =>
    if lhs < rhs then true
    else if rhs < lhs then
      let j' := j + 1
      let lhs' := lhs * j'
      let rhs' := rhs * (n - j')
      if lhs' < rhs' then true
      else walkJ n j' lhs' rhs' fuel
    else false

private lemma walkJ_sound {n k : ℕ} :
    ∀ (fuel j₀ : ℕ), k + 2 ≤ j₀ → 2 * (j₀ + fuel) ≤ n - 1 →
    walkJ n j₀ (lhsVal n k j₀) (rhsVal n k j₀) fuel = true →
    ∀ j, j₀ ≤ j → j ≤ j₀ + fuel → lhsVal n k j ≠ rhsVal n k j
  | 0, j₀, _, _, hwalk, j, hlo, hhi => by
    have hj : j = j₀ := by omega
    subst hj
    simp only [walkJ, decide_eq_true_eq] at hwalk
    exact hwalk
  | fuel + 1, j₀, hj₀, hbound, hwalk, j, hlo, hhi => by
    unfold walkJ at hwalk
    split at hwalk
    · next hlt =>
      exact (lhs_lt_rhs_mono hj₀ hlt j hlo (by omega)).ne
    · split at hwalk
      · next hgt =>
        by_cases hEq : j = j₀
        · subst hEq; omega
        · have hge1 : j₀ + 1 ≤ j := by omega
          dsimp only at hwalk
          rw [← lhsVal_succ hj₀, ← rhsVal_succ hj₀] at hwalk
          split at hwalk
          · next hlt1 =>
            exact (lhs_lt_rhs_mono (by omega) hlt1 j hge1 (by omega)).ne
          · exact walkJ_sound fuel (j₀ + 1) (by omega) (by omega) hwalk j hge1 (by omega)
      · cases hwalk

private def checkNK (n k : ℕ) : Bool :=
  let jmax := (n - 1) / 2
  if jmax < k + 2 then true
  else
    let lhs0 := (k - 1) * n * (k + 1) * (k + 2)
    let rhs0 := (n - 1) * (n - k) * (n - (k + 2))
    walkJ n (k + 2) lhs0 rhs0 (jmax - (k + 2))

private def checkN (n : ℕ) : Bool :=
  let jmax := (n - 1) / 2
  (List.range jmax).all fun k =>
    if k < 3 then true else checkNK n k

private def checkRange (lo len : ℕ) : Bool :=
  (List.range len).all fun idx => checkN (lo + idx)

private lemma checkRange_sound {lo len : ℕ} (h : checkRange lo len = true)
    {n k j : ℕ} (hlo : lo ≤ n) (hhi : n < lo + len)
    (hk : 3 ≤ k) (hkj : k + 2 ≤ j) (hjn : 2 * j ≤ n - 1) :
    lhsVal n k j ≠ rhsVal n k j := by
  have hN := List.all_eq_true.mp h (n - lo) (List.mem_range.mpr (by omega))
  have hneq : lo + (n - lo) = n := by omega
  rw [hneq] at hN
  unfold checkN at hN
  have hK := List.all_eq_true.mp hN k (List.mem_range.mpr (by omega))
  have hk3 : ¬ k < 3 := by omega
  rw [if_neg hk3] at hK
  unfold checkNK at hK
  dsimp only at hK
  have hjmax : ¬ (n - 1) / 2 < k + 2 := by omega
  rw [if_neg hjmax] at hK
  rw [← lhsVal_base n k, ← rhsVal_base n k] at hK
  exact walkJ_sound ((n - 1) / 2 - (k + 2)) (k + 2) (le_refl _) (by omega) hK j hkj (by omega)

private lemma ok_1 : checkRange 8 72 = true := by decide
private lemma ok_2 : checkRange 80 45 = true := by decide
private lemma ok_3 : checkRange 125 35 = true := by decide
private lemma ok_4 : checkRange 160 30 = true := by decide
private lemma ok_5 : checkRange 190 25 = true := by decide
private lemma ok_6 : checkRange 215 23 = true := by decide
private lemma ok_7 : checkRange 238 22 = true := by decide
private lemma ok_8 : checkRange 260 20 = true := by decide
private lemma ok_9 : checkRange 280 21 = true := by decide

end OMA.MO338963Fin300

theorem OMA.solution : OMA.R_mo_338963_R1_H1_R1.H1 := by
  intro n k j hn300 hn8 _ hk3 hkj hjn
  change OMA.MO338963Fin300.lhsVal n k j ≠ OMA.MO338963Fin300.rhsVal n k j
  by_cases h1 : n < 80
  · exact OMA.MO338963Fin300.checkRange_sound OMA.MO338963Fin300.ok_1 hn8 h1 hk3 hkj hjn
  by_cases h2 : n < 125
  · exact OMA.MO338963Fin300.checkRange_sound OMA.MO338963Fin300.ok_2 (by omega) h2 hk3 hkj hjn
  by_cases h3 : n < 160
  · exact OMA.MO338963Fin300.checkRange_sound OMA.MO338963Fin300.ok_3 (by omega) h3 hk3 hkj hjn
  by_cases h4 : n < 190
  · exact OMA.MO338963Fin300.checkRange_sound OMA.MO338963Fin300.ok_4 (by omega) h4 hk3 hkj hjn
  by_cases h5 : n < 215
  · exact OMA.MO338963Fin300.checkRange_sound OMA.MO338963Fin300.ok_5 (by omega) h5 hk3 hkj hjn
  by_cases h6 : n < 238
  · exact OMA.MO338963Fin300.checkRange_sound OMA.MO338963Fin300.ok_6 (by omega) h6 hk3 hkj hjn
  by_cases h7 : n < 260
  · exact OMA.MO338963Fin300.checkRange_sound OMA.MO338963Fin300.ok_7 (by omega) h7 hk3 hkj hjn
  by_cases h8 : n < 280
  · exact OMA.MO338963Fin300.checkRange_sound OMA.MO338963Fin300.ok_8 (by omega) h8 hk3 hkj hjn
  exact OMA.MO338963Fin300.checkRange_sound OMA.MO338963Fin300.ok_9 (by omega) (by omega) hk3 hkj hjn
