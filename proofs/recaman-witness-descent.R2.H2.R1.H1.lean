import OMAReductions.R_recaman_witness_descent_R2_H2_R1

-- Credit: @gaogentleman-beep

/-!
Scan backwards from the final record. At each cut, keep a state containing
every still needed matched rise with height at most four above the suffix
minimum. Its label is twice the outstanding area with a triangular correction.
The 58 states below are certified closed under both transitions in the kernel.
They bound the height above the suffix minimum by two until the lower cutoff.
A separate check on two consecutive descents excludes a lower excursion.
-/

namespace ReverseWalk
abbrev St := ℤ × List (ℤ × ℤ)
def states : List St := [
  (0,[(0, 0)]),
  (0,[(0, 0), (1, 0)]),
  (0,[(0, 0), (1, 0), (2, 0)]),
  (0,[(0, 0), (1, 0), (2, 0), (3, 0)]),
  (1,[(0, 6), (1, 2)]),
  (0,[(0, 0), (1, 0), (2, 0), (3, 0), (4, 0)]),
  (1,[(0, 6), (1, 2), (3, -6)]),
  (0,[(0, 0), (0, 6), (1, 2)]),
  (1,[(0, 6), (1, 2), (3, -6), (4, -10)]),
  (0,[(0, 0), (0, 6), (1, 2), (3, -6)]),
  (0,[(0, 0), (1, 0), (1, 6), (2, 2)]),
  (0,[(0, 0), (0, 6), (1, 2), (3, -6), (4, -10)]),
  (0,[(0, 0), (1, 0), (1, 6), (2, 2), (4, -6)]),
  (0,[(0, 0), (1, 0), (2, 0), (2, 6), (3, 2)]),
  (0,[(0, 0), (1, 0), (2, 0), (3, 0), (3, 6), (4, 2)]),
  (1,[(0, 6), (1, 2), (2, 4), (3, -4)]),
  (0,[(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (4, 6)]),
  (1,[(0, 6), (1, 2), (3, -6), (3, 0), (4, -8)]),
  (0,[(0, 0), (0, 6), (1, 2), (2, 4), (3, -4)]),
  (1,[(0, 6), (1, 2), (3, -6), (4, -10), (4, -4)]),
  (0,[(0, 0), (0, 6), (1, 2), (3, -6), (3, 0), (4, -8)]),
  (2,[(0, 16), (1, 8), (3, -8), (4, -14)]),
  (0,[(0, 0), (1, 0), (1, 6), (2, 2), (3, 4), (4, -4)]),
  (0,[(0, 0), (0, 6), (1, 2), (3, -6), (4, -10), (4, -4)]),
  (0,[(0, 0), (1, 0), (1, 6), (2, 2), (4, -6), (4, 0)]),
  (1,[(0, 16), (1, 0), (1, 8), (3, -8), (4, -14)]),
  (0,[(0, 0), (1, 0), (2, 0), (2, 6), (3, 2), (4, 4)]),
  (0,[(0, 0), (0, 16), (1, 0), (1, 8), (3, -8), (4, -14)]),
  (1,[(0, 6), (1, 2), (2, 4), (3, -4), (4, -6)]),
  (0,[(0, 0), (1, 0), (1, 16), (2, 0), (2, 8), (4, -8)]),
  (0,[(0, 0), (0, 6), (1, 2), (2, 4), (3, -4), (4, -6)]),
  (0,[(0, 0), (1, 0), (2, 0), (2, 16), (3, 0), (3, 8)]),
  (1,[(0, 6), (1, 2), (1, 18), (2, 6), (4, -18)]),
  (0,[(0, 0), (1, 0), (2, 0), (3, 0), (3, 16), (4, 0), (4, 8)]),
  (1,[(0, 6), (1, 2), (2, 14), (3, -6), (3, 2)]),
  (0,[(0, 0), (0, 6), (1, 2), (1, 18), (2, 6), (4, -18)]),
  (0,[(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (4, 16)]),
  (1,[(0, 6), (1, 2), (3, -6), (3, 10), (4, -10), (4, -2)]),
  (0,[(0, 0), (0, 6), (1, 2), (2, 14), (3, -6), (3, 2)]),
  (0,[(0, 0), (1, 0), (1, 6), (2, 2), (2, 18), (3, 6)]),
  (1,[(0, 6), (1, 2), (3, -6), (4, -10), (4, 6)]),
  (0,[(0, 0), (0, 6), (1, 2), (3, -6), (3, 10), (4, -10), (4, -2)]),
  (0,[(0, 0), (1, 0), (1, 6), (2, 2), (3, 14), (4, -6), (4, 2)]),
  (0,[(0, 0), (1, 0), (2, 0), (2, 6), (3, 2), (3, 18), (4, 6)]),
  (0,[(0, 0), (0, 6), (1, 2), (3, -6), (4, -10), (4, 6)]),
  (0,[(0, 0), (1, 0), (1, 6), (2, 2), (4, -6), (4, 10)]),
  (0,[(0, 0), (1, 0), (2, 0), (2, 6), (3, 2), (4, 14)]),
  (0,[(0, 0), (1, 0), (2, 0), (3, 0), (3, 6), (4, 2), (4, 18)]),
  (1,[(0, 6), (1, 2), (2, 4), (3, -4), (3, 12), (4, -4)]),
  (1,[(0, 6), (1, 2), (2, 4), (3, -4), (4, 4)]),
  (1,[(0, 6), (1, 2), (3, -6), (3, 0), (4, -8), (4, 8)]),
  (0,[(0, 0), (0, 6), (1, 2), (2, 4), (3, -4), (3, 12), (4, -4)]),
  (0,[(0, 0), (0, 6), (1, 2), (2, 4), (3, -4), (4, 4)]),
  (0,[(0, 0), (0, 6), (1, 2), (3, -6), (3, 0), (4, -8), (4, 8)]),
  (2,[(0, 16), (1, 8), (3, -8), (4, -14), (4, 2)]),
  (0,[(0, 0), (1, 0), (1, 6), (2, 2), (3, 4), (4, -4), (4, 12)]),
  (1,[(0, 16), (1, 0), (1, 8), (3, -8), (4, -14), (4, 2)]),
  (0,[(0, 0), (0, 16), (1, 0), (1, 8), (3, -8), (4, -14), (4, 2)])
]
end ReverseWalk

namespace ReverseWalk

/-- Add the crossed up-step, rebasing all retained targets if needed. -/
def dn (v : ℤ) (l : List (ℤ × ℤ)) : St :=
  if v = 0 then
    (0, (0,0) :: ((l.filter fun p => decide (p.1 < 4)).map fun p => (p.1+1,p.2)))
  else
    (v-1, (v-1,0) :: l)

def upd (v : ℤ) (p : ℤ × ℤ) : ℤ × ℤ :=
  (p.1, p.2 + (4 * (v+1-p.1) + 2))

def up (v : ℤ) (l : List (ℤ × ℤ)) (q : ℤ × ℤ) : List (ℤ × ℤ) :=
  (l.filter fun p => decide (p ≠ q)).map (upd v)

/-- Order is immaterial. Check both inclusions against a listed representative. -/
private def covers (v : ℤ) (l : List (ℤ × ℤ)) : Bool :=
  states.any fun s =>
    decide (s.1 = v) && (s.2.all (fun p => l.contains p) &&
      l.all (fun p => s.2.contains p))

private lemma covers_sound {v : ℤ} {l : List (ℤ × ℤ)} (h : covers v l = true) :
    ∃ l' : List (ℤ × ℤ), (v,l') ∈ states ∧ ∀ p, p ∈ l' ↔ p ∈ l := by
  obtain ⟨⟨w,l'⟩, hw, hb⟩ := List.any_eq_true.mp h
  obtain ⟨he, hh⟩ := Bool.and_eq_true_iff.mp hb
  have eq : w = v := of_decide_eq_true he
  subst w
  obtain ⟨hf,hg⟩ := Bool.and_eq_true_iff.mp hh
  refine ⟨l', hw, fun p => ⟨?_,?_⟩⟩
  · intro hp
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hf p hp)
  · intro hp
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hg p hp)

private def checkRow (s : St) : Bool :=
  let v := s.1
  let l := s.2
  decide (0 ≤ v ∧ v ≤ 2) &&
    (decide ((v-1,0) ∉ l) &&
      (covers (max 0 (v-1)) (dn v l).2 &&
        l.all fun q =>
          !(decide ((q.1 = v+1 ∨ q.1 = v+2) ∧
              ((upd v q).2 = -2 ∨ (upd v q).2 = -4))) ||
            covers (v+1) (up v l q)))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem rowsChecked : states.all checkRow = true := by
  decide +kernel

theorem good_bound {v : ℤ} {l : List (ℤ × ℤ)} (h : (v,l) ∈ states) :
    0 ≤ v ∧ v ≤ 2 := by
  have hs := List.all_eq_true.mp rowsChecked _ h
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp hs).1

theorem good_down {v : ℤ} {l : List (ℤ × ℤ)} (h : (v,l) ∈ states) :
    ((v-1,0) ∉ l) ∧
    ∃ l' : List (ℤ × ℤ), (max 0 (v-1),l') ∈ states ∧ ∀ p, p ∈ l' ↔ p ∈ (dn v l).2 := by
  have hs := List.all_eq_true.mp rowsChecked _ h
  have hh := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hs).2
  exact ⟨of_decide_eq_true hh.1, covers_sound (Bool.and_eq_true_iff.mp hh.2).1⟩

theorem good_up {v : ℤ} {l : List (ℤ × ℤ)} (h : (v,l) ∈ states)
    {q : ℤ × ℤ} (hq : q ∈ l) (hx : q.1 = v+1 ∨ q.1 = v+2)
    (hz : (upd v q).2 = -2 ∨ (upd v q).2 = -4) :
    ∃ l' : List (ℤ × ℤ), (v+1,l') ∈ states ∧ ∀ p, p ∈ l' ↔ p ∈ up v l q := by
  have hs := List.all_eq_true.mp rowsChecked _ h
  have hh := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hs).2
  have hm := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hh.2).2 q hq
  rcases Bool.or_eq_true_iff.mp hm with bad | hit
  · have he : decide ((q.1 = v+1 ∨ q.1 = v+2) ∧
        ((upd v q).2 = -2 ∨ (upd v q).2 = -4)) = true := decide_eq_true ⟨hx,hz⟩
    exact False.elim (Bool.false_ne_true (congrArg (!·) he.symm |>.trans bad))
  · exact covers_sound hit

end ReverseWalk



namespace ReverseWalk

def wt (u : ℕ → ℤ) (s t : ℕ) : ℤ :=
  2 * (∑ i ∈ Finset.Ico s t, (u i - (u t - 1))) + (u s - u t) * (u s - u t + 1)

lemma wt_self (u : ℕ → ℤ) (s : ℕ) : wt u s s = 0 := by
  simp [wt]

lemma wt_rise {u : ℕ → ℤ} {s t : ℕ} (h : s < t) (hup : u (s+1) = u s + 1) :
    wt u s t = wt u (s+1) t := by
  unfold wt
  rw [Finset.sum_eq_sum_Ico_succ_bot h, hup]
  ring

lemma wt_fall {u : ℕ → ℤ} {s t : ℕ} (h : s < t) (hd : u (s+1) = u s - 1) :
    wt u s t = wt u (s+1) t + (4 * (u s - u t) + 2) := by
  unfold wt
  rw [Finset.sum_eq_sum_Ico_succ_bot h, hd]
  ring

lemma wt_hit {u : ℕ → ℤ} {s t : ℕ} (h : u t = u s ∨ u t = u s + 1)
    (ha : (∑ i ∈ Finset.Ico s t, (u i - (u t - 1)) = -1 ∨
           ∑ i ∈ Finset.Ico s t, (u i - (u t - 1)) = -2)) :
    wt u s t = -2 ∨ wt u s t = -4 := by
  have hz : (u s - u t) * (u s - u t + 1) = 0 := by
    rcases h with h | h <;> rw [h] <;> ring
  unfold wt
  rw [hz, add_zero]
  rcases ha with hsum | hsum <;> rw [hsum] <;> norm_num

end ReverseWalk


namespace ReverseWalk
def Inv (u : ℕ → ℤ) (g : ℕ → ℕ) (B : Finset ℕ) (s : ℕ) (m : ℤ) : Prop :=
  m ≤ u s ∧ (∃ i, s ≤ i ∧ u i = m) ∧
  ∃ l : List (ℤ × ℤ), (u s-m,l) ∈ states ∧
    (∀ d ∈ B, d < s → s ≤ g d → u (g d) ≤ m+4 →
      (u (g d)-m, wt u s (g d)) ∈ l) ∧
    (∀ d ∈ B, ∀ e ∈ B, d < s → e < s → s ≤ g d → s ≤ g e →
      u (g d) ≤ m+4 → u (g d) = u (g e) → wt u s (g d) = wt u s (g e) → d=e)
end ReverseWalk


namespace ReverseWalk

lemma inv_down {u : ℕ → ℤ} {g : ℕ → ℕ} {B : Finset ℕ} {s : ℕ} {m : ℤ}
    (h : Inv u g B (s+1) m) (hs : u (s+1) = u s + 1)
    (hg : Set.InjOn g (B : Set ℕ)) : Inv u g B s (min (u s) m) := by
  obtain ⟨hle, ⟨i, hi, hui⟩, l, hl, hm, hu⟩ := h
  obtain ⟨hfree, l', hl', hmem⟩ := good_down hl
  have hnew : u s - min (u s) m = max 0 (u (s+1) - m - 1) := by omega
  have hstateBound := good_bound hl
  have hsep (d : ℕ) (hd : d ∈ B) (hd' : d < s) (ht : s < g d)
      (he : u (g d) = u s) (hw : wt u s (g d) = 0) : False := by
    have had := hm d hd (by omega) ht (by omega)
    rw [wt_rise ht hs] at hw
    have heq : u (g d) - m = u (s+1) - m - 1 := by omega
    rw [heq, hw] at had
    exact hfree had
  refine ⟨min_le_left _ _, ?_, l', ?_, ?_, ?_⟩
  · by_cases hx : u s ≤ m
    · exact ⟨s, le_rfl, (min_eq_left hx).symm⟩
    · exact ⟨i, by omega, by omega⟩
  · rw [hnew]
    exact hl'
  · intro d hd hd' ht hbd
    apply (hmem _).2
    rcases eq_or_lt_of_le ht with he | he
    · rw [← he, wt_self]
      by_cases hv : u (s+1) - m = 0
      · have hx : u s - min (u s) m = 0 := by omega
        rw [dn, if_pos hv, hx]
        exact List.mem_cons_self
      · have hx : u s - min (u s) m = u (s+1) - m - 1 := by omega
        rw [dn, if_neg hv, hx]
        exact List.mem_cons_self
    · have had := hm d hd (by omega) he (by omega)
      rw [wt_rise he hs]
      by_cases hv : u (s+1) - m = 0
      · rw [dn, if_pos hv]
        apply List.mem_cons_of_mem
        apply List.mem_map.mpr
        refine ⟨(u (g d) - m, wt u (s+1) (g d)), List.mem_filter.mpr ⟨had, ?_⟩, ?_⟩
        · exact decide_eq_true (show u (g d) - m < 4 by omega)
        · exact Prod.ext (show u (g d) - m + 1 = u (g d) - min (u s) m by omega) rfl
      · have hx : min (u s) m = m := by omega
        rw [dn, if_neg hv, hx]
        exact List.mem_cons_of_mem _ had
  · intro d hd e he hd' he' ht ht' hbd heq hw
    rcases eq_or_lt_of_le ht with htd | htd <;> rcases eq_or_lt_of_le ht' with hte | hte
    · exact hg hd he (htd.symm.trans hte)
    · rw [← htd] at heq hw
      rw [wt_self] at hw
      exact (hsep e he he' hte heq.symm hw.symm).elim
    · rw [← hte] at heq hw
      rw [wt_self] at hw
      exact (hsep d hd hd' htd heq hw).elim
    · rw [wt_rise htd hs, wt_rise hte hs] at hw
      exact hu d hd e he (by omega) (by omega) htd hte (by omega) heq hw

end ReverseWalk



namespace ReverseWalk

lemma inv_up {u : ℕ → ℤ} {g : ℕ → ℕ} {B : Finset ℕ} {s : ℕ} {m : ℤ}
    (h : Inv u g B (s+1) m) (hs : u (s+1) = u s - 1) (hb : s ∈ B)
    (ht : s < g s) (hx : u (g s) = u s ∨ u (g s) = u s + 1)
    (hz : wt u s (g s) = -2 ∨ wt u s (g s) = -4)
    (hne : ∀ d ∈ B, d < s → g d ≠ s) : Inv u g B s m := by
  rcases h with ⟨hm, ⟨i, hi, hui⟩, l, hl, hmem, hinj⟩
  have hbound := good_bound hl
  let p (d : ℕ) : ℤ × ℤ := (u (g d) - m, wt u (s+1) (g d))
  have hq : p s ∈ l := hmem s hb (by omega) ht (by omega)
  have hqx : (p s).1 = (u (s+1) - m) + 1 ∨
      (p s).1 = (u (s+1) - m) + 2 := by
    dsimp [p]
    omega
  have hup (d : ℕ) (hd : s < g d) :
      upd (u (s+1) - m) (p d) = (u (g d) - m, wt u s (g d)) := by
    apply Prod.ext
    · rfl
    · dsimp [p, upd]
      rw [wt_fall hd hs]
      omega
  have hqz : (upd (u (s+1) - m) (p s)).2 = -2 ∨
      (upd (u (s+1) - m) (p s)).2 = -4 := by
    rw [hup s ht]
    exact hz
  obtain ⟨l', hl', hiff⟩ := good_up hl hq hqx hqz
  refine ⟨by omega, ⟨i, by omega, hui⟩, l', ?_, ?_, ?_⟩
  · rw [show u s - m = u (s+1) - m + 1 by omega]
    exact hl'
  · intro d hd hds hgd hsmall
    have hgt : s < g d := lt_of_le_of_ne hgd (hne d hd hds).symm
    have hneq : p d ≠ p s := by
      intro he
      have h₁ : u (g d) - m = u (g s) - m := congrArg Prod.fst he
      have h₂ : wt u (s+1) (g d) = wt u (s+1) (g s) := congrArg Prod.snd he
      exact hds.ne (hinj d hd s hb (by omega) (by omega) hgt ht hsmall (by omega) h₂)
    apply (hiff _).mpr
    exact List.mem_map.mpr ⟨p d, List.mem_filter.mpr
      ⟨hmem d hd (by omega) hgt hsmall, decide_eq_true hneq⟩, hup d hgt⟩
  · intro d hd e he hds hes hgd hge hsmall hue hwt
    have hdg : s < g d := lt_of_le_of_ne hgd (hne d hd hds).symm
    have heg : s < g e := lt_of_le_of_ne hge (hne e he hes).symm
    apply hinj d hd e he (by omega) (by omega) hdg heg hsmall hue
    rw [wt_fall hdg hs, wt_fall heg hs, hue] at hwt
    exact add_right_cancel hwt

end ReverseWalk


namespace ReverseWalk

lemma shift {u : ℕ → ℤ} {a : ℤ} {r s t w : ℕ}
    (hw : ∀ i, u (i+1) = u i + 1 ∨ u (i+1) = u i - 1)
    (hrs : r < s) (hst : s ≤ t) (hsw : s ≤ w)
    (hr : u r = a-2) (hl : u (s-1) = a-3) (he : u s = a-2)
    (hb : ∀ i, r ≤ i → i < s → u i ≤ a-1)
    (ht : u t = a) (_hv : u w = a ∨ u w = a+1) :
    ∃ D F : ℤ, 3 ≤ D ∧ 1 ≤ F ∧ (F = 1 → D = 3) ∧ (D = 3 → F = 1) ∧
      wt u s t = wt u r t + 2*D ∧
      wt u s w = wt u r w + 2*D + 4*F*(u w - a) := by
  have par : ∀ i : ℕ, ∃ j : ℤ, (i : ℤ) + u i = u 0 + 2*j := by
    intro i
    induction i with
    | zero => exact ⟨0, by simp⟩
    | succ i ih =>
      obtain ⟨j, hj⟩ := ih
      rcases hw i with hi | hi
      · exact ⟨j+1, by omega⟩
      · exact ⟨j, by omega⟩
  obtain ⟨j, hj⟩ := par r
  obtain ⟨k, hk⟩ := par s
  let F := k-j
  have hF : ((s-r : ℕ) : ℤ) = 2 * F := by dsimp [F]; omega
  have hmid : r + 1 ≤ s - 1 := by omega
  let f : ℕ → ℤ := fun i => a - 1 - u i
  let D := ∑ i ∈ Finset.Ico r s, f i
  have hsplit : (∑ i ∈ Finset.Ico (r+1) s, f i) =
      (∑ i ∈ Finset.Ico (r+1) (s-1), f i) + f (s-1) := by
    simpa only [Nat.sub_add_cancel (show 1 ≤ s by omega)] using
      Finset.sum_Ico_succ_top hmid f
  have hD : D = 3 + ∑ i ∈ Finset.Ico (r+1) (s-1), f i := by
    unfold D
    rw [Finset.sum_eq_sum_Ico_succ_bot hrs, hsplit]
    have hf : f r = 1 := by dsimp [f]; omega
    have hg : f (s-1) = 2 := by dsimp [f]; omega
    omega
  have hpos : 0 ≤ ∑ i ∈ Finset.Ico (r+1) (s-1), f i := by
    refine Finset.sum_nonneg fun i hi => ?_
    obtain ⟨hi₁, hi₂⟩ := Finset.mem_Ico.mp hi
    exact sub_nonneg.mpr (hb i (by omega) (by omega))
  have hwt (v : ℕ) (hv' : s ≤ v) :
      wt u s v = wt u r v + 2*D + 4*F*(u v - a) := by
    have hsum : (∑ i ∈ Finset.Ico r s, (u i - (u v - 1))) =
        -D - 2*F*(u v - a) := by
      calc
        _ = ∑ i ∈ Finset.Ico r s, (-f i - (u v - a)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp [f]
          ring
        _ = _ := by
          rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_const,
            Nat.card_Ico, nsmul_eq_mul, hF]
    unfold wt
    rw [← Finset.sum_Ico_consecutive _ hrs.le hv', hsum, he, hr]
    ring
  refine ⟨D, F, by omega, by omega, ?_, ?_, ?_, hwt w hsw⟩
  · intro h
    rw [show s - 1 = r + 1 by omega, Finset.Ico_self, Finset.sum_empty] at hD
    omega
  · intro h
    by_contra hne
    have hmem : s - 2 ∈ Finset.Ico (r+1) (s-1) :=
      Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hx := hw (s-2)
    rw [show s - 2 + 1 = s - 1 by omega] at hx
    have hf : 1 ≤ f (s-2) := by dsimp [f]; omega
    have hs : f (s-2) ≤ ∑ i ∈ Finset.Ico (r+1) (s-1), f i := by
      refine Finset.single_le_sum (f := f) ?_ hmem
      intro i hi
      obtain ⟨hi₁, hi₂⟩ := Finset.mem_Ico.mp hi
      exact sub_nonneg.mpr (hb i (by omega) (by omega))
    omega
  · simpa only [ht, sub_self, mul_zero, add_zero] using hwt t hst

end ReverseWalk



namespace ReverseWalk

private def borderCheck (h : ℤ) (a b : ℤ × ℤ) : Bool :=
  decide ((h = 0 ∧ a.1 = 2 ∧ 4 ≤ a.2) →
    (b.1 = 2 → a.2 ≠ b.2 → b.2 + 6 ≤ a.2) ∧
    (b.1 = 3 → 14 ≤ b.2 → a.2 = 6 ∧ b.2 = 18))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private lemma borderStates :
    (states.all fun s => s.2.all fun a => s.2.all (borderCheck s.1 a)) = true := by
  decide +kernel

lemma border {l : List (ℤ × ℤ)} (hs : (0,l) ∈ states)
    {z q x D F : ℤ} (hz : (2,z) ∈ l) (hq : (x,q) ∈ l)
    (hne : x = 2 → z ≠ q) (hD : 3 ≤ D) (hF : 1 ≤ F)
    (hp : F = 1 → D = 3) (hp' : D = 3 → F = 1)
    (hZ : z = 2*D ∨ z = 2*D-2)
    (hQ : (x = 2 ∧ (q = 2*D-2 ∨ q = 2*D-4)) ∨
      (x = 3 ∧ (q = 2*D+4*F+4 ∨ q = 2*D+4*F+6))) : False := by
  have h₁ := List.all_eq_true.mp borderStates (0,l) hs
  have h₂ := List.all_eq_true.mp h₁ (2,z) hz
  have h₃ := List.all_eq_true.mp h₂ (x,q) hq
  change borderCheck 0 (2,z) (x,q) = true at h₃
  unfold borderCheck at h₃
  have h := of_decide_eq_true h₃
  change ((0:ℤ) = 0 ∧ (2:ℤ) = 2 ∧ 4 ≤ z) →
    (x = 2 → z ≠ q → q + 6 ≤ z) ∧ (x = 3 → 14 ≤ q → z = 6 ∧ q = 18) at h
  obtain ⟨h₂',h₃'⟩ := h ⟨rfl,rfl,by omega⟩
  rcases hQ with ⟨hx,hq'⟩ | ⟨hx,hq'⟩
  · have := h₂' hx (hne hx)
    omega
  · obtain ⟨hz6,hq18⟩ := h₃' hx (by omega)
    omega

end ReverseWalk


namespace ReverseWalk

lemma suffix {u : ℕ → ℤ} {g : ℕ → ℕ} {B : Finset ℕ} {s n : ℕ} {a : ℤ}
    (hw : ∀ i, u (i+1) = u i + 1 ∨ u (i+1) = u i - 1)
    (hg : Set.InjOn g (B : Set ℕ))
    (hb : ∀ d, d < n → u (d+1) = u d - 1 → a-1 ≤ u d → d ∈ B)
    (hh : ∀ d ∈ B, d < g d ∧ g d ≤ n ∧ u (g d+1) = u (g d)+1 ∧ a ≤ u (g d) ∧
      (u (g d) = u d ∨ u (g d) = u d+1) ∧ (wt u d (g d) = -2 ∨ wt u d (g d) = -4))
    (hs : s ≤ n) (hl : ∀ i, s ≤ i → i ≤ n → a-2 ≤ u i) :
    ∃ m, Inv u g B s m ∧ a-2 ≤ m ∧ ∀ i, s ≤ i → i ≤ n → m ≤ u i := by
  revert hl
  refine Nat.decreasingInduction (motive := fun k _ =>
    (∀ i, k ≤ i → i ≤ n → a-2 ≤ u i) →
      ∃ m, Inv u g B k m ∧ a-2 ≤ m ∧ ∀ i, k ≤ i → i ≤ n → m ≤ u i) ?_ ?_ hs
  · intro k hk ih low
    obtain ⟨m, hm, hma, hmin⟩ := ih fun i hi hin => low i (by omega) hin
    have hka := low k le_rfl (by omega)
    rcases hw k with rise | fall
    · refine ⟨min (u k) m, inv_down hm rise hg, by omega, ?_⟩
      intro i hi hin
      rcases eq_or_lt_of_le hi with h | h
      · rw [← h]
        exact min_le_left _ _
      · exact (min_le_right _ _).trans (hmin i h hin)
    · have hka' := low (k+1) (by omega) hk
      have hB := hb k hk fall (by omega)
      obtain ⟨hlt, _, _, _, he, hz⟩ := hh k hB
      have hne (d : ℕ) (hd : d ∈ B) (_ : d < k) : g d ≠ k := by
        intro eq
        have up := (hh d hd).2.2.1
        rw [eq] at up
        omega
      refine ⟨m, inv_up hm fall hB hlt he hz hne, hma, ?_⟩
      intro i hi hin
      rcases eq_or_lt_of_le hi with h | h
      · rw [← h]
        have := hmin (k+1) le_rfl hk
        omega
      · exact hmin i h hin
  · intro low
    have eqg (d : ℕ) (hd : d ∈ B) (ht : n ≤ g d) : g d = n :=
      le_antisymm (hh d hd).2.1 ht
    refine ⟨u n, ?_, low n le_rfl le_rfl, ?_⟩
    · refine ⟨le_rfl, ⟨n, le_rfl, rfl⟩, [(0,0)], ?_, ?_, ?_⟩
      · rw [sub_self]
        exact List.mem_cons_self
      · intro d hd _ ht _
        rw [eqg d hd ht, sub_self, wt_self]
        exact List.mem_cons_self
      · intro d hd e he _ _ ht ht' _ _ _
        exact hg hd he ((eqg d hd ht).trans (eqg e he ht').symm)
    · intro i hi hin
      exact le_of_eq (congrArg u (le_antisymm hi hin))

end ReverseWalk



namespace ReverseWalk

lemma cuts {u : ℕ → ℤ} {i n : ℕ} {a : ℤ}
    (hw : ∀ i, u (i+1) = u i + 1 ∨ u (i+1) = u i - 1)
    (hin : i < n) (hi : a+1 ≤ u i) (hn : u i ≤ u n)
    (hbad : ¬ ∀ j, i ≤ j → j ≤ n → a-2 ≤ u j) :
    ∃ p s : ℕ, p+2 < s ∧ s ≤ n ∧ u p = a ∧ u (p+1) = a-1 ∧
      u (p+2) = a-2 ∧ u (s-1) = a-3 ∧ u s = a-2 ∧
      (∀ j, p < j → j < s → u j ≤ a-1) ∧
      (∀ j, s ≤ j → j ≤ n → a-2 ≤ u j) := by
  push Not at hbad
  obtain ⟨j, hij, hjn, hj⟩ := hbad
  let S := (Finset.Icc i n).filter (fun k => u k < a-2)
  have hS : S.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hij,hjn⟩,hj⟩⟩
  let r := S.max' hS
  have hr : r ∈ S := S.max'_mem hS
  obtain ⟨hrI, hlow⟩ := Finset.mem_filter.mp hr
  obtain ⟨hir, hrn⟩ := Finset.mem_Icc.mp hrI
  have hrne : r ≠ n := by
    intro he
    rw [he] at hlow
    omega
  have htail : ∀ k, r+1 ≤ k → k ≤ n → a-2 ≤ u k := by
    intro k hk hk'
    by_contra! h
    have hkr : k ≤ r := S.le_max' k (Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega,hk'⟩,h⟩)
    omega
  have hu := htail (r+1) le_rfl (by omega)
  have hrw := hw r
  let P := (Finset.Icc i r).filter (fun k => a ≤ u k)
  have hP : P.Nonempty := ⟨i, Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨le_rfl,hir⟩, by omega⟩⟩
  let p := P.max' hP
  have hp : p ∈ P := P.max'_mem hP
  obtain ⟨hpI, hhigh⟩ := Finset.mem_filter.mp hp
  obtain ⟨hip, hpr⟩ := Finset.mem_Icc.mp hpI
  have hmiddle : ∀ k, p < k → k < r+1 → u k ≤ a-1 := by
    intro k hpk hkr
    by_contra! h
    have hkp : k ≤ p := P.le_max' k (Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩)
    omega
  have hpne : p ≠ r := by
    intro he
    rw [he] at hhigh
    omega
  have hup := hmiddle (p+1) (by omega) (by omega)
  have hpw := hw p
  have hpne' : p+1 ≠ r := by
    intro he
    rw [← he] at hlow
    omega
  have hup' := hmiddle (p+2) (by omega) (by omega)
  have hpw' := hw (p+1)
  rw [show p+1+1 = p+2 by rfl] at hpw'
  refine ⟨p, r+1, by omega, by omega, by omega, by omega, by omega, ?_,
    by omega, hmiddle, htail⟩
  rw [Nat.add_sub_cancel]
  omega

end ReverseWalk

namespace ReverseWalk

set_option maxHeartbeats 1800000 in
theorem complete : OMA.R_recaman_witness_descent_R2_H2_R1.H1 := by
  intro u hw n hmax _ a
  dsimp only
  rintro ⟨g,hg,hg'⟩ i j hij hj hi
  let B := (Finset.range n).filter fun d => u (d+1) = u d-1 ∧ a-1 ≤ u d
  change Set.InjOn g (B : Set ℕ) at hg
  have hb : ∀ d, d<n → u (d+1)=u d-1 → a-1 ≤ u d → d∈B := by
    intro d hd he ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hd,he,ha⟩
  have hh : ∀ d∈B, d<g d ∧ g d ≤ n ∧ u (g d+1) = u (g d)+1 ∧ a ≤ u (g d) ∧
      (u (g d)=u d ∨ u (g d)=u d+1) ∧
      (wt u d (g d)= -2 ∨ wt u d (g d)= -4) := by
    intro d hd
    obtain ⟨ht,hu,hv,ha,hx,hz,_⟩ := hg' d hd
    exact ⟨ht,hu,hv,ha,hx,wt_hit hx hz⟩
  by_cases hlow : ∀ k, i≤k → k≤n → a-2≤u k
  · obtain ⟨m, hm, _, hmin⟩ := suffix hw hg hb hh (show i≤n by omega) hlow
    obtain ⟨_,_,l,hl,_,_⟩ := hm
    have hv := good_bound hl
    have hmin' := hmin j hij (by omega)
    omega
  obtain ⟨p,s,hps,hs,hp,hq,hr,hk,he,hmid,htail⟩ :=
    cuts hw (show i<n by omega) hi (hmax i (by omega)) hlow
  obtain ⟨m, hinv, ham, _⟩ := suffix hw hg hb hh hs htail
  obtain ⟨hms,_,l,hl,hmem,huni⟩ := hinv
  have em : m = a-2 := by omega
  subst m
  rw [show u s - (a-2) = 0 by omega] at hl
  have bp := hb p (by omega) (by omega) (by omega)
  have bq := hb (p+1) (by omega) (by change u (p+2) = u (p+1)-1; omega) (by omega)
  obtain ⟨tp,_,_,ap,xp,zp⟩ := hh p bp
  obtain ⟨tq,_,_,aq,xq,zq⟩ := hh (p+1) bq
  have sp : s ≤ g p := by
    by_contra! hn
    have := hmid _ tp hn
    omega
  have sq : s ≤ g (p+1) := by
    by_contra! hn
    have := hmid (g (p+1)) (by omega) hn
    omega
  have xq' : u (g (p+1)) = a := by omega
  have xp' : u (g p) = a ∨ u (g p) = a+1 := by omega
  obtain ⟨D,F,hD,hF,hD1,hF1,eqQ,eqP⟩ :=
    shift hw hps sq sp hr hk he (fun d h t => hmid d (by omega) t) xq' xp'
  have mq := hmem (p+1) bq (by omega) sq (by omega)
  have mp := hmem p bp (by omega) sp (by omega)
  rw [show u (g (p+1)) - (a-2) = 2 by omega] at mq
  have ne : u (g p) - (a-2) = 2 → wt u s (g (p+1)) ≠ wt u s (g p) := by
    intro ha hz
    have h := huni (p+1) bq p bp (by omega) (by omega) sq sp (by omega) (by omega) hz
    omega
  have e0 := wt_fall tp (show u (p+1) = u p-1 by omega)
  have e1 := wt_fall (show p+1 < g p by omega) (show u (p+2) = u (p+1)-1 by omega)
  have e2 := wt_fall tq (show u (p+2) = u (p+1)-1 by omega)
  rw [show p+1+1 = p+2 by rfl] at e1 e2
  exfalso
  apply border hl mq mp ne hD hF hD1 hF1
  · omega
  · rcases xp' with h | h
    · rw [show u (g p)-a = 0 by omega, mul_zero] at eqP
      left
      omega
    · rw [show u (g p)-a = 1 by omega, mul_one] at eqP
      right
      omega

end ReverseWalk


theorem OMA.solution : OMA.R_recaman_witness_descent_R2_H2_R1.H1 :=
  ReverseWalk.complete
