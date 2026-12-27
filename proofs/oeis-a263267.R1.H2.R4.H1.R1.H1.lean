import OMAReductions.R_oeis_a263267_R1_H2_R4_H1_R1

-- Step oeis-a263267.R1.H2.R4.H1.R1.H1: hypothesis H1 of reduction oeis-a263267.R1.H2.R4.H1.R1
-- Credit: @mattdax
-- H1 := ∀ K : ℕ, K ≤ 300 → ∃ z B : ℕ, K < z ∧     ∀ m : ℕ, B < m → ∃ j ≤ m, A049820^[j] m = z

/-!
The inverse tree is described in https://oeis.org/A263267.
In this bounded case 369 is the least possible cutoff, even when
the common ancestor above 300 is allowed to vary. The upper bound
uses a finite set closed under descent up to the first visit to 302.
The two paths from 369 and 370 give the matching lower bound.

The sibling proof in PR #371252 uses 358 and a cutoff of 399.
The divisor estimate here uses its splitting argument.
-/

namespace DivisorDescent
open Finset OMA.S_oeis_a263267

-- Credit: @Wrosoly
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a263267.R1.H2.R1.H4.R1.H1.lean (via LTS Wiki)
private theorem bound (m : ℕ) (hm : 415 ≤ m) : 370 ≤ A049820 m := by
  have cover : m.divisors ⊆ Icc 1 (m/20) ∪ (Icc 1 19).image (fun q => m/q) := by
    intro d hd
    have hp := Nat.pos_of_mem_divisors hd
    have hdm := Nat.dvd_of_mem_divisors hd
    rcases le_or_gt d (m/20) with hs | hs
    · exact mem_union_left _ (mem_Icc.mpr ⟨hp, hs⟩)
    · have hq : m/d < 20 := (Nat.div_lt_iff_lt_mul hp).mpr (by omega)
      have hpos := Nat.div_pos (Nat.le_of_dvd (by omega : 0 < m) hdm) hp
      exact mem_union_right _ (mem_image.mpr
        ⟨m/d, mem_Icc.mpr ⟨hpos, by omega⟩, Nat.div_div_self hdm (by omega)⟩)
  have hc := (card_le_card cover).trans (card_union_le _ _)
  have hlim : m.divisors.card ≤ m/20 + 19 := by
    simpa using hc.trans (Nat.add_le_add (le_refl _) card_image_le)
  unfold A049820
  omega

/-- Below 370 we retain only the intermediate values visited before 302,
together with 302 itself. -/
private abbrev Good (m : ℕ) : Prop :=
  370 ≤ m ∨ m ∈ [302, 310, 314, 316, 330, 336, 342, 346, 354,
    358, 360, 361, 362, 365, 366, 367, 368]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem window : ∀ i : Fin 415, Good i.val → i.val ≠ 302 →
    Good (A049820 i.val) ∧ A049820 i.val < i.val := by
  decide +kernel

private theorem reaches (m : ℕ) (hm : Good m) :
    ∃ j ≤ m, A049820^[j] m = 302 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases eq : m = 302
    · exact ⟨0, Nat.zero_le _, eq⟩
    have step : Good (A049820 m) ∧ A049820 m < m := by
      by_cases lo : m < 415
      · exact window ⟨m, lo⟩ hm eq
      · exact ⟨Or.inl (bound m (by omega)), OMA.R_oeis_a263267_R1.parent_lt (by omega)⟩
    obtain ⟨j, hj, he⟩ := ih _ step.2 step.1
    exact ⟨j+1, Nat.succ_le_of_lt (hj.trans_lt step.2), by rw [Function.iterate_succ_apply, he]⟩

/-- Certify the part of a descent lying strictly above 300. -/
private def closedPath (s : List ℕ) : Bool :=
  s.all (fun m => decide (A049820 m ≤ 300 ∨ A049820 m ∈ s))

private theorem stays (s : List ℕ) (hc : closedPath s = true)
    {m : ℕ} (hm : m ∈ s) (k : ℕ) : A049820^[k] m ≤ 300 ∨ A049820^[k] m ∈ s := by
  induction k with
  | zero => exact Or.inr hm
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h | h
    · exact Or.inl ((Nat.sub_le _ _).trans h)
    · unfold closedPath at hc
      exact of_decide_eq_true (List.all_eq_true.mp hc _ h)

private theorem sharp : IsLeast {B : ℕ | ∃ z : ℕ, 300 < z ∧
    ∀ m : ℕ, B < m → ∃ j ≤ m, A049820^[j] m = z} 369 := by
  constructor
  · exact ⟨302, by decide, fun m hm => reaches m (Or.inl hm)⟩
  · rintro B ⟨z, hz, hit⟩
    by_contra! lt
    let left := [369, 363, 357, 349, 347, 345, 337, 335, 331, 329, 325, 319, 315, 303]
    let right := [370, 362, 358, 354, 346, 342, 330, 314, 310, 302]
    obtain ⟨i, _, hi⟩ := hit 369 lt
    obtain ⟨j, _, hj⟩ := hit 370 (by omega)
    have hl := stays left (by unfold left; decide +kernel) (show 369 ∈ left by unfold left; decide) i
    have hr := stays right (by unfold right; decide +kernel) (show 370 ∈ right by unfold right; decide) j
    rw [hi] at hl
    rw [hj] at hr
    have sep : left.all (fun x => decide (x ∉ right)) = true := by unfold left right; decide
    exact (of_decide_eq_true (List.all_eq_true.mp sep z (hl.resolve_left hz.not_ge)))
      (hr.resolve_left hz.not_ge)

end DivisorDescent

theorem OMA.solution : OMA.R_oeis_a263267_R1_H2_R4_H1_R1.H1 := by
  intro K hK
  obtain ⟨z, hz, h⟩ := DivisorDescent.sharp.1
  exact ⟨z, 369, hK.trans_lt hz, h⟩
