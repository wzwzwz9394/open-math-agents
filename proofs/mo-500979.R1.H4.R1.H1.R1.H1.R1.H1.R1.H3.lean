import OMAReductions.R_mo_500979_R1_H4_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open MeasureTheory Set
open scoped ENNReal

namespace OMA.P_mo_500979_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3

noncomputable section

private def prefixCut {X : Type*} (E : Set X) (b : X → ℕ → ℕ) (n : ℕ) (v : ℕ → ℕ) : Set X :=
  {x ∈ E | ∀ r < n, b x r ≤ v r}

private theorem uniformPrefix {X : Type*} [MeasurableSpace X] (m : Measure X) [IsFiniteMeasure m]
    (E : Set X) (hm : m E ≠ 0) (b : X → ℕ → ℕ) :
    ∃ (v : ℕ → ℕ) (δ : ℝ≥0∞), δ ≠ 0 ∧ ∀ n, δ ≤ m (prefixCut E b (n + 1) v) := by
  classical
  let d := (m E).toReal
  have hd : 0 < d := ENNReal.toReal_pos hm (measure_ne_top _ _)
  let a (n : ℕ) := d / 2 + d / ((n : ℝ) + 4)
  have hpos n : 0 < a n := by dsimp [a]; positivity
  have hstep n : a (n + 1) < a n := by
    unfold a
    gcongr
    linarith
  have hcut (n : ℕ) (v : ℕ → ℕ) :
      (⋃ k : ℕ, prefixCut E b (n + 1) (Function.update v n k)) = prefixCut E b n v := by
    ext x
    constructor
    · intro hx
      obtain ⟨k, hx, hb⟩ := mem_iUnion.mp hx
      exact ⟨hx, fun r hr ↦ by
        simpa [Function.update_of_ne (Nat.ne_of_lt hr)] using hb r (Nat.lt_succ_of_lt hr)⟩
    · rintro ⟨hx, hb⟩
      refine mem_iUnion.mpr ⟨b x n, hx, fun r hr ↦ ?_⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hr) with rfl | hlt
      · simp
      · simpa [Function.update_of_ne (Nat.ne_of_lt hlt)] using hb r hlt
  have hmono n (v : ℕ → ℕ) :
      Monotone (fun k : ℕ ↦ prefixCut E b (n + 1) (Function.update v n k)) := by
    intro i j hij x hx
    refine ⟨hx.1, fun r hr ↦ (hx.2 r hr).trans ?_⟩
    by_cases he : r = n
    · subst r
      simpa using hij
    · simp [Function.update_of_ne he]
  have hex (n : ℕ) (v : ℕ → ℕ) (hv : ENNReal.ofReal (a n) < m (prefixCut E b n v)) :
      ∃ k, ENNReal.ofReal (a (n + 1)) < m (prefixCut E b (n + 1) (Function.update v n k)) := by
    have hlt : ENNReal.ofReal (a (n + 1)) < m (prefixCut E b n v) :=
      (ENNReal.ofReal_le_ofReal (hstep n).le).trans_lt hv
    rw [← hcut n v, (hmono n v).measure_iUnion, lt_iSup_iff] at hlt
    exact hlt
  have hstart : ENNReal.ofReal (a 0) < m (prefixCut E b 0 (fun _ ↦ 0)) := by
    have he : prefixCut E b 0 (fun _ ↦ 0) = E := by ext x; simp [prefixCut]
    rw [he, ← ENNReal.ofReal_toReal (measure_ne_top m E), ENNReal.ofReal_lt_ofReal_iff hd]
    norm_num [a]
    linarith
  let step (n : ℕ) (p : {v : ℕ → ℕ // ENNReal.ofReal (a n) < m (prefixCut E b n v)}) :
      {v : ℕ → ℕ // ENNReal.ofReal (a (n + 1)) < m (prefixCut E b (n + 1) v)} :=
    ⟨Function.update p.val n (hex n p.val p.property).choose,
      (hex n p.val p.property).choose_spec⟩
  let s (n : ℕ) : {v : ℕ → ℕ // ENNReal.ofReal (a n) < m (prefixCut E b n v)} :=
    Nat.rec ⟨fun _ ↦ 0, hstart⟩ step n
  have hagree (n r : ℕ) (hr : r < n) : (s n).val r = (s (r + 1)).val r := by
    induction n with
    | zero => omega
    | succ n ih =>
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hr) with rfl | hlt
      · rfl
      · change Function.update (s n).val n (hex n (s n).val (s n).property).choose r = _
        rw [Function.update_of_ne (Nat.ne_of_lt hlt)]
        exact ih hlt
  let v (r : ℕ) := (s (r + 1)).val r
  refine ⟨v, ENNReal.ofReal (d / 2), by positivity, fun n ↦ ?_⟩
  have hsub : prefixCut E b (n + 1) (s (n + 1)).val ⊆ prefixCut E b (n + 1) v := by
    intro x hx
    refine ⟨hx.1, fun r hr ↦ ?_⟩
    change b x r ≤ (s (r + 1)).val r
    rw [← hagree (n + 1) r hr]
    exact hx.2 r hr
  have hle : d / 2 ≤ a (n + 1) := by
    dsimp [a]
    exact le_add_of_nonneg_right (by positivity)
  exact (ENNReal.ofReal_le_ofReal hle).trans ((s (n + 1)).property.le.trans (measure_mono hsub))

end

theorem commonBounds : OMA.R_mo_500979_R1_H4_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro m _ E hE b
  exact uniformPrefix m E hE b

end OMA.P_mo_500979_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3

theorem OMA.solution : OMA.R_mo_500979_R1_H4_R1_H1_R1_H1_R1_H1_R1.H3 :=
  OMA.P_mo_500979_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3.commonBounds
