import OMAReductions.R_oeis_a166051_R2_H2_R1_H1_R1_H2_R1
-- Credit: @MBimrose, @vavo
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0240310ee77621660ed40d15554208130113d60c/reductions/oeis-a166051.R2.H2.R1.H1.R1.lean

/-!
A short certificate for every k ≡ 13 mod 24 in (1000000,1000300].
In addition to the empty prefix, we can start at k / 6, where the
sum vanishes by the ancestor's quarter_localization theorem. This
avoids large sums. The longest block below has just eighteen terms.
-/
open Finset

namespace JacobiBlocks

def S (k n : ℕ) : ℤ := ∑ i ∈ Icc 1 n, jacobiSym (i:ℤ) k

def block (k m : ℕ) : ℕ → ℤ
  | 0 => 0
  | t+1 => block k m t + jacobiSym ((m+t+1 : ℕ) : ℤ) k

theorem append (k m t : ℕ) : S k (m+t) = S k m + block k m t := by
  induction t with
  | zero => simp [block]
  | succ t ih =>
    have step : S k (m+t+1) = S k (m+t) + jacobiSym ((m+t+1:ℕ):ℤ) k := by
      have hI : Icc 1 (m+t+1) = insert (m+t+1) (Icc 1 (m+t)) := by
        ext i
        simp only [mem_Icc,mem_insert]
        omega
      unfold S
      rw [hI, sum_insert (by simp), add_comm]
    rw [← Nat.add_assoc, step, ih, block, add_assoc]

def Negative (k : ℕ) : Prop :=
  ∃ u : ℕ, 1 ≤ u ∧ u ≤ k / 4 ∧ S k u < 0

theorem forward {k m : ℕ} (hm : S k m = 0) (t : ℕ)
    (hl : 1 ≤ m+t) (hu : m+t ≤ k/4) (h : block k m t < 0) : Negative k :=
  ⟨m+t,hl,hu,by rwa [append,hm,zero_add]⟩

theorem initial {k : ℕ} (t : ℕ)
    (hl : 1 ≤ t) (hu : t ≤ k/4) (h : block k 0 t < 0) : Negative k :=
  forward (m := 0) (by simp [S]) t (by omega) (by omega) h

set_option maxHeartbeats 0 in
theorem interval {k : ℕ} (hl : 1000000 < k) (hu : k ≤ 1000300)
    (hk : k % 24 = 13) (hz : S k (k/6) = 0) : Negative k := by
  have cases : k = 1000021 ∨ k = 1000045 ∨ k = 1000069 ∨ k = 1000093 ∨
      k = 1000117 ∨ k = 1000141 ∨ k = 1000165 ∨ k = 1000189 ∨ k = 1000213 ∨
      k = 1000237 ∨ k = 1000261 ∨ k = 1000285 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact forward hz 1 (by decide) (by decide) (by norm_num [block])
  · exact initial 18 (by decide) (by decide) (by norm_num [block])
  · exact forward hz 1 (by decide) (by decide) (by norm_num [block])
  · exact initial 7 (by decide) (by decide) (by norm_num [block])
  · exact initial 7 (by decide) (by decide) (by norm_num [block])
  · exact forward hz 1 (by decide) (by decide) (by norm_num [block])
  · exact forward hz 2 (by decide) (by decide) (by norm_num [block])
  · exact forward hz 1 (by decide) (by decide) (by norm_num [block])
  · exact forward hz 3 (by decide) (by decide) (by norm_num [block])
  · exact initial 8 (by decide) (by decide) (by norm_num [block])
  · exact forward hz 1 (by decide) (by decide) (by norm_num [block])
  · exact initial 8 (by decide) (by decide) (by norm_num [block])

end JacobiBlocks

theorem JacobiBlocks.range13 {k : ℕ} (hl : 1000000 < k) (hu : k ≤ 1000300)
    (hk : k % 24 = 13) : JacobiBlocks.Negative k :=
  JacobiBlocks.interval hl hu hk
    (OMA.R_oeis_a166051_R2_H2_R1_H1_R1.quarter_localization hk).1

theorem OMA.solution : OMA.R_oeis_a166051_R2_H2_R1_H1_R1_H2_R1.H1 := by
  intro k hl hu _ h _ _ _
  have hk : k % 24 = 13 := by
    simp at h
    omega
  exact JacobiBlocks.range13 hl hu hk
