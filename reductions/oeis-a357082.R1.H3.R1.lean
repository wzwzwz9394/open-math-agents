import OMAReductions.R_oeis_a357082_R1

-- Credit: @qtyan0721 (AI-assisted, OpenAI Codex)
-- A357082 by S. R. Shannon, statement by @jarrettbranch, parent by @eltociear.
-- See also the power-of-two approach of @moussan in PR 335248.
-- We allow arbitrary words, and the cut and witness may differ for every shift.
-- No bound on the first 2^k terms or on the position of 2^k - m is assumed.

namespace OMA.R_oeis_a357082_R1_H3_R1

open OMA.S_oeis_a357082 List

/-- Every positive binary word eventually occurs as a contiguous block. -/
def H1 : Prop :=
  ∀ d : ℕ, 0 < d → ∃ n : ℕ, bin d <:+: (pre (n + 1)).flatMap bin

/-- At arbitrarily late cuts, some visited value shifted by m has an unseen word.
The witness x need not be the last term. No reference to the next choice is needed. -/
def H2 : Prop :=
  ∀ m : ℕ, 0 < m → ∀ b : ℕ, ∃ n : ℕ, b ≤ n ∧
    ∃ x ∈ pre (n + 1), ¬ bin (x + m) <:+: (pre (n + 1)).flatMap bin

lemma before {x n : ℕ} : x ∈ pre n ↔ ∃ i < n, a i = x := by
  induction n with
  | zero => simp [pre]
  | succ n ih =>
    rw [show pre (n+1) = pre n ++ [a n] from rfl, mem_append, mem_singleton, ih]
    constructor
    · rintro (⟨i, hi, e⟩ | rfl)
      · exact ⟨i, by omega, e⟩
      · exact ⟨n, by omega, rfl⟩
    · rintro ⟨i, hi, e⟩
      by_cases h : i = n
      · exact .inr (h ▸ e.symm)
      · exact .inl ⟨i, by omega, e⟩

lemma persists {i n : ℕ} (h : i ≤ n) :
    (pre (i + 1)).flatMap bin <:+: (pre (n + 1)).flatMap bin := by
  induction n, h using Nat.le_induction with
  | base => exact infix_refl _
  | succ n _ ih =>
    rw [show pre (n+1+1) = pre (n+1) ++ [a (n+1)] from rfl, flatMap_append]
    exact ih.trans infix_append_left

/-- For each small successor, only its first occurrence matters. Saturate
the shifted words at all of these predecessors with one common deadline. -/
lemma small_successors (words : H1) (m : ℕ) (hm : 0 < m) (r : ℕ) :
    ∃ b : ℕ, ∀ i : ℕ, a (i+1) ∉ pre (i+1) → a (i+1) < r →
      bin (a i + m) <:+: (pre (b + 1)).flatMap bin := by
  induction r with
  | zero => exact ⟨0, fun _ _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ r ih =>
    obtain ⟨b, hb⟩ := ih
    by_cases h : ∃ j : ℕ, a (j+1) ∉ pre (j+1) ∧ a (j+1) = r
    · obtain ⟨j, hj, ej⟩ := h
      obtain ⟨c, hc⟩ := words (a j + m) (by omega)
      refine ⟨max b c, ?_⟩
      intro i hi hr
      by_cases e : a (i+1) = r
      · have eq : i = j := by
          rcases lt_trichotomy i j with lt | eq | gt
          · exact (hj (before.mpr ⟨i+1, by omega, e.trans ej.symm⟩)).elim
          · exact eq
          · exact (hi (before.mpr ⟨j+1, by omega, ej.trans e.symm⟩)).elim
        subst i
        exact hc.trans (persists (le_max_right b c))
      · exact (hb i hi (by omega)).trans (persists (le_max_left b c))
    · refine ⟨b, ?_⟩
      intro i hi hr
      have ne : a (i+1) ≠ r := fun e => h ⟨i, hi, e⟩
      exact hb i hi (by omega)

theorem main : H1 → H2 → OMA.R_oeis_a357082_R1.H3 := by
  intro words gaps m hm
  by_contra missing
  obtain ⟨b, hb⟩ := small_successors words m hm m
  obtain ⟨n, hn, x, hx, unseen⟩ := gaps m hm b
  obtain ⟨i, hi, rfl⟩ := before.mp hx
  have unused : m ∉ pre (i+1) := by
    intro h
    obtain ⟨j, _, e⟩ := before.mp h
    cases j with
    | zero =>
      have hz : a 0 = 0 := by simp [a, pre, OMA.S_oeis_a357082.next]
      omega
    | succ j => exact missing ⟨j, e⟩
  let S : Set ℕ := {z | 0 < z ∧ z ∉ pre (i+1) ∧
    ¬ bin (a i + z) <:+: (pre (i+1)).flatMap bin}
  have candidate : m ∈ S :=
    ⟨hm, unused, fun h => unseen (h.trans (persists (by omega)))⟩
  have step : a (i+1) = sInf S := by
    have p : pre (i+1) = pre i ++ [a i] := rfl
    have ne : pre (i+1) ≠ [] := by simp [p]
    have last : (pre (i+1)).getLastD 0 = a i := by rw [p, getLastD_concat]
    unfold a OMA.S_oeis_a357082.next
    rw [if_neg ne, last]
  have good : a (i+1) ∈ S := step.symm ▸ Nat.sInf_mem ⟨m, candidate⟩
  have le : a (i+1) ≤ m := step.trans_le (Nat.sInf_le candidate)
  have lt : a (i+1) < m := lt_of_le_of_ne le (fun e => missing ⟨i, e⟩)
  exact unseen ((hb i good.2.1 lt).trans (persists hn))

end OMA.R_oeis_a357082_R1_H3_R1
