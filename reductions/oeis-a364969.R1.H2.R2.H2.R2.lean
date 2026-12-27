import OMAReductions.R_oeis_a364969_R1_H2_R2

/-!
A rank test for OEIS A364969.

Write C(t,x) for the multiplicity of x in the first t entries and
M(t) for the maximum multiplicity. Chasing even lookups back to an odd
rank or the seed bounds each term up to t by M(t). Applying this twice
bounds the lookup a(a(t)) by M(M(t)).

H1 compares nested prefix counts to a threshold. H2 is a rank
coverage problem. The first seven positive labels already occur twice
by 31 and the first ten by 73. For higher ranks use the even visits
to 1 and 2 and their distinct odd successors, an observation also
used in @ZedingZhang's PR #251203. Here the bound on lookups needs
no first-discovery test, no parity split on a(t) and no linear bound
on labels. Neither step assumes that 2 is a mode.
-/

namespace OMA.R_oeis_a364969_R1_H2_R2_H2_R2

open OMA.S_oeis_a364969
open OMA.R_oeis_a364969_R1_H2_R2

theorem rank_bound (s : ℕ) (hs : 1 ≤ s) (u : ℕ) (hu : s ≤ u) :
    ∃ x : ℕ, a s ≤ (pre u).count x := by
  induction s using Nat.strong_induction_on generalizing u with
  | h s ih =>
    have mono (x : ℕ) : Monotone (fun i => (pre i).count x) := by
      apply monotone_nat_of_le_succ
      intro i
      change (pre i).count x ≤ (pre (i + 1)).count x
      rw [cnt_succ]
      omega
    by_cases h : s = 1
    · subst s
      refine ⟨a 1, ?_⟩
      have hpos : 0 < (pre u).count (a 1) := List.count_pos_iff.mpr (mem_pre le_rfl hu)
      exact a_one.le.trans hpos
    obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
    have hm : 1 ≤ m := by omega
    by_cases he : (m + 1) % 2 = 0
    · obtain ⟨hl, hh⟩ := bounds m hm
      rw [even_step hm he hl hh]
      exact ih (a m) (by omega) hl u (by omega)
    · rw [odd_step hm he]
      exact ⟨a m, mono (a m) (show m ≤ u by omega)⟩

def H1 : Prop :=
  ∀ t : ℕ, 31 ≤ t → t % 2 ≠ 0 → ∀ x y : ℕ,
    (pre ((pre t).count x)).count y ≤
      (if t < 73 then 7 else min ((pre t).count 1) ((pre t).count 2))

def H2 : Prop :=
  ∀ t : ℕ, 31 ≤ t → t % 2 ≠ 0 →
    (∀ i : ℕ, 31 < i → i ≤ t → a i = 2 → i % 2 = 0) →
    ∀ z : ℕ, 1 ≤ z →
      z ≤ (if t < 73 then 7 else min ((pre t).count 1) ((pre t).count 2)) →
      2 ≤ (pre t).count z

theorem main : H1 → H2 → OMA.R_oeis_a364969_R1_H2_R2.H2 := by
  intro nested cover n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn ho
    obtain ⟨t, rfl⟩ : ∃ t, n = t + 2 := ⟨n - 2, by omega⟩
    have ht : 31 ≤ t := by omega
    have odd : t % 2 ≠ 0 := by omega
    have past : ∀ i : ℕ, 31 < i → i ≤ t → a i = 2 → i % 2 = 0 := by
      intro i hi hit hv
      by_contra hi'
      exact ih i (by omega) hi hi' hv
    obtain ⟨hl, hh⟩ := bounds t (by omega)
    obtain ⟨x, hx⟩ := rank_bound t (by omega) t le_rfl
    obtain ⟨y, hy⟩ := rank_bound (a t) hl _ hx
    have hz := cover t ht odd past (a (a t)) (bounds (a t) hl).1
      (hy.trans (nested t ht odd x y))
    have he := even_step (m := t) (by omega) (by omega) hl hh
    rw [odd_step (m := t + 1) (by omega) ho, cnt_succ, if_pos rfl, he]
    omega

end OMA.R_oeis_a364969_R1_H2_R2_H2_R2
