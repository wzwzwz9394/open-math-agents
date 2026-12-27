import OMAReductions.R_oeis_a317190_R1_H1_R1

-- Credit: @thematthewdunlop-cpu

/-!
For value zero, the idea that the kth point with r>c lies on the
kth positive diagonal is Lemma 3 of Ho, Greedy queens and the golden
ratio, arXiv:2609.31336. For positive values, inspecting just the cell
immediately above a point gives a comparison with smaller values.
-/

open Finset OMA.S_oeis_a317190 OMA.R_oeis_a317190_R1
open scoped Classical

namespace QueenGap

private lemma climb (U : ℕ → ℕ → ℕ) {v c K : ℕ}
    (h : ∀ i < v, U i c ≤ U (i+1) c + K) {u : ℕ} (hu : u < v) :
    U u c + u*(K+1) + 1 ≤ U v c + v*(K+1) := by
  have hs (i : ℕ) (hi : i < v) :
      U i c + i*(K+1) + 1 ≤ U (i+1) c + (i+1)*(K+1) := by
    rw [Nat.succ_mul]
    have := h i hi
    omega
  suffices ∀ j, u+1 ≤ j → j ≤ v → U u c + u*(K+1) + 1 ≤ U j c + j*(K+1) from
    this v hu le_rfl
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => exact fun _ => hs u hu
  | succ j _ ih =>
    intro hv
    have := ih (by omega)
    have := hs j hv
    omega

private lemma predecessor {a : ℕ → ℕ → ℕ}
    (ha : ∀ r c, IsLeast {w : ℕ | ¬ Forbidden a r c w} (a r c))
    {r c v : ℕ} (hr : c+1 < r) (he : a r c = v) :
    a (r-1) c < v ∨ ∃ s j : ℕ, j < c ∧ j < s ∧ r-c ≤ s-j+1 ∧ a s j = v := by
  by_cases hb : Forbidden a (r-1) c v
  · right
    rcases hb with ⟨s, hs, hv⟩ | ⟨j, hj, hv⟩ | ⟨d, hd, h₁, h₂, hv⟩ | ⟨d, hd, hdc, hv⟩
    · have := col_inj ha (hv.trans he.symm)
      omega
    · exact ⟨r-1, j, hj, by omega, by omega, hv⟩
    · exact ⟨r-1-d, c-d, by omega, by omega, by omega, hv⟩
    · exact ⟨r-1+d, c-d, by omega, by omega, by omega, hv⟩
  · left
    refine lt_of_le_of_ne ((ha (r-1) c).2 hb) ?_
    intro h
    have := col_inj ha (h.trans he.symm)
    omega

end QueenGap

open QueenGap

theorem OMA.solution : OMA.R_oeis_a317190_R1_H1_R1.H1 := by
  intro a ha
  let S (i x : ℕ) := (range (x+1)).filter (fun j => ∃ r > j, a r j = i)
  let U (i x : ℕ) := (S i x).card
  change ∀ v t K : ℕ, (∀ i < v, ∀ x ≤ t, U i x ≤ U (i+1) x + K) →
    ∀ r c : ℕ, c ≤ t → c < r → a r c = v → r-c ≤ U v c + v*(K+1)
  intro v t K
  induction v using Nat.strong_induction_on with
  | h v ih =>
    intro h r c
    induction c using Nat.strong_induction_on generalizing r with
    | h c jc =>
      intro hc hr he
      have mem : c ∈ S v c :=
        mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_self _), r, hr, he⟩
      by_cases hnear : r ≤ c+1
      · have hpos : 0 < U v c := card_pos.mpr ⟨c, mem⟩
        omega
      rcases predecessor ha (by omega : c+1 < r) he with hsmall | ⟨s, j, hj, hjs, hs, hev⟩
      · have hprev := ih _ hsmall (fun i hi => h i (hi.trans hsmall)) (r-1) c hc
          (by omega) rfl
        have := climb U (fun i hi => h i hi c hc) hsmall
        omega
      · have hprev := jc j hj s (by omega) hjs hev
        have hlt : U v j < U v c := by
          apply card_lt_card
          constructor
          · exact filter_subset_filter _ (range_mono (by omega))
          · intro hsub
            have := mem_range.mp (mem_filter.mp (hsub mem)).1
            omega
        omega
