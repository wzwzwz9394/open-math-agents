import OMAReductions.R_Erdos597_erdos_597_variants_baumgartner_R1_H1_R1

open Function Ordinal
open scoped Ordinal

theorem OMA.solution : OMA.R_Erdos597_erdos_597_variants_baumgartner_R1_H1_R1.H2 := by
  classical
  let W := (ω_ 1 : Ordinal.{0}).ToType
  have thin (e : ℕ ↪ W) : ∃ p : ℕ → ℕ, StrictMono (e ∘ p) := by
    obtain ⟨p, h | h⟩ := exists_increasing_or_nonincreasing_subseq (· < ·) e
    · exact ⟨p, fun {i j} hij => h i j hij⟩
    · exfalso
      apply not_strictAnti_of_wellFoundedLT (e ∘ p)
      intro i j hij
      exact lt_of_le_of_ne (le_of_not_gt (h i j hij))
        ((e.injective.comp p.injective).ne hij.ne')
  have shift (k : ℕ) : StrictMono (fun i : ℕ => k+i) := fun _ _ h => Nat.add_lt_add_left h k
  intro f g dis
  obtain ⟨a, ha⟩ := thin f
  obtain ⟨b, hb⟩ := thin g
  by_cases fg : ∀ i, ∃ j, f (a i) < g (b j)
  · by_cases gf : ∀ j, ∃ i, g (b j) < f (a i)
    · choose nextG hG using fg
      choose nextF hF using gf
      let s : ℕ → ℕ := Nat.rec 0 (fun _ k => nextF (nextG k))
      let p := a ∘ s
      let q := b ∘ nextG ∘ s
      have left (i : ℕ) : f (p i) < g (q i) := hG (s i)
      have right (i : ℕ) : g (q i) < f (p (i+1)) := hF (nextG (s i))
      have hp : StrictMono (f ∘ p) :=
        strictMono_nat_of_lt_succ fun i => (left i).trans (right i)
      refine ⟨p, q, hp, strictMono_nat_of_lt_succ (fun i =>
        (right i).trans (left (i+1))), Or.inr (Or.inr ?_)⟩
      intro i j
      constructor
      · intro h
        by_contra! hji
        exact h.not_gt ((right j).trans_le (hp.monotone (Nat.succ_le_of_lt hji)))
      · intro hij
        exact (hp.monotone hij).trans_lt (left j)
    · push Not at gf
      obtain ⟨k, hk⟩ := gf
      refine ⟨a, fun j => b (k+j), ha, hb.comp (shift k), Or.inl ?_⟩
      intro i j
      exact (lt_of_le_of_ne (hk i) (dis _ _)).trans_le (hb.monotone (Nat.le_add_right k j))
  · push Not at fg
    obtain ⟨k, hk⟩ := fg
    refine ⟨fun i => a (k+i), b, ha.comp (shift k), hb, Or.inr (Or.inl ?_)⟩
    intro i j
    exact (lt_of_le_of_ne (hk j) (dis _ _).symm).trans_le (ha.monotone (Nat.le_add_right k i))
