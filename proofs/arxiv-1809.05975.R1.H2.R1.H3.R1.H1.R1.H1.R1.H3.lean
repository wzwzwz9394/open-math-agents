import OMAReductions.R_arxiv_1809_05975_R1_H2_R1_H3_R1_H1_R1_H1_R1

-- Credit: @damred
-- Start next to an edge with a color missing from the opposite
-- list and proceed greedily. If both inclusions hold, reuse a
-- color at the two nonadjacent vertices A and C.
open Finset

private lemma next_color (B : Finset (Fin 5)) (hb : 2 ≤ B.card) (a : Fin 5) :
    ∃ b ∈ B, a ≠ b := by
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hb
  by_cases e : a = x
  · exact ⟨y, hy, e.symm ▸ hxy⟩
  · exact ⟨x, hx, e⟩

theorem OMA.solution : OMA.R_arxiv_1809_05975_R1_H2_R1_H3_R1_H1_R1_H1_R1.H3 := by
  constructor
  · intro A B ha hb
    obtain ⟨a, ha'⟩ := Finset.card_pos.mp ha
    exact ⟨a, ha', next_color B hb a⟩
  intro A B C D ha hb hc hd
  by_cases h : A ⊆ D
  · by_cases h' : D ⊆ C
    · obtain ⟨a, ha'⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
      obtain ⟨b, hb', hab⟩ := next_color B hb a
      obtain ⟨d, hd', had⟩ := next_color D hd a
      exact ⟨a, ha', b, hb', a, h' (h ha'), d, hd', hab, hab.symm, had, had.symm⟩
    obtain ⟨d, hd', hdc⟩ := Finset.not_subset.mp h'
    obtain ⟨a, ha', hda⟩ := next_color A ha d
    obtain ⟨b, hb', hab⟩ := next_color B hb a
    obtain ⟨c, hc', hbc⟩ := next_color C hc b
    exact ⟨a, ha', b, hb', c, hc', d, hd', hab, hbc, fun e => hdc (e ▸ hc'), hda⟩
  obtain ⟨a, ha', had⟩ := Finset.not_subset.mp h
  obtain ⟨b, hb', hab⟩ := next_color B hb a
  obtain ⟨c, hc', hbc⟩ := next_color C hc b
  obtain ⟨d, hd', hcd⟩ := next_color D hd c
  exact ⟨a, ha', b, hb', c, hc', d, hd', hab, hbc, hcd, fun e => had (e ▸ hd')⟩
