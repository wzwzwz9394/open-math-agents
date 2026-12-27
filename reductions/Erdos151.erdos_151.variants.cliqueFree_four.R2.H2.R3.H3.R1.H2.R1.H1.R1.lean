import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R3_H3_R1_H2_R1

-- Reduction Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R3.H3.R1.H2.R1.H1.R1 of step Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R3.H3.R1.H2.R1.H1
-- Credit: @ThatServerGuy

/-!
# Three ranges for the small thresholds

The order-sixty witness bounds H by twelve through that order.
The first part covers both that range and the small thresholds
without any clique restriction. For the thirteenth threshold,
a charge estimate works on all graphs above order 61. Order 61
uses the four-clique hypothesis to handle the equality case.
-/

namespace OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R3_H3_R1_H2_R1_H1_R1

def H1 : Prop := ∀ (n : ℕ), n ≤ 60 ∨ Erdos151.H n ≤ 12 →
    ∀ G : SimpleGraph (Fin n), G.cliqueTransversalNumber ≤ n - Erdos151.H n

def H2 : Prop := ∀ (n : ℕ), 62 ≤ n → Erdos151.H n = 13 →
    ∀ G : SimpleGraph (Fin n), G.cliqueTransversalNumber ≤ n - Erdos151.H n

def H3 : Prop := ∀ (n : ℕ), n = 61 → Erdos151.H n = 13 →
    ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 →
      G.cliqueTransversalNumber ≤ n - Erdos151.H n

theorem main : H1 → H2 → H3 → OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R3_H3_R1_H2_R1.H1 := by
  intro small large middle n _low high G four _deg _edge _b _sum _color _pair _ind _ramsey
  by_cases lo : n ≤ 60 ∨ Erdos151.H n ≤ 12
  · exact small n lo G
  have h : Erdos151.H n = 13 := by omega
  by_cases eq : n = 61
  · exact middle n eq h G four
  exact large n (by omega) h G

end OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R3_H3_R1_H2_R1_H1_R1
