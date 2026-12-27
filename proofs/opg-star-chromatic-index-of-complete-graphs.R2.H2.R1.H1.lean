import OMAReductions.R_opg_star_chromatic_index_of_complete_graphs_R2_H2_R1

-- Step opg-star-chromatic-index-of-complete-graphs.R2.H2.R1.H1
-- Credit: @brownjasonlee

-- XOR is addition on binary vectors. Equal colors on adjacent edges
-- force the two outer endpoints to agree.
private lemma sameNeighbor {a b c : ℕ} (h : a ^^^ b = b ^^^ c) : a = c := by
  calc
    a = (a ^^^ b) ^^^ b := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    _ = (b ^^^ c) ^^^ b := by rw [h]
    _ = c := by rw [Nat.xor_comm b c, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

-- The sum of the two colors on a two-edge path only sees its endpoints.
private lemma shortcut (a b c : ℕ) : (a ^^^ b) ^^^ (b ^^^ c) = a ^^^ c := by
  rw [Nat.xor_assoc, ← Nat.xor_assoc b b c, Nat.xor_self, Nat.zero_xor]

private lemma closePath {a b c d e : ℕ}
    (h : a ^^^ b = c ^^^ d) (k : b ^^^ c = d ^^^ e) : a = e := by
  apply sameNeighbor (b := c)
  rw [← shortcut a b c, ← shortcut c d e, h, k]

theorem OMA.solution : OMA.R_opg_star_chromatic_index_of_complete_graphs_R2_H2_R1.H1 := by
  classical
  refine ⟨2, 0, by decide, ?_⟩
  intro n hn
  have hpow : 2 ^ (n.log2 + 1) ≤ 2 * n := by
    rw [Nat.pow_succ, Nat.mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.log2_self_le (by omega))
  have bounded (a b : Fin n) : a.val ^^^ b.val < 2 * n :=
    lt_of_lt_of_le (Nat.xor_lt_two_pow (a.isLt.trans Nat.lt_log2_self)
      (b.isLt.trans Nat.lt_log2_self)) hpow
  let col : Sym2 (Fin n) → Fin (2 * n) := fun e =>
    e.lift ⟨fun a b => ⟨a.val ^^^ b.val, bounded a b⟩,
      fun a b => Fin.ext (Nat.xor_comm a.val b.val)⟩
  have readColor {a b u w : Fin n} (h : col s(a,b) = col s(u,w)) :
      a.val ^^^ b.val = u.val ^^^ w.val := congrArg Fin.val h
  refine ⟨col, ?_, ?_⟩
  · intro v hv h
    exact (by decide : (0 : Fin 3) ≠ 2) (hv (Fin.ext (sameNeighbor (readColor h))))
  · intro F
    rw [zero_mul]
    apply le_of_eq
    rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff]
    constructor
    rintro ⟨v, ⟨hv, h, k⟩, _⟩
    exact (by decide : (0 : Fin 5) ≠ 4)
      (hv (Fin.ext (closePath (readColor h) (readColor k))))
