import OMAReductions.R_Erdos667_erdos_667_R1_H2_R1

open Combinatorics.Diagonal Finset

private lemma polynomialRamsey (s m : ℕ) :
    HasRamseyProperty ((m + 1) ^ s) (s + 1) (m + 1) := by
  induction s generalizing m with
  | zero => rw [pow_zero]; exact hasRamseyProperty_one_left (m + 1)
  | succ s ih =>
    induction m with
    | zero => rw [zero_add, one_pow]; exact hasRamseyProperty_one_right (s + 2)
    | succ m hm =>
      refine HasRamseyProperty.mono ?_ (HasRamseyProperty.step (ih (m + 1)) hm
        (Nat.one_le_pow _ _ (by omega)))
      rw [pow_succ, pow_succ, Nat.mul_succ ((m + 1 + 1) ^ s), Nat.add_comm]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ (m + 1)) s)) _

theorem OMA.solution : OMA.R_Erdos667_erdos_667_R1_H2_R1.H1 := by
  classical
  intro p hp
  obtain _ | s := p
  · omega
  refine ⟨2 * s * 2, 2 ^ s, ?_⟩
  rintro n hn m ⟨G, dense, sparse⟩
  have bound : n < (m + 1) ^ s := by
    by_contra! h
    let c := fun e : Finset (Fin n) => decide (G.IsClique (e : Set (Fin n)))
    have pair (x y : Fin n) (hne : x ≠ y) : c {x,y} = true ↔ G.Adj x y := by
      simp [c, hne]
    rcases polynomialRamsey s m c univ (by simpa using h) with
      ⟨S, _, hs, hc⟩ | ⟨S, _, hs, hc⟩
    · obtain ⟨⟨x,y⟩, he⟩ := Finset.card_pos.mp (dense S hs)
      obtain ⟨hxy, lt, adj⟩ := mem_filter.mp he
      obtain ⟨hx, hy⟩ := mem_product.mp hxy
      have hf := hc {x,y} (insert_subset hx (singleton_subset_iff.mpr hy)) (by simp [lt.ne])
      exact Bool.noConfusion (hf.symm.trans ((pair x y lt.ne).mpr adj))
    · obtain ⟨x,hx,y,hy,ne,ha⟩ := sparse S hs
      exact ha ((pair x y ne).mp
        (hc {x,y} (insert_subset hx (singleton_subset_iff.mpr hy)) (by simp [ne])))
  have hm : 2 ≤ m := by
    by_contra! h
    exact bound.not_ge ((Nat.pow_le_pow_left (show m + 1 ≤ 2 by omega) s).trans hn)
  rw [pow_mul, pow_mul]
  exact Nat.pow_lt_pow_left (bound.trans_le (Nat.pow_le_pow_left (by nlinarith) s)) (by decide)
