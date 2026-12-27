import OMAReductions.R_Erdos567_erdos_567_parts_ii_R2_H2_R1

open Finset
open scoped Classical

private lemma cubeBound (n : ℕ) (hn : 0 < n) :
    ∃ k : ℕ, n ≤ k ^ 3 ∧ k ^ 3 ≤ 8 * n := by
  have ex : ∃ k : ℕ, n ≤ k ^ 3 := ⟨n, Nat.le_self_pow (by decide) n⟩
  refine ⟨Nat.find ex, Nat.find_spec ex, ?_⟩
  generalize hk : Nat.find ex = k
  by_cases h : k ≤ 1
  · have := Nat.pow_le_pow_left h 3
    omega
  have small : (k - 1) ^ 3 < n := lt_of_not_ge (Nat.find_min ex (m := k - 1) (by omega))
  calc
    k ^ 3 ≤ (2 * (k - 1)) ^ 3 := Nat.pow_le_pow_left (by omega) _
    _ ≤ 8 * n := by rw [mul_pow]; exact Nat.mul_le_mul_left 8 small.le

theorem OMA.solution : OMA.R_Erdos567_erdos_567_parts_ii_R2_H2_R1.H1 := by
  refine ⟨2097152, ?_⟩
  intro m N hm hN C free
  have pos : 0 < N := by omega
  obtain ⟨d, hd, hd'⟩ := cubeBound m hm
  obtain ⟨k, hk, hk'⟩ := cubeBound N pos
  let D := 4 * k ^ 2
  let L := fun x => univ.filter (C.Adj x)
  let U := univ.filter fun x => (L x).card ≤ D
  refine ⟨U, d, D, ?_, hd, ?_, ?_⟩
  · let B := univ \ U
    let T := (univ : Finset (Fin N)).powersetCard 3
    let r := fun x (s : Finset (Fin N)) => s ⊆ L x
    have count : B.card * D.choose 3 ≤ T.card * 2 := by
      apply card_mul_le_card_mul r
      · intro x hx
        have high : D ≤ (L x).card := by
          simp [B, U] at hx
          omega
        refine (Nat.choose_le_choose 3 high).trans ?_
        rw [← card_powersetCard]
        apply card_le_card
        intro s hs
        obtain ⟨sub, eq⟩ := mem_powersetCard.mp hs
        exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, eq⟩, sub⟩
      · intro s hs
        by_contra! large
        obtain ⟨w, sub, hw⟩ := exists_subset_card_eq (show 3 ≤ (B.bipartiteBelow r s).card from large)
        have eq := (mem_powersetCard.mp hs).2
        have adj : ∀ i j, C.Adj (w.orderEmbOfFin hw i) (s.orderEmbOfFin eq j) := by
          intro i j
          have h : s ⊆ L (w.orderEmbOfFin hw i) :=
            (mem_filter.mp (sub (w.orderEmbOfFin_mem hw i))).2
          exact (mem_filter.mp (h (s.orderEmbOfFin_mem eq j))).2
        exact free ⟨_, _, (w.orderEmbOfFin hw).injective, (s.orderEmbOfFin eq).injective,
          fun i j => (adj i j).ne, adj⟩
    have tc : T.card = N.choose 3 := by simp [T]
    rw [tc] at count
    have low : 8 * N ^ 2 ≤ D.descFactorial 3 := by
      have kp : 0 < k := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hk; omega
      have sq : 0 < k ^ 2 := by positivity
      calc
        _ ≤ 8 * (k ^ 3) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk _)
        _ = (2 * k ^ 2) ^ 3 := by ring
        _ ≤ (D + 1 - 3) ^ 3 := Nat.pow_le_pow_left (by unfold D; omega) _
        _ ≤ _ := Nat.pow_sub_le_descFactorial D 3
    have bound : (8 * B.card) * N ^ 2 ≤ (2 * N) * N ^ 2 := by
      calc
        _ = B.card * (8 * N ^ 2) := by ring
        _ ≤ B.card * D.descFactorial 3 := Nat.mul_le_mul_left _ low
        _ ≤ 2 * N.descFactorial 3 := by
          simp only [Nat.descFactorial_eq_factorial_mul_choose]
          nlinarith only [Nat.mul_le_mul_left (Nat.factorial 3) count]
        _ ≤ 2 * N ^ 3 := Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _)
        _ = _ := by ring
    have b := Nat.le_of_mul_le_mul_right bound (by positivity)
    have bc : B.card = N - U.card := by simp [B, card_sdiff_of_subset]
    omega
  · apply (Nat.pow_le_pow_iff_left (show (3 : ℕ) ≠ 0 by decide)).mp
    calc
      (4 * (d * D)) ^ 3 = 4096 * d ^ 3 * (k ^ 3) ^ 2 := by unfold D; ring
      _ ≤ 4096 * (8 * m) * (8 * N) ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hd') (Nat.pow_le_pow_left hk' _)
      _ = (2097152 * m) * N ^ 2 := by ring
      _ ≤ N * N ^ 2 := Nat.mul_le_mul_right _ hN
      _ = N ^ 3 := by ring
  · intro x hx
    exact (card_le_card (filter_subset_filter _ (subset_univ U))).trans (mem_filter.mp hx).2
