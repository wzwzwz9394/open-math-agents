import OMAReductions.R_oeis_a372030_R3

-- Proof of oeis-a372030.R3.H2 (well-definedness: positivity and injectivity of A372030).

namespace OMA.P_oeis_a372030_R3_H2

open OMA.S_oeis_a372030

private lemma mem_le_listSum : ∀ {L : List ℕ} {x : ℕ}, x ∈ L → x ≤ L.sum
  | [], _, hx => False.elim (List.not_mem_nil hx)
  | y :: ys, x, hx => by
    simp only [List.mem_cons, List.sum_cons] at hx ⊢
    rcases hx with rfl | hx
    · exact Nat.le_add_right x ys.sum
    · exact Nat.le_trans (mem_le_listSum hx) (Nat.le_add_left ys.sum y)

private lemma choose_spec (L : List ℕ) (n : ℕ) (hy : 0 < L.getD (n - 1) 0) :
    0 < choose L n ∧ choose L n ∉ L ∧ 0 < op (choose L n) (L.getD (n - 1) 0) ∧
      op (choose L n) (L.getD (n - 1) 0) ∉ L ∧
      op (choose L n) (L.getD (n - 1) 0) ≠ choose L n := by
  have hne : {m : ℕ | 0 < m ∧ m ∉ L ∧ 0 < op m (L.getD (n - 1) 0) ∧
      op m (L.getD (n - 1) 0) ∉ L ∧ op m (L.getD (n - 1) 0) ≠ m}.Nonempty := by
    refine ⟨L.sum + 1, Nat.succ_pos _, ?_, ?_, ?_, ?_⟩
    · intro hmem
      have hle := mem_le_listSum hmem
      omega
    · dsimp only [op]
      omega
    · intro hmem
      have hle := mem_le_listSum hmem
      dsimp only [op] at hle
      omega
    · dsimp only [op]
      omega
  exact Nat.sInf_mem hne

private lemma terms_length (k : ℕ) : (terms k).length = 2 * k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (terms k ++ [choose (terms k) (k + 1),
      op (choose (terms k) (k + 1)) ((terms k).getD k 0)]).length = 2 * (k + 1) + 1
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

private lemma terms_nodup_pos (k : ℕ) :
    (terms k).Nodup ∧ ∀ x ∈ terms k, 1 ≤ x := by
  induction k with
  | zero =>
    refine ⟨List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, ?_⟩
    intro x hx
    have hx1 : x = 1 := List.mem_singleton.mp hx
    omega
  | succ k ih =>
    rcases ih with ⟨hnodup, hpos⟩
    have hlen : k < (terms k).length := by
      rw [terms_length]
      omega
    have hmemk : (terms k).getD k 0 ∈ terms k := by
      rw [List.getD_eq_getElem (terms k) 0 hlen]
      exact List.getElem_mem hlen
    have hy : 0 < (terms k).getD ((k + 1) - 1) 0 := by
      have h1 : 1 ≤ (terms k).getD k 0 := hpos _ hmemk
      rw [Nat.add_sub_cancel]
      omega
    have hch := choose_spec (terms k) (k + 1) hy
    rw [Nat.add_sub_cancel] at hch
    rcases hch with ⟨hm0, hm_not, hop0, hop_not, hop_ne⟩
    refine ⟨?_, ?_⟩
    · change (terms k ++ [choose (terms k) (k + 1),
        op (choose (terms k) (k + 1)) ((terms k).getD k 0)]).Nodup
      rw [List.nodup_append]
      refine ⟨hnodup, ?_, ?_⟩
      · exact List.nodup_cons.mpr
          ⟨fun h => hop_ne (List.mem_singleton.mp h).symm,
            List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩⟩
      · intro u hu v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · exact fun h => hm_not (h ▸ hu)
        · exact fun h => hop_not (h ▸ hu)
    · intro x hx
      change x ∈ terms k ++ [choose (terms k) (k + 1),
        op (choose (terms k) (k + 1)) ((terms k).getD k 0)] at hx
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with hx | rfl | rfl
      · exact hpos x hx
      · omega
      · omega

private lemma terms_getD_of_le {k N i : ℕ} (hkN : k ≤ N) (hi : i < (terms k).length) :
    (terms N).getD i 0 = (terms k).getD i 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkN
  clear hkN
  induction d with
  | zero => rfl
  | succ d ih =>
    have hlt : i < (terms (k + d)).length := by
      rw [terms_length]
      rw [terms_length] at hi
      omega
    have hstep : (terms (k + d + 1)).getD i 0 = (terms (k + d)).getD i 0 := by
      change (terms (k + d) ++ [choose (terms (k + d)) (k + d + 1),
        op (choose (terms (k + d)) (k + d + 1)) ((terms (k + d)).getD (k + d) 0)]).getD i 0 =
        (terms (k + d)).getD i 0
      exact List.getD_append (terms (k + d)) _ 0 i hlt
    rw [← Nat.add_assoc, hstep, ih]

theorem solution_proof : OMA.R_oeis_a372030_R3.H2 := by
  constructor
  · intro i hi j hj hij
    have hi1 : 1 ≤ i := hi
    have hj1 : 1 ≤ j := hj
    let N := max i j
    have hiN : i ≤ N := le_max_left i j
    have hjN : j ≤ N := le_max_right i j
    have hilt : i - 1 < (terms i).length := by
      rw [terms_length]
      omega
    have hjlt : j - 1 < (terms j).length := by
      rw [terms_length]
      omega
    have hiNlt : i - 1 < (terms N).length := by
      rw [terms_length]
      omega
    have hjNlt : j - 1 < (terms N).length := by
      rw [terms_length]
      omega
    have heq : (terms N).getD (i - 1) 0 = (terms N).getD (j - 1) 0 := by
      rw [terms_getD_of_le hiN hilt, terms_getD_of_le hjN hjlt]
      exact hij
    have hidx : i - 1 = j - 1 :=
      (List.getD_inj hiNlt hjNlt (terms_nodup_pos N).1).mp heq
    omega
  · intro n hn
    have hnlt : n - 1 < (terms n).length := by
      rw [terms_length]
      omega
    have hmem : a n ∈ terms n := by
      unfold a
      rw [List.getD_eq_getElem (terms n) 0 hnlt]
      exact List.getElem_mem hnlt
    exact (terms_nodup_pos n).2 (a n) hmem

end OMA.P_oeis_a372030_R3_H2

theorem OMA.solution : OMA.R_oeis_a372030_R3.H2 :=
  OMA.P_oeis_a372030_R3_H2.solution_proof
