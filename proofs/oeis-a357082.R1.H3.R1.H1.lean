import OMAReductions.R_oeis_a357082_R1_H3_R1

-- Credit: @amp2600
-- For the reduction of @qtyan0721, using its before lemma and the sInf argument in main.
open OMA.S_oeis_a357082 OMA.R_oeis_a357082_R1_H3_R1 List

/-- A bounded candidate with d at the front and d at the end of its sum with x. -/
private lemma bookends (d : ℕ) (hd : 0 < d) :
    ∃ K : ℕ, ∀ x : ℕ, ∃ m : ℕ, 0 < m ∧ m < K ∧
      bin d <:+: bin m ∧ bin d <:+: bin (x + m) := by
  let l := (Nat.digits 2 d).length
  let B := 2 ^ l
  have hB : d < B := Nat.lt_base_pow_length_digits (by decide)
  refine ⟨B * 2 + B * 2 * d, fun x => ?_⟩
  let r := B + d - x % B
  have hx := Nat.mod_lt x (show 0 < B by omega)
  have hr : r < B * 2 := by dsimp [r]; omega
  have hr0 : 0 < r := by dsimp [r]; omega
  let m := r + B * 2 * d
  have hm : 0 < m := by dsimp [m]; omega
  refine ⟨m, hm, by dsimp [m]; omega, ?_, ?_⟩
  · have hl : (Nat.digits 2 r).length ≤ l + 1 :=
      (Nat.digits_length_le_iff (by decide : 1 < 2) r).mpr (by rw [pow_succ]; exact hr)
    have he := Nat.digits_append_zeroes_append_digits (n := r)
      (k := l + 1 - (Nat.digits 2 r).length) (by decide : 1 < 2) hd
    rw [Nat.add_sub_cancel' hl, pow_succ] at he
    unfold bin
    rw [if_neg hd.ne', if_neg hm.ne']
    change _ <:+: (Nat.digits 2 (r + 2 ^ l * 2 * d)).reverse
    rw [← he, reverse_append]
    exact infix_append_left
  · have he : x + m = d + B * (x / B + 1 + 2 * d) := by
      have hx' := Nat.mod_add_div x B
      dsimp only [m, r]
      rw [mul_add, mul_add, mul_one, ← mul_assoc B 2 d]
      omega
    unfold bin
    rw [if_neg hd.ne', if_neg (show x + m ≠ 0 by omega), he]
    change _ <:+: (Nat.digits 2 (d + 2 ^ (Nat.digits 2 d).length * _)).reverse
    rw [← Nat.digits_append_digits (by decide : 0 < 2), reverse_append]
    exact infix_append_right

theorem OMA.solution : OMA.R_oeis_a357082_R1_H3_R1.H1 := by
  intro d hd
  by_contra miss
  obtain ⟨K, bound⟩ := bookends d hd
  have step (i : ℕ) : a (i+1) ∉ pre (i+1) ∧ a (i+1) < K := by
    obtain ⟨m, hm, hK, front, back⟩ := bound (a i)
    let S : Set ℕ := {z | 0 < z ∧ z ∉ pre (i+1) ∧
      ¬ bin (a i + z) <:+: (pre (i+1)).flatMap bin}
    have mem : m ∈ S := by
      refine ⟨hm, ?_, fun h => miss ⟨i, back.trans h⟩⟩
      intro h
      obtain ⟨j, _, rfl⟩ := before.mp h
      apply miss
      refine ⟨j, front.trans ?_⟩
      rw [show pre (j+1) = pre j ++ [a j] from rfl, flatMap_append, flatMap_singleton]
      exact infix_append_right
    have p : pre (i+1) = pre i ++ [a i] := rfl
    have ne : pre (i+1) ≠ [] := by simp [p]
    have last : (pre (i+1)).getLastD 0 = a i := by rw [p, getLastD_concat]
    have e : a (i+1) = sInf S := by
      unfold a OMA.S_oeis_a357082.next
      rw [if_neg ne, last]
    rw [e]
    exact ⟨(Nat.sInf_mem (show S.Nonempty from ⟨m, mem⟩)).2.1,
      lt_of_le_of_lt (Nat.sInf_le mem) hK⟩
  let f : ℕ → Fin K := fun i => ⟨a (i+1), (step i).2⟩
  apply not_injective_infinite_finite f
  intro i j hij
  have e : a (i+1) = a (j+1) := congrArg Fin.val hij
  rcases lt_trichotomy i j with h | h | h
  · exact ((step j).1 (before.mpr ⟨i+1, by omega, e⟩)).elim
  · exact h
  · exact ((step i).1 (before.mpr ⟨j+1, by omega, e.symm⟩)).elim
