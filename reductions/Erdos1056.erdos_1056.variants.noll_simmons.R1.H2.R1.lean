import OMAReductions.R_Erdos1056_erdos_1056_variants_noll_simmons_R1

namespace OMA.R_Erdos1056_erdos_1056_variants_noll_simmons_R1_H2_R1

open Finset

/-! The 2m-th moment counts ordered tuples of indices with equal factorial
residue, allowing repetitions. The scale m^m comes from partitions of 2m
positions in which the first m lie in distinct blocks and each remaining
position joins one of them. This is a lower bound on the corresponding
Poisson(1) moment. The arithmetic moment estimate H2 remains conjectural. -/

/-- A finite moment bound for uniformly bounded arrays. -/
def H1 : Prop :=
  ∀ (s : Finset ℕ) (f : ℕ → ℕ → ℕ) (k m : ℕ),
    (∀ p ∈ s, ∀ a ∈ range p, f p a ≤ k) →
    (∑ p ∈ s, ∑ a ∈ range p, (f p a) ^ (2 * m)) ≤
      (∑ p ∈ s, p) * (k ^ 2) ^ m

/-- For each fixed order, a lower bound averaged over a prime cutoff. -/
def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ X : ℕ, 2 < X ∧
    (∑ p ∈ (range X).filter Nat.Prime, p) * m ^ m ≤
      ∑ p ∈ (range X).filter Nat.Prime, ∑ a ∈ range p,
        ((range p).filter (fun n => n.factorial % p = a)).card ^ (2 * m)

theorem main : H1 → H2 → OMA.R_Erdos1056_erdos_1056_variants_noll_simmons_R1.H2 := by
  intro upper lower k hk
  let m := k ^ 2 + 1
  obtain ⟨X, hX, hl⟩ := lower m (Nat.succ_pos _)
  let s := (range X).filter Nat.Prime
  let F := fun p a : ℕ => (range p).filter (fun n => n.factorial % p = a)
  have hex : ∃ p ∈ s, ∃ a ∈ range p, k < (F p a).card := by
    by_contra! h
    have hu := upper s (fun p a => (F p a).card) k m h
    have hs : 0 < ∑ p ∈ s, p :=
      sum_pos' (fun _ _ => Nat.zero_le _) ⟨2, mem_filter.mpr
        ⟨mem_range.mpr hX, Nat.prime_two⟩, by decide⟩
    exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_left
      (Nat.pow_lt_pow_left (show k ^ 2 < m from Nat.lt_succ_self _) (Nat.succ_ne_zero _)) hs))
      (hl.trans hu)
  obtain ⟨p, hp, a, _, ha⟩ := hex
  have prime := (mem_filter.mp hp).2
  obtain ⟨t, ht, hc⟩ := exists_subset_card_eq (show k + 1 ≤ (F p a).card from ha)
  let q := t.orderEmbOfFin hc
  have mem (i : Fin (k + 1)) : q i < p ∧ (q i).factorial % p = a := by
    exact ⟨mem_range.mp (mem_filter.mp (ht (t.orderEmbOfFin_mem hc i))).1,
      (mem_filter.mp (ht (t.orderEmbOfFin_mem hc i))).2⟩
  refine ⟨p, prime, fun i => q i + 1, fun _ _ hij => Nat.succ_lt_succ (q.strictMono hij),
    Nat.succ_pos _, (mem ⟨k, Nat.lt_succ_self k⟩).1, ?_⟩
  intro i
  have hi : i.castSucc < i.castSucc + 1 := by
    rw [Fin.lt_def, Fin.val_add_one_of_lt' (i := i.castSucc) (by simp)]
    exact Nat.lt_succ_self _
  have hq := q.strictMono hi
  apply Nat.ModEq.cancel_left_of_coprime (prime.coprime_factorial_of_lt (mem i.castSucc).1)
  rw [mul_one, ← prod_Ico_id_eq_factorial, prod_Ico_consecutive (fun n => n)
    (Nat.succ_pos _) (Nat.succ_le_succ hq.le), prod_Ico_id_eq_factorial,
    prod_Ico_id_eq_factorial]
  exact (mem _).2.trans (mem _).2.symm

end OMA.R_Erdos1056_erdos_1056_variants_noll_simmons_R1_H2_R1
