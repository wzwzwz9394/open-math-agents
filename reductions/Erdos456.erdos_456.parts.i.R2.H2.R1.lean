import OMAReductions.R_Erdos456_erdos_456_parts_i_R2

namespace OMA.R_Erdos456_erdos_456_parts_i_R2_H2_R1

open Nat
open scoped Classical

private lemma cover (N K : ℕ) :
    N ≤ count (fun n ↦ Erdos456.m n < Erdos456.p n) N +
      count (fun n ↦ ¬ ∃ t : ℕ, 0 < t ∧ t ≤ n * K ∧ n ∣ totient t) N +
      ∑ k ∈ Finset.range K, count (fun n ↦ (n * k + 1).Prime) N := by
  induction N with
  | zero => simp
  | succ n ih =>
    simp only [Nat.count_succ, Finset.sum_add_distrib]
    by_cases hw : ∃ t : ℕ, 0 < t ∧ t ≤ n * K ∧ n ∣ totient t
    · obtain ⟨t, ht, hsize, hd⟩ := hw
      by_cases hg : Erdos456.m n < Erdos456.p n
      · rw [if_pos hg]
        omega
      rw [if_neg hg]
      have hn : n ≠ 0 := by intro h; subst n; simp at hsize; omega
      have ne : {q : ℕ | q.Prime ∧ q ≡ 1 [MOD n]}.Nonempty := by
        obtain ⟨q, _, hq, hm⟩ :=
          Nat.forall_exists_prime_gt_and_modEq 0 hn (Nat.coprime_one_left n)
        exact ⟨q, hq, hm⟩
      obtain ⟨hp, hm⟩ : (Erdos456.p n).Prime ∧ Erdos456.p n ≡ 1 [MOD n] :=
        Nat.sInf_mem ne
      have hmt : Erdos456.m n ≤ t := Nat.sInf_le ⟨ht, hd⟩
      obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hp.pos).mp hm.symm
      have he : n * k + 1 = Erdos456.p n := by have := hp.pos; omega
      have hK : k < K := by
        by_contra! h
        have := Nat.mul_le_mul_left n h
        omega
      have hs : 0 < ∑ j ∈ Finset.range K, if (n * j + 1).Prime then 1 else (0 : ℕ) := by
        apply Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
        exact ⟨k, Finset.mem_range.mpr hK, by simp [he, hp]⟩
      omega
    · rw [if_pos hw]
      omega

/-- An averaged upper sieve bound for linear forms. The term k = 0 vanishes.
The expected bound is O(K N / log N) for K up to log N. -/
def H1 : Prop :=
  ∀ M : ℕ, ∃ C : ℕ, 0 < C ∧ ∃ A : ℕ, ∀ N ≥ A,
    M * (∑ k ∈ Finset.range (Nat.log 2 N / C),
      count (fun n ↦ (n * k + 1).Prime) N) ≤ N

/-- Small totient multiples. For any fixed divisor of the logarithmic scale,
almost every n admits a positive witness below the corresponding cutoff. -/
def H2 : Prop :=
  ∀ C : ℕ, 0 < C → ∀ M : ℕ, ∃ B : ℕ, ∀ N ≥ B,
    M * count (fun n ↦ ¬ ∃ t : ℕ, 0 < t ∧ t ≤ n * (Nat.log 2 N / C) ∧
      n ∣ totient t) N ≤ N

theorem main : H1 → H2 → OMA.R_Erdos456_erdos_456_parts_i_R2.H2 := by
  intro sieve small M
  obtain ⟨C, hc, A, ha⟩ := sieve (2 * M)
  obtain ⟨B, hb⟩ := small C hc (2 * M)
  refine ⟨max A B, fun N hN ↦ ?_⟩
  have h := Nat.mul_le_mul_left M (cover N (Nat.log 2 N / C))
  rw [Nat.mul_add, Nat.mul_add] at h
  specialize ha N (by omega)
  specialize hb N (by omega)
  rw [Nat.mul_assoc] at ha hb
  omega

end OMA.R_Erdos456_erdos_456_parts_i_R2_H2_R1
