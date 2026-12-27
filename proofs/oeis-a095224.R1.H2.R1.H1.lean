import OMAReductions.R_oeis_a095224_R1_H2_R1
import Mathlib

private lemma coprime_list_prod {p : ℕ} :
    ∀ L : List ℕ, (∀ q ∈ L, Nat.Coprime p q) → Nat.Coprime p L.prod
  | [], _ => Nat.coprime_one_right p
  | q :: qs, h =>
      (h q (by simp)).mul_right (coprime_list_prod qs fun r hr => h r (by simp [hr]))

private lemma sqfree_and_card_of_prod :
    ∀ L : List ℕ, L.Pairwise (· ≠ ·) → (∀ p ∈ L, Nat.Prime p) →
      Squarefree L.prod ∧ L.prod.primeFactors.card = L.length
  | [], _, _ => ⟨squarefree_one, by simp⟩
  | p :: ps, hpw, hall => by
      rw [List.pairwise_cons] at hpw
      have hp : p.Prime := hall p (by simp)
      have hps_prime : ∀ q ∈ ps, q.Prime := fun q hq => hall q (by simp [hq])
      obtain ⟨hsf, hcard⟩ := sqfree_and_card_of_prod ps hpw.2 hps_prime
      have hcop : Nat.Coprime p ps.prod := by
        apply coprime_list_prod
        intro q hq
        exact (hp.coprime_iff_not_dvd).mpr fun hd =>
          hpw.1 q hq ((hps_prime q hq).eq_one_or_self_of_dvd p hd |>.resolve_left hp.ne_one)
      refine ⟨(Nat.squarefree_mul hcop).mpr ⟨hp.squarefree, hsf⟩, ?_⟩
      rw [List.prod_cons, hcop.primeFactors_mul, hp.primeFactors]
      have hnotmem : p ∉ ps.prod.primeFactors := by
        intro hm
        exact (hp.coprime_iff_not_dvd.mp hcop) (Nat.dvd_of_mem_primeFactors hm)
      rw [Finset.singleton_union, Finset.card_insert_of_notMem hnotmem, hcard, List.length_cons]

theorem OMA.solution : OMA.R_oeis_a095224_R1_H2_R1.H1 := by
  intro n hgt hle
  rcases (by omega : n = 5 ∨ n = 6) with rfl | rfl
  · refine ⟨44, ?_, ?_⟩
    · have hf : Nat.fib 44 = 701408733 := by decide
      omega
    · have hf : Nat.fib 44 = [3, 43, 89, 199, 307].prod := by decide
      rw [hf]
      exact sqfree_and_card_of_prod [3, 43, 89, 199, 307] (by decide) (by
        intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num)
  · refine ⟨40, ?_, ?_⟩
    · have hf : Nat.fib 40 = 102334155 := by decide
      omega
    · have hf : Nat.fib 40 = [3, 5, 7, 11, 41, 2161].prod := by decide
      rw [hf]
      exact sqfree_and_card_of_prod [3, 5, 7, 11, 41, 2161] (by decide) (by
        intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
