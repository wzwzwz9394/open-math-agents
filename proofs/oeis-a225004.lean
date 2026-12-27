import OMAStatements.S_oeis_a225004

open Nat Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a225004.main := by
  rintro n hn _ ⟨⟨⟨k, rfl⟩, hm, hcard⟩, _⟩
  have hk0 : k ≠ 0 := by rintro rfl; simp at hm
  have hn0 : n ≠ 0 := by omega
  rw [sq]; refine mul_dvd_mul_left n ?_
  by_contra hkn
  rw [← factorization_prime_le_iff_dvd hk0 hn0] at hkn
  push Not at hkn
  obtain ⟨p, hp, hlt⟩ := hkn
  set q := p ^ (n.factorization p + 1)
  have hpk : q ∣ k := (hp.pow_dvd_iff_le_factorization hk0).2 hlt
  have hpn : ¬ q ∣ n := by rw [hp.pow_dvd_iff_le_factorization hn0]; omega
  have hsub : n.divisors ∪ n.divisors.image (· * q) ⊆ (n * k).divisors := fun d hd => by
    simp only [mem_union, mem_image] at hd
    refine mem_divisors.2 ⟨?_, mul_ne_zero hn0 hk0⟩
    rcases hd with hd | ⟨d', hd', rfl⟩
    · exact (dvd_of_mem_divisors hd).mul_right k
    · exact mul_dvd_mul (dvd_of_mem_divisors hd') hpk
  have hdisj : Disjoint n.divisors (n.divisors.image (· * q)) :=
    disjoint_left.2 fun d hd h2 => by
      obtain ⟨d', -, rfl⟩ := mem_image.1 h2
      exact hpn ((dvd_mul_left q d').trans (dvd_of_mem_divisors hd))
  have hc := card_le_card hsub
  rw [card_union_of_disjoint hdisj,
    card_image_of_injective _ (mul_left_injective₀ (pow_ne_zero _ hp.ne_zero))] at hc
  omega
