import OMAReductions.R_oeis_a140601_R2

theorem oma_leaf_oeis_a140601_R2_H1 : ∀ p r x e : ℕ, p.Prime →
    let j := Nat.log p x
    let c := ((Finset.Icc 1 j).filter fun i =>
      p^i ≤ r % p^i + x % p^i).card
    let q := p^(j + (e-c))
    (e ≤ c ∨ q ≤ r % q + x) → e ≤ ((r+x).choose x).factorization p := by
  intro p r x e hp j c q h
  have hp1 := hp.one_lt
  set b := Nat.log p (r + x) + 1 with hb
  rw [Nat.factorization_choose' hp (show Nat.log p (r + x) < b by omega)]
  have hjb : j < b := by
    have := Nat.log_mono_right (b := p) (show x ≤ r + x by omega)
    omega
  have hsub1 : (Finset.Icc 1 j).filter (fun i => p^i ≤ r % p^i + x % p^i) ⊆
      (Finset.Ico 1 b).filter (fun i => p^i ≤ x % p^i + r % p^i) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at hi ⊢
    exact ⟨⟨hi.1.1, by omega⟩, by omega⟩
  by_cases hec : e ≤ c
  · exact hec.trans (Finset.card_le_card hsub1)
  have hq : q ≤ r % q + x := h.resolve_left hec
  set J := j + (e - c) with hJ
  have hxl : x < p ^ (j + 1) := Nat.lt_pow_succ_log_self hp1 x
  have hsub2 : Finset.Ioc j J ⊆
      (Finset.Ico 1 b).filter (fun i => p^i ≤ x % p^i + r % p^i) := by
    intro i hi
    rw [Finset.mem_Ioc] at hi
    have hxi : x % p ^ i = x := Nat.mod_eq_of_lt (lt_of_lt_of_le hxl
      (Nat.pow_le_pow_right (by omega) (by omega)))
    have hqi : q = p ^ i * p ^ (J - i) := by
      show p ^ (j + (e - c)) = _
      rw [← pow_add, show i + (J - i) = j + (e - c) by omega]
    set m := r % q with hm
    have hmm : m % p ^ i = r % p ^ i := by
      rw [hm, Nat.mod_mod_of_dvd r (Dvd.intro _ hqi.symm)]
    have hdm := Nat.div_add_mod m (p ^ i)
    have hmq : m < q := Nat.mod_lt r (by positivity)
    have hlt : m / p ^ i < p ^ (J - i) := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), mul_comm, ← hqi]
      exact hmq
    have h3 : p ^ i * (m / p ^ i + 1) ≤ p ^ i * p ^ (J - i) :=
      Nat.mul_le_mul_left _ hlt
    rw [mul_add, mul_one, ← hqi] at h3
    rw [hmm] at hdm
    have key : p ^ i ≤ r % p ^ i + x := by omega
    have hrm : r % p ^ i ≤ r := Nat.mod_le r _
    have hib : i ≤ Nat.log p (r + x) := Nat.le_log_of_pow_le hp1 (by omega)
    simp only [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [hxi]
    omega
  have hdisj : Disjoint ((Finset.Icc 1 j).filter (fun i => p^i ≤ r % p^i + x % p^i))
      (Finset.Ioc j J) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at h1 h2
    omega
  have hcard := Finset.card_le_card (Finset.union_subset hsub1 hsub2)
  rw [Finset.card_union_of_disjoint hdisj, Nat.card_Ioc] at hcard
  change c + (J - j) ≤ _ at hcard
  omega
theorem OMA.solution : OMA.R_oeis_a140601_R2.H1 := by
  unfold OMA.R_oeis_a140601_R2.H1
  exact oma_leaf_oeis_a140601_R2_H1
