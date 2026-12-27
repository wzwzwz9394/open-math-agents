import OMAReductions.R_Erdos686_erdos_686_variants_twenty_five_R2

private theorem next_choose_at_most_double {k b : ℕ} (hk : 0 < k) (h : 2*k ≤ b) :
    b.choose k ≤ 2 * (b-1).choose k := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hc : u.choose v ≤ u.choose (v+1) := by
    apply Nat.le_of_mul_le_mul_right (c := v+1) _ (by omega)
    rw [Nat.choose_succ_right_eq]
    exact Nat.mul_le_mul_left _ (by omega)
  simpa only [Nat.succ_sub_one, Nat.choose_succ_succ] using (show u.choose v + u.choose (v+1) ≤ 2 * u.choose (v+1) by omega)

private theorem scaled_choose {q a k : ℕ} (hq : 0 < q) (hk : 0 < k) (ha : k ≤ a) :
    q * a.choose k ≤ (q*a).choose k := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  have hscale : t+1 ≤ q*(t+1) := Nat.le_mul_of_pos_left _ hq
  obtain ⟨u,hu⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q*(t+1) ≠ 0)
  have ht : t ≤ u := by omega
  have hm := Nat.mul_le_mul_left (q*(t+1)) (Nat.choose_le_choose j ht)
  rw [Nat.mul_assoc, Nat.add_one_mul_choose_eq, hu, Nat.add_one_mul_choose_eq] at hm
  rw [hu]
  exact Nat.le_of_mul_le_mul_right (by simpa only [Nat.mul_assoc] using hm) (by omega)

private theorem crossing_iff {q a k : ℕ} (hq : 0 < q) (hk : 0 < k) (ha : k ≤ a) :
    let D := q * a.choose k
    let b := sInf {j : ℕ | D ≤ j.choose k}
    b ≤ q*a ∧ ((∃ j, a+k ≤ j ∧ j.choose k = D) ↔
      (a+k-1).choose k < D ∧ D ∣ b.choose k) := by
  let D := q * a.choose k
  let S := {j : ℕ | D ≤ j.choose k}
  let b := sInf S
  change b ≤ q*a ∧ ((∃ j, a+k ≤ j ∧ j.choose k = D) ↔ (a+k-1).choose k < D ∧ D ∣ b.choose k)
  have cap : q*a ∈ S := scaled_choose hq hk ha
  have hb : D ≤ b.choose k := Nat.sInf_mem ⟨q*a,cap⟩
  have below (j : ℕ) (hj : j < b) : j.choose k < D := by
    by_contra! h
    exact hj.not_ge (Nat.sInf_le (s := S) h)
  refine ⟨Nat.sInf_le cap, ?_⟩
  constructor
  · rintro ⟨j,hj,eq⟩
    have jb : b ≤ j := Nat.sInf_le (s := S) eq.ge
    have ej : b.choose k = D := le_antisymm ((Nat.choose_le_choose k jb).trans eq.le) hb
    have positive : 0 < (j-1).choose (k-1) := Nat.choose_pos (by omega)
    have step : (j-1).choose k < j.choose k := by
      conv_rhs => rw [show j=(j-1)+1 by omega, Nat.choose_succ_left _ _ hk]
      omega
    refine ⟨(Nat.choose_le_choose k (show a+k-1 ≤ j-1 by omega)).trans_lt (step.trans_eq eq), ?_⟩
    rw [ej]
  · rintro ⟨hcut,hd⟩
    have sep : a+k ≤ b := by
      by_contra! h
      exact hcut.not_ge (hb.trans (Nat.choose_le_choose k (by omega)))
    have hprev := below (b-1) (by omega)
    have up := next_choose_at_most_double hk (show 2*k ≤ b by omega)
    have lt2 : b.choose k < D*2 := by omega
    obtain ⟨r,hr⟩ := hd
    have hp : 0 < D := Nat.mul_pos hq (Nat.choose_pos ha)
    have hr1 : r = 1 := by
      rw [hr] at lt2 hb
      have hl := Nat.lt_of_mul_lt_mul_left lt2
      have hne : r ≠ 0 := by intro e; simp [e] at hb; omega
      omega
    exact ⟨b, sep, by simpa [hr1] using hr⟩

private theorem crossing_carries {q a k : ℕ} (hq : 0 < q) (hk : 0 < k) (ha : k ≤ a) :
    let D := q * a.choose k
    let b := sInf {j : ℕ | D ≤ j.choose k}
    let carries := fun (n p : ℕ) => ((Finset.Ico 1 (Nat.log p n + 1)).filter
      (fun i => p^i ≤ k % p^i + (n-k) % p^i)).card
    b ≤ q*a ∧ ((∃ j, a+k ≤ j ∧ j.choose k = D) ↔ (a+k-1).choose k < D ∧
      ∀ p ∈ D.primeFactors, q.factorization p + carries a p ≤ carries b p) := by
  let D := q * a.choose k
  let S := {j : ℕ | D ≤ j.choose k}
  let b := sInf S
  let C := fun (n p : ℕ) => ((Finset.Ico 1 (Nat.log p n + 1)).filter
    (fun i => p^i ≤ k % p^i + (n-k) % p^i)).card
  change b ≤ q*a ∧ ((∃ j, a+k ≤ j ∧ j.choose k = D) ↔ (a+k-1).choose k < D ∧
    ∀ p ∈ D.primeFactors, q.factorization p + C a p ≤ C b p)
  have posD : 0 < D := Nat.mul_pos hq (Nat.choose_pos ha)
  have cap : q*a ∈ S := scaled_choose hq hk ha
  have hb : D ≤ b.choose k := Nat.sInf_mem ⟨q*a,cap⟩
  have posB := posD.trans_le hb
  have hkb : k ≤ b := Nat.choose_ne_zero_iff.mp posB.ne'
  have K {p n : ℕ} (hp : p.Prime) (hkn : k ≤ n) : (n.choose k).factorization p = C n p :=
    Nat.factorization_choose hp hkn (Nat.lt_succ_self _)
  have mulval (p : ℕ) : D.factorization p = q.factorization p + (a.choose k).factorization p := by
    simp only [D, Nat.factorization_mul hq.ne' (Nat.choose_pos ha).ne', Finsupp.add_apply]
  obtain ⟨bound,iff⟩ := crossing_iff hq hk ha
  refine ⟨bound, iff.trans (and_congr_right fun _ => ?_)⟩
  rw [← Nat.factorization_le_iff_dvd posD.ne' posB.ne']
  constructor
  · intro h p hp
    have prime := Nat.prime_of_mem_primeFactors hp
    simpa only [mulval, K prime ha, K prime hkb] using h p
  · intro h p
    by_cases hp : p ∈ D.primeFactors
    · have prime := Nat.prime_of_mem_primeFactors hp
      simpa only [mulval, K prime ha, K prime hkb] using h p hp
    · have hz : D.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
      rw [hz]
      exact Nat.zero_le _

theorem OMA.solution : OMA.R_Erdos686_erdos_686_variants_twenty_five_R2.H1 := by
  intro q k a hq hk ha
  exact crossing_carries hq hk ha
