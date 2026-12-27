import OMAStatements.S_mo_506472

section

open OMA.S_mo_506472
open scoped BigOperators Classical

private lemma sums (n : ℕ) :
    ∑ k ∈ Finset.Ico 1 n, (k : ℚ) = (n : ℚ) * (n - 1) / 2 ∧
    ∑ k ∈ Finset.Ico 1 n, (k : ℚ) ^ 2 = (n : ℚ) * (n - 1) * (2 * n - 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1),
        Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1), ih.1, ih.2]
      push_cast
      constructor <;> ring

private lemma not_dvd_of_coprime_Ico {a c k : ℕ} (hcop : Nat.Coprime a c)
    (hk1 : 1 ≤ k) (hk2 : k < c) : ¬ (c ∣ a * k) := fun hd =>
  absurd (Nat.le_of_dvd hk1 (hcop.symm.dvd_of_dvd_mul_left hd)) (by omega)

private lemma perm_sum {a c : ℕ} (hc : 0 < c) (hcop : Nat.Coprime a c) (g : ℕ → ℚ) :
    ∑ k ∈ Finset.Ico 1 c, g (a * k % c) = ∑ k ∈ Finset.Ico 1 c, g k := by
  refine Finset.sum_bij (fun k _ => a * k % c) ?_ ?_ ?_ fun _ _ => rfl
  · intro k hk
    simp only [Finset.mem_Ico] at hk ⊢
    exact ⟨Nat.pos_of_ne_zero fun h =>
      not_dvd_of_coprime_Ico hcop hk.1 hk.2 (Nat.dvd_of_mod_eq_zero h), Nat.mod_lt _ hc⟩
  · intro k₁ hk₁ k₂ hk₂ h
    exact Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.cancel_left_of_coprime hcop.symm h)
      (Finset.mem_Ico.1 hk₁).2 (Finset.mem_Ico.1 hk₂).2
  · intro j hj
    rw [Finset.mem_Ico] at hj
    obtain ⟨m, hm, h⟩ := Nat.exists_mul_mod_eq_of_coprime j hcop hc.ne'
    rw [Nat.mod_eq_of_lt hj.2] at h
    refine ⟨m, Finset.mem_Ico.2 ⟨Nat.pos_of_ne_zero ?_, hm⟩, h⟩
    rintro rfl
    simp at h
    omega

private lemma sawtooth_div_eq {a c k : ℕ} (hc : 0 < c) (hnd : ¬ (c ∣ a * k)) :
    sawtooth ((a * k : ℚ) / c) = (a * k : ℚ) / c - ((a * k / c : ℕ) : ℚ) - 1 / 2 := by
  have hc_pos : (0 : ℚ) < (c : ℚ) := by exact_mod_cast hc
  have hnot_int : ¬ ∃ n : ℤ, (a * k : ℚ) / c = n := by
    rintro ⟨n, hn⟩
    have hn_mul : ((a * k : ℕ) : ℚ) = (c : ℚ) * (n : ℚ) := by
      push_cast; field_simp at hn; linarith
    exact hnd (Int.natCast_dvd_natCast.1 ⟨n, by exact_mod_cast hn_mul⟩)
  have hfl : ⌊(a * k : ℚ) / c⌋ = ((a * k / c : ℕ) : ℤ) := by
    rw [← Nat.cast_mul]
    exact Rat.floor_natCast_div_natCast (a * k) c
  unfold sawtooth
  rw [if_neg hnot_int, hfl, Int.cast_natCast]

private lemma sawtooth_k_div_eq {c k : ℕ} (hc : 0 < c) (hk1 : 1 ≤ k) (hk2 : k < c) :
    sawtooth ((k : ℚ) / c) = (k : ℚ) / c - 1 / 2 := by
  simpa [Nat.div_eq_of_lt hk2] using
    sawtooth_div_eq hc (not_dvd_of_coprime_Ico (Nat.coprime_one_left c) hk1 hk2)

private lemma sum_floor_eq {a c : ℕ} (hc : 0 < c) (hcop : Nat.Coprime a c) :
    ∑ k ∈ Finset.Ico 1 c, ((a * k / c : ℕ) : ℚ) = (a - 1 : ℚ) * (c - 1) / 2 := by
  have h : ∑ k ∈ Finset.Ico 1 c, (a * k : ℚ) =
      ∑ k ∈ Finset.Ico 1 c, ((c : ℚ) * ((a * k / c : ℕ) : ℚ) + ((a * k % c : ℕ) : ℚ)) :=
    Finset.sum_congr rfl fun k _ => by exact_mod_cast (Nat.div_add_mod (a * k) c).symm
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    perm_sum hc hcop fun x => (x : ℚ), (sums _).1] at h
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 hc.ne') (by linarith)

private lemma dedekindSum_formula {a c : ℕ} (hc : 0 < c) (hcop : Nat.Coprime a c) :
    dedekindSum a c =
      (a : ℚ) * (c - 1) * (2 * c - 1) / (6 * c) -
      (1 / c : ℚ) * (∑ k ∈ Finset.Ico 1 c, (k : ℚ) * ((a * k / c : ℕ) : ℚ)) -
      (c - 1 : ℚ) / 4 := by
  have hc_q : (c : ℚ) ≠ 0 := by exact_mod_cast hc.ne'
  unfold dedekindSum
  have hstep :
      ∀ k ∈ Finset.Ico 1 c,
        sawtooth ((k : ℚ) / c) * sawtooth ((a * k : ℚ) / c) =
        ((a : ℚ) / c ^ 2) * (k : ℚ) ^ 2
        - ((a : ℚ) / (2 * c) + 1 / (2 * c)) * (k : ℚ)
        - (1 / c : ℚ) * ((k : ℚ) * ((a * k / c : ℕ) : ℚ))
        + (1 / 2 : ℚ) * ((a * k / c : ℕ) : ℚ)
        + 1 / 4 := by
    intro k hk
    simp only [Finset.mem_Ico] at hk
    rw [sawtooth_k_div_eq hc hk.1 hk.2,
        sawtooth_div_eq hc (not_dvd_of_coprime_Ico hcop hk.1 hk.2)]
    ring
  rw [Finset.sum_congr rfl hstep]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  rw [(sums c).2, (sums c).1, sum_floor_eq hc hcop, Nat.cast_pred hc]
  field_simp
  ring

private lemma squaring_identity {a c : ℕ} (hc : 0 < c) (hcop : Nat.Coprime a c) :
    2 * (a : ℚ) * (∑ k ∈ Finset.Ico 1 c, (k : ℚ) * ((a * k / c : ℕ) : ℚ)) -
    (c : ℚ) * (∑ k ∈ Finset.Ico 1 c, ((a * k / c : ℕ) : ℚ) ^ 2) =
    ((a : ℚ) ^ 2 - 1) * (c - 1) * (2 * c - 1) / 6 := by
  have h : ∑ k ∈ Finset.Ico 1 c, ((a * k % c : ℕ) : ℚ) ^ 2 =
      ∑ k ∈ Finset.Ico 1 c, ((a : ℚ) ^ 2 * (k : ℚ) ^ 2 -
        2 * (a : ℚ) * c * ((k : ℚ) * ((a * k / c : ℕ) : ℚ)) +
        (c : ℚ) ^ 2 * ((a * k / c : ℕ) : ℚ) ^ 2) :=
    Finset.sum_congr rfl fun k _ => by
      have h0 : ((a * k % c : ℕ) : ℚ) + c * ((a * k / c : ℕ) : ℚ) = a * k := by
        exact_mod_cast Nat.mod_add_div (a * k) c
      rw [eq_sub_of_add_eq h0]
      ring
  rw [perm_sum hc hcop fun x => (x : ℚ) ^ 2, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, (sums _).2] at h
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 hc.ne') (by linear_combination h)

private lemma filter_eq {a c k : ℕ} (hc : 0 < c) (hcop : Nat.Coprime a c) (hk1 : 1 ≤ k)
    (hk2 : k < c) :
    (Finset.Ico 1 a).filter (fun j => c * j < a * k) = Finset.Ico 1 (a * k / c + 1) := by
  ext j
  simp only [Finset.mem_Ico, Finset.mem_filter, Nat.lt_add_one_iff, Nat.le_div_iff_mul_le hc]
  constructor
  · rintro ⟨⟨hj1, _⟩, h⟩
    exact ⟨hj1, by linarith⟩
  · rintro ⟨hj1, h⟩
    have h2 : c * j < a * k := lt_of_le_of_ne (by linarith) fun e => not_dvd_of_coprime_Ico hcop hk1 hk2 ⟨j, e.symm⟩
    exact ⟨⟨hj1, by nlinarith⟩, h2⟩

private lemma sq_sum_eq_rect {a c : ℕ} (hc : 0 < c) (hcop : Nat.Coprime a c) :
    ∑ k ∈ Finset.Ico 1 c, ((a * k / c : ℕ) : ℚ) ^ 2 =
      2 * (∑ p ∈ (Finset.Ico 1 c ×ˢ Finset.Ico 1 a).filter (fun p => c * p.2 < a * p.1), (p.2 : ℚ)) -
      ∑ k ∈ Finset.Ico 1 c, ((a * k / c : ℕ) : ℚ) := by
  rw [Finset.sum_filter, Finset.sum_product, Finset.mul_sum, eq_sub_iff_add_eq,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_Ico] at hk
  rw [← Finset.sum_filter, filter_eq hc hcop hk.1 hk.2, (sums _).1]
  push_cast
  ring

private lemma lin_sum_eq_rect {a c : ℕ} (hc : 0 < c) (hcop : Nat.Coprime a c) :
    ∑ k ∈ Finset.Ico 1 c, (k : ℚ) * ((a * k / c : ℕ) : ℚ) =
      ∑ p ∈ (Finset.Ico 1 a ×ˢ Finset.Ico 1 c).filter (fun p => c * p.1 < a * p.2), (p.2 : ℚ) := by
  rw [Finset.sum_filter, Finset.sum_product_right]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_Ico] at hk
  rw [← Finset.sum_filter, filter_eq hc hcop hk.1 hk.2]
  simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.add_sub_cancel, mul_comm]

theorem OMA.solution : type_of% @OMA.S_mo_506472.main := by
  intro a c ha hc hcop
  have ha_q : (a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
  have hc_q : (c : ℚ) ≠ 0 := by exact_mod_cast hc.ne'
  let R := Finset.Ico 1 c ×ˢ Finset.Ico 1 a
  let R1 := R.filter (fun p => c * p.2 < a * p.1)
  let R2 := R.filter (fun p => a * p.1 < c * p.2)
  have hdisj : Disjoint R1 R2 := Finset.disjoint_filter.2 fun p _ h1 h2 => by omega
  have hunion : R1 ∪ R2 = R := by
    rw [← Finset.filter_or, Finset.filter_true_of_mem]
    intro p hp
    simp only [R, Finset.mem_product, Finset.mem_Ico] at hp
    by_contra h
    exact not_dvd_of_coprime_Ico hcop hp.1.1 hp.1.2 ⟨p.2, by omega⟩
  have hpart2 : ∑ p ∈ R1, (p.2 : ℚ) + ∑ p ∈ R2, (p.2 : ℚ) = (c - 1 : ℚ) * a * (a - 1) / 2 := by
    rw [← Finset.sum_union hdisj, hunion, Finset.sum_product]
    simp only [(sums a).1, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_pred hc]
    ring
  have hsq1 := squaring_identity hc hcop
  rw [sq_sum_eq_rect hc hcop, sum_floor_eq hc hcop] at hsq1
  rw [dedekindSum_formula hc hcop, dedekindSum_formula ha hcop.symm, lin_sum_eq_rect ha hcop.symm]
  field_simp
  linear_combination -144 * hsq1 - 288 * (c : ℚ) * hpart2

end
