import OMAReductions.R_oeis_a387790_R1_H2_R1_H2_R1

-- Step oeis-a387790.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction oeis-a387790.R1.H2.R1.H2.R1
-- Credit: @benfavre

open Finset OMA.S_oeis_a387790

private lemma p_strictMono : StrictMono (Nat.nth Nat.Prime) :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

private lemma S_succ (k : ℕ) : S (k + 1) = S k + Nat.nth Nat.Prime k :=
  Finset.sum_range_succ _ _

private lemma S_mono : Monotone S :=
  monotone_nat_of_le_succ fun k => by rw [S_succ]; exact Nat.le_add_right _ _

private lemma S_convex (a m : ℕ) (ham : a ≤ m) :
    (m - a) * S m ≤ m * (S m - S a) := by
  have h1 : S a ≤ a * Nat.nth Nat.Prime a := by
    unfold S
    calc ∑ i ∈ Finset.range a, Nat.nth Nat.Prime i
        ≤ ∑ _i ∈ Finset.range a, Nat.nth Nat.Prime a := by
          refine Finset.sum_le_sum fun i hi => ?_
          exact p_strictMono.monotone (Nat.le_of_lt (Finset.mem_range.mp hi))
      _ = a * Nat.nth Nat.Prime a := by simp
  have hsplit : S a + ∑ i ∈ Finset.Ico a m, Nat.nth Nat.Prime i = S m := by
    unfold S
    exact Finset.sum_range_add_sum_Ico (Nat.nth Nat.Prime) ham
  have hdiff : S m - S a = ∑ i ∈ Finset.Ico a m, Nat.nth Nat.Prime i := by
    omega
  have h2 : (m - a) * Nat.nth Nat.Prime a ≤ S m - S a := by
    rw [hdiff]
    calc (m - a) * Nat.nth Nat.Prime a
        = ∑ _i ∈ Finset.Ico a m, Nat.nth Nat.Prime a := by simp [Nat.card_Ico]
      _ ≤ ∑ i ∈ Finset.Ico a m, Nat.nth Nat.Prime i := by
          refine Finset.sum_le_sum fun i hi => ?_
          exact p_strictMono.monotone (Finset.mem_Ico.mp hi).1
  have h3 : (m - a) * S a ≤ a * (S m - S a) := by
    calc (m - a) * S a
        ≤ (m - a) * (a * Nat.nth Nat.Prime a) := Nat.mul_le_mul_left _ h1
      _ = a * ((m - a) * Nat.nth Nat.Prime a) := by ring
      _ ≤ a * (S m - S a) := Nat.mul_le_mul_left _ h2
  have hSa : S a ≤ S m := S_mono ham
  calc (m - a) * S m
      = (m - a) * (S a + (S m - S a)) := by rw [Nat.add_sub_of_le hSa]
    _ = (m - a) * S a + (m - a) * (S m - S a) := Nat.mul_add _ _ _
    _ ≤ a * (S m - S a) + (m - a) * (S m - S a) := Nat.add_le_add_right h3 _
    _ = (a + (m - a)) * (S m - S a) := (Nat.add_mul _ _ _).symm
    _ = m * (S m - S a) := by rw [Nat.add_sub_of_le ham]

private lemma hot_card_bound (c n : ℕ) (hn : 8300 < n) :
    let J := (Finset.Icc 1 n).filter (fun i => c * S i ≤ n)
    let J_hot := J.filter (fun i => n - n / 16 ≤ c * S i)
    15 * J_hot.card ≤ J.card + 15 := by
  intro J J_hot
  by_cases hne_hot : J_hot.Nonempty
  · have hne_J : J.Nonempty := hne_hot.mono (Finset.filter_subset _ _)
    let m := J.max' hne_J
    let a := J_hot.min' hne_hot
    have hm_mem : m ∈ J := Finset.max'_mem J hne_J
    have ha_mem : a ∈ J_hot := Finset.min'_mem J_hot hne_hot
    have ha_J : a ∈ J := (Finset.mem_filter.mp ha_mem).1
    have hm_filt := Finset.mem_filter.mp hm_mem
    have hm_icc := Finset.mem_Icc.mp hm_filt.1
    have ha_filt := Finset.mem_filter.mp ha_mem
    have ha_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp ha_J).1
    have ham : a ≤ m := Finset.le_max' J a ha_J
    have hJ_eq : J = Finset.Icc 1 m := by
      ext x
      simp only [J, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · intro hx
        exact ⟨hx.1.1, Finset.le_max' J x (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hx.1, hx.2⟩)⟩
      · intro hx
        refine ⟨⟨hx.1, le_trans hx.2 hm_icc.2⟩, ?_⟩
        exact le_trans (Nat.mul_le_mul_left c (S_mono hx.2)) hm_filt.2
    have hJh_eq : J_hot = Finset.Icc a m := by
      ext x
      simp only [J_hot, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · intro hx
        have hxm : x ≤ m := Finset.le_max' J x hx.1
        have hax : a ≤ x := Finset.min'_le J_hot x (Finset.mem_filter.mpr hx)
        exact ⟨hax, hxm⟩
      · intro hx
        have hxJ : x ∈ J := by
          rw [hJ_eq]
          exact Finset.mem_Icc.mpr ⟨le_trans ha_icc.1 hx.1, hx.2⟩
        exact ⟨hxJ, le_trans ha_filt.2 (Nat.mul_le_mul_left c (S_mono hx.1))⟩
    have hJ_card : J.card = m := by
      rw [hJ_eq, Nat.card_Icc]
      omega
    have hJh_card : J_hot.card = m + 1 - a := by
      rw [hJh_eq, Nat.card_Icc]
    have hconv : (m - a) * (c * S m) ≤ m * (c * (S m - S a)) := by
      calc (m - a) * (c * S m)
          = c * ((m - a) * S m) := by ring
        _ ≤ c * (m * (S m - S a)) := Nat.mul_le_mul_left c (S_convex a m ham)
        _ = m * (c * (S m - S a)) := by ring
    have hdiff_le : c * (S m - S a) ≤ n / 16 := by
      rw [Nat.mul_sub_left_distrib]
      have h1 : c * S m ≤ n := hm_filt.2
      have h2 : n - n / 16 ≤ c * S a := ha_filt.2
      omega
    have hSm_ge : n - n / 16 ≤ c * S m :=
      le_trans ha_filt.2 (Nat.mul_le_mul_left c (S_mono ham))
    have h15_le : 15 * (n / 16) ≤ n - n / 16 := by omega
    have hmul : (m - a) * 15 * (n / 16) ≤ m * (n / 16) := by
      calc (m - a) * 15 * (n / 16)
          = (m - a) * (15 * (n / 16)) := by ring
        _ ≤ (m - a) * (n - n / 16) := Nat.mul_le_mul_left _ h15_le
        _ ≤ (m - a) * (c * S m) := Nat.mul_le_mul_left _ hSm_ge
        _ ≤ m * (c * (S m - S a)) := hconv
        _ ≤ m * (n / 16) := Nat.mul_le_mul_left _ hdiff_le
    have hdiv_pos : 0 < n / 16 := by omega
    have hma : (m - a) * 15 ≤ m := Nat.le_of_mul_le_mul_right hmul hdiv_pos
    rw [hJ_card, hJh_card]
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne_hot]
    simp

private def first62Primes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
   83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173,
   179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269,
   271, 277, 281, 283, 293]

private lemma first62Primes_prime : ∀ p ∈ first62Primes, Nat.Prime p := by
  intro p hp
  simp only [first62Primes, List.mem_cons, List.not_mem_nil, or_false] at hp
  repeat (rcases hp with rfl | hp; · norm_num)
private lemma first62Primes_sorted : first62Primes.Pairwise (· < ·) := by decide
private lemma first62Primes_len : first62Primes.length = 62 := by decide

private lemma le_count_first62 (i : ℕ) (hi : i < first62Primes.length) :
    i ≤ Nat.count Nat.Prime first62Primes[i] := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hk : k < first62Primes.length := Nat.lt_of_succ_lt hi
    have hlt : first62Primes[k] < first62Primes[k + 1] :=
      List.pairwise_iff_getElem.mp first62Primes_sorted k (k + 1) hk hi (Nat.lt_succ_self k)
    have hpk : Nat.Prime first62Primes[k] := first62Primes_prime _ (List.getElem_mem hk)
    have hstep : Nat.count Nat.Prime first62Primes[k] + 1 ≤ Nat.count Nat.Prime first62Primes[k + 1] := by
      have hsucc : Nat.count Nat.Prime (first62Primes[k] + 1) =
          Nat.count Nat.Prime first62Primes[k] + 1 := by
        rw [Nat.count_succ, if_pos hpk]
      rw [← hsucc]
      exact Nat.count_monotone Nat.Prime hlt
    have ihk := ih hk
    omega

private lemma nth_prime_le_first62 (i : ℕ) (hi : i < 62) :
    Nat.nth Nat.Prime i ≤ first62Primes.getD i 0 := by
  have hi' : i < first62Primes.length := by rw [first62Primes_len]; exact hi
  have hget : first62Primes.getD i 0 = first62Primes[i] := List.getD_eq_getElem _ _ hi'
  rw [hget]
  have hpi : Nat.Prime first62Primes[i] := first62Primes_prime _ (List.getElem_mem hi')
  calc Nat.nth Nat.Prime i
      ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime first62Primes[i]) :=
        p_strictMono.monotone (le_count_first62 i hi')
    _ = first62Primes[i] := Nat.nth_count hpi

private lemma S_62_le : S 62 ≤ 8275 := by
  unfold S
  calc ∑ i ∈ Finset.range 62, Nat.nth Nat.Prime i
      ≤ ∑ i ∈ Finset.range 62, first62Primes.getD i 0 := by
        refine Finset.sum_le_sum fun i hi => ?_
        exact nth_prime_le_first62 i (Finset.mem_range.mp hi)
    _ = 8275 := by decide

private lemma S_45_le : S 45 ≤ 4028 := by
  unfold S
  calc ∑ i ∈ Finset.range 45, Nat.nth Nat.Prime i
      ≤ ∑ i ∈ Finset.range 45, first62Primes.getD i 0 := by
        refine Finset.sum_le_sum fun i hi => ?_
        exact nth_prime_le_first62 i (lt_trans (Finset.mem_range.mp hi) (by omega))
    _ = 4028 := by decide

theorem OMA.solution : OMA.R_oeis_a387790_R1_H2_R1_H2_R1.H2 := by
  intro n hn I K B hot
  let I_hot := I.filter (fun i => n - n / 16 ≤ S i)
  let K_hot := K.filter (fun k => n - n / 16 ≤ 2 * S k)
  have hB_hot : B.filter hot = I_hot ×ˢ (I_hot ×ˢ K_hot) := by
    ext ⟨a, b, c⟩
    simp only [B, hot, I_hot, K_hot, Finset.mem_filter, Finset.mem_product]
    tauto
  have hcard_hot : (B.filter hot).card = I_hot.card * (I_hot.card * K_hot.card) := by
    rw [hB_hot, Finset.card_product, Finset.card_product]
  have hcard_B : B.card = I.card * (I.card * K.card) := by
    simp only [B, Finset.card_product]
  have hI_card : 62 ≤ I.card := by
    have hsub : Finset.Icc 1 62 ⊆ I := by
      intro i hi
      have hi_icc := Finset.mem_Icc.mp hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hi_icc.1, by omega⟩, ?_⟩
      exact le_trans (S_mono hi_icc.2) (le_trans S_62_le (by omega))
    have h62 : (Finset.Icc 1 62).card = 62 := by decide
    rw [← h62]
    exact Finset.card_le_card hsub
  have hK_card : 45 ≤ K.card := by
    have hsub : Finset.Icc 1 45 ⊆ K := by
      intro k hk
      have hk_icc := Finset.mem_Icc.mp hk
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk_icc.1, by omega⟩, ?_⟩
      have hSk : S k ≤ 4028 := le_trans (S_mono hk_icc.2) S_45_le
      omega
    have h45 : (Finset.Icc 1 45).card = 45 := by decide
    rw [← h45]
    exact Finset.card_le_card hsub
  have hI_bound : 15 * I_hot.card ≤ I.card + 15 := by
    simpa only [I, I_hot, one_mul] using hot_card_bound 1 n hn
  have hK_bound : 15 * K_hot.card ≤ K.card + 15 :=
    hot_card_bound 2 n hn
  set m := I.card
  set k := K.card
  set hI := I_hot.card
  set hK := K_hot.card
  have hm_lin : 62 * (m + 15) ≤ 77 * m := by omega
  have hk_lin : 3 * (k + 15) ≤ 4 * k := by omega
  have hstep1 : 62 * (15 * hI) ≤ 77 * m :=
    le_trans (Nat.mul_le_mul_left 62 hI_bound) hm_lin
  have hstep2 : 3 * (15 * hK) ≤ 4 * k :=
    le_trans (Nat.mul_le_mul_left 3 hK_bound) hk_lin
  have hprod_le : (62 * 15 * hI) * ((62 * 15 * hI) * (3 * 15 * hK)) ≤
      (77 * m) * ((77 * m) * (4 * k)) := by
    have h1 : 62 * 15 * hI ≤ 77 * m := by rw [Nat.mul_assoc]; exact hstep1
    have h2 : 3 * 15 * hK ≤ 4 * k := by rw [Nat.mul_assoc]; exact hstep2
    exact Nat.mul_le_mul h1 (Nat.mul_le_mul h1 h2)
  have hB_pos : 0 < m * (m * k) := by
    have hm0 : 0 < m := by omega
    have hk0 : 0 < k := by omega
    exact Nat.mul_pos hm0 (Nat.mul_pos hm0 hk0)
  have hstrict : (62 * 62 * 3 * 3375) * (1024 * (hI * (hI * hK))) <
      (62 * 62 * 3 * 3375) * (m * (m * k)) := by
    calc (62 * 62 * 3 * 3375) * (1024 * (hI * (hI * hK)))
        = 1024 * ((62 * 15 * hI) * ((62 * 15 * hI) * (3 * 15 * hK))) := by ring
      _ ≤ 1024 * ((77 * m) * ((77 * m) * (4 * k))) := Nat.mul_le_mul_left 1024 hprod_le
      _ = 24285184 * (m * (m * k)) := by ring
      _ < 38920500 * (m * (m * k)) := Nat.mul_lt_mul_of_pos_right (by omega) hB_pos
      _ = (62 * 62 * 3 * 3375) * (m * (m * k)) := by ring
  rw [hcard_hot, hcard_B]
  exact Nat.lt_of_mul_lt_mul_left hstrict
