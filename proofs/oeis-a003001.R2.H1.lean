import OMAReductions.R_oeis_a003001_R2

-- Proof of step oeis-a003001.R2.H1:
-- Termination and recurrence of multiplicative persistence, resolution of p = 0 and p = 1
-- (no reduced number has persistence 1), injectivity of p10 on reduced numbers, and
-- 7-smooth / zero-free / non-multiple-of-10 structure of p10 n for persistence n ≥ 3.

open OMA.S_oeis_a003001

private lemma p10_of_lt_ten {d : ℕ} (hd : d < 10) : p10 d = d := by
  rcases Nat.eq_zero_or_pos d with rfl | hpos
  · simp [p10]
  · have hne : d ≠ 0 := by omega
    unfold p10
    rw [if_neg hne, Nat.digits_of_lt 10 d hne hd, List.prod_cons, List.prod_nil, mul_one]

private lemma digits_prod_le : ∀ m : ℕ, 1 ≤ m → (Nat.digits 10 m).prod ≤ m := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm1
    by_cases h10 : m < 10
    · rw [Nat.digits_of_lt 10 m (by omega) h10, List.prod_cons, List.prod_nil, mul_one]
    · have hpos : 0 < m := by omega
      have hdiv_pos : 1 ≤ m / 10 := by omega
      have hdiv_lt : m / 10 < m := by omega
      rw [Nat.digits_def' (by omega : 1 < 10) hpos, List.prod_cons]
      have hrec : (Nat.digits 10 (m / 10)).prod ≤ m / 10 := ih (m / 10) hdiv_lt hdiv_pos
      have hmod : m % 10 ≤ 9 := by omega
      have hmul : (m % 10) * (Nat.digits 10 (m / 10)).prod ≤ 9 * (m / 10) :=
        Nat.mul_le_mul hmod hrec
      omega

private lemma p10_lt_self {m : ℕ} (hm : 10 ≤ m) : p10 m < m := by
  unfold p10
  rw [if_neg (by omega : m ≠ 0)]
  rw [Nat.digits_def' (by omega : 1 < 10) (by omega : 0 < m), List.prod_cons]
  have hrec : (Nat.digits 10 (m / 10)).prod ≤ m / 10 := digits_prod_le (m / 10) (by omega)
  have hmod : m % 10 ≤ 9 := by omega
  have hmul : (m % 10) * (Nat.digits 10 (m / 10)).prod ≤ 9 * (m / 10) :=
    Nat.mul_le_mul hmod hrec
  omega

private lemma persistence_nonempty : ∀ n : ℕ, {k : ℕ | p10^[k] n < 10}.Nonempty := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h10 : n < 10
    · refine ⟨0, ?_⟩
      change p10^[0] n < 10
      rw [Function.iterate_zero_apply]
      exact h10
    · obtain ⟨k, hk⟩ := ih (p10 n) (p10_lt_self (by omega))
      refine ⟨k + 1, ?_⟩
      change p10^[k + 1] n < 10
      rw [Function.iterate_succ_apply]
      exact hk

private lemma persistence_eq_zero_iff (n : ℕ) : persistence n = 0 ↔ n < 10 := by
  constructor
  · intro h
    have hmem : persistence n ∈ {k : ℕ | p10^[k] n < 10} :=
      Nat.sInf_mem (persistence_nonempty n)
    change p10^[persistence n] n < 10 at hmem
    rw [h, Function.iterate_zero_apply] at hmem
    exact hmem
  · intro h
    have hmem : (0 : ℕ) ∈ {k : ℕ | p10^[k] n < 10} := by
      change p10^[0] n < 10
      rw [Function.iterate_zero_apply]
      exact h
    have hle : persistence n ≤ 0 := Nat.sInf_le hmem
    omega

private lemma persistence_succ_of_ge_ten {n : ℕ} (hn : 10 ≤ n) :
    persistence n = persistence (p10 n) + 1 := by
  apply le_antisymm
  · have hmem : persistence (p10 n) ∈ {k : ℕ | p10^[k] (p10 n) < 10} :=
      Nat.sInf_mem (persistence_nonempty (p10 n))
    change p10^[persistence (p10 n)] (p10 n) < 10 at hmem
    have hmem' : persistence (p10 n) + 1 ∈ {k : ℕ | p10^[k] n < 10} := by
      change p10^[persistence (p10 n) + 1] n < 10
      rw [Function.iterate_succ_apply]
      exact hmem
    exact Nat.sInf_le hmem'
  · have hmem : persistence n ∈ {k : ℕ | p10^[k] n < 10} :=
      Nat.sInf_mem (persistence_nonempty n)
    change p10^[persistence n] n < 10 at hmem
    have hne0 : persistence n ≠ 0 := by
      intro h0
      have := (persistence_eq_zero_iff n).mp h0
      omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hne0
    have hkmem : k ∈ {j : ℕ | p10^[j] (p10 n) < 10} := by
      change p10^[k] (p10 n) < 10
      rw [hk, Function.iterate_succ_apply] at hmem
      exact hmem
    have hle : persistence (p10 n) ≤ k := Nat.sInf_le hkmem
    omega

private lemma prime_dvd_list_prod {q : ℕ} (hq : q.Prime) :
    ∀ {l : List ℕ}, q ∣ l.prod → ∃ d ∈ l, q ∣ d
  | [], h => by
    rw [List.prod_nil] at h
    exact absurd h hq.not_dvd_one
  | a :: l, h => by
    rw [List.prod_cons] at h
    rcases hq.dvd_mul.mp h with ha | hl
    · exact ⟨a, List.mem_cons_self, ha⟩
    · obtain ⟨d, hd, hqd⟩ := prime_dvd_list_prod hq hl
      exact ⟨d, List.mem_cons_of_mem a hd, hqd⟩

theorem OMA.solution : OMA.R_oeis_a003001_R2.H1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (Set.finite_lt_nat 10).subset ?_
    rintro n ⟨-, hn0⟩
    exact (persistence_eq_zero_iff n).mp hn0
  · refine Set.finite_empty.subset ?_
    rintro n ⟨hred, hn1⟩
    have hn10 : 10 ≤ n := by
      by_contra hlt
      have := (persistence_eq_zero_iff n).mpr (by omega)
      omega
    have hp0 : persistence (p10 n) = 0 := by
      have := persistence_succ_of_ge_ten hn10
      omega
    have hplt10 : p10 n < 10 := (persistence_eq_zero_iff (p10 n)).mp hp0
    have hle : n ≤ p10 n := hred (p10 n) (p10_of_lt_ten hplt10)
    omega
  · intro m n hm hn hEq
    exact le_antisymm (hm n hEq.symm) (hn m hEq)
  · intro n _ hpers
    have hn10 : 10 ≤ n := by
      by_contra hlt
      have := (persistence_eq_zero_iff n).mpr (by omega)
      omega
    have hrec : persistence (p10 n) = persistence n - 1 := by
      have := persistence_succ_of_ge_ten hn10
      omega
    have hp10_ge : 10 ≤ p10 n := by
      by_contra hlt
      have := (persistence_eq_zero_iff (p10 n)).mpr (by omega)
      omega
    have hno0 : 0 ∉ Nat.digits 10 (p10 n) := by
      intro h0
      have hpp0 : p10 (p10 n) = 0 := by
        have hne : p10 n ≠ 0 := by omega
        change (if p10 n = 0 then 0 else (Nat.digits 10 (p10 n)).prod) = 0
        rw [if_neg hne]
        exact List.prod_eq_zero h0
      have h2 : persistence n ≤ 2 := by
        have hmem : (2 : ℕ) ∈ {k : ℕ | p10^[k] n < 10} := by
          change p10^[2] n < 10
          rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
            Function.iterate_zero_apply, hpp0]
          omega
        exact Nat.sInf_le hmem
      omega
    have hndvd : ¬ (10 ∣ p10 n) := by
      intro hdvd
      have hmod0 : p10 n % 10 = 0 := Nat.mod_eq_zero_of_dvd hdvd
      have hdig := Nat.digits_def' (by omega : 1 < 10) (by omega : 0 < p10 n)
      rw [hmod0] at hdig
      exact hno0 (by rw [hdig]; exact List.mem_cons_self)
    have h7 : ∀ q : ℕ, q.Prime → q ∣ p10 n → q ≤ 7 := by
      intro q hq hqd
      have hqd' : q ∣ (Nat.digits 10 n).prod := by
        unfold p10 at hqd
        rwa [if_neg (by omega : n ≠ 0)] at hqd
      obtain ⟨d, hdin, hqdd⟩ := prime_dvd_list_prod hq hqd'
      have hdlt : d < 10 := Nat.digits_lt_base (by omega : 1 < 10) hdin
      have hdne0 : d ≠ 0 := by
        intro hd0
        subst hd0
        have hp0 : p10 n = 0 := by
          unfold p10
          rw [if_neg (by omega : n ≠ 0)]
          exact List.prod_eq_zero hdin
        omega
      have hqle : q ≤ d := Nat.le_of_dvd (by omega) hqdd
      have hqne8 : q ≠ 8 := by
        rintro rfl
        have h2 : 2 ∣ 8 := ⟨4, rfl⟩
        rcases hq.eq_one_or_self_of_dvd 2 h2 with h | h <;> omega
      have hqne9 : q ≠ 9 := by
        rintro rfl
        have h3 : 3 ∣ 9 := ⟨3, rfl⟩
        rcases hq.eq_one_or_self_of_dvd 3 h3 with h | h <;> omega
      omega
    exact ⟨hp10_ge, hndvd, hno0, h7, hrec⟩
