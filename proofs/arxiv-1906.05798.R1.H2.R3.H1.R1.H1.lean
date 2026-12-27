import OMAReductions.R_arxiv_1906_05798_R1_H2_R3_H1_R1

-- Proof of arxiv-1906.05798.R1.H2.R3.H1.R1.H1
-- Source: https://arxiv.org/abs/1906.05798
-- Credit: Sudharsan Rajendiran

open ArithmeticFunction

private def sigmaNat (n : ℕ) : ℕ :=
  ((List.range (n + 1)).filter (fun d => d ≠ 0 ∧ n % d = 0)).sum

private lemma sigmaNat_eq_sigma (n : ℕ) (hn : 0 < n) : sigmaNat n = sigma 1 n := by
  unfold sigmaNat
  rw [ArithmeticFunction.sigma_apply]
  have hnodup : ((List.range (n + 1)).filter (fun d => decide (d ≠ 0 ∧ n % d = 0))).Nodup :=
    (List.nodup_range).filter _
  have hsum := List.sum_toFinset (fun d : ℕ => d) hnodup
  simp only [List.map_id'] at hsum
  rw [← hsum]
  have hset : ((List.range (n + 1)).filter (fun d => decide (d ≠ 0 ∧ n % d = 0))).toFinset =
      n.divisors := by
    ext d
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq,
      Nat.mem_divisors]
    constructor
    · rintro ⟨_, hd0, hmod⟩
      exact ⟨Nat.dvd_of_mod_eq_zero hmod, by omega⟩
    · rintro ⟨hdvd, _⟩
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hn
      have hdle : d ≤ n := Nat.le_of_dvd hn hdvd
      exact ⟨by omega, by omega, Nat.mod_eq_zero_of_dvd hdvd⟩
  rw [hset]
  simp

private def checkOddDeficient : Bool :=
  (List.range 150).all (fun k =>
    let n := 2 * k + 1
    decide (sigmaNat n < 2 * n))

private lemma h_odd_deficient : checkOddDeficient = true := by decide +kernel

theorem OMA.solution : OMA.R_arxiv_1906_05798_R1_H2_R3_H1_R1.H1 := by
  intro n a hn hodd ha _ _ _ heq
  rcases hodd with ⟨k, rfl⟩
  have hk : k < 150 := by omega
  have hall := List.all_eq_true.mp h_odd_deficient k (List.mem_range.mpr hk)
  have hlt : sigmaNat (2 * k + 1) < 2 * (2 * k + 1) := of_decide_eq_true hall
  rw [sigmaNat_eq_sigma (2 * k + 1) (by omega)] at hlt
  have hge : 2 * (2 * k + 1) ≤ a * (2 * k + 1) := Nat.mul_le_mul_right _ ha
  omega
