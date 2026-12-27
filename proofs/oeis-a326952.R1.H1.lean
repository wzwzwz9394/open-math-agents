import OMAReductions.R_oeis_a326952_R1

open OMA.S_oeis_a326952

private lemma nth_prime_at {k p : ℕ} (hp : p.Prime)
    (hcnt : ((Finset.range p).filter Nat.Prime).card = k) :
    Nat.nth Nat.Prime k = p := by
  rw [← hcnt, ← Nat.count_eq_card_filter_range, Nat.nth_count hp]

private lemma bigomega_prime {q : ℕ} (hq : q.Prime) : bigomega q = 1 := by
  unfold bigomega
  rw [Nat.primeFactorsList_prime hq]
  rfl

private lemma bigomega_91 : bigomega 91 = 2 := by
  unfold bigomega
  have hmul : (7 * 13 : ℕ).primeFactorsList.Perm ((7 : ℕ).primeFactorsList ++ (13 : ℕ).primeFactorsList) :=
    Nat.perm_primeFactorsList_mul (by omega) (by omega)
  have hlen := hmul.length_eq
  rw [show 7 * 13 = 91 from rfl,
      Nat.primeFactorsList_prime (by norm_num : Nat.Prime 7),
      Nat.primeFactorsList_prime (by norm_num : Nat.Prime 13)] at hlen
  exact hlen

private lemma perm_two {a b : ℕ} {l : List ℕ} (h : l.Perm [a, b]) : l = [a, b] ∨ l = [b, a] := by
  rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, tl⟩⟩⟩
  · have := h.length_eq; simp at this
  · have := h.length_eq; simp at this
  · have hx : x ∈ ([a, b] : List ℕ) := h.subset (by simp)
    have hsum : ([x, y] : List ℕ).sum = ([a, b] : List ℕ).sum := h.sum_eq
    simp only [List.mem_cons, List.not_mem_nil, or_false, List.sum_cons, List.sum_nil] at hx hsum
    rcases hx with rfl | rfl
    · left; congr 1; congr 1; omega
    · right; congr 1; congr 1; omega
  · have := h.length_eq; simp at this

private lemma sort_two_digits {a b : ℕ} (hab : b < a)
    (hd : Nat.digits 10 (10 * b + a) = [a, b]) :
    sortAsc (10 * b + a) = 10 * b + a ∧ sortDesc (10 * b + a) = 10 * a + b := by
  unfold sortAsc sortDesc
  rw [hd]
  have h1 : ([a, b] : List ℕ).mergeSort (fun x y => decide (y ≤ x)) = [a, b] := by
    have hp := perm_two (List.mergeSort_perm [a, b] (fun x y => decide (y ≤ x)))
    have hpw := List.pairwise_mergeSort (le := fun x y : ℕ => decide (y ≤ x))
      (fun x y z hxy hyz => by simp only [decide_eq_true_eq] at hxy hyz ⊢; omega)
      (fun x y => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) [a, b]
    rcases hp with h | h
    · exact h
    · rw [h] at hpw
      simp only [List.pairwise_cons, List.mem_singleton, forall_eq, decide_eq_true_eq] at hpw
      omega
  have h2 : ([a, b] : List ℕ).mergeSort (fun x y => decide (x ≤ y)) = [b, a] := by
    have hp := perm_two (List.mergeSort_perm [a, b] (fun x y => decide (x ≤ y)))
    have hpw := List.pairwise_mergeSort (le := fun x y : ℕ => decide (x ≤ y))
      (fun x y z hxy hyz => by simp only [decide_eq_true_eq] at hxy hyz ⊢; omega)
      (fun x y => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) [a, b]
    rcases hp with h | h
    · rw [h] at hpw
      simp only [List.pairwise_cons, List.mem_singleton, forall_eq, decide_eq_true_eq] at hpw
      omega
    · exact h
  rw [h1, h2]
  simp only [Nat.ofDigits_cons, Nat.ofDigits_nil]
  constructor <;> ring

theorem OMA.solution : OMA.R_oeis_a326952_R1.H1 := by
  have p0 : Nat.nth Nat.Prime 0 = 2 := nth_prime_at (by norm_num) (by decide)
  have p1 : Nat.nth Nat.Prime 1 = 3 := nth_prime_at (by norm_num) (by decide)
  have p2 : Nat.nth Nat.Prime 2 = 5 := nth_prime_at (by norm_num) (by decide)
  have p3 : Nat.nth Nat.Prime 3 = 7 := nth_prime_at (by norm_num) (by decide)
  have p4 : Nat.nth Nat.Prime 4 = 11 := nth_prime_at (by norm_num) (by decide)
  have p5 : Nat.nth Nat.Prime 5 = 13 := nth_prime_at (by norm_num) (by decide)
  have p6 : Nat.nth Nat.Prime 6 = 17 := nth_prime_at (by norm_num) (by decide)
  have p7 : Nat.nth Nat.Prime 7 = 19 := nth_prime_at (by norm_num) (by decide)
  have s2 : sortAsc 2 = 2 ∧ sortDesc 2 = 2 := by
    have hd : Nat.digits 10 2 = [2] := by decide
    unfold sortAsc sortDesc; rw [hd]; simp
  have s3 : sortAsc 3 = 3 ∧ sortDesc 3 = 3 := by
    have hd : Nat.digits 10 3 = [3] := by decide
    unfold sortAsc sortDesc; rw [hd]; simp
  have s5 : sortAsc 5 = 5 ∧ sortDesc 5 = 5 := by
    have hd : Nat.digits 10 5 = [5] := by decide
    unfold sortAsc sortDesc; rw [hd]; simp
  have s7 : sortAsc 7 = 7 ∧ sortDesc 7 = 7 := by
    have hd : Nat.digits 10 7 = [7] := by decide
    unfold sortAsc sortDesc; rw [hd]; simp
  have s11 : sortAsc 11 = 11 ∧ sortDesc 11 = 11 := by
    have hd : Nat.digits 10 11 = [1, 1] := by decide
    unfold sortAsc sortDesc; rw [hd]
    have h1 : ([1, 1] : List ℕ).mergeSort (fun a b => decide (b ≤ a)) = [1, 1] := by
      rcases perm_two (List.mergeSort_perm [1, 1] _) with h | h <;> exact h
    have h2 : ([1, 1] : List ℕ).mergeSort (fun a b => decide (a ≤ b)) = [1, 1] := by
      rcases perm_two (List.mergeSort_perm [1, 1] _) with h | h <;> exact h
    rw [h1, h2]; constructor <;> decide
  have s13 : sortAsc 13 = 13 ∧ sortDesc 13 = 31 := sort_two_digits (a := 3) (b := 1) (by omega) (by decide)
  have s17 : sortAsc 17 = 17 ∧ sortDesc 17 = 71 := sort_two_digits (a := 7) (b := 1) (by omega) (by decide)
  have s19 : sortAsc 19 = 19 ∧ sortDesc 19 = 91 := sort_two_digits (a := 9) (b := 1) (by omega) (by decide)
  have a1 : A326952 1 = 1 ∧ A326953 1 = 1 := by
    unfold A326952 A326953; rw [show 1 - 1 = 0 from rfl, p0, s2.1, s2.2]; exact ⟨bigomega_prime (by norm_num), bigomega_prime (by norm_num)⟩
  have a2 : A326952 2 = 1 ∧ A326953 2 = 1 := by
    unfold A326952 A326953; rw [show 2 - 1 = 1 from rfl, p1, s3.1, s3.2]; exact ⟨bigomega_prime (by norm_num), bigomega_prime (by norm_num)⟩
  have a3 : A326952 3 = 1 ∧ A326953 3 = 1 := by
    unfold A326952 A326953; rw [show 3 - 1 = 2 from rfl, p2, s5.1, s5.2]; exact ⟨bigomega_prime (by norm_num), bigomega_prime (by norm_num)⟩
  have a4 : A326952 4 = 1 ∧ A326953 4 = 1 := by
    unfold A326952 A326953; rw [show 4 - 1 = 3 from rfl, p3, s7.1, s7.2]; exact ⟨bigomega_prime (by norm_num), bigomega_prime (by norm_num)⟩
  have a5 : A326952 5 = 1 ∧ A326953 5 = 1 := by
    unfold A326952 A326953; rw [show 5 - 1 = 4 from rfl, p4, s11.1, s11.2]; exact ⟨bigomega_prime (by norm_num), bigomega_prime (by norm_num)⟩
  have a6 : A326952 6 = 1 ∧ A326953 6 = 1 := by
    unfold A326952 A326953; rw [show 6 - 1 = 5 from rfl, p5, s13.1, s13.2]; exact ⟨bigomega_prime (by norm_num), bigomega_prime (by norm_num)⟩
  have a7 : A326952 7 = 1 ∧ A326953 7 = 1 := by
    unfold A326952 A326953; rw [show 7 - 1 = 6 from rfl, p6, s17.1, s17.2]; exact ⟨bigomega_prime (by norm_num), bigomega_prime (by norm_num)⟩
  have a8 : A326952 8 = 1 ∧ A326953 8 = 2 := by
    unfold A326952 A326953; rw [show 8 - 1 = 7 from rfl, p7, s19.1, s19.2]; exact ⟨bigomega_prime (by norm_num), bigomega_91⟩
  refine ⟨a8, fun n hn1 hn8 => ?_⟩
  refine Finset.sum_le_sum (fun k hk => ?_)
  simp only [Finset.mem_Icc] at hk
  have hc : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2, a5.1, a5.2, a6.1, a6.2, a7.1, a7.2, a8.1, a8.2]
