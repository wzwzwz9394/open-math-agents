import OMAReductions.R_mo_256498_R2

-- Reduction mo-256498.R2.H4.R1 of step mo-256498.R2.H4
-- Credit: @winsid96

namespace OMA.R_mo_256498_R2_H4_R1

open Finset
open scoped Classical

/- The convolution below is due to @ceejcake in the proof of A223756. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/proofs/oeis-a223756.lean#L212-L252 (via LTS Wiki)
private lemma sum_choose_mul_choose (a : ℕ) : ∀ (b n : ℕ),
    ∑ p ∈ Finset.range n, Nat.choose (p + a) a * Nat.choose (n - 1 - p + b) b =
      Nat.choose (n + a + b) (a + b + 1) := by
  intro b
  induction b with
  | zero =>
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      simp only [Nat.choose_zero_right, mul_one, add_zero] at ih ⊢
      rw [ih, add_comm (Nat.choose (n + a) (a + 1)), show n + 1 + a = (n + a) + 1 by omega,
        Nat.choose_succ_succ]
  | succ b ihb =>
    intro n
    induction n with
    | zero => simp
    | succ n ihn =>
      rw [Finset.sum_range_succ]
      have hlast : Nat.choose (n + a) a * Nat.choose (n + 1 - 1 - n + (b + 1)) (b + 1) =
          Nat.choose (n + a) a * Nat.choose (n - n + b) b := by simp
      have hsplit : ∀ p ∈ Finset.range n,
          Nat.choose (p + a) a * Nat.choose (n + 1 - 1 - p + (b + 1)) (b + 1) =
          Nat.choose (p + a) a * Nat.choose (n - 1 - p + (b + 1)) (b + 1) +
          Nat.choose (p + a) a * Nat.choose (n - p + b) b := by
        intro p hp
        have hpn : p < n := Finset.mem_range.mp hp
        have h1 : n + 1 - 1 - p + (b + 1) = (n - 1 - p + (b + 1)) + 1 := by omega
        have h2 : n - 1 - p + (b + 1) = n - p + b := by omega
        rw [h1, Nat.choose_succ_succ, h2]; ring
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ihn, add_assoc]
      have hcomb : ∑ p ∈ Finset.range n, Nat.choose (p + a) a * Nat.choose (n - p + b) b +
          Nat.choose (n + a) a * Nat.choose (n + 1 - 1 - n + (b + 1)) (b + 1) =
          ∑ p ∈ Finset.range (n + 1), Nat.choose (p + a) a * Nat.choose (n + 1 - 1 - p + b) b := by
        rw [Finset.sum_range_succ, hlast]; rfl
      rw [hcomb, ihb (n + 1)]
      have e1 : n + 1 + a + (b + 1) = (n + a + (b + 1)) + 1 := by omega
      have e2 : n + 1 + a + b = n + a + (b + 1) := by omega
      have e3 : a + (b + 1) + 1 = (a + b + 1) + 1 := by omega
      rw [e1, e2, e3, Nat.choose_succ_succ, add_comm]

/- Each weight is a product of two binomial coefficients. Pascal's
identity gives the same adjacent ratio as H1. The multiplier on the
left stays positive at every step, including the last step. -/
private lemma ratio (n k : ℕ) (hk : k < n) :
    ((k+1+n).choose n * (n-(k+1)+n).choose n) * ((k+1) * (2*n-k)) =
      ((k+n).choose n * (n-k+n).choose n) * ((n+k+1) * (n-k)) := by
  have left := Nat.choose_mul_succ_eq (k+n) n
  rw [show k+n+1-n = k+1 by omega, show k+n+1 = k+1+n by omega] at left
  have right := Nat.choose_mul_succ_eq (n-(k+1)+n) n
  rw [show n-(k+1)+n+1-n = n-k by omega,
      show n-(k+1)+n+1 = n-k+n by omega] at right
  rw [show 2*n-k = n-k+n by omega, show n+k+1 = k+1+n by omega]
  calc
    _ = ((k+1+n).choose n * (k+1)) *
          ((n-(k+1)+n).choose n * (n-k+n)) := by ring
    _ = _ := by rw [← left, right]; ring

private lemma profile (n : ℕ) (b : Fin (n+1) → ℕ)
    (step : ∀ i : Fin n, b i.succ * ((i.val+1) * (2*n-i.val)) =
      b i.castSucc * ((n+i.val+1) * (n-i.val))) (i : Fin (n+1)) :
    b i * (n+n).choose n =
      b 0 * ((i.val+n).choose n * (n-i.val+n).choose n) := by
  induction i using Fin.induction with
  | zero => simp
  | succ i ih =>
    simp only [Fin.val_castSucc, Fin.val_succ] at ih ⊢
    have h : 0 < (i.val+1) * (2*n-i.val) := Nat.mul_pos (by omega) (by omega)
    apply Nat.mul_right_cancel h
    rw [mul_assoc (b 0) (_ * _) ((i.val+1) * (2*n-i.val)), ratio n i.val i.isLt, ← mul_assoc (b 0), ← ih,
        mul_right_comm (b i.succ), step i]
    ring

private lemma total (n : ℕ) (b : Fin (n+1) → ℕ)
    (step : ∀ i : Fin n, b i.succ * ((i.val+1) * (2*n-i.val)) =
      b i.castSucc * ((n+i.val+1) * (n-i.val))) :
    (∑ i, b i) * (n+n).choose n = b 0 * (3*n+1).choose n := by
  have conv := sum_choose_mul_choose n n (n+1)
  rw [show n+1+n+n = 3*n+1 by omega,
      show n+n+1 = 3*n+1-n by omega, Nat.choose_symm (by omega : n ≤ 3*n+1)] at conv
  simp only [Nat.add_sub_cancel] at conv
  rw [sum_mul, sum_congr rfl (fun i _ => profile n b step i), ← mul_sum, ← conv]
  exact congrArg (b 0 * ·) (Fin.sum_univ_eq_sum_range
    (fun k => (k+n).choose n * (n-k+n).choose n) (n+1))

private lemma normalize (n a c : ℕ)
    (h : a * (n+n).choose n = c * (3*n+1).choose n) :
    a * (∏ r ∈ range (n+1), (n+1+r)) =
      c * (∏ r ∈ range (n+1), (2*n+1+r)) := by
  have first : (2*n+1).ascFactorial (n+1) =
      (2*n+1) * (2*n+1+1).ascFactorial n := by
    rw [Nat.ascFactorial_succ, Nat.succ_ascFactorial]
  rw [← Nat.ascFactorial_eq_prod_range, ← Nat.ascFactorial_eq_prod_range, first,
    Nat.ascFactorial_succ, ← Nat.add_descFactorial_eq_ascFactorial,
    ← Nat.add_descFactorial_eq_ascFactorial, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.descFactorial_eq_factorial_mul_choose, show 2*n+1+n = 3*n+1 by omega,
    show n+1+n = 2*n+1 by omega]
  calc
    _ = a * (n+n).choose n * ((2*n+1) * n.factorial) := by ring
    _ = _ := by rw [h]; ring

/- In a matrix of order n+1 the first row has a unique 1. After that row
the transfer state is its column, a singleton. H1 compares completions
at adjacent columns in the same size, with no unknown normalizing factor.
This is the consecutive ratio in Zeilberger's refined ASM theorem
(https://arxiv.org/abs/math/9606224), with column numbers starting at 0.
H2 deletes the initial corner and its forced column. -/

def H1 : Prop :=
  let edge {n : ℕ} (s t : Finset (Fin n)) : Prop :=
    t.card = s.card + 1 ∧ ∀ j : Fin n, (t.filter (· ≤ j)).card =
      (s.filter (· ≤ j)).card ∨ (t.filter (· ≤ j)).card = (s.filter (· ≤ j)).card + 1
  let transfer (n : ℕ) : Matrix (Finset (Fin n)) (Finset (Fin n)) ℕ :=
    Matrix.of fun s t => if edge s t then 1 else 0
  ∀ (n : ℕ) (i : Fin n),
    (transfer (n+1) ^ n) {i.succ} univ * ((i.val+1) * (2*n-i.val)) =
      (transfer (n+1) ^ n) {i.castSucc} univ * ((n+i.val+1) * (n-i.val))

def H2 : Prop :=
  let edge {n : ℕ} (s t : Finset (Fin n)) : Prop :=
    t.card = s.card + 1 ∧ ∀ j : Fin n, (t.filter (· ≤ j)).card =
      (s.filter (· ≤ j)).card ∨ (t.filter (· ≤ j)).card = (s.filter (· ≤ j)).card + 1
  let transfer (n : ℕ) : Matrix (Finset (Fin n)) (Finset (Fin n)) ℕ :=
    Matrix.of fun s t => if edge s t then 1 else 0
  ∀ n : ℕ, (transfer (n+1) ^ n) {0} univ = (transfer n ^ n) ∅ univ

theorem main : H1 → H2 → OMA.R_mo_256498_R2.H4 := by
  intro adjacent corner
  let edge {n : ℕ} (s t : Finset (Fin n)) : Prop :=
    t.card = s.card + 1 ∧ ∀ j : Fin n, (t.filter (· ≤ j)).card =
      (s.filter (· ≤ j)).card ∨ (t.filter (· ≤ j)).card = (s.filter (· ≤ j)).card + 1
  let transfer (n : ℕ) : Matrix (Finset (Fin n)) (Finset (Fin n)) ℕ :=
    Matrix.of fun s t => if edge s t then 1 else 0
  change ∀ (n : ℕ) (i : Fin n),
    (transfer (n+1) ^ n) {i.succ} univ * ((i.val+1) * (2*n-i.val)) =
      (transfer (n+1) ^ n) {i.castSucc} univ * ((n+i.val+1) * (n-i.val)) at adjacent
  change ∀ n : ℕ, (transfer (n+1) ^ n) {0} univ = (transfer n ^ n) ∅ univ at corner
  intro n
  apply normalize n ((transfer (n+1) ^ (n+1)) ∅ univ) ((transfer n ^ n) ∅ univ)
  let b (i : Fin (n+1)) := (transfer (n+1) ^ n) {i} univ
  have first : (transfer (n+1) ^ (n+1)) ∅ univ = ∑ i, b i := by
    rw [pow_succ', Matrix.mul_apply]
    let single (i : Fin (n+1)) : Finset (Fin (n+1)) := {i}
    rw [← sum_subset (subset_univ (univ.image single)) (by
      intro t _ ht
      have h : ¬edge ∅ t := by
        intro e
        obtain ⟨i,rfl⟩ := card_eq_one.mp (by simpa using e.1 : t.card = 1)
        exact ht (mem_image.mpr ⟨i, mem_univ _, rfl⟩)
      simp [transfer, h])]
    rw [sum_image (by
      intro i _ j _ hj
      simpa [single] using hj)]
    apply sum_congr rfl
    intro i _
    have h : edge ∅ (single i) := by
      refine ⟨by simp [single], fun j => ?_⟩
      by_cases hij : i ≤ j <;> simp [single, filter_singleton, hij]
    have ht : transfer (n+1) ∅ (single i) = 1 := if_pos h
    rw [ht, one_mul]
  rw [first, ← corner n]
  exact total n b (adjacent n)

end OMA.R_mo_256498_R2_H4_R1
