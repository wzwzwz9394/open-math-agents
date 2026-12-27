import OMAReductions.R_Erdos1135_erdos_1135_R1_H2_R3

-- Reduction Erdos1135.erdos_1135.R1.H2.R3.H2.R2 of step Erdos1135.erdos_1135.R1.H2.R3.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_Erdos1135_erdos_1135_R1_H2_R3_H2_R2

/-!
An exponential bound on the number of possible exceptions, followed by
a local visit identity. Write O for the odd count. On any progression
of odd stride and length 2^j, the sum of 2^O over j-step prefixes is
exactly 3^j. Indeed, splitting the indices into even and odd gives two
new progressions of odd stride with respective weights 1 and 2 in
some order. Consequently among 5+9i for 0 ≤ i < 256^q, at most
(6561/8192)^q / 2 of the starts have more than 5q odd steps out of 8q.
All other starts already satisfy the target at 8q when q is positive.

We also settle all trajectories reaching 1 by extending them around
the two-cycle. The remaining estimates concern only the exceptional
starts in their own base-256 size band which never reach 1.

Let C(r) count visits to r modulo 8, B = 2(C(0)+C(4))+C(2), and P
be the first parity bit times one plus the second bit. The exact identity
is 3O + B + P(final) = 2j + C(7) + P(initial). The two open inputs
separately control visits to disjoint sets of residues. They give
B - C(7) ≥ j/8 on arbitrarily long prefixes, and P is at most 2.
At j ≥ 144 the resulting 27O ≤ 135j/8 + 18 suffices.
-/

open Finset

/-- The three-bit identity evaluated on the eight residue classes. -/
lemma local_balance (x : ℕ) :
    let y := if x % 2 = 0 then x / 2 else (3*x+1)/2
    let P := fun v : ℕ => if v % 4 = 3 then 2 else if v % 2 = 1 then 1 else 0
    3 * (if x % 2 = 1 then 1 else 0) + 2 * (if x % 4 = 0 then 1 else 0) +
      (if x % 8 = 2 then 1 else 0) + P y =
      2 + (if x % 8 = 7 then 1 else 0) + P x := by
  dsimp only
  split_ifs <;> omega

/-- Sum the local identities. The potential terms cancel at internal times. -/
lemma balance (n j : ℕ) :
    let T := fun x : ℕ => if x % 2 = 0 then x / 2 else (3*x+1)/2
    let P := fun v : ℕ => if v % 4 = 3 then 2 else if v % 2 = 1 then 1 else 0
    3 * ((range j).filter (fun i => T^[i] n % 2 = 1)).card +
      2 * ((range j).filter (fun i => T^[i] n % 4 = 0)).card +
      ((range j).filter (fun i => T^[i] n % 8 = 2)).card + P (T^[j] n) =
      2*j + ((range j).filter (fun i => T^[i] n % 8 = 7)).card + P n := by
  intro T P
  simp only [Finset.card_filter]
  induction j with
  | zero => simp
  | succ j ih =>
    have step := local_balance (T^[j] n)
    change 3 * (if T^[j] n % 2 = 1 then 1 else 0) +
      2 * (if T^[j] n % 4 = 0 then 1 else 0) +
      (if T^[j] n % 8 = 2 then 1 else 0) + P (T (T^[j] n)) =
      2 + (if T^[j] n % 8 = 7 then 1 else 0) + P (T^[j] n) at step
    rw [Function.iterate_succ_apply']
    simp only [sum_range_succ]
    omega

/-- After reaching 1 at t, use 2t+1 additional full rounds of the two-cycle. -/
lemma reaches_one (n t : ℕ) :
    let T := fun x : ℕ => if x % 2 = 0 then x / 2 else (3*x+1)/2
    T^[t] n = 1 →
    ∃ j : ℕ, 1 ≤ j ∧
      27 * ((range j).filter (fun i => T^[i] n % 2 = 1)).card ≤ 17*j := by
  intro T ht
  have aux (a : ℕ) : T^[t+2*a] n = 1 ∧
      ((range (t+2*a)).filter (fun i => T^[i] n % 2 = 1)).card ≤ t+a := by
    induction a with
    | zero =>
      simp only [mul_zero, add_zero]
      exact ⟨ht,(card_filter_le _ _).trans_eq (card_range t)⟩
    | succ a ih =>
      obtain ⟨h,hc⟩ := ih
      rw [show t+2*(a+1) = (t+2*a+1)+1 by omega]
      have ho : T 1 = 2 := by rfl
      have he : T 2 = 1 := by rfl
      constructor
      · rw [Function.iterate_succ_apply',Function.iterate_succ_apply',h,ho,he]
      · simp only [Finset.card_filter] at hc ⊢
        rw [sum_range_succ, sum_range_succ, Function.iterate_succ_apply', h, ho]
        simp only [ite_true, if_neg (show (2:ℕ) % 2 ≠ 1 by decide)]
        omega
  refine ⟨t+2*(2*t+1),by omega,?_⟩
  have h := (aux (2*t+1)).2
  omega

/-- Group a finite sum into its even and odd indices. -/
lemma split_pairs (f : ℕ → ℕ) (s : ℕ) :
    ∑ i ∈ range (s*2), f i =
      (∑ i ∈ range s, f (2*i)) + ∑ i ∈ range s, f (2*i+1) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.succ_mul, sum_range_succ, sum_range_succ, ih, sum_range_succ,
      sum_range_succ, mul_comm s 2]
    omega

/-- Separate the initial weight and update the stride on an even-indexed subprogression. -/
lemma weight_step (T : ℕ → ℕ)
    (hT : ∀ x : ℕ, T x = if x % 2 = 0 then x / 2 else (3*x+1)/2)
    (j a b i : ℕ) :
    let W := fun (d x : ℕ) => (2:ℕ)^((range d).filter (fun r => T^[r] x % 2 = 1)).card
    W (j+1) (a+b*(2*i)) =
      (if a % 2 = 0 then 1 else 2) *
        W j (T a + (if a % 2 = 0 then b else 3*b)*i) := by
  intro W
  have he : a+b*(2*i) = a+2*(b*i) := by ring
  have ht : T (a+b*(2*i)) = T a + (if a % 2 = 0 then b else 3*b)*i := by
    rw [he,hT,hT]
    split_ifs <;> first | omega | (rw [mul_assoc]; omega)
  have hp : (a+b*(2*i)) % 2 = a % 2 := by rw [he]; omega
  unfold W
  simp only [Finset.card_filter]
  rw [sum_range_succ']
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, ht, hp]
  rw [pow_add, mul_comm]
  by_cases h : a % 2 = 0
  · simp [h]
  · simp [show a % 2 = 1 by omega]

/-- The exact parity moment on any complete dyadic block of odd stride. -/
lemma weight_total (T : ℕ → ℕ)
    (hT : ∀ x : ℕ, T x = if x % 2 = 0 then x / 2 else (3*x+1)/2)
    (j a b : ℕ) (hb : b % 2 = 1) :
    ∑ i ∈ range (2^j), (2:ℕ)^((range j).filter (fun r => T^[r] (a+b*i) % 2 = 1)).card =
      3^j := by
  let W := fun (d x : ℕ) => (2:ℕ)^((range d).filter (fun r => T^[r] x % 2 = 1)).card
  induction j generalizing a b with
  | zero => simp
  | succ j ih =>
    have half (c : ℕ) :
        ∑ i ∈ range (2^j), W (j+1) (c+b*(2*i)) =
          (if c % 2 = 0 then 1 else 2) * 3^j := by
      let d := if c % 2 = 0 then b else 3*b
      have hd : d % 2 = 1 := by unfold d; split <;> omega
      have hi : (∑ i ∈ range (2^j), W j (T c + d*i)) = 3^j := ih _ _ hd
      rw [← hi, mul_sum]
      exact sum_congr rfl (fun i _ => weight_step T hT j c b i)
    change (∑ i ∈ range (2^(j+1)), W (j+1) (a+b*i)) = 3^(j+1)
    rw [pow_succ,split_pairs,half]
    have hr (i : ℕ) : a+b*(2*i+1) = (a+b)+b*(2*i) := by ring
    simp only [hr]
    rw [half,pow_succ]
    split_ifs <;> omega

/-- A first-moment bound for the excess odd count on the progression 5 modulo 9. -/
lemma sparse (q : ℕ) :
    let T := fun x : ℕ => if x % 2 = 0 then x / 2 else (3*x+1)/2
    let E := (range (2^(8*q))).filter fun i =>
      5*q < ((range (8*q)).filter (fun r => T^[r] (5+9*i) % 2 = 1)).card
    E.card * 2^(5*q+1) ≤ 3^(8*q) := by
  intro T E
  let W := fun i : ℕ => (2:ℕ)^((range (8*q)).filter (fun r => T^[r] (5+9*i) % 2 = 1)).card
  calc
    _ = ∑ _i ∈ E, (2:ℕ)^(5*q+1) := by rw [sum_const,smul_eq_mul]
    _ ≤ ∑ i ∈ E, W i := by
      apply sum_le_sum
      intro i hi
      exact Nat.pow_le_pow_right (by decide) (mem_filter.mp hi).2
    _ ≤ ∑ i ∈ range (2^(8*q)), W i :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    _ = 3^(8*q) := weight_total T (fun _ => rfl) _ 5 9 (by decide)

/-- Either produce a prefix or restrict the starting index to an exponentially thin set. -/
lemma sieve (q : ℕ) (hq : 0 < q) :
    let T := fun x : ℕ => if x % 2 = 0 then x / 2 else (3*x+1)/2
    ∃ E : Finset ℕ, E.card * 2^(5*q+1) ≤ 3^(8*q) ∧
      ∀ i : ℕ, i < 2^(8*q) →
        let n := 5+9*i
        (∃ j : ℕ, 1 ≤ j ∧
          27 * ((range j).filter (fun r => T^[r] n % 2 = 1)).card ≤ 17*j) ∨
        (i ∈ E ∧ 5*q < ((range (8*q)).filter (fun r => T^[r] n % 2 = 1)).card ∧
          ∀ t : ℕ, T^[t] n ≠ 1) := by
  intro T
  let E := (range (2^(8*q))).filter fun i =>
    5*q < ((range (8*q)).filter (fun r => T^[r] (5+9*i) % 2 = 1)).card
  refine ⟨E, sparse q, ?_⟩
  intro i hi n
  by_cases hc : ∃ t : ℕ, T^[t] n = 1
  · obtain ⟨t,ht⟩ := hc
    exact Or.inl (reaches_one n t ht)
  by_cases h : 5*q < ((range (8*q)).filter (fun r => T^[r] n % 2 = 1)).card
  · exact Or.inr ⟨mem_filter.mpr ⟨mem_range.mpr hi,h⟩,h,fun t ht => hc ⟨t,ht⟩⟩
  · exact Or.inl ⟨8*q,by omega,by omega⟩

/-- Visits to 7 modulo 8 have proportion at most one quarter along arbitrarily long prefixes. -/
def H1 : Prop :=
  let T := fun v : ℕ => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2
  ∀ n : ℕ, 1000 ≤ n → n % 9 = 5 →
    n % 1024 ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231,
      239, 251, 255, 283, 303, 319, 327, 359, 383, 411, 415, 447, 463, 479, 487, 495,
      511, 539, 543, 559, 603, 615, 623, 639, 667, 671, 679, 703, 719, 743, 751, 763,
      767, 795, 799, 831, 839, 859, 871, 879, 895, 927, 935, 959, 991, 1007, 1019, 1023] : List ℕ) →
    let q := Nat.log 256 (n/9) + 1
    5*q < ((Finset.range (8*q)).filter (fun r => T^[r] n % 2 = 1)).card →
    (∀ t : ℕ, T^[t] n ≠ 1) →
    ∀ N : ℕ, ∃ j : ℕ, N ≤ j ∧
      4 * ((Finset.range j).filter (fun i => T^[i] n % 8 = 7)).card ≤ j

/-- Weighted visits to 0, 4 and 2 modulo 8 eventually have average at least three eighths. -/
def H2 : Prop :=
  let T := fun v : ℕ => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2
  ∀ n : ℕ, 1000 ≤ n → n % 9 = 5 →
    n % 1024 ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231,
      239, 251, 255, 283, 303, 319, 327, 359, 383, 411, 415, 447, 463, 479, 487, 495,
      511, 539, 543, 559, 603, 615, 623, 639, 667, 671, 679, 703, 719, 743, 751, 763,
      767, 795, 799, 831, 839, 859, 871, 879, 895, 927, 935, 959, 991, 1007, 1019, 1023] : List ℕ) →
    let q := Nat.log 256 (n/9) + 1
    5*q < ((Finset.range (8*q)).filter (fun r => T^[r] n % 2 = 1)).card →
    (∀ t : ℕ, T^[t] n ≠ 1) →
    ∃ N : ℕ, ∀ j : ℕ, N ≤ j →
      3*j ≤ 8 * (2 * ((Finset.range j).filter (fun i => T^[i] n % 4 = 0)).card +
        ((Finset.range j).filter (fun i => T^[i] n % 8 = 2)).card)

theorem main : H1 → H2 → OMA.R_Erdos1135_erdos_1135_R1_H2_R3.H2 := by
  intro h₁ h₂
  dsimp only [OMA.R_Erdos1135_erdos_1135_R1_H2_R3.H2]
  intro n hn h9 h1024
  let T := fun x : ℕ => if x % 2 = 0 then x / 2 else (3*x+1)/2
  let q := Nat.log 256 (n/9) + 1
  have hi : n/9 < 2^(8*q) := by
    rw [pow_mul]
    exact Nat.lt_pow_succ_log_self (by decide : 1 < 256) (n/9)
  obtain ⟨E,_,he⟩ := sieve q (Nat.succ_pos _)
  have choice := he (n/9) hi
  rw [show 5 + 9 * (n/9) = n by omega] at choice
  rcases choice with hw | ⟨_,hm,ha⟩
  · exact hw
  obtain ⟨N,hN⟩ := h₂ n hn h9 h1024 hm ha
  obtain ⟨j,hj,h7⟩ := h₁ n hn h9 h1024 hm ha (max N 144)
  have hge : 144 ≤ j := le_trans (le_max_right _ _) hj
  have h024 := hN j (le_trans (le_max_left _ _) hj)
  let P := fun v : ℕ => if v % 4 = 3 then 2 else if v % 2 = 1 then 1 else 0
  have hP : P n ≤ 2 := by unfold P; split_ifs <;> omega
  have hbal : 3 * ((range j).filter (fun i => T^[i] n % 2 = 1)).card +
      2 * ((range j).filter (fun i => T^[i] n % 4 = 0)).card +
      ((range j).filter (fun i => T^[i] n % 8 = 2)).card + P (T^[j] n) =
      2*j + ((range j).filter (fun i => T^[i] n % 8 = 7)).card + P n := balance n j
  refine ⟨j, by omega, ?_⟩
  change 4 * ((range j).filter (fun i => T^[i] n % 8 = 7)).card ≤ j at h7
  change 3*j ≤ 8 * (2 * ((range j).filter (fun i => T^[i] n % 4 = 0)).card +
    ((range j).filter (fun i => T^[i] n % 8 = 2)).card) at h024
  change 27 * ((range j).filter (fun i => T^[i] n % 2 = 1)).card ≤ 17 * j
  omega

end OMA.R_Erdos1135_erdos_1135_R1_H2_R3_H2_R2
