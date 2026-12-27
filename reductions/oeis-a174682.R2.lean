import OMAStatements.S_oeis_a174682

-- Reduction oeis-a174682.R2 of A174682: Positive integers which cannot be represented as half-sums (averages) of two primes with prime subscripts.
-- Credit: @teamwong111

/-!
# Separating the prime subscript condition from ordinary Goldbach

For N = 2n, take the primes A below N and the prime-indexed primes T below N
as subsets of ℤ/Nℤ. Write P = |A|, S = |T|. Count ordered pairs x, -x in
A by G, those with x in T by M, and those with both entries in T by D.
Since the representatives are positive and less than N, each such pair
sums to N as natural numbers.

The two distribution estimates below allow losses relative to the global
proportion S/P. For b = P 1_T - S 1_A, inversion gives

    Re ∑ (𝓕 b)² = N (P² D - 2 P S M + S² G).

The mixed count bound limits the loss in the middle term to S² G / 4
relative to M = S G / P. The signed sum allows a further loss of S² G / 2
after dividing by N. Both estimates are vacuous when G vanishes. We prove the
quantitative transfer inequality 4 P² D ≥ S² G and use ordinary eventual
Goldbach for positivity. The estimates are sufficient conditions only.
-/

namespace OMA.R_oeis_a174682_R2

open Finset OMA.S_oeis_a174682
open scoped ZMod

/-- Eventual binary Goldbach, without any restriction on prime indices. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n ≥ B, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n

/-- Among first summands of Goldbach pairs, the prime-indexed proportion
is at least seven eighths of the global proportion whenever G is positive. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n ≥ B, ∀ [NeZero (2 * n)],
    let A := univ.filter fun x : ZMod (2 * n) => x.val.Prime
    let T := A.filter fun x => (primeCount x.val).Prime
    let G := (A.filter fun x => -x ∈ A).card
    let M := (T.filter fun x => -x ∈ A).card
    7 * (T.card : ℝ) * G ≤ 8 * (A.card : ℝ) * M

/-- A one-sided bound on the signed Fourier sum of the centered weights.
The real part of the complex square is the difference of the squared
real and imaginary parts. -/
def H3 : Prop :=
  ∃ B : ℕ, ∀ n ≥ B, ∀ [NeZero (2 * n)],
    let A := univ.filter fun x : ZMod (2 * n) => x.val.Prime
    let T := A.filter fun x => (primeCount x.val).Prime
    let G := (A.filter fun x => -x ∈ A).card
    let b : ZMod (2 * n) → ℝ := fun x =>
      (if x ∈ T then (A.card : ℝ) else 0) - (if x ∈ A then (T.card : ℝ) else 0)
    (-((↑(2 * n : ℕ) : ℝ) * (T.card : ℝ) ^ 2 * G)) ≤
      2 * (∑ k, (𝓕 (fun x => (b x : ℂ)) k) ^ 2).re

variable {N : ℕ} [NeZero N]

/-- The unnormalized Fourier matrix is symmetric. -/
lemma dft_swap (f g : ZMod N → ℂ) :
    ∑ k, 𝓕 f k * g k = ∑ j, f j * 𝓕 g j := by
  simp only [ZMod.dft_apply, smul_eq_mul, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  rw [mul_comm j k]
  ring

/-- Bilinear inversion pairs each term with its reflection. -/
lemma signed_square (b : ZMod N → ℝ) :
    (∑ k, (𝓕 (fun x => (b x : ℂ)) k) ^ 2).re =
      (N : ℝ) * ∑ x, b x * b (-x) := by
  have h (f : ZMod N → ℂ) :
      ∑ k, (𝓕 f k) ^ 2 = (N : ℂ) * ∑ x, f x * f (-x) := by
    simp only [sq]
    rw [dft_swap, ZMod.dft_dft, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    change f x * ((N : ℂ) • f (-x)) = _
    rw [smul_eq_mul, mul_left_comm]
  rw [h]
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_sum, ← Complex.ofReal_natCast,
    Complex.ofReal_re]

lemma pair_count (U V : Finset (ZMod N)) (c d : ℝ) :
    (∑ x, (if x ∈ U then c else 0) * (if -x ∈ V then d else 0)) =
      ((U.filter fun x => -x ∈ V).card : ℝ) * (c * d) := by
  calc
    _ = ∑ _x ∈ U.filter (fun x => -x ∈ V), c * d := by
      simp only [ite_mul, zero_mul]
      rw [Fintype.sum_ite_mem, sum_filter]
      simp only [mul_ite, mul_zero]
    _ = _ := by rw [sum_const, nsmul_eq_mul]

lemma swap_pairs {m : ℕ} (A T : Finset (ZMod m)) :
    (A.filter fun x => -x ∈ T).card = (T.filter fun x => -x ∈ A).card := by
  refine card_bij' (fun x _ => -x) (fun x _ => -x) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [mem_filter] at hx
    simp [hx.1, hx.2]
  · intro x hx
    simp only [mem_filter] at hx
    simp [hx.1, hx.2]
  · intro x _
    exact neg_neg x
  · intro x _
    exact neg_neg x

/-- The signed second moment has two identical mixed terms. -/
lemma centered_identity (A T : Finset (ZMod N)) (P S : ℝ) :
    let b : ZMod N → ℝ := fun x =>
      (if x ∈ T then P else 0) - (if x ∈ A then S else 0)
    ∑ x, b x * b (-x) =
      P ^ 2 * (T.filter fun x => -x ∈ T).card -
      2 * P * S * (T.filter fun x => -x ∈ A).card +
      S ^ 2 * (A.filter fun x => -x ∈ A).card := by
  dsimp only
  simp only [sub_mul, mul_sub, sum_sub_distrib, pair_count, swap_pairs A T]
  ring

lemma transfer (A T : Finset (ZMod N)) :
    let P : ℝ := A.card
    let S : ℝ := T.card
    let G : ℝ := (A.filter fun x => -x ∈ A).card
    let M : ℝ := (T.filter fun x => -x ∈ A).card
    let D : ℝ := (T.filter fun x => -x ∈ T).card
    let b : ZMod N → ℝ := fun x =>
      (if x ∈ T then P else 0) - (if x ∈ A then S else 0)
    7 * S * G ≤ 8 * P * M →
    -((N : ℝ) * S ^ 2 * G) ≤ 2 * (∑ k, (𝓕 (fun x => (b x : ℂ)) k) ^ 2).re →
    S ^ 2 * G ≤ 4 * P ^ 2 * D := by
  intro P S G M D b hM hE
  rw [signed_square, show ∑ x, b x * b (-x) =
    P ^ 2 * D - 2 * P * S * M + S ^ 2 * G from centered_identity A T P S] at hE
  have hn : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hs : 0 ≤ S := Nat.cast_nonneg _
  apply le_of_mul_le_mul_left _ hn
  linarith only [hE, mul_le_mul_of_nonneg_left hM (mul_nonneg hn.le hs)]

lemma residue_pair (h : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N) :
    let A := univ.filter fun x : ZMod N => x.val.Prime
    0 < (A.filter fun x => -x ∈ A).card := by
  intro A
  obtain ⟨p, q, hp, hq, he⟩ := h
  have hv : (p : ZMod N).val = p :=
    ZMod.val_natCast_of_lt (by have := hq.pos; omega)
  have : NeZero (p : ZMod N) := ⟨ZMod.val_pos.mp (by rw [hv]; exact hp.pos)⟩
  have hqv : (-(p : ZMod N)).val = q := by
    rw [ZMod.val_neg_of_ne_zero, hv]
    omega
  exact card_pos.mpr ⟨(p : ZMod N), by simp [A, hv, hqv, hp, hq]⟩

lemma three_mem (h : 3 < N) :
    let A := univ.filter fun x : ZMod N => x.val.Prime
    let T := A.filter fun x => (primeCount x.val).Prime
    0 < T.card := by
  intro A T
  have hc : primeCount 3 = 2 := by
    unfold primeCount
    decide
  have hv := ZMod.val_natCast_of_lt h
  apply card_pos.mpr
  refine ⟨((3 : ℕ) : ZMod N), ?_⟩
  simp only [T, A, mem_filter, mem_univ, hv, hc, Nat.prime_three, Nat.prime_two, and_self]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a174682.main := by
  rintro ⟨B₁, h₁⟩ ⟨B₂, h₂⟩ ⟨B₃, h₃⟩
  refine (Set.finite_Iio (max 2 (max B₁ (max B₂ B₃)))).subset ?_
  intro n hn
  rw [Set.mem_Iio]
  by_contra! h
  have hN : 3 < 2 * n := by omega
  have : NeZero (2 * n) := ⟨by omega⟩
  let A := univ.filter fun x : ZMod (2 * n) => x.val.Prime
  let T := A.filter fun x => (primeCount x.val).Prime
  have hS : 0 < T.card := three_mem hN
  have hG : 0 < (A.filter fun x => -x ∈ A).card := residue_pair (h₁ n (by omega))
  have ht := transfer A T (h₂ n (by omega)) (h₃ n (by omega))
  have hd : 0 < (T.filter fun x => -x ∈ T).card := by
    by_contra! hd
    have hzero := Nat.eq_zero_of_le_zero hd
    rw [hzero, Nat.cast_zero, mul_zero] at ht
    exact (not_lt_of_ge ht) (by positivity)
  obtain ⟨x, hx⟩ := card_pos.mp hd
  simp only [T, A, mem_filter, mem_univ, true_and] at hx
  have : NeZero x := ⟨ZMod.val_pos.mp hx.1.1.pos⟩
  apply hn
  refine ⟨x.val, (-x).val, hx.1, hx.2, ?_⟩
  rw [ZMod.val_neg_of_ne_zero, Nat.add_sub_of_le (ZMod.val_lt x).le]

end OMA.R_oeis_a174682_R2
