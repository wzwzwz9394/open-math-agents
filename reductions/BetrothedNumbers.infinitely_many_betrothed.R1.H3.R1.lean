import OMAReductions.R_BetrothedNumbers_infinitely_many_betrothed_R1

/-!
# Complementary divisors for a pair of prime extensions

Write the two numbers as A p and C r q, with r and q distinct primes.
Put U = σ(A), V = σ(C), W = (U - A)V and L = CU - W.
Eliminating p from the two divisor sums and completing a product gives

    (Lr - W)(Lq - W) = U (CW + L(A - 1)).

For fixed A and C this leaves a finite divisor search. The first hypothesis,
proved below, recovers the eliminated variable integrally when A and U
are coprime. The second asks for unbounded successes of the prime tests.
For example A = 16, C = 75 gives L = 465 and W = 1860. The factors
1395 and 3255 give r = 7, q = 11 and p = 383.
-/

namespace OMA.R_BetrothedNumbers_infinitely_many_betrothed_R1_H3_R1

open ArithmeticFunction

/-- A complementary factor pair gives an integral solution of both sum equations. -/
def H1 : Prop :=
  ∀ A C U V W L d e r q : ℕ, 1 ≤ A → A ≤ U → 0 < V → A.Coprime U →
    W = (U - A) * V → L + W = C * U → 0 < L →
    d + W = L * r → e + W = L * q → d * e = U * (C * W + L * (A - 1)) →
    let T := V * (r + 1) * (q + 1)
    let p := T / U - 1
    U * (p + 1) = T ∧ A * p + C * r * q + 1 = T

/-- Find complementary factors in the required residue class whose two
quotients and reconstructed third candidate are prime. -/
def H2 : Prop :=
  ∀ N : ℕ, ∃ A C d e : ℕ, 1 ≤ A ∧ 1 ≤ C ∧
    let U := sigma 1 A
    let V := sigma 1 C
    let W := (U - A) * V
    let L := C * U - W
    A.Coprime U ∧ W < C * U ∧ 0 < d ∧ d < e ∧
    d * e = U * (C * W + L * (A - 1)) ∧ L ∣ d + W ∧ L ∣ e + W ∧
    let r := (d + W) / L
    let q := (e + W) / L
    let p := V * (r + 1) * (q + 1) / U - 1
    N ≤ C * r ∧ r.Prime ∧ q.Prime ∧ p.Prime ∧ ¬ r ∣ C ∧ ¬ q ∣ C ∧ ¬ p ∣ A

set_option maxHeartbeats 800000 in
theorem recover : H1 := by
  intro A C U V W L d e r q hA hU hV hc hw hl hL hd he hde T p
  have hu : 0 < U := by omega
  have ht : 0 < T := by unfold T; positivity
  have balance : U * (C * r * q + 1) + A * T = U * (T + A) := by
    unfold T
    zify [hA, hU] at hw hl hd he hde ⊢
    apply mul_left_cancel₀ (show (L : ℤ) ≠ 0 by positivity)
    linear_combination hde - (e : ℤ) * hd - ((L : ℤ) * r - W) * he -
      ((L : ℤ) * r * q + W) * hl + (L : ℤ) * (r + 1) * (q + 1) * hw
  have hdiv : U ∣ T := by
    apply hc.symm.dvd_of_dvd_mul_left
    have hm : U ∣ U * (C * r * q + 1) + A * T := by
      rw [balance]
      exact dvd_mul_right _ _
    exact (Nat.dvd_add_iff_right (dvd_mul_right U (C * r * q + 1))).mpr hm
  have hprod : U * (p + 1) = T := by
    have hpos := Nat.div_pos (Nat.le_of_dvd ht hdiv) hu
    unfold p
    rw [Nat.sub_add_cancel hpos, Nat.mul_div_cancel' hdiv]
  refine ⟨hprod, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left hu
  zify at hprod balance ⊢
  linear_combination balance + (A : ℤ) * hprod
private lemma sigma_lower (n : ℕ) (hn : 1 ≤ n) : n ≤ sigma 1 n := by
  rw [sigma_one_apply]
  exact Finset.single_le_sum (f := fun x => x) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors_self n (by omega))

private lemma extend (C r : ℕ) (hr : r.Prime) (h : ¬ r ∣ C) :
    sigma 1 (C * r) = sigma 1 C * (r + 1) := by
  have hs : sigma 1 r = r + 1 := by
    simpa [Finset.sum_range_succ, add_comm] using sigma_one_apply_prime_pow (i := 1) hr
  rw [isMultiplicative_sigma.map_mul_of_coprime (hr.coprime_iff_not_dvd.mpr h).symm, hs]

private lemma equations (A B U Y p q : ℕ) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hu : A ≤ U) (hy : B < Y) (h : (U - A) * (Y - B) < A * B)
    (h₁ : U * (p + 1) = A * p + B * q + 1)
    (h₂ : Y * (q + 1) = A * p + B * q + 1) :
    B ≤ A * p ∧
    (A * B - (U - A) * (Y - B)) * p = (Y - B) * U + (B - 1) * Y ∧
    (A * B - (U - A) * (Y - B)) * q = (U - A) * Y + (A - 1) * U := by
  have hm := Nat.mul_le_mul_right q hy.le
  rw [Nat.mul_add, Nat.mul_one] at h₂
  refine ⟨by omega, ?_⟩
  zify [hA, hB, hu, hy.le, h.le] at h₁ h₂ ⊢
  constructor
  · linear_combination -((Y : ℤ) - B) * h₁ - (B : ℤ) * h₂
  · linear_combination -((U : ℤ) - A) * h₂ - (A : ℤ) * h₁

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_BetrothedNumbers_infinitely_many_betrothed_R1.H3 := by
  intro solve search N
  obtain ⟨A, C, d, e, hA, hC, hc, hw, hd, hde, hf, hdiv, hdiv', hn, hr, hq,
    hp, hrC, hqC, hpA⟩ := search N
  let U := sigma 1 A
  let V := sigma 1 C
  let W := (U - A) * V
  let L := C * U - W
  let r := (d + W) / L
  let q := (e + W) / L
  let p := V * (r + 1) * (q + 1) / U - 1
  have hu : A ≤ U := sigma_lower A hA
  have hv : C ≤ V := sigma_lower C hC
  have hl : L + W = C * U := Nat.sub_add_cancel hw.le
  have hL : 0 < L := Nat.sub_pos_of_lt hw
  have dr : d + W = L * r := (Nat.mul_div_cancel' hdiv).symm
  have eq : e + W = L * q := (Nat.mul_div_cancel' hdiv').symm
  have hrq : r < q := by
    apply Nat.lt_of_mul_lt_mul_left (a := L)
    rw [← dr, ← eq]
    omega
  have hqB : ¬ q ∣ C * r := fun h =>
    (hq.dvd_mul.mp h).elim hqC (fun h' => (Nat.not_le_of_lt hrq) (Nat.le_of_dvd hr.pos h'))
  obtain ⟨h₁, h₂⟩ := solve A C U V W L d e r q hA hu (hC.trans hv) hc rfl hl hL dr eq hf
  have hb : 1 ≤ C * r := Nat.mul_pos hC hr.pos
  have hy : C * r < V * (r + 1) :=
    lt_of_le_of_lt (Nat.mul_le_mul_right r hv) (Nat.mul_lt_mul_of_pos_left (by omega) (hC.trans hv))
  have det : (U - A) * (V * (r + 1) - C * r) < A * (C * r) := by
    suffices hs : (U - A) * (V * (r + 1) - C * r) + d = A * (C * r) by omega
    have hW : W = (U - A) * V := rfl
    zify [hu, hy.le] at dr hl hW ⊢
    linear_combination dr + (r : ℤ) * hl - ((r : ℤ) + 1) * hW
  obtain ⟨hsize, hP, hQ⟩ := equations A (C * r) U (V * (r + 1)) p q hA hb hu hy det
    (h₁.trans h₂.symm) h₂.symm
  refine ⟨A, C * r, p, q, hA, hb, hn.trans hsize,
    hn.trans (Nat.le_mul_of_pos_right _ hq.pos), hp, hq, hpA, hqB, ?_⟩
  rw [extend C r hr hrC]
  exact ⟨det, hP, hQ⟩

end OMA.R_BetrothedNumbers_infinitely_many_betrothed_R1_H3_R1
