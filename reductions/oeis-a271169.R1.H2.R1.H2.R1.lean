import OMAReductions.R_oeis_a271169_R1_H2_R1

-- PROVENANCE by Grace
-- Reduction oeis-a271169.R1.H2.R1.H2.R1 of step oeis-a271169.R1.H2.R1.H2
-- Credit: @jeremymccartycollective-ai

/-!
Eliminate representation-counting from the infinite tail `2602 < n → a n ≠ 1` using a
three-shift pigeonhole argument on the 7-term form
`rep m := ∃ t u v w x y z, t^5 + 2*u^5 + 3*v^5 + 4*w^5 + 5*x^5 + 7*y^5 + 14*z^5 = m`.

Whenever `n ≥ 32` and all three of `n`, `n - 1`, and `n - 32` lie in `rep`, lifting them with
`s = 0, 1, 2` produces three normalized 8-tuples whose sorted `(s, t)` pairs contain `0`, `1`,
and `2` respectively. An unordered pair `{s, t}` has at most two elements, so at least two of
the three normalized tuples are distinct, giving `2 ≤ a n` and hence `a n ≠ 1`.

Computation up to `500,000` finds 172 holes of `rep`, with largest hole `63416`, so `63448 =
63416 + 32` is the sharp cutoff where all three shifts exceed `63416`:

* `H1`: finite range `2602 < n ≤ 63448 → a n ≠ 1`.
* `H2`: pure 7-term existence above `63416` (no `Set.ncard` counting left).
-/

namespace OMA.R_oeis_a271169_R1_H2_R1_H2_R1

open OMA.S_oeis_a271169

private abbrev Tuple8 := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

private def normTuple (s t u v w x y z : ℕ) : Tuple8 :=
  (min s t, max s t, u, v, w, x, y, z)

private lemma normTuple_mem {n s t u v w x y z : ℕ}
    (h : s ^ 5 + t ^ 5 + 2 * u ^ 5 + 3 * v ^ 5 + 4 * w ^ 5 + 5 * x ^ 5 + 7 * y ^ 5 + 14 * z ^ 5 = n) :
    normTuple s t u v w x y z ∈
      {q : Tuple8 | P n q.1 q.2.1 q.2.2.1 q.2.2.2.1
        q.2.2.2.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2.1 q.2.2.2.2.2.2.2} := by
  refine ⟨min_le_max, ?_⟩
  rcases le_total s t with hst | hst
  · simp only [normTuple, min_eq_left hst, max_eq_right hst]
    exact h
  · simp only [normTuple, min_eq_right hst, max_eq_left hst]
    omega

private lemma rep_set_finite (n : ℕ) :
    ({q : Tuple8 | P n q.1 q.2.1 q.2.2.1 q.2.2.2.1
      q.2.2.2.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2.1 q.2.2.2.2.2.2.2}).Finite := by
  apply (Set.finite_Iic (n, n, n, n, n, n, n, n)).subset
  rintro ⟨i, j, k, l, m, o, p, q⟩ hmem
  change P n i j k l m o p q at hmem
  have he := hmem.2
  change i ≤ n ∧ j ≤ n ∧ k ≤ n ∧ l ≤ n ∧ m ≤ n ∧ o ≤ n ∧ p ≤ n ∧ q ≤ n
  have lo (r : ℕ) : r ≤ r ^ 5 := by
    by_cases hr : r = 0
    · simp [hr]
    · exact le_self_pow₀ (by omega) (by decide)
  have h1 := lo i
  have h2 := lo j
  have h3 := lo k
  have h4 := lo l
  have h5 := lo m
  have h6 := lo o
  have h7 := lo p
  have h8 := lo q
  omega

private lemma ne_one_of_two_distinct {n : ℕ} {q1 q2 : Tuple8}
    (h1 : q1 ∈ {q : Tuple8 | P n q.1 q.2.1 q.2.2.1 q.2.2.2.1
      q.2.2.2.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2.1 q.2.2.2.2.2.2.2})
    (h2 : q2 ∈ {q : Tuple8 | P n q.1 q.2.1 q.2.2.1 q.2.2.2.1
      q.2.2.2.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2.1 q.2.2.2.2.2.2.2})
    (hne : q1 ≠ q2) : a n ≠ 1 := by
  have hsub : ({q1, q2} : Set Tuple8) ⊆
      {q : Tuple8 | P n q.1 q.2.1 q.2.2.1 q.2.2.2.1
        q.2.2.2.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2.1 q.2.2.2.2.2.2.2} := by
    intro q hq
    rcases hq with rfl | rfl
    · exact h1
    · exact h2
  have hcard : 2 ≤ a n := by
    calc 2 = ({q1, q2} : Set Tuple8).ncard := (Set.ncard_pair hne).symm
      _ ≤ a n := Set.ncard_le_ncard hsub (rep_set_finite n)
  omega

private lemma ne_one_of_three_shifts {n : ℕ} (hn : 32 ≤ n)
    (r0 : ∃ t u v w x y z : ℕ, t ^ 5 + 2 * u ^ 5 + 3 * v ^ 5 + 4 * w ^ 5 + 5 * x ^ 5 + 7 * y ^ 5 + 14 * z ^ 5 = n)
    (r1 : ∃ t u v w x y z : ℕ, t ^ 5 + 2 * u ^ 5 + 3 * v ^ 5 + 4 * w ^ 5 + 5 * x ^ 5 + 7 * y ^ 5 + 14 * z ^ 5 = n - 1)
    (r2 : ∃ t u v w x y z : ℕ, t ^ 5 + 2 * u ^ 5 + 3 * v ^ 5 + 4 * w ^ 5 + 5 * x ^ 5 + 7 * y ^ 5 + 14 * z ^ 5 = n - 32) :
    a n ≠ 1 := by
  obtain ⟨t0, u0, v0, w0, x0, y0, z0, h0⟩ := r0
  obtain ⟨t1, u1, v1, w1, x1, y1, z1, h1⟩ := r1
  obtain ⟨t2, u2, v2, w2, x2, y2, z2, h2⟩ := r2
  have m0 := normTuple_mem (n := n) (s := 0) (t := t0) (u := u0) (v := v0) (w := w0) (x := x0) (y := y0) (z := z0) (by omega)
  have m1 := normTuple_mem (n := n) (s := 1) (t := t1) (u := u1) (v := v1) (w := w1) (x := x1) (y := y1) (z := z1) (by omega)
  have m2 := normTuple_mem (n := n) (s := 2) (t := t2) (u := u2) (v := v2) (w := w2) (x := x2) (y := y2) (z := z2) (by omega)
  by_cases h01 : normTuple 0 t0 u0 v0 w0 x0 y0 z0 = normTuple 1 t1 u1 v1 w1 x1 y1 z1
  · refine ne_one_of_two_distinct m0 m2 ?_
    intro h02
    have hmin01 : min 0 t0 = min 1 t1 := congrArg Prod.fst h01
    have hmax01 : max 0 t0 = max 1 t1 := congrArg (fun q : Tuple8 => q.2.1) h01
    have hmin02 : min 0 t0 = min 2 t2 := congrArg Prod.fst h02
    have hmax02 : max 0 t0 = max 2 t2 := congrArg (fun q : Tuple8 => q.2.1) h02
    omega
  · exact ne_one_of_two_distinct m0 m1 h01

/-- Finite range `2602 < n ≤ 63448`: no integer in this range has a unique representation. -/
def H1 : Prop :=
  ∀ n : ℕ, 2602 < n → n ≤ 63448 → a n ≠ 1

/-- Seven-term existence above `63416`: every `m > 63416` is represented without the first `s^5`. -/
def H2 : Prop :=
  ∀ m : ℕ, 63416 < m →
    ∃ t u v w x y z : ℕ,
      t ^ 5 + 2 * u ^ 5 + 3 * v ^ 5 + 4 * w ^ 5 + 5 * x ^ 5 + 7 * y ^ 5 + 14 * z ^ 5 = m

theorem main : H1 → H2 → OMA.R_oeis_a271169_R1_H2_R1.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 63448
  · exact h1 n hn hle
  · exact ne_one_of_three_shifts (by omega)
      (h2 n (by omega))
      (h2 (n - 1) (by omega))
      (h2 (n - 32) (by omega))

end OMA.R_oeis_a271169_R1_H2_R1_H2_R1
