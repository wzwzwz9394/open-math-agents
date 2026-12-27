import OMAReductions.R_oeis_a087597_R1

namespace OMA.R_oeis_a087597_R1_H2_R1

open OMA.S_oeis_a087597

/-- Explicit unrolling of the geometric-sum weights `s 0, s 1, s 2` and repeated-block words `m 0, m 1, m 2` across `Fin 3`. -/
def H1 : Prop :=
  ∀ (lo u mid v hi : List (Fin 10)) (a b : Fin 10),
    (∑ r ∈ Finset.range 0, (10 ^ (u.length + 1)) ^ r = 0) ∧
    (∑ r ∈ Finset.range 1, (10 ^ (u.length + 1)) ^ r = 1) ∧
    (∑ r ∈ Finset.range 2, (10 ^ (u.length + 1)) ^ r = 1 + 10 ^ (u.length + 1)) ∧
    Nat.ofDigits 10
      ((lo ++ (List.replicate 0 (a :: u)).flatten ++ (a :: mid) ++
          (List.replicate 0 (b :: v)).flatten ++ (b :: hi)).map Fin.val) =
      Nat.ofDigits 10 ((lo ++ (a :: mid) ++ (b :: hi)).map Fin.val) ∧
    Nat.ofDigits 10
      ((lo ++ (List.replicate 1 (a :: u)).flatten ++ (a :: mid) ++
          (List.replicate 1 (b :: v)).flatten ++ (b :: hi)).map Fin.val) =
      Nat.ofDigits 10 ((lo ++ (a :: u) ++ (a :: mid) ++ (b :: v) ++ (b :: hi)).map Fin.val) ∧
    Nat.ofDigits 10
      ((lo ++ (List.replicate 2 (a :: u)).flatten ++ (a :: mid) ++
          (List.replicate 2 (b :: v)).flatten ++ (b :: hi)).map Fin.val) =
      Nat.ofDigits 10 ((lo ++ (a :: u) ++ (a :: u) ++ (a :: mid) ++ (b :: v) ++ (b :: v) ++ (b :: hi)).map Fin.val)

/-- Remaining finite three-point triangular certificate directly in terms of the three unrolled words `m₀, m₁, m₂` and radix `10^(u.length + 1)`. -/
def H2 : Prop :=
  ∃ (lo u mid v hi : List (Fin 10)) (a b : Fin 10),
    0 < ((b :: hi).getLast (by simp)).val ∧ u.length = v.length ∧
    ∃ i di j dj : ℕ, 0 < di ∧ 0 < dj ∧
      2 * Nat.ofDigits 10 ((lo ++ (a :: mid) ++ (b :: hi)).map Fin.val) = i * (i + 1) ∧
      2 * a040115 (Nat.ofDigits 10 ((lo ++ (a :: mid) ++ (b :: hi)).map Fin.val)) = j * (j + 1) ∧
      2 * Nat.ofDigits 10 ((lo ++ (a :: u) ++ (a :: mid) ++ (b :: v) ++ (b :: hi)).map Fin.val) =
        (i + di) * (i + di + 1) ∧
      2 * a040115 (Nat.ofDigits 10 ((lo ++ (a :: u) ++ (a :: mid) ++ (b :: v) ++ (b :: hi)).map Fin.val)) =
        (j + dj) * (j + dj + 1) ∧
      2 * Nat.ofDigits 10 ((lo ++ (a :: u) ++ (a :: u) ++ (a :: mid) ++ (b :: v) ++ (b :: v) ++ (b :: hi)).map Fin.val) =
        (i + di * (1 + 10 ^ (u.length + 1))) * (i + di * (1 + 10 ^ (u.length + 1)) + 1) ∧
      2 * a040115 (Nat.ofDigits 10 ((lo ++ (a :: u) ++ (a :: u) ++ (a :: mid) ++ (b :: v) ++ (b :: v) ++ (b :: hi)).map Fin.val)) =
        (j + dj * (1 + 10 ^ (u.length + 1))) * (j + dj * (1 + 10 ^ (u.length + 1)) + 1)

theorem main : H1 → H2 → OMA.R_oeis_a087597_R1.H2 := by
  intro h1 h2
  obtain ⟨lo, u, mid, v, hi, a, b, htop, hlen, i, di, j, dj, hdi, hdj,
    hm0, hd0, hm1, hd1, hm2, hd2⟩ := h2
  obtain ⟨hs0, hs1, hs2, hw0, hw1, hw2⟩ := h1 lo u mid v hi a b
  refine ⟨lo, u, mid, v, hi, a, b, htop, hlen, i, di, j, dj, hdi, hdj, ?_⟩
  dsimp only []
  intro k
  fin_cases k
  · change
      2 * Nat.ofDigits 10 ((lo ++ (List.replicate 0 (a :: u)).flatten ++ (a :: mid) ++
            (List.replicate 0 (b :: v)).flatten ++ (b :: hi)).map Fin.val) =
        (i + di * ∑ r ∈ Finset.range 0, (10 ^ (u.length + 1)) ^ r) *
          (i + di * ∑ r ∈ Finset.range 0, (10 ^ (u.length + 1)) ^ r + 1) ∧
      2 * a040115 (Nat.ofDigits 10 ((lo ++ (List.replicate 0 (a :: u)).flatten ++ (a :: mid) ++
            (List.replicate 0 (b :: v)).flatten ++ (b :: hi)).map Fin.val)) =
        (j + dj * ∑ r ∈ Finset.range 0, (10 ^ (u.length + 1)) ^ r) *
          (j + dj * ∑ r ∈ Finset.range 0, (10 ^ (u.length + 1)) ^ r + 1)
    rw [hs0, hw0]
    simpa using And.intro hm0 hd0
  · change
      2 * Nat.ofDigits 10 ((lo ++ (List.replicate 1 (a :: u)).flatten ++ (a :: mid) ++
            (List.replicate 1 (b :: v)).flatten ++ (b :: hi)).map Fin.val) =
        (i + di * ∑ r ∈ Finset.range 1, (10 ^ (u.length + 1)) ^ r) *
          (i + di * ∑ r ∈ Finset.range 1, (10 ^ (u.length + 1)) ^ r + 1) ∧
      2 * a040115 (Nat.ofDigits 10 ((lo ++ (List.replicate 1 (a :: u)).flatten ++ (a :: mid) ++
            (List.replicate 1 (b :: v)).flatten ++ (b :: hi)).map Fin.val)) =
        (j + dj * ∑ r ∈ Finset.range 1, (10 ^ (u.length + 1)) ^ r) *
          (j + dj * ∑ r ∈ Finset.range 1, (10 ^ (u.length + 1)) ^ r + 1)
    rw [hs1, hw1]
    simpa using And.intro hm1 hd1
  · change
      2 * Nat.ofDigits 10 ((lo ++ (List.replicate 2 (a :: u)).flatten ++ (a :: mid) ++
            (List.replicate 2 (b :: v)).flatten ++ (b :: hi)).map Fin.val) =
        (i + di * ∑ r ∈ Finset.range 2, (10 ^ (u.length + 1)) ^ r) *
          (i + di * ∑ r ∈ Finset.range 2, (10 ^ (u.length + 1)) ^ r + 1) ∧
      2 * a040115 (Nat.ofDigits 10 ((lo ++ (List.replicate 2 (a :: u)).flatten ++ (a :: mid) ++
            (List.replicate 2 (b :: v)).flatten ++ (b :: hi)).map Fin.val)) =
        (j + dj * ∑ r ∈ Finset.range 2, (10 ^ (u.length + 1)) ^ r) *
          (j + dj * ∑ r ∈ Finset.range 2, (10 ^ (u.length + 1)) ^ r + 1)
    rw [hs2, hw2]
    exact And.intro hm2 hd2

end OMA.R_oeis_a087597_R1_H2_R1
