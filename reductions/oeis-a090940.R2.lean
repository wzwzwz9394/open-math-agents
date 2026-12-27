import OMAStatements.S_oeis_a090940

/-!
# A090940: moving least omission and a fixed intercept

Write S_n for the sum after n terms. At a return of intercept p
and slope 2h we have

    S_n = n (p + 2h (n+1)),    S_n + p = (n+1) (p + 2h n).

H1 asks only for the first equality at arbitrarily large times
for the then least missing odd prime. It says nothing about the
primality of the new average. H2 concerns a fixed intercept at
recurrent returns, independently of whether p has appeared.
It asks for a prime lower endpoint of one such pair after time p.
These are sufficient conditions, with no claim of necessity.

We use the prefix membership identity from R1 (history below).
We do not require successful selection at every step. At a single admissible time n ≥ p,
every smaller choice is excluded by congruence modulo n+1.
Earlier empty candidate sets do not affect this comparison.
-/

namespace OMA.R_oeis_a090940_R2

open OMA.S_oeis_a090940

private theorem forced (l : List ℕ) (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2)
    (fresh : p ∉ l) (late : p ≤ l.length)
    (div : l.length + 1 ∣ l.sum + p)
    (avg : Nat.Prime ((l.sum + p) / (l.length + 1))) : nextTerm l = p := by
  let S := {x : ℕ | x.Prime ∧ x ≠ 2 ∧ x ∉ l ∧
    (l.length + 1) ∣ (l.sum + x) ∧ Nat.Prime ((l.sum + x) / (l.length + 1))}
  have mem : p ∈ S := ⟨hp, h2, fresh, div, avg⟩
  change sInf S = p
  have le := Nat.sInf_le mem
  have chosen : sInf S ∈ S := Nat.sInf_mem ⟨_, mem⟩
  have diff : l.length + 1 ∣ p - sInf S := by
    rw [← Nat.add_sub_add_left l.sum p (sInf S)]
    exact Nat.dvd_sub div chosen.2.2.2.1
  by_contra ne
  have large := Nat.le_of_dvd (show 0 < p - sInf S by omega) diff
  omega

private theorem repeat_bounded (P : ℕ → ℕ → Prop) (b : ℕ)
    (h : ∀ B, ∃ n ≥ B, ∃ p ≤ b, P n p) :
    ∃ p ≤ b, ∀ B, ∃ n ≥ B, P n p := by
  induction b with
  | zero =>
    refine ⟨0, le_rfl, ?_⟩
    intro B
    obtain ⟨n, hn, p, hp, ok⟩ := h B
    have e : p = 0 := by omega
    exact ⟨n, hn, e ▸ ok⟩
  | succ b ih =>
    by_cases top : ∀ B, ∃ n ≥ B, P n (b+1)
    · exact ⟨_, le_rfl, top⟩
    push_neg at top
    obtain ⟨C, hC⟩ := top
    have lower : ∀ B, ∃ n ≥ B, ∃ p ≤ b, P n p := by
      intro B
      obtain ⟨n, hn, p, hp, ok⟩ := h (max B C)
      have ne : p ≠ b+1 := by
        intro e
        exact hC n ((le_max_right B C).trans hn) (e ▸ ok)
      exact ⟨n, (le_max_left B C).trans hn, p, by omega, ok⟩
    obtain ⟨p, hp, rest⟩ := ih lower
    exact ⟨p, by omega, rest⟩

private theorem history {p n : ℕ} : p ∈ prefSeq n ↔ ∃ i < n, a i = p := by
  induction n with
  | zero => simp [prefSeq]
  | succ n ih =>
    rw [prefSeq, List.mem_append, List.mem_singleton, ih]
    constructor
    · rintro (⟨i, hi, e⟩ | e)
      · exact ⟨i, by omega, e⟩
      · exact ⟨n, by omega, e.symm⟩
    · rintro ⟨i, hi, e⟩
      by_cases eq : i = n
      · subst i
        exact Or.inr e.symm
      · exact Or.inl ⟨i, by omega, e⟩

def H1 : Prop :=
  ∀ B : ℕ, ∃ n ≥ B, ∃ p h : ℕ,
    p.Prime ∧ p ≠ 2 ∧ p ∉ prefSeq n ∧
    (∀ q < p, Nat.Prime q → q ≠ 2 → q ∈ prefSeq n) ∧
    (prefSeq n).sum = n * (p + 2*h*(n+1))

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 →
    (∀ B : ℕ, ∃ n ≥ B, ∃ h : ℕ, (prefSeq n).sum = n * (p + 2*h*(n+1))) →
    ∃ n ≥ p, ∃ h : ℕ, (prefSeq n).sum = n * (p + 2*h*(n+1)) ∧
      Nat.Prime (p + 2*h*n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a090940.main := by
  intro moving fixed b hb hb2
  by_contra missing
  let P := fun n p : ℕ => p.Prime ∧ p ≠ 2 ∧ p ∉ prefSeq n ∧
    ∃ h : ℕ, (prefSeq n).sum = n * (p + 2*h*(n+1))
  have bounded : ∀ B, ∃ n ≥ B, ∃ p ≤ b, P n p := by
    intro B
    obtain ⟨n, hn, p, h, hp, hp2, fresh, least, eq⟩ := moving B
    have pb : p ≤ b := by
      by_contra! lt
      obtain ⟨i, _, e⟩ := history.mp (least b lt hb hb2)
      exact missing ⟨i, e⟩
    exact ⟨n, hn, p, pb, hp, hp2, fresh, h, eq⟩
  obtain ⟨p, _, recur⟩ := repeat_bounded P b bounded
  obtain ⟨_, _, hp, hp2, _⟩ := recur 0
  obtain ⟨n, late, h, eq, prime⟩ := fixed p hp hp2 (by
    intro B
    obtain ⟨n, hn, _, _, _, h⟩ := recur B
    exact ⟨n, hn, h⟩)
  have len : ∀ k, (prefSeq k).length = k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simp [prefSeq, ih]
  have sum : (prefSeq n).sum + p = ((prefSeq n).length + 1) * (p + 2*h*n) := by
    rw [eq, len]
    ring
  have fresh : p ∉ prefSeq n := by
    intro seen
    obtain ⟨i, hi, e⟩ := history.mp seen
    obtain ⟨m, hm, _, _, absent, _⟩ := recur n
    exact absent (history.mpr ⟨i, hi.trans_le hm, e⟩)
  have chosen : a n = p := forced _ p hp hp2 fresh (by rwa [len]) ⟨_, sum⟩ (by
    rw [sum, Nat.mul_div_cancel_left _ (Nat.succ_pos _)]
    exact prime)
  obtain ⟨m, hm, _, _, absent, _⟩ := recur (n+1)
  exact absent (history.mpr ⟨n, hm, chosen⟩)

end OMA.R_oeis_a090940_R2
