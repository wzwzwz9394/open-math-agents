import OMAStatements.S_oeis_a211480

-- Problem: A211480 (George Beck's conjecture): triples count = partitions of 4n+2 into 3 parts.
-- Credit: @bnb9001
-- Shorter proof: @micmor624 with Codex, gpt-6

open Finset OMA.S_oeis_a211480

/-
Since x - y = 1 - 3(y + z), the positive differences are 1, 4, 7, ...
and the negative ones are -2, -5, -8, ... . Encode the former by the odd
first parts and the latter by the even ones. The gap between the first
two parts records the smaller of x and y translated by n.
-/
theorem OMA.solution : type_of% @OMA.S_oeis_a211480.main := by
  intro n
  let encode (v : ℤ × ℤ × ℤ) :=
    let d := v.2.1 + v.2.2
    let r := (if d ≤ 0 then 1 - 2*d else 2*d).toNat
    let s := r + (n + min v.1 v.2.1).toNat
    (r, s, 4*n + 2 - r - s)
  let decode (v : ℕ × ℕ × ℕ) : ℤ × ℤ × ℤ :=
    let m := (v.2.1 : ℤ) - v.1 - n
    let k : ℤ := (v.1 / 2 : ℕ)
    if v.1 % 2 = 1 then (m + 3*k + 1, m, -m - k)
    else (m, m + 3*k - 1, 1 - m - 2*k)
  unfold a p3
  apply card_bij' (fun v _ => encode v) (fun v _ => decode v)
  all_goals
    rintro ⟨x, y, z⟩ h
    simp only [encode, decode, mem_filter, mem_product, mem_Icc, Prod.mk.injEq] at *
    split_ifs <;> try simp only [Prod.mk.injEq] at *
  all_goals omega
