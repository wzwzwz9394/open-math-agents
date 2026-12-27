import OMAStatements.S_oeis_a272911
import Mathlib

open OMA.S_oeis_a272911

lemma P : ∀ k d, L (2 * k) * L (2 * k + d) = L (d + 4 * k) + L d ∧ L (2 * k + 1) * L (2 * k + 1 + d) = L (d + 4 * k + 2) - L d
  | 0, d => by grind [L]
  | k + 1, d => by grind [L, P k (d + 2), P k (d + 3)]

lemma D : ∀ d, L (d + 4) - L d = 5 * (d + 2).fib
  | 0 | 1 => rfl
  | d + 2 => by grind [L, D d, D (d + 1), Nat.fib_add_two]

lemma Q n : 0 < L n ∧ L n ≤ 2 * L (n + 1) ∧ L (n + 2) = L n + L (n + 1) := by
  induction n <;> grind [L]

lemma V a b : L (b + 2) ≤ L (a + 1) ∨ L (a + 2) ≤ L (b + 1) ∨ a = b :=
  have m := monotone_nat_of_le_succ (f := (L <| · + 1)) fun n => by grind [Q n]
  (lt_trichotomy a b).elim (.inr <| .inl <| m ·) (·.elim (.inr <| .inr ·) (.inl <| m ·))

lemma W r k : 0 < L r ∧ 2 * L r ≤ L (r + 4 * k + 3) ∧ L (r + 4 * k + 3) < L (r + 4 * k + 4) := by
  induction k <;> grind [L, Q r]

lemma J {r p k q s} (e : r + 4 * k = s) (f : p + 4 * q = s) (g : L r < L p) : FProduct (L p - L r) ∨ ∃ c, p = c + 4 ∧ L r < L c := by
  obtain ⟨j, rfl | rfl⟩ : ∃ j, r = p + 4 * j ∨ p = r + 4 * j + 4 := ⟨max (q - k) (k - q - 1), by lia⟩
  · cases j <;> grind [W p ‹_›]
  cases j
  · exact .inl ⟨5, _, by lia, by lia, D r⟩
  · exact .inr ⟨_, rfl, by grind [W r ‹_›]⟩

lemma N r k : Mem (L (r + 4 * k + 4) + L r) ∧ Mem (L (r + 4 * k + 2) - L r) :=
  ⟨⟨_, _, by lia, by lia, (P (k + 1) r).1.symm⟩, _, _, by lia, by lia, (P k r).2.symm⟩

lemma M {x} : Mem x → ∃ r k, x = L (r + 1) ∨ x = L (r + 4 * k + 4) + L r ∨ x = L (r + 4 * k + 6) - L r := by
  rintro ⟨i, j, _, _, rfl⟩
  wlog h : i ≤ j
  · grind
  obtain ⟨d, rfl⟩ := Nat.le.dest h
  obtain ⟨_ | k, rfl | rfl⟩ := i.even_or_odd'
  · lia
  · use d, 0
    grind [L]
  all_goals
    use d, k
    grind [P (k + 1) d]

lemma G : ∀ n, Mem (L n) ∨ FProduct (L n)
  | 0 => .inr ⟨3, 1, by decide⟩
  | n + 1 => by grind [N n 0, L]

theorem OMA.solution : type_of% @OMA.S_oeis_a272911.main := by
  rintro x y ⟨h, hx, hy, H⟩
  have Z {z} (_ : Mem z) : z ≤ x ∨ y ≤ z := by grind
  have F r k := (N r k).imp Z Z
  have ⟨r, k, u⟩ := M hx
  have ⟨p, q, v⟩ := M hy
  have := W r k
  have := W p q
  generalize e : r + 4 * k = s, f : p + 4 * q = t at *
  clear H Z
  obtain rfl | rfl | rfl := u <;> obtain rfl | rfl | rfl := v
  · grind [V r p, F (r + 1) 0, G r, Q r, Q (r + 1), Q p]
  · grind [V r (t + 3), F (t + 3) 0, G p, L]
  · grind [V r (t + 4), W (p + 1) q, F (p + 1) q, L]
  · have : L (p + 1) = L (s + 5) := by grind [V p (s + 3), F (s + 4) 0, L]
    rcases r with _ | r
    · cases k
      · grind [G 0, L]
      · grind [L, W 4 ‹_›, F 4 ‹_›]
    · grind [L, W r k, F r (k + 1)]
  · obtain rfl : t = s := by grind [V (t + 3) (s + 3), F (t + 3) 0, L]
    obtain h | ⟨c, rfl, h⟩ := J e f (by grind)
    grind
    grind [F c (q + 1), W c 0]
  · obtain rfl : s = t + 1 := by grind [V (t + 4) (s + 3), F (t + 4) 0, L]
    rcases k with _ | k
    · rcases q with _ | q
      · grind [G (p + 3), L]
      · grind [L, W (p + 4) q, W p 0, F (p + 4) (q + 1)]
    · grind [L, W (r + 4) k, W r 0, F (r + 4) k]
  · grind [V p (s + 4), F (s + 5) 0, L, G r]
  · grind [V (t + 3) (s + 4), F (s + 5) 0, L]
  · obtain rfl : s = t := by grind [V (t + 4) (s + 4), F (s + 5) 0, L]
    obtain h | ⟨c, rfl, h⟩ := J f e (by grind)
    · grind
    · grind [F c (k + 2), W c 0]
