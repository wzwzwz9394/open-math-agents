import OMAStatements.S_kagey_060_sign_patterns_fibonacci
import Mathlib

/-! `W l` is the set of words of the nonempty subsequences of `l`. A word of `x :: y :: l` is empty, or starts with the sign `b` of
`x < y` and continues with a word of `y :: l`, or starts with the other sign and continues with a word of `l`, since both chosen
entries cannot then be `x` and `y`. So `|W| + 1` is at most the Fibonacci number, by its recurrence. In the list
`h (n - 1), …, h 1, h 0`, where `h n = ± (n + 1)` with alternating signs, the sign between an entry and any later one depends only
on the first of the two, and every step is an equality.
Credit: @Briggs599 for the first proof (#368481) and @IvanTrendafilov for the version before this one (#374917). -/

open OMA.S_kagey_060_sign_patterns_fibonacci Set

def W (l : List ℝ) := {w | ∃ x s, (x :: s).Sublist l ∧ signWord (x :: s) = w}

def V (x y : ℝ) l := insert [] ((decide (x < y) :: ·) '' W (y :: l) ∪ ((!decide (x < y)) :: ·) '' W l)

theorem u x y l : W (x :: y :: l) ⊆ V x y l := by
  rintro _ ⟨a, _ | ⟨b, s⟩, i, rfl⟩
  · simp [V, signWord]
  by_cases e : decide (a < b) = decide (x < y)
  · exact .inr (.inl ⟨_, ⟨b, s, i.tail, rfl⟩, by grind [signWord]⟩)
  · exact .inr (.inr ⟨_, ⟨b, s, by grind, rfl⟩, by grind [signWord]⟩)

theorem c x y l : (V x y l).encard + 1 = ((W (y :: l)).encard + 1) + ((W l).encard + 1) := by
  rw [V, encard_insert_of_notMem (by simp), encard_union_eq, List.cons_injective.encard_image,
    List.cons_injective.encard_image]
  · ring
  · simp [disjoint_left]

theorem b x : (W [x]).encard + 1 = Nat.fib 3 := by
  have : W [x] = {[]} := by ext; simp [W, signWord, eq_comm]
  simp [this, Nat.fib, one_add_one_eq_two]

theorem f : ∀ l, (W l).encard + 1 ≤ (l.length + 2).fib
  | [] => by simp [W]
  | [x] => (b x).le
  | x :: y :: l => by
    grw [u, c, f, f, ← Nat.cast_add, add_comm]
    simp [Nat.fib_add_two]

noncomputable def h (n : ℕ) : ℝ := bif n.bodd then -(n + 1) else n + 1

noncomputable def A : ℕ → List ℝ
  | 0 => []
  | n + 1 => h n :: A n

theorem a n : (A n).length = n ∧ (A n).Nodup ∧ ∀ x ∈ A n, |x| ≤ n := by
  induction n with
  | zero => simp [A]
  | succ n i => grind [A, h, Nat.cast_add_one]

theorem d n x (i : x ∈ A n) : decide (h n < x) = n.bodd := by
  grind [h, a n]

theorem g : ∀ n, (W (A n)).encard + 1 = (n + 2).fib
  | 0 => by simp [W, A]
  | 1 => b _
  | n + 2 => by
    have e : W (A (n + 2)) = V (h (n + 1)) (h n) (A n) := by
      refine (u ..).antisymm ?_
      rw [V, d (n + 1) _ (List.mem_cons_self ..)]
      rintro _ (rfl | ⟨_, ⟨z, t, k, rfl⟩, rfl⟩ | ⟨_, ⟨z, t, k, rfl⟩, rfl⟩)
      · exact ⟨h n, [], by simp [A], rfl⟩
      · exact ⟨_, z :: t, k.cons_cons _, by rw [signWord, d (n + 1) z (k.subset (by simp))]⟩
      · exact ⟨_, z :: t, (k.cons_cons _).cons _, by rw [signWord, d n z (k.subset (by simp))]; simp⟩
    rw [e, c, ← A, g (n + 1), g n, ← Nat.cast_add, add_comm, ← Nat.fib_add_two]

theorem w {l : List ℝ} (h : l ≠ []) : (words l).ncard = ((W l).encard + 1).toNat - 2 := by
  let x :: l := l
  have : words (x :: l) = W (x :: l) \ {[]} := by
    ext w
    constructor
    · rintro ⟨_ | ⟨a, _ | ⟨b, s⟩⟩, i, j, rfl⟩ <;> grind [W, signWord]
    · rintro ⟨⟨a, _ | ⟨b, s⟩, i, rfl⟩, j⟩ <;> grind [words, signWord]
  rw [← encard_diff_singleton_add_one (show [] ∈ W (x :: l) from ⟨x, [], by simp, rfl⟩), this, ncard]
  generalize encard _ = e
  cases e <;> simp [add_assoc, one_add_one_eq_two]
  rfl

theorem OMA.solution : type_of% @OMA.S_kagey_060_sign_patterns_fibonacci.main := by
  refine fun n h => ⟨⟨A n, (a n).1, (a n).2.1, ?_⟩, ?_⟩
  · rw [w, g, ENat.toNat_coe]
    have := (a n).1
    grind
  · rintro _ ⟨l, rfl, -, rfl⟩
    rw [w (by grind)]
    exact Nat.sub_le_sub_right (ENat.toNat_le_of_le_coe (f l)) 2
