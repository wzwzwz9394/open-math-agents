import OMAStatements.S_oeis_a289243
import Mathlib

open OMA.S_oeis_a289243 Real

inductive G : ℝ → ℕ → List ℕ → List ℕ → Prop
  | z {x n u v} : |x| < √2 → n = 0 → G x n u v
  | o {x n u v} : |x| < √2 → G (x + 1 - √2) (n - 1) u v → G x n (0 :: u) (0 :: v)
  | i {x n u v} : |x| < √2 → G (x + 1) (n - 1) (0 :: u) (0 :: v) → G x n (1 :: 0 :: u) (1 :: 0 :: v)

lemma s : √2 ^ 2 = 2 ∧ 1 < √2 ∧ √2 < 3 / 2 := by norm_num [lt_sqrt, sqrt_lt']

lemma p {x} (_ : |x| < √2) : |(1 - √2 / 2) * x| < √2 - 1 := by
  rw [abs_mul, abs_of_pos] <;> nlinarith [s]

lemma l {x n u v} : G x n u v → ∀ y m, y = (1 - √2 / 2) * x → m ≤ n / 2 * 3 → G y m (step u) (step v)
  | .o a (.o _ k) | .o a (.i _ k) | .i a (.o _ k) => by grind [intro G, step, abs_lt.1 (p a), s, l k]
  | .z a _ | .o a (.z _ _) | .i a (.z _ _) => by grind [G, p a]

lemma t {x n u v} (h : G x n u v) : u.take n = v.take n ∧ n ≤ u.length ∧ |x + n - √2 * (u.take n).count 0| < √2 := by
  induction h <;> cases ‹ℕ› <;> simp at * <;> grind

lemma j : ∀ k, ∀ m ≤ k + 4, G 0 m (iter (k + 1)) (iter (k + 2))
  | 0 => by grind (gen := 20) [intro G, s, iter, step]
  | k + 1 => fun m _ => l (j k _ le_rfl) _ m (by simp) (by lia)

abbrev C := Nat.count (W · = 0)

lemma K : ∀ n, C n = ((iter (n + 1)).take n).count 0
  | 0 => rfl
  | n + 1 => by grind [K n, t (j n (n + 1) (by lia)), W, List.take_succ]

lemma k : ∀ n ≥ 1, |a n / n - √2| ≤ 2 / n ∧ -1 < √2 - a n / n ∧ √2 - a n / n ≤ -1 + √2
  | n + 1, _ => by
    have h n := K n ▸ (t (j n n (by lia))).2.2
    obtain ⟨q, rfl, e⟩ : ∃ q, C q = n ∧ a (n + 1) = q + 1 := ⟨_, Nat.count_nth fun f => by
      have := h (2 * n + 2)
      have := Nat.count_le_card f (2 * n + 2)
      by_contra!
      rify [C, abs_lt] at *
      nlinarith [s], rfl⟩
    have : (C q : ℝ) ≤ q := mod_cast Nat.count_le _
    simp [e, abs_le]
    field_simp
    grind [s, h q]

theorem OMA.solution : type_of% @OMA.S_oeis_a289243.main :=
  ⟨tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm' (Filter.eventually_atTop.2 ⟨1, (k · · |>.1)⟩) (tendsto_const_div_atTop_nhds_zero_nat 2)), (k · · |>.2)⟩
