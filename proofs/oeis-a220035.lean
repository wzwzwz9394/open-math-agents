import OMAStatements.S_oeis_a220035
import Mathlib

open OMA.S_oeis_a220035 Finset PowerSeries
def f (x z : ℕ) := if x = 5 then z else min z (x-1)
def s (q v : ℕ) := Nat.ofBits fun p : Fin 36 => p % 6 ≤ p.1 / 6 && (List.range 6).any fun x => f x (p%6) == v && q.testBit (6*x+p/6)
def Q := (fun l => (l ++ l.flatMap fun q => (List.range 6).map (s q)).dedup)^[4] [63*2^30]
def V : ℕ → List ℕ
  | 0 => Q.map fun q => if ∃ x : Fin 6, q.testBit (7*x) then 1 else 0
  | n+1 => Q.map fun q => ∑ v : Fin 6, (V n).getD (Q.idxOf (s q v)) 0
def u q n := (V n).getD (Q.idxOf q) 0
abbrev r (a : ℕ → ℕ) n := a (n+12) + 10 * a (n+10) + 5 * a (n+8) = 5 * a (n+11) + 10 * a (n+9) + a (n+7)
theorem N : 63*2^30 ∈ Q ∧ (∀ q ∈ Q, (∀ v : Fin 6, s q v ∈ Q) ∧ r (u q) 0) ∧ (List.range 11).map (fun i => u (63*2^30) (i+1)) = [6, 10, 21, 55, 111, 192, 302, 442, 618, 838, 1111] := by decide +kernel
theorem u' q (h : q ∈ Q) n : u q (n+1) = ∑ v : Fin 6, u (s q v) n := by
  simp [u, V, List.getD_eq_getElem?_getD, h]
theorem R n : ∀ q ∈ Q, r (u q) n := by
  induction n with
  | zero => exact fun q h => (N.2.1 q h).2
  | succ n h =>
    intro q m
    simpa only [r, sum_add_distrib, ← mul_sum, ← u' q m] using sum_congr rfl fun v (_ : v ∈ univ) => h _ ((N.2.1 q m).1 v)
def W (q n : ℕ) (w : Fin n → Fin 6) := ∃ h : ℕ → ℕ, (∀ j, h j < 6 ∧ h (j+2) ≤ h (j+1)) ∧ q.testBit (6 * h 0 + h 1) ∧ (∀ j : Fin n, f (h j) (h (j+2)) = w j) ∧ h n = h (n+1)
theorem w {q n v w} : W q (n+1) (Fin.cons v w) ↔ W (s q v) n w := by
  have t y z (_ : y < 6) (_ : z < 6) : (s q v).testBit (6*y+z) ↔ z ≤ y ∧ ∃ x < 6, f x z = v ∧ q.testBit (6*x+y) := by
    simp [s, Nat.testBit_ofBits_lt _ _ (show 6*y+z < 36 by omega), Nat.mul_add_div, Nat.mod_eq_of_lt, Nat.div_eq_of_lt, *]
  constructor <;> intro ⟨h, a, b, c, d⟩
  · simp [Fin.forall_fin_succ] at c
    exact ⟨fun j => h (j+1), by simp [a], by simp [t, a]; grind, c.2, d⟩
  · simp [t, a] at b
    obtain ⟨_, x, b⟩ := b
    exact ⟨fun j => j.casesOn x h, by rintro (_ | _ | j) <;> simp [*], by simp [*], by simp [Fin.forall_fin_succ, *], d⟩
open Classical in
theorem K n : ∀ q ∈ Q, #{w | W q n w} = u q n := by
  induction n with
  | zero =>
    intro q h
    have : W q 0 = fun _ => ∃ x : Fin 6, q.testBit (7*x) := by
      ext
      exact ⟨fun ⟨h, a, b, c⟩ => ⟨⟨h 0, (a 0).1⟩, by grind⟩, fun ⟨x, h⟩ => ⟨fun _ => x, by simp; grind⟩⟩
    simp [this, u, V, List.getD_eq_getElem?_getD, h, filter_const]
    split_ifs <;> rfl
  | succ n ih =>
    intro q m
    rw [u' q m, card_filter, ← (Fin.consEquiv fun _ => Fin 6).sum_comp, Fintype.sum_prod_type]
    simp [Fin.consEquiv, w, ← ih _ ((N.2.1 q m).1 _)]
theorem E {n} (f g : Fin n → Bool) : List.ofFn f ≤ List.ofFn g ↔ ∀ j, f j → ¬g j → ∃ p < j, ¬f p ∧ g p := by
  rw [← not_lt, List.lt_iff_exists]
  simp [Fin.forall_iff, Fin.exists_iff, Bool.le_iff_imp]
  refine ⟨fun h j => ?_, by grind⟩
  induction j using Nat.strong_induction_on with grind
theorem T {n} {A : Grid n} : IsSorted A ↔ (∀ i j k, j ≤ k → A i k → A i j) ∧ ∀ i k, i ≤ k → ∀ j, A i j → A k j := by
  simp only [IsSorted, row, col, E]
  refine ⟨fun ⟨r, c⟩ => ?_, by grind⟩
  have i i : ∀ j k, j ≤ k → A i k → A i j := by
    induction i using WellFoundedLT.induction with grind
  grind
theorem M {m i} {h : ℕ → ℕ} {A : Grid (m+1)} (a : h 0 = 5) (b : ∀ j, h (j+1) ≤ h j) (c : h (m+1) = h (m+2)) (d : ∀ i j, A i j ↔ 5 ≤ i + h (j+1)) (j) : minArray A i j ↔ 5 ≤ i + f (h j) (h (j+2)) := by
  simp only [minArray, d, decide_eq_true_iff, Near]
  have := b j
  have := b (j+1)
  refine ⟨fun e => ?_, by grind [f]⟩
  have y (l : j < m) := e i ⟨j+1, by omega⟩ (by simp)
  have z (l : 0 < i.1) (k : 0 < j.1) := e ⟨i-1, by omega⟩ ⟨j-1, by omega⟩ (by grind)
  have := e i j
  grind [f]
theorem z : ∀ x < 6, ∀ y < 6, (63*2^30).testBit (6*x+y) ↔ x = 5 := by decide
open Classical in
theorem A (m) : a (m+1) = u (63*2^30) (m+1) := by
  rw [← K _ _ N.1]
  have k : Function.Injective fun (w : Fin (m+1) → Fin 6) (i : Fin 5) j => decide (5 ≤ i + (w j : ℕ)) := by
    intro v w h
    have d : ∀ x y : Fin 6, (∀ i : Fin 5, 5 ≤ i + x.1 ↔ 5 ≤ i + y.1) → x = y := by decide
    exact funext fun j => d _ _ fun i => by simpa using congrFun₂ h i j
  rw [← card_image_of_injective _ k, a]
  congr 1
  ext B
  simp [T]
  constructor
  · rintro ⟨A, ⟨r, c⟩, rfl⟩
    have d : ∀ f : Fin 5 → Bool, (∀ i k, i ≤ k → f i → f k) → ∀ i, f i ↔ 5 ≤ i + #{i | f i} := by decide
    let h (j : ℕ) := #{i | j = 0 ∨ A i ⟨min (j-1) m, by omega⟩}
    have b (j : ℕ) i : (j = 0 ∨ A i ⟨min (j-1) m, by omega⟩) ↔ 5 ≤ i + h j := by
      simpa using d (fun i => j = 0 ∨ A i ⟨min (j-1) m, by omega⟩) (by grind) i
    have e j : h (j+1) ≤ h j := card_le_card (by grind)
    have a j : h j < 6 := Nat.lt_succ.2 (card_le_univ _)
    have g : h 0 = 5 := by simp [h]
    have l : h (m+1) = h (m+2) := by simp [h]
    clear_value h
    exact ⟨fun j => ⟨f (h j) (h (j+2)), by grind [f]⟩, ⟨h, by simp [*], (z _ (a 0) _ (a 1)).2 g, by simp, l⟩, by ext i j; rw [Bool.eq_iff_iff, M g e l fun i j => by simpa [j.is_le] using b (j+1) i]; simp⟩
  · rintro ⟨w, ⟨h, a, b, c, d⟩, rfl⟩
    have b := (z _ (a 0).1 _ (a 1).1).1 b
    refine ⟨fun i j => decide (5 ≤ i + h (j+1)), ?_, ?_⟩
    · have := antitone_nat_of_succ_le (f := fun j => h (j+1)) fun j => (a j).2
      simp
      exact ⟨fun i j k l => by grind [this l], by omega⟩
    · ext i j
      rw [Bool.eq_iff_iff, M b (by rintro (_ | j) <;> grind) d (by simp)]
      simp [c]
theorem OMA.solution : type_of% @OMA.S_oeis_a220035.main := by
  have v := N.2.2
  simp only [← A] at v
  simp [List.range_succ] at v
  have i n := R n _ N.1
  simp only [r, ← A] at i
  constructor
  · ring_nf
    ext (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n) <;> simp [v, coeff_X, coeff_mul_X_pow', -eq_intCast, ← map_ofNat C] <;> norm_num
    have := i n
    qify at this
    grind
  · intro n _
    grind [i (n-12)]
