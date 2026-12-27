import OMAStatements.S_oeis_a337184
import Mathlib

open OMA.S_oeis_a337184 Nat
instance : DecidablePred IsTerm := fun m => inferInstanceAs (Decidable (_ ∧ _))
abbrev C := count IsTerm
def T (p : ℕ → Prop) [DecidablePred p] (q : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | n+1, x, c => q x c && T p q n (x+1) (c+if p x then 1 else 0)
theorem t {p : ℕ → Prop} [DecidablePred p] {q n x} (h : T p q n x (count p x)) (y) (h1 : x ≤ y) (h2 : y < x+n) : q y (count p y) := by
  induction n generalizing x <;> simp_all only [T, ← count_succ, Bool.and_eq_true] <;> grind
abbrev g (d m : ℕ) := m%10 ≠ 0 ∧ m%10 ∣ m ∧ d ∣ m
def w (d : ℕ) := [0,1177,525,523,357,252,231,199,210,193].getD d 0
theorem D (d) (h : d < 10) (h0 : 0 < d) (x) : w d*x ≤ 2520*count (g d) x+8118 ∧ 2520*count (g d) x ≤ w d*x+12419 := by
  have a := t (p := g d) (x := 0) ((by decide +kernel : ∀ d < 10, T (g d) (fun x c => w d*x ≤ 2520*c+8118 ∧ 2520*c ≤ w d*x+12419 ∧ (x=2520 → c = w d)) 2521 0 0) d h)
  simp only [decide_eq_true_eq] at a
  induction x using Nat.strong_induction_on with | _ x H
  by_cases h' : x < 2520
  · grind
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h')
  have : count (g d) (2520+y) = w d+count (g d) y := by
    rw [count_add, (a 2520 (by simp) (by simp)).2.2 rfl]
    congr! 2
    funext k
    have v d (_ : d < 10) (_ : 0 < d) : d ∣ 2520+k ↔ d ∣ k := by interval_cases d <;> omega
    rw [g, g, show (2520+k)%10 = k%10 by omega, v d h h0]
    exact propext (and_congr_right fun i => by rw [v _ (by omega) (by omega)])
  have := H y (by omega)
  grind
theorem E (k d y) (h : d < 10) (h0 : 0 < d) (h1 : d*10^k ≤ y) (h2 : y ≤ (d+1)*10^k) : w d*y+2520*C (d*10^k) ≤ 2520*C y+w d*(d*10^k)+20537 ∧ 2520*C y+w d*(d*10^k) ≤ 2520*C (d*10^k)+w d*y+20537 := by
  have : C y+count (g d) (d*10^k) = count (g d) y+C (d*10^k) := by
    induction y, h1 using le_induction with
    | base => omega
    | succ y i H =>
      have : 0 < d*10^k := by positivity
      have := log_eq_of_pow_le_of_lt_pow (by nlinarith : 10^k ≤ y) (by rw [pow_succ]; nlinarith)
      have : IsTerm y ↔ g d y := by
        rw [IsTerm, List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, ← List.getD_eq_getElem?_getD, getD_digits _ _ (by simp), digits_len _ _ (by simp) (by grind), this, add_tsub_cancel_right, Nat.div_eq_of_lt_le i h2, mod_eq_of_lt h]
        grind
      simp only [C, count_succ, this] at H ⊢
      omega
  have := D d h h0 y
  have := D d h h0 (d*10^k)
  omega
theorem P (k) : let B := 10^(k+3); 385*B ≤ 2520*C B ∧ 2520*C B ≤ 430*B ∧ ∀ x ≤ B, 226 < x → 3*C x+2 ≤ x ∧ x ≤ 7*C x := by
  induction k with
  | zero =>
    have a := t (p := IsTerm) (x := 0) (by decide +kernel : T IsTerm (fun x c => (226 < x → 3*c+2 ≤ x ∧ x ≤ 7*c) ∧ (x=1000 → c=168)) 1001 0 0)
    simp only [decide_eq_true_eq] at a
    simp
    grind
  | succ k H =>
    have e x (d : Fin 9) := E (k+3) (d+1) x (by omega) (by omega)
    have : 0 < 10^k := by positivity
    have : 1000 ≤ 10^(k+3) := by grind
    rw [show 10^(k+1+3) = 10*10^(k+3) by ring]
    generalize 10^(k+3) = B at *
    have f (d : Fin 9) := e ((d+1+1)*B) d (by grind) le_rfl
    simp [Fin.forall_fin_succ, w] at f
    refine ⟨by omega, by omega, fun x hx h => ?_⟩
    have e := e x
    simp [Fin.forall_fin_succ, w] at e
    grind
theorem OMA.solution : type_of% @OMA.S_oeis_a337184.main := by
  intro n h
  have p x := (P x).2.2 x ((by omega : x ≤ x+3).trans (Nat.lt_pow_self (by simp)).le)
  unfold C at p
  have i : (setOf IsTerm).Infinite := fun hf => by
    obtain ⟨c, hc⟩ : ∃ c, ∀ n, count IsTerm n ≤ c := ⟨_, count_le_card hf⟩
    grind [hc (7*(c+99))]
  exact ⟨(count_le_iff_le_nth i (a := 3*n+1)).1 (by grind), nth_lt_of_lt_count (by grind)⟩
