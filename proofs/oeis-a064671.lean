import OMAStatements.S_oeis_a064671
import Mathlib

open OMA.S_oeis_a064671 Fin Finset
abbrev S := ℕ × Finset (ZMod 12)
def δ (s : S) (d : ℕ) : S := ((s.1 <<< d ||| s.1 >>> d) % 2^13, s.2.image (· + (d : ZMod 12)) ∪ s.2.image (· - (d : ZMod 12)))
def c : ℕ → S → ℕ
  | 0, s => if s.1.testBit 6 then 1 else 0
  | n + 1, s => c n (δ s 0) + c n (δ s 1) + c n (δ s 2) + c n (δ s 3)
theorem w : ∃ R : Finset S, (64, {0}) ∈ R ∧ ∀ s ∈ R, (s.1.testBit 6 ↔ 0 ∈ s.2) ∧ (∀ d : Fin 4, δ s d ∈ R) ∧ c 6 s + 37 * c 4 s + 52 * c 2 s = 10 * c 5 s + 64 * c 3 s + 16 * c 1 s := ⟨(fun R => R ∪ R.biUnion fun s => univ.image fun d : Fin 4 => δ s d)^[4] {(64, {0})}, by decide +kernel⟩
noncomputable def R := w.choose
def z := w.choose_spec.2
def t : ∀ n, (Fin n → Fin 4) → S
  | 0, _ => (64, {0})
  | n + 1, f => δ (t n (tail f)) (f 0)
theorem L (n) : ∀ m, ∑ f, c m (t n f) = c (m + n) (64, {0}) := by
  induction n with
  | zero => simp [t]
  | succ n ih =>
    intro m
    rw [show m + (n+1) = m + 1 + n by ring, ← ih, ← (consEquiv fun _ => Fin 4).sum_comp, Fintype.sum_prod_type, sum_comm]
    simp only [sum_univ_four]
    rfl
def D {n} (f : Fin n → Fin 4) (k : ℤ) := ∃ e : Fin n → Bool, ∑ i, (if e i then (f i : ℤ) else -f i) = k
theorem I (n f) : t n f ∈ R ∧ (∀ j : ℕ, (t n f).1.testBit j → D f (j-6)) ∧ ∀ k : ℤ, D f k → (k : ZMod 12) ∈ (t n f).2 := by
  induction n with
  | zero =>
    refine ⟨w.choose_spec.1, fun j h => ?_, by simp [t, D]⟩
    rw [show (t 0 f).1 = 2^6 from rfl, Nat.testBit_two_pow] at h
    obtain rfl : 6 = j := by simpa using h
    simp [D]
  | succ n ih =>
    have := ih (tail f)
    have h k : D f k ↔ D (tail f) (k - f 0) ∨ D (tail f) (k + f 0) := by
      simp [D, exists_fin_succ_pi, sum_univ_succ, tail]
      rw [or_comm]
      congr! 3 <;> grind
    refine ⟨(z _ this.1).2.1 _, fun j => ?_, fun k => ?_⟩ <;> simp only [t, δ, h, Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    · have a := this.2.1 (j - f 0)
      have b := this.2.1 (f 0 + j)
      push_cast at *
      grind
    · have a := this.2.2 (k - f 0)
      have b := this.2.2 (k + f 0)
      push_cast at a b
      grind
theorem A (n) : a n + 1 = c n (64, {0}) := by
  rw [← zero_add n, ← L, zero_add]
  have e (f : Fin n → Fin 4) : (∃ S, ∑ i ∈ S, (f i : ℕ) = ∑ i ∈ Sᶜ, (f i : ℕ)) ↔ D f 0 := by
    constructor
    · rintro ⟨S, h⟩
      use (· ∈ S)
      zify at h
      simp [sum_ite, filter_notMem_eq_sdiff, ← compl_eq_univ_sdiff, h]
    · rintro ⟨e, h⟩
      use univ.filter (e ·)
      zify
      simp [sum_ite, compl_filter] at *
      grind
  have (f : Fin n → Fin 4) : D f 0 ↔ (t n f).1.testBit 6 := by
    have := I n f
    have := (z _ this.1).1
    have := I n f
    exact ⟨fun h => by have := this.2.2 0 h; simp_all, fun h => by simpa using this.2.1 6 h⟩
  simp only [c, a, e, this, ← card_filter]
  rw [← card_erase_add_one (a := 0) (s := {f | (t n f).1.testBit 6})]
  · congr
    ext
    simp
  · simp [← this, D]
theorem h (n) : a (6+n) + 1 + 37 * (a (4+n) + 1) + 52 * (a (2+n) + 1) = 10 * (a (5+n) + 1) + 64 * (a (3+n) + 1) + 16 * (a (1+n) + 1) := by
  simp only [A, ← L, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun f _ => (z _ (I n f).1).2.2
theorem OMA.solution : type_of% @OMA.S_oeis_a064671.main := by
  have v : a 1 + 1 = 1 ∧ a 2 + 1 = 4 ∧ a 3 + 1 = 19 ∧ a 4 + 1 = 92 ∧ a 5 + 1 = 421 := by simp only [A]; decide +kernel
  constructor
  · intro n k
    suffices 2 * (a n : ℤ) = (2^n - 2) * (1 + 2^n - n) by omega
    induction n using Nat.strong_induction_on with | _ n ih =>
    rcases n with _ | _ | _ | _ | _ | _ | n
    iterate 6 grind
    have := h n
    have g j (h : j < 5) := ih (n+1+j) (by omega) (by omega)
    have := g 0
    have := g 1
    have := g 2
    have := g 3
    have := g 4
    clear g v ih k
    simp [pow_succ, add_assoc] at *
    generalize (2:ℤ)^n = x at *
    zify at *
    grind
  · intro n; grind [h (n-6)]
