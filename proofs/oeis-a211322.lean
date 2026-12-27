import OMAStatements.S_oeis_a211322
import Mathlib

open OMA.S_oeis_a211322 Fin Finset
def G {n} (q : Fin (n+1) → ℤ) (i j : Fin (n+1)) : ℤ := (-1)^i.val * (-1)^j.val * ((q i + q j)/2)
def q {n} : ℤ ⊕ ℤ × (Fin (n+1) → Bool) → Fin (n+1) → ℤ := Sum.elim (fun c _ => c) fun p i => if p.2 i then -3 * p.1 else p.1
def H (n) : Finset (ℤ ⊕ ℤ × (Fin (n+1) → Bool)) := ({0, 2, -2, 3, -3} : Finset ℤ).disjSum (({1, -1} : Finset ℤ) ×ˢ univ.filter fun z : Fin (n+1) → Bool => ∀ i : Fin n, ¬(z i.castSucc ∧ z i.succ))
theorem V {n} {A : Fin (n+1) → Fin (n+1) → ℤ} (h : isValid n A) : (∀ i j, (A i i + A j j)%2 = 0) ∧ A = G fun i => A i i := by
  obtain ⟨-, s, h⟩ := h
  have k : ∀ i j, A i j = (-1)^j.val * A i 0 + (-1)^i.val * A 0 j - (-1)^i.val * (-1)^j.val * A 0 0 := by
    intro i
    induction i using Fin.induction with
    | zero => simp
    | succ i ih =>
      intro j
      induction j using Fin.induction with
      | zero => simp
      | succ j k =>
        have := (h i j).1
        have := ih j.succ
        have := ih j.castSucc
        simp [pow_succ] at *
        grind
  suffices ∀ i j, (A i i + A j j)%2 = 0 ∧ A i j = G (fun i => A i i) i j from ⟨fun i j => (this i j).1, funext₂ fun i j => (this i j).2⟩
  intro i j
  have := k i j
  have := k i i
  have := k j j
  have := s i 0
  have := s j 0
  have := neg_one_pow_eq_or ℤ i
  have := neg_one_pow_eq_or ℤ j
  rw [G]
  constructor <;> grind
theorem T {a b c d : ℤ} (h : valid2x2 a b c d) : a + b + c + d = 0 ∧ (a = b ∨ a = c ∨ b = c) ∧ (a = b ∨ a = d ∨ b = d) ∧ (a = c ∨ a = d ∨ c = d) ∧ (b = c ∨ b = d ∨ c = d) := by
  obtain ⟨s, h⟩ := h
  rw [← not_lt, two_lt_card] at h
  push_neg at h
  have := h a (by simp) b (by simp) c (by simp)
  have := h a (by simp) b (by simp) d (by simp)
  have := h a (by simp) c (by simp) d (by simp)
  have := h b (by simp) c (by simp) d (by simp)
  grind
theorem X {σ a b c d x : ℤ} (z : x = if a = 1 ∨ a = -1 then a else b) (o : σ = 1 ∨ σ = -1) (r : -3 ≤ a ∧ a ≤ 3) (s : -3 ≤ b ∧ b ≤ 3) (u : -3 ≤ c ∧ c ≤ 3) (w : -3 ≤ d ∧ d ≤ 3) (h : valid2x2 a (-((a+b)/2)) (-((b+a)/2)) b) (k : valid2x2 (σ * ((a+c)/2)) (-(σ * ((a+d)/2))) (-(σ * ((b+c)/2))) (σ * ((b+d)/2))) (l : a ≠ b) (e : (a+c)%2 = 0) (f : (a+d)%2 = 0) (g : (a+b)%2 = 0) : (x = 1 ∨ x = -1) ∧ (c = x ∨ c = -3 * x) ∧ (d = x ∨ d = -3 * x) ∧ (c = x ∨ d = x) := by
  have : (b = -3 * a ∧ (a = 1 ∨ a = -1)) ∨ (a = -3 * b ∧ (b = 1 ∨ b = -1)) := by
    have := (T h).2.2.1
    omega
  obtain ⟨-, t, t', p, q⟩ := T k
  subst z
  clear h k
  rcases o with rfl | rfl <;> simp only [one_mul, neg_mul, neg_neg, neg_inj] at * <;> rcases this with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> norm_num <;> omega
theorem E {n A} (k : isValid (n+1) A) : A ∈ (H (n+1)).image (G ∘ q) := by
    obtain ⟨g, e⟩ := V k
    generalize ha : (fun i => A i i) = u at e
    have f i j : (u i + u j)%2 = 0 := by simpa [← ha] using g i j
    subst e
    clear ha
    obtain ⟨r, -, k⟩ := k
    have o := neg_one_pow_eq_or ℤ
    have r i : -3 ≤ u i ∧ u i ≤ 3 := by
      have := r i
      have a := o i
      simp [G] at this
      grind
    by_cases p : ∀ i : Fin (n+1), u i.succ = u i.castSucc
    · have w : ∀ i, u i = u 0 := Fin.induction rfl (by grind)
      by_cases p : u 0 = 1 ∨ u 0 = -1
      · refine mem_image.2 ⟨.inr (u 0, fun _ => false), by simp [H, p], congrArg G ?_⟩
        ext i
        simp [q, w i]
      · refine mem_image.2 ⟨.inl (u 0), ?_, congrArg G ?_⟩
        · have := r 0
          simp [H]
          omega
        · ext i
          simp [q, w i]
    · push_neg at p
      obtain ⟨i, p⟩ := p
      obtain ⟨x, z⟩ : ∃ x, x = if u i.castSucc = 1 ∨ u i.castSucc = -1 then u i.castSucc else u i.succ := ⟨_, rfl⟩
      have v (j : Fin (n+1)) := X z (σ := (-1)^i.val * (-1)^j.val) (by have := o i; have := o j; grind) (r i.castSucc) (r i.succ) (r j.castSucc) (r j.succ) (by have := k i i; have := o i; simp [G, pow_succ] at *; grind) (by simpa [G, pow_succ] using k i j) p.symm (f _ _) (f _ _) (f _ _)
      refine mem_image.2 ⟨.inr (x, fun j => u j ≠ x), ?_, congrArg G ?_⟩
      · simp [H, (v i).1]
        grind
      · ext j
        cases j using Fin.cases with
        | zero => have := v 0; simp [q] at *; grind
        | succ j => have := v j; simp [q]; grind
theorem F {n} (x) (h : x ∈ H (n+1)) : isValid (n+1) (G (q x)) := by
  rcases x with c | ⟨x, z⟩ <;> simp [H] at h
  all_goals refine ⟨fun i j => ?_, fun i j => ?_, fun i j => ?_⟩
  all_goals have a := neg_one_pow_eq_or ℤ i
  all_goals have b := neg_one_pow_eq_or ℤ j
  · simp [G, q]; grind
  · simp [G, q]; grind
  · rcases a with a | a <;> rcases b with b | b <;> rcases h with rfl | rfl | rfl | rfl | rfl <;> simp [G, q, valid2x2, pow_succ, a, b]
  · simp [G, q]; grind
  · simp [G, q]; grind
  · have := h.2 i
    have := h.2 j
    rcases a with a | a <;> rcases b with b | b <;> rcases h.1 with rfl | rfl <;> simp [G, q, valid2x2, pow_succ, a, b] <;> split_ifs <;> simp_all
abbrev c {n} (b : Bool) (z : Fin n → Bool) : Fin (n+1) → Bool := cons b z
theorem Y (n) : ∀ b, #{z : Fin n → Bool | ∀ i, ¬(c b z (castSucc i) ∧ z i)} = Nat.fib (n + if b then 1 else 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro b
    simp only [card_filter] at *
    rw [← (consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type]
    simp [forall_fin_succ, consEquiv] at *
    cases b <;> simp_all [Nat.fib_add_two] <;> grind
theorem A (n) : a (n+1) = 5 + 2 * Nat.fib (n+4) := by
  rw [a, if_neg (by simp), Nat.subtype_card ((H (n+1)).image (G ∘ q)) fun A => ⟨fun h => by obtain ⟨x, k, rfl⟩ := mem_image.1 h; exact F x k, E⟩, card_image_of_injOn, H, card_disjSum, card_product]
  · congr 2
    simpa [forall_fin_succ] using Y (n+2) false
  have g : Function.Injective (@G (n+1)) := fun x y h => by
    ext i
    have := congrFun₂ h i i
    simp [G] at this
    grind
  refine g.comp_injOn ?_
  rintro (c | ⟨x, z⟩) h (d | ⟨y, w⟩) k e <;> simp [H, q, funext_iff] at *
  · grind
  · grind [e 0, e (succ 0), k.2 0]
  · grind [e 0, e (succ 0), h.2 0]
  · have a : x = y := by grind [e 0]
    refine ⟨a, fun i => ?_⟩
    grind [e i]
theorem OMA.solution : type_of% @OMA.S_oeis_a211322.main := by
  have o : a 0 = 0 := if_pos rfl
  constructor
  · ring_nf
    ext (_ | _ | _ | _ | n) <;> simp [A, o, Nat.fib_add_two, PowerSeries.coeff_X, PowerSeries.coeff_mul_X_pow', -eq_intCast, ← map_ofNat PowerSeries.C] <;> grind
  · rintro (_ | n) h
    · simp at h
    have := Real.sq_sqrt (show (0:ℝ) ≤ 5 by simp)
    rw [A]
    simp [Real.coe_fib_eq, Real.goldenRatio, Real.goldenConj, div_pow, pow_succ]
    field_simp
    grind
