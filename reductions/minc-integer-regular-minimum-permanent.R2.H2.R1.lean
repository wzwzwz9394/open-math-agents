import OMAReductions.R_minc_integer_regular_minimum_permanent_R2

-- Source: https://yair-lavi.com/mincs-list/conjecture-24/
-- Credit: @qixingyiguan
namespace OMA.R_minc_integer_regular_minimum_permanent_R2_H2_R1
open OMA.S_minc_integer_regular_minimum_permanent Finset

/-- Rule out a minimum of maximum entry two with strictly uphill repair switches. -/
def H1 : Prop :=
  ∀ n k : ℕ, 3 ≤ k → k ≤ n → ∀ X : Matrix (Fin n) (Fin n) ℕ,
    IsLineRegular n k X →
    (∀ Y, IsLineRegular n k Y → X.permanent ≤ Y.permanent) →
    (∀ i j, X i j ≤ 2) → (∃ i j, 2 ≤ X i j) →
    (∀ i j, 2 ≤ X i j → (∃ t, X i t = 0) ∧
      ∀ t, X i t = 0 → (∃ s, X s j < X s t) ∧
        ∀ s, X s j < X s t →
          let Y : Matrix (Fin n) (Fin n) ℕ := fun r u =>
            if r = i then (if u = j then X r u - 1 else if u = t then X r u + 1 else X r u)
            else if r = s then (if u = j then X r u + 1 else if u = t then X r u - 1 else X r u)
            else X r u
          X.permanent < Y.permanent) → False

/-- Rule out the corresponding obstruction with an entry at least three. -/
def H2 : Prop :=
  ∀ n k : ℕ, 3 ≤ k → k ≤ n → ∀ X : Matrix (Fin n) (Fin n) ℕ,
    IsLineRegular n k X →
    (∀ Y, IsLineRegular n k Y → X.permanent ≤ Y.permanent) →
    (∃ i j, 3 ≤ X i j) →
    (∀ i j, 2 ≤ X i j → (∃ t, X i t = 0) ∧
      ∀ t, X i t = 0 → (∃ s, X s j < X s t) ∧
        ∀ s, X s j < X s t →
          let Y : Matrix (Fin n) (Fin n) ℕ := fun r u =>
            if r = i then (if u = j then X r u - 1 else if u = t then X r u + 1 else X r u)
            else if r = s then (if u = j then X r u + 1 else if u = t then X r u - 1 else X r u)
            else X r u
          X.permanent < Y.permanent) → False

private lemma changeTwo {n : ℕ} (f g : Fin n → ℕ) (a b : Fin n) (h : a ≠ b)
    (he : ∀ x, x ≠ a → x ≠ b → f x = g x) :
    (∑ x, f x) + (g a + g b) = (∑ x, g x) + (f a + f b) := by
  have e (x : Fin n) :
      f x + ((if x = a then g a else 0) + (if x = b then g b else 0)) =
      g x + ((if x = a then f a else 0) + (if x = b then f b else 0)) := by
    by_cases ha : x = a
    · subst x; simp [h,add_comm]
    by_cases hb : x = b
    · subst x; simp [h.symm,add_comm]
    simp [ha,hb,he x ha hb]
  simpa only [sum_add_distrib,sum_ite_eq',mem_univ,if_true] using
    sum_congr (s₁ := univ) rfl (fun x _ => e x)

theorem main : H1 → H2 → OMA.R_minc_integer_regular_minimum_permanent_R2.H2 := by
  classical
  intro h₁ h₂ n k hk hkn A hA
  let E := fun X : Matrix (Fin n) (Fin n) ℕ => ∑ i, ∑ j, (X i j)^2
  have ex : ∃ p : ℕ, ∃ X, IsLineRegular n k X ∧ X.permanent = p :=
    ⟨_,A,hA,rfl⟩
  obtain ⟨U,hu,pu⟩ := Nat.find_spec ex
  have ex' : ∃ e : ℕ, ∃ X, IsLineRegular n k X ∧ X.permanent = Nat.find ex ∧ E X = e :=
    ⟨_,U,hu,pu,rfl⟩
  obtain ⟨X,hx,px,exx⟩ := Nat.find_spec ex'
  have minP (Y) (hy : IsLineRegular n k Y) : X.permanent ≤ Y.permanent := by
    rw [px]
    exact Nat.find_min' ex ⟨Y,hy,rfl⟩
  refine ⟨X,hx,?_,minP A hA⟩
  by_contra bad
  have rep : ∃ i j, 2 ≤ X i j := by
    by_contra! h
    apply bad
    intro i j
    have := h i j
    omega
  suffices stable : ∀ i j, 2 ≤ X i j → (∃ t, X i t = 0) ∧
      ∀ t, X i t = 0 → (∃ s, X s j < X s t) ∧
        ∀ s, X s j < X s t →
          let Y : Matrix (Fin n) (Fin n) ℕ := fun r u =>
            if r = i then (if u = j then X r u - 1 else if u = t then X r u + 1 else X r u)
            else if r = s then (if u = j then X r u + 1 else if u = t then X r u - 1 else X r u)
            else X r u
          X.permanent < Y.permanent by
    by_cases big : ∃ i j, 3 ≤ X i j
    · exact h₂ n k hk hkn X hx minP big stable
    · push Not at big
      exact h₁ n k hk hkn X hx minP (fun i j => by have := big i j; omega) rep stable
  intro i j hij
  constructor
  · by_contra! h
    have lt : (∑ _u : Fin n, (1 : ℕ)) < ∑ u, X i u :=
      sum_lt_sum (fun u _ => Nat.pos_of_ne_zero (h u)) ⟨j,mem_univ _,hij⟩
    rw [hx.1 i] at lt
    simp at lt
    omega
  intro t hit
  have hjt : j ≠ t := by intro h; subst t; omega
  constructor
  · by_contra! h
    have lt : (∑ r, X r t) < ∑ r, X r j :=
      sum_lt_sum (fun r _ => h r) ⟨i,mem_univ _,by omega⟩
    rw [hx.2 t,hx.2 j] at lt
    omega
  intro s hst
  have hsi : s ≠ i := by intro h; subst s; omega
  let Y : Matrix (Fin n) (Fin n) ℕ := fun r u =>
    if r = i then (if u = j then X r u - 1 else if u = t then X r u + 1 else X r u)
    else if r = s then (if u = j then X r u + 1 else if u = t then X r u - 1 else X r u)
    else X r u
  change X.permanent < Y.permanent
  have rows (r u : Fin n) (hr : r ≠ i) (hr' : r ≠ s) : Y r u = X r u := by
    simp [Y,hr,hr']
  have cols (r u : Fin n) (hu : u ≠ j) (hu' : u ≠ t) : Y r u = X r u := by
    simp [Y,hu,hu']
  have yij : Y i j = X i j - 1 := by simp [Y]
  have yit : Y i t = X i t + 1 := by simp [Y,hjt.symm]
  have ysj : Y s j = X s j + 1 := by simp [Y,hsi]
  have yst : Y s t = X s t - 1 := by simp [Y,hsi,hjt.symm]
  have hy : IsLineRegular n k Y := by
    constructor
    · intro r
      have e := changeTwo (Y r) (X r) j t hjt (cols r)
      rw [hx.1 r] at e
      by_cases hr : r = i
      · subst r; omega
      by_cases hs : r = s
      · subst r; omega
      rw [rows r j hr hs,rows r t hr hs] at e
      omega
    · intro u
      have e := changeTwo (fun r => Y r u) (fun r => X r u) i s hsi.symm
        (fun r => rows r u)
      rw [hx.2 u] at e
      by_cases hj : u = j
      · subst u; omega
      by_cases ht : u = t
      · subst u; omega
      rw [cols i u hj ht,cols s u hj ht] at e
      omega
  have lower : E Y < E X := by
    have er (r : Fin n) := changeTwo (fun u => (Y r u)^2) (fun u => (X r u)^2)
      j t hjt (fun u hu hv => by rw [cols r u hu hv])
    have ee := changeTwo (fun r => ∑ u, (Y r u)^2) (fun r => ∑ u, (X r u)^2)
      i s hsi.symm (fun r hr hs => sum_congr rfl (fun u _ => by rw [rows r u hr hs]))
    have dec (a b : ℕ) (h : b+1 = a) : b^2 + 2*a = a^2 + 1 := by rw [← h]; ring
    have inc (a b : ℕ) (h : b = a+1) : b^2 = a^2 + 2*a + 1 := by rw [h]; ring
    have d₁ := dec (X i j) (Y i j) (by omega)
    have d₂ := dec (X s t) (Y s t) (by omega)
    have d₃ := inc (X s j) (Y s j) ysj
    have d₄ := inc (X i t) (Y i t) yit
    unfold E
    have ei := er i
    have es := er s
    omega
  by_contra! h
  have pe := (minP Y hy).antisymm h
  exact lower.not_ge (exx.symm ▸ Nat.find_min' ex' ⟨Y,hy,pe.symm.trans px,rfl⟩)

end OMA.R_minc_integer_regular_minimum_permanent_R2_H2_R1
