import OMAStatements.S_oeis_a265284
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open OMA.S_oeis_a265284

-- Grow the alternating middle from both ends so that the two
-- updates of the boundary are independent of its length.
def D : ℕ → List Bool → List Bool
  | 0,w => w
  | k+1,w => true :: false :: D k (true :: false :: w)

theorem transfer (k w t) (h : scan true false (w ++ [false,false]) = false :: t) :
    scan true false (D k w ++ [false,false]) = false :: D k t := by
  induction k generalizing w t with
  | zero => exact h
  | succ k ih =>
    simp only [D,List.cons_append,scan]
    rw [ih (true::false::w) (true::false::t) (by simp [scan,rule94,h])]
    rfl

def E (k) := true::true::false::D k [true,true]
def O (k) := true::true::true::false::D k [true,true,true]

theorem rows (k) : row (2*k+2) = E k ∧ row (2*k+3) = O k := by
  have e (n) : next (E n) = O n := by
    simp only [next,E,List.cons_append,scan]
    rw [transfer n _ [true,true,true] (by decide)]
    rfl
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    rw [Nat.mul_succ]
    have d : row (2*k+4) = E (k+1) := by
      rw [row,ih.2]
      simp only [next,O,List.cons_append,scan]
      rw [transfer k _ [true,false,true,true] (by decide)]
      rfl
    exact ⟨d,(congrArg next d).trans (e _)⟩

theorem form (n) : 4*a (n+1) = 2*((n:ℤ)+1)^2 + 12*(n+1) - (-1)^(n+1) + 1 := by
  have t (k w) : ones (D k w) = 2*k + ones w := by
    induction k generalizing w <;> simp [D,ones, *]
    omega
  induction n with
  | zero => decide
  | succ n ih =>
    rw [a]
    obtain ⟨k,rfl|rfl⟩ : ∃ k, n=2*k ∨ n=2*k+1 := ⟨n/2,by omega⟩
    · rw [(rows k).1]
      simp [E,ones,t,pow_succ,pow_mul] at *
      linarith
    · rw [(rows k).2]
      simp [O,ones,t,pow_succ,pow_mul] at *
      linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a265284.main := by
  have f (n) (h : 0<n) : 4*a n = 2*(n:ℤ)^2+12*n-(-1)^n+1 := by
    cases n with
    | zero => omega
    | succ n => simpa using form n
  have r (k) : a (k+5) = 2*a (k+4) - 2*a (k+2) + a (k+1) := by
    have p := form (k+4)
    have q := form (k+3)
    have s := form (k+1)
    have t := form k
    norm_num [pow_add] at p q s t
    linarith
  refine ⟨f,?_,?_,?_,?_⟩
  · intro n h g; have := f n (by omega); rw [g.neg_one_pow] at this; linarith
  · intro n g; have := f n g.pos; rw [g.neg_one_pow] at this; linarith
  · intro n h; obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' h; exact r k
  · rintro (_|_|_|_|_|k) <;> try decide
    simp [productCoeff,numeratorCoeff]
    linarith [r k]
