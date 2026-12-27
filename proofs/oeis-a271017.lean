import OMAStatements.S_oeis_a271017
import Mathlib

open OMA.S_oeis_a271017 Finset PowerSeries
def g k n := if n<2^k then 2^k-1-n else n-2^k
def T : ℕ → ℕ → ℕ → ℕ
  | 0, i, j => if i=0∧j=0 then 0 else 1
  | k+1, i, j => if i<2^k∧j<2^k then T k i j else 2^k + T k (g k i) (g k j)

theorem O k : ∀ i j, T k i j=0 ↔ i=0∧j=0 := by induction k <;> grind [T]

theorem B k : ∀ i j, (T k i j<2^k ↔ i<2^k∧j<2^k) ∧ T k i j≤2^k ∧ (i+1=2^k → j<2^k → T k i j+1=2^k) ∧ (j+1=2^k → i<2^k → T k i j+1=2^k) := by
  induction k <;> grind [T, g]

theorem F k : ∀ i j x y, (x=i+1∨i=x+1) → (y=j+1∨j=y+1) → T k i j<T k x j → T k i j<T k i y → T k i j<T k x y → T k x j=T k i j+1∧T k i y=T k i j+1∧T k x y=T k i j+1 := by
  induction k with
  | zero => grind [T]
  | succ k h =>
    intro i j x y _ _
    have := h i j x y
    have b := B k
    have := h (g k i) (g k j) (g k x) (g k y)
    have := b i j
    have := b x j
    have := b i y
    have := b x y
    have := O k 0 0
    clear b
    simp only [T]
    grind (splits := 20) [g]

theorem G k : ∀ i j, T k i j<2^k → ∃ x y, (x=i+1∨i=x+1) ∧ (y=j+1∨j=y+1) ∧ (T k i j=0∧T k x j=1∧T k i y=1∧T k x y=1 ∨ T k x j≤T k i j ∧ T k i y≤T k i j ∧ T k x y≤T k i j ∧ T k x j+T k i y+T k x y+1=3*T k i j) := by
  induction k with
  | zero => exact fun i j _ => ⟨1, 1, by grind [T]⟩
  | succ k h =>
    intro i j p
    have b := B k
    have o := O k
    by_cases c : i<2^k∧j<2^k
    · obtain ⟨x,y,_⟩ := h i j (by grind [T])
      use x, y
      clear h
      grind (splits := 20) [T, g]
    by_cases z : g k i=0∧g k j=0
    · use 2*2^k-1-i, 2*2^k-1-j
      have := b i j
      have := b (2^k-1) (2^k-1)
      clear b h
      simp only [g, T] at *
      grind
    · obtain ⟨x,y,_,_,_|_⟩ := h (g k i) (g k j) (by grind [T])
      · grind
      use if i<2^k then 2^k-1-x else 2^k+x, if j<2^k then 2^k-1-y else 2^k+y
      have := b (g k i) (g k j)
      have := b x (g k j)
      have := b (g k i) y
      have := b x y
      clear b h o
      grind (splits := 20) [T, g]

theorem t : ∀ c d e f g : Bool, (251).testBit (c.toNat+2*(d.toNat+e.toNat+f.toNat+g.toNat)) = (!(d&&e&&f&&g)&&(c||d&&e||f&&g||!(d^^e^^f^^g))) := by decide
def r n x y := congr($(cell.eq_2 251 n) x y).trans (t ..)

theorem P {n:ℕ} (i : ∀ u v:ℤ, ¬cell 251 (2*n) (u+v+1) (u-v)) (u v:ℤ) : cell 251 (2*n+1) (u+v) (u-v) := by
  grind [i u v, i (u-1) (v-1), i u (v-1), i (u-1) v, r (2*n) (u+v) (u-v)]

def H k n := ∀ u v:ℤ, (cell 251 (2*n) (u+v) (u-v) ↔ T k u.natAbs v.natAbs≤n) ∧ ¬cell 251 (2*n) (u+v+1) (u-v)

theorem Q {k n} (i : H k n) (u v:ℤ) : cell 251 (2*n+1) (u+v+1) (u-v) = false → T k u.natAbs v.natAbs≤n+1 ∧ T k (u+1).natAbs v.natAbs≤n+1 ∧ T k u.natAbs (v+1).natAbs≤n+1 ∧ T k (u+1).natAbs (v+1).natAbs≤n+1 := by
  have := i u v
  have := i (u+1) (v+1)
  have := i u (v+1)
  have := i (u+1) v
  have := r (2*n) (u+v+1) (u-v)
  have f := F k
  clear i
  grind [f u.natAbs v.natAbs (u+1).natAbs (v+1).natAbs, f (u+1).natAbs v.natAbs u.natAbs (v+1).natAbs, f u.natAbs (v+1).natAbs (u+1).natAbs v.natAbs, f (u+1).natAbs (v+1).natAbs u.natAbs v.natAbs]

theorem E {k n} (i : H k n) (h : n+1<2^k) (u v:ℤ) (a : T k u.natAbs v.natAbs≤n+1) : cell 251 (2*n+2) (u+v) (u-v) := by
  obtain ⟨x,y,b,c,d⟩ := G k u.natAbs v.natAbs (by grind)
  have g u x (h : x=u.natAbs+1∨u.natAbs=x+1) : ∃ p:ℤ, x=p.natAbs ∧ (p=u+1∨p=u-1) := ⟨if (u+1).natAbs=x then u+1 else u-1, by grind⟩
  obtain ⟨p,rfl,e⟩ := g u x b
  obtain ⟨q,rfl,f⟩ := g v y c
  have := i u v
  have := i p v
  have := i u q
  have := i p q
  have := P fun u v => (i u v).2
  have := r (2*n+1) (u+v) (u-v)
  have := r (2*n) (u+v+1) (u-v)
  have := r (2*n) (u+v-1) (u-v)
  have := r (2*n) (u+v) (u-v+1)
  have := r (2*n) (u+v) (u-v-1)
  clear i g
  rcases e with rfl|rfl <;> rcases f with rfl|rfl <;> grind

theorem W k : ∀ n:ℕ, n<2^k → H k n
  | 0, h => fun u v => by grind [cell, G k u.natAbs v.natAbs, O k]
  | n+1, h => fun u v => by
    have i := W k n (by grind)
    have p := P fun u v => (i u v).2
    have q := Q i
    refine ⟨⟨fun a => ?_, E i h u v⟩, ?_⟩
    · grind [r (2*n+1) (u+v) (u-v), q u v, q (u-1) (v-1), q u (v-1), q (u-1) v]
    · grind [r (2*n+1) (u+v+1) (u-v), p (u+1) (v+1), p u v, p (u+1) v, p u (v+1)]

def p (m x y:ℤ):ℤ := if 2∣x+y∨2*m≤|x|+|y|∧(|x|+|y|=2*m+1→x≠0∧y≠0) then 1 else 0

theorem D k (x y:ℤ) : (if cell 251 (2*(2^k-1)+1) x y then 1 else 0) = p (2^k-1:ℕ) x y := by
  have i := W k (2^k-1) (by grind)
  by_cases h : 2∣x+y
  · grind [p, P (fun u v => (i u v).2) ((x+y)/2) ((x-y)/2)]
  · obtain ⟨u,v,rfl,rfl⟩ : ∃ u v, x=u+v+1∧y=u-v := ⟨(x+y-1)/2, (x-y-1)/2, by grind, by grind⟩
    have := r (2*(2^k-1)) (u+v+1) (u-v)
    have := i u v
    have := i (u+1) v
    have := i u (v+1)
    have := i (u+1) (v+1)
    have b i j := (B k i j).1
    clear i
    grind (splits := 20) [p]

theorem z (f:ℤ→ℤ) (s:ℕ) : ∑ j∈range (2*(s+1)+1), f (j-(s+1:ℕ)) = f (-s-1) + ∑ j∈range (2*s+1), f (j-s) + f (s+1) := by
  simp [mul_add, sum_range_succ _ (_+2), sum_range_succ' _ (_+1)]
  grind

theorem R (m:ℕ) (x:ℤ) (h:|x|≤2*m+1) (s:ℕ) : s≤2*m+1 → ∑ j∈range (2*s+1), p m x (j-s) = 2*s+1 - (if 2∣x then 2*((min (s:ℤ) (2*m-1-|x|)+1)/2) else 2*(min (s:ℤ) (2*m-1-|x|)/2)+1) - if x=0∧s=2*m+1∨|x|=2*m+1 then 2 else 0 := by
  induction s with
  | zero => simp; simp [p]; grind
  | succ s i =>
    intro b
    rw [z (p m x), i (by grind)]
    grind (splits := 25) [p]

def w (m y:ℤ):ℤ := 2*m+3+|y|-if y=0∨|y|=2*m+1 then 2 else 0

theorem S (m s:ℕ) : s≤2*m+1 → ∑ j∈range (2*s+1), w m (j-s) = (2*s+1)*(2*m+3)+s*(s+1)-2-if s=2*m+1 then 4 else 0 := by
  induction s with
  | zero => simp [w]
  | succ s i =>
    intro b
    rw [z (w m), i (by grind)]
    grind [w]

theorem L k : a (k+1) = 3*4^(k+1)-7 := by
  simp only [a, (by grind : 2^(k+1)-1=2*(2^k-1)+1), onCount, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, D]
  generalize f : 2^k-1=m
  refine ((sum_congr rfl fun i h => ?_).trans (S m _ le_rfl)).trans ?_
  · rw [R m _ (by grind) _ le_rfl]
    grind [w]
  have : (2:ℤ)^k=m+1 := by grind
  grind [mul_pow (2:ℤ) 2 (k+1)]

theorem OMA.solution : type_of% @OMA.S_oeis_a271017.main := by
  have b : a 0 = 1 := rfl
  and_intros
  on_goal 3 => ext n; revert n
  all_goals rintro (_|_|_|n) <;> simp [b, L, mul_sub, ← mul_assoc, ← map_ofNat C] <;> grind
