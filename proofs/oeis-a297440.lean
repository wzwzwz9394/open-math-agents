import OMAStatements.S_oeis_a297440
import Mathlib.Data.Nat.Nth

open Nat OMA.S_oeis_a297440

def D (a b : ℕ) := (a-b)+(b-a)
def G (e b : ℕ) := D e (b/3) + D (b/3) (b%3)
abbrev R (n x : ℕ) := 0<x ∧ variation x=n

theorem digit {x i : ℕ} (p : 0<x) (q : i<3) :
    variation (3*x+i) = variation x + D (x%3) i := by
  unfold variation
  rw [Nat.add_comm (3*x), Nat.digits_add 3 (by decide) i x q (.inr p.ne'),
    Nat.digits_def' (by decide : 1<3) p]
  simp [D,Nat.add_comm]

theorem pair {x b : ℕ} (p : 0<x) (q : b<9) :
    variation (9*x+b) = variation x + G (x%3) b := by
  rw [show 9*x+b=3*(3*x+b/3)+b%3 by omega, digit (by omega) (by omega),
    digit p (by omega), show (3*x+b/3)%3=b/3 by omega, G, Nat.add_assoc]

-- Before the first input with variation n, a suffix must supply a
-- positive deficit. The following substitution preserves its rank.
-- Digit 3 denotes the end of a whole three-element block.
def subDigit (e i : ℕ) :=
  if i=3 then 9 else if i=0 then 2 else if i=2 then 6 else if e=0 then 7 else 1

theorem table : ∀ (e : Fin 3) (d : Fin 3) (i : Fin 4), 0<d.val →
    (i.val=3 ∨ D e i=d.val) →
    let b := subDigit e i
    count (fun j => D e j=d.val) i = count (fun j => G e j=d.val+2) b ∧
    (i.val<3 → b<9 ∧ G e b=d.val+2 ∧
      9*(b/3)+subDigit (b/3) (b%3) = 2*b+3*i.val+2) := by decide

theorem eqCount {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q] {x}
    (h : ∀ i<x, p i ↔ q i) : count p x=count q x :=
  le_antisymm (count_mono_left fun i l => (h i l).mp) (count_mono_left fun i l => (h i l).mpr)

theorem localCount {n x i : ℕ} (p : 0<x) (v : variation x<n)
    (q : i=3 ∨ i<3 ∧ D (x%3) i=n-variation x) :
    let b := subDigit (x%3) i
    count (fun j => R n (3*x+j)) i = count (fun j => R (n+2) (9*x+j)) b ∧
    (i<3 → b<9 ∧ R (n+2) (9*x+b) ∧
      9*(b/3)+subDigit (b/3) (b%3) = 2*b+3*i+2) := by
  let b := subDigit (x%3) i
  have u : b≤9 := by unfold b subDigit; split_ifs <;> omega
  have h : count (fun j => R n (3*x+j)) i = count (fun j => D (x%3) j=n-variation x) i := by
    apply eqCount
    intro j l
    unfold R
    rw [digit p (by omega)]
    omega
  have t : count (fun j => R (n+2) (9*x+j)) b =
      count (fun j => G (x%3) j=n-variation x+2) b := by
    apply eqCount
    intro j l
    unfold R
    rw [pair p (by omega)]
    omega
  dsimp only
  rw [h,t]
  by_cases small : n-variation x < 3
  · obtain ⟨a,c⟩ := table ⟨x%3,by omega⟩ ⟨n-variation x,small⟩ ⟨i,by omega⟩
      (by change 0<n-variation x; omega) (q.imp_right And.right)
    refine ⟨a,fun l => ?_⟩
    obtain ⟨r,s,w⟩ := c l
    change G (x%3) (subDigit (x%3) i)=n-variation x+2 at s
    exact ⟨r, ⟨by omega,by rw [pair p r,s]; omega⟩,w⟩
  have l : i=3 := by unfold D at q; omega
  refine ⟨?_,by omega⟩
  rw [count_of_forall_not (by intro j k; unfold D; omega),
    count_of_forall_not (by intro j k; unfold G D; omega)]

def Cap (n B : ℕ) := ∀ x<B, variation x<n

theorem blocks {n B : ℕ} (p : 0<n) (h : Cap n B) :
    count (R n) (3*B)=count (R (n+2)) (9*B) := by
  induction B with
  | zero => rfl
  | succ B ih =>
    by_cases z : B=0
    · subst B
      rw [count_of_forall_not, count_of_forall_not]
      · intro i l r
        have : variation i ≤ 2 := (by decide : ∀ j : Fin 9, variation j ≤ 2) ⟨i,l⟩
        exact (by omega : variation i≠n+2) r.2
      · intro i l r
        have : variation i = 0 := (by decide : ∀ j : Fin 3, variation j = 0) ⟨i,l⟩
        exact (by omega : variation i≠n) r.2
    rw [Nat.mul_succ,Nat.mul_succ,count_add,count_add,ih (fun x l => h x (by omega))]
    exact congrArg (_+·) (localCount (i:=3) (by omega) (h B (by omega)) (.inl rfl)).1

-- The first witness alternates its final digit. Each visit to zero
-- gives at least one new row entry beyond the copied blocks.
theorem frontier (n : ℕ) (p : 0<n) :
    ∃ B, 0<B ∧ B%3≠1 ∧ variation B=n ∧ Cap n B ∧
      n+B%3 ≤ 4*count (R n) (3*B)+2 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _|_|_|k
    · omega
    · exact ⟨3,by decide,by decide,by decide,fun i l =>
        (by decide : ∀ j : Fin 3, variation j<1) ⟨i,l⟩,by omega⟩
    · exact ⟨6,by decide,by decide,by decide,fun i l =>
        (by decide : ∀ j : Fin 6, variation j<2) ⟨i,l⟩,by omega⟩
    obtain ⟨B,q,d,v,h,c⟩ := ih (k+1) (by omega) (by omega)
    let C := 3*B+(2-B%3)
    refine ⟨C,by unfold C; omega,by unfold C; omega,?_,?_,?_⟩
    · unfold C
      rw [digit q (by omega)]
      unfold D; omega
    · intro y l
      unfold C at l
      by_cases s : y<3
      · have : variation y=0 := (by decide : ∀ i : Fin 3, variation i=0) ⟨y,s⟩
        omega
      have a := digit (x:=y/3) (i:=y%3) (by omega) (by omega)
      rw [show 3*(y/3)+y%3=y by omega] at a
      unfold D at a
      by_cases w : y/3=B
      · rw [w] at a
        omega
      have := h (y/3) (by omega)
      omega
    · rw [blocks (by omega) h] at c
      change k+1+2+C%3 ≤ 4*count (R (k+1+2)) (3*C)+2
      by_cases e : B%3=0
      · have t : R (k+1+2) (9*B+2) := ⟨by omega,by rw [pair q (by decide),v,e]; rfl⟩
        have := count_strict_mono t (show 9*B+2<3*C by unfold C; omega)
        have := count_monotone (R (k+1+2)) (show 9*B ≤ 9*B+2 by omega)
        unfold C at *
        omega
      rw [show 3*C=9*B by unfold C; omega]
      unfold C; omega

theorem many (n : ℕ) : (Set.ofPred (R n)).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro b
  induction b with
  | zero =>
    by_cases z : n=0
    · subst n; exact ⟨1,by decide,by decide⟩
    obtain ⟨B,q,_,v,_⟩ := frontier n (by omega)
    exact ⟨B,⟨q,v⟩,q⟩
  | succ b ih =>
    obtain ⟨x,⟨p,v⟩,l⟩ := ih
    exact ⟨3*x+x%3,⟨by omega,by rw [digit p (by omega),v]; simp [D]⟩,by omega⟩

def liftRow (y : ℕ) := 9*(y/3)+subDigit (y/3%3) (y%3)

theorem OMA.solution : type_of% @OMA.S_oeis_a297440.main := by
  intro k
  let c n := nth (R n) k
  have spec n : R n (c n) := nth_mem_of_infinite (many n) k
  have rank n : count (R n) (c n) = k := count_nth_of_infinite (many n) k
  refine ⟨c,fun r => ⟨(spec r).1,(spec r).2,?_⟩,4*k+3,?_⟩
  · simpa only [count,List.countP_eq_length_filter] using rank r
  have step (n : ℕ) (l : 4*k+3 ≤ n) :
      c (n+2)=liftRow (c n) ∧ liftRow (liftRow (c n))=2*liftRow (c n)+3*c n+2 := by
    obtain ⟨B,_,_,_,h,g⟩ := frontier n (by omega)
    have u : c n < 3*B := nth_lt_of_lt_count (by omega)
    let x := c n/3
    let i := c n%3
    have j : i<3 := Nat.mod_lt _ (by decide)
    have a : 3*x+i=c n := by unfold x i; omega
    have v := (spec n).2
    have p : 0<x := by
      by_contra! z
      have : variation (c n)=0 := (by decide : ∀ y : Fin 3, variation y=0) ⟨c n,by omega⟩
      omega
    have t := h x (by omega)
    have w := digit p j
    rw [a] at w
    obtain ⟨eq,f⟩ := localCount p t (.inr ⟨j,by omega⟩)
    obtain ⟨r,s,b⟩ := f j
    have z : count (R (n+2)) (liftRow (c n))=k := by
      change count _ (9*x+subDigit (x%3) i) = _
      rw [count_add,← eq,← blocks (by omega) (show Cap n x from fun y yx => h y (by omega)),
        ← count_add,a,rank]
    refine ⟨count_injective (spec _) s ((rank _).trans z.symm),?_⟩
    let m := subDigit (x%3) i
    change m<9 at r
    change 9*(m/3)+subDigit (m/3) (m%3)=2*m+3*i+2 at b
    change 9*((9*x+m)/3)+subDigit ((9*x+m)/3%3) ((9*x+m)%3)=2*(9*x+m)+3*c n+2
    rw [show (9*x+m)/3%3=m/3 by omega,show (9*x+m)%3=m%3 by omega]
    omega
  have jump n (l : 4*k+3 ≤ n) : c (n+4)=2*c (n+2)+3*c n+2 := by
    have ⟨u,v⟩ := step n l
    have t : c (n+4)=liftRow (c (n+2)) := (step (n+2) (by omega)).1
    rwa [t,u]
  intro n l
  have := jump n l
  have : c (n+5)=2*c (n+3)+3*c (n+1)+2 := jump (n+1) (by omega)
  omega
