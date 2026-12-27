import OMAReductions.R_oeis_a401735_R2

/-!
# The three-index step of A401735 via two finite graph problems

Credit: @bjquinn. Alper Ferudun posed A401735. The statement is by @max-otc
and the enclosing reduction by @bjquinn. The mex and symmetry arguments
reuse that reduction, following earlier square witnesses of @masmt555 and
@DevinWatson. The desk note #3215510 by @billylubanski also uses columns
and gaps to restrict which squares can occur.

Use offsets from x. The positive square A(a,b) = T(x-a,x-b) omits column x.
In both problems below the first premise just says that this finite square
is greedy in reverse order. At level m, join distinct vertices when their
entry is at least m, and mark vertices whose diagonal is at least m.

The first problem concerns a marked d joined to an unmarked 2d. If that
edge meets another ordinary edge, find an edge joining two marked vertices.
This implication needs no information about a possible extension at x.

The second problem asks for the extra incident edge. It uses only the
earlier square to compute sets Q through level c = m-1. An arrow h to b
of color i corresponds to the two nodes {h-b,b} and {h-b,h} of color i,
adjacent in the forest given by subtracting the smaller entry. At each i
process offsets in decreasing order, so the rule determines Q uniquely.
At the last level c ask only for a pair of arrows from eligible sources
with no c-arrow from one source to the other. The two sources may coincide.
No conclusion about a diagonal link is required in this part.

These are sufficient conditions. Each can be stronger than what the
three-index step alone would give. Both remain to be proved.
-/

namespace OMA.R_oeis_a401735_R2_H1_R1
open OMA.S_oeis_a401735

/-- An incident pair of edges forces a link. -/
def H1 : Prop := ∀ (x : ℕ) (A : ℕ → ℕ → ℕ),
  (∀ a b : ℕ, 1 ≤ a → a ≤ x → 1 ≤ b → b ≤ x → ∀ i : ℕ, i ≤ A a b →
    (i < A a b ↔ ∃ k : ℕ, 1 ≤ k ∧ a+k ≤ x ∧ b+k ≤ x ∧
      A (a+k) b = i ∧ A a (b+k) = i ∧ A (a+k) (b+k) = i)) →
  ∀ d c : ℕ, 1 ≤ d → d+d ≤ x →
    A d d = c+1 → A (d+d) (d+d) < c+1 → c+1 ≤ A d (d+d) →
    (∃ z : ℕ, 1 ≤ z ∧ z ≤ x ∧ z ≠ d ∧ z ≠ d+d ∧ (c+1 ≤ A d z ∨ c+1 ≤ A (d+d) z)) →
    ∃ a b : ℕ, 1 ≤ a ∧ a < b ∧ b ≤ x ∧ c+1 ≤ A a a ∧ c+1 ≤ A a b ∧ c+1 ≤ A b b

/-- Two compatible arrows at the previous level rule out isolation. -/
def H2 : Prop := ∀ (x : ℕ) (A : ℕ → ℕ → ℕ),
  (∀ a b : ℕ, 1 ≤ a → a ≤ x → 1 ≤ b → b ≤ x → ∀ i : ℕ, i ≤ A a b →
    (i < A a b ↔ ∃ k : ℕ, 1 ≤ k ∧ a+k ≤ x ∧ b+k ≤ x ∧
      A (a+k) b = i ∧ A a (b+k) = i ∧ A (a+k) (b+k) = i)) →
  let arrow := fun i h b : ℕ => b < h ∧ h ≤ x ∧ A (h-b) b = i ∧ A (h-b) h = i
  ∀ d c : ℕ, 1 ≤ d → d+d ≤ x →
    A d d = c+1 → A (d+d) (d+d) < c+1 → c+1 ≤ A d (d+d) →
    ∀ Q : ℕ → ℕ → Prop, (∀ b : ℕ, 1 ≤ b → b ≤ x → Q 0 b) →
    (∀ i b : ℕ, i < c → 1 ≤ b → b ≤ x →
      (Q (i+1) b ↔ Q i b ∧ ∃ h : ℕ, arrow i h b ∧ Q i h ∧ ¬ Q (i+1) h)) →
    Q c d → Q c (d+d) →
    (∃ h k : ℕ, arrow c h d ∧ arrow c k (d+d) ∧ Q c h ∧ Q c k ∧
      ¬ arrow c h k ∧ ¬ arrow c k h) →
    ∃ z : ℕ, 1 ≤ z ∧ z ≤ x ∧ z ≠ d ∧ z ≠ d+d ∧ (c+1 ≤ A d z ∨ c+1 ≤ A (d+d) z)

variable {T : ℕ → ℕ → ℕ}

private lemma below (ht : IsT T) {x y c : ℕ} (h : c < T x y) :
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ min x y ∧
      T (x-d) y = c ∧ T x (y-d) = c ∧ T (x-d) (y-d) = c := by
  by_contra no
  apply h.not_ge
  rw [ht x y]
  exact Nat.sInf_le no

private lemma flip (ht : IsT T) (x y : ℕ) : T x y = T y x := by
  induction n : x+y using Nat.strong_induction_on generalizing x y with
  | h n ih =>
    rw [ht x y, ht y x]
    apply congrArg sInf
    ext c
    change (¬ ∃ d : ℕ, 1 ≤ d ∧ d ≤ min x y ∧
      T (x-d) y = c ∧ T x (y-d) = c ∧ T (x-d) (y-d) = c) ↔ _
    apply not_congr
    constructor
    · rintro ⟨d, hd, hm, a, b, e⟩
      refine ⟨d, hd, by omega, ?_, ?_, ?_⟩
      · exact (ih _ (by omega) (y-d) x rfl).trans b
      · exact (ih _ (by omega) y (x-d) rfl).trans a
      · exact (ih _ (by omega) (y-d) (x-d) rfl).trans e
    · rintro ⟨d, hd, hm, a, b, e⟩
      refine ⟨d, hd, by omega, ?_, ?_, ?_⟩
      · exact (ih _ (by omega) (x-d) y rfl).trans b
      · exact (ih _ (by omega) x (y-d) rfl).trans a
      · exact (ih _ (by omega) (x-d) (y-d) rfl).trans e

private lemma legal (ht : IsT T) (x y : ℕ) :
    ¬ ∃ d : ℕ, 1 ≤ d ∧ d ≤ min x y ∧
      T (x-d) y = T x y ∧ T x (y-d) = T x y ∧ T (x-d) (y-d) = T x y := by
  change T x y ∈ {z : ℕ | ¬ ∃ d : ℕ, 1 ≤ d ∧ d ≤ min x y ∧
    T (x-d) y = z ∧ T x (y-d) = z ∧ T (x-d) (y-d) = z}
  rw [ht x y]
  apply Nat.sInf_mem
  refine ⟨(Finset.range (x+1)).sup (fun j => T j y)+1, ?_⟩
  rintro ⟨d, _, _, e, _, _⟩
  have h := Finset.le_sup (f := fun j => T j y)
    (Finset.mem_range.mpr (show x-d < x+1 by omega))
  omega

private lemma exactSet (ht : IsT T) (c x y : ℕ) :
    (c < T x y) ↔
      (c ≤ T x y ∧ ∃ d : ℕ, 1 ≤ d ∧ d ≤ min x y ∧
        (c ≤ T (x-d) y ∧ ¬ c < T (x-d) y) ∧
        (c ≤ T x (y-d) ∧ ¬ c < T x (y-d)) ∧
        (c ≤ T (x-d) (y-d) ∧ ¬ c < T (x-d) (y-d))) := by
  constructor
  · intro h
    obtain ⟨d,hd,hm,a,b,z⟩ := below ht h
    exact ⟨h.le,d,hd,hm,by omega,by omega,by omega⟩
  · rintro ⟨h,d,hd,hm,a,b,z⟩
    by_contra q
    exact legal ht x y ⟨d,hd,hm,by omega,by omega,by omega⟩

private lemma prefixBox (ht : IsT T) (x : ℕ) :
    let A := fun a b : ℕ => T (x-a) (x-b)
    (∀ a b : ℕ, 1 ≤ a → a ≤ x → 1 ≤ b → b ≤ x → ∀ i : ℕ, i ≤ A a b →
      (i < A a b ↔ ∃ k : ℕ, 1 ≤ k ∧ a+k ≤ x ∧ b+k ≤ x ∧
        A (a+k) b = i ∧ A a (b+k) = i ∧ A (a+k) (b+k) = i)) := by
  intro A a b ap ax bp bx i le
  unfold A at le ⊢
  constructor
  · intro high
    obtain ⟨k,kp,lim,t,u,v⟩ := below ht high
    refine ⟨k,kp,by omega,by omega,?_,?_,?_⟩ <;> simp only [Nat.sub_add_eq] <;> assumption
  · rintro ⟨k,kp,ak,bk,t,u,v⟩
    by_contra no
    have eq : i = T (x-a) (x-b) := by omega
    apply legal ht (x-a) (x-b)
    simp only [Nat.sub_add_eq] at t u v
    exact ⟨k,kp,by omega,t.trans eq,u.trans eq,v.trans eq⟩

private lemma transition (ht : IsT T) (x i b : ℕ) (bx : b ≤ x) :
    let A := fun a j : ℕ => T (x-a) (x-j)
    let P := fun j : ℕ => T x (x-j)
    i+1 ≤ P b ↔ i ≤ P b ∧ ∃ h : ℕ,
      (b < h ∧ h ≤ x ∧ A (h-b) b = i ∧ A (h-b) h = i) ∧ i ≤ P h ∧ ¬ i+1 ≤ P h := by
  intro A P
  unfold P A
  constructor
  · intro high
    obtain ⟨a,ap,lim,t,u,v⟩ := below ht (show i < T x (x-b) from high)
    rw [show x-b-a = x-(a+b) by omega] at u v
    refine ⟨by omega,a+b,⟨by omega,by omega,?_,?_⟩,by omega,by omega⟩
    · rw [show a+b-b=a by omega]
      exact t
    · rw [show a+b-b=a by omega]
      exact v
  · rintro ⟨le,h,⟨bh,hx,t,v⟩,u,n⟩
    have e : x-b-(h-b) = x-h := by omega
    by_contra no
    have eq : T x (x-b) = i := by omega
    apply legal ht x (x-b)
    refine ⟨h-b,by omega,by omega,?_,?_,?_⟩
    · exact t.trans eq.symm
    · rw [e]
      omega
    · rw [e]
      exact v.trans eq.symm

theorem main : H1 → H2 → OMA.R_oeis_a401735_R2.H1 := by
  intro pair extend T ht c
  refine ⟨fun x y => c < T x y,fun x y => c < T x y,
    fun x y => (exactSet ht c x y).mp,fun x y => (exactSet ht c x y).mpr,?_⟩
  intro x y d yx dp dy eq xy yy xu yu
  by_cases high : c+1 < T y y
  · obtain ⟨a,ap,ay,t,u,v⟩ := below ht high
    exact ⟨y-a,y,by omega,yx,by omega,by omega,by omega,by omega⟩
  by_cases large : c+1 ≤ T (y-d) (y-d)
  · have f := flip ht (y-d) y
    exact ⟨y-d,y,by omega,yx,large,yu,by omega,yy⟩
  let A := fun a b : ℕ => T (x-a) (x-b)
  let P := fun b : ℕ => T x (x-b)
  let arrow := fun i h b : ℕ => b < h ∧ h ≤ x ∧ A (h-b) b = i ∧ A (h-b) h = i
  have turn : x-(d+d) = y-d := by omega
  have dx : d+d ≤ x := by omega
  have tip : A d d = c+1 := by unfold A; rw [eq]; omega
  have low : A (d+d) (d+d) < c+1 := by unfold A; rw [turn]; omega
  have edge : c+1 ≤ A d (d+d) := by unfold A; rw [eq,turn]; exact yu
  have trans (i b : ℕ) (bx : b ≤ x) :
      i+1 ≤ P b ↔ i ≤ P b ∧ ∃ h : ℕ, arrow i h b ∧ i ≤ P h ∧ ¬ i+1 ≤ P h :=
    transition ht x i b bx
  have p : c+1 ≤ P d := by unfold P; rw [eq]; exact xy
  have q : c+1 ≤ P (d+d) := by unfold P; rw [turn]; exact xu
  obtain ⟨pd,h,r,ph,nh⟩ := (trans c d (by omega)).mp p
  obtain ⟨pu,k,s,pk,nk⟩ := (trans c (d+d) dx).mp q
  have stable : ¬ arrow c h k := fun e =>
    nk ((trans c k s.2.1).mpr ⟨pk,h,e,ph,nh⟩)
  have stable' : ¬ arrow c k h := fun e =>
    nh ((trans c h r.2.1).mpr ⟨ph,k,e,pk,nk⟩)
  have extra := extend x A (prefixBox ht x) d c dp dx tip low edge (fun i b => i ≤ P b)
    (fun _ _ _ => Nat.zero_le _) (fun i b _ _ bx => trans i b bx) pd pu
    ⟨h,k,r,s,ph,pk,stable,stable'⟩
  obtain ⟨a,b,ap,ab,bx,t,u,v⟩ := pair x A (prefixBox ht x) d c dp dx tip low edge extra
  unfold A at t u v
  have re := flip ht (x-a) (x-b)
  exact ⟨x-b,x-a,by omega,by omega,v,u,by omega,t⟩

end OMA.R_oeis_a401735_R2_H1_R1
