import OMAReductions.R_oeis_a254690_R1
import Mathlib

-- Reduction oeis-a254690.R1.H2.R2 of step oeis-a254690.R1.H2
-- Credit: @MonMothma1ABY

/-!
Count offsets x, once each, even if several r work. Enlarge each prime
condition by admitting products of two distinct primes within a factor 5/4.
One estimate controls the loss from requiring both centered values prime.
The other controls the loss on the pair six apart, with a main term scaled
by the normalized local factors for one admissible shift.

Neither estimate counts the intersection. We prove a uniform positive
lower bound for the product of local factors at any cutoff, and use the
two estimates to bound the size of the intersection from below.
-/

namespace OMA.R_oeis_a254690_R1_H2_R2

namespace GapSieve
open Finset

/-- At most four residue classes can be excluded at a prime p at least 5. -/
lemma classes (p : ℕ) [NeZero p] (hp : p.Prime) (big : 5 ≤ p) (a t : ZMod p) :
    p ≤ ((univ : Finset (ZMod p)).filter (fun x =>
        a - x ≠ 0 ∧ a + x ≠ 0 ∧ 2*x - t ≠ 0 ∧ 2*x - t + 6 ≠ 0)).card + 4 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have ne : (2 : ZMod p) ≠ 0 := by
    have e : ((2:ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro h
      have := Nat.le_of_dvd (by decide : 0 < 2) h
      omega
    simpa using e
  let bad : Finset (ZMod p) := {a, -a, t/2, (t-6)/2}
  let good := (univ : Finset (ZMod p)).filter (fun x =>
        a - x ≠ 0 ∧ a + x ≠ 0 ∧ 2*x - t ≠ 0 ∧ 2*x - t + 6 ≠ 0)
  have cover : (univ : Finset (ZMod p)) ⊆ good ∪ bad := by
    intro x _
    by_cases hx : x ∈ good
    · exact mem_union_left _ hx
    apply mem_union_right
    simp only [good, mem_filter, mem_univ, true_and] at hx
    simp only [bad, mem_insert, mem_singleton, eq_div_iff ne]
    by_cases e : a-x = 0
    · left; linear_combination -e
    by_cases f : a+x = 0
    · right; left; linear_combination f
    by_cases g : 2*x-t = 0
    · right; right; left; linear_combination g
    have h : 2*x-t+6 = 0 := by by_contra k;exact hx ⟨e,f,g,k⟩
    right;right;right;linear_combination h
  have bound : bad.card ≤ 4 := by
    unfold bad
    apply (card_insert_le _ _).trans
    apply Nat.add_le_add_right
    apply (card_insert_le _ _).trans
    apply Nat.add_le_add_right
    apply (card_insert_le _ _).trans
    simp
  have b := (card_le_card cover).trans (card_union_le good bad)
  rw [card_univ, ZMod.card] at b
  exact b.trans (Nat.add_le_add_left bound _)

/-- At 2 one of the two residues works for either odd shift. At 3,
use shift 3 when 3 divides n, and shift 1 otherwise. -/
lemma small_classes (n : ℕ) :
    let t : ℕ := if 3 ∣ n then 3 else 1
    (∃ x : ZMod 2, (n:ZMod 2) - x ≠ 0 ∧ n+x ≠ 0 ∧ 2*x-t ≠ 0 ∧ 2*x-t+6 ≠ 0) ∧
    (∃ x : ZMod 3, (n:ZMod 3) - x ≠ 0 ∧ n+x ≠ 0 ∧ 2*x-t ≠ 0 ∧ 2*x-t+6 ≠ 0) := by
  dsimp
  constructor
  · have h : ∀ a : ZMod 2, ∀ b ∈ ({1,3} : Finset (ZMod 2)),
        ∃ x : ZMod 2, a-x ≠ 0 ∧ a+x ≠ 0 ∧ 2*x-b ≠ 0 ∧ 2*x-b+6 ≠ 0 := by decide
    apply h
    split <;> simp
  · have h : ∀ a : ZMod 3, ∃ x : ZMod 3, a-x ≠ 0 ∧ a+x ≠ 0 ∧
        2*x-(if a = 0 then 3 else 1) ≠ 0 ∧ 2*x-(if a = 0 then 3 else 1)+6 ≠ 0 := by decide
    simpa [ZMod.natCast_eq_zero_iff, Nat.cast_ite] using h (n:ZMod 3)


/-- Comparing all primes ≥ 5 with all integers ≥ 5 gives a telescoping
majorant for losses, independently of n and of the cutoff. -/
lemma tail (f : ℕ → ℚ) (h : ∀ i : ℕ,
    ((i:ℚ)+1)*((i:ℚ)+5)^3 ≤ f i * ((i:ℚ)+4)^4)
    (N : ℕ) : (3:ℚ)/32 ≤ ∏ i ∈ range N, f i := by
  have pos : ∀ i, 0 ≤ f i := by
    intro i
    have b : 0 < ((i:ℚ)+1)*((i:ℚ)+5)^3 := by positivity
    exact nonneg_of_mul_nonneg_left (b.le.trans (h i)) (by positivity)
  have aux : ∀ j : ℕ,
      (3:ℚ)/32*((j:ℚ)+4)^3 ≤ (∏ i ∈ range j, f i)*((j:ℚ)+1)*(j+2)*(j+3) := by
    intro j
    induction j with
    | zero => norm_num
    | succ j ih =>
      rw [prod_range_succ, Nat.cast_succ]
      apply le_of_mul_le_mul_right _ (show (0:ℚ) < ((j:ℚ)+4)^3 by positivity)
      calc
        _ = 3/32*((j:ℚ)+4)^3*((j:ℚ)+5)^3 := by ring
        _ ≤ (∏ i ∈ range j, f i)*((j:ℚ)+1)*(j+2)*(j+3)*((j:ℚ)+5)^3 :=
          mul_le_mul_of_nonneg_right ih (by positivity)
        _ = ((∏ i ∈ range j, f i)*(j+2)*(j+3))*(((j:ℚ)+1)*(j+5)^3) := by ring
        _ ≤ ((∏ i ∈ range j, f i)*(j+2)*(j+3))*(f j*(j+4)^4) := by
          have pp := prod_nonneg (s := range j) (f := f) (fun i _ => pos i)
          exact mul_le_mul_of_nonneg_left (h j) (by positivity)
        _ = _ := by ring
  have pp := prod_nonneg (s := range N) (f := f) (fun i _ => pos i)
  apply le_of_mul_le_mul_right _ (show (0:ℚ) < ((N:ℚ)+4)^3 by positivity)
  refine (aux N).trans ?_
  calc
    _ ≤ (∏ i ∈ range N, f i)*((N:ℚ)+4)*(N+4)*(N+4) := by gcongr <;> linarith
    _ = _ := by ring

theorem normalized_lower (n N : ℕ) :
    let t : ℕ := if 3 ∣ n then 3 else 1
    let D (p : ℕ) [NeZero p] : ℚ :=
      (((univ : Finset (ZMod p)).filter (fun x =>
        (n:ZMod p)-x ≠ 0 ∧ n+x ≠ 0 ∧ 2*x-t ≠ 0 ∧ 2*x-t+6 ≠ 0)).card : ℚ) *
        (p:ℚ)^3 / ((p:ℚ)-1)^4
    (81:ℚ)/64 ≤ D 2 * D 3 * ∏ i ∈ range N, if (i+5).Prime then D (i+5) else 1 := by
  intro t D
  let C (p : ℕ) [NeZero p] := ((univ : Finset (ZMod p)).filter (fun x =>
        (n:ZMod p)-x ≠ 0 ∧ n+x ≠ 0 ∧ 2*x-t ≠ 0 ∧ 2*x-t+6 ≠ 0)).card
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := small_classes n
  have a : 1 ≤ C 2 := card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  have b : 1 ≤ C 3 := card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,hy⟩⟩
  have d2 : 8 ≤ D 2 := by
    change 8 ≤ (C 2:ℚ) * (↑(2:ℕ):ℚ)^3 / ((↑(2:ℕ):ℚ)-1)^4
    have : (1:ℚ) ≤ C 2 := by exact_mod_cast a
    norm_num
    linarith
  have d3 : 27/16 ≤ D 3 := by
    change 27/16 ≤ (C 3:ℚ) * (↑(3:ℕ):ℚ)^3 / ((↑(3:ℕ):ℚ)-1)^4
    have : (1:ℚ) ≤ C 3 := by exact_mod_cast b
    norm_num
    linarith
  have rest : (3:ℚ)/32 ≤ ∏ i ∈ range N, if (i+5).Prime then D (i+5) else 1 := by
    apply tail
    intro i
    by_cases h : (i+5).Prime
    · rw [if_pos h]
      have v : i+5 ≤ C (i+5)+4 := classes (i+5) h (by omega) n t
      have lo : (i:ℚ)+1 ≤ (C (i+5):ℚ) := by exact_mod_cast (show i+1 ≤ C (i+5) by omega)
      change _ ≤ ((C (i+5):ℚ) * (↑(i+5:ℕ):ℚ)^3 / ((↑(i+5:ℕ):ℚ)-1)^4) * _
      push_cast
      rw [show (i:ℚ)+5-1 = (i:ℚ)+4 by ring, div_mul_cancel₀ _ (by positivity)]
      exact mul_le_mul_of_nonneg_right lo (by positivity)
    · rw [if_neg h]
      have p : (0:ℚ) ≤ i := by positivity
      have q : (0:ℚ) ≤ (i:ℚ)^2 := sq_nonneg _
      linarith
  rw [show (81:ℚ)/64 = 8*(27/16)*(3/32) by norm_num]
  exact mul_le_mul (mul_le_mul d2 d3 (by norm_num) (by linarith)) rest (by norm_num)
    (mul_nonneg (by linarith) (by linarith))

end GapSieve

open Finset
open scoped Classical

/-- The centered pair is prime on at least half the enlarged pool. -/
def H1 : Prop :=
  ∀ n : ℕ, 300 < n →
    let P (z : ℕ) := z.Prime ∨ ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ 4*v ≤ 5*u ∧ z = u*v
    let U := (Icc 3 (n-2)).filter fun x => P (n-x) ∧ P (n+x) ∧
      ∃ r : ℕ, P r ∧ P (r+6) ∧ r < 2*x ∧ 2*x < r+6
    let A := U.filter fun x => (n-x).Prime ∧ (n+x).Prime
    U.card ≤ 2*A.card

/-- Quantitative excess for prime pairs six apart over the complementary
offsets in the enlarged pool. W uses primes up to the square root of n. -/
def H2 : Prop :=
  ∀ n : ℕ, 300 < n →
    let P (z : ℕ) := z.Prime ∨ ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ 4*v ≤ 5*u ∧ z = u*v
    let U := (Icc 3 (n-2)).filter fun x => P (n-x) ∧ P (n+x) ∧
      ∃ r : ℕ, P r ∧ P (r+6) ∧ r < 2*x ∧ 2*x < r+6
    let B := U.filter fun x =>
      ∃ r : ℕ, r.Prime ∧ (r+6).Prime ∧ r < 2*x ∧ 2*x < r+6
    let t : ℕ := if 3 ∣ n then 3 else 1
    let D (p : ℕ) [NeZero p] : ℚ :=
      (((univ : Finset (ZMod p)).filter (fun x =>
        (n:ZMod p)-x ≠ 0 ∧ n+x ≠ 0 ∧ 2*x-t ≠ 0 ∧ 2*x-t+6 ≠ 0)).card : ℚ) *
        (p:ℚ)^3 / ((p:ℚ)-1)^4
    let W := D 2 * D 3 * ∏ i ∈ range (n.sqrt-4), if (i+5).Prime then D (i+5) else 1
    (U.card : ℚ) * (16 * (Nat.log 2 n : ℚ)^4) + n * W ≤
      (2 * (B.card : ℚ)) * (16 * (Nat.log 2 n : ℚ)^4)

theorem many (h1 : H1) (h2 : H2) (n : ℕ) (hn : 300 < n) :
    let P (z : ℕ) := z.Prime ∨ ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ 4*v ≤ 5*u ∧ z = u*v
    let U := (Icc 3 (n-2)).filter fun x => P (n-x) ∧ P (n+x) ∧
      ∃ r : ℕ, P r ∧ P (r+6) ∧ r < 2*x ∧ 2*x < r+6
    let A := U.filter fun x => (n-x).Prime ∧ (n+x).Prime
    let B := U.filter fun x =>
      ∃ r : ℕ, r.Prime ∧ (r+6).Prime ∧ r < 2*x ∧ 2*x < r+6
    (81:ℚ)/64*(n:ℚ) ≤ 2*((A ∩ B).card:ℚ)*(16*(Nat.log 2 n:ℚ)^4) := by
  intro P U A B
  let t : ℕ := if 3 ∣ n then 3 else 1
  let D (p : ℕ) [NeZero p] : ℚ :=
    (((univ : Finset (ZMod p)).filter (fun x =>
      (n:ZMod p)-x ≠ 0 ∧ n+x ≠ 0 ∧ 2*x-t ≠ 0 ∧ 2*x-t+6 ≠ 0)).card : ℚ) *
      (p:ℚ)^3 / ((p:ℚ)-1)^4
  let W := D 2 * D 3 * ∏ i ∈ range (n.sqrt-4), if (i+5).Prime then D (i+5) else 1
  let K : ℚ := 16*(Nat.log 2 n:ℚ)^4
  have sub : A ∪ B ⊆ U := union_subset (filter_subset _ _) (filter_subset _ _)
  have u : U.card ≤ 2*A.card := h1 n hn
  have a : 2*B.card ≤ U.card + 2*(A ∩ B).card := by
    have := card_le_card sub
    have := card_union_add_card_inter A B
    omega
  have aq : (2:ℚ)*B.card ≤ U.card + 2*((A ∩ B).card:ℚ) := by exact_mod_cast a
  have bound : (81:ℚ)/64 ≤ W := GapSieve.normalized_lower n (n.sqrt-4)
  have prod : (U.card:ℚ)*K+n*W ≤ (2*(B.card:ℚ))*K := h2 n hn
  have e := mul_le_mul_of_nonneg_right aq (show 0 ≤ K by unfold K; positivity)
  have b := mul_le_mul_of_nonneg_left bound (show (0:ℚ) ≤ n by positivity)
  change (81:ℚ)/64*(n:ℚ) ≤ 2*((A ∩ B).card:ℚ)*K
  linarith only [e,b,prod]

theorem main : H1 → H2 → OMA.R_oeis_a254690_R1.H2 := by
  intro h1 h2 n hn _
  let P (z : ℕ) := z.Prime ∨ ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ 4*v ≤ 5*u ∧ z = u*v
  let U := (Icc 3 (n-2)).filter fun x => P (n-x) ∧ P (n+x) ∧
    ∃ r : ℕ, P r ∧ P (r+6) ∧ r < 2*x ∧ 2*x < r+6
  let A := U.filter fun x => (n-x).Prime ∧ (n+x).Prime
  let B := U.filter fun x =>
    ∃ r : ℕ, r.Prime ∧ (r+6).Prime ∧ r < 2*x ∧ 2*x < r+6
  have m : (81:ℚ)/64*(n:ℚ) ≤ 2*((A ∩ B).card:ℚ)*(16*(Nat.log 2 n:ℚ)^4) :=
    many h1 h2 n hn
  have pos : 0 < (A ∩ B).card := by
    by_contra! bad
    rw [Nat.eq_zero_of_le_zero bad, Nat.cast_zero, mul_zero, zero_mul] at m
    have n0 : (0:ℚ) < n := by exact_mod_cast (show 0 < n by omega)
    linarith only [m,n0]
  obtain ⟨x,hx⟩ := card_pos.mp pos
  obtain ⟨ha,hb⟩ := mem_inter.mp hx
  obtain ⟨u,pa,pb⟩ := mem_filter.mp ha
  obtain ⟨r,pr,pr6,lt,gt⟩ := (mem_filter.mp hb).2
  obtain ⟨lo,hi⟩ := mem_Icc.mp (mem_filter.mp u).1
  exact ⟨n-x,n+x,r,pa,pb,by omega,by omega,pr,pr6,by omega,by omega⟩

end OMA.R_oeis_a254690_R1_H2_R2
