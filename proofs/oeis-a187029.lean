import OMAStatements.S_oeis_a187029
import Mathlib

/-!
# The generating function of four-square queen tours

Every admissible relative tour has coordinate spans at most six, since its
three moves each change a coordinate by at most two. Its translation count
on a board of side at least six is consequently a quadratic polynomial.
Summing gives the third-difference recurrence. The kernel computes the
initial values from all ordered triples of moves, grouped by the first move.
These initial values and the recurrence determine the generating function.

Source: R. H. Hardin and Colin Barker, OEIS A187029, https://oeis.org/A187029.
-/
namespace OMA.QueenTours
open OMA.S_oeis_a187029 Finset

private lemma smallMove : ∀ i : Fin 16,
    (-2 ≤ (move i).1 ∧ (move i).1 ≤ 2) ∧ (-2 ≤ (move i).2 ∧ (move i).2 ≤ 2) := by
  decide +kernel

private lemma short (a b c : ℤ) (ha : -2 ≤ a ∧ a ≤ 2)
    (hb : -2 ≤ b ∧ b ≤ 2) (hc : -2 ≤ c ∧ c ≤ 2) : extent a (a+b) (a+b+c) ≤ 6 := by
  unfold extent
  omega

private lemma bounded (i j k : Fin 16) (w h : ℕ) (hspan : spans i j k = some (w,h)) :
    w ≤ 6 ∧ h ≤ 6 := by
  unfold spans at hspan
  dsimp only at hspan
  split at hspan
  · cases hspan
    exact ⟨short _ _ _ (smallMove i).1 (smallMove j).1 (smallMove k).1,
      short _ _ _ (smallMove i).2 (smallMove j).2 (smallMove k).2⟩
  · contradiction

private theorem recur (n : ℕ) (hn : 6 ≤ n) :
    (term (n+3) : ℤ) + 3*term (n+1) = 3*term (n+2) + term n := by
  simp only [term,Nat.cast_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  cases hs : spans i j k with
  | none => simp [placements]
  | some d =>
    obtain ⟨w,h⟩ := d
    obtain ⟨hw,hh⟩ := bounded i j k w h hs
    simp only [placements,Nat.cast_mul,Nat.cast_sub (show w ≤ n+3 by omega),
      Nat.cast_sub (show h ≤ n+3 by omega),Nat.cast_sub (show w ≤ n+2 by omega),
      Nat.cast_sub (show h ≤ n+2 by omega),Nat.cast_sub (show w ≤ n+1 by omega),
      Nat.cast_sub (show h ≤ n+1 by omega),Nat.cast_sub (show w ≤ n by omega),
      Nat.cast_sub (show h ≤ n by omega),Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
    ring

def S : Fin 16 → Fin 9 → ℕ := ![
  ![0,0,2,96,497,1335,2630,4359,6522],
  ![0,0,4,146,646,1605,3018,4869,7158],
  ![0,0,2,96,497,1335,2630,4359,6522],
  ![0,0,4,146,646,1605,3018,4869,7158],
  ![0,0,4,146,646,1605,3018,4869,7158],
  ![0,0,2,96,497,1335,2630,4359,6522],
  ![0,0,4,146,646,1605,3018,4869,7158],
  ![0,0,2,96,497,1335,2630,4359,6522],
  ![0,0,0,24,211,764,1765,3241,5161],
  ![0,0,0,70,410,1188,2424,4121,6254],
  ![0,0,0,24,211,764,1765,3241,5161],
  ![0,0,0,70,410,1188,2424,4121,6254],
  ![0,0,0,70,410,1188,2424,4121,6254],
  ![0,0,0,24,211,764,1765,3241,5161],
  ![0,0,0,70,410,1188,2424,4121,6254],
  ![0,0,0,24,211,764,1765,3241,5161]]
set_option maxHeartbeats 20000000 in
private lemma slice (i : Fin 16) : ∀ n : Fin 9,
    (∑ j : Fin 16, ∑ k : Fin 16, placements n.val (spans i j k)) = S i n := by
  fin_cases i <;> decide +kernel
private lemma smallValues (n : Fin 9) : term n.val = (![0,0,24,1344,7056,19568,39348,66360,100380] : Fin 9 → ℕ) n := by
  unfold term
  let f (i : Fin 16) := ∑ j : Fin 16, ∑ k : Fin 16, placements n.val (spans i j k)
  change ∑ i : Fin 16, f i = _
  rw [show (Finset.univ : Finset (Fin 16)) = {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15} by decide]
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton]
  dsimp only [f]
  simp only [slice]
  fin_cases n <;> decide

open PowerSeries in
set_option maxHeartbeats 1500000 in
private theorem generating (a : ℕ → ℕ)
    (initial : ∀ n : Fin 9, a n.val = (![0,0,24,1344,7056,19568,39348,66360,100380] : Fin 9 → ℕ) n)
    (rec : ∀ n ≥ 6, (a (n+3) : ℤ) + 3*a (n+1) = 3*a (n+2) + a n) :
    PowerSeries.mk (fun n => (a n : ℤ)) * (1 - X)^3 =
      4*X^2*(6 + 318*X + 774*X^2 + 602*X^3 + 117*X^4 - 9*X^5 - 56*X^6) := by
  have v (n : ℕ) (h : n < 9) :
      a n = (![0,0,24,1344,7056,19568,39348,66360,100380] : Fin 9 → ℕ) ⟨n,h⟩ := initial ⟨n,h⟩
  ext (_|_|_|_|_|_|_|_|_|n) <;>
    simp (disch := omega) [v,pow_succ,mul_sub,sub_mul,mul_add,← mul_assoc,
      coeff_succ_mul_X,coeff_X,coeff_mul_C,← map_ofNat (C : ℤ →+* _),-eq_intCast]
  linarith [rec (n+6) (by omega)]

theorem result : type_of% @OMA.S_oeis_a187029.main := by
  refine ⟨generating term smallValues recur, ?_⟩
  intro n hn
  have h := recur (n-3) (by omega)
  rw [show n-3+3=n by omega,show n-3+1=n-2 by omega,show n-3+2=n-1 by omega] at h
  linarith

end OMA.QueenTours

theorem OMA.solution : type_of% @OMA.S_oeis_a187029.main := OMA.QueenTours.result
