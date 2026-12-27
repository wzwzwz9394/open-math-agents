-- Credit: @amp2600
-- Credit: @longvvy
import OMAReductions.R_oeis_a182580_R1_H1_R1

open Nat

theorem OMA.solution : OMA.R_oeis_a182580_R1_H1_R1.H2 := by
  intro k p q r hp hpq hqr hr
  let f (i : ℕ) := 4*k+5 - 2*(i+1) -
    ((if p ≤ i+1 then 1 else 0) + (if q ≤ i+1 then 1 else 0) + (if r ≤ i+1 then 1 else 0))
  let S (m : ℕ) := (((List.range m).map f).map fib).sum
  change S (2*k) + fib (4*k+4-2*p) + fib (4*k+3-2*q) + fib (4*k+2-2*r) = fib (4*k+4) - 1
  -- On each interval the next summand is the difference of consecutive boundary terms.
  have segment (a b n : ℕ) (hab : a ≤ b) (hn : 2*b ≤ n)
      (hf : ∀ i, a ≤ i → i < b → f i = n - 2*i - 1) :
      S b + fib (n - 2*b) = S a + fib (n - 2*a) := by
    induction b, hab using Nat.le_induction with
    | base => rfl
    | succ b hab ih =>
      have prev := ih (by omega) (fun i hi hj => hf i hi (by omega))
      have next : S (b+1) = S b + fib (f b) := by simp [S, List.range_succ]
      rw [next, hf b hab (by omega), show n - 2*b - 1 = n - 2*(b+1) + 1 by omega]
      rw [show n - 2*b = n - 2*(b+1) + 2 by omega, fib_add_two] at prev
      omega
  have h0 := segment 0 (p-1) (4*k+4) (by omega) (by omega) (by
    intro i hi hj
    dsimp only [f]
    split_ifs <;> omega)
  have h1 := segment (p-1) (q-1) (4*k+3) (by omega) (by omega) (by
    intro i hi hj
    dsimp only [f]
    split_ifs <;> omega)
  have h2 := segment (q-1) (r-1) (4*k+2) (by omega) (by omega) (by
    intro i hi hj
    dsimp only [f]
    split_ifs <;> omega)
  have h3 := segment (r-1) (2*k) (4*k+1) (by omega) (by omega) (by
    intro i hi hj
    dsimp only [f]
    split_ifs <;> omega)
  -- Crossing a cut lowers the boundary index by one and leaves one Fibonacci term.
  have cut (n t : ℕ) (ht : 1 ≤ t) (hn : 2*t ≤ n+1) :
      fib (n+1 - 2*(t-1)) = fib (n+1 - 2*t) + fib (n - 2*(t-1)) := by
    rw [show n+1 - 2*(t-1) = n+1 - 2*t + 2 by omega, fib_add_two,
      show n+1 - 2*t + 1 = n - 2*(t-1) by omega]
  rw [cut (4*k+3) p hp (by omega), show S 0 = 0 by rfl, zero_add, Nat.sub_zero] at h0
  rw [cut (4*k+2) q (by omega) (by omega)] at h1
  rw [cut (4*k+1) r (by omega) (by omega)] at h2
  rw [show 4*k+1 - 2*(2*k) = 1 by omega, fib_one] at h3
  simp only [Nat.add_assoc, Nat.reduceAdd] at h0 h1 h2
  omega
