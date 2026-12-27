import OMAReductions.R_oeis_a099119_R1
import Mathlib

-- Credit: @remuonageru

open OMA.S_oeis_a099119

private def value : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p,e) :: t => p^e * value t

-- Enumerate divisors recursively without running through all numbers ≤ s!.
private def test : List (ℕ × ℕ) → ℕ → (ℕ → Bool) → Bool
  | [], a, f => f a
  | (p,e) :: t, a, f =>
      (List.range (e+1)).all fun j => test t (a * p^j) f

private lemma cover (l : List (ℕ × ℕ)) (a : ℕ) (f : ℕ → Bool)
    (hp : ∀ u ∈ l, u.1.Prime) (ht : test l a f = true)
    (k : ℕ) (hk : k ∣ value l) : f (a * k) = true := by
  induction l generalizing a k with
  | nil =>
    have h := Nat.eq_one_of_dvd_one (show k ∣ 1 from hk)
    simpa [h] using (show f a = true from ht)
  | cons u t ih =>
    rcases u with ⟨p,e⟩
    rw [value] at hk
    obtain ⟨r,b,hr,hb,rfl⟩ := Nat.dvd_mul.mp hk
    obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow (show p.Prime from hp _ List.mem_cons_self)).mp hr
    rw [test, List.all_eq_true] at ht
    rw [← mul_assoc]
    exact ih _ (fun v hv => hp v (List.mem_cons_of_mem _ hv))
      (ht j (List.mem_range.mpr (by omega))) b hb

private def factors : ℕ → List (ℕ × ℕ)
  | 1 => []
  | 2 => [(2,1)]
  | 3 => [(2,1), (3,1)]
  | 4 => [(2,3), (3,1)]
  | 5 => [(2,3), (3,1), (5,1)]
  | 6 => [(2,4), (3,2), (5,1)]
  | 7 => [(2,4), (3,2), (5,1), (7,1)]
  | 8 => [(2,7), (3,2), (5,1), (7,1)]
  | 9 => [(2,7), (3,4), (5,1), (7,1)]
  | 10 => [(2,8), (3,4), (5,2), (7,1)]
  | 11 => [(2,8), (3,4), (5,2), (7,1), (11,1)]
  | 12 => [(2,10), (3,5), (5,2), (7,1), (11,1)]
  | 13 => [(2,10), (3,5), (5,2), (7,1), (11,1), (13,1)]
  | 14 => [(2,11), (3,5), (5,2), (7,2), (11,1), (13,1)]
  | 15 => [(2,11), (3,6), (5,3), (7,2), (11,1), (13,1)]
  | 16 => [(2,15), (3,6), (5,3), (7,2), (11,1), (13,1)]
  | 17 => [(2,15), (3,6), (5,3), (7,2), (11,1), (13,1), (17,1)]
  | 18 => [(2,16), (3,8), (5,3), (7,2), (11,1), (13,1), (17,1)]
  | 19 => [(2,16), (3,8), (5,3), (7,2), (11,1), (13,1), (17,1), (19,1)]
  | _ => []

private theorem products (s : Fin 20) : value (factors s) = s.val.factorial ∧
    (factors s).all (fun u => decide u.1.Prime) = true := by
  revert s
  decide +kernel

private def candidate (u : ℕ × ℕ) (s p : ℕ) (k : ℕ) : Bool :=
  decide (u.2 < k → k - u.1 ∣ s.factorial →
    p ^ ((s - 1).factorial.factorization p + 1) ∣ k → False)

private def trial (u : ℕ × ℕ) (s p : ℕ) : Bool :=
  if p.Prime ∧ p ∣ s ∧ u.2 < s.factorial ∧ p ∣ u.1 ∧
      p ^ ((s - 1).factorial.factorization p + 1) ∣ u.1 then
    test (factors s) 1 (candidate u s p)
  else true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
private theorem verified : estimates.all (fun u =>
    decide (1 ≤ u.2) && (List.range 20).all fun s =>
      (List.range 20).all (trial u s)) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a099119_R1.H1 := by
  intro u hu s p k hs hp hd hd' hlarge hk hk' hkpow
  have h := Bool.and_eq_true _ _ |>.mp ((List.all_eq_true.mp verified) u hu)
  have hu1 : 1 ≤ u.2 := of_decide_eq_true h.1
  have hbig := lt_of_lt_of_le hlarge (Nat.le_of_dvd (Nat.factorial_pos _) hk)
  have hs0 : 0 < s := by
    by_contra! hz
    rw [show s = 0 by omega, Nat.factorial_zero] at hbig
    omega
  have hp19 := (Nat.le_of_dvd hs0 hd).trans hs
  have ht := List.all_eq_true.mp (List.all_eq_true.mp h.2 s (List.mem_range.mpr (by omega)))
    p (List.mem_range.mpr (by omega))
  have hd0 : p ∣ u.1 := dvd_trans (dvd_pow_self p (Nat.succ_ne_zero _)) hd'
  rw [trial, if_pos ⟨hp,hd,hbig,hd0,hd'⟩] at ht
  have hf : value (factors s) = s.factorial ∧
      (factors s).all (fun v => decide v.1.Prime) = true := products ⟨s, by omega⟩
  have hg := cover (factors s) 1 (candidate u s p)
    (fun v hv => of_decide_eq_true (List.all_eq_true.mp hf.2 v hv)) ht k (hf.1.symm ▸ hk)
  rw [one_mul, candidate] at hg
  exact of_decide_eq_true hg hlarge hk' hkpow
