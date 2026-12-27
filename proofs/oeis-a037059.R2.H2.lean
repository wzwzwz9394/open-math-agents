import OMAReductions.R_oeis_a037059_R2
import Mathlib

/-! The finite-width prime search in Hasler's digit-three conjecture. -/

namespace NearRepdigit
open OMA.S_oeis_a037059

private lemma one_other (xs : List ℕ) (h : xs.length = xs.count 3 + 1) :
    ∃ k t c, c ≠ 3 ∧ xs = List.replicate k 3 ++ c :: List.replicate t 3 := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    by_cases hx : x = 3
    · subst x
      simp at h
      obtain ⟨k,t,c,hc,hs⟩ := ih (by omega)
      exact ⟨k+1,t,c,hc,by simp [List.replicate_succ, hs]⟩
    · have he : xs.count 3 = xs.length := by
        simpa [List.count_cons, hx, Ne.symm hx] using h.symm
      exact ⟨0,xs.count 3,x,hx,by simp [List.replicate_count_eq_of_count_eq_length he]⟩

private lemma rep_value (n : ℕ) :
    3 * Nat.ofDigits 10 (List.replicate n 3) + 1 = 10^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons, pow_succ, ← ih]
    ring

private lemma replace_digit (k t c : ℕ) :
    ((Nat.ofDigits (10 : ℕ) (List.replicate k 3 ++ c :: List.replicate t 3) : ℕ) : ℤ) =
      ((10^(k+t+1) / 3 : ℕ) : ℤ) + ((c : ℤ)-3) * 10^k := by
  have h : List.replicate (k+t+1) 3 = List.replicate k 3 ++ 3 :: List.replicate t 3 := by
    rw [show k+t+1 = k+(t+1) by omega, List.replicate_add, List.replicate_succ]
  have hr := rep_value (k+t+1)
  have hd : 10^(k+t+1)/3 = Nat.ofDigits 10 (List.replicate (k+t+1) 3) := by omega
  rw [hd, h]
  simp only [Nat.ofDigits_append, Nat.ofDigits_cons]
  simp only [List.length_replicate]
  push_cast
  ring

/-- Every prime of the shortest possible width with at least two threes
is one of Hasler's six replacements. -/
theorem classify {n p : ℕ} (hn : 2 ≤ n) (hp : p.Prime)
    (hc : countDigit 3 p = n) (hb : p < 10^(n+1)) :
    ∃ k c : ℕ, k ≤ n ∧ c ∈ ({1,2,4,5,7,8} : Finset ℕ) ∧
      (p : ℤ) = ((10^(n+1)/3 : ℕ) : ℤ) + ((c : ℤ)-3)*10^k := by
  change (Nat.digits 10 p).count 3 = n at hc
  have hlen := (Nat.digits_length_le_iff (by decide : 1 < 10) p).mpr hb
  have hlow := List.count_le_length (a := 3) (l := Nat.digits 10 p)
  have hn3 : p ≠ 3 := by
    rintro rfl
    have : (Nat.digits 10 3).count 3 = 1 := by decide
    omega
  have hmod := Nat.modEq_digits_sum 3 10 (by decide) p
  change p % 3 = (Nat.digits 10 p).sum % 3 at hmod
  have hnot : p % 3 ≠ 0 := by
    intro h
    exact hn3 ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp
      (Nat.dvd_of_mod_eq_zero h)).symm
  have hlen' : (Nat.digits 10 p).length = n + 1 := by
    by_contra! h
    have he : (Nat.digits 10 p).count 3 = (Nat.digits 10 p).length := by omega
    rw [← List.replicate_count_eq_of_count_eq_length he] at hmod
    simp at hmod
    contradiction
  obtain ⟨k,t,c,_,hs⟩ := one_other _ (by omega : (Nat.digits 10 p).length = _)
  have ht : k+t = n := by
    rw [hs] at hlen'
    simp at hlen'
    omega
  have hd : c < 10 := Nat.digits_lt_base (by decide) (by rw [hs]; simp)
  rw [hs] at hmod
  simp at hmod
  have hm : c % 3 ≠ 0 := by omega
  refine ⟨k,c,by omega,?_,?_⟩
  · interval_cases c <;> first | decide | contradiction
  · rw [← Nat.ofDigits_digits 10 p, hs, ← ht]
    exact replace_digit k t c

end NearRepdigit

theorem OMA.solution : OMA.R_oeis_a037059_R2.H2 :=
  fun _ _ hn hp hc hb => NearRepdigit.classify hn hp hc hb
