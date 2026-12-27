import OMAReductions.R_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2

lemma foldr_replicate_flatten (fa fc : ℕ → ℕ) (word : List Bool) :
    ∀ (k y : ℕ),
      ((List.replicate k word).flatten).foldr (fun bit acc => if bit then fc acc else fa acc) y =
      (fun z => word.foldr (fun bit acc => if bit then fc acc else fa acc) z)^[k] y := by
  intro k
  induction k with
  | zero =>
    intro y
    rfl
  | succ k ih =>
    intro y
    rw [List.replicate_succ, List.flatten_cons, List.foldr_append, ih y,
      Function.iterate_succ_apply']

lemma iter_mul_eq (f : ℕ → ℕ) (m : ℕ) :
    ∀ (p x : ℕ), (f^[m])^[p] x = f^[m * p] x := by
  intro p
  induction p with
  | zero =>
    intro x
    simp
  | succ p ih =>
    intro x
    rw [Function.iterate_succ_apply', ih x, ← Function.iterate_add_apply,
      Nat.mul_succ, Nat.add_comm]

lemma prime_of_trial_div (p : ℕ)
    (h : (decide (2 ≤ p) &&
      (List.range (Nat.sqrt p + 1)).all (fun d => decide (d < 2 ∨ p % d ≠ 0))) = true) :
    Nat.Prime p := by
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨h2, hall⟩ := h
  by_contra hnp
  have hp1 : p ≠ 1 := by omega
  have hmf_prime : Nat.Prime p.minFac := Nat.minFac_prime hp1
  have hmf_ge2 : 2 ≤ p.minFac := hmf_prime.two_le
  have hmf_sq : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
  have hmf_le_sqrt : p.minFac ≤ Nat.sqrt p := Nat.le_sqrt.mpr (by simpa [sq] using hmf_sq)
  have hchk := hall p.minFac (List.mem_range.mpr (by omega))
  rw [decide_eq_true_eq] at hchk
  have hmod : p % p.minFac = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p)
  rcases hchk with hlt | hne
  · omega
  · exact hne hmod

end OMA.P_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2

theorem OMA.solution :
    OMA.R_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
  refine ⟨?_, OMA.P_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2.prime_of_trial_div⟩
  intro fa fc word x m p hne heq
  let word' : List Bool := (List.replicate m word).flatten
  let f : ℕ → ℕ := fun z => word.foldr (fun bit acc => if bit then fc acc else fa acc) z
  have hfun :
      (fun y => word'.foldr (fun bit acc => if bit then fc acc else fa acc) y) = f^[m] := by
    funext y
    exact OMA.P_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2.foldr_replicate_flatten
      fa fc word m y
  refine ⟨word', ?_, ?_⟩
  · have h1 : word'.foldr (fun bit acc => if bit then fc acc else fa acc) x = f^[m] x :=
      OMA.P_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2.foldr_replicate_flatten
        fa fc word m x
    rw [h1]
    exact hne
  · rw [hfun,
      OMA.P_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2.iter_mul_eq f m p x]
    exact heq
