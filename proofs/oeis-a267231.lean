import OMAStatements.S_oeis_a267231
open PowerSeries

-- Problem: A267231: Number of length-n 0..7 arrays with no following elements greater than or equal to the first repeated value.
-- Upstream: formal-conjectures statements/oeis-a267231.lean:0 (declaration OMA.S_oeis_a267231.main)
-- Credit: @agchua (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
-- Proof idea (as for A267465): split an array of length m+1 into its first entry v and the rest
-- (Fin.consEquiv). Let V(m, v) count the admissible arrays of length m+1 that start with v, and
-- B(m, v) the arrays of length m with all entries less than v, so B(m, v) = v^m. Looking at the
-- second entry u: if u = v, the first repeated value is v and the rest must be less than v;
-- otherwise the array is admissible iff its tail is. So V(m+1, v) = B(m, v) + Sum_{u != v} V(m, u),
-- and summing over v, a(m+2) = 7a(m+1) + 0^m + 1 + 2^m + ... + 7^m with a(1) = 8. This gives the closed form
-- by induction (for n >= 2), the closed form is annihilated by (1 - x)(1 - 2x)(1 - 3x)(1 - 4x)(1 - 5x)(1 - 6x)(1 - 7x)^2 (a ring
-- identity, with 6^n = 2^n 3^n where needed), and the g.f. follows by comparing coefficients.

namespace P1A267231

open OMA.S_oeis_a267231

theorem ok_cc (x y : ℕ) (t : List ℕ) :
    ok (x :: y :: t) = if x = y then t.all (fun c => decide (c < x)) else ok (y :: t) := by
  rw [ok.eq_1]

theorem consSplit (m : ℕ) (P : List ℕ → Bool) :
    (∑ x : Fin (m + 1) → Fin 8,
        if P (List.ofFn (fun i => ((x i : Fin 8) : ℕ))) = true then (1 : ℕ) else 0) =
      ∑ v : Fin 8, ∑ t : Fin m → Fin 8,
        if P ((v : ℕ) :: List.ofFn (fun i => ((t i : Fin 8) : ℕ))) = true then (1 : ℕ) else 0 := by
  rw [← (Fin.consEquiv fun _ => Fin 8).sum_comp,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
  simp [Fin.consEquiv,List.ofFn_succ]

open Finset

def V (m : ℕ) (u : Fin 8) := ∑ t : Fin m → Fin 8,
    if ok (u.val :: List.ofFn (fun i => (t i).val)) then 1 else 0

lemma aV (m : ℕ) : a (m+1) = ∑ u, V m u := by
  rw [a,card_filter,consSplit]
  rfl

lemma step (m : ℕ) (v : Fin 8) : V (m+1) v =
    ∑ u, if v = u then v.val^m else V m u := by
  rw [V,consSplit m (fun l => ok (v.val :: l))]
  refine sum_congr rfl fun u _ => ?_
  by_cases h : v = u
  · subst u
    rw [if_pos rfl]
    have c : (Fintype.piFinset fun _ : Fin m => Iio v).card = v.val^m := by
      simp [Fintype.card_piFinset]
    rw [← c,← card_filter]
    congr 1
    ext f
    simp [ok_cc,List.all_eq_true,Fintype.mem_piFinset]
  · simp [ok_cc,V,h,Fin.val_inj]

lemma total (m : ℕ) : a (m+1+1) =
    7 * a (m+1) + ∑ u : Fin 8, u.val^m := by
  rw [aV,aV]
  simp only [step]
  rw [sum_comm,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [← sum_erase_add _ _ (mem_univ u),if_pos rfl]
  congr 1
  rw [sum_congr rfl (g := fun _ => V m u) (fun v hv => if_neg (mem_erase.mp hv).1)]
  simp

end P1A267231

open OMA.S_oeis_a267231 P1A267231 in
set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a267231.main := by
  have a1 : a (0+1) = 8 := by rw [aV]; simp [V,ok]
  have hrec : ∀ m, a (m + 1 + 1) = 7 * a (m + 1) + (0 ^ m + 1 + 2 ^ m + 3 ^ m + 4 ^ m + 5 ^ m + 6 ^ m + 7 ^ m) := by
    intro m
    rw [total,Fin.sum_univ_eight]
    simp
  have hq : ∀ m : ℕ, (a (m + 1 + 1) : ℚ) = (-7 * (70 + 21 * 2 ^ (m + 3) + 35 * 3 ^ (m + 2) + 70 * 6 ^ (m + 2) + 35 * 4 ^ (m + 2) + 42 * 5 ^ (m + 2) - 627 * 7 ^ (m + 2)) + 60 * 7 ^ (m + 2) * ((m : ℚ) + 2)) / 2940 := by
    intro m
    induction m with
    | zero =>
      norm_num [hrec,a1]
    | succ k ih =>
      rw [hrec]
      push_cast
      rw [ih,zero_pow (by omega : k+1 ≠ 0)]

      ring
  refine ⟨?_, ?_⟩
  · have hd : (((1 - X) * (1 - 2 * X) * (1 - 3 * X) * (1 - 4 * X) * (1 - 5 * X) * (1 - 6 * X) * (1 - 7 * X) ^ 2) : ℚ⟦X⟧) =
        1 - 35*X^1 + 518*X^2 - 4214*X^3 + 20489*X^4 - 60515*X^5 + 104992*X^6 - 96516*X^7 + 35280*X^8 := by ring
    rw [hd]
    ext (_|_|_|_|_|_|_|_|_|_|j) <;>
      simp [pow_succ,mul_add,mul_sub,← mul_assoc,coeff_succ_mul_X,coeff_succ_X_mul,
        coeff_X,coeff_mul_C,← map_ofNat (C : ℚ →+* _),a1,hq] <;> ring
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + 1 := ⟨n - 2, by omega⟩
    have h6 : ∀ t : ℕ, (6 : ℚ) ^ t = 2 ^ t * 3 ^ t := by
      intro t
      rw [← mul_pow]
      norm_num
    rw [hq m]
    simp only [h6]
    push_cast
    ring
