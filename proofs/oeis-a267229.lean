import OMAStatements.S_oeis_a267229

open PowerSeries Fintype

-- Problem: A267229: Number of length-n 0..5 arrays with no following elements greater than or equal to the first repeated value.
-- Upstream: formal-conjectures statements/oeis-a267229.lean:0 (declaration OMA.S_oeis_a267229.main)
-- Credit: @agchua (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
namespace P1A267229

open OMA.S_oeis_a267229

theorem ok_cc (x y : ℕ) (t : List ℕ) :
    ok (x :: y :: t) = if x = y then t.all (fun c => decide (c < x)) else ok (y :: t) := by
  rw [ok.eq_1]

theorem consSplit (m : ℕ) (P : List ℕ → Bool) :
    (∑ x : Fin (m + 1) → Fin 6,
        if P (List.ofFn (fun i => ((x i : Fin 6) : ℕ))) = true then (1 : ℕ) else 0) =
      ∑ v : Fin 6, ∑ t : Fin m → Fin 6,
        if P ((v : ℕ) :: List.ofFn (fun i => ((t i : Fin 6) : ℕ))) = true then (1 : ℕ) else 0 := by
  rw [← (Fin.consEquiv fun _ => Fin 6).sum_comp,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
  simp [Fin.consEquiv,List.ofFn_succ]

open Finset

def V (m : ℕ) (u : Fin 6) := ∑ t : Fin m → Fin 6,
    if ok (u.val :: List.ofFn (fun i => (t i).val)) then 1 else 0

lemma aV (m : ℕ) : a (m+1) = ∑ u, V m u := by
  rw [a,card_filter,consSplit]
  rfl

lemma step (m : ℕ) (v : Fin 6) : V (m+1) v =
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
    5 * a (m+1) + ∑ u : Fin 6, u.val^m := by
  rw [aV,aV]
  simp only [step]
  rw [sum_comm,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [← sum_erase_add _ _ (mem_univ u),if_pos rfl]
  congr 1
  rw [sum_congr rfl (g := fun _ => V m u) (fun v hv => if_neg (mem_erase.mp hv).1)]
  simp

end P1A267229

open OMA.S_oeis_a267229 P1A267229 in
set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a267229.main := by
  have a1 : a (0+1) = 6 := by rw [aV]; simp [V,ok]
  have hrec : ∀ m, a (m + 1 + 1) = 5 * a (m + 1) + (0 ^ m + 1 + 2 ^ m + 3 ^ m + 4 ^ m + 5 ^ m) := by
    intro m
    rw [total]
    norm_num [Fin.sum_univ_succ]
    ring
  have hq : ∀ m : ℕ, (a (m + 1 + 1) : ℚ) = (-5 * (15 + 5 * 2 ^ (m + 3) + 10 * 3 ^ (m + 2) + 15 * 4 ^ (m + 2) - 97 * 5 ^ (m + 2)) + 12 * 5 ^ (m + 2) * ((m : ℚ) + 2)) / 300 := by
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
  · have hd : (((1 - X) * (1 - 2 * X) * (1 - 3 * X) * (1 - 4 * X) * (1 - 5 * X) ^ 2) : ℚ⟦X⟧) =
        1 - 20*X^1 + 160*X^2 - 650*X^3 + 1399*X^4 - 1490*X^5 + 600*X^6 := by ring
    rw [hd]
    ext (_|_|_|_|_|_|_|_|j) <;>
      simp [pow_succ,mul_add,mul_sub,← mul_assoc,coeff_succ_mul_X,coeff_succ_X_mul,
        coeff_X,coeff_mul_C,← map_ofNat (C : ℚ →+* _),a1,hq] <;> ring
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + 1 := ⟨n - 2, by omega⟩
    rw [hq m]
    push_cast
    ring
