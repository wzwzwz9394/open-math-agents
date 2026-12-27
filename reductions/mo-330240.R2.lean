import OMAStatements.S_mo_330240

-- Credit: @rongou
-- Team note 882601 introduced leading-degree pivots in place of exact monomials.
-- Here a coefficient formula certifies a pivot for 52 residue classes modulo 64.
-- The remaining two hypotheses ask for one monic pivot per exceptional degree.
--
-- Reflect A(n+2) through degree n. Its kth coefficient is
-- binomial(n+k+2, 3*k+2) modulo two. Pascal's identity and the fourth-power
-- Frobenius identity give exactly the reflected recurrence from the source.
namespace OMA.R_mo_330240_R2
open Polynomial OMA.S_mo_330240

private lemma char_two : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero _ 2

private lemma row4 : A 4 = X := by simp [A]
private lemma row5 : A 5 = 0 := by
  simp [A]
  ring_nf
  simp [char_two]

private lemma row_degree (n : ℕ) : (A (n+2)).natDegree ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [A]
    | 1 => simp [A]
    | 2 => simp [row4]
    | 3 => simp [row5]
    | n+4 =>
      change (X^4 * A (n+2) + X^2 * A (n+3) + X * A (n+4)).natDegree ≤ n+4
      apply (Polynomial.natDegree_add_le _ _).trans
      apply max_le
      · apply (Polynomial.natDegree_add_le _ _).trans
        apply max_le
        · apply natDegree_mul_le.trans
          rw [natDegree_X_pow]
          have h := ih n (by omega)
          omega
        · apply natDegree_mul_le.trans
          rw [natDegree_X_pow]
          have h : (A (n+3)).natDegree ≤ n+1 := ih (n+1) (by omega)
          omega
      · apply natDegree_mul_le.trans
        rw [natDegree_X]
        have h : (A (n+4)).natDegree ≤ n+2 := ih (n+2) (by omega)
        omega

private lemma reflected_rec (n : ℕ) :
    reflect (n+4) (A (n+6)) = reflect n (A (n+2)) +
      X * reflect (n+1) (A (n+3)) + X * reflect (n+2) (A (n+4)) := by
  change reflect (n+4) (X^4 * A (n+2) + X^2 * A (n+3) + X * A (n+4)) = _
  rw [reflect_add, reflect_add]
  have first := reflect_mul (X^4 : (ZMod 2)[X]) (A (n+2)) (F := 4) (by simp) (row_degree n)
  have mid := reflect_mul (X^2 : (ZMod 2)[X]) (A (n+3)) (F := 3) (by simp) (row_degree (n+1))
  have last := reflect_mul (X : (ZMod 2)[X]) (A (n+4)) (F := 2) (by simp) (row_degree (n+2))
  rw [show 4+n=n+4 by omega] at first
  rw [show 3+(n+1)=n+4 by omega] at mid
  rw [show 2+(n+2)=n+4 by omega] at last
  rw [first, mid, last, reflect_monomial, reflect_monomial]
  have x : reflect 2 (X : (ZMod 2)[X]) = X := by
    simpa using (reflect_monomial (R := ZMod 2) 2 1)
  simp [x, show revAt 4 4 = 0 by rfl, show revAt 3 2 = 1 by rfl]

private lemma choose_four_poly (m r : ℕ) :
    (((m+4).choose r : ℕ) : ZMod 2) = (m.choose r : ZMod 2) +
      if 4 ≤ r then (m.choose (r-4) : ZMod 2) else 0 := by
  have four : (1 + X : (ZMod 2)[X])^4 = 1 + X^4 := by
    rw [show 4 = 2*2 by decide, pow_mul, add_pow_char, add_pow_char, ← pow_mul]
    simp [← pow_mul]
  rw [← coeff_one_add_X_pow, pow_add, four, mul_add, mul_one, coeff_add,
    coeff_one_add_X_pow, coeff_mul_X_pow']
  simp [coeff_one_add_X_pow]

private lemma band_recurrence (n k : ℕ) :
    (((n+4+(k+1)+2).choose (3*(k+1)+2) : ℕ) : ZMod 2) =
      ((n+(k+1)+2).choose (3*(k+1)+2) : ZMod 2) +
      ((n+1+k+2).choose (3*k+2) : ZMod 2) +
      ((n+2+k+2).choose (3*k+2) : ZMod 2) := by
  have p := choose_four_poly (n+k+3) (3*k+5)
  rw [if_pos (by omega), show 3*k+5-4=3*k+1 by omega] at p
  have step := Nat.choose_succ_succ (n+k+3) (3*k+1)
  have h : ((n+k+4).choose (3*k+2) : ZMod 2) =
      ((n+k+3).choose (3*k+1) : ZMod 2) + ((n+k+3).choose (3*k+2) : ZMod 2) := by
    rw [← Nat.cast_add]
    exact congrArg (fun z : ℕ => (z : ZMod 2)) step
  rw [show n+4+(k+1)+2 = n+k+3+4 by omega, show 3*(k+1)+2=3*k+5 by omega, p,
    show n+(k+1)+2=n+k+3 by omega,
    show n+1+k+2=n+k+3 by omega, show n+2+k+2=n+k+4 by omega, h]
  have cancel (a b c : ZMod 2) : a+c = a+b+(c+b) := calc
    a+c = (a+c)+(b+b) := by rw [CharTwo.add_self_eq_zero, add_zero]
    _ = _ := by abel
  exact cancel _ _ _

private lemma start0 : reflect 0 (A 2) = 1 := by change reflect 0 (1 : (ZMod 2)[X]) = 1; simp [reflect_one]
private lemma start1 : reflect 1 (A 3) = 1 := reflect_one_X
private lemma start2 : reflect 2 (A 4) = X := by rw [row4]; simpa using (reflect_monomial (R := ZMod 2) 2 1)
private lemma start3 : reflect 3 (A 5) = 0 := by rw [row5,reflect_zero]

private lemma reflected_coeff (n k : ℕ) :
    (reflect n (A (n+2))).coeff k = ((n+k+2).choose (3*k+2) : ZMod 2) := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      all_goals first | rw [start0] | rw [start1] | rw [start2] | rw [start3]
      all_goals by_cases h : k ≤ 1
      all_goals first
        | interval_cases k <;> norm_num [coeff_X, Nat.choose, coeff_one] <;> decide
        | rw [Nat.choose_eq_zero_of_lt (by omega)]
          simp [coeff_one, coeff_X, show k ≠ 0 by omega, show 1 ≠ k by omega]
    | n+4 =>
      rw [reflected_rec, coeff_add, coeff_add]
      cases k with
      | zero =>
        simp only [coeff_X_mul_zero, add_zero, ih n (by omega)]
        have h := choose_four_poly (n+2) 2
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h.symm
      | succ k =>
        rw [coeff_X_mul, coeff_X_mul, ih n (by omega), ih (n+1) (by omega), ih (n+2) (by omega)]
        exact (band_recurrence n k).symm

-- Lucas' theorem in characteristic two tests whether every bit of the lower index
-- is also a bit of the upper index.
private lemma choose_bits (n k : ℕ) :
    (n.choose k : ZMod 2) = if k &&& n = k then 1 else 0 := by
  induction k using Nat.strong_induction_on generalizing n with
  | h k ih =>
    by_cases kz : k = 0
    · simp [kz]
    have lucas : (n.choose k : ZMod 2) =
        ((n%2).choose (k%2) : ZMod 2) * ((n/2).choose (k/2) : ZMod 2) := by
      rw [← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]
      exact Choose.choose_modEq_choose_mod_mul_choose_div_nat
    have bit : k &&& n = k ↔ (k%2 = 0 ∨ n%2 = 1) ∧ k/2 &&& (n/2) = k/2 := by
      have half := Nat.and_div_two (a := k) (b := n)
      have unit := Nat.and_mod_two_eq_one (a := k) (b := n)
      omega
    rw [lucas, ih (k/2) (by omega)]
    simp only [bit]
    have nk : n%2=0 ∨ n%2=1 := by omega
    have kk : k%2=0 ∨ k%2=1 := by omega
    rcases nk with hn | hn <;> rcases kk with hk | hk <;> simp [hn,hk]

private lemma row_coeff_bits (n d : ℕ) :
    (A (n+2)).coeff d = if d ≤ n ∧
      (3*(n-d)+2) &&& (n+(n-d)+2) = 3*(n-d)+2 then 1 else 0 := by
  by_cases hd : d ≤ n
  · have h := reflected_coeff n (n-d)
    rw [coeff_reflect, revAt_le (by omega), show n-(n-d)=d by omega, choose_bits] at h
    simpa [hd] using h
  · rw [coeff_eq_zero_of_natDegree_lt ((row_degree n).trans_lt (by omega))]
    simp [hd]

private lemma and_small (a n : ℕ) (ha : a < 128) : a &&& n = a &&& (n%128) := by
  have eq := Nat.and_mod_two_pow (a := a) (b := n) (n := 7)
  have small : a &&& n < 128 := lt_of_le_of_lt Nat.and_le_left ha
  simpa only [show 2^7=128 by decide, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt ha] using eq

private lemma local_bit (d : ℕ) (i j : Fin 42) :
    (A (d+j.val+2)).coeff (d+i.val) = if i ≤ j ∧
        (3*(j.val-i.val)+2) &&& ((d%128+j.val+(j.val-i.val)+2)%128) = 3*(j.val-i.val)+2
      then 1 else 0 := by
  rw [row_coeff_bits]
  simp only [Nat.add_le_add_iff_left, Nat.add_sub_add_left]
  rw [and_small (3*(j.val-i.val)+2) _ (by have := j.isLt; omega)]
  have eq : (d+j.val+(j.val-i.val)+2)%128 = (d%128+j.val+(j.val-i.val)+2)%128 := by omega
  rw [eq]
  rfl

-- A row with offset j has degree at most d+j. Each offset is at most 41,
-- so the lower binomial index 3*(j-i)+2 stays below 128 whenever i ≤ j.
-- The low seven bits therefore certify all coefficients at and above d.
-- The entries in each list are offsets from the requested leading degree.
-- The four longer patterns split further modulo 128 because more binary digits matter.
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16000 in
private lemma finite_band :
    ∀ r : Fin 128,
      r.val%64 ∉ ({14,26,30,31,42,43,46,47,58,59,62,63} : Finset ℕ) →
      ∃ s : List (Fin 42), ∀ i : Fin 42,
        (s.map (fun j => if i ≤ j ∧
          (3*(j.val-i.val)+2) &&& ((r.val+j.val+(j.val-i.val)+2)%128) = 3*(j.val-i.val)+2
          then (1 : ZMod 2) else 0)).sum = if i.val = 0 then 1 else 0 := by
  let offsets (r : Fin 128) : List (Fin 42) :=
    match r.val with
    | 10 => [2,7,10,17,18,28,29,32,33,36,41]
    | 11 => [5,14,15,22,23]
    | 15 => [5,10,12,13,18,23,24,27,31]
    | 27 => [5,6,10,12,15,16,18,22,23]
    | 74 => [2,10,13,16,17,18,28,29,32,33,36,41]
    | 75 => [2,5,14,15,22,23]
    | 79 => [2,5,8,10,11,12,13,18,23,24,27,31]
    | 91 => [2,5,6,10,12,15,16,18,22,23]
    | v => if v%4 ≤ 1 then [0] else if v%16 = 6 then [2,3,4] else [2,4]
  have cert : ∀ r : Fin 128,
      r.val%64 ∉ ({14,26,30,31,42,43,46,47,58,59,62,63} : Finset ℕ) →
      ∀ i : Fin 42, ((offsets r).map (fun j => if i ≤ j ∧
          (3*(j.val-i.val)+2) &&& ((r.val+j.val+(j.val-i.val)+2)%128) = 3*(j.val-i.val)+2
          then (1 : ZMod 2) else 0)).sum = if i.val = 0 then 1 else 0 := by
    decide +kernel
  exact fun r hr => ⟨offsets r, cert r hr⟩

-- The pivot hypotheses concern only the seven even and five odd exceptional
-- residues. Lower terms of a pivot may have arbitrary coefficients.
def H1 : Prop := ∀ d : ℕ, d%64 ∈ ({14,26,30,42,46,58,62} : Finset ℕ) →
  ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d

def H2 : Prop := ∀ d : ℕ, d%64 ∈ ({31,43,47,59,63} : Finset ℕ) →
  ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d

private lemma automatic_pivot (d : ℕ)
    (hd : d%64 ∉ ({14,26,30,31,42,43,46,47,58,59,62,63} : Finset ℕ)) :
    ∃ p ∈ Submodule.span (ZMod 2) (Set.range A), p.Monic ∧ p.natDegree = d := by
  let r : Fin 128 := ⟨d%128, by omega⟩
  have hr : r.val%64 = d%64 := by dsimp [r]; omega
  obtain ⟨s, hs⟩ := finite_band r (by rwa [hr])
  let p := (s.map fun j : Fin 42 => A (d+j.val+2)).sum
  have hp : p ∈ Submodule.span (ZMod 2) (Set.range A) := by
    change (s.map _).sum ∈ _
    apply list_sum_mem
    intro q hq
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hq
    exact Submodule.subset_span (Set.mem_range_self _)
  have band (i : Fin 42) : p.coeff (d+i.val) = if i.val=0 then 1 else 0 := by
    dsimp only [p]
    rw [coeff_list_sum_map]
    simpa only [local_bit, r] using hs i
  have hd0 : p.coeff d = 1 := by simpa using band 0
  have above (m : ℕ) (hm : d < m) : p.coeff m = 0 := by
    by_cases near : m-d < 42
    · have h := band ⟨m-d,near⟩
      simpa only [show d+(m-d)=m by omega, if_neg (by omega : ¬m-d=0)] using h
    · dsimp only [p]
      rw [coeff_list_sum_map]
      apply List.sum_eq_zero
      intro a h
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp h
      apply coeff_eq_zero_of_natDegree_lt ((row_degree _).trans_lt ?_)
      have := j.isLt
      omega
  have hdeg : p.natDegree = d :=
    le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr above)
      (le_natDegree_of_ne_zero (by rw [hd0]; decide))
  refine ⟨p,hp,?_,hdeg⟩
  change p.coeff p.natDegree = 1
  rwa [hdeg]

theorem main : H1 → H2 → type_of% @OMA.S_mo_330240.main := by
  intro evenPivots oddPivots
  have pivots (d : ℕ) : ∃ p ∈ Submodule.span (ZMod 2) (Set.range A),
      p.Monic ∧ p.natDegree=d := by
    by_cases evenCase : d%64 ∈ ({14,26,30,42,46,58,62} : Finset ℕ)
    · exact evenPivots d evenCase
    by_cases oddCase : d%64 ∈ ({31,43,47,59,63} : Finset ℕ)
    · exact oddPivots d oddCase
    apply automatic_pivot
    simp only [Finset.mem_insert, Finset.mem_singleton] at evenCase oddCase ⊢
    tauto
  apply top_unique
  intro p hp
  clear hp
  induction p using degree_lt_wf.induction with
  | h p ih =>
    by_cases zero : p=0
    · rw [zero]
      exact Submodule.zero_mem _
    obtain ⟨q, hq, monic, hdeg⟩ := pivots p.natDegree
    have lead : p.leadingCoeff=1 := by
      have nonzero := leadingCoeff_ne_zero.mpr zero
      have binary (z : ZMod 2) : z=0 ∨ z=1 := by revert z; decide
      exact (binary _).resolve_left nonzero
    have smaller : (p-q).degree < p.degree := by
      apply degree_sub_lt_left _ zero (lead.trans monic.symm)
      rw [degree_eq_natDegree zero, degree_eq_natDegree monic.ne_zero, hdeg]
    simpa only [sub_add_cancel] using Submodule.add_mem _ (ih (p-q) smaller) hq

end OMA.R_mo_330240_R2
