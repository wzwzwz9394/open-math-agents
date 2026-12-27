import OMAReductions.R_oeis_a391055_R1_H1_R1

-- Reduction oeis-a391055.R1.H1.R1.H1.R1 of step oeis-a391055.R1.H1.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a391055_R1_H1_R1_H1_R1

/-!
A weighted descent criterion for the specified prime orbits of OEIS A391055.

For consecutive primes p,q at least 37, write 3p+1=cq. The cofactor
is even and cannot be 6. The cases 2 and 4 are controlled together
by using the following weights W on p, chosen to compensate for a
single ascent. Entries are indexed by p modulo 5 in order 1,2,3,4.

* For p = 3 mod 4 use 120,140,100,164.
* For p = 1 mod 4 use 91,78,100,106.

For c=2, if p is not 7 mod 8, q must be 1 mod 4 and the new weight
compensates for the increase in size. In all cases the value W(p)*p
grows by at most a factor 2. For c=4 or c at least 8 it cannot grow.
Furthermore, at 3 mod 5 or 2 mod 7 the cofactor is a multiple of
10 or 14, respectively, and the weighted value at least halves.

Thus it suffices that visits to the two disjoint sets of residues
satisfy separate upper and lower frequency estimates. These are the
two open inputs below. For comparison, on the cycle 2,7,11,17,13,5
the respective frequencies are 1/6 and 1/3.
-/

open OMA.S_oeis_a391055 Finset


/-- Uniform bounds on the weights. -/
lemma weight_bounds (p : ℕ) :
    let W := fun p : ℕ =>
      if p % 5 = 3 then 100 else if p % 4 = 3 then
        if p % 5 = 1 then 120 else if p % 5 = 2 then 140 else 164
      else if p % 5 = 1 then 91 else if p % 5 = 2 then 78 else 106
    78 ≤ W p ∧ W p ≤ 164 := by
  dsimp only
  split_ifs <;> omega

/-- When the cofactor is two, growth is confined to one class modulo eight. -/
lemma by_two (p q : ℕ) (hp : 37 ≤ p) (hp5 : p % 5 ≠ 0) (hq5 : q % 5 ≠ 0)
    (hq : q % 2 = 1) (h : 3*p+1 = q*2) :
    let W := fun p : ℕ =>
      if p % 5 = 3 then 100 else if p % 4 = 3 then
        if p % 5 = 1 then 120 else if p % 5 = 2 then 140 else 164
      else if p % 5 = 1 then 91 else if p % 5 = 2 then 78 else 106
    W q * q ≤ 2 * (W p * p) ∧ (p % 8 ≠ 7 → W q * q ≤ W p * p) := by
  intro W
  have ha : p % 4 = 3 := by omega
  have hb : p % 5 ≠ 3 := by omega
  have hc : q % 5 ≠ 3 := by omega
  unfold W
  simp only [if_neg hb, if_neg hc, if_pos ha]
  split_ifs <;> omega

/-- For cofactor four the weighted value cannot increase. -/
lemma by_four (p q : ℕ) (hp : 37 ≤ p) (hp5 : p % 5 ≠ 0) (hq5 : q % 5 ≠ 0)
    (h : 3*p+1 = q*4) :
    let W := fun p : ℕ =>
      if p % 5 = 3 then 100 else if p % 4 = 3 then
        if p % 5 = 1 then 120 else if p % 5 = 2 then 140 else 164
      else if p % 5 = 1 then 91 else if p % 5 = 2 then 78 else 106
    W q * q ≤ W p * p := by
  intro W
  have ha : p % 4 ≠ 3 := by omega
  have hb : p % 5 ≠ 3 := by omega
  unfold W
  simp only [if_neg hb, if_neg ha]
  split_ifs <;> omega

/-- A prime has no smaller divisor greater than one. -/
lemma prime_mod {p : ℕ} (hp : p.Prime) {m : ℕ} (hm : 2 ≤ m) (hl : m < p) :
    p % m ≠ 0 := by
  intro he
  exact (hp.eq_one_or_self_of_dvd _ (Nat.dvd_of_mod_eq_zero he)).elim (by omega) (by omega)

/-- Charge a possible doubling or a forced halving using only residues of the source prime. -/
lemma transition {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpl : 37 ≤ p) (hql : 37 ≤ q) (hd : q ∣ 3*p+1) :
    let W := fun p : ℕ =>
      if p % 5 = 3 then 100 else if p % 4 = 3 then
        if p % 5 = 1 then 120 else if p % 5 = 2 then 140 else 164
      else if p % 5 = 1 then 91 else if p % 5 = 2 then 78 else 106
    (W q * q) * 2^(if p % 5 = 3 ∨ p % 7 = 2 then 1 else 0) ≤
      (W p * p) * 2^(if p % 8 = 7 ∧ ¬(p % 5 = 3 ∨ p % 7 = 2) then 1 else 0) := by
  intro W
  have hp5 := prime_mod hp (m := 5) (by decide) (by omega)
  have hq5 := prime_mod hq (m := 5) (by decide) (by omega)
  have hq7 := prime_mod hq (m := 7) (by decide) (by omega)
  have hp2 := prime_mod hp (m := 2) (by decide) (by omega)
  have hq2 := prime_mod hq (m := 2) (by decide) (by omega)
  have hl : 78*p ≤ W p * p := Nat.mul_le_mul_right _ (weight_bounds p).1
  have hu : W q * q ≤ 164*q := Nat.mul_le_mul_right _ (weight_bounds q).2
  obtain ⟨c,hc⟩ := hd
  have heven : c % 2 = 0 := by
    have h : (q*c) % 2 = 0 := by omega
    rw [Nat.mul_mod,show q % 2 = 1 by omega,one_mul,Nat.mod_mod] at h
    exact h
  have hpos : c ≠ 0 := by rintro rfl; simp at hc
  by_cases hs : p % 5 = 3 ∨ p % 7 = 2
  · have drop : 2 * (W q * q) ≤ W p * p := by
      rcases hs with h5 | h7
      · have hdiv : 5 ∣ q*c := Nat.dvd_of_mod_eq_zero (by omega)
        have h5c : c % 5 = 0 := Nat.mod_eq_zero_of_dvd
          (((by decide : Nat.Prime 5).dvd_mul.mp hdiv).resolve_left
            (fun hh => hq5 (Nat.mod_eq_zero_of_dvd hh)))
        have hh : q*10 ≤ q*c := Nat.mul_le_mul_left _ (by omega)
        have wp : W p = 100 := by unfold W; rw [if_pos h5]
        rw [wp]
        omega
      · have hdiv : 7 ∣ q*c := Nat.dvd_of_mod_eq_zero (by omega)
        have h7c : c % 7 = 0 := Nat.mod_eq_zero_of_dvd
          (((by decide : Nat.Prime 7).dvd_mul.mp hdiv).resolve_left
            (fun hh => hq7 (Nat.mod_eq_zero_of_dvd hh)))
        have hh : q*14 ≤ q*c := Nat.mul_le_mul_left _ (by omega)
        omega
    rw [if_pos hs]
    split <;> norm_num <;> omega
  simp only [if_neg hs,pow_zero,mul_one]
  have h6 : c ≠ 6 := by intro h; subst c; omega
  rcases (show c = 2 ∨ c = 4 ∨ 8 ≤ c by omega) with rfl | rfl | h8
  · have hh := by_two p q hpl hp5 hq5 (by omega) hc
    dsimp only at hh
    split
    · rw [pow_one,mul_comm (W p * p) 2]; exact hh.1
    · rw [pow_zero,mul_one]; exact hh.2 (by omega)
  · have hh : W q * q ≤ W p * p := by_four p q hpl hp5 hq5 hc
    split <;> norm_num <;> omega
  · have hh : q*8 ≤ q*c := Nat.mul_le_mul_left _ h8
    split <;> norm_num <;> omega

-- Witness lengths for all starts from 1 through 36, evaluated by the kernel.
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
lemma tiny (p : ℕ) (hp : 1 ≤ p) (hs : p < 37) : ∃ k : ℕ, f^[k] p = 2 := by
  let lengths : Array ℕ := #[1,0,2,3,1,7,5,2,6,11,4,7,2,4,7,6,3,5,6,8,1,9,6,6,7,5,12,4,5,3,10,7,2,12,3,13]
  have h : ∀ i : Fin 36, f^[lengths[i.val]!] (1+i.val) = 2 := by decide +kernel
  let i : Fin 36 := ⟨p-1, by omega⟩
  have he : 1+i.val = p := by dsimp [i]; omega
  exact ⟨lengths[i.val]!, he ▸ h i⟩

/-- Combine the one-step estimates, retaining exact integer powers of two. -/
lemma telescope (u : ℕ → ℕ) (h : ∀ i : ℕ,
      (u i).Prime ∧ 37 ≤ u i ∧ u (i+1) ∣ 3*u i+1) (j : ℕ) :
    let W := fun p : ℕ =>
      if p % 5 = 3 then 100 else if p % 4 = 3 then
        if p % 5 = 1 then 120 else if p % 5 = 2 then 140 else 164
      else if p % 5 = 1 then 91 else if p % 5 = 2 then 78 else 106
    let B := fun i : ℕ => u i % 5 = 3 ∨ u i % 7 = 2
    let A := fun i : ℕ => u i % 8 = 7 ∧ ¬ B i
    W (u j) * u j * 2^((range j).filter B).card ≤
      W (u 0) * u 0 * 2^((range j).filter A).card := by
  intro W B A
  simp only [Finset.card_filter]
  induction j with
  | zero => simp
  | succ j ih =>
    have step : W (u (j+1)) * u (j+1) * 2^(if B j then 1 else 0) ≤
        W (u j) * u j * 2^(if A j then 1 else 0) :=
      transition (h j).1 (h (j+1)).1 (h j).2.1 (h (j+1)).2.1 (h j).2.2
    rw [sum_range_succ,sum_range_succ,pow_add,pow_add]
    calc
      _ = W (u (j+1)) * u (j+1) * 2^(if B j then 1 else 0) *
          2^(∑ i ∈ range j, if B i then 1 else 0) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ step
      _ = W (u j) * u j * 2^(∑ i ∈ range j, if B i then 1 else 0) *
          2^(if A j then 1 else 0) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ ih
      _ = _ := by ac_rfl

/-- A long enough excess of forced halvings contradicts positivity. -/
lemma incompatible (u : ℕ → ℕ) (h : ∀ i : ℕ,
      (u i).Prime ∧ 37 ≤ u i ∧ u (i+1) ∣ 3*u i+1) (j : ℕ) (hj : 20 * (164 * u 0) ≤ j) :
    let B := fun i : ℕ => u i % 5 = 3 ∨ u i % 7 = 2
    let A := fun i : ℕ => u i % 8 = 7 ∧ ¬ B i
    4 * ((range j).filter A).card ≤ j →
    3*j ≤ 10 * ((range j).filter B).card → False := by
  intro B A ha hb
  let W := fun p : ℕ =>
      if p % 5 = 3 then 100 else if p % 4 = 3 then
        if p % 5 = 1 then 120 else if p % 5 = 2 then 140 else 164
      else if p % 5 = 1 then 91 else if p % 5 = 2 then 78 else 106
  let d := ((range j).filter B).card
  let r := ((range j).filter A).card
  have hr : 4*r ≤ j := ha
  have hd : 3*j ≤ 10*d := hb
  have gap : 164*u 0 + r ≤ d := by omega
  have lo := (h j).2.1
  have pw : 78 ≤ W (u j) := (weight_bounds (u j)).1
  have pos : 1 ≤ W (u j) * u j := Nat.mul_pos (by omega) (by omega)
  have hi : W (u 0) * u 0 ≤ 164 * u 0 := Nat.mul_le_mul_right _ (weight_bounds _).2
  apply lt_irrefl (2^d : ℕ)
  calc
    2^d ≤ W (u j) * u j * 2^d := Nat.le_mul_of_pos_left _ pos
    _ ≤ W (u 0) * u 0 * 2^r := telescope u h j
    _ < 2^(164*u 0) * 2^r :=
      Nat.mul_lt_mul_of_pos_right (hi.trans_lt (Nat.lt_pow_self (by decide))) (by positivity)
    _ = 2^(164*u 0 + r) := (pow_add _ _ _).symm
    _ ≤ 2^d := Nat.pow_le_pow_right (by decide) gap

/-- An upper bound on the frequency of possible increases, on arbitrarily long prefixes. -/
def H1 : Prop :=
  ∀ x : ℕ, 512 < x → (3*x+1).Prime → 512 < gpf (9*x+4) → x % 4 = 0 →
    let u := fun i : ℕ => f^[i] (3*x+1)
    ∀ N : ℕ, ∃ j : ℕ, N ≤ j ∧
      4 * ((Finset.range j).filter (fun i =>
        u i % 8 = 7 ∧ ¬ (u i % 5 = 3 ∨ u i % 7 = 2))).card ≤ j

/-- A lower bound on the frequency of forced losses on all sufficiently long prefixes. -/
def H2 : Prop :=
  ∀ x : ℕ, 512 < x → (3*x+1).Prime → 512 < gpf (9*x+4) → x % 4 = 0 →
    let u := fun i : ℕ => f^[i] (3*x+1)
    ∃ N : ℕ, ∀ j : ℕ, N ≤ j →
      3*j ≤ 10 * ((Finset.range j).filter (fun i => u i % 5 = 3 ∨ u i % 7 = 2)).card

theorem main : H1 → H2 → OMA.R_oeis_a391055_R1_H1_R1.H1 := by
  intro h₁ h₂ x hx hp hg hr
  let u := fun i : ℕ => f^[i] (3*x+1)
  have he : f x = 3*x+1 := by
    unfold f gpf
    rw [hp.primeFactors]
    simp
  have hs (i : ℕ) : u (i+1) = gpf (3 * u i + 1) := by
    unfold u
    rw [Function.iterate_succ_apply']
    rfl
  have horb (i : ℕ) : (u i).Prime ∧ u (i+1) ∣ 3*u i+1 := by
    induction i with
    | zero =>
      refine ⟨hp,?_⟩
      rw [hs]
      exact (OMA.R_oeis_a391055_R1.gpf_spec _ (by change 2 ≤ 3*(3*x+1)+1; omega)).2
    | succ i ih =>
      have hlow := ih.1.two_le
      have pr : (u (i+1)).Prime := by
        rw [hs]
        exact (OMA.R_oeis_a391055_R1.gpf_spec _ (by omega)).1
      refine ⟨pr,?_⟩
      rw [hs (i+1)]
      have hlow' := pr.two_le
      exact (OMA.R_oeis_a391055_R1.gpf_spec _ (by omega)).2
  by_cases small : ∃ i : ℕ, u i < 37
  · obtain ⟨i,hi⟩ := small
    obtain ⟨k,hk⟩ := tiny (u i) (by have := (horb i).1.two_le; omega) hi
    exact ⟨k+i+1,by rw [Function.iterate_succ_apply, he, Function.iterate_add_apply]; exact hk⟩
  have hall (i : ℕ) : (u i).Prime ∧ 37 ≤ u i ∧ u (i+1) ∣ 3*u i+1 :=
    ⟨(horb i).1, Nat.le_of_not_lt (fun h => small ⟨i,h⟩), (horb i).2⟩
  obtain ⟨N,hN⟩ := h₂ x hx hp hg hr
  obtain ⟨j,hj,ha⟩ := h₁ x hx hp hg hr (max N (20 * (164 * u 0)))
  exact (incompatible u hall j ((le_max_right _ _).trans hj) ha
    (hN j ((le_max_left _ _).trans hj))).elim

end OMA.R_oeis_a391055_R1_H1_R1_H1_R1
