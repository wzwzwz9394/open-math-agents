import OMAReductions.R_PerfectNumbers_odd_perfect_number_lower_bound_R1_H1_R1_H1_R1

-- Reduction PerfectNumbers.odd_perfect_number.lower_bound.R1.H1.R1.H1.R1.H2.R2 of step PerfectNumbers.odd_perfect_number.lower_bound.R1.H1.R1.H1.R1.H2
-- Credit: @MonMothma1ABY

/-!
# Restricting the common factors of the five components and their divisor sum

Write n = A*m, taking the full powers of 11, 13, 17, 19 and 23 into A.
The divisibility hypothesis gives lower bounds only. Following the component
method of Ochem and Rao, section 3, use S = σ(A) to force divisors in m.
-- Source: https://www.lirmm.fr/~ochem/opn/opn.pdf

Since S divides 2*n, it is coprime to 105. Five separate finite checks
on the geometric sums show that gcd(S,2*A) divides 11^2 * 19 * 23.
Only the terms from 23, 17 and 13 can contribute those factors, respectively.
The checks use the maximal possible A as a common multiple, so there is
no enumeration over the Cartesian product of the five exponent ranges.

Writing g for the gcd, cancellation gives m = (S/g)*t and
σ((S/g)*t) = (2*A/g)*t. This eliminates n and forces a divisor of the
cofactor before any further search. The two open cases ask to exclude this
equation for g = 1 and for g among the eleven nontrivial divisors of 52877.
The additional lower bound on the truncated product is not needed here.
-/

namespace OMA.R_PerfectNumbers_odd_perfect_number_lower_bound_R1_H1_R1_H1_R1_H2_R2

open ArithmeticFunction Finset

def H1 : Prop :=
  ∀ A : ℕ, (11^6 * 13^4 * 17^2 * 19^4 * 23^4) ∣ A → A ∣ (11^148 * 13^154 * 17^124 * 19^132 * 23^120) →
    let S := sigma 1 A
    S.Coprime (2*A) →
    ∀ t : ℕ, 0 < t → (S*t).Coprime (210*A) → A*(S*t) ≤ 10^1500 →
      sigma 1 (S*t) ≠ 2*A*t

def H2 : Prop :=
  ∀ A : ℕ, (11^6 * 13^4 * 17^2 * 19^4 * 23^4) ∣ A → A ∣ (11^148 * 13^154 * 17^124 * 19^132 * 23^120) →
    let S := sigma 1 A
    let g := Nat.gcd S (2*A)
    1 < g → g ∣ 52877 →
    ∀ t : ℕ, 0 < t → (S/g*t).Coprime (210*A) → A*(S/g*t) ≤ 10^1500 →
      sigma 1 (S/g*t) ≠ (2*A/g)*t

lemma geom_value {p : ℕ} (hp : p.Prime) (a : ℕ) :
    sigma 1 (p^a) = (p^(a+1)-1) / (p-1) := by
  rw [sigma_one_apply_prime_pow hp]
  exact (Nat.div_eq_of_eq_mul_left (Nat.sub_pos_of_lt hp.one_lt)
    (geom_sum_mul_of_one_le (Nat.one_le_of_lt hp.one_lt) (a+1)).symm).symm

lemma join_bounds {A B M X Y : ℕ} (hc : A.Coprime B)
    (ha : (sigma 1 A).Coprime 105 → Nat.gcd (sigma 1 A) M ∣ X)
    (hb : (sigma 1 B).Coprime 105 → Nat.gcd (sigma 1 B) M ∣ Y) :
    (sigma 1 (A*B)).Coprime 105 → Nat.gcd (sigma 1 (A*B)) M ∣ X*Y := by
  rw [isMultiplicative_sigma.map_mul_of_coprime hc, Nat.coprime_mul_iff_left]
  rintro ⟨ha',hb'⟩
  obtain ⟨u,v,hu,hv,he⟩ := Nat.dvd_mul.mp (Nat.gcd_dvd_left (sigma 1 A * sigma 1 B) M)
  have hm := Nat.gcd_dvd_right (sigma 1 A * sigma 1 B) M
  rw [← he] at hm ⊢
  exact Nat.mul_dvd_mul
    ((Nat.dvd_gcd hu ((dvd_mul_right u v).trans hm)).trans (ha ha'))
    ((Nat.dvd_gcd hv ((dvd_mul_left v u).trans hm)).trans (hb hb'))

set_option maxRecDepth 5000 in
lemma table11 : ∀ i : Fin 149,
    let s : ℕ := (11^(i.val+1) - 1) / 10
    Nat.Coprime s 105 → Nat.gcd s (2 * (11^148 * 13^154 * 17^124 * 19^132 * 23^120)) ∣ 1 := by
  decide +kernel

set_option maxRecDepth 5000 in
lemma table13 : ∀ i : Fin 155,
    let s : ℕ := (13^(i.val+1) - 1) / 12
    Nat.Coprime s 105 → Nat.gcd s (2 * (11^148 * 13^154 * 17^124 * 19^132 * 23^120)) ∣ 23 := by
  decide +kernel

set_option maxRecDepth 5000 in
lemma table17 : ∀ i : Fin 125,
    let s : ℕ := (17^(i.val+1) - 1) / 16
    Nat.Coprime s 105 → Nat.gcd s (2 * (11^148 * 13^154 * 17^124 * 19^132 * 23^120)) ∣ 19 := by
  decide +kernel

set_option maxRecDepth 5000 in
lemma table19 : ∀ i : Fin 133,
    let s : ℕ := (19^(i.val+1) - 1) / 18
    Nat.Coprime s 105 → Nat.gcd s (2 * (11^148 * 13^154 * 17^124 * 19^132 * 23^120)) ∣ 1 := by
  decide +kernel

set_option maxRecDepth 5000 in
lemma table23 : ∀ i : Fin 121,
    let s : ℕ := (23^(i.val+1) - 1) / 22
    Nat.Coprime s 105 → Nat.gcd s (2 * (11^148 * 13^154 * 17^124 * 19^132 * 23^120)) ∣ 121 := by
  decide +kernel

lemma box {a b c d e : ℕ}
    (ha : a ≤ 148) (hb : b ≤ 154) (hc : c ≤ 124) (hd : d ≤ 132) (he : e ≤ 120) :
    let A := 11^a * 13^b * 17^c * 19^d * 23^e
    (sigma 1 A).Coprime 105 → Nat.gcd (sigma 1 A) (2 * (11^148 * 13^154 * 17^124 * 19^132 * 23^120)) ∣ 52877 := by
  change (sigma 1 (11^a * 13^b * 17^c * 19^d * 23^e)).Coprime 105 →
    Nat.gcd (sigma 1 (11^a * 13^b * 17^c * 19^d * 23^e)) (2 * (11^148 * 13^154 * 17^124 * 19^132 * 23^120)) ∣
      1 * 23 * 19 * 1 * 121
  refine join_bounds (by
    repeat' first
      | apply Nat.Coprime.mul_left
      | apply Nat.Coprime.pow_left
      | apply Nat.Coprime.pow_right
      | decide) ?_ ?_
  · refine join_bounds (by
      repeat' first
        | apply Nat.Coprime.mul_left
        | apply Nat.Coprime.pow_left
        | apply Nat.Coprime.pow_right
        | decide) ?_ ?_
    · refine join_bounds (by
        repeat' first
          | apply Nat.Coprime.mul_left
          | apply Nat.Coprime.pow_left
          | apply Nat.Coprime.pow_right
          | decide) ?_ ?_
      · refine join_bounds (by
          repeat' first
            | apply Nat.Coprime.mul_left
            | apply Nat.Coprime.pow_left
            | apply Nat.Coprime.pow_right
            | decide) ?_ ?_
        · rw [geom_value (by decide : Nat.Prime 11)]
          exact table11 ⟨a,by omega⟩
        · rw [geom_value (by decide : Nat.Prime 13)]
          exact table13 ⟨b,by omega⟩
      · rw [geom_value (by decide : Nat.Prime 17)]
        exact table17 ⟨c,by omega⟩
    · rw [geom_value (by decide : Nat.Prime 19)]
      exact table19 ⟨d,by omega⟩
  · rw [geom_value (by decide : Nat.Prime 23)]
    exact table23 ⟨e,by omega⟩

lemma disjoint {p n A m : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (hs : n = A*m) (h : p ^ n.factorization p ∣ A) : p.Coprime m := by
  rw [hp.coprime_iff_not_dvd]
  intro hd
  apply Nat.pow_succ_factorization_not_dvd hn hp
  rw [pow_succ]
  exact (Nat.mul_dvd_mul h hd).trans (dvd_of_eq hs.symm)

lemma separate (n : ℕ) (hn : n ≠ 0) (seed : (11^6 * 13^4 * 17^2 * 19^4 * 23^4) ∣ n) :
    let A := 11 ^ n.factorization 11 * 13 ^ n.factorization 13 *
      17 ^ n.factorization 17 * 19 ^ n.factorization 19 * 23 ^ n.factorization 23
    ∃ m, n = A*m ∧ A.Coprime m ∧ (11^6 * 13^4 * 17^2 * 19^4 * 23^4) ∣ A := by
  let A := 11 ^ n.factorization 11 * 13 ^ n.factorization 13 *
    17 ^ n.factorization 17 * 19 ^ n.factorization 19 * 23 ^ n.factorization 23
  have primePower (p : ℕ) : p ^ n.factorization p ∣ n :=
    ⟨_, (Nat.ordProj_mul_ordCompl_eq_self n p).symm⟩
  have divides : A ∣ n := by
    refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by
      repeat' first
        | apply Nat.Coprime.mul_left
        | apply Nat.Coprime.pow_left
        | apply Nat.Coprime.pow_right
        | decide) ?_ (primePower 23)
    refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by
      repeat' first
        | apply Nat.Coprime.mul_left
        | apply Nat.Coprime.pow_left
        | apply Nat.Coprime.pow_right
        | decide) ?_ (primePower 19)
    refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by
      repeat' first
        | apply Nat.Coprime.mul_left
        | apply Nat.Coprime.pow_left
        | apply Nat.Coprime.pow_right
        | decide) ?_ (primePower 17)
    refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (by
      repeat' first
        | apply Nat.Coprime.mul_left
        | apply Nat.Coprime.pow_left
        | apply Nat.Coprime.pow_right
        | decide) ?_ (primePower 13)
    exact primePower 11
  obtain ⟨m,hm⟩ := divides
  have c11 : Nat.Coprime 11 m := by
    apply disjoint (by decide) hn hm
    unfold A
    apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_left
    exact dvd_refl _
  have c13 : Nat.Coprime 13 m := by
    apply disjoint (by decide) hn hm
    unfold A
    apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_left
    exact dvd_mul_left _ _
  have c17 : Nat.Coprime 17 m := by
    apply disjoint (by decide) hn hm
    unfold A
    apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_left
    exact dvd_mul_left _ _
  have c19 : Nat.Coprime 19 m := by
    apply disjoint (by decide) hn hm
    unfold A
    apply dvd_mul_of_dvd_left
    exact dvd_mul_left _ _
  have c23 : Nat.Coprime 23 m := by
    apply disjoint (by decide) hn hm
    unfold A
    exact dvd_mul_left _ _
  have all (a b c d e : ℕ) : Nat.Coprime (11^a * 13^b * 17^c * 19^d * 23^e) m := by
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨c11.pow_left a,c13.pow_left b⟩,c17.pow_left c⟩,c19.pow_left d⟩,c23.pow_left e⟩
  exact ⟨m,hm,all _ _ _ _ _,(all 6 4 2 4 4).dvd_of_dvd_mul_right (seed.trans (dvd_of_eq hm))⟩

lemma cancellation {S B m r : ℕ} (hs : 0 < S) (hm : 0 < m)
    (h : S*r = B*m) :
    let g := Nat.gcd S B
    ∃ t : ℕ, 0 < t ∧ m = S/g*t ∧ r = B/g*t := by
  let g := Nat.gcd S B
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hs
  have eq : S/g*r = B/g*m := by
    apply Nat.mul_left_cancel hg
    rw [← mul_assoc, ← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_left S B),
      Nat.mul_div_cancel' (Nat.gcd_dvd_right S B)]
    exact h
  have cp : Nat.Coprime (S/g) (B/g) := Nat.coprime_div_gcd_div_gcd hg
  have dv := cp.dvd_of_dvd_mul_left (show S/g ∣ B/g*m by rw [← eq]; exact dvd_mul_right _ _)
  obtain ⟨t,ht⟩ := dv
  have pos := Nat.pos_of_dvd_of_pos (show S/g ∣ m from ⟨t,ht⟩) hm
  refine ⟨t, Nat.pos_of_dvd_of_pos (dvd_mul_left t (S/g) |>.trans (dvd_of_eq ht.symm)) hm, ht, ?_⟩
  apply Nat.mul_left_cancel pos
  rw [eq, ht, mul_left_comm]

theorem main : H1 → H2 → OMA.R_PerfectNumbers_odd_perfect_number_lower_bound_R1_H1_R1_H1_R1.H2 := by
  intro noCommon someCommon n ho hn size hc _ bounds seed
  obtain ⟨ha,hb,hd,he,hf⟩ := bounds
  let A := 11 ^ n.factorization 11 * 13 ^ n.factorization 13 *
    17 ^ n.factorization 17 * 19 ^ n.factorization 19 * 23 ^ n.factorization 23
  have top : A ∣ (11^148 * 13^154 * 17^124 * 19^132 * 23^120) :=
    Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
      (pow_dvd_pow 11 ha) (pow_dvd_pow 13 hb)) (pow_dvd_pow 17 hd))
        (pow_dvd_pow 19 he)) (pow_dvd_pow 23 hf)
  obtain ⟨m,hm,cop,lo⟩ := separate n hn.2.ne' seed
  change n = A*m at hm
  change A.Coprime m at cop
  have am : 0 < A*m := hm ▸ hn.2
  have ap := Nat.pos_of_dvd_of_pos (dvd_mul_right A m) am
  have mp := Nat.pos_of_dvd_of_pos (dvd_mul_left m A) am
  let S := sigma 1 A
  have id : S * sigma 1 m = 2*A*m := by
    change sigma 1 A * sigma 1 m = _
    rw [← isMultiplicative_sigma.map_mul_of_coprime cop, mul_assoc 2 A m, ← hm,
      sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hn.2).mp hn
  have sd : S ∣ 2*n := by
    rw [hm, ← mul_assoc, ← id]
    exact dvd_mul_right _ _
  have cs : S.Coprime 105 := Nat.Coprime.of_dvd_left sd
    ((by decide : Nat.Coprime 2 105).mul_left hc)
  let g := Nat.gcd S (2*A)
  have gb : g ∣ 52877 :=
    (Nat.gcd_dvd_gcd_of_dvd_right S (Nat.mul_dvd_mul (dvd_refl 2) top)).trans
      (box ha hb hd he hf cs)
  have sp : 0 < S := sigma_pos_iff.mpr ap
  have gp : 0 < g := Nat.gcd_pos_of_pos_left _ sp
  obtain ⟨t,tp,mt,eq⟩ := cancellation sp mp id
  change m = S/g*t at mt
  change sigma 1 m = 2*A/g*t at eq
  have small : A*m ≤ 10^1500 := hm.symm.trans_le size
  have outside : m.Coprime (210*A) := by
    have md : m ∣ n := (dvd_mul_left m A).trans (dvd_of_eq hm.symm)
    have c210 : n.Coprime 210 := ((Nat.coprime_two_left.mpr ho).symm.mul_right hc)
    exact (Nat.Coprime.of_dvd_left md c210).mul_right cop.symm
  rw [mt] at eq outside small
  by_cases one : g = 1
  · rw [one,Nat.div_one,Nat.div_one] at eq
    rw [one,Nat.div_one] at outside small
    exact noCommon A lo top one t tp outside small eq
  exact someCommon A lo top (show 1 < g by omega) gb t tp outside small eq

end OMA.R_PerfectNumbers_odd_perfect_number_lower_bound_R1_H1_R1_H1_R1_H2_R2
