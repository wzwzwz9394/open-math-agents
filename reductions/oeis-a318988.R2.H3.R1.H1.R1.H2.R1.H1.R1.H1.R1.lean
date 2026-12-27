import OMAReductions.R_oeis_a318988_R2_H3_R1_H1_R1_H2_R1_H1_R1

-- Reduction oeis-a318988.R2.H3.R1.H1.R1.H2.R1.H1.R1.H1.R1 of step oeis-a318988.R2.H3.R1.H1.R1.H2.R1.H1.R1.H1
-- Credit: @AvPrince26

namespace OMA.R_oeis_a318988_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1

open Pell Pell.Solution₁
open OMA.R_oeis_a318988_R2_H3_R1_H1_R1_H2_R1_H1_R1 (translate twenty_one at_tail)

variable {d : ℤ}

-- Scale by powers of the real coordinate to leave two terms modulo w².
theorem expansion (a : Solution₁ d) (n : ℕ) :
    let w := d*a.y^2
    ∃ B r s : ℤ, (a^n).y = a.y*B ∧
      (a^n).x*a.x^n = 1 + ((n+1).choose 2 : ℤ)*w + w^2*r ∧
      B*a.x^(n+1) = n + ((n+2).choose 3 : ℤ)*w + w^2*s := by
  let w := d*a.y^2
  have x2 : a.x^2 = 1+w := a.prop_x
  induction n with
  | zero =>
    exact ⟨0,0,0,by simp [y_one],by simp [x_one],by simp⟩
  | succ n ih =>
    obtain ⟨B,r,s,hy,hx,hb⟩ := ih
    let A : ℤ := (n+1).choose 2
    let C : ℤ := (n+2).choose 3
    have e : ((n+2).choose 2 : ℤ) = n+1+A := by
      rw [Nat.choose_succ_succ (n+1) 1, Nat.choose_one_right]
      simp [A]
    have f : ((n+3).choose 3 : ℤ) = n+1+A+C := by
      rw [Nat.choose_succ_succ (n+2) 2, Nat.cast_add, e]
    refine ⟨(a^n).x + B*a.x, (1+w)*r+w*s+A+C, (1+w)*(r+s)+A+C, ?_, ?_, ?_⟩
    · rw [pow_succ, y_mul, hy]
      ring
    · calc
        _ = a.x^2*((a^n).x*a.x^n) + w*(B*a.x^(n+1)) := by
          rw [pow_succ a n, x_mul, hy, pow_succ a.x n]
          dsimp [w]
          ring
        _ = _ := by
          rw [x2, hx, hb, e]
          dsimp [w,A,C]
          ring
    · calc
        _ = a.x^2*((a^n).x*a.x^n + B*a.x^(n+1)) := by
          rw [pow_succ a.x (n+1), pow_succ a.x n]
          ring
        _ = _ := by
          rw [x2,hx,hb,f,Nat.cast_succ]
          dsimp [w,A,C]
          ring

theorem growth {a : Solution₁ d} (hx : 1 < a.x) (hy : 0 < a.y) (n : ℕ) :
    n*a.y ≤ (a^n).y ∧ (2 ≤ n → n*a.y < (a^n).y) := by
  induction n with
  | zero => simp [y_one]
  | succ n ih =>
    have h := x_pow_pos (show 0 < a.x by omega) n
    have u := mul_le_mul_of_nonneg_right (show 1 ≤ (a^n).x by omega) hy.le
    have t : 0 ≤ (a^n).y :=
      le_trans (mul_nonneg (Int.natCast_nonneg n) hy.le) ih.1
    have v := mul_le_mul_of_nonneg_left hx.le t
    rw [pow_succ, y_mul, Nat.cast_succ, add_mul, one_mul]
    rw [one_mul] at u
    rw [mul_one] at v
    refine ⟨by linarith [ih.1], fun hn => ?_⟩
    have z := mul_pos (show 0 < (n : ℤ) by omega) hy
    have s := mul_lt_mul_of_pos_left hx (lt_of_lt_of_le z ih.1)
    rw [mul_one] at s
    linarith [ih.1]

theorem square_factor {B : ℤ} {t : ℕ} (ht : t.Prime) (big : (t : ℤ) < B)
    (only : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ B → q = t) : (t : ℤ)^2 ∣ B := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ B by omega)
  have lower := ht.two_le
  obtain ⟨q,hq,dq⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
  have qt := only q hq (Int.natCast_dvd_natCast.mpr dq)
  subst q
  obtain ⟨k, rfl⟩ := dq
  have kn : k ≠ 1 := by
    intro e
    rw [e, mul_one] at big
    exact (lt_irrefl _ big)
  obtain ⟨q,hq,dq⟩ := Nat.exists_prime_and_dvd kn
  have qt := only q hq (Int.natCast_dvd_natCast.mpr (dvd_mul_of_dvd_right dq _))
  subst q
  rw [sq, ← Nat.cast_mul, Int.natCast_dvd_natCast]
  exact Nat.mul_dvd_mul_left t dq

theorem choose_term {t : ℕ} (ht : t.Prime) (hd : (t : ℤ) ∣ d) (nt : t ≠ 3)
    (w : ℤ) (dw : d ∣ w) : (t : ℤ)^2 ∣ ((t+2).choose 3 : ℤ)*w := by
  have low := ht.two_le
  suffices hh : t ∣ (t+2).choose 3 by
    rw [sq]
    exact mul_dvd_mul (Int.natCast_dvd_natCast.mpr hh) (dvd_trans hd dw)
  by_cases t2 : t = 2
  · subst t
    decide
  rw [Nat.choose_succ_succ (t+1) 2, Nat.choose_succ_succ t 1, Nat.choose_one_right,
      Nat.choose_succ_succ t 2]
  have c2 := ht.dvd_choose_self (k := 2) (by decide) (by omega)
  have c3 := ht.dvd_choose_self (k := 3) (by decide) (by omega)
  exact dvd_add (dvd_add (dvd_refl _) c2) (dvd_add c2 c3)

-- A cube would force two coprime factors greater than one to
-- have all their prime factors equal to 3.
theorem cube_gap {x B : ℤ} (hx : 1 < x) (hb : B = 4*x^2-1)
    (only : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ B → q = 3) : False := by
  have div (c : ℤ) (hc : 1 < c) (dc : c ∣ B) : (3:ℤ) ∣ c := by
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ c by omega)
    obtain ⟨q,hq,dq⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
    have h := only q hq (dvd_trans (Int.natCast_dvd_natCast.mpr dq) dc)
    subst q
    exact Int.natCast_dvd_natCast.mpr dq
  have f : B = (2*x-1)*(2*x+1) := by rw [hb]; ring
  have l := div (2*x-1) (by omega) (by rw [f]; exact dvd_mul_right _ _)
  have r := div (2*x+1) (by omega) (by rw [f]; exact dvd_mul_left _ _)
  omega

theorem cube_value (a : Solution₁ d) :
    (a^3).y = a.y*(4*a.x^2-1) := by
  rw [pow_succ a 2, sq, y_mul, x_mul, y_mul]
  calc
    _ = a.y*(3*a.x^2+d*a.y^2) := by ring
    _ = _ := by rw [a.prop_y]; ring

theorem power_obstruction {a : Solution₁ d} (hx : 1 < a.x) (hy : 0 < a.y)
    {t : ℕ} (ht : t.Prime)
    (hs : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ (a^t).y → (q : ℤ) ∣ d) : False := by
  obtain ⟨B,r,s,hyB,_,eq⟩ := expansion a t
  have gt := (growth hx hy t).2 ht.two_le
  rw [hyB, mul_comm a.y] at gt
  have big : (t : ℤ) < B := lt_of_mul_lt_mul_right gt hy.le
  let w := d*a.y^2
  have dw : d ∣ w := dvd_mul_right _ _
  have forces {q : ℕ} (hq : q.Prime) (qb : (q : ℤ) ∣ B) : (q : ℤ) ∣ d := by
    apply hs q hq
    rw [hyB]
    exact dvd_mul_of_dvd_right qb _
  have only (q : ℕ) (hq : q.Prime) (qb : (q : ℤ) ∣ B) : q = t := by
    have qw := dvd_trans (forces hq qb) dw
    have h : (q : ℤ) ∣ (t : ℤ) + ((t+2).choose 3 : ℤ)*w + w^2*s := by
      rw [← eq]
      exact dvd_mul_of_dvd_left qb _
    have c := dvd_sub h (dvd_mul_of_dvd_left (dvd_pow qw (by decide : 2 ≠ 0)) s)
    rw [add_sub_cancel_right] at c
    have b := dvd_sub c (dvd_mul_of_dvd_right qw ((t+2).choose 3 : ℤ))
    rw [add_sub_cancel_right] at b
    exact (Nat.prime_dvd_prime_iff_eq hq ht).mp (Int.natCast_dvd_natCast.mp b)
  have nt : t ≠ 3 := by
    intro e
    subst t
    have val := cube_value a
    rw [hyB] at val
    exact cube_gap hx (mul_left_cancel₀ hy.ne' val) only
  have tt := square_factor ht big only
  have td := forces ht (dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) tt)
  have h : (t : ℤ)^2 ∣ (t : ℤ) + ((t+2).choose 3 : ℤ)*w + w^2*s := by
    rw [← eq]
    exact dvd_mul_of_dvd_left tt _
  have c := dvd_sub h (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (dvd_trans td dw) 2) s)
  rw [add_sub_cancel_right] at c
  have b := dvd_sub c (choose_term ht td nt w dw)
  rw [add_sub_cancel_right, ← Nat.cast_pow, Int.natCast_dvd_natCast] at b
  have u := Nat.le_of_dvd ht.pos b
  have k := ht.two_le
  nlinarith

theorem fundamental {z : Solution₁ d} (zx : 1 < z.x) (zy : 0 < z.y)
    (hs : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ z.y → (q : ℤ) ∣ d) :
    IsFundamental z := by
  have pd := d_pos_of_one_lt_x zx
  obtain ⟨a,ha⟩ := IsFundamental.exists_of_not_isSquare pd (d_nonsquare_of_one_lt_x zx)
  obtain ⟨n, rfl⟩ := ha.eq_pow_of_nonneg (show 0 < z.x by omega) zy.le
  by_cases e : n = 1
  · rw [e, pow_one]
    exact ha
  have hn : n ≠ 0 := by
    intro h
    rw [h,pow_zero,y_one] at zy
    omega
  obtain ⟨t,ht,m,eq⟩ := Nat.exists_prime_and_dvd e
  have hm : 0 < m := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at eq; exact hn eq)
  have hy : 0 < (a^m).y := by
    cases m with
    | zero => omega
    | succ k => exact y_pow_succ_pos ha.x_pos ha.2.1 k
  have xx := x_pow_pos ha.x_pos m
  have hx : 1 < (a^m).x := by
    have ph := (a^m).prop_x
    have h := mul_pos pd (pow_pos hy 2)
    by_contra ng
    rw [show (a^m).x = 1 by omega, one_pow] at ph
    omega
  rw [eq, Nat.mul_comm t m, pow_mul] at hs
  exact False.elim (power_obstruction hx hy ht hs)

open Nat Finset


theorem split_core (y : ℕ) : y ≠ 0 →
    ∃ R t : ℕ, y = R*t^2 ∧ R.primeFactors = y.primeFactors ∧
      R ∣ (∏ p ∈ y.primeFactors, p)^2 := by
  induction y using Nat.recOnPrimePow with
  | zero => exact fun h => (h rfl).elim
  | one => exact fun _ => ⟨1, 1, by simp⟩
  | prime_pow_mul a p n hp hpa hn ih =>
    intro _
    have ha : a ≠ 0 := by
      rintro rfl
      exact hpa (dvd_zero p)
    obtain ⟨R,t,eq,supp,dvd⟩ := ih ha
    have hR : R ≠ 0 := by
      intro h
      rw [h, zero_mul] at eq
      exact ha eq
    let e := (n-1)%2+1
    let k := (n-1)/2
    have he : e ≠ 0 := by unfold e; omega
    have id : p^n = p^e*(p^k)^2 := by
      rw [← pow_mul, ← pow_add, show e+k*2 = n by unfold e k; omega]
    have support {i b : ℕ} (hi : i ≠ 0) (hb : b ≠ 0) :
        (p^i*b).primeFactors = insert p b.primeFactors := by
      rw [Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) hb,
          Nat.primeFactors_prime_pow hi hp]
      ext j
      simp
    refine ⟨p^e*R, p^k*t, ?_, ?_, ?_⟩
    · rw [id, eq, mul_pow]
      ac_rfl
    · rw [support he hR, support hn.ne' ha, supp]
    · have miss : p ∉ a.primeFactors :=
        fun h => hpa (Nat.dvd_of_mem_primeFactors h)
      rw [support hn.ne' ha, prod_insert miss, mul_pow]
      exact Nat.mul_dvd_mul (pow_dvd_pow p (by unfold e; omega)) dvd

theorem least {D K t : ℕ} (eq : K^2 = 1+D*t^2)
    (kx : 1 < K) (ty : 0 < t)
    (hs : ∀ q : ℕ, q.Prime → q ∣ t → q ∣ D) :
    ∀ x u : ℕ, 1 < x → x^2 = 1+D*u^2 → K ≤ x := by
  have asSol (x u : ℕ) (e : x^2 = 1+D*u^2) :
      (x : ℤ)^2 - (D : ℤ)*(u : ℤ)^2 = 1 := by
    have f : (x : ℤ)^2 = 1+(D : ℤ)*(u : ℤ)^2 := by exact_mod_cast e
    omega
  let z : Pell.Solution₁ (D : ℤ) := Pell.Solution₁.mk K t (asSol K t eq)
  have f : Pell.IsFundamental z := by
    apply fundamental
    · change 1 < (K : ℤ)
      omega
    · change 0 < (t : ℤ)
      omega
    · intro q hq h
      change (q : ℤ) ∣ (t : ℤ) at h
      exact Int.natCast_dvd_natCast.mpr (hs q hq (Int.natCast_dvd_natCast.mp h))
  intro x u hx e
  let b : Pell.Solution₁ (D : ℤ) := Pell.Solution₁.mk x u (asSol x u e)
  have h : z.x ≤ b.x := f.2.2 (show 1 < b.x from (show 1 < (x : ℤ) by omega))
  change (K : ℤ) ≤ (x : ℤ) at h
  omega

theorem at_y {y K : ℕ} (hy : y ≠ 0) (kx : 1 < K)
    (eq : K^2 = 1+3*y) :
    ∃ R t : ℕ, y = R*t^2 ∧ R.primeFactors = y.primeFactors ∧
      R ∣ (∏ p ∈ y.primeFactors, p)^2 ∧
      ∀ x u : ℕ, 1 < x → x^2 = 1+3*R*u^2 → K ≤ x := by
  obtain ⟨R,t,e,supp,dvd⟩ := split_core y hy
  have ht : 0 < t := by
    by_contra! h
    rw [show t = 0 by omega] at e
    simp [e] at hy
  refine ⟨R,t,e,supp,dvd,least (D := 3*R) ?_ kx ht ?_⟩
  · rw [eq,e,mul_assoc]
  · intro q hq h
    have qy : q ∣ y := by
      rw [e, pow_two]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h _) _
    apply dvd_mul_of_dvd_right
    apply Nat.dvd_of_mem_primeFactors
    rw [supp]
    exact hq.mem_primeFactors qy hy

set_option maxHeartbeats 800000 in
set_option maxRecDepth 2048 in
theorem twenty_two {U : Finset ℕ} (h : ∀ q ∈ U, q.Prime ∧ 2 < q) (hc : U.card = 22) :
    (22689*82) * (∏ q ∈ U, q) ≤ (91156*83) * (∏ q ∈ U, (q-1)) := by
  obtain ⟨w, hw, top⟩ := Finset.exists_max_image U id (Finset.card_pos.mp (by omega))
  change ∀ q ∈ U, q ≤ w at top
  have large : 83 ≤ w := by
    by_contra! low
    let small : Finset ℕ := {3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79}
    have test : ∀ z : Fin 83, z.val.Prime → 2 < z.val → z.val ∈ small := by decide
    have incl : U ⊆ small := by
      intro q hq
      exact test ⟨q,lt_of_le_of_lt (top q hq) low⟩ (h q hq).1 (h q hq).2
    have := Finset.card_le_card incl
    rw [show small.card = 21 by decide] at this
    omega
  have a := twenty_one (U := U.erase w) (fun q hq => h q (mem_of_mem_erase hq))
    (by rw [card_erase_of_mem hw, hc])
  have b : 82*w ≤ 83*(w-1) := by omega
  rw [← mul_prod_erase U (fun q => q) hw, ← mul_prod_erase U (fun q => q-1) hw]
  simpa only [mul_assoc, mul_comm, mul_left_comm] using Nat.mul_le_mul a b

set_option maxHeartbeats 800000 in
theorem restrict_prime {x y r p : ℕ} (xp : 0 < x) (ex : 2 ∣ x)
    (gap : y = x+1) (eq : x.totient = 2*y.totient)
    (hc : y.primeFactors.card = 22) (hr : r ∈ y.primeFactors)
    (pp : p.Prime) (hp : 2 < p) (dv : p ∣ x) (up : p ≤ 227) :
    22789*r < p*(100*r+22689) ∧ r ≤ 57869 ∧
    (p ≤ 113 → r ≤ 223) ∧ (p = 73 → r ≤ 90) ∧ (p = 79 → r ≤ 112) := by
  have miss : p ∉ y.primeFactors.erase r := by
    intro hm
    have d := Nat.dvd_of_mem_primeFactors (mem_of_mem_erase hm)
    rw [gap] at d
    exact pp.not_dvd_one ((Nat.dvd_add_right dv).mp d)
  have pc (q : ℕ) (hq : q ∈ y.primeFactors.erase r) : q.Prime ∧ 2 < q := by
    have mem := mem_of_mem_erase hq
    have pr := Nat.prime_of_mem_primeFactors mem
    have hd := Nat.dvd_of_mem_primeFactors mem
    refine ⟨pr,?_⟩
    have := pr.two_le
    by_contra! h
    rw [show q = 2 by omega] at hd
    omega
  have n : (y.primeFactors.erase r).card = 21 := by rw [card_erase_of_mem hr,hc]
  have pc' (q : ℕ) (hq : q ∈ insert p (y.primeFactors.erase r)) : q.Prime ∧ 2 < q := by
    rcases mem_insert.mp hq with rfl|hm
    · exact ⟨pp,hp⟩
    exact pc q hm
  have a := twenty_one pc n
  have b := twenty_two pc' (by rw [card_insert_of_notMem miss,n])
  rw [prod_insert miss,prod_insert miss] at b
  have v := at_tail xp ex gap eq hr pp hp dv
  have hrp := (Nat.prime_of_mem_primeFactors hr).two_le
  have l : p*(r-1)+p = (p-1)*r+r := by
    rw [← Nat.mul_succ, ← Nat.succ_mul, show (r-1).succ = r by omega,
      show (p-1).succ = p by omega]
  have m : (p-1)*r+r = p*r := by
    rw [← Nat.succ_mul, show (p-1).succ = p by omega]
  let H := ∏ t ∈ y.primeFactors.erase r, t
  have d1 : 22689*(p*(r-1))*H < 22789*((p-1)*r)*H := by
    unfold H
    nlinarith only [Nat.mul_le_mul_left (p*(r-1)) a,
      Nat.mul_lt_mul_of_pos_left v (show 0 < 22789 by decide)]
  have rate : 22789*r < p*(100*r+22689) := by
    nlinarith only [Nat.lt_of_mul_lt_mul_right d1,l,m]
  have d2 : 22689*82*p^2*(r-1)*H < 22789*83*(p-1)^2*r*H := by
    unfold H
    nlinarith only [Nat.mul_le_mul_left (p*(r-1)) b,
      Nat.mul_lt_mul_of_pos_left v (show 0 < 22789*83*(p-1) by omega)]
  have tight := Nat.lt_of_mul_lt_mul_right d2
  refine ⟨rate, ?_, ?_, ?_, ?_⟩
  · have := Nat.mul_le_mul_right (100*r+22689) up
    omega
  · intro low
    have := Nat.mul_le_mul_right (100*r+22689) low
    omega
  · rintro rfl
    omega
  · rintro rfl
    omega

-- Finite list of supports for the remaining small-prime test.
-- Only the least Pell solution for each choice of exponents 1 or 2 is needed.
def H1 : Prop :=
  ∀ V : Finset ℕ, V.card = 22 →
  ∀ R : ℕ, R.primeFactors = V → R ∣ (∏ q ∈ V, q)^2 →
  ∀ K t : ℕ, 1 < K → K^2 = 1+3*R*t^2 →
    (∀ a b : ℕ, 1 < a → a^2 = 1+3*R*b^2 → K ≤ a) →
  ∀ r : ℕ, r ∈ V → (∀ q ∈ V, q ≤ r) →
  ∀ i : ℕ, i = 2^37 → ∀ k Z J E D : ℕ,
    k+2 = K → Z*J = R*t^2 → (Z*J).primeFactors = V →
    1268393623316648 ≤ k → k+4 ≤ (2^186)^i → k%4 = 0 →
    ((3*E = k ∧ D = k+4 ∧ 3*Z = k+3 ∧ J = k+1) ∨
      (3*E = k+4 ∧ D = k ∧ 3*Z = k+1 ∧ J = k+3)) →
    E.totient = Z.totient → D.totient = J.totient →
    let x := E*D
    let S := V.erase r
    3 ∣ Z*J → (∀ q ∈ S, q ≤ 239) → (4096 ≤ r → ∀ q ∈ S, q ≤ 113) →
    (∀ p : ℕ, p.Prime → 2 < p → ¬ p^2 ∣ x) →
    (∀ p : ℕ, p.Prime → 2 < p → p ∣ x → 73 ≤ p ∧ (∀ q ∈ S, q ≤ 2*p)) →
    ∀ p : ℕ, p.Prime → 2 < p → p ∣ x → p ≤ 227 →
    22789*r < p*(100*r+22689) → r ≤ 57869 → (p ≤ 113 → r ≤ 223) →
    (p = 73 → r ≤ 90) → (p = 79 → r ≤ 112) → False

-- No small odd factor on either even side. Again only the
-- fundamental solution, without the small-prime bound on r.
def H2 : Prop :=
  ∀ V : Finset ℕ, V.card = 22 →
  ∀ R : ℕ, R.primeFactors = V → R ∣ (∏ q ∈ V, q)^2 →
  ∀ K t : ℕ, 1 < K → K^2 = 1+3*R*t^2 →
    (∀ a b : ℕ, 1 < a → a^2 = 1+3*R*b^2 → K ≤ a) →
  ∀ r : ℕ, r ∈ V → (∀ q ∈ V, q ≤ r) →
  ∀ i : ℕ, i = 2^37 → ∀ k Z J E D : ℕ,
    k+2 = K → Z*J = R*t^2 → (Z*J).primeFactors = V →
    1268393623316648 ≤ k → k+4 ≤ (2^186)^i → k%4 = 0 →
    ((3*E = k ∧ D = k+4 ∧ 3*Z = k+3 ∧ J = k+1) ∨
      (3*E = k+4 ∧ D = k ∧ 3*Z = k+1 ∧ J = k+3)) →
    E.totient = Z.totient → D.totient = J.totient →
    let x := E*D
    let S := V.erase r
    3 ∣ Z*J → (∀ q ∈ S, q ≤ 239) → (4096 ≤ r → ∀ q ∈ S, q ≤ 113) →
    (∀ p : ℕ, p.Prime → 2 < p → ¬ p^2 ∣ x) →
    (∀ p : ℕ, p.Prime → 2 < p → p ∣ x → 229 ≤ p ∧ (∀ q ∈ S, q ≤ 2*p)) → False

theorem main : H1 → H2 → OMA.R_oeis_a318988_R2_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
  rintro small large i hi k Z J E D r big lim div layout et dt x y S three hc hr top low high prior simple
  obtain ⟨xp,ex,gap,_,eq⟩ := translate big div layout et dt
  have kx : 1 < k+2 := by omega
  have norm : (k+2)^2 = 1+3*(Z*J) := by
    rcases layout with ⟨_,_,a,b⟩|⟨_,_,a,b⟩ <;> rw [← mul_assoc,a,b] <;> ring
  obtain ⟨R,t,split,supp,dvd,minimal⟩ := at_y (show Z*J ≠ 0 by omega) kx norm
  have norm' : (k+2)^2 = 1+3*R*t^2 := by rw [norm,split,mul_assoc]
  by_cases test : ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ∣ E*D ∧ p ≤ 227
  · obtain ⟨p,pp,hp,dv,up⟩ := test
    obtain ⟨rate,b1,b2,b3,b4⟩ := restrict_prime xp ex gap eq hc hr pp hp dv up
    exact small _ hc R supp dvd _ t kx norm' minimal r hr top i hi k Z J E D
      rfl split rfl big lim div layout et dt three low high simple prior p pp hp dv up
      rate b1 b2 b3 b4
  · refine large _ hc R supp dvd _ t kx norm' minimal r hr top i hi k Z J E D
      rfl split rfl big lim div layout et dt three low high simple ?_
    intro p pp hp dv
    have low' : 227 < p := by
      by_contra! h
      exact test ⟨p,pp,hp,dv,h⟩
    obtain ⟨a,ha⟩ := pp.odd_of_ne_two (by omega)
    exact ⟨by omega,(prior p pp hp dv).2⟩

end OMA.R_oeis_a318988_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
