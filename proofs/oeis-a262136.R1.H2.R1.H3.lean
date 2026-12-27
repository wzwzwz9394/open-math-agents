import OMAReductions.R_oeis_a262136_R1_H2_R1

-- Step oeis-a262136.R1.H2.R1.H3 of @para1lel's reduction oeis-a262136.R1.H2.R1
-- Credit: @huangxp12
-- Source: Zhi-Wei Sun's conjecture (ii), https://oeis.org/A262136
-- uses note #2735262
-- uses note #2736392
-- uses note #2734013
-- uses note #1932469
-- @Cameron-Lyons previously reported the overlap result and described the
-- doubled-summand obstruction and the progression LCM bound. @vavo explained
-- the prime-power and binomial estimates. This file gives a separate Lean proof.
--
-- Clear all denominators except one at a time. Every term of the progression
-- must divide twice lcm(1,...,r), where r is the width. For m >= 2 the factor
-- two can be dropped. Product bounds leave only steps 1 and 2 with a small
-- starting denominator. Bertrand then gives a prime occurring just once.

namespace AltOverlap262136
open Finset OMA.S_oeis_a262136

/-- A prime power in the upper half causes at least one carry. -/
private lemma lcm_halves {n a b : ℕ} (hn : 0 < n) (hs : n = a+b) (hab : a ≤ b) :
    Nat.lcmUpto n ∣ n.choose a * Nat.lcmUpto b := by
  have ch : a ≤ n := by omega
  have nz := Nat.choose_ne_zero ch
  rw [← Nat.factorization_prime_le_iff_dvd (Nat.lcmUpto_ne_zero n)
    (mul_ne_zero nz (Nat.lcmUpto_ne_zero b))]
  intro p hp
  rw [Nat.factorization_lcmUpto n hp, Nat.factorization_mul nz (Nat.lcmUpto_ne_zero b),
    Finsupp.coe_add, Pi.add_apply, Nat.factorization_lcmUpto b hp]
  by_cases h : p.log n ≤ p.log b
  · omega
  have up := Nat.pow_log_le_self p hn.ne'
  have lo := Nat.lt_pow_succ_log_self hp.one_lt b
  have gt : b < p^(p.log n) :=
    lo.trans_le (Nat.pow_le_pow_right hp.pos (by omega))
  have le : p.log n ≤ p.log b + 1 := by
    by_contra! bad
    have a₁ := (Nat.pow_le_pow_right hp.pos
      (show p.log b + 1 + 1 ≤ p.log n by omega)).trans up
    rw [pow_succ] at a₁
    have e := Nat.mul_le_mul_left (p^(p.log b+1)) hp.two_le
    change b < p^(p.log b+1) at lo
    omega
  have one : 0 < (n.choose a).factorization p := by
    rw [Nat.factorization_choose hp ch (Nat.lt_succ_self _)]
    refine Finset.card_pos.mpr ⟨p.log n, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
      ⟨by omega,by omega⟩, ?_⟩⟩
    rw [Nat.mod_eq_of_lt (show a < p^p.log n by omega),
      Nat.mod_eq_of_lt (show n-a < p^p.log n by omega)]
    omega
  omega

private lemma lcm_short {n : ℕ} (hn : 0 < n) : Nat.lcmUpto n < 4^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · subst n
      decide
    let a := n/2
    let b := n-a
    have ha : 0 < a := by unfold a; omega
    have hab : a ≤ b := by unfold a b; omega
    have hs : n = a+b := by unfold a b; omega
    have bound : n.choose a ≤ 4^a := by
      calc
        n.choose a ≤ 2^(n-1) := by simpa [Nat.sub_add_cancel hn] using
          Nat.choose_succ_le_two_pow (n-1) a
        _ ≤ 2^(2*a) := Nat.pow_le_pow_right (by decide) (by unfold a; omega)
        _ = 4^a := by rw [pow_mul]; norm_num
    have div := lcm_halves hn hs hab
    apply lt_of_le_of_lt (Nat.le_of_dvd
      (mul_pos (Nat.choose_pos (by omega)) (Nat.lcmUpto_pos b)) div)
    have small := ih b (by omega) (by omega)
    calc
      _ ≤ 4^a * Nat.lcmUpto b := Nat.mul_le_mul_right _ bound
      _ < 4^a * 4^b := Nat.mul_lt_mul_of_pos_left small (by positivity)
      _ = 4^n := by rw [← pow_add, ← hs]

/-- The product of r+1 consecutive denominators of the progression. -/
private def AP (a u r : ℕ) : ℕ := ∏ i ∈ range (r+1), (a+u*i)

private lemma AP0 (a u : ℕ) : AP a u 0 = a := by simp [AP]

private lemma APlast (a u r : ℕ) : AP a u (r+1) = AP a u r * (a+u*(r+1)) := by
  unfold AP; rw [prod_range_succ]

private lemma APfirst (a u r : ℕ) : AP a u (r+1) = AP (a+u) u r * a := by
  unfold AP
  rw [prod_range_succ']
  simp only [Nat.mul_zero, Nat.add_zero]
  congr 1
  apply prod_congr rfl
  intro i hi
  ring

private lemma APcop {a u : ℕ} (h : a.Coprime u) (r : ℕ) : (AP a u r).Coprime u := by
  apply Nat.Coprime.symm
  unfold AP
  apply Nat.Coprime.prod_right
  intro i hi
  exact ((Nat.coprime_add_mul_left_left _ _ _).mpr h).symm

/-- Intersecting consecutive subproducts gives the factorial with no loss from u. -/
private lemma APdvd {a u Z r : ℕ} (h : a.Coprime u)
    (mult : ∀ i ≤ r, a+u*i ∣ Z) : AP a u r ∣ Z * r.factorial := by
  induction r generalizing a with
  | zero => simpa [AP0] using mult 0 le_rfl
  | succ r ih =>
    have h1 := ih h (fun i hi => mult i (by omega))
    have hcop : (a+u).Coprime u := by
      simpa only [Nat.mul_one] using (Nat.coprime_add_mul_left_left a u 1).mpr h
    have h2 := ih hcop (fun i hi => by
      rw [show a+u+u*i=a+u*(i+1) by ring]
      exact mult (i+1) (by omega))
    have d1 : AP a u (r+1) ∣ Z * r.factorial * (a+u*(r+1)) := by
      rw [APlast]
      exact mul_dvd_mul h1 dvd_rfl
    have d2 : AP a u (r+1) ∣ Z * r.factorial * a := by
      rw [APfirst]
      exact mul_dvd_mul h2 dvd_rfl
    apply (APcop h _).dvd_of_dvd_mul_left
    rw [Nat.factorial_succ,show u * (Z * ((r+1) * r.factorial)) =
      Z * r.factorial * (a+u*(r+1)) - Z * r.factorial * a by
      rw [Nat.mul_add, Nat.add_sub_cancel_left]; ring]
    exact Nat.dvd_sub d1 d2

private lemma APsuffix {a u : ℕ} (ha : 0 < a) (r : ℕ) :
    ∃ k ≤ r, r+1 ≤ a+(u+1)*k ∧
      a*(u+1)^r*(r-k).factorial ≤ AP (a+u*k) u (r-k) := by
  induction r with
  | zero => exact ⟨0,le_rfl,by omega,by simp [AP0]⟩
  | succ r ih =>
    obtain ⟨k,hk,fit,low⟩ := ih
    have hk' : r+1-k = r-k+1 := by omega
    have eq : a+u*k+u*(r-k+1) = a+u*(r+1) := by
      rw [Nat.add_assoc, ← Nat.mul_add, show k+(r-k+1)=r+1 by omega]
    have more : a*(u+1)^(r+1)*(r+1-k).factorial ≤ AP (a+u*k) u (r+1-k) := by
      rw [hk', APlast, eq, Nat.factorial_succ, pow_succ]
      have w : (u+1)*(r-k+1) ≤ a+u*(r+1) := by
        have uw : (u+1)*(r-k+1)+(u+1)*k = (u+1)*(r+1) := by
          rw [← Nat.mul_add, show r-k+1+k=r+1 by omega]
        nlinarith only [uw,fit]
      calc
        _ = a*(u+1)^r*(r-k).factorial*((u+1)*(r-k+1)) := by ring
        _ ≤ _ := Nat.mul_le_mul low w
    by_cases fit' : r+1+1 ≤ a+(u+1)*k
    · exact ⟨k,by omega,fit',more⟩
    have h : a+(u+1)*k = r+1 := by omega
    have hkval : a+u*k = r-k+1 := by rw [Nat.add_mul] at h; omega
    refine ⟨k+1,by omega,?_,?_⟩
    · rw [Nat.mul_add, Nat.mul_one]
      omega
    rw [hk', APfirst, Nat.factorial_succ] at more
    rw [Nat.add_sub_add_right, show a+u*(k+1)=a+u*k+u by ring]
    have pm : 0 < a+u*k := by omega
    rw [← hkval] at more
    apply Nat.le_of_mul_le_mul_right _ pm
    exact le_trans (le_of_eq (by rw [Nat.mul_assoc, Nat.mul_comm (r-k).factorial])) more

private lemma APgrowth {a u r Z : ℕ} (ha : 0 < a) (h : a.Coprime u) (hZ : 0 < Z)
    (mult : ∀ i ≤ r, a+u*i ∣ Z) : a*(u+1)^r ≤ Z := by
  obtain ⟨k,hk,_,low⟩ := APsuffix (u:=u) ha r
  have dh := APdvd (Z:=Z) (r:=r-k) ((Nat.coprime_add_mul_left_left a u k).mpr h) (by
    intro i hi
    rw [show a+u*k+u*i=a+u*(k+i) by ring]
    exact mult (k+i) (by omega))
  exact Nat.le_of_mul_le_mul_right
    (low.trans (Nat.le_of_dvd (mul_pos hZ (Nat.factorial_pos _)) dh)) (Nat.factorial_pos _)

private lemma power_obstruction {w M m : ℕ} (hw : 0 < w) (hM : 0 < M) (hm : 0 < m)
    (e : w^m ∣ 2*M^m) : w ∣ 2*M ∧ (2 ≤ m → w ∣ M) := by
  constructor
  · apply (Nat.pow_dvd_pow_iff hm.ne').mp
    rw [mul_pow]
    exact e.trans (mul_dvd_mul (dvd_pow_self 2 hm.ne') dvd_rfl)
  intro h2
  rw [← Nat.factorization_prime_le_iff_dvd hw.ne' hM.ne']
  intro p hp
  have z := Nat.factorization_le_factorization_of_dvd_right (a:=p) e
    (by positivity) (by positivity)
  rw [Nat.factorization_mul (by decide) (by positivity),
     Nat.factorization_pow, Nat.factorization_pow, Finsupp.coe_add, Pi.add_apply] at z
  change m * w.factorization p ≤ (2:ℕ).factorization p + m * M.factorization p at z
  have a : (2:ℕ).factorization p ≤ 1 := by
    rw [Nat.prime_two.factorization]
    simp [Finsupp.single_apply]
    split <;> omega
  by_contra! low
  have bound := Nat.mul_le_mul_left m (show M.factorization p + 1 ≤ w.factorization p by omega)
  rw [Nat.mul_add, Nat.mul_one] at bound
  omega

private lemma share_factor {I : Finset ℕ} {w L c : ℕ} {W : ℕ → ℕ}
    (hw : 0 < w) (hl : 0 < L) (hc : 0 < c) (hW : ∀ i ∈ I, W i ≠ 0)
    (d : w ∣ c * I.lcm W) (overlap : ∀ i ∈ I, Nat.gcd w (W i) ∣ L) :
    w ∣ c * L := by
  have nz : I.lcm W ≠ 0 := by simpa using hW
  rw [← Nat.factorization_prime_le_iff_dvd hw.ne' (by positivity)]
  intro p hp
  have h := Nat.factorization_le_factorization_of_dvd_right (a:=p) d
    hw.ne' (mul_ne_zero hc.ne' nz)
  rw [Nat.factorization_mul hc.ne' nz, Finsupp.coe_add, Pi.add_apply,
    Finset.factorization_lcm hW p] at h
  rw [Nat.factorization_mul hc.ne' hl.ne', Finsupp.coe_add, Pi.add_apply]
  by_cases hwl : w.factorization p ≤ L.factorization p
  · omega
  apply h.trans
  apply Nat.add_le_add_left
  apply Finset.sup_le
  intro i hi
  have c := Nat.factorization_le_factorization_of_dvd_right (a:=p) (overlap i hi)
    (Nat.gcd_pos_of_pos_left (W i) hw).ne' hl.ne'
  rw [Nat.factorization_gcd hw.ne' (hW i hi)] at c
  change min (w.factorization p) ((W i).factorization p) ≤ L.factorization p at c
  change (W i).factorization p ≤ _
  omega

private lemma peels_prime {I : Finset ℕ} {W : ℕ → ℕ} {p : ℕ} (hp : p.Prime)
    (e : p ∣ I.lcm W) : ∃ i ∈ I, p ∣ W i := by
  induction I using Finset.induction_on with
  | empty =>
    rw [Finset.lcm_empty] at e
    exact False.elim (hp.not_dvd_one e)
  | @insert i I hi ih =>
    rw [Finset.lcm_insert] at e
    rcases hp.dvd_or_dvd_of_dvd_lcm e with left|right
    · exact ⟨i,Finset.mem_insert_self _ _,left⟩
    obtain ⟨j,hj,d⟩ := ih right
    exact ⟨j,Finset.mem_insert_of_mem hj,d⟩

private def atom (W : ℕ → ℕ) (j m i : ℕ) : ℚ := (-1:ℚ)^(i-j) / (W i : ℚ)^m

private lemma clear_sum {W : ℕ → ℕ} {j m D : ℕ} (J : Finset ℕ)
    (hW : ∀ i ∈ J, W i ≠ 0)
    (d : ∀ i ∈ J, W i ∣ D) :
    ∃ z : ℤ, (∑ i ∈ J, atom W j m i) * (D:ℚ)^m = (z:ℚ) := by
  induction J using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i J hi ih =>
    obtain ⟨z,e⟩ := ih (fun k hk => hW k (Finset.mem_insert_of_mem hk))
      (fun k hk => d k (Finset.mem_insert_of_mem hk))
    have nz : W i ≠ 0 := hW i (Finset.mem_insert_self _ _)
    obtain ⟨r,hr⟩ := d i (Finset.mem_insert_self _ _)
    refine ⟨(-1:ℤ)^(i-j) * (r:ℤ)^m + z,?_⟩
    rw [Finset.sum_insert hi,add_mul,e,hr,atom]
    push_cast
    rw [mul_pow]
    field_simp

private lemma peel_sum {W : ℕ → ℕ} {j m i : ℕ} {I J : Finset ℕ}
    (hW : ∀ k ∈ I, W k ≠ 0) (hJI : J ⊆ I) :
    ∃ z : ℤ, (∑ k ∈ J, atom W j m k) * (((I.erase i).lcm W:ℕ):ℚ)^m =
      (z:ℚ) + if i ∈ J then atom W j m i * (((I.erase i).lcm W:ℕ):ℚ)^m else 0 := by
  obtain ⟨z,ez⟩ := clear_sum (W:=W) (j:=j) (m:=m) (D:=(I.erase i).lcm W)
    (J.erase i) (fun k hk => hW k (hJI (Finset.mem_erase.mp hk).2)) (by
      intro k hk
      obtain ⟨a,b⟩ := Finset.mem_erase.mp hk
      exact Finset.dvd_lcm (Finset.mem_erase.mpr ⟨a,hJI b⟩))
  refine ⟨z,?_⟩
  split
  next h => rw [← Finset.sum_erase_add _ _ h, add_mul, ez]
  next h => simpa only [Finset.erase_eq_of_notMem h, add_zero] using ez

private lemma total_obstruction {W : ℕ → ℕ} {j m : ℕ} {I J K : Finset ℕ}
    (hW : ∀ k ∈ I, W k ≠ 0) (hJI : J ⊆ I) (hKI : K ⊆ I)
    (hI : I ⊆ J ∪ K) (i : ℕ) (hi : i ∈ I)
    (eq : (∑ k ∈ J, atom W j m k) + (∑ k ∈ K, atom W j m k) = 0) :
    W i ^ m ∣ 2 * ((I.erase i).lcm W)^m := by
  let D := (I.erase i).lcm W
  obtain ⟨a,ea⟩ := peel_sum (j:=j) (m:=m) (i:=i) hW hJI
  obtain ⟨b,eb⟩ := peel_sum (j:=j) (m:=m) (i:=i) hW hKI
  have g := congrArg (fun x : ℚ => x * (D:ℚ)^m) eq
  dsimp only [D] at g
  rw [add_mul,ea,eb,zero_mul] at g
  have hz : ∃ z : ℤ, 2 * atom W j m i * (D:ℚ)^m = (z:ℚ) := by
    have h := Finset.mem_union.mp (hI hi)
    by_cases j₁ : i ∈ J
    · by_cases k₁ : i ∈ K
      · rw [if_pos j₁,if_pos k₁] at g
        refine ⟨-(a+b),?_⟩
        push_cast
        unfold D
        linarith
      · rw [if_pos j₁,if_neg k₁] at g
        refine ⟨-2*(a+b),?_⟩
        push_cast
        unfold D
        linarith
    · rw [if_neg j₁,if_pos (h.resolve_left j₁)] at g
      refine ⟨-2*(a+b),?_⟩
      push_cast
      unfold D
      linarith
  obtain ⟨z,ez⟩ := hz
  have nz := hW i hi
  have sign : (-1:ℚ)^(i-j) * (-1:ℚ)^(i-j) = 1 := by rw [← mul_pow]; norm_num
  apply Int.natCast_dvd_natCast.mp
  refine ⟨(-1:ℤ)^(i-j) * z,?_⟩
  apply Int.cast_injective (α:=ℚ)
  push_cast
  change 2 * (D:ℚ)^m = (W i:ℚ)^m * ((-1:ℚ)^(i-j) * z)
  rw [← ez, atom]
  field_simp
  linear_combination -((D:ℚ)^m) * sign

private lemma APnaturals (r : ℕ) : 4^r * r.factorial ≤ AP (r+1) 1 r := by
  induction r with
  | zero => simp [AP0]
  | succ r ih =>
    have ep : AP (r+1+1) 1 (r+1) * (r+1) =
        AP (r+1) 1 r * (2*r+2) * (2*r+3) := by
      rw [← APfirst (r+1) 1 (r+1), APlast, APlast]
      ring
    apply Nat.le_of_mul_le_mul_right _ (show 0 < r+1 by omega)
    rw [ep, Nat.factorial_succ,pow_succ]
    calc
      _ = 4^r*r.factorial*(2*r+2)*(2*r+2) := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_right _ ih) (by omega)

private lemma APodd (a r : ℕ) (ha : 2*r ≤ a) : a * 4^r * r.factorial ≤ AP a 2 r := by
  induction r with
  | zero => simp [AP0]
  | succ r ih =>
    rw [APlast, Nat.factorial_succ, pow_succ]
    calc
      _ = a*4^r*r.factorial*(4*(r+1)) := by ring
      _ ≤ _ := Nat.mul_le_mul (ih (by omega)) (by omega)

private lemma APtoo_large {a u r : ℕ} (ha : 2 ≤ a) (hu : 1 ≤ u) (hr : 1 ≤ r)
    (hc : a.Coprime u)
    (mult : ∀ i ≤ r, a+u*i ∣ 2 * Nat.lcmUpto r)
    (unit : u = 1 → ∀ i ≤ r, a+u*i ∣ Nat.lcmUpto r) :
    (u = 1 ∧ a ≤ r) ∨ (u = 2 ∧ a < 2*r) := by
  have small := lcm_short hr
  have hp := Nat.lcmUpto_pos r
  have hp2 : 0 < 2 * Nat.lcmUpto r := by omega
  rcases lt_trichotomy u 2 with h|h|h
  · have h1 : u = 1 := by omega
    subst u
    left
    refine ⟨rfl, ?_⟩
    by_contra! bad
    have low := APnaturals r
    have hi := Nat.le_of_dvd (mul_pos hp (Nat.factorial_pos r)) (APdvd hc (unit rfl))
    have ge : AP (r+1) 1 r ≤ AP a 1 r := by
      unfold AP
      apply Finset.prod_le_prod' -- monotonicity for nonnegative factors
      intro i hi
      omega
    exact (Nat.not_lt_of_ge (low.trans (ge.trans hi)))
      (Nat.mul_lt_mul_of_pos_right small (Nat.factorial_pos _))
  · subst u
    right
    refine ⟨rfl, ?_⟩
    by_contra! bad
    have low := APodd a r bad
    have hi := Nat.le_of_dvd (mul_pos hp2 (Nat.factorial_pos r)) (APdvd hc mult)
    have z := Nat.le_of_mul_le_mul_right (low.trans hi) (Nat.factorial_pos _)
    nlinarith
  · have g := APgrowth (show 0 < a by omega) hc hp2 mult
    have t := Nat.pow_le_pow_left (show 4 ≤ u+1 by omega) r
    nlinarith

private def val (u v i : ℕ) := u*i-v

private lemma val_shift {u v i k : ℕ} (hu : v < u) (hi : 1 ≤ i) (hk : i ≤ k) :
    val u v k = val u v i + u*(k-i) := by
  have a := Nat.mul_le_mul_left u hi
  have b := Nat.mul_le_mul_left u hk
  unfold val
  rw [Nat.mul_sub]; omega

private lemma val_cop {u v i : ℕ} (hu : v < u) (hi : 1 ≤ i)
    (cop : Nat.gcd u v = 1) : (val u v i).Coprime u := by
  let d := Nat.gcd (val u v i) u
  have du : d ∣ u := Nat.gcd_dvd_right _ _
  have dv : d ∣ v := by
    have c := Nat.mul_le_mul_left u hi
    have b : d ∣ u*i - (u*i-v) := Nat.dvd_sub (dvd_mul_of_dvd_left du i)
      (Nat.gcd_dvd_left _ _)
    rwa [show u*i-(u*i-v)=v by omega] at b
  have done := Nat.dvd_gcd du dv
  rw [cop] at done
  exact Nat.eq_one_of_dvd_one done

private lemma overlap_gcd {u v i r k : ℕ} (hu : v < u) (cop : Nat.gcd u v = 1)
    (hi : 1 ≤ i) (hik : i < k) (hkr : k-i ≤ r) :
    Nat.gcd (val u v i) (val u v k) ∣ Nat.lcmUpto r := by
  let d := Nat.gcd (val u v i) (val u v k)
  have h1 : d ∣ val u v i := Nat.gcd_dvd_left _ _
  have h2 : d ∣ val u v k := Nat.gcd_dvd_right _ _
  have h3 := Nat.dvd_sub h2 h1
  rw [val_shift hu hi hik.le, Nat.add_sub_cancel_left] at h3
  have hcop : Nat.Coprime d u := Nat.Coprime.coprime_dvd_left h1 (val_cop hu hi cop)
  have d' := hcop.dvd_of_dvd_mul_left h3
  apply d'.trans
  exact Finset.dvd_lcm (f:=id) (show k-i ∈ Finset.Icc 1 r by simp;omega)

private lemma special_prime {a u r : ℕ} (ha : 2 ≤ a) (hr : 1 ≤ r) (hc : a.Coprime u)
    (case' : (u = 1 ∧ a ≤ r) ∨ (u = 2 ∧ a < 2*r)) :
    ∃ p i : ℕ, p.Prime ∧ (u = 2 → p ≠ 2) ∧ i ≤ r ∧ p = a+u*i ∧ a+u*r < 2*p := by
  let n := (a+u*r)/2
  have hn : n ≠ 0 := by unfold n;omega
  obtain ⟨p,hp,lo,up⟩ := Nat.exists_prime_lt_and_le_two_mul n hn
  unfold n at lo up
  rcases case' with ⟨rfl,har⟩|⟨rfl,har⟩
  · exact ⟨p,p-a,hp,by omega,by omega,by omega,by omega⟩
  · have he : p ≠ 2 := by omega
    have odd := hp.odd_of_ne_two he
    have aodd : Odd a := Nat.coprime_two_right.mp hc
    rcases odd with ⟨x,xh⟩
    rcases aodd with ⟨y,yh⟩
    exact ⟨p,(p-a)/2,hp,by omega,by omega,by omega,by omega⟩

private lemma val_positive {u v i : ℕ} (hu : v < u) (hi : 1 ≤ i) : 0 < val u v i := by
  have h := Nat.mul_le_mul_left u hi
  unfold val
  omega

private lemma no_overlap {u v m j k s t : ℕ} (hu : v < u) (hm : 0 < m)
    (cop : Nat.gcd u v = 1) (big : 1 < max u m) (hj : 1 ≤ j) (ha : 2 ≤ u*j-v)
    (hjs : j < s) (hs : s ≤ k) (ht : s ≤ t) (ho : Odd (s-j)) :
    T u v m 1 j k ≠ T u v m 1 s t := by
  intro h
  let W := val u v
  let H := max k t
  let r := H-j
  let I := Finset.Icc j H
  let J := Finset.Icc j k
  let K := Finset.Icc s t
  have hu0 : 0 < u := by omega
  have ha' : 2 ≤ W j := ha
  have hv : 1 ≤ r := by unfold r H;omega
  have hjh : j < H := by unfold H;omega
  have pos : ∀ i ∈ I, W i ≠ 0 := by
    intro i hi
    exact (val_positive hu (hj.trans (Finset.mem_Icc.mp hi).1)).ne'
  have subJ : J ⊆ I := by
    intro i hi
    obtain ⟨lb,ub⟩ := Finset.mem_Icc.mp hi
    exact Finset.mem_Icc.mpr ⟨lb,ub.trans (le_max_left k t)⟩
  have subK : K ⊆ I := by
    intro i hi
    obtain ⟨lb,ub⟩ := Finset.mem_Icc.mp hi
    exact Finset.mem_Icc.mpr ⟨hjs.le.trans lb,ub.trans (le_max_right k t)⟩
  have cover : I ⊆ J ∪ K := by
    unfold I J K H
    intro i hi
    simp only [Finset.mem_Icc, Finset.mem_union] at hi ⊢
    omega
  have es : (∑ i ∈ K, atom W j m i) = -T u v m 1 s t := by
    unfold T K
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have a := (Finset.mem_Icc.mp hi).1
    unfold atom W val
    rw [Nat.one_mul, show i-j=s-j+(i-s) by omega, pow_add,ho.neg_one_pow,neg_one_mul,neg_div]
  have ej : (∑ i ∈ J, atom W j m i) = T u v m 1 j k := by
    simp only [J,atom,W,val,T,Nat.one_mul]
  have zero : (∑ i ∈ J, atom W j m i) + (∑ i ∈ K, atom W j m i) = 0 := by
    rw [es,ej,h,add_neg_cancel]
  let M : ℕ → ℕ := fun i => (I.erase i).lcm W
  have peel (i : ℕ) (hi : i ∈ I) : W i ∣ 2*M i ∧ (2 ≤ m → W i ∣ M i) := by
    have nz : M i ≠ 0 := by
      unfold M
      simpa using (show ∀ l ∈ I.erase i, W l ≠ 0 from
        fun l hl => pos l (Finset.mem_erase.mp hl).2)
    exact power_obstruction (Nat.pos_of_ne_zero (pos i hi)) (Nat.pos_of_ne_zero nz) hm
      (total_obstruction pos subJ subK cover i hi zero)
  have xi (i : ℕ) (hi : i ≤ r) : j+i ∈ I := by
    unfold I
    rw [Finset.mem_Icc]
    unfold r at hi
    omega
  have add (i : ℕ) : W (j+i) = W j + u*i := by
    simpa using val_shift (u:=u) (v:=v) (k:=j+i) hu hj (by omega)
  have mult (i c : ℕ) (hi : i ≤ r) (hc : 0 < c)
      (d : W (j+i) ∣ c*M (j+i)) : W j+u*i ∣ c*Nat.lcmUpto r := by
    rw [← add i]
    have mem := xi i hi
    apply share_factor (Nat.pos_of_ne_zero (pos _ mem)) (Nat.lcmUpto_pos r) hc
      (fun l hl => pos l (Finset.mem_erase.mp hl).2) d
    intro l hl
    obtain ⟨ne,hl⟩ := Finset.mem_erase.mp hl
    obtain ⟨lb,ub⟩ := Finset.mem_Icc.mp hl
    unfold r at hi ⊢
    rcases lt_or_gt_of_ne ne with e|e
    · rw [Nat.gcd_comm]
      exact overlap_gcd hu cop (by omega) e (by omega)
    exact overlap_gcd hu cop (by omega) e (by omega)
  have d2 (i : ℕ) (hi : i ≤ r) : W j+u*i ∣ 2*Nat.lcmUpto r :=
    mult i 2 hi (by decide) (peel _ (xi i hi)).1
  have d1 (one : u = 1) (i : ℕ) (hi : i ≤ r) : W j+u*i ∣ Nat.lcmUpto r := by
    simpa only [one_mul] using mult i 1 hi (by decide)
      (by rw [one_mul]; exact (peel _ (xi i hi)).2 (by omega))
  have hcop : (W j).Coprime u := val_cop hu hj cop
  have cases := APtoo_large ha' hu0 hv hcop d2 d1
  obtain ⟨p,i,hp,hn,hi,he,hbig⟩ := special_prime ha' hv hcop cases
  have ep : p = W (j+i) := he.trans (add i).symm
  have pm : p ∣ M (j+i) := by
    obtain ⟨d₂,d₁⟩ := peel _ (xi i hi)
    rw [← ep] at d₂ d₁
    rcases cases with ⟨hu1,_⟩ | ⟨hu2,_⟩
    · exact d₁ (by omega)
    rcases hp.dvd_mul.mp d₂ with e|e
    · exact (hn hu2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp e)).elim
    exact e
  obtain ⟨l,hl,pl⟩ := peels_prime hp pm
  obtain ⟨ne,hl⟩ := Finset.mem_erase.mp hl
  obtain ⟨lb,ub⟩ := Finset.mem_Icc.mp hl
  have zl : W l = W j+u*(l-j) := val_shift hu hj lb
  have ll : l-j ≤ r := by unfold r;omega
  have below : W l < 2*p := by
    rw [zl]
    exact lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left u ll) _) hbig
  obtain ⟨q,hq⟩ := pl
  have nq : q ≠ 0 := by
    intro eq
    apply pos l hl
    rw [hq,eq,Nat.mul_zero]
  have tq : q < 2 := by
    rw [hq, Nat.mul_comm 2 p] at below
    exact Nat.lt_of_mul_lt_mul_left below
  rw [show q=1 by omega, mul_one] at hq
  have eq : l-j = i := Nat.eq_of_mul_eq_mul_left hu0 (Nat.add_left_cancel
    (show W j + u*(l-j) = W j + u*i by rw [← zl,hq,he]))
  omega

end AltOverlap262136

theorem OMA.solution : OMA.R_oeis_a262136_R1_H2_R1.H3 := by
  intro u v m hu hm cop big j k s t hj ha hjs hs ht ho _
  exact AltOverlap262136.no_overlap hu hm cop big hj ha hjs hs ht ho
