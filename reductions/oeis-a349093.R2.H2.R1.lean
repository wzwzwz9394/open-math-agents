import OMAReductions.R_oeis_a349093_R2

-- Reduction oeis-a349093.R2.H2.R1 of step oeis-a349093.R2.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a349093_R2_H2_R1

open Pell
open OMA.S_oeis_a349093 (P)
open OMA.R_oeis_a349093_R2 (mul_sign plus_rank)

/-- The smallest quotient gives the cubic trace, with two linear factors. -/
def H1 : Prop :=
  ∀ m p q : ℕ, 33 ≤ m → p.Prime → q.Prime → p ≠ q → p ∣ m → q ∣ m →
    p ≠ 2 → 3*p ≤ m → 3*q ≤ m →
    let A : ℤ := ↑(2*p^((m-1).factorial.factorization p) : ℕ)
    let B : ℤ := ↑(2*q^((m-1).factorial.factorization q) : ℕ)
    ∀ x : ℤ, 3 ≤ x → B ∣ x+1 → ¬ A ∣ x-1 →
    ((Even m ∨ p = 3 ∨ x ≡ 1 [ZMOD (p:ℤ)]) → p^2 ≤ m) →
    (p:ℤ) ∣ 2*x+1 → A ∣ (x-1)*(2*x+1)^2 →
    ¬ (x^2-1)*(4*x^2-1)^2 ∣ 4*(P m : ℤ)

/-- Larger quotients lie in a narrow interval cut out by a quadratic equation.
This formulation has no fundamental unit or least exponent parameters. -/
def H2 : Prop :=
  ∀ m p q : ℕ, 33 ≤ m → p.Prime → q.Prime → p ≠ q → p ∣ m → q ∣ m →
    p ≠ 2 → 3*p ≤ m → 3*q ≤ m →
    let A : ℤ := ↑(2*p^((m-1).factorial.factorization p) : ℕ)
    let B : ℤ := ↑(2*q^((m-1).factorial.factorization q) : ℕ)
    ∀ x : ℤ, 3 ≤ x → B ∣ x+1 → ¬ A ∣ x-1 →
    ((Even m ∨ p = 3 ∨ x ≡ 1 [ZMOD (p:ℤ)]) → p^2 ≤ m) →
    ∀ j h : ℤ, 2*x ≤ h → (2*x-1)*h < j → j < 2*x*h →
      j^2+h^2 = 2*x*j*h+1 → (p:ℤ) ∣ j+h → A ∣ (x-1)*(j+h)^2 →
      ¬ (x^2-1)*(j^2-h^2)^2 ∣ 4*(P m : ℤ)

/-- Split the two signed factors of an odd power using its middle power. -/
lemma split_trace {D : ℤ} (v w : Solution₁ D) (h : ℤ) (hw : w.y = v.y*h) :
    let j := w.x + v.x*h
    j^2 + h^2 = 2*v.x*j*h + 1 ∧
    (w^2*v).x - 1 = (v.x-1)*(j+h)^2 ∧
    (w^2*v).x + 1 = (v.x+1)*(j-h)^2 := by
  have eq := w.prop_x
  rw [hw] at eq
  have norm := v.prop_x
  dsimp only
  rw [sq w, Solution₁.x_mul, Solution₁.x_mul, Solution₁.y_mul, hw]
  constructor
  · linear_combination eq - h^2 * norm
  constructor
  · linear_combination eq - ((v.x+1)*h^2 + 2*w.x*h) * norm
  · linear_combination -eq - ((v.x-1)*h^2 + 2*w.x*h) * norm

/-- Positive quotients along the Pell orbit cannot occur between 1 and twice the initial x-coordinate. -/
lemma large_gap (x j h : ℤ) (hx : 3 ≤ x) (hh : 1 ≤ h) (hj : x*h < j)
    (eq : j^2 + h^2 = 2*x*j*h + 1) :
    (h = 1 ∧ j = 2*x) ∨ (2*x ≤ h ∧ (2*x-1)*h < j ∧ j < 2*x*h) := by
  have hmul : 3*h ≤ x*h := mul_le_mul_of_nonneg_right hx (by omega)
  have jp : 0 < j := by omega
  have fact : j * (2*x*h - j) = h^2 - 1 := by linarith only [eq]
  by_cases one : h = 1
  · subst h
    rw [mul_one, one_pow, sub_self] at fact
    exact Or.inl ⟨rfl, by have := (mul_eq_zero.mp fact).resolve_left jp.ne'; omega⟩
  have lt : j < 2*x*h := by
    by_contra! bad
    have := mul_nonpos_of_nonneg_of_nonpos jp.le (sub_nonpos.mpr bad)
    nlinarith [show 2 ≤ h by omega]
  have jle : j ≤ h^2-1 := by
    rw [← fact]
    exact le_mul_of_one_le_right jp.le (by omega)
  have big : (2*x-1)*h < j := by
    by_contra! bad
    have hle : h ≤ 2*x*h-j := by linarith only [bad]
    have jm := mul_le_mul_of_nonneg_left hle jp.le
    nlinarith [mul_le_mul_of_nonneg_right (show h ≤ j by omega) (show 0 ≤ h by omega)]
  have bound : 2*x ≤ h := by
    by_contra! bad
    have := mul_le_mul_of_nonneg_right (show h ≤ 2*x-1 by omega) (show 0 ≤ h by omega)
    nlinarith
  exact Or.inr ⟨bound,big,lt⟩

lemma forced_factor (p e : ℕ) (hp : p.Prime) (x j h : ℤ)
    (even : (2:ℤ) ∣ x+1)
    (nh : ¬ (↑(2*p^e : ℕ) : ℤ) ∣ x-1)
    (hit : (↑(2*p^e : ℕ) : ℤ) ∣ (x-1)*(j+h)^2)
    (eq : j^2+h^2 = 2*x*j*h+1) :
    p ≠ 2 ∧ (p:ℤ) ∣ j+h := by
  have odd : ¬ (2:ℤ) ∣ j+h := by
    rintro ⟨b, hb⟩
    have sq : (j+h)^2 = 2*((x+1)*j*h)+1 := by linarith only [eq]
    rw [hb, mul_pow] at sq
    norm_num at sq
    omega
  have factor : (p:ℤ) ∣ j+h := by
    by_contra bad
    have hna : ¬ p ∣ (j+h).natAbs := by
      intro t
      exact bad (Int.natAbs_dvd_natAbs.mp (by simpa using t))
    have cop := (hp.coprime_iff_not_dvd.mpr hna).pow_right 2 |>.pow_left e
    obtain ⟨k,hk⟩ := even
    have hx : x-1 = 2*(k-1) := by omega
    rw [hx, mul_assoc] at hit
    push_cast at hit
    have h' : (p:ℤ)^e ∣ (k-1)*(j+h)^2 := by
      exact (mul_dvd_mul_iff_left (by decide : (2:ℤ) ≠ 0)).mp hit
    have hnat : p^e ∣ (k-1).natAbs * (j+h).natAbs^2 := by
      simpa only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using (Int.natAbs_dvd_natAbs.mpr h')
    have hk' : (p:ℤ)^e ∣ k-1 := Int.natAbs_dvd_natAbs.mp (by
      simpa using cop.dvd_of_dvd_mul_right hnat)
    apply nh
    rw [hx]
    push_cast
    exact mul_dvd_mul_left _ hk'
  exact ⟨fun he => odd (by simpa [he] using factor),factor⟩

lemma scaled_odd_power {D : ℤ} (v : Solution₁ D) (vx : 3 ≤ v.x) (vy : 0 < v.y)
    (k : ℕ) (hk : 0 < k) :
    ∃ j h : ℤ, 1 ≤ h ∧ v.x*h < j ∧
      j^2+h^2 = 2*v.x*j*h+1 ∧
      (v^(2*k+1)).x-1 = (v.x-1)*(j+h)^2 ∧
      (v^(2*k+1)).x+1 = (v.x+1)*(j-h)^2 := by
  have dv (i : ℕ) : v.y ∣ (v^i).y := by
    induction i with
    | zero => simp [Solution₁.y_one]
    | succ i ih =>
      rw [pow_succ, Solution₁.y_mul]
      exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_left ih _)
  obtain ⟨h, hh⟩ := dv k
  have hy : 0 < (v^k).y := by
    cases k with
    | zero => omega
    | succ i => exact Solution₁.y_pow_succ_pos (by omega) vy i
  have hhpos : 1 ≤ h := by
    by_contra! hn
    rw [hh] at hy
    exact (not_le_of_gt hy) (mul_nonpos_of_nonneg_of_nonpos vy.le (by omega))
  have ha := Solution₁.x_pow_pos (show 0 < v.x by omega) k
  refine ⟨(v^k).x+v.x*h,h,hhpos,by omega,?_⟩
  rw [pow_succ v (2*k), Nat.mul_comm 2 k, pow_mul v]
  exact split_trace v (v^k) h hh

lemma simultaneous_positive {D M : ℤ} {u : Solution₁ D} {r s : ℕ}
    (least : IsLeast {j : ℕ | 0 < j ∧ (u^j).x ≡ 1 [ZMOD M]} r) (hn : ¬ r ∣ s) :
    M ∣ (u^(Nat.lcm r s)).x - 1 ∧ ¬ M ∣ (u^s).x - 1 := by
  have lift (t : ℕ) : (u^(r*t)).x ≡ 1 [ZMOD M] := by
    induction t with
    | zero => simp [Solution₁.x_one]
    | succ i ih =>
      rw [Nat.mul_succ, pow_add]
      simpa using mul_sign (u^(r*i)) (u^r) (by decide) (by decide) ih least.1.2
  constructor
  · obtain ⟨t,ht⟩ := Nat.dvd_lcm_left r s
    rw [ht]
    exact Int.modEq_iff_dvd.mp (lift t).symm
  · exact fun h => hn (plus_rank least _ (Int.modEq_iff_dvd.mpr h).symm)

lemma trace_obstruction {d : ℕ} (hd : 0 < d) (u : Solution₁ (4*(d:ℤ))) (hu : IsFundamental u)
    (p e B r s : ℕ) (hp : p.Prime)
    (hr : IsLeast {j : ℕ | 0 < j ∧ (u^j).x ≡ 1 [ZMOD (↑(2*p^e : ℕ) : ℤ)]} r)
    (hs : IsLeast {j : ℕ | 0 < j ∧ (u^j).x ≡ -1 [ZMOD (↑(2*B : ℕ) : ℤ)]} s)
    (nrs : ¬ r ∣ s) (big : 3*s ≤ Nat.lcm r s) (odd : Odd (Nat.lcm r s / s)) :
    p ≠ 2 ∧ ∃ x j h : ℤ, x = (u^s).x ∧ 3 ≤ x ∧ 1 ≤ h ∧ x*h < j ∧
      (↑(2*B : ℕ) : ℤ) ∣ x+1 ∧
      ¬ (↑(2*p^e : ℕ) : ℤ) ∣ x-1 ∧
      (↑(2*p^e : ℕ) : ℤ) ∣ (x-1)*(j+h)^2 ∧
      (p : ℤ) ∣ j+h ∧ j^2+h^2 = 2*x*j*h+1 ∧
      4*(d:ℤ)*(u^(Nat.lcm r s)).y^2 = (x^2-1)*(j^2-h^2)^2 := by
  have hs0 := hs.1.1
  obtain ⟨k,hk⟩ := odd
  have fac : Nat.lcm r s = s*(2*k+1) := by
    rw [← hk, Nat.mul_div_cancel' (Nat.dvd_lcm_right r s)]
  have kp : 0 < k := by
    by_contra! hz
    rw [show k = 0 by omega] at fac
    omega
  let v := u^s
  have vy : 0 < v.y := by
    unfold v
    cases s with
    | zero => omega
    | succ i => exact Solution₁.y_pow_succ_pos hu.x_pos hu.2.1 i
  have vx : 3 ≤ v.x := by
    have pos : 0 < v.x := Solution₁.x_pow_pos hu.x_pos s
    have dd : (1 : ℤ) ≤ d := by exact_mod_cast hd
    have z : 1 ≤ (d:ℤ)*v.y^2 := one_le_mul_of_one_le_of_one_le dd (one_le_pow₀ vy)
    nlinarith [v.prop_x]
  obtain ⟨j,h,hh,hj,eq,hm,hp'⟩ := scaled_odd_power v vx vy k kp
  have hpow : u^(Nat.lcm r s) = v^(2*k+1) := by rw [fac, pow_mul]
  rw [← hpow] at hm hp'
  obtain ⟨hit, miss⟩ := simultaneous_positive hr nrs
  rw [hm] at hit
  have neg : (↑(2*B : ℕ) : ℤ) ∣ v.x + 1 := by
    simpa only [sub_neg_eq_add] using (Int.modEq_iff_dvd.mp hs.1.2.symm)
  have even : (2:ℤ) ∣ v.x + 1 :=
    dvd_trans (by push_cast; exact dvd_mul_right _ _) neg
  obtain ⟨hne,hdvd⟩ := forced_factor p e hp v.x j h even miss hit eq
  refine ⟨hne,v.x,j,h,rfl,vx,hh,hj,neg,miss,hit,hdvd,eq,?_⟩
  rw [Solution₁.prop_y,
    show (u^(Nat.lcm r s)).x^2-1 =
      ((u^(Nat.lcm r s)).x-1)*((u^(Nat.lcm r s)).x+1) by ring, hm, hp']
  ring

lemma square_reserve {d : ℕ} (hd : 0 < d) (u : Solution₁ (4*(d:ℤ))) (hu : IsFundamental u)
    (p e B r s : ℕ) (hp : p.Prime)
    (hr : IsLeast {j : ℕ | 0 < j ∧ (u^j).x ≡ 1 [ZMOD (↑(2*p^e : ℕ) : ℤ)]} r)
    (hs : IsLeast {j : ℕ | 0 < j ∧ (u^j).x ≡ -1 [ZMOD (↑(2*B : ℕ) : ℤ)]} s)
    (nrs : ¬ r ∣ s) (big : 3*s ≤ Nat.lcm r s) (odd : Odd (Nat.lcm r s / s))
    :
    p ≠ 2 ∧ ∃ b : ℕ, 4*B-3 ≤ b ∧ 5 ≤ b ∧ Odd b ∧ p^e * B * b^2 ∣ d * (u^(Nat.lcm r s)).y.natAbs^2 := by
  obtain ⟨hne,x,j,h,_,hx,hh,hj,neg,_,hit,_,eq,norm⟩ :=
    trace_obstruction hd u hu p e B r s hp hr hs nrs big odd
  have qle : (↑(2*B : ℕ) : ℤ) ≤ x+1 := Int.le_of_dvd (by omega) neg
  have lb : 2*x-1 ≤ j-h := by
    rcases large_gap x j h hx hh hj eq with ⟨rfl,rfl⟩ | ⟨hh',hj',_⟩
    · omega
    · have t := mul_le_mul_of_nonneg_left (show 2 ≤ h by omega)
        (show 0 ≤ 2*x-2 by omega)
      linarith
  have ob : Odd (j-h).natAbs := by
    have k : (j-h)^2 = 2*((x-1)*j*h)+1 := by linarith only [eq]
    have os : Odd ((j-h)^2) := ⟨_, k⟩
    rw [sq, Int.odd_mul] at os
    exact Int.natAbs_odd.mpr os.1
  refine ⟨hne,(j-h).natAbs,by omega,by omega,ob,?_⟩
  have a := mul_dvd_mul hit (mul_dvd_mul neg (dvd_refl ((j-h)^2)))
  have f : ((x-1)*(j+h)^2)*((x+1)*(j-h)^2) =
      4*(d:ℤ)*(u^(Nat.lcm r s)).y^2 := by rw [norm]; ring
  rw [f] at a
  have af : ((↑(2*p^e : ℕ) : ℤ) * (↑(2*B : ℕ) : ℤ))*(j-h)^2 ∣
      4*(d:ℤ)*(u^(Nat.lcm r s)).y^2 :=
    by rw [mul_assoc]; exact a
  have hi : (4:ℤ)*((p:ℤ)^e * (B:ℤ) * (j-h)^2) ∣
      4*((d:ℤ)*(u^(Nat.lcm r s)).y^2) := by
    convert af using 1 <;> push_cast <;> ring
  have hi' := (mul_dvd_mul_iff_left (by decide : (4:ℤ) ≠ 0)).mp hi
  simpa only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using
    Int.natAbs_dvd_natAbs.mpr hi'

open Finset

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
lemma reserve_small (m p q b : ℕ) (hm : 1 < m) (hp : p.Prime) (hq : q.Prime)
    (ne : p ≠ q) (pm : p ∣ m) (qm : q ∣ m) (np : p ≠ 2)
    (hb : 4*q^((m-1).factorial.factorization q)-3 ≤ b)
    (ob : Odd b) (dv : p^((m-1).factorial.factorization p) *
      q^((m-1).factorial.factorization q) * b^2 ∣
        ∏ i ∈ (Icc 1 m).filter (fun i => ¬ i.Prime), i) : 33 ≤ m := by
  let P (n : ℕ) := ∏ i ∈ (Icc 1 n).filter (fun i => ¬ i.Prime), i
  let e (n r : ℕ) : ℕ := Nat.rec 0 (fun i v =>
    if r^(i+1) ∣ (n-1).factorial then i+1 else v) 32
  let C (n u v : ℕ) := u^(e n u)*v^(e n v)
  let R (n u v : ℕ) := P n / C n u v
  let S (a : ℕ) := a / a.gcd (2^32)
  have checked : ∀ n ∈ range 33, 1 < n →
      ∀ u ∈ range 33, Nat.Prime u → u ∣ n → u ≠ 2 →
      ∀ v ∈ range 33, Nat.Prime v → v ∣ n → u ≠ v →
        u^(e n u) ∣ (n-1).factorial ∧ v^(e n v) ∣ (n-1).factorial ∧
        0 < S (R n u v) ∧ S (R n u v) < (4*v^(e n v)-3)^2 := by
    decide +revert +kernel
  by_contra! bad
  obtain ⟨pu,pv,pos,lt⟩ := checked m (mem_range.mpr bad) hm p
    (mem_range.mpr ((Nat.le_of_dvd (by omega) pm).trans_lt bad)) hp pm np q
    (mem_range.mpr ((Nat.le_of_dvd (by omega) qm).trans_lt bad)) hq qm ne
  have ep := (hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero (m-1))).mp pu
  have eq := (hq.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero (m-1))).mp pv
  have sm : C m p q * b^2 ∣ P m :=
    (mul_dvd_mul (mul_dvd_mul (pow_dvd_pow p ep) (pow_dvd_pow q eq)) (dvd_refl _)).trans dv
  have cm := (dvd_mul_right (C m p q) (b^2)).trans sm
  have bd : b^2 ∣ R m p q := (Nat.dvd_div_iff_mul_dvd cm).mpr sm
  have co : Nat.Coprime (b^2) (Nat.gcd (R m p q) (2^32)) :=
    Nat.Coprime.of_dvd_right (Nat.gcd_dvd_right _ _) ((ob.coprime_two_right.pow_left 2).pow_right 32)
  have ds : b^2 ∣ S (R m p q) := by
    apply co.dvd_of_dvd_mul_left
    unfold S
    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
    exact bd
  have bh := Nat.le_of_dvd pos ds
  have le := Nat.pow_le_pow_right hq.pos eq
  exact (not_lt_of_ge ((Nat.pow_le_pow_left (show 4*q^(e m q)-3 ≤ b by omega) 2).trans bh)) lt

lemma prime_square_threshold (m p : ℕ) (hp : p.Prime) (hne : p ≠ 2)
    (div : p^2 ∣ ∏ i ∈ (Icc 1 m).filter (fun i => ¬ i.Prime), i) :
    3*p ≤ m := by
  by_contra! lt
  let I := (Icc 1 m).filter fun i => ¬ i.Prime
  have unique (i : ℕ) (hi : i ∈ I) (pi : p ∣ i) : i = 2*p := by
    obtain ⟨hi,non⟩ := mem_filter.mp hi
    obtain ⟨pos,le⟩ := mem_Icc.mp hi
    obtain ⟨k,rfl⟩ := pi
    have km : k < 3 := by
      by_contra! bad
      have := Nat.mul_le_mul_left p bad
      nlinarith
    interval_cases k
    · simp at pos
    · exact (non (by simpa using hp)).elim
    · exact Nat.mul_comm _ _
  have prod_dvd : p ∣ ∏ i ∈ I, i := (dvd_pow_self p (by decide : 2 ≠ 0)).trans div
  obtain ⟨a,ha,pa⟩ := ((Nat.prime_iff.mp hp).dvd_finsetProd_iff id).mp prod_dvd
  have h2 : 2*p ∈ I := (unique a ha pa) ▸ ha
  change p^2 ∣ ∏ i ∈ I, i at div
  rw [← mul_prod_erase I _ h2, sq, mul_comm 2 p, mul_assoc] at div
  have lower := (Nat.mul_dvd_mul_iff_left hp.pos).mp div
  have pn : ¬ p ∣ 2 := fun t => hne ((Nat.dvd_prime Nat.prime_two).mp t |>.resolve_left hp.ne_one)
  obtain ⟨b,hb,pb⟩ := ((Nat.prime_iff.mp hp).dvd_finsetProd_iff id).mp ((hp.dvd_mul.mp lower).resolve_left pn)
  exact (mem_erase.mp hb).1 ((unique b (mem_erase.mp hb).2 pb).trans (Nat.mul_comm 2 p))

lemma square_factor (x j h : ℤ) (p R : ℕ) (even : (2:ℤ) ∣ x+1)
    (fac : (p:ℤ) ∣ j+h) (rel : 4*(R:ℤ) = (x^2-1)*(j^2-h^2)^2) : p^2 ∣ R := by
  obtain ⟨c,hc⟩ := even
  obtain ⟨a,ha⟩ := fac
  have hR : (R:ℤ) = (p:ℤ)^2 * (c*(c-1)*a^2*(j-h)^2) := by
    apply mul_left_cancel₀ (by decide : (4:ℤ) ≠ 0)
    rw [rel, sq_sub_sq j h, ha, show x = 2*c-1 by omega]
    ring
  have dv : (p:ℤ)^2 ∣ (R:ℤ) := ⟨_,hR⟩
  exact_mod_cast dv

lemma odd_index {D p : ℤ} (v : Solution₁ D) (pos : v.x ≡ 1 [ZMOD p]) (k : ℕ) :
    ∃ h : ℤ, (v^k).y = v.y*h ∧ h ≡ (k:ℤ) [ZMOD p] ∧ (v^k).x ≡ 1 [ZMOD p] := by
  induction k with
  | zero => exact ⟨0, by simp [Solution₁.y_one, Solution₁.x_one]⟩
  | succ k ih =>
    obtain ⟨h,hy,hh,hx⟩ := ih
    refine ⟨(v^k).x+h*v.x, ?_, ?_, ?_⟩
    · rw [pow_succ, Solution₁.y_mul, hy]; ring
    · simpa only [mul_one, Int.natCast_succ, add_comm] using hx.add (hh.mul pos)
    · rw [pow_succ]
      simpa using mul_sign (v^k) v (by decide) (by decide) hx pos

lemma three_positive (x j h : ℤ) (eq : j^2+h^2 = 2*x*j*h+1)
    (fac : (3:ℤ) ∣ j+h) : x ≡ 1 [ZMOD 3] := by
  have table : ∀ a b c : ZMod 3, b^2+c^2 = 2*a*b*c+1 → b+c = 0 → a = 1 := by decide
  have eb : (j:ZMod 3)^2 + (h:ZMod 3)^2 = 2*(x:ZMod 3)*j*h+1 := by
    exact_mod_cast congrArg (fun t : ℤ => (t : ZMod 3)) eq
  have eh : ((j+h:ℤ) : ZMod 3) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr fac
  have ex := table x j h eb (by simpa using eh)
  change x ≡ 1 [ZMOD ((3:ℕ) : ℤ)]
  rw [← ZMod.intCast_eq_intCast_iff]
  simpa using ex

lemma positive_requires_multiple {D : ℤ} (u : Solution₁ D)
    (p e B r s : ℕ) (hp : p.Prime)
    (hr : IsLeast {j : ℕ | 0 < j ∧ (u^j).x ≡ 1 [ZMOD (↑(2*p^e : ℕ) : ℤ)]} r)
    (hs : IsLeast {j : ℕ | 0 < j ∧ (u^j).x ≡ -1 [ZMOD (↑(2*B : ℕ) : ℤ)]} s)
    (nrs : ¬ r ∣ s) (odd : Odd (Nat.lcm r s / s))
    (hp0 : p = 3 ∨ (u^s).x ≡ 1 [ZMOD (p:ℤ)]) : p ∣ Nat.lcm r s / s := by
  obtain ⟨k,hk⟩ := odd
  let v := u^s
  have hpow : u^(Nat.lcm r s) = (v^k)^2*v := by
    have fac : Nat.lcm r s = s*(2*k+1) := by
      rw [← hk, Nat.mul_div_cancel' (Nat.dvd_lcm_right r s)]
    rw [fac, pow_mul u, pow_succ (u^s), Nat.mul_comm 2 k, pow_mul (u^s)]
  obtain ⟨hit, miss⟩ := simultaneous_positive hr nrs
  have even : (2:ℤ) ∣ v.x + 1 := by
    have neg : (↑(2*B : ℕ) : ℤ) ∣ v.x+1 := by
      simpa only [sub_neg_eq_add] using (Int.modEq_iff_dvd.mp hs.1.2.symm)
    exact dvd_trans (by push_cast; exact dvd_mul_right _ _) neg
  have forced (h : ℤ) (hy : (v^k).y = v.y*h) :
      (p:ℤ) ∣ ((v^k).x+v.x*h)+h := by
    obtain ⟨eq,left,_⟩ := split_trace v (v^k) h hy
    have aux := hit
    rw [hpow, left] at aux
    exact (forced_factor p e hp v.x _ h even miss aux eq).2
  have pos : v.x ≡ 1 [ZMOD (p:ℤ)] := by
    rcases hp0 with h3|hpos
    · have dv (i : ℕ) : v.y ∣ (v^i).y := by
        induction i with
        | zero => simp [Solution₁.y_one]
        | succ i ih =>
          rw [pow_succ, Solution₁.y_mul]
          exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_left ih _)
      obtain ⟨h,hy⟩ := dv k
      subst p
      exact three_positive v.x _ h (split_trace v (v^k) h hy).1 (forced h hy)
    · exact hpos
  obtain ⟨h,hy,hh,hx⟩ := odd_index v pos k
  have he := ((hx.add (pos.mul hh)).add hh)
  have hf := (Int.modEq_zero_iff_dvd.mpr (forced h hy))
  have t := Int.modEq_zero_iff_dvd.mp (he.symm.trans hf)
  rw [hk]
  rw [show 1 + 1*(k:ℤ) + k = 2*k+1 by ring] at t
  exact_mod_cast t

lemma expo_cap (m p N : ℕ) (hm : 1 < m) (hp : p.Prime)
    (pm : p ∣ m) (once : ¬ p^2 ∣ m)
    (div : N ∣ ∏ i ∈ (Icc 1 m).filter (fun i => ¬ i.Prime), i)
    (low : p^((m-1).factorial.factorization p) ∣ N) :
    N.factorization p = (m-1).factorial.factorization p := by
  have pf : p ∣ ∏ i ∈ (Icc 1 m).filter Nat.Prime, i :=
    dvd_prod_of_mem _ (mem_filter.mpr ⟨mem_Icc.mpr
      ⟨hp.pos, Nat.le_of_dvd (by omega) pm⟩,hp⟩)
  have prod : N*p ∣ m.factorial := by
    have h := mul_dvd_mul div pf
    have hf : (∏ i ∈ Icc 1 m, i) = m.factorial := by
      rw [← Ico_add_one_right_eq_Icc, prod_Ico_id_eq_factorial]
    rw [← hf, ← prod_filter_not_mul_prod_filter (Icc 1 m) Nat.Prime (fun i => i)]
    exact h
  have mp := (hp.pow_dvd_iff_le_factorization (by omega : m ≠ 0)).not.mp once
  have npos := Nat.pos_of_dvd_of_pos prod (Nat.factorial_pos m)
  have nz : N ≠ 0 := by intro z; simp [z] at npos
  have hle := (Nat.factorization_le_iff_dvd (Nat.mul_ne_zero nz hp.ne_zero)
    (Nat.factorial_ne_zero m)).mpr prod p
  have hu : m.factorial = m*(m-1).factorial := by
    conv => lhs; rw [← Nat.sub_add_cancel (show 1 ≤ m by omega), Nat.factorial_succ,
      Nat.sub_add_cancel (show 1 ≤ m by omega)]
  rw [Nat.factorization_mul nz hp.ne_zero, Finsupp.add_apply, hp.factorization_self,
      hu, Nat.factorization_mul (by omega) (Nat.factorial_ne_zero _), Finsupp.add_apply] at hle
  have hl := (hp.pow_dvd_iff_le_factorization nz).mp low
  omega

lemma base_parity (m p d y : ℕ) (hm : 1 < m) (hp : p.Prime)
    (pm : p ∣ m) (once : ¬ p^2 ∣ m) (hd : 0 < d) (sf : Squarefree d)
    (div : d*y^2 ∣ ∏ i ∈ (Icc 1 m).filter (fun i => ¬ i.Prime), i)
    (low : p^((m-1).factorial.factorization p) ∣ d*y^2) :
    p ∣ d ↔ Odd ((m-1).factorial.factorization p) := by
  have eq := expo_cap m p (d*y^2) hm hp pm once div low
  have nz : y^2 ≠ 0 := by
    have pos : 0 < ∏ i ∈ (Icc 1 m).filter (fun i => ¬ i.Prime), i :=
      prod_pos fun i hi => (mem_Icc.mp (mem_filter.mp hi).1).1
    have nt := Nat.pos_of_dvd_of_pos div pos
    intro zero
    simp [zero] at nt
  rw [Nat.factorization_mul hd.ne' nz, Finsupp.add_apply, Nat.factorization_pow,
      Finsupp.smul_apply, smul_eq_mul] at eq
  by_cases h : p ∣ d
  · rw [Nat.factorization_eq_one_of_squarefree sf hp h] at eq
    exact iff_of_true h ⟨y.factorization p,by omega⟩
  · rw [Nat.factorization_eq_zero_of_not_dvd h] at eq
    refine iff_of_false h ?_
    rintro ⟨t, ht⟩
    omega
lemma base_sign {d p : ℕ} {x j h y : ℤ} (hp : p.Prime)
    (xy : x^2 = 1 + 4*(d:ℤ)*y^2) (eq : j^2+h^2 = 2*x*j*h+1)
    (fac : (p:ℤ) ∣ j+h) (pd : p ∣ d) :
    x ≡ 1 [ZMOD (p:ℤ)] := by
  have pi : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
  have t : (p:ℤ) ∣ (x-1)*(x+1) := by
    rw [show (x-1)*(x+1) = 4*(d:ℤ)*y^2 by linarith only [xy]]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by exact_mod_cast pd) _) _
  apply Int.ModEq.symm
  rw [Int.modEq_iff_dvd]
  apply (pi.dvd_mul.mp t).resolve_right
  intro hplus
  have rel : 1 = (j+h)^2 - (x+1)*(2*j*h) := by linarith only [eq]
  have one : (p:ℤ) ∣ 1 := by
    rw [rel]
    exact dvd_sub (fac.trans (dvd_pow_self _ (by decide : 2 ≠ 0))) (dvd_mul_of_dvd_left hplus _)
  exact pi.not_isUnit (isUnit_of_dvd_one one)


lemma pow_compare (b p : ℕ) (hb : 2 ≤ b) (hlt : b < p) :
    (p*b)^b < 3*b^(2*(p-1)) := by
  let t := p-b
  have ht : 1 ≤ t := by unfold t; omega
  have ht' : p = t+b := by unfold t; omega
  have br : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
  have tr : 0 < (t:ℝ) := by exact_mod_cast ht
  have first : (p:ℝ) ≤ Real.exp (t / (b:ℝ)) * b := by
    have q := mul_le_mul_of_nonneg_right (Real.add_one_le_exp ((t:ℝ) / b)) br.le
    rw [add_mul, div_mul_cancel₀ _ br.ne', one_mul] at q
    exact (show (p:ℝ) = t+(b:ℝ) by exact_mod_cast ht').le.trans q
  have expest : p^b < 3^t * b^b := by
    have k := pow_le_pow_left₀ (show 0 ≤ (p:ℝ) by positivity) first b
    rw [mul_pow, ← Real.exp_nat_mul, mul_div_cancel₀ (t:ℝ) br.ne',
        show (t:ℝ) = (t:ℝ)*1 by ring, Real.exp_nat_mul] at k
    have r := pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos 1).le (show t ≠ 0 by omega)
    have f := k.trans_lt (mul_lt_mul_of_pos_right r (pow_pos br b))
    exact_mod_cast f
  have small : 3^t ≤ 3*(b^2)^(t-1) := by
    have h := Nat.pow_le_pow_left (show 3 ≤ b^2 by nlinarith) (t-1)
    calc
      _ = 3 * 3^(t-1) := by rw [← pow_succ', Nat.sub_add_cancel ht]
      _ ≤ _ := Nat.mul_le_mul_left 3 h
  rw [mul_pow]
  calc
    _ < (3^t * b^b) * b^b := Nat.mul_lt_mul_of_pos_right expest (by positivity)
    _ ≤ (3*(b^2)^(t-1) * b^b) * b^b :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ small)
    _ = _ := by
      rw [← pow_mul, mul_assoc 3, ← pow_add, mul_assoc 3, ← pow_add,
        show 2*(t-1)+b+b=2*(p-1) by omega]

lemma critical_lower (m p q b : ℕ) (hq : q.Prime) (qb : q ∣ b) (hb : 2 ≤ b)
    (hm : m = p*b) :
    b^(p-1) ≤ q^((m-1).factorial.factorization q) := by
  obtain ⟨k,hk⟩ := qb
  have q2 := hq.two_le
  have kp : 0 < k := by by_contra! hh; simp [show k = 0 by omega] at hk; omega
  have seq (a : ℕ) : q*(a+1) ≤ q^(a+1) := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [pow_succ q (a+1), Nat.mul_succ q (a+1)]
      have hx : q ≤ q*(a+1) := Nat.le_mul_of_pos_right q (by omega)
      nlinarith [Nat.mul_le_mul_left (q^(a+1)) q2]
  have low : b ≤ q^k := by
    have := seq (k-1)
    rw [Nat.sub_add_cancel kp] at this
    rwa [hk]
  have idx : q*(k*(p-1)) ≤ m-1 := by
    rw [← mul_assoc, ← hk, Nat.mul_sub, mul_one, mul_comm b p, ← hm]
    omega
  have bound : k*(p-1) ≤ (m-1).factorial.factorization q := by
    have mono := (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _)
      (Nat.factorial_ne_zero _)).mpr (Nat.factorial_dvd_factorial idx) q
    rw [Nat.factorization_factorial_mul hq] at mono
    omega
  exact (Nat.pow_le_pow_left low (p-1)).trans (by rw [← pow_mul]; exact Nat.pow_le_pow_right hq.pos bound)

lemma factor_upper (m : ℕ) (hm : 3 ≤ m) :
    4*(∏ i ∈ (Icc 1 m).filter (fun i => ¬ i.Prime), i) + 1 ≤ m^m := by
  let P := ∏ i ∈ (Icc 1 m).filter (fun i => ¬ i.Prime), i
  let Q := ∏ i ∈ (Icc 1 m).filter Nat.Prime, i
  have prod : P*Q = m.factorial := by
    unfold P Q
    rw [prod_filter_not_mul_prod_filter _ _ (fun i => i), ← Ico_add_one_right_eq_Icc,
      prod_Ico_id_eq_factorial]
  have pp : 0 < P := prod_pos fun i hi => (mem_Icc.mp (mem_filter.mp hi).1).1
  have pq : 0 < Q := prod_pos fun i hi => (mem_Icc.mp (mem_filter.mp hi).1).1
  have two : 2 ∣ Q :=
    dvd_prod_of_mem _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,Nat.prime_two⟩)
  have three : 3 ∣ Q :=
    dvd_prod_of_mem _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hm⟩,Nat.prime_three⟩)
  have lb : 6 ≤ Q := by omega
  change 4*P + 1 ≤ m^m
  apply le_trans _ (Nat.factorial_le_pow m)
  nlinarith

lemma positive_large (m p b B x : ℕ) (hb : 2 ≤ b) (hp : b < p) (hm : m=p*b)
    (hl : b^(p-1) ≤ B) (hx : 2*B ≤ x+1) : m^m < (x^2)^p := by
  have b4 : 4 ≤ B := by
    have h := Nat.pow_le_pow_right (show 0 < b by omega) (show 2 ≤ p-1 by omega)
    have t : 4 ≤ b^2 := by nlinarith
    omega
  have sq : 3 * B^2 ≤ x^2 := by nlinarith [Nat.mul_le_mul hx hx, Nat.mul_le_mul_right x hx, Nat.mul_le_mul_left B hx]
  have sm : m^b < x^2 := by
    have he := pow_compare b p hb hp
    rw [mul_comm 2 (p-1), pow_mul b] at he
    rw [hm]
    exact he.trans_le ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl 2)).trans sq)
  have fin := Nat.pow_lt_pow_left sm (show p ≠ 0 by omega)
  rw [← pow_mul, mul_comm b p, ← hm] at fin
  exact fin

lemma valuation_large (m p b : ℕ) (hb : 2 ≤ b) (hp : p.Prime) (lt : b < p) (hm : m = p*b) :
    ¬ p^2 ∣ m ∧ (m-1).factorial.factorization p = b-1 := by
  have np : ¬ p ∣ b := Nat.not_dvd_of_pos_of_lt (by omega) lt
  have mf : m.factorization p = 1 := by
    rw [hm, Nat.factorization_mul hp.ne_zero (by omega), Finsupp.add_apply,
      hp.factorization_self, Nat.factorization_eq_zero_of_not_dvd np, add_zero]
  have pm : 0 < m := by rw [hm]; exact Nat.mul_pos hp.pos (by omega)
  have vf : m.factorial.factorization p = b := by
    rw [hm, Nat.factorization_factorial_mul hp,
      Nat.factorization_eq_zero_of_not_dvd (fun h => (not_le.mpr lt) (hp.dvd_factorial.mp h)), zero_add]
  have fact : m.factorial = m*(m-1).factorial := by
    conv => lhs; rw [← Nat.sub_add_cancel (show 1 ≤ m by omega), Nat.factorial_succ,
      Nat.sub_add_cancel (show 1 ≤ m by omega)]
  rw [fact, Nat.factorization_mul pm.ne' (Nat.factorial_ne_zero _), Finsupp.add_apply, mf] at vf
  rw [hp.pow_dvd_iff_le_factorization pm.ne',mf]
  omega

lemma powers_bounded (m d : ℕ) (hm : 3 ≤ m) (v : Solution₁ (4*(d:ℤ)))
    (vx : 0 < v.x) (vy : 0 < v.y) (k : ℕ)
    (div : d*(v^k).y.natAbs^2 ∣ ∏ i ∈ (Icc 1 m).filter (fun i => ¬ i.Prime), i) :
    (v.x.natAbs^2)^k ≤ m^m := by
  have mono (i : ℕ) : v.x^i ≤ (v^i).x := by
    induction i with
    | zero => simp [Solution₁.x_one]
    | succ i ih =>
      have y : 0 ≤ (v^i).y := by
        cases i with
        | zero => simp [Solution₁.y_one]
        | succ i => exact (Solution₁.y_pow_succ_pos vx vy i).le
      rw [pow_succ, pow_succ, Solution₁.x_mul]
      exact (mul_le_mul_of_nonneg_right ih vx.le).trans (le_add_of_nonneg_right (by positivity))
  let P := ∏ i ∈ (Icc 1 m).filter (fun i => ¬ i.Prime), i
  have pos : 0 < P := prod_pos fun i hi => (mem_Icc.mp (mem_filter.mp hi).1).1
  have low := Nat.le_of_dvd pos div
  have nat : (v^k).x.natAbs^2 = 1 + 4*d*(v^k).y.natAbs^2 := by
    zify
    simpa using (v^k).prop_x
  have xx : v.x.natAbs^k ≤ (v^k).x.natAbs := by
    zify
    simpa [abs_of_pos vx, abs_of_pos (Solution₁.x_pow_pos vx k)] using mono k
  rw [← pow_mul, mul_comm 2 k, pow_mul]
  apply (Nat.pow_le_pow_left xx 2).trans
  apply le_trans _ (factor_upper m hm)
  change (v^k).x.natAbs^2 ≤ 4*P+1
  nlinarith only [low,nat]

/-- Size restrictions on a simultaneous hit whose product fits into P m. -/
lemma thresholds (m p q d : ℕ) (hm : 1 < m) (hp : p.Prime) (hq : q.Prime)
    (ne : p ≠ q) (pm : p ∣ m) (qm : q ∣ m) (hd : 0 < d) (sf : Squarefree d)
    (u : Solution₁ (4*(d:ℤ))) (hu : IsFundamental u) (r s : ℕ)
    (hr : IsLeast {j : ℕ | 0 < j ∧ (u^j).x ≡ 1 [ZMOD (↑(2*p^((m-1).factorial.factorization p) : ℕ) : ℤ)]} r)
    (hs : IsLeast {j : ℕ | 0 < j ∧ (u^j).x ≡ -1 [ZMOD (↑(2*q^((m-1).factorial.factorization q) : ℕ) : ℤ)]} s)
    (nrs : ¬ r ∣ s) (big : 3*s ≤ Nat.lcm r s) (odd : Odd (Nat.lcm r s / s))
    (div : d * (u^(Nat.lcm r s)).y.natAbs^2 ∣ P m) :
    33 ≤ m ∧ p ≠ 2 ∧ 3*p ≤ m ∧ 3*q ≤ m ∧
    ((Even m ∨ p = 3 ∨ (u^s).x ≡ 1 [ZMOD (p:ℤ)]) → p^2 ≤ m) := by
  obtain ⟨np,b,hb,_,ob,dv⟩ := square_reserve hd u hu p
    ((m-1).factorial.factorization p) (q^((m-1).factorial.factorization q))
    r s hp hr hs nrs big odd
  have h33 := reserve_small m p q b hm hp hq ne pm qm np hb ob (dv.trans div)
  obtain ⟨_,x,j,h,hx,xt,_,_,neg,_,_,fac,eq,norm⟩ := trace_obstruction hd u hu p
    ((m-1).factorial.factorization p) (q^((m-1).factorial.factorization q))
    r s hp hr hs nrs big odd
  have even : (2:ℤ) ∣ x+1 := dvd_trans (by push_cast; exact dvd_mul_right _ _) neg
  have hsquare : p^2 ∣ d * (u^(Nat.lcm r s)).y.natAbs^2 := by
    apply square_factor x j h p _ even fac
    push_cast
    simpa [mul_assoc] using norm
  have lower := prime_square_threshold m p hp np (hsquare.trans div)
  have cop := (Nat.coprime_primes hp hq).mpr ne
  have pq := Nat.le_of_dvd (show 0 < m by omega) (cop.mul_dvd_of_dvd_of_dvd pm qm)
  have ph := hp.two_le
  have ql := Nat.mul_le_mul_right q (show 3 ≤ p by omega)
  have hp0 := positive_requires_multiple u p ((m-1).factorial.factorization p)
    (q^((m-1).factorial.factorization q)) r s hp hr hs nrs odd
  have capP (once : ¬ p^2 ∣ m) := base_parity m p d (u^(Nat.lcm r s)).y.natAbs hm hp pm once hd sf div
    ((dvd_mul_right _ _).trans ((dvd_mul_right _ _).trans dv))
  have hpd (pd : p ∣ d) : p ∣ Nat.lcm r s / s := by
    apply hp0
    right
    rw [← hx]
    exact base_sign (y := (u^s).y) (d := d) hp (by rw [hx]; exact (u^s).prop_x) eq fac pd
  refine ⟨h33,np,lower,ql.trans pq,?_⟩
  intro choice
  by_contra! smallp
  obtain ⟨c,hc⟩ := pm
  have qdc : q ∣ c := by
    rw [hc] at qm
    exact cop.symm.dvd_of_dvd_mul_left qm
  have c2 : 2 ≤ c :=
    hq.two_le.trans (Nat.le_of_dvd (by by_contra! h; simp [show c=0 by omega] at hc; omega) qdc)
  have cp : c < p := by
    rw [hc,sq] at smallp
    exact Nat.lt_of_mul_lt_mul_left smallp
  have dt : p ∣ Nat.lcm r s / s := by
    rcases choice with ev|ready
    · obtain ⟨once,val⟩ := valuation_large m p c c2 hp cp hc
      have ec : Even c := by
        rw [hc,Nat.even_mul] at ev
        exact ev.resolve_left (Nat.not_even_iff_odd.mpr (hp.odd_of_ne_two np))
      apply hpd
      apply (capP once).mpr
      rw [val]
      obtain ⟨i,hi⟩ := ec
      exact ⟨i-1,by omega⟩
    · exact hp0 ready
  let t := Nat.lcm r s / s
  let B := q^((m-1).factorial.factorization q)
  have bnd : c^(p-1) ≤ B := critical_lower m p q c hq qdc c2 hc
  have xl : 2*B ≤ (u^s).x.natAbs + 1 := by
    have le : (↑(2*B : ℕ) : ℤ) ≤ x+1 := Int.le_of_dvd (by omega) neg
    omega
  have huge := positive_large m p c B (u^s).x.natAbs c2 cp hc bnd xl
  have hs0 := hs.1.1
  have tp : p ≤ t := Nat.le_of_dvd (by unfold t; exact Nat.div_pos (by omega) hs0) dt
  have eqt : (u^s)^t = u^(Nat.lcm r s) := by
    rw [← pow_mul, Nat.mul_div_cancel' (Nat.dvd_lcm_right r s)]
  have vy : 0 < (u^s).y := by
    cases s with
    | zero => omega
    | succ i => exact Solution₁.y_pow_succ_pos hu.x_pos hu.2.1 i
  have limit := powers_bounded m d (by omega) (u^s)
    (Solution₁.x_pow_pos hu.x_pos _) vy t (by rw [eqt]; exact div)
  have pos : 0 < (u^s).x.natAbs := by omega
  exact huge.not_ge ((Nat.pow_le_pow_right (pow_pos pos _) tp).trans limit)


theorem main : H1 → H2 → OMA.R_oeis_a349093_R2.H2 := by
  intro first rest m p q d hm hp hq ne pm qm hd sf _ u hu r s hr hs nrs big odd _ div
  obtain ⟨h33,np,lp,lq,heavy⟩ :=
    thresholds m p q d hm hp hq ne pm qm hd sf u hu r s hr hs nrs big odd div
  obtain ⟨_,x,j,h,hx,xt,hh,hj,neg,miss,hit,fac,eq,norm⟩ :=
    trace_obstruction hd u hu p ((m-1).factorial.factorization p)
      (q^((m-1).factorial.factorization q)) r s hp hr hs nrs big odd
  rw [← hx] at heavy
  have full : (x^2-1)*(j^2-h^2)^2 ∣ 4*(P m : ℤ) := by
    rw [← norm, mul_assoc]
    apply mul_dvd_mul_left
    have cast : (d:ℤ)*((u^(Nat.lcm r s)).y.natAbs:ℤ)^2 ∣ (P m:ℤ) := by
      exact_mod_cast div
    simpa using cast
  rcases large_gap x j h xt hh hj eq with ⟨hone,jtwo⟩ | ⟨wide,lo,hi⟩
  · rw [hone,jtwo] at hit fac full
    rw [show (2*x)^2 - (1:ℤ)^2 = 4*x^2-1 by ring] at full
    exact first m p q h33 hp hq ne pm qm np lp lq x xt neg miss heavy fac hit full
  · exact rest m p q h33 hp hq ne pm qm np lp lq x xt neg miss heavy
      j h wide lo hi eq fac hit full

end OMA.R_oeis_a349093_R2_H2_R1
