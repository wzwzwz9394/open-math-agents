import OMAReductions.R_oeis_a000043_R1_H2_R1_H2_R1_H2_R1

-- Reduction oeis-a000043.R1.H2.R1.H2.R1.H2.R1.H2.R1 of step oeis-a000043.R1.H2.R1.H2.R1.H2.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a000043_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Finset

-- The orbit, signed-root and cofactor arguments adapt our earlier lemmas
-- in open-math-agents PRs #382596 and #382734. All checks are local here.

-- The case where every q-1 divides M-1. No test on a base remains.
-- For p = k*l+1 the factors project modulo l to small odd numbers.
-- In particular k = 4 and l prime forces at least nine factors.
def H1 : Prop :=
  ∀ p : ℕ, 4425 ≤ p → p.Prime → p%4=1 →
    let M := 2^p-1
    let S := M.primeFactors
    let b := fun q : ℕ => (q-1)/(2*p)
    Squarefree M → 3 ≤ S.card → S.card%2=1 →
    (∀ q ∈ S, q%8=7 ∧ q=1+2*p*b q ∧ q-1 ∣ M-1) →
    (∀ q ∈ S, ∀ z : ℕ, (∀ r ∈ S.erase q, z ∣ r-1) → z ∣ q-1) →
    (∀ l k : ℕ, l.Prime → Odd l → 0 < k → p=k*l+1 →
      let L := 2^(k+1)-1
      let P := ∏ q ∈ S, (1+2*(b q).gcd (2^k-1))
      P ≡ L [MOD l] ∧ ((¬ L.Prime ∧ P=L) ∨ L+2*l ≤ L^S.card)) →
    (∀ w : ℕ, p=4*w+1 → w.Prime → 9 ≤ S.card) → False

-- Otherwise require a nontrivial system of power residues. All tests
-- use the local multipliers b = (q-1)/(2p) and their indices v.
def H2 : Prop :=
  ∀ p a u : ℕ, 4425 ≤ p → p.Prime → p%4=1 → 2 ≤ a → Odd u → 3 ≤ u → p-1=2^a*u →
    let M := 2^p-1
    let S := M.primeFactors
    let g := fun q : ℕ => (q-1).gcd (M-1)
    let d := fun q : ℕ => g q/(2*p)
    let v := fun q : ℕ => (q-1)/g q
    Squarefree M → 2 ≤ S.card → (∃ q ∈ S, 1 < v q) → S.gcd v = 1 →
    (∀ q ∈ S, ∀ z : ℕ, (∀ r ∈ S.erase q, z ∣ g r) → z ∣ g q) →
    (∀ q ∈ S, let b := d q*v q
      q=1+2*p*b ∧ 390*p+1 < M/q ∧
      ((q%8=1 ∧ 4 ∣ v q ∧ 8 ≤ b) ∨
        (q%8=7 ∧ (v q%4=3 ∨ ∃ r : ℕ, r.Prime ∧ r%4=3 ∧ r ∣ d q ∧ r ∣ 4^u-1))) ∧
      (∀ s : ℕ, q < 2^(p/(s+1)+1)*u^(d q*s)) ∧
      (1 < v q → ∃ R : Finset (ZMod q), R.card=v q ∧
        ∀ y ∈ R, (b:ZMod q)*y^(v q)=2*b+1)) →
    (∀ q r : ℕ, q.Prime → r.Prime → M=q*r →
      34 ≤ (q-1).gcd (r-1)/(2*p) ∧ (p=4*u+1 → u.Prime → p^2+p+1 ≤ q)) →
    (∀ l k : ℕ, l.Prime → Odd l → 0 < k → p=k*l+1 →
      let L := 2^(k+1)-1
      let P := ∏ q ∈ S, (1+2*(d q).gcd (2^k-1)*v q)
      P ≡ L [MOD l] ∧ ((¬ L.Prime ∧ P=L) ∨ L+2*l ≤ L^S.card * ∏ q ∈ S, v q)) → False

lemma double_fermat {p : ℕ} (hp : p.Prime) (po : Odd p) : 2*p ∣ 2^p-2 := by
  have h1 := Nat.ModEq.pow_card_sub_one_eq_one hp (Nat.coprime_two_left.mpr po)
  have h := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide : 0 < 2))).mp h1.symm
  rw [show 2^p-2=2*(2^(p-1)-1) by
    rw [Nat.mul_sub_left_distrib,← pow_succ',Nat.sub_add_cancel hp.pos,mul_one]]
  exact Nat.mul_dvd_mul_left 2 h

lemma restore_index {p a u : ℕ} (hp : p.Prime) (po : Odd p)
    (eq : p-1=2^a*u) (hu : u^(2^p-2) ≡ 1 [MOD 2^p-1]) :
    (p-1)^(2^p-2) ≡ 1 [MOD 2^p-1] := by
  have hm : 2^p ≡ 1 [MOD 2^p-1] := by
    symm
    rw [Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide : 0 < 2))]
  have pd : p ∣ 2^p-2 := (dvd_mul_left _ _).trans (double_fermat hp po)
  obtain ⟨c,hc⟩ := pd
  have ht : (2^a)^(2^p-2) ≡ 1 [MOD 2^p-1] := by
    rw [← pow_mul,hc,mul_left_comm,pow_mul]
    simpa only [one_pow] using hm.pow (a*c)
  rw [eq,mul_pow]
  simpa only [one_mul] using ht.mul hu

-- Check the initial range by iterated squaring in blocks of 64.
lemma orbit {k j : ℕ} (hk : 1 < k)
    (h : j ^ (2 ^ k - 2) ≡ 1 [MOD 2 ^ k - 1]) :
    let N := 2^k-1
    let f := fun r : ℕ => (r*r)%N
    (f^[64])^[k/64] (f^[k%64] j) = (j^2)%N := by
  intro N f
  have e (i : ℕ) : f^[i] j ≡ j^(2^i) [MOD N] := by
    induction i with
    | zero => simp [Nat.ModEq]
    | succ i ih =>
      rw [Function.iterate_succ_apply',pow_succ,pow_mul,pow_two]
      exact (Nat.mod_mod _ _).trans (ih.mul ih)
  have h4 : 4 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ k from hk)
  have z := h.mul_right (j^2)
  rw [← pow_add,Nat.sub_add_cancel (by omega : 2 ≤ 2^k),one_mul] at z
  have red : f^[k] j % N = f^[k] j := by
    have step : f^[k] j = f (f^[k-1] j) := by
      rw [← Function.iterate_succ_apply' f (k-1) j,show (k-1).succ=k by omega]
    rw [step]
    exact Nat.mod_mod _ _
  rw [←Function.iterate_mul,←Function.iterate_add_apply,Nat.div_add_mod]
  exact red.symm.trans ((e k).trans z)

set_option maxRecDepth 8192 in
lemma orbit_interval1 : ∀ u : Fin 475,
    let k := 301 + 4*u.val
    let j := k-1
    let N := 2^k-1
    let f := fun r : ℕ => (r*r)%N
    k ∣ 2^k-2 → (f^[64])^[k/64] (f^[k%64] j) = (j^2)%N → k=521 := by
  decide +kernel

set_option maxRecDepth 8192 in
lemma orbit_interval2 : ∀ u : Fin 140,
    let k := 2201 + 4*u.val
    let j := k-1
    let N := 2^k-1
    let f := fun r : ℕ => (r*r)%N
    k ∣ 2^k-2 → (f^[64])^[k/64] (f^[k%64] j) = (j^2)%N → k=2281 := by
  decide +kernel

set_option maxRecDepth 8192 in
lemma orbit_interval3 : ∀ u : Fin 140,
    let k := 2761 + 4*u.val
    let j := k-1
    let N := 2^k-1
    let f := fun r : ℕ => (r*r)%N
    k ∣ 2^k-2 → (f^[64])^[k/64] (f^[k%64] j) = (j^2)%N → k=3217 := by
  decide +kernel

set_option maxRecDepth 8192 in
lemma orbit_interval4 : ∀ u : Fin 140,
    let k := 3321 + 4*u.val
    let j := k-1
    let N := 2^k-1
    let f := fun r : ℕ => (r*r)%N
    k ∣ 2^k-2 → (f^[64])^[k/64] (f^[k%64] j) = (j^2)%N → False := by
  decide +kernel

set_option maxRecDepth 8192 in
lemma orbit_interval5 : ∀ u : Fin 136,
    let k := 3881 + 4*u.val
    let j := k-1
    let N := 2^k-1
    let f := fun r : ℕ => (r*r)%N
    k ∣ 2^k-2 → (f^[64])^[k/64] (f^[k%64] j) = (j^2)%N → k=4253 := by
  decide +kernel

set_option maxRecDepth 16384 in
lemma pass_prime {k : ℕ} (ok : k=521 ∨ k=2281 ∨ k=3217 ∨ k=4253) : (2^k-1).Prime := by
  rcases ok with rfl|rfl|rfl|rfl
  · exact lucas_lehmer_sufficiency 521 (by decide) (by unfold LucasLehmerTest; decide +kernel)
  · exact lucas_lehmer_sufficiency 2281 (by decide) (by unfold LucasLehmerTest; decide +kernel)
  · exact lucas_lehmer_sufficiency 3217 (by decide) (by unfold LucasLehmerTest; decide +kernel)
  · exact lucas_lehmer_sufficiency 4253 (by decide) (by unfold LucasLehmerTest; decide +kernel)

lemma initial_range {p : ℕ} (pl : 300 < p) (ph : p < 4425) (pm : p%4=1)
    (pd : p ∣ 2^p-2) (hj : (p-1)^(2^p-2) ≡ 1 [MOD 2^p-1]) : (2^p-1).Prime := by
  have step := orbit (by omega) hj
  apply pass_prime
  by_cases h0 : p < 2201
  · have u := orbit_interval1 ⟨(p-301)/4,by omega⟩
    simp only [show 301+4*((p-301)/4)=p by omega] at u
    have pass := u pd step
    exact .inl pass
  by_cases h1 : p < 2761
  · have u := orbit_interval2 ⟨(p-2201)/4,by omega⟩
    simp only [show 2201+4*((p-2201)/4)=p by omega] at u
    have pass := u pd step
    exact .inr (.inl pass)
  by_cases h2 : p < 3321
  · have u := orbit_interval3 ⟨(p-2761)/4,by omega⟩
    simp only [show 2761+4*((p-2761)/4)=p by omega] at u
    have pass := u pd step
    exact .inr (.inr (.inl pass))
  by_cases h3 : p < 3881
  · have u := orbit_interval4 ⟨(p-3321)/4,by omega⟩
    simp only [show 3321+4*((p-3321)/4)=p by omega] at u
    have pass := u pd step
    contradiction
  have u := orbit_interval5 ⟨(p-3881)/4,by omega⟩
  simp only [show 3881+4*((p-3881)/4)=p by omega] at u
  have pass := u pd step
  exact .inr (.inr (.inr pass))

lemma factors_one {z l : ℕ} (zp : 0 < z)
    (all : ∀ r : ℕ, r.Prime → r ∣ z → r ≡ 1 [MOD l]) : z ≡ 1 [MOD l] := by
  induction z using Nat.strong_induction_on with
  | h z ih =>
    by_cases h : z=1
    · rw [h]
    obtain ⟨r,hr,rd⟩ := Nat.exists_prime_and_dvd h
    obtain ⟨w,hw⟩ := rd
    have wp := Nat.pos_of_mul_pos_left (by omega : 0 < r*w)
    have low : w < z := by nlinarith [hr.one_lt]
    have e := ih w low wp (fun u pu ud => all u pu (by rw [hw]; exact dvd_mul_of_dvd_right ud _))
    have f := (all r hr ⟨w,hw⟩).mul e
    rwa [← hw,one_mul] at f

-- Outside X-1 each remaining prime has order l, so the quotient
-- is 1 modulo l. The exceptional prime l is handled separately.
lemma project_divisor {X l d : ℕ} (xl : 1 < X) (hl : l.Prime) (dp : 0 < d)
    (hd : d ∣ X^l-1) : d ≡ d.gcd (X-1) [MOD l] := by
  let _ : Fact l.Prime := ⟨hl⟩
  have xp : 1 ≤ X^l := Nat.one_le_pow _ _ (by omega)
  by_cases ld : l ∣ d
  · have a := (ZMod.natCast_eq_zero_iff _ _).mpr (ld.trans hd)
    rw [Nat.cast_sub xp,Nat.cast_pow,ZMod.pow_card,← Nat.cast_sub (by omega : 1 ≤ X)] at a
    exact (show d ≡ 0 [MOD l] from Nat.modEq_zero_iff_dvd.mpr ld).trans
      (Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_gcd ld ((ZMod.natCast_eq_zero_iff _ _).mp a))).symm
  let g := d.gcd (X-1)
  let W := ∑ i ∈ range l, X^i
  have gw : X^l-1=(X-1)*W := by
    have h := geom_sum_mul_add (X-1) l
    rw [Nat.sub_add_cancel (by omega : 1 ≤ X),mul_comm] at h
    exact Nat.sub_eq_of_eq_add h.symm
  have gd : g ∣ d := Nat.gcd_dvd_left _ _
  have ge : g ∣ X-1 := Nat.gcd_dvd_right _ _
  have gp : 0 < g := Nat.pos_of_dvd_of_pos gd dp
  have zW : d/g ∣ W := by
    apply (Nat.coprime_div_gcd_div_gcd gp).dvd_of_dvd_mul_left
    apply Nat.dvd_of_mul_dvd_mul_left gp
    change g*(d/g) ∣ g*((X-1)/g*W)
    rw [Nat.mul_div_cancel' gd,←mul_assoc,Nat.mul_div_cancel' ge,←gw]
    exact hd
  have zz : d/g ≡ 1 [MOD l] := by
    apply factors_one (Nat.div_pos (Nat.le_of_dvd dp gd) gp)
    intro r hr rd
    let _ : Fact r.Prime := ⟨hr⟩
    have rw0 := rd.trans zW
    have rx := rw0.trans (dvd_mul_left W (X-1))
    rw [← gw] at rx
    have xr := (ZMod.natCast_eq_zero_iff _ _).mpr rx
    rw [Nat.cast_sub xp,Nat.cast_pow,Nat.cast_one,sub_eq_zero] at xr
    have one : (X : ZMod r) ≠ 1 := by
      intro e
      have a := (ZMod.natCast_eq_zero_iff _ _).mpr rw0
      simp [W,e] at a
      have re := (Nat.prime_dvd_prime_iff_eq hr hl).mp ((ZMod.natCast_eq_zero_iff l r).mp a)
      exact ld (re ▸ (rd.trans (Nat.div_dvd_of_dvd gd)))
    have xn : (X:ZMod r) ≠ 0 := by
      intro e
      rw [e,zero_pow hl.ne_zero] at xr
      exact zero_ne_one xr
    have rr := ZMod.orderOf_dvd_card_sub_one xn
    rw [orderOf_eq_prime xr one] at rr
    exact ((Nat.modEq_iff_dvd' hr.pos).mpr rr).symm
  have endpt := zz.mul_left g
  rwa [Nat.mul_div_cancel' gd,mul_one] at endpt

lemma mersenne_projection {p l k : ℕ} (hl : l.Prime) (eq : p=k*l+1) :
    2^p-1 ≡ 2^(k+1)-1 [MOD l] := by
  let _ : Fact l.Prime := ⟨hl⟩
  rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_sub (Nat.one_le_pow p 2 (by decide)),
    Nat.cast_sub (Nat.one_le_pow (k+1) 2 (by decide)),Nat.cast_pow,Nat.cast_pow,eq,
    pow_succ,pow_succ,pow_mul,ZMod.pow_card]

lemma lifted_projection {p l k : ℕ} (hl : l.Prime) (kp : 0 < k) (eq : p=k*l+1)
    (sq : Squarefree (2^p-1))
    (d v : ℕ → ℕ) (fact : ∀ q ∈ (2^p-1).primeFactors,
      0 < d q ∧ d q ∣ 2^(p-1)-1 ∧ q=1+2*p*d q*v q) :
    (∏ q ∈ (2^p-1).primeFactors, (1+2*((d q).gcd (2^k-1))*v q)) ≡ 2^(k+1)-1 [MOD l] := by
  have pm : p ≡ 1 [MOD l] := by
    rw [eq,Nat.ModEq, Nat.add_mod, Nat.mul_mod_left, zero_add,Nat.mod_mod]
  refine Nat.ModEq.trans ?_ (mersenne_projection hl eq)
  conv_rhs => rw [←Nat.prod_primeFactors_of_squarefree sq]
  apply Nat.ModEq.prod
  intro q m
  obtain ⟨a,b,c⟩ := fact q m
  rw [eq,Nat.add_sub_cancel,pow_mul] at b
  have dx := project_divisor (Nat.one_lt_pow kp.ne' (by decide : 1 < 2)) hl a b
  have proj := (((pm.mul_left 2).mul dx).mul_right (v q)).add_left 1
  rw [← c,mul_one] at proj
  exact proj.symm

lemma at_least_two {M : ℕ} (lo : 1 < M) (sq : Squarefree M)
    (bad : ¬ M.Prime) : 2 ≤ M.primeFactors.card := by
  by_contra! h
  obtain ⟨q,pq,d⟩ := Nat.exists_prime_and_dvd lo.ne'
  have mem := Nat.mem_primeFactors.mpr ⟨pq,d,by omega⟩
  have pos := Finset.card_pos.mpr (show M.primeFactors.Nonempty from ⟨q,mem⟩)
  obtain ⟨r,hr⟩ := card_eq_one.mp (by omega : M.primeFactors.card=1)
  have u := Nat.prod_primeFactors_of_squarefree sq
  rw [hr,prod_singleton] at u
  have mr : r ∈ M.primeFactors := by rw [hr]; simp
  exact bad (u ▸ Nat.prime_of_mem_primeFactors mr)

lemma product_composite {S : Finset ℕ} {f : ℕ → ℕ} (two : 2 ≤ S.card)
    (big : ∀ q ∈ S, 1 < f q) : ¬ (∏ q ∈ S, f q).Prime := by
  obtain ⟨q,m⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  intro h
  have eq := ((Nat.dvd_prime h).mp (dvd_prod_of_mem f m)).resolve_left (big q m).ne'
  have lt : f q < ∏ q ∈ S, f q := by
    have e := card_erase_of_mem m
    have a : 2^(S.erase q).card ≤ ∏ x ∈ S.erase q, f x := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod' (fun x mx => big x (mem_of_mem_erase mx))
    have b := (Nat.one_lt_pow (show (S.erase q).card ≠ 0 by omega) (by decide : 1 < 2)).trans_le a
    rw [← prod_erase_mul S f m]
    exact lt_mul_of_one_lt_left (by have := big q m; omega) b
  exact lt.ne eq

lemma projection_gap {l L : ℕ} {S : Finset ℕ} {f v : ℕ → ℕ} (two : 2 ≤ S.card)
    (lo : 1 < L) (ol : Odd L) (lc : Odd l)
    (fv : ∀ x ∈ S, 1 < f x ∧ Odd (f x) ∧ f x ≤ L*v x)
    (z : (∏ q ∈ S, f q) ≡ L [MOD l]) (ne : (∏ q ∈ S, f q) ≠ L) :
    L+2*l ≤ L^S.card * ∏ q ∈ S, v q := by
  have bound : (∏ q ∈ S, f q) ≤ L^S.card * ∏ q ∈ S, v q := by
    rw [←Finset.prod_const,← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod' (fun x m => (fv x m).2.2)
  have z2 : (∏ q ∈ S, f q) ≡ L [MOD 2] := by
    have u : (∏ q ∈ S, f q) ≡ ∏ _q ∈ S, 1 [MOD 2] :=
      Nat.ModEq.prod (fun q m => show f q ≡ 1 [MOD 2] from Nat.odd_iff.mp (fv q m).2.1)
    rw [prod_const,one_pow] at u
    exact u.trans (show L ≡ 1 [MOD 2] from Nat.odd_iff.mp ol).symm
  have zz := (Nat.modEq_and_modEq_iff_modEq_mul (Nat.coprime_two_left.mpr lc)).mp ⟨z2,z⟩
  rcases lt_or_gt_of_ne ne with h|h
  · have le := Nat.le_of_dvd (by omega : 0 < L-∏ q ∈ S, f q) ((Nat.modEq_iff_dvd' h.le).mp zz)
    have vpos : 0 < ∏ q ∈ S, v q := by
      apply Finset.prod_pos
      intro q m
      have hx := fv q m
      exact Nat.pos_of_mul_pos_left ((show 0 < f q by omega).trans_le hx.2.2)
    have high := (Nat.pow_le_pow_right (by omega : 0 < L) two).trans
      (Nat.le_mul_of_pos_right (L^S.card) vpos)
    have twice : 2*L ≤ L^2 := by nlinarith
    omega
  have le := Nat.le_of_dvd (by omega : 0 < (∏ q ∈ S, f q)-L) ((Nat.modEq_iff_dvd' h.le).mp zz.symm)
  omega

-- Project every factor simultaneously. Parity gives a gap of 2*l
-- unless the product is exactly the smaller Mersenne number.
lemma projection_alternative {p l k : ℕ} (hl : l.Prime) (ol : Odd l)
    (kp : 0 < k) (eq : p=k*l+1) (sq : Squarefree (2^p-1))
    (bad : ¬ (2^p-1).Prime)
    (d v : ℕ → ℕ) (fact : ∀ q ∈ (2^p-1).primeFactors,
      0 < d q ∧ d q ∣ 2^(p-1)-1 ∧ q=1+2*p*d q*v q) :
    let S := (2^p-1).primeFactors
    let L := 2^(k+1)-1
    let f := fun q => 1+2*((d q).gcd (2^k-1))*v q
    (∏ q ∈ S, f q) ≡ L [MOD l] ∧
    ((¬L.Prime ∧ (∏ q ∈ S, f q)=L) ∨ L+2*l ≤ L^S.card * ∏ q ∈ S, v q) := by
  intro S L f
  have z := lifted_projection hl kp eq sq d v fact
  have pl : 2 ≤ p := by nlinarith [hl.two_le]
  have big : 4 ≤ 2^p := Nat.pow_le_pow_right (by decide : 0 < 2) pl
  have two := at_least_two (by omega) sq bad
  have xp := Nat.one_lt_pow kp.ne' (by decide : 1 < 2)
  have e : L = 1+2*(2^k-1) := by unfold L; rw [pow_succ]; omega
  have fv : ∀ q ∈ S, 1 < f q ∧ Odd (f q) ∧ f q ≤ L*v q := by
    intro q m
    obtain ⟨a,_,c⟩ := fact q m
    have ql := (Nat.prime_of_mem_primeFactors m).one_lt
    have vp := Nat.pos_of_mul_pos_left (show 0 < 2*p*d q*v q by omega)
    have gp := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left (d q) (2^k-1)) a
    have le := Nat.le_of_dvd (by omega : 0 < 2^k-1) (Nat.gcd_dvd_right (d q) _)
    have h := Nat.mul_le_mul_right (v q) le
    have t := Nat.mul_pos gp vp
    unfold f
    rw [e]
    exact ⟨by nlinarith,⟨((d q).gcd (2^k-1))*v q,by ring⟩,by nlinarith⟩
  refine ⟨z,?_⟩
  by_cases h : (∏ q ∈ S, f q)=L
  · exact .inl ⟨h ▸ product_composite two (fun q m => (fv q m).1),h⟩
  exact .inr (projection_gap two (by omega) ⟨2^k-1,by omega⟩ ol fv z h)

lemma classify_factor {p q b : ℕ} (hp : p.Prime) (pl : 300 < p) (hq : q.Prime)
    (qb : q=1+2*p*b) (bp : 0 < b) :
    let y := 1+2*b.gcd 15
    (y=3 ∧ q%3=2 ∧ q%5≠1) ∨ (y=7 ∧ q%3=1 ∧ q%5≠1) ∨
    (y=11 ∧ q%3=2 ∧ q%5=1) ∨ (y=31 ∧ q%3=1 ∧ q%5=1) := by
  intro y
  have ql : 5 < q := by nlinarith
  have q3 : ¬ 3 ∣ q := by intro e; have := hq.eq_one_or_self_of_dvd 3 e; omega
  have pin (r : ℕ) (hr : r.Prime) (h : 2 < r) (h15 : r ∣ 15) :
      q%r=1 ↔ r ∣ b.gcd 15 := by
    have rp : r ≤ 15 := Nat.le_of_dvd (by decide) h15
    have np : ¬r ∣ p := by intro y; have := hp.eq_one_or_self_of_dvd r y; omega
    have nr : ¬r ∣ 2 := fun t => h.not_ge (Nat.le_of_dvd (by decide) t)
    have n := mt hr.dvd_mul.mp (not_or_intro nr np)
    have c : q%r=1 ↔ r ∣ q-1 := by
      rw [← Nat.modEq_iff_dvd' hq.pos]
      change q%r=1 ↔ 1%r=q%r
      rw [Nat.mod_eq_of_lt (by omega : 1 < r),eq_comm]
    rw [c,qb,Nat.add_sub_cancel_left]
    exact ⟨fun t => Nat.dvd_gcd ((hr.dvd_mul.mp t).resolve_left n) h15,
      fun t => dvd_mul_of_dvd_right (t.trans (Nat.gcd_dvd_left _ _)) _⟩
  have m3 := pin 3 Nat.prime_three (by decide) (by decide)
  have m5 := pin 5 (by decide) (by decide) (by decide)
  have g := Nat.gcd_dvd_right b 15
  have gp := Nat.pos_of_dvd_of_pos g (by decide)
  have hi := Nat.le_of_dvd (by decide) g
  unfold y
  interval_cases b.gcd 15 <;> norm_num at * <;> omega

lemma count_classes {S : Finset ℕ} {f : ℕ → ℕ}
    (types : ∀ q ∈ S,
      (f q=3 ∧ q%3=2 ∧ q%5≠1) ∨ (f q=7 ∧ q%3=1 ∧ q%5≠1) ∨
      (f q=11 ∧ q%3=2 ∧ q%5=1) ∨ (f q=31 ∧ q%3=1 ∧ q%5=1)) :
    ∃ a b c d : ℕ, S.card=a+b+c+d ∧ (∏ q ∈ S, f q)=3^a*7^b*11^c*31^d ∧
      (∏ q ∈ S, q) ≡ 2^(a+c) [MOD 3] ∧
      (a+b=0 → (∏ q ∈ S, q)%5=1) ∧ (a+b=1 → (∏ q ∈ S, q)%5≠1) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,0,0,0,by simp [Nat.ModEq]⟩
  | @insert q T ne ih =>
    obtain ⟨a,b,c,d,e,p,m,x,y⟩ := ih (fun z mz => types z (mem_insert_of_mem mz))
    rw [card_insert_of_notMem ne,prod_insert ne,prod_insert ne]
    have inc (t : ℕ) (te : t=a+b+1) (h : q%5≠1) :
        (t=0 → (q*∏ z ∈ T, z)%5=1) ∧ (t=1 → (q*∏ z ∈ T, z)%5≠1) := by
      refine ⟨by omega,?_⟩
      intro one
      rwa [Nat.mul_mod,x (by omega),mul_one,Nat.mod_mod]
    have same (h : q%5=1) :
        (a+b=0 → (q*∏ z ∈ T, z)%5=1) ∧ (a+b=1 → (q*∏ z ∈ T, z)%5≠1) := by
      rw [Nat.mul_mod,h,one_mul,Nat.mod_mod]
      exact ⟨x,y⟩
    have raised (h : q%3=2) : (q*∏ z ∈ T, z) ≡ 2^(a+c+1) [MOD 3] := by
      rw [pow_succ']
      exact (show q ≡ 2 [MOD 3] from h).mul m
    have stable (h : q%3=1) : (q*∏ z ∈ T, z) ≡ 2^(a+c) [MOD 3] := by
      simpa only [one_mul] using (show q ≡ 1 [MOD 3] from h).mul m
    rcases types q (mem_insert_self q T) with ⟨h,j,k⟩|⟨h,j,k⟩|⟨h,j,k⟩|⟨h,j,k⟩
    · refine ⟨a+1,b,c,d,by omega,?_,?_,inc _ (by omega) k⟩
      · rw [h,p,pow_succ]; ring
      rw [show a+1+c=a+c+1 by omega]
      exact raised j
    · refine ⟨a,b+1,c,d,by omega,?_,stable j,inc _ (by omega) k⟩
      rw [h,p,pow_succ]; ring
    · refine ⟨a,b,c+1,d,by omega,?_,raised j,same k⟩
      rw [h,p,pow_succ]; ring
    refine ⟨a,b,c,d+1,by omega,?_,stable j,same k⟩
    rw [h,p,pow_succ]; ring

lemma odd_factor_card {p : ℕ} (pl : 300 < p) (sq : Squarefree (2^p-1))
    (univ : ∀ q ∈ (2^p-1).primeFactors, q-1 ∣ 2^p-2)
    (sign : ∀ q ∈ (2^p-1).primeFactors, q%8=1 ∨ q%8=7) :
    (2^p-1).primeFactors.card%2=1 := by
  have dl : 8 ∣ 2^p := pow_dvd_pow 2 (show 3 ≤ p by omega)
  have hl : 8 ≤ 2^p := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ p)
  let S := (2^p-1).primeFactors
  have ones : ∀ q ∈ S, q ≡ 7 [MOD 8] := by
    intro q m
    rcases sign q m with a|a
    · have g := (show 8 ∣ q-1 by omega).trans (univ q m)
      omega
    exact a
  have mod8 : (∏ q ∈ S, q) ≡ (∏ _ ∈ S, 7) [MOD 8] := Nat.ModEq.prod ones
  rw [Nat.prod_primeFactors_of_squarefree sq,prod_const] at mod8
  by_contra! e
  have odd := (by decide : 7^2 ≡ 1 [MOD 8]).pow (S.card/2)
  rw [←pow_mul,one_pow,show 2*(S.card/2)=S.card by unfold S; omega] at odd
  have t : (2^p-1)%8=1 := mod8.trans odd
  omega

lemma in_product {p : ℕ} (hp : p.Prime) {L : List ℕ}
    (pd : p ∣ L.prod) : ∃ x ∈ L, p ∣ x := by
  induction L with
  | nil => exact False.elim (hp.not_dvd_one (by simpa using pd))
  | cons x t ih =>
    rw [List.prod_cons] at pd
    rcases hp.dvd_mul.mp pd with a|a
    · exact ⟨x,by simp,a⟩
    obtain ⟨y,hy,h⟩ := ih a
    exact ⟨y,by simp [hy],h⟩

set_option maxRecDepth 4096 in
-- For 3, 5 or 7 factors, group by gcd with 15. The product of the
-- listed primes, raised to 11, covers every nonzero difference.
-- Divisibility tests then leave only four possible exponents.
lemma projection_table {p u a b c d : ℕ} (pp : p.Prime) (pl : 4425 ≤ p)
    (eq : p=4*u+1) (hu : u.Prime)
    (size : a+b+c+d=3 ∨ a+b+c+d=5 ∨ a+b+c+d=7)
    (par : (a+c)%2=0) (five : a+b≠1)
    (con : 3^a*7^b*11^c*31^d ≡ 31 [MOD u]) :
    p=4493 ∨ p=8573 ∨ p=13037 ∨ p=13877 := by
  let L : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,43,47,53,59,61,67,73,83,89,101,103,107,109,127,131,139,151,163,167,179,181,191,197,199,233,269,271,317,331,337,349,443,467,619,659,661,881,1123,1193,1213,1277,1367,1907,2143,2521,3259,3391,3469,4001,5981,6701,10831,34313,35677,46687,84551]
  let K : ℕ := 2801365892403810548334605833219954508548833209047546262391848125653327235708227273744742936827633177621196516989351393600209099870633756458420164661051522986026660670
  have cover : ∀ z : Fin 256, ∀ n ∈ ([3,5,7] : List ℕ),
      let t := 2*(z.val/64)
      let i := z.val%8
      let j := (z.val/8)%8
      let y := 3^i*7^j*11^(t-i)*31^(n-(t+j))
      i ≤ t → t+j ≤ n → i+j ≠ 1 → (y-31+(31-y)) ∣ K^11 := by
    unfold K
    decide +kernel
  have table : ∀ r ∈ L, 1106 ≤ r →
      r ≤ 84551 ∧ (∀ j : Fin 77, j.val ∣ r → j.val=1) ∧
      ((3 ∣ 4*r+1 ∨ 5 ∣ 4*r+1 ∨ 7 ∣ 4*r+1 ∨ 23 ∣ 4*r+1 ∨ 43 ∣ 4*r+1) ∨
      (4*r+1=4493 ∨ 4*r+1=8573 ∨ 4*r+1=13037 ∨ 4*r+1=13877)) := by
    unfold L
    decide +kernel
  have sub : (3^a*7^b*11^c*31^d-31+(31-3^a*7^b*11^c*31^d)) ∣ K^11 := by
    let z := 64*((a+c)/2)+8*b+a
    have h := cover ⟨z,by unfold z; omega⟩ (a+b+c+d) (by simpa using size)
    dsimp only at h
    rw [show 2*(z/64)=a+c by unfold z; omega,show z%8=a by unfold z; omega,
      show z/8%8=b by
        rw [show z/8=b+8*((a+c)/2) by unfold z; omega,Nat.add_mul_mod_self_left]
        exact Nat.mod_eq_of_lt (by omega),show a+c-a=c by omega,
      show a+b+c+d-(a+c+b)=d by omega] at h
    exact h (by omega) (by omega) five
  have dv : u ∣ 3^a*7^b*11^c*31^d-31+(31-3^a*7^b*11^c*31^d) := by
    rcases le_total (3^a*7^b*11^c*31^d) 31 with e|e
    · rw [Nat.sub_eq_zero_of_le e,zero_add]
      exact (Nat.modEq_iff_dvd' e).mp con
    rw [Nat.sub_eq_zero_of_le e,add_zero]
    exact (Nat.modEq_iff_dvd' e).mp con.symm
  have kd := hu.dvd_of_dvd_pow (dv.trans sub)
  obtain ⟨r,m,dv⟩ := in_product (L:=L) hu
    (by rw [show L.prod=K by unfold L K; decide +kernel]; exact kd)
  have rp : 0 < r := by
    have pos : ∀ x ∈ L, 0 < x := by unfold L; decide +kernel
    exact pos r m
  have lo := Nat.le_of_dvd rp dv
  obtain ⟨upper,check,options⟩ := table r m (by omega)
  obtain ⟨j,hj⟩ := dv
  have jlow : j < 77 := by nlinarith [show 1106 ≤ u by omega]
  have one : j=1 := check ⟨j,jlow⟩ (by change j ∣ r; rw [hj]; exact dvd_mul_left _ _)
  rw [one,mul_one] at hj
  subst r
  rw [←eq] at options
  rcases options with reject|pass
  · rcases reject with x|x|x|x|x <;>
      (have := pp.eq_one_or_self_of_dvd _ x; omega)
  exact pass

set_option maxRecDepth 32768 in
lemma excluded_exponents {p : ℕ} (hj : (p-1)^(2^p-2) ≡ 1 [MOD 2^p-1])
    (bad : p=4493 ∨ p=8573 ∨ p=13037 ∨ p=13877) : False := by
  have lower : 1 < p := by omega
  have t := orbit lower hj
  have no : ∀ z : Fin 4,
      let k := ([4493,8573,13037,13877] : List ℕ)[z.val]'(by simp)
      let N := 2^k-1
      let f := fun r : ℕ => (r*r)%N
      (f^[64])^[k/64] (f^[k%64] (k-1)) ≠ ((k-1)^2)%N := by decide +kernel
  rcases bad with rfl | rfl | rfl | rfl
  · exact no 0 t
  · exact no 1 t
  · exact no 2 t
  · exact no 3 t

lemma universal_nine {p u : ℕ} (pl : 4425 ≤ p) (pp : p.Prime) (up : u.Prime)
    (eq : p=4*u+1) (sq : Squarefree (2^p-1)) (bad : ¬ (2^p-1).Prime)
    (hj : (p-1)^(2^p-2) ≡ 1 [MOD 2^p-1])
    (fq : ∀ q ∈ (2^p-1).primeFactors, 2*p ∣ q-1 ∧ (q%8=1 ∨ q%8=7))
    (univ : ∀ q ∈ (2^p-1).primeFactors, q-1 ∣ 2^p-2) :
    9 ≤ (2^p-1).primeFactors.card := by
  let S := (2^p-1).primeFactors
  let d := fun q : ℕ => (q-1)/(2*p)
  let f := fun q : ℕ => 1+2*(d q).gcd 15
  have big : 4 ≤ 2^p := Nat.pow_le_pow_right (by decide : 0 < 2) pp.two_le
  have n := at_least_two (by omega) sq bad
  have odd := odd_factor_card (by omega) sq univ (fun q m => (fq q m).2)
  have facts (q : ℕ) (m : q ∈ S) :
      0 < d q ∧ d q ∣ 2^(p-1)-1 ∧ q=1+2*p*d q := by
    have pq := Nat.prime_of_mem_primeFactors m
    have ql := pq.one_lt
    have e : 2*p*d q=q-1 := Nat.mul_div_cancel' (fq q m).1
    have ppd := Nat.pos_of_mul_pos_left (by omega : 0 < 2*p*d q)
    refine ⟨ppd,?_,by omega⟩
    have h := univ q m
    have e2 : 2^p-2=2*(2^(p-1)-1) := by
      rw [Nat.mul_sub, ←pow_succ',Nat.sub_add_cancel pp.pos,mul_one]
    rw [← e,mul_assoc,e2] at h
    exact (dvd_mul_left _ _).trans (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) h)
  have z : (∏ q ∈ S, f q) ≡ 31 [MOD u] := by
    have h := lifted_projection up (by decide : 0 < 4) eq sq d (fun _ => 1) (by
      intro q m
      simpa using facts q m)
    simp only [mul_one] at h
    exact h
  obtain ⟨a,b,c,r,card,prod,three,_,five⟩ := count_classes (S:=S) (f:=f) (by
    intro q m
    exact classify_factor pp (by omega) (Nat.prime_of_mem_primeFactors m)
      (facts q m).2.2 (facts q m).1)
  rw [prod] at z
  rw [Nat.prod_primeFactors_of_squarefree sq] at three five
  have m5 : 2^p ≡ 2 [MOD 5] := by
    have h := ((by decide : 2^4 ≡ 1 [MOD 5]).pow u).mul_right 2
    rwa [← pow_mul,←pow_succ,←eq,one_pow,one_mul] at h
  have m3 : 2^p ≡ 2 [MOD 3] := by
    have h := ((by decide : 2^4 ≡ 1 [MOD 3]).pow u).mul_right 2
    rwa [← pow_mul,←pow_succ,←eq,one_pow,one_mul] at h
  have par : (a+c)%2=0 := by
    by_contra! no
    have v := ((by decide : 2^2 ≡ 1 [MOD 3]).pow ((a+c)/2)).mul_right 2
    rw [←pow_mul,←pow_succ,show 2*((a+c)/2)+1=a+c by omega,one_pow,one_mul] at v
    have t : (2^p-1)%3=2 := three.trans v
    have m : 2^p%3=2 := m3
    omega
  have ng : a+b ≠ 1 := by
    intro e
    have h : 2^p%5=2 := m5
    exact five e (by omega)
  by_contra! bound
  have size : a+b+c+r=3 ∨ a+b+c+r=5 ∨ a+b+c+r=7 := by unfold S at card; omega
  exact excluded_exponents hj (projection_table pp pl eq up size par ng z)

lemma quarter_divides {k q : ℕ} (hk : 1 < k) (hq : q%8 = 1) :
    4*((q-1).gcd (2^k-2)) ∣ q-1 := by
  let g := (q-1).gcd (2^k-2)
  have h2 : 4 ∣ 2^k := pow_dvd_pow 2 (show 2 ≤ k from hk)
  have h8 : 8 ∣ q-1 := by omega
  have h4 : ¬4 ∣ g := by
    intro e
    have d : 4 ∣ 2^k-2 := e.trans (Nat.gcd_dvd_right _ _)
    have ht : 4 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ k from hk)
    omega
  obtain ⟨w,hw⟩ := (show g ∣ q-1 from Nat.gcd_dvd_left _ _)
  have hw4 : 4 ∣ w := by
    rw [hw] at h8
    have z := Nat.mod_eq_zero_of_dvd h8
    rw [Nat.mul_mod] at z
    have hg : g%8 ≠ 0 ∧ g%8 ≠ 4 := by omega
    have hb := Nat.mod_lt g (by decide : 0 < 8)
    interval_cases g%8 <;> omega
  obtain ⟨t,ht⟩ := hw4
  refine ⟨t,?_⟩
  change q-1 = 4*g*t
  rw [hw,ht]
  ring

lemma quartic {p q x : ℕ} (hp : p.Prime) (hq : q.Prime)
    (q1 : q%8=1) (qd : q ∣ 2^p-1) (xg : x^(2^p-2) ≡ 1 [MOD 2^p-1]) :
    (x:ZMod q)^((q-1)/4)=1 := by
  let _ : Fact q.Prime := ⟨hq⟩
  have xq := xg.of_dvd qd
  rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one] at xq
  have high : 4 ≤ 2^p := Nat.pow_le_pow_right (by decide : 0 < 2) hp.two_le
  have nz : (x:ZMod q) ≠ 0 := by
    intro e
    rw [e,zero_pow (by omega : 2^p-2 ≠ 0)] at xq
    exact zero_ne_one xq
  have d := Nat.dvd_gcd (ZMod.orderOf_dvd_card_sub_one nz) (orderOf_dvd_iff_pow_eq_one.mpr xq)
  exact orderOf_dvd_iff_pow_eq_one.mp (d.trans (Nat.dvd_div_of_mul_dvd (quarter_divides hp.one_lt q1)))

lemma flip_residue {q r : ℕ} (hq : q.Prime) (hr : r.Prime)
    (qm : q%4=1) (nr : r ≠ 2) (z : (r:ZMod q)^(q/2)=1) :
    (q:ZMod r)^(r/2)=1 := by
  let _ : Fact q.Prime := ⟨hq⟩
  let _ : Fact r.Prime := ⟨hr⟩
  have c : (r : ZMod q) ≠ 0 := by
    intro e
    rw [e,zero_pow (by have := hq.two_le; omega : q/2 ≠ 0)] at z
    exact zero_ne_one z
  have e : legendreSym q (r:ℤ)=1 := by
    rw [legendreSym.eq_one_iff _ (by simpa using c)]
    simpa using (ZMod.euler_criterion q c).mpr z
  rw [← legendreSym.quadratic_reciprocity_one_mod_four qm nr] at e
  have t := legendreSym.eq_pow r q
  rw [e, Int.cast_one, Int.cast_natCast] at t
  exact t.symm

-- For q=8p+1 use -8(p-1)=9 modulo q and quadratic reciprocity at 3.
lemma no_eight {p q : ℕ} (hp : p.Prime) (pl : 300 < p)
    (hj : (p-1)^(2^p-2) ≡ 1 [MOD 2^p-1])
    (hq : q.Prime) (qd : q ∣ 2^p-1) : q ≠ 8*p+1 := by
  intro eq
  let _ : Fact q.Prime := ⟨hq⟩
  have hu := quartic hp hq (by omega) qd hj
  rw [show (q-1)/4=2*p by omega] at hu
  have g := (ZMod.natCast_eq_zero_iff _ _).mpr qd
  rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide : 0 < 2)),Nat.cast_pow,
    Nat.cast_ofNat,Nat.cast_one,sub_eq_zero] at g
  have ep : (2^3 : ZMod q)^(2*p)=1 := by
    rw [← pow_mul,show 3*(2*p)=p*6 by ring,pow_mul,g,one_pow]
  have qz := (ZMod.natCast_eq_zero_iff q q).mpr (dvd_refl q)
  rw [eq,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] at qz
  have y : (3:ZMod q)^2 = -(2^3 * ((p-1:ℕ):ZMod q)) := by
    rw [Nat.cast_sub hp.pos,Nat.cast_one]
    subst q
    linear_combination qz
  have f : ((3:ℕ) : ZMod q)^(q/2)=1 := by
    rw [Nat.cast_ofNat,show q/2=2*(2*p) by omega,pow_mul,y,
      (show Even (2*p) by exact ⟨p,by omega⟩).neg_pow,mul_pow,ep,hu,mul_one]
  have v := flip_residue hq Nat.prime_three (by omega) (by decide) f
  rw [show 3/2=1 by decide,pow_one] at v
  have v1 := congrArg ZMod.val v
  rw [ZMod.val_natCast,ZMod.val_one] at v1
  have pt : 3 ∣ p := by omega
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp pt
  omega

lemma power_roots {q g v : ℕ} (hq : q.Prime) (e : q-1=g*v)
    {x : ZMod q} (h : x^g=1) :
    ∃ R : Finset (ZMod q), R.card=v ∧ ∀ y ∈ R, y^v=x := by
  let _ : Fact q.Prime := ⟨hq⟩
  have qp := hq.one_lt
  have gv : 0 < g*v := by omega
  have gp := Nat.pos_of_mul_pos_right gv
  let _ : NeZero g := ⟨gp.ne'⟩
  obtain ⟨y,hy⟩ := IsCyclic.exists_ofOrder_eq_natCard (α:=(ZMod q)ˣ)
  rw [Nat.card_eq_fintype_card,ZMod.card_units] at hy
  let z : ZMod q := y
  have gen : IsPrimitiveRoot z (q-1) := by
    constructor
    · have f := congrArg Units.val (pow_orderOf_eq_one y)
      rw [hy,Units.val_pow_eq_pow_val] at f
      exact f
    intro n hn
    rw [← hy,orderOf_dvd_iff_pow_eq_one]
    exact Units.ext ((Units.val_pow_eq_pow_val y n).trans hn)
  have ggen := gen.pow (by omega) (e.trans (mul_comm _ _))
  have vgen := gen.pow (by omega) e
  obtain ⟨a,_,ha⟩ := ggen.eq_pow_of_pow_eq_one h
  have nz : z^a ≠ 0 := pow_ne_zero _ y.ne_zero
  let f := fun i : ℕ => z^a * (z^g)^i
  refine ⟨(range v).image f,?_,?_⟩
  · rw [Finset.card_image_of_injOn,card_range]
    intro i mi j mj he
    exact vgen.pow_inj (mem_range.mp mi) (mem_range.mp mj) (mul_left_cancel₀ nz he)
  intro b mb
  obtain ⟨i,_,rfl⟩ := mem_image.mp mb
  unfold f
  rw [mul_pow,←pow_mul,mul_comm a,pow_mul,ha,←pow_mul,mul_comm i,pow_mul,
    vgen.pow_eq_one,one_pow,mul_one]

lemma local_parameters {p q : ℕ} (hp : p.Prime) (po : Odd p)
    (hq : q.Prime) (fq : 2*p ∣ q-1) :
    let g := (q-1).gcd (2^p-2)
    let d := g/(2*p)
    let v := (q-1)/g
    0 < d ∧ d ∣ 2^(p-1)-1 ∧ q=1+2*p*d*v ∧
    0 < v ∧ (v=1 ↔ q-1 ∣ 2^p-2) ∧ (q%8=1 → 4 ∣ v) := by
  intro g d v
  have ql := hq.one_lt
  have qd' : g ∣ q-1 := Nat.gcd_dvd_left _ _
  have gp := Nat.pos_of_dvd_of_pos qd' (by omega)
  have div : 2*p ∣ g := Nat.dvd_gcd fq (double_fermat hp po)
  have ge : 2*p*d=g := Nat.mul_div_cancel' div
  have qe : g*v=q-1 := Nat.mul_div_cancel' qd'
  have dp := Nat.pos_of_mul_pos_left (show 0 < 2*p*d by omega)
  have vp := Nat.pos_of_mul_pos_left (by omega : 0 < g*v)
  refine ⟨dp,?_,by rw [ge,qe]; omega,vp,?_,?_⟩
  · have h : g ∣ 2^p-2 := Nat.gcd_dvd_right _ _
    have e : 2^p-2=2*(2^(p-1)-1) := by
      rw [Nat.mul_sub, ←pow_succ',Nat.sub_add_cancel hp.pos,mul_one]
    rw [← ge,mul_assoc,e] at h
    exact (dvd_mul_left _ _).trans (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) h)
  · constructor
    · intro h
      rw [h,mul_one] at qe
      rw [← qe]
      exact Nat.gcd_dvd_right _ _
    intro h
    have f : q-1 ∣ g := Nat.dvd_gcd (dvd_refl _) h
    have eq := Nat.dvd_antisymm f qd'
    exact Nat.eq_of_mul_eq_mul_left gp (by rw [qe,mul_one,eq])
  · intro h
    have d4 : 4*g ∣ q-1 := quarter_divides hp.one_lt h
    rw [← qe,mul_comm 4] at d4
    exact Nat.dvd_of_mul_dvd_mul_left gp d4

lemma low_layer {a u r : ℕ} (hr : r.Prime) (rm : r%4=3)
    (hd : r ∣ 2^(2^a*u)-1) : r ∣ 4^u-1 := by
  let _ : Fact r.Prime := ⟨hr⟩
  have x := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide : 0 < 2)),Nat.cast_pow,
    Nat.cast_ofNat,Nat.cast_one,sub_eq_zero,mul_comm (2^a),pow_mul] at x
  have red (n : ℕ) (y : ZMod r) : y^(2^n)=1 → y^2=1 := by
    induction n with
    | zero =>
      intro e
      simp only [pow_zero,pow_one] at e
      rw [e,one_pow]
    | succ n ih =>
      intro eq
      rw [pow_succ,pow_mul,sq_eq_one_iff] at eq
      rcases eq with e|e
      · exact ih e
      cases n with
      | zero => simp at e; rw [e]; norm_num
      | succ m =>
        rw [pow_succ,pow_mul] at e
        have sq : IsSquare (-1:ZMod r) := (isSquare_iff_exists_sq _).mpr ⟨_,e.symm⟩
        exact False.elim ((ZMod.exists_sq_eq_neg_one_iff.mp sq) rm)
  have y := red _ _ x
  rw [←pow_mul,mul_comm u,pow_mul] at y
  rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub (Nat.one_le_pow _ _ (by decide : 0 < 4)),
    Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,sub_eq_zero]
  norm_num at y
  exact y

lemma witness_three {d : ℕ} (hm : d%4=3) :
    ∃ r : ℕ, r.Prime ∧ r ∣ d ∧ r%4=3 := by
  by_contra! no
  have e : d ≡ 1 [MOD 4] := by
    apply factors_one (by omega)
    intro r hr hd
    have n : r ≠ 2 := by rintro rfl; omega
    have po := Nat.odd_iff.mp (hr.odd_of_ne_two n)
    have y := no r hr hd
    exact (by omega : r%4=1)
  have z : d%4=1 := e
  omega

lemma seven_support {p q a u d v : ℕ} (pe : p-1=2^a*u) (pm : p%4=1)
    (de : d ∣ 2^(p-1)-1) (qe : q=1+2*p*d*v) (qm : q%8=7) :
    v%4=3 ∨ ∃ r : ℕ, r.Prime ∧ r%4=3 ∧ r ∣ d ∧ r ∣ 4^u-1 := by
  have pv : (p*(d*v))%4=3 := by
    rw [mul_assoc (2*p),mul_assoc 2] at qe
    omega
  rw [Nat.mul_mod,pm,one_mul,Nat.mod_mod,Nat.mul_mod] at pv
  have dv : v%4=3 ∨ d%4=3 := by
    have x := Nat.mod_lt v (by decide : 0 < 4)
    have y := Nat.mod_lt d (by decide : 0 < 4)
    interval_cases v%4 <;> omega
  rcases dv with m|m
  · exact .inl m
  obtain ⟨r,hr,rd,rm⟩ := witness_three m
  rw [pe] at de
  exact .inr ⟨r,hr,rm,rd,low_layer hr rm (rd.trans de)⟩

-- A common divisor on all but one factor transfers to the last.
-- A common factor of the indices v would enlarge the gcd of the q-1.
lemma shared_constraints {M : ℕ} (sq : Squarefree M) (hi : 1 < M) (bad : ¬ M.Prime) :
    let S := M.primeFactors
    let g := fun q : ℕ => (q-1).gcd (M-1)
    let v := fun q : ℕ => (q-1)/g q
    (∀ q ∈ S, ∀ z : ℕ, (∀ b ∈ S.erase q, z ∣ g b) → z ∣ g q) ∧
    S.gcd v = 1 := by
  intro S g v
  have two := at_least_two hi sq bad
  have size : 2 ≤ S.card := two
  have pr : (∏ q ∈ S, q) = M := Nat.prod_primeFactors_of_squarefree sq
  have modprod (A : Finset ℕ) (sub : A ⊆ S) (n : ℕ) (h : ∀ q ∈ A, n ∣ q-1) :
      1 ≡ (∏ q ∈ A, q) [MOD n] := by
    have a : (∏ _ ∈ A, 1) ≡ (∏ q ∈ A, q) [MOD n] := Nat.ModEq.prod (fun q m =>
      (Nat.modEq_iff_dvd' (Nat.prime_of_mem_primeFactors (sub m)).pos).mpr (h q m))
    simpa only [Finset.prod_const,one_pow] using a
  constructor
  · intro q m z rest
    have left : 1 ≡ ∏ b ∈ S.erase q, b [MOD z] :=
      modprod _ (erase_subset _ _) z fun b mb => (rest b mb).trans (Nat.gcd_dvd_left _ _)
    have es := card_erase_of_mem m
    obtain ⟨b,mb⟩ := Finset.card_pos.mp (by omega : 0 < (S.erase q).card)
    have zm : z ∣ M-1 := (rest b mb).trans (Nat.gcd_dvd_right _ _)
    have h := left.mul_right q
    rw [one_mul,prod_erase_mul S (fun x => x) m,pr] at h
    have f := ((Nat.modEq_iff_dvd' hi.le).mpr zm).trans h.symm
    exact Nat.dvd_gcd ((Nat.modEq_iff_dvd' (Nat.prime_of_mem_primeFactors m).pos).mp f) zm
  let D := S.gcd (fun q => q-1)
  have common (q : ℕ) (m : q ∈ S) : D ∣ q-1 := Finset.gcd_dvd m
  have dm := modprod S (Finset.Subset.refl _) D common
  rw [pr] at dm
  have de := (Nat.modEq_iff_dvd' hi.le).mp dm
  have dp := Nat.pos_of_dvd_of_pos de (by omega)
  have h : D*S.gcd v ∣ D := by
    apply Finset.dvd_gcd
    intro q m
    have t := Nat.mul_dvd_mul (show D ∣ g q from Nat.dvd_gcd (common q m) de)
      (show S.gcd v ∣ v q from Finset.gcd_dvd m)
    unfold v at t
    rwa [Nat.mul_div_cancel' (show g q ∣ q-1 from Nat.gcd_dvd_left _ _)] at t
  exact Nat.eq_one_of_dvd_one (Nat.dvd_of_mul_dvd_mul_left dp (by rwa [mul_one]))

lemma two_generator {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (qd : q ∣ 2^p-1) : IsPrimitiveRoot (2:ZMod q) p := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact q.Prime := ⟨hq⟩
  have h := (ZMod.natCast_eq_zero_iff _ _).mpr qd
  rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide : 0 < 2)), Nat.cast_pow,
    Nat.cast_ofNat, Nat.cast_one, sub_eq_zero] at h
  exact IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime h (by
    intro e
    have z : (1:ZMod q)=0 := by linear_combination e
    exact one_ne_zero z))

lemma signed_root {p q x d : ℕ} (hp : p.Prime) (hq : q.Prime) (odd : Odd p)
    (qd : q ∣ 2^p-1) :
    x^(2*p*d) ≡ 1 [MOD q] ↔
    ∃ i < p, (x:ZMod q)^d = 2^i ∨ (x:ZMod q)^d = -(2^i) := by
  let _ : Fact q.Prime := ⟨hq⟩
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have gen := two_generator hp hq qd
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one,
    show 2*p*d=d*p*2 by ring,pow_mul,pow_mul,sq_eq_one_iff]
  constructor
  · rintro (h|h)
    · obtain ⟨i,e,f⟩ := gen.eq_pow_of_pow_eq_one h
      exact ⟨i,e,.inl f.symm⟩
    · have n : (-((x:ZMod q)^d))^p=1 := by rw [odd.neg_pow,h,neg_neg]
      obtain ⟨i,e,f⟩ := gen.eq_pow_of_pow_eq_one n
      exact ⟨i,e,.inr (by rw [f,neg_neg])⟩
  rintro ⟨i,_,h|h⟩
  · left; rw [h,←pow_mul,mul_comm,pow_mul,gen.pow_eq_one,one_pow]
  · right; rw [h,odd.neg_pow,←pow_mul,mul_comm,pow_mul,gen.pow_eq_one,one_pow]

lemma odd_inj {b : ℕ} (hb : 1 < b) (ho : Odd b)
    {x y : ℕ × ℕ} (h : 2^x.1*b^x.2 = 2^y.1*b^y.2) : x = y := by
  have value (i j : ℕ) : (2^i*b^j).factorization 2 = i := by
    rw [Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (show Odd (b^j) from ho.pow).not_two_dvd_nat,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, Nat.prime_two.factorization_self]
    simp
  have e : x.1 = y.1 := by rw [← value x.1 x.2, h, value]
  rw [e] at h
  exact Prod.ext e (Nat.pow_right_injective hb (Nat.eq_of_mul_eq_mul_left (by positivity) h))

-- A collision in a rectangle of exponents gives a nonzero difference
-- or sum divisible by each factor with the same index and sign.
lemma sign_witness {p b r s : ℕ} (hp : 0 < p) (hb : 1 < b) (ho : Odd b)
    (area : p < (r+1)*(s+1)) (i : ℕ) (ε : ℤ) (es : ε^2=1) :
    ∃ w : ℕ, 0 < w ∧ w < 2^(r+1)*b^s ∧
      ∀ q : ℕ, q ∣ 2^p-1 → (b : ZMod q) = ε*2^i → q ∣ w := by
  let T := range (r+1) ×ˢ range (s+1)
  let phase := fun z : ℕ × ℕ => (z.1+i*z.2)%p
  let val := fun z : ℕ × ℕ => 2^z.1*b^z.2
  have count : (range p).card < T.card := by simpa [T]
  have bound (z : ℕ × ℕ) (m : z ∈ T) : 0 < val z ∧ val z ≤ 2^r*b^s := by
    simp only [T,mem_product,mem_range] at m
    unfold val
    exact ⟨by positivity, Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
      (Nat.pow_le_pow_right (by omega) (by omega))⟩
  obtain ⟨x,hx,y,hy,ne,e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to count
    (f:=phase) (fun _ _ => mem_range.mpr (Nat.mod_lt _ hp))
  have diff : val x ≠ val y := fun h => ne (odd_inj hb ho h)
  have vx := bound x hx
  have vy := bound y hy
  have ub : 2^(r+1)*b^s = 2*(2^r*b^s) := by rw [pow_succ',mul_assoc]
  have red (q : ℕ) (qd : q ∣ 2^p-1) (bq : (b : ZMod q)=ε*2^i) (z : ℕ × ℕ) :
      (val z : ZMod q) = (↑(ε^z.2) : ZMod q)*2^(phase z) := by
    have eq := (ZMod.natCast_eq_zero_iff _ _).mpr qd
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide : 0 < 2)), Nat.cast_pow,
      Nat.cast_ofNat,Nat.cast_one,sub_eq_zero] at eq
    have t : (2:ZMod q)^(z.1+i*z.2) = 2^(phase z) := by
      conv_lhs => rw [← Nat.div_add_mod (z.1+i*z.2) p,pow_add,pow_mul,eq,one_pow,one_mul]
    unfold val
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_pow,bq,mul_pow,Int.cast_pow,
      ← t,pow_add,pow_mul,mul_left_comm]
  have ee (k : ℕ) : (ε^k)^2=1 := by rw [←pow_mul,mul_comm,pow_mul,es,one_pow]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((ee x.2).trans (ee y.2).symm) with same|opp
  · have divisible (q : ℕ) (qd : q ∣ 2^p-1) (bq : (b : ZMod q)=ε*2^i) :
        val x ≡ val y [MOD q] := by
      rw [← ZMod.natCast_eq_natCast_iff,red q qd bq x,red q qd bq y,same,e]
    rcases lt_or_gt_of_ne diff with lt|lt
    · exact ⟨val y-val x,by omega,by omega,fun q hq h =>
        (Nat.modEq_iff_dvd' lt.le).mp (divisible q hq h)⟩
    · exact ⟨val x-val y,by omega,by omega,fun q hq h =>
        (Nat.modEq_iff_dvd' lt.le).mp (divisible q hq h).symm⟩
  refine ⟨val x+val y,by omega,by omega,?_⟩
  intro q qd bq
  rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,red q qd bq x,red q qd bq y,
    opp,e,Int.cast_neg,neg_mul,neg_add_cancel]

lemma rotate_bound {p q u d : ℕ} (hp : p.Prime) (po : Odd p)
    (hq : q.Prime) (qd : q ∣ 2^p-1) (up : 1 < u) (uo : Odd u) (dp : 0 < d)
    (h : (u:ZMod q)^(2*p*d)=1) (s : ℕ) :
    q < 2^(p/(s+1)+1)*u^(d*s) := by
  have t : u^(2*p*d) ≡ 1 [MOD q] := by
    rwa [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one]
  obtain ⟨i,_,root⟩ := (signed_root hp hq po qd).mp t
  have e : ∃ ε : ℤ, ε^2=1 ∧ ((u^d:ℕ):ZMod q)=ε*2^i := by
    rcases root with x|x
    · exact ⟨1,by decide,by simpa using x⟩
    exact ⟨-1,by decide,by simpa using x⟩
  obtain ⟨z,ze,zu⟩ := e
  obtain ⟨w,wp,wl,wd⟩ := sign_witness hp.pos (Nat.one_lt_pow dp.ne' up) uo.pow
    (show p < (p/(s+1)+1)*(s+1) by
      rw [mul_comm]; exact Nat.lt_mul_div_succ p (Nat.succ_pos s)) i z ze
  rw [←pow_mul] at wl
  exact (Nat.le_of_dvd wp (wd q qd zu)).trans_lt wl

lemma size_estimate {p : ℕ} (hp : 4425 ≤ p) :
    (p-1)/4 ≤ 2^(p/400) ∧ 390*p+1 ≤ 2^(p/100) := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases h : p < 4825
    · have g : 2^11 ≤ 2^(p/400) := Nat.pow_le_pow_right (by decide) (by omega)
      have b : 2^21 ≤ 2^(p/100) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    obtain ⟨a,b⟩ := ih (p-400) (by omega) (by omega)
    rw [show p/400=(p-400)/400+1 by omega,pow_succ,
      show p/100=(p-400)/100+4 by omega,pow_add]
    omega

lemma cofactor_limit {p q r u d : ℕ} (pl : 4425 ≤ p) (hm : 2^p-1=q*r)
    (us : u ≤ (p-1)/4) (hr : 1 < r)
    (rd : 2*p*d ∣ r-1)
    (rot : q < 2^(p/2+1)*u^d) : 390*p+1 < r := by
  by_contra! small
  obtain ⟨ub,rb⟩ := size_estimate pl
  have e := Nat.le_of_dvd (show 0 < r-1 by omega) rd
  have low : d ≤ 195 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*p by omega)
    omega
  have hi := Nat.mul_le_mul (Nat.mul_le_mul_left (2^(p/2+1))
    (Nat.pow_le_pow_left (us.trans ub) d)) (small.trans rb)
  rw [← pow_mul,← pow_add,← pow_add] at hi
  have exp : p/2+1+p/400*d+p/100 ≤ p-1 := by
    have y := Nat.mul_le_mul_left (p/400) low
    omega
  have v := hi.trans (Nat.pow_le_pow_right (by decide) exp)
  have last := (Nat.mul_lt_mul_of_pos_right rot (by omega : 0 < r)).trans_le v
  have x : 2^p=2^(p-1)*2 := by rw [←pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ p)]
  omega

lemma gcd_complement {q e r M : ℕ} (hq : q.Prime) (hr : 1 < r) (hm : M = q^e*r) :
    (q-1).gcd (M-1) = (q-1).gcd (r-1) := by
  have d := Nat.pow_sub_one_dvd_pow_sub_one q (one_dvd e)
  rw [pow_one] at d
  obtain ⟨t,ht⟩ := d
  have hp := hq.pos
  have eq : M-1 = r-1+(r*t)*(q-1) := by
    rw [mul_assoc r t, mul_comm t,← ht,Nat.mul_sub_left_distrib,mul_one,hm,mul_comm r (q^e)]
    have := Nat.le_mul_of_pos_left r (show 0 < q^e by positivity)
    omega
  rw [eq,Nat.gcd_add_mul_right_right]

lemma all_bounds {p u : ℕ} (hp : p.Prime) (po : Odd p) (up : 1 < u) (uo : Odd u)
    (hu : u^(2^p-2) ≡ 1 [MOD 2^p-1]) (fq : ∀ q ∈ (2^p-1).primeFactors, 2*p ∣ q-1)
    (q : ℕ) (m : q ∈ (2^p-1).primeFactors) (s : ℕ) :
    let d := (q-1).gcd (2^p-2)/(2*p)
    q < 2^(p/(s+1)+1)*u^(d*s) := by
  intro d
  have hq := Nat.prime_of_mem_primeFactors m
  have qd := Nat.dvd_of_mem_primeFactors m
  obtain ⟨dp,_,_,_,_,_⟩ := local_parameters hp po hq (fq q m)
  have high : 4 ≤ 2^p := Nat.pow_le_pow_right (by decide : 0 < 2) hp.two_le
  have gd : 2*p*d=(q-1).gcd (2^p-2) :=
    Nat.mul_div_cancel' (Nat.dvd_gcd (fq q m) (double_fermat hp po))
  let _ : Fact q.Prime := ⟨hq⟩
  have a := hu.of_dvd qd
  rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one] at a
  have nz : (u:ZMod q) ≠ 0 := by
    intro e
    rw [e,zero_pow (by omega : 2^p-2 ≠ 0)] at a
    exact zero_ne_one a
  apply rotate_bound hp po hq qd up uo (show 0 < d from dp) _ s
  rw [gd,←orderOf_dvd_iff_pow_eq_one]
  exact Nat.dvd_gcd (ZMod.orderOf_dvd_card_sub_one nz) (orderOf_dvd_iff_pow_eq_one.mpr a)

lemma uniform_cofactor {p u : ℕ} (hp : p.Prime) (pl : 4425 ≤ p) (po : Odd p)
    (up : 1 < u) (uo : Odd u) (us : u ≤ (p-1)/4)
    (hu : u^(2^p-2) ≡ 1 [MOD 2^p-1]) (fq : ∀ q ∈ (2^p-1).primeFactors, 2*p ∣ q-1)
    (bad : ¬ (2^p-1).Prime) :
    ∀ q ∈ (2^p-1).primeFactors, 390*p+1 < (2^p-1)/q := by
  intro q m
  have hq := Nat.prime_of_mem_primeFactors m
  have qd := Nat.dvd_of_mem_primeFactors m
  let r := (2^p-1)/q
  let d := (q-1).gcd (2^p-2)/(2*p)
  have high : 4 ≤ 2^p := Nat.pow_le_pow_right (by decide : 0 < 2) hp.two_le
  have qr : 2^p-1=q*r := (Nat.mul_div_cancel' qd).symm
  have hr : 1 < r := by
    have pos := Nat.pos_of_mul_pos_left (by omega : 0 < q*r)
    by_contra! h
    rw [show r=1 by omega,mul_one] at qr
    exact bad (qr.symm ▸ hq)
  have gd : 2*p*d=(q-1).gcd (2^p-2) :=
    Nat.mul_div_cancel' (Nat.dvd_gcd (fq q m) (double_fermat hp po))
  have g := gcd_complement (e:=1) hq hr (by rwa [pow_one] : 2^p-1=q^1*r)
  rw [show 2^p-1-1=2^p-2 by omega] at g
  have rd : 2*p*d ∣ r-1 := by rw [gd,g]; exact Nat.gcd_dvd_right _ _
  have rot := all_bounds hp po up uo hu fq q m 1
  simp only [mul_one] at rot
  exact cofactor_limit pl qr us hr rd rot

-- With two primes the two gcds coincide. Multiply the size bounds
-- at height three to force their common multiplier above 33.
lemma two_factor_bound {p u q r : ℕ} (pl : 4425 ≤ p) (hp : p.Prime)
    (po : Odd p) (us : u ≤ (p-1)/4) (up : 1 < u) (uo : Odd u)
    (hu : u^(2^p-2) ≡ 1 [MOD 2^p-1]) (fq : ∀ q ∈ (2^p-1).primeFactors, 2*p ∣ q-1)
    (hq : q.Prime) (hr : r.Prime) (eq : 2^p-1=q*r) :
    34 ≤ (q-1).gcd (r-1)/(2*p) := by
  let d := (q-1).gcd (r-1)/(2*p)
  have big : 4 ≤ 2^p := Nat.pow_le_pow_right (by decide : 0 < 2) hp.two_le
  have mq := Nat.mem_primeFactors.mpr ⟨hq,show q ∣ 2^p-1 from ⟨r,eq⟩,by omega⟩
  have mr := Nat.mem_primeFactors.mpr ⟨hr,show r ∣ 2^p-1 from ⟨q,eq.trans (mul_comm _ _)⟩,by omega⟩
  have a := all_bounds hp po up uo hu fq q mq 3
  have b := all_bounds hp po up uo hu fq r mr 3
  have ea := gcd_complement (e:=1) hq hr.one_lt (by rwa [pow_one] : 2^p-1=q^1*r)
  have eb := gcd_complement (e:=1) hr hq.one_lt (by rwa [pow_one,mul_comm r q] : 2^p-1=r^1*q)
  rw [show 2^p-1-1=2^p-2 by omega] at ea eb
  rw [ea] at a
  rw [eb,Nat.gcd_comm (r-1)] at b
  by_contra! small
  have dt : d ≤ 33 := by unfold d; omega
  have y : u^(d*3) ≤ (2^(p/400))^99 :=
    (Nat.pow_le_pow_left (us.trans (size_estimate pl).1) _).trans
      (Nat.pow_le_pow_right (by positivity) (by omega))
  have bound := Nat.mul_le_mul_left (2^(p/4+1)) y
  have ab := Nat.mul_lt_mul_of_lt_of_lt (a.trans_le bound) (b.trans_le bound)
  rw [←eq,←sq,←pow_mul,←pow_add,←pow_mul] at ab
  have x := ab.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2)
    (by omega : (p/4+1+p/400*99)*2 ≤ p-1))
  have z : 2^p=2^(p-1)*2 := by rw [←pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ p)]
  omega

lemma pair_jump {p u q r : ℕ} (pl : 4425 ≤ p) (hp : p.Prime) (po : Odd p)
    (eq : p=4*u+1) (pu : u.Prime) (uo : Odd u)
    (hu : u^(2^p-2) ≡ 1 [MOD 2^p-1]) (fq : ∀ q ∈ (2^p-1).primeFactors, 2*p ∣ q-1)
    (hq : q.Prime) (hr : r.Prime) (prod : 2^p-1=q*r) :
    p^2+p+1 ≤ q := by
  let d := (q-1).gcd (r-1)/(2*p)
  have dp : 34 ≤ d := two_factor_bound pl hp po (by omega) pu.one_lt uo hu fq hq hr prod
  have high : 4 ≤ 2^p := Nat.pow_le_pow_right (by decide : 0 < 2) hp.two_le
  have m := Nat.mem_primeFactors.mpr ⟨hq,show q ∣ 2^p-1 from ⟨r,prod⟩,by omega⟩
  have eg := gcd_complement (e:=1) hq hr.one_lt (by rwa [pow_one] : 2^p-1=q^1*r)
  rw [show 2^p-1-1=2^p-2 by omega] at eg
  obtain ⟨_,de,qe,vp,_⟩ := local_parameters hp po hq (fq q m)
  rw [eg] at de qe vp
  change d ∣ 2^(p-1)-1 at de
  have odd : Odd d := by
    apply Odd.of_dvd_nat _ de
    have t : 2 ∣ 2^(p-1) := dvd_pow_self _ (by omega)
    have pos : 0 < 2^(p-1) := by positivity
    exact Nat.odd_iff.mpr (by omega)
  rw [show p-1=4*u by omega,pow_mul] at de
  have key : d ≡ d.gcd 15 [MOD u] := project_divisor
    (by decide : 1 < 2^4) pu (by omega) de
  have oddg := Odd.of_dvd_nat (by decide : Odd 15) (Nat.gcd_dvd_right d 15)
  have e : d.gcd 15 ≡ d [MOD 2*u] :=
    (Nat.modEq_and_modEq_iff_modEq_mul (Nat.coprime_two_left.mpr uo)).mp
      ⟨(show d.gcd 15 ≡ 1 [MOD 2] from Nat.odd_iff.mp oddg).trans
        (show d ≡ 1 [MOD 2] from Nat.odd_iff.mp odd).symm,key.symm⟩
  have gp := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_right d 15) (by decide)
  have gl := Nat.le_of_dvd (by decide : 0 < 15) (Nat.gcd_dvd_right d 15)
  have dl := Nat.le_of_dvd (by omega : 0 < d-d.gcd 15) ((Nat.modEq_iff_dvd' (by omega)).mp e)
  have dn : 2*u+1 ≤ d := by omega
  have lt := Nat.le_mul_of_pos_right (2*p*d) vp
  have lee := Nat.mul_le_mul_left (2*p) dn
  change q=1+2*p*d*_ at qe
  nlinarith

-- Modulo q=1+2pb the ratio (2b+1)/b is -2(p-1).
lemma multiplier_roots {p q b g v : ℕ} (hp : p.Prime) (po : Odd p)
    (hq : q.Prime) (qd : q ∣ 2^p-1) (eq : q=1+2*p*b)
    (hj : (p-1)^(2^p-2) ≡ 1 [MOD 2^p-1]) (ge : g=(q-1).gcd (2^p-2))
    (ve : v=(q-1)/g) (fq : 2*p ∣ q-1) :
    ∃ R : Finset (ZMod q), R.card=v ∧
      ∀ y ∈ R, (b:ZMod q)*y^v=2*b+1 := by
  let _ : Fact q.Prime := ⟨hq⟩
  have big : 4 ≤ 2^p := Nat.pow_le_pow_right (by decide : 0 < 2) hp.two_le
  have t := hj.of_dvd qd
  rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one] at t
  have nz : ((p-1:ℕ):ZMod q) ≠ 0 := by
    intro e
    rw [e,zero_pow (by omega : 2^p-2 ≠ 0)] at t
    exact zero_ne_one t
  have h : ((p-1:ℕ):ZMod q)^g=1 := by
    rw [ge,←orderOf_dvd_iff_pow_eq_one]
    exact Nat.dvd_gcd (ZMod.orderOf_dvd_card_sub_one nz) (orderOf_dvd_iff_pow_eq_one.mpr t)
  have z : (-2:ZMod q)^g=1 := by
    obtain ⟨n,hn⟩ : 2*p ∣ g := by rw [ge]; exact Nat.dvd_gcd fq (double_fermat hp po)
    rw [hn,show 2*p*n=2*(p*n) by ring,Even.neg_pow (even_two_mul _),←mul_assoc,
      mul_comm 2 p,mul_assoc,pow_mul,(two_generator hp hq qd).pow_eq_one,one_pow]
  have gv : q-1=g*v := by rw [ve,ge,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
  obtain ⟨R,card,roots⟩ := power_roots hq gv
    (show ((-2:ZMod q)*((p-1:ℕ):ZMod q))^g=1 by rw [mul_pow,z,h,one_mul])
  refine ⟨R,card,?_⟩
  intro y m
  rw [roots y m,Nat.cast_sub hp.pos,Nat.cast_one]
  have zero : ((1+2*p*b : ℕ) : ZMod q)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_of_eq eq)
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] at zero
  linear_combination -zero

theorem main : H1 → H2 → OMA.R_oeis_a000043_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro universal mixed p a u pl hp _ pm al uo ul pe sq hu primes
  have po : Odd p := Nat.odd_iff.mpr (by omega)
  have hj := restore_index hp po pe hu
  by_cases small : p < 4425
  · exact initial_range pl small pm ((dvd_mul_left _ _).trans (double_fermat hp po)) hj
  have large : 4425 ≤ p := by omega
  have high : 4 ≤ 2^p := Nat.pow_le_pow_right (by decide : 0 < 2) hp.two_le
  let S := (2^p-1).primeFactors
  let g := fun q : ℕ => (q-1).gcd (2^p-2)
  let d := fun q : ℕ => g q/(2*p)
  let v := fun q : ℕ => (q-1)/g q
  have factors (q : ℕ) (m : q ∈ S) := primes q (Nat.prime_of_mem_primeFactors m)
    (Nat.dvd_of_mem_primeFactors m)
  have fq : ∀ q ∈ S, 2*p ∣ q-1 := fun q m => (factors q m).1
  have loc (q : ℕ) (m : q ∈ S) : 0 < d q ∧ d q ∣ 2^(p-1)-1 ∧
      q=1+2*p*d q*v q ∧ 0 < v q ∧ (v q=1 ↔ q-1 ∣ 2^p-2) ∧ (q%8=1 → 4 ∣ v q) :=
    local_parameters hp po (Nat.prime_of_mem_primeFactors m) (fq q m)
  by_contra bad
  have two : 2 ≤ S.card := at_least_two (by omega) sq bad
  have cor := shared_constraints sq (by omega) bad
  simp only [show 2^p-1-1=2^p-2 by omega] at cor
  by_cases all : ∀ q ∈ S, q-1 ∣ 2^p-2
  · have v1 (q : ℕ) (m : q ∈ S) : v q=1 := (loc q m).2.2.2.2.1.mpr (all q m)
    have ge (q : ℕ) (m : q ∈ S) : g q=q-1 :=
      Nat.dvd_antisymm (Nat.gcd_dvd_left _ _) (Nat.dvd_gcd (dvd_refl _) (all q m))
    have odd : S.card%2=1 := odd_factor_card pl sq all (fun q m => (factors q m).2)
    refine universal p large hp pm sq (by change 3 ≤ S.card; omega) odd ?_ ?_ ?_ ?_
    · intro q m
      have sev := (factors q m).2.resolve_left (by
        intro h
        have r := (loc q m).2.2.2.2.2 h
        rw [v1 q m] at r
        omega)
      refine ⟨sev,?_,by rw [show 2^p-1-1=2^p-2 by omega]; exact all q m⟩
      change q=1+2*p*((q-1)/(2*p))
      have e := Nat.mul_div_cancel' (fq q m)
      have h := (Nat.prime_of_mem_primeFactors m).one_lt
      omega
    · intro q m z rest
      rw [←ge q m]
      apply cor.1 q m z
      intro b mb
      change z ∣ g b
      rw [ge b (mem_of_mem_erase mb)]
      exact rest b mb
    · intro l k hl ol kp e
      let b := fun q : ℕ => (q-1)/(2*p)
      have proj := projection_alternative hl ol kp e sq bad b (fun _ => 1) (by
        intro q m
        obtain ⟨dp,de,qe,_⟩ := loc q m
        have db : d q=b q := by unfold d b; rw [ge q m]
        rw [v1 q m,db] at qe
        exact ⟨db ▸ dp,db ▸ de,qe⟩)
      simpa only [mul_one,Finset.prod_const,one_pow] using proj
    · intro w e hw
      exact universal_nine large hp hw e sq bad hj factors all
  have us : u ≤ (p-1)/4 := by
    have h : 4*u ≤ 2^a*u := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) al)
    omega
  have up : 1 < u := by omega
  have some_v : ∃ q ∈ S, 1 < v q := by
    push Not at all
    obtain ⟨q,m,nd⟩ := all
    obtain ⟨_,_,_,vp,iffv,_⟩ := loc q m
    exact ⟨q,m,by have := mt iffv.mp nd; omega⟩
  have result := mixed p a u large hp pm al uo ul pe sq two
  simp only [show 2^p-1-1=2^p-2 by omega] at result
  refine result some_v cor.2 cor.1 ?_ ?_ ?_
  · intro q m
    let b := d q*v q
    obtain ⟨dp,de,qe,vp,_,q4⟩ := loc q m
    have hq := Nat.prime_of_mem_primeFactors m
    have qd := Nat.dvd_of_mem_primeFactors m
    have qb : q=1+2*p*b := by unfold b; rwa [←mul_assoc (2*p)]
    refine ⟨qb,uniform_cofactor hp large po up uo us hu fq bad q m,?_,
      all_bounds hp po up uo hu fq q m,fun _ =>
      multiplier_roots (g:=g q) (v:=v q) hp po hq qd qb hj rfl rfl (fq q m)⟩
    rcases (factors q m).2 with h|h
    · have vb := q4 h
      have div : 4 ∣ b := dvd_mul_of_dvd_right vb _
      have pos : 0 < b := Nat.mul_pos dp vp
      have n4 : b ≠ 4 := by
        intro e
        apply no_eight hp pl hj hq qd
        rw [qb,e]
        ring
      exact .inl ⟨h,vb,show 8 ≤ b by omega⟩
    exact .inr ⟨h,seven_support pe pm de qe h⟩
  · intro q r hq hr prod
    exact ⟨two_factor_bound large hp po us up uo hu fq hq hr prod,
      fun eq pu => pair_jump large hp po eq pu uo hu fq hq hr prod⟩
  · intro l k hl ol kp e
    exact projection_alternative hl ol kp e sq bad d v (fun q m =>
      ⟨(loc q m).1,(loc q m).2.1,(loc q m).2.2.1⟩)

end OMA.R_oeis_a000043_R1_H2_R1_H2_R1_H2_R1_H2_R1
