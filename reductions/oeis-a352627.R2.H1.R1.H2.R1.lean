import OMAReductions.R_oeis_a352627_R2_H1_R1

-- Source: https://oeis.org/A352627 (Sun, 24 March 2022)
-- Credit: @chenran818 for the parent #183579, norm criterion and shift/OR method
-- Credit: @walterreade for the parent r/136013
-- Credit: @kumagi for the parity certificates and divisor sums
-- Adapted the certificates from my #383922
-- Builds on my https://github.com/lefttosolve2/open-math-agents/pull/383392

/-!
# A352627 on the progression 1 modulo 4

Restrict to b=2j. For a=2i+e and Q=c⁴+4d⁴+c²d² the two rows
(e,Q mod 4)=(1,0),(0,1) give opposite parities of c. In particular
this stronger restriction suffices across the entire certified interval.

For larger inputs the sum of χ₈' on divisors detects a norm. Pairing
complementary divisors and interchanging the sums leaves counts of
quartic shifts in congruence classes for moduli up to √n. The modulus
one contribution is separated explicitly.
-/

namespace OMA.R_oeis_a352627_R2_H1_R1_H2_R1

lemma mod_four (c d : ℕ) : (c^4+4*d^4+c^2*d^2)%4=c%2+(c%2)*(d%2) := by
  have hc := Nat.mod_lt c (by decide : 0 < 4)
  have hd := Nat.mod_lt d (by decide : 0 < 4)
  rw [Nat.add_mod,Nat.add_mod (c^4), Nat.mul_mod 4, Nat.mul_mod (c^2),
    Nat.pow_mod c 4,Nat.pow_mod c 2,Nat.pow_mod d 2]
  rw [← Nat.mod_mod_of_dvd c (by decide : 2 ∣ 4),← Nat.mod_mod_of_dvd d (by decide : 2 ∣ 4)]
  interval_cases h : c%4 <;> interval_cases t : d%4 <;> norm_num

lemma high_bits (v w n : ℕ) (hl : 1916 ≤ n) (hu : n < 4194304)
    (he : ((v &&& w) ||| ((1 <<< 1916)-1)) % (1 <<< 4194304) = (1 <<< 4194304)-1) :
    v.testBit n = true ∧ w.testBit n = true := by
  have ht := congrArg (fun x : ℕ => x.testBit n) he
  simp only [Nat.shiftLeft_eq,one_mul] at ht
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_two_pow_sub_one,Nat.testBit_or,
    Nat.testBit_and] at ht
  simpa [hu,not_lt.mpr hl] using ht

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem two_parities (n : ℕ) (hn : 7661 < n) (hu : n < 16777216) (hm : n%4=1) :
    ∀ r : ℕ, r < 2 → ∃ a b c d : ℕ, a < 1024 ∧ b < 2898 ∧ c ≤ 35 ∧ d ≤ 35 ∧
      c%2=r ∧ b%2=0 ∧ a^2+2*b^2+(c^4+4*d^4+c^2*d^2)=n := by
  let shifts (L : List ℕ) (w : ℕ) : ℕ :=
    L.foldr (fun i s => (w <<< i) ||| s) 0

  have shifts_test (L : List ℕ) (w n : ℕ) :
      (shifts L w).testBit n = true ↔ ∃ i∈L, i≤ n ∧ w.testBit (n-i)=true := by
    induction L with
    | nil => simp [shifts]
    | cons i L ih =>
      simp only [shifts, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
          Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.mem_cons] at *
      aesop

  let A (e : ℕ) := (List.range 512).map fun i => i*(i+e)
  let B (f : ℕ) := (List.range 1449).map fun j => 2*j*(j+f)
  let Q := (List.range 36).flatMap fun c => (List.range 36).map fun d =>
    c^4+4*d^4+c^2*d^2
  let C (g : ℕ) := (Q.filter fun q => q%4=g).map fun q => q/4
  let V (e f g : ℕ) := shifts (C g) (shifts (A e) (shifts (B f) 1))
  have hbits : ((V 1 0 0 &&& V 0 0 1) ||| ((1 <<< 1916)-1)) %
      (1 <<< 4194304) = (1 <<< 4194304)-1 := by decide +kernel
  have hit := high_bits _ _ (n/4) (by omega) (by omega) hbits
  have lift (e f g : ℕ) (he : e ≤ 1) (hf : f ≤ 1) (hs : e^2+2*f^2+g=1)
      (h : (V e f g).testBit (n/4)=true) :
      ∃ a b c d : ℕ, a < 1024 ∧ b < 2898 ∧ c ≤ 35 ∧ d ≤ 35 ∧
        c%2=min g 1 ∧ b%2=0 ∧ a^2+2*b^2+(c^4+4*d^4+c^2*d^2)=n := by
    obtain ⟨q,hq,hqn,h⟩ := (shifts_test _ _ _).mp h
    obtain ⟨a,ha,han,h⟩ := (shifts_test _ _ _).mp h
    obtain ⟨b,hb,hbn,h⟩ := (shifts_test _ _ _).mp h
    have h0 : n/4-q-a-b=0 := by simpa [Nat.testBit_two_pow (n:=0), eq_comm] using h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hb
    obtain ⟨s,hs',rfl⟩ := List.mem_map.mp hq
    obtain ⟨hs',hg⟩ := List.mem_filter.mp hs'
    obtain ⟨c,hc,hd'⟩ := List.mem_flatMap.mp hs'
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hd'
    simp only [List.mem_range] at hi hj hc hd
    have hg' := of_decide_eq_true hg
    refine ⟨2*i+e,2*j+f,c,d,by omega,by omega,by omega,by omega,?_,?_,?_⟩
    · rw [mod_four] at hg'
      have := Nat.mod_lt c (by decide : 0 < 2)
      interval_cases hx : c%2 <;> norm_num at hg' <;> omega
    · interval_cases f <;> norm_num at hs ⊢; omega
    have e₁ : (2*i+e)^2=4*(i*(i+e))+e^2 := by ring
    have e₂ : 2*(2*j+f)^2=4*(2*j*(j+f))+2*f^2 := by ring
    omega
  intro r hr
  interval_cases r
  · exact lift 1 0 0 le_rfl (by decide) rfl hit.1
  exact lift 0 0 1 (by decide) (by decide) rfl hit.2

lemma mul_square (m k : ℕ) (h : ∀ p ∈ m.primeFactors, (p%8=5 ∨ p%8=7) → Even (m.factorization p)) :
    ∀ p ∈ (k^2*m).primeFactors, (p%8=5 ∨ p%8=7) → Even ((k^2*m).factorization p) := by
  intro p hp hr
  obtain ⟨hprime,hd,hn⟩ := Nat.mem_primeFactors.mp hp
  have hm := right_ne_zero_of_mul hn
  have hv : Even (m.factorization p) := by
    by_cases e : p ∣ m
    · exact h p (Nat.mem_primeFactors.mpr ⟨hprime,e,hm⟩) hr
    rw [Nat.factorization_eq_zero_of_not_dvd e]
    exact ⟨0,rfl⟩
  rw [Nat.factorization_mul (left_ne_zero_of_mul hn) hm,Nat.factorization_pow,
    Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]
  exact (even_two.mul_right _).add hv

lemma inert_dvd (p a b : ℕ) (hp : p.Prime) (hr : p%8=5 ∨ p%8=7)
    (hd : p ∣ a^2+2*b^2) : p ∣ a ∧ p ∣ b := by
  let : Fact (p.Prime) := ⟨hp⟩
  have h := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at h
  have hb : (b : ZMod p) = 0 := by
    by_contra e
    have hs : IsSquare (-2 : ZMod p) := by
      refine ⟨(a : ZMod p)/b,?_⟩
      rw [← sq,div_pow,eq_div_iff (pow_ne_zero 2 e)]
      linear_combination -h
    have := (ZMod.exists_sq_eq_neg_two_iff (p:=p) (by omega)).mp hs
    omega
  rw [hb] at h
  have ha : (a : ZMod p) = 0 := by simpa using h
  exact ⟨(ZMod.natCast_eq_zero_iff _ _).mp ha,(ZMod.natCast_eq_zero_iff _ _).mp hb⟩

lemma inert (m : ℕ) (h : ∃ a b : ℕ, m = a^2+2*b^2) :
    ∀ p ∈ m.primeFactors, (p%8=5 ∨ p%8=7) → Even (m.factorization p) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro p hp hr
    obtain ⟨a,b,he⟩ := h
    obtain ⟨hprime,hd,hn⟩ := Nat.mem_primeFactors.mp hp
    rw [he] at hd
    obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩ := inert_dvd p a b hprime hr hd
    have eq : m = p^2*(a^2+2*b^2) := by rw [he];ring
    have hl : a^2+2*b^2 < m := by
      have ht : 0 < a^2+2*b^2 := Nat.pos_of_ne_zero (by intro e;rw [e,mul_zero] at eq;omega)
      rw [eq]
      exact lt_mul_of_one_lt_left ht (one_lt_pow₀ hprime.one_lt (by decide))
    rw [eq] at hp ⊢
    exact mul_square _ p (ih _ hl ⟨a,b,rfl⟩) p hp hr




lemma box (n : ℕ) (hn : 7661 < n) (hu : n < 16777216) (hm : n%4=1) :
    ∃ c d : ℕ, c ≤ 35 ∧ d ≤ 35 ∧ c^4+4*d^4+c^2*d^2 ≤ n ∧
      (∀ p ∈ (n-(c^4+4*d^4+c^2*d^2)).primeFactors, p%8=5 ∨ p%8=7 →
        Even (padicValNat p (n-(c^4+4*d^4+c^2*d^2)))) := by
  obtain ⟨a,b,c,d,_,_,hc,hd,_,_,h⟩ := two_parities n hn hu hm 1 (by decide)
  refine ⟨c,d,hc,hd,by omega,?_⟩
  intro p hp he
  rw [← Nat.factorization_def _ (Nat.prime_of_mem_primeFactors hp)]
  exact inert _ ⟨a,b,by omega⟩ p hp he

/- The lower endpoint in two_parities is sharp even with no size
restrictions on the coordinates. At 7661 every c is odd. -/
set_option maxHeartbeats 0 in
theorem sharp (a b c d : ℕ) (he : a^2+2*b^2+(c^4+4*d^4+c^2*d^2)=7661) :
    c%2=1 := by
  have hc : c < 11 := by
    by_contra! h
    have := Nat.pow_le_pow_left h 4
    omega
  have hd : d < 8 := by
    by_contra! h
    have := Nat.pow_le_pow_left h 4
    omega
  have hb : b < 62 := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  have cert : ∀ c : Fin 11, ∀ d : Fin 8, ∀ b : Fin 62,
      let u := 2*b.val^2 + (c.val^4+4*d.val^4+c.val^2*d.val^2)
      c.val%2=1 ∨ (Nat.sqrt (7661-u))^2+u ≠ 7661 := by decide +kernel
  rcases cert ⟨c,hc⟩ ⟨d,hd⟩ ⟨b,hb⟩ with h|h
  · exact h
  exfalso
  apply h
  dsimp only
  rw [show 7661-(2*b^2+(c^4+4*d^4+c^2*d^2))=a^2 by omega,Nat.sqrt_eq']
  omega


/- Signed counts on the divisors. The prime-power factors of the
Dirichlet convolution distinguish the two inert classes from the
split classes, with 2 contributing a factor of one. -/
open ArithmeticFunction

lemma local_sum (p k : ℕ) (hp : Nat.Prime p) :
    (∑ d ∈ (p^k).divisors, ZMod.χ₈' d) =
    if p=2 then 1 else if p%8=5 ∨ p%8=7 then (if Even k then 1 else 0)
    else (k:ℤ)+1 := by
  rw [Nat.sum_divisors_prime_pow hp]
  simp only [Nat.cast_pow,map_pow]
  by_cases he : p=2
  · rw [if_pos he, ZMod.χ₈'_nat_eq_if_mod_eight, if_pos (by omega)]
    simp
  rw [if_neg he,ZMod.χ₈'_nat_eq_if_mod_eight]
  have ho := (Nat.Prime.mod_two_eq_one_iff_ne_two hp).mpr he
  rw [if_neg (show p%2 ≠ 0 by omega)]
  by_cases hb : p%8=5 ∨ p%8=7
  · rw [if_pos hb, if_neg (show ¬(p%8=1 ∨ p%8=3) by omega)]
    have eq := geom_sum_mul (-1:ℤ) (k+1)
    rw [pow_succ] at eq
    by_cases hk : Even k
    · rw [if_pos hk]
      rw [hk.neg_one_pow] at eq
      linarith
    rw [if_neg hk]
    rw [(Nat.not_even_iff_odd.mp hk).neg_one_pow] at eq
    linarith
  rw [if_neg hb,if_pos (show p%8=1 ∨ p%8=3 by omega)]
  simp

theorem divisor_test (m : ℕ) (hm : m ≠ 0) :
    0 ≤ (∑ d ∈ m.divisors, ZMod.χ₈' d) ∧
    (0 < (∑ d ∈ m.divisors, ZMod.χ₈' d) ↔ (∀ p ∈ m.primeFactors, p%8=5 ∨ p%8=7 → Even (padicValNat p m))) := by
  let f : ArithmeticFunction ℤ := ⟨fun n => ZMod.χ₈' n,by simp⟩
  have hf : f.IsMultiplicative := by
    constructor
    · change ZMod.χ₈' (1:ℕ) = 1
      simp
    intro i j _
    change ZMod.χ₈' ((i*j:ℕ) : ZMod 8) = ZMod.χ₈' i * ZMod.χ₈' j
    rw [Nat.cast_mul,map_mul]
  let F : ArithmeticFunction ℤ := f * ↑ArithmeticFunction.zeta
  have hf' : F.IsMultiplicative := hf.mul isMultiplicative_zeta.natCast
  have hsum (a : ℕ) : F a = ∑ d ∈ a.divisors, ZMod.χ₈' d :=
    coe_mul_zeta_apply (f:=f)
  rw [← hsum,IsMultiplicative.multiplicative_factorization F hf' hm]
  simp only [Finsupp.prod,Nat.support_factorization]
  by_cases h : ∀ p ∈ m.primeFactors, p%8=5 ∨ p%8=7 → Even (padicValNat p m)
  · have ht : 0 < ∏ p ∈ m.primeFactors, F (p^m.factorization p) := by
      refine Finset.prod_pos fun p hp => ?_
      have hpr := Nat.prime_of_mem_primeFactors hp
      rw [hsum,local_sum p _ hpr,Nat.factorization_def _ hpr]
      split_ifs with he hb hk
      · norm_num
      · norm_num
      · exact False.elim (hk (h p hp hb))
      positivity
    exact ⟨ht.le,iff_of_true ht h⟩
  obtain ⟨p,hp,hb,hk⟩ : ∃ p ∈ m.primeFactors, (p%8=5 ∨ p%8=7) ∧ ¬Even (padicValNat p m) := by
    push Not at h
    exact h
  have hpr := Nat.prime_of_mem_primeFactors hp
  have h0 : F (p^m.factorization p) = 0 := by
    rw [hsum,local_sum p _ hpr,Nat.factorization_def _ hpr,if_neg (by omega),if_pos hb,if_neg hk]
  rw [Finset.prod_eq_zero hp h0]
  exact ⟨le_rfl,iff_of_false (lt_irrefl _) h⟩


/-- Complementary divisors have the same sign when the character
of the odd part is positive. Remove the square diagonal separately. -/
lemma hyperbola (m : ℕ) (hc : m%8=1 ∨ m%8=3) (hs : ¬ IsSquare m) :
    (∑ d ∈ m.divisors, ZMod.χ₈' d) =
      2 * ∑ d ∈ m.divisors with d^2 < m, ZMod.χ₈' d := by
  let f (d : ℕ) : ℤ := if d^2 < m then ZMod.χ₈' d else 0
  have hswap : (∑ d ∈ m.divisors, f (m/d)) = ∑ d ∈ m.divisors, f d := by
    exact (Nat.sum_divisorsAntidiagonal (fun _ j => f j)).symm.trans
      (Nat.sum_divisorsAntidiagonal' (fun _ j => f j))
  have hm : ZMod.χ₈' m=1 := by
    rw [ZMod.χ₈'_nat_eq_if_mod_eight,if_neg (by omega),if_pos hc]
  rw [Finset.sum_filter,two_mul]
  change _ = (∑ d ∈ m.divisors, f d) + ∑ d ∈ m.divisors, f d
  conv_rhs => rhs; rw [← hswap]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d hd => ?_
  have he := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
  have hx := Nat.pos_of_mem_divisors hd
  have hy : 0 < m/d := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)) hx
  have hn : d ≠ m/d := by
    intro heq
    exact hs ⟨d,by rw [← heq] at he;exact he.symm⟩
  have hh : ZMod.χ₈' d = ZMod.χ₈' (m/d : ℕ) := by
    have hp : ZMod.χ₈' d * ZMod.χ₈' (m/d : ℕ) = 1 := by
      rw [← map_mul,← Nat.cast_mul,he,hm]
    rw [ZMod.χ₈'_nat_eq_if_mod_eight,ZMod.χ₈'_nat_eq_if_mod_eight] at hp ⊢
    split_ifs at hp ⊢ <;> norm_num at *
  unfold f
  rw [hh]
  rcases lt_or_gt_of_ne hn with h|h
  · rw [if_pos (show d^2 < m by rw [sq];exact (Nat.mul_lt_mul_of_pos_left h hx).trans_eq he),
      if_neg (show ¬(m/d)^2 < m by rw [sq];exact not_lt_of_ge (he.symm.le.trans (Nat.mul_le_mul_right _ h.le))),add_zero]
  rw [if_neg (show ¬d^2 < m by rw [sq];exact not_lt_of_ge (he.symm.le.trans (Nat.mul_le_mul_left _ h.le))),
      if_pos (show (m/d)^2 < m by rw [sq];exact (Nat.mul_lt_mul_of_pos_right h hy).trans_eq he),
      zero_add]


lemma remove_two (m : ℕ) (hm : m ≠ 0) :
    let w := m / 2^m.factorization 2
    (∀ p ∈ m.primeFactors, p%8=5 ∨ p%8=7 → Even (padicValNat p m)) ↔ (∀ p ∈ w.primeFactors, p%8=5 ∨ p%8=7 → Even (padicValNat p w)) := by
  intro w
  have hw : w ≠ 0 := (Nat.ordCompl_pos 2 hm).ne'
  have eq (p : ℕ) (hp : p.Prime) (hn : p ≠ 2) : padicValNat p w = padicValNat p m := by
    rw [← Nat.factorization_def w hp,← Nat.factorization_def m hp]
    unfold w
    rw [Nat.factorization_ordCompl,Finsupp.erase_ne hn]
  constructor
  · intro h p hp hr
    have hpr := Nat.prime_of_mem_primeFactors hp
    rw [eq p hpr (by omega)]
    exact h p (Nat.primeFactors_mono (Nat.ordCompl_dvd m 2) hm hp) hr
  intro h p hp hr
  have hpr := Nat.prime_of_mem_primeFactors hp
  rw [← eq p hpr (by omega)]
  by_cases he : p ∣ w
  · exact h p (Nat.mem_primeFactors.mpr ⟨hpr,he,hw⟩) hr
  rw [← Nat.factorization_def w hpr,Nat.factorization_eq_zero_of_not_dvd he]
  exact ⟨0,rfl⟩

lemma good_mod (m : ℕ) (h : ∀ p ∈ m.primeFactors, p%8=5 ∨ p%8=7 → Even (padicValNat p m)) :
    2 ∣ m ∨ m%8=1 ∨ m%8=3 := by
  by_cases he : 2 ∣ m
  · exact Or.inl he
  right
  have hmul (a b : ℕ) (ha : a%8=1 ∨ a%8=3) (hb : b%8=1 ∨ b%8=3) :
      (a*b)%8=1 ∨ (a*b)%8=3 := by
    rw [Nat.mul_mod]
    rcases ha with ha|ha <;> rcases hb with hb|hb <;> rw [ha,hb] <;> decide
  have hpow (p k : ℕ) (hp : p%8=1 ∨ p%8=3) : p^k%8=1 ∨ p^k%8=3 := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ];exact hmul _ _ ih hp
  have hn : m ≠ 0 := by omega
  have ht : (fun i : ℕ => i%8=1 ∨ i%8=3)
      (∏ p ∈ m.primeFactors, p^m.factorization p) := by
    refine Finset.prod_induction _ (fun i : ℕ => i%8=1 ∨ i%8=3) hmul (by decide) ?_
    intro p hp
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hp
    have hod : ¬ 2 ∣ p := fun e => he (dvd_trans e hd)
    by_cases e : p%8=5 ∨ p%8=7
    · have hv := h p hp e
      rw [← Nat.factorization_def _ hpr] at hv
      obtain ⟨k,hk⟩ := hv
      rw [hk,← two_mul,pow_mul]
      apply hpow
      rw [Nat.pow_mod]
      rcases e with e|e <;> rw [e] <;> decide
    exact hpow _ _ (by omega)
  rwa [← Nat.prod_primeFactors_pow_factorization hn] at ht




lemma small_sum (n m : ℕ) (hm : m ≠ 0) (hl : m ≤ n)
    (hw : ¬ IsSquare (m / 2^m.factorization 2)) :
    let w := m / 2^m.factorization 2
    (∑ d ∈ w.divisors with d^2 < w, ZMod.χ₈' d) =
      1 + ∑ j ∈ Finset.Icc 2 n.sqrt, if j^2 < w ∧ j ∣ m then ZMod.χ₈' j else 0 := by
  intro w
  have hw0 : 0 < w := Nat.ordCompl_pos 2 hm
  have hw1 : 1 < w := by
    by_contra! h
    have e : w=1 := by omega
    exact hw ⟨1,e⟩
  have hwle : w ≤ n := (Nat.div_le_self _ _).trans hl
  have he : (w.divisors.filter fun j => j^2 < w) =
      insert 1 ((Finset.Icc 2 n.sqrt).filter fun j => j^2 < w ∧ j ∣ w) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_Icc,Nat.mem_divisors,Nat.le_sqrt]
    constructor
    · rintro ⟨⟨hd,_⟩,hs⟩
      have hj := Nat.pos_of_dvd_of_pos hd hw0
      rw [sq] at hs
      exact or_iff_not_imp_left.mpr fun h => ⟨⟨by omega,by omega⟩,by rwa [sq],hd⟩
    rintro (rfl|⟨_,ht,hd⟩)
    · exact ⟨⟨one_dvd _,hw0.ne'⟩,by simpa using hw1⟩
    exact ⟨⟨hd,hw0.ne'⟩,ht⟩
  rw [he,Finset.sum_insert (by simp),Nat.cast_one,map_one,Finset.sum_filter]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j%2=0
  · rw [ZMod.χ₈'_nat_eq_if_mod_eight, if_pos hj]
    simp only [ite_self]
  have hc := (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega : j%2=1))).pow_right
    (m.factorization 2)
  have hd : j ∣ w ↔ j ∣ m := by
    refine ⟨fun h => h.trans (Nat.ordCompl_dvd m 2),fun h => hc.dvd_of_dvd_mul_left ?_⟩
    rwa [Nat.ordProj_mul_ordCompl_eq_self]
  simp only [hd]


lemma weight (n m : ℕ) (hm : m ≠ 0) (hl : m ≤ n)
    (hc : (m / 2^m.factorization 2)%8=1 ∨ (m / 2^m.factorization 2)%8=3)
    (hs : ¬ IsSquare (m / 2^m.factorization 2)) :
    let w := m / 2^m.factorization 2
    0 ≤ 1 + (∑ j ∈ Finset.Icc 2 n.sqrt, if j^2 < w ∧ j ∣ m then ZMod.χ₈' j else 0) ∧
    (0 < 1 + (∑ j ∈ Finset.Icc 2 n.sqrt, if j^2 < w ∧ j ∣ m then ZMod.χ₈' j else 0) ↔ (∀ p ∈ m.primeFactors, p%8=5 ∨ p%8=7 → Even (padicValNat p m))) := by
  intro w
  have h := divisor_test w (Nat.ordCompl_pos 2 hm).ne'
  rw [hyperbola w hc hs,small_sum n m hm hl hs] at h
  refine ⟨?_,?_⟩
  · exact nonneg_of_mul_nonneg_right h.1 (by decide)
  rw [← (remove_two m hm).symm]
  exact ⟨fun hh => h.2.mp (mul_pos (by decide) hh),fun hh => pos_of_mul_pos_right (h.2.mpr hh) (by decide)⟩

lemma square_case (m : ℕ) (hs : IsSquare (m / 2^m.factorization 2)) :
    ∀ p ∈ m.primeFactors, p%8=5 ∨ p%8=7 → Even (padicValNat p m) := by
  by_cases he : m=0
  · subst m; simp
  apply (remove_two m he).mpr
  obtain ⟨x,hx⟩ := hs
  intro p hp h
  rw [← Nat.factorization_def _ (Nat.prime_of_mem_primeFactors hp)]
  exact inert _ ⟨x,0,by simpa [sq] using hx⟩ p hp h

lemma necessary_class (m : ℕ) (hm : m ≠ 0)
    (h : ∀ p ∈ m.primeFactors, p%8=5 ∨ p%8=7 → Even (padicValNat p m)) :
    (m / 2^m.factorization 2)%8=1 ∨ (m / 2^m.factorization 2)%8=3 :=
  (good_mod _ ((remove_two m hm).mp h)).resolve_left (Nat.not_dvd_ordCompl Nat.prime_two hm)


/-- Sum first over the moduli. Each nonconstant term is a character
times a count of shifts satisfying one divisibility condition. -/
lemma interchange {ι : Type} (n : ℕ) (S : Finset ι) (F W : ι → ℕ) :
    ((S.card : ℤ) + ∑ j ∈ Finset.Icc 2 n.sqrt,
      ZMod.χ₈' j * ((S.filter fun x => j^2 < W x ∧ j ∣ F x).card : ℤ)) =
    ∑ x ∈ S, (1 + (∑ j ∈ Finset.Icc 2 n.sqrt,
    if j^2 < W x ∧ j ∣ F x then ZMod.χ₈' j else 0)) := by
  rw [Finset.sum_add_distrib,Finset.sum_comm (s:=S)]
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm]

theorem average {ι : Type} (n : ℕ) (S : Finset ι) (F W : ι → ℕ)
    (h : ∀ x ∈ S, F x ≠ 0 ∧ F x ≤ n ∧ W x = F x / 2^(F x).factorization 2 ∧
      (W x%8=1 ∨ W x%8=3) ∧ ¬IsSquare (W x)) :
    0 < (S.card : ℤ) + ∑ j ∈ Finset.Icc 2 n.sqrt,
      ZMod.χ₈' j * ((S.filter fun x => j^2 < W x ∧ j ∣ F x).card : ℤ) ↔
    (∃ x ∈ S, ∀ p ∈ (F x).primeFactors, p%8=5 ∨ p%8=7 → Even (padicValNat p (F x))) := by
  rw [interchange]
  have hit (x : ι) (hx : x ∈ S) :
      0 ≤ 1 + (∑ j ∈ Finset.Icc 2 n.sqrt,
    if j^2 < W x ∧ j ∣ F x then ZMod.χ₈' j else 0) ∧
      (0 < 1 + (∑ j ∈ Finset.Icc 2 n.sqrt,
    if j^2 < W x ∧ j ∣ F x then ZMod.χ₈' j else 0) ↔ ∀ p ∈ (F x).primeFactors,
        p%8=5 ∨ p%8=7 → Even (padicValNat p (F x))) := by
    obtain ⟨hm,hl,he,hc,hs⟩ := h x hx
    rw [he] at hc hs ⊢
    exact weight n (F x) hm hl hc hs
  rw [Finset.sum_pos_iff_of_nonneg (fun x hx => (hit x hx).1)]
  constructor
  · rintro ⟨x,hx,ht⟩
    exact ⟨x,hx,(hit x hx).2.mp ht⟩
  rintro ⟨x,hx,ht⟩
  exact ⟨x,hx,(hit x hx).2.mpr ht⟩


lemma inside (n c d : ℕ) (h : c^4+4*d^4+c^2*d^2 < n) :
    c < n.sqrt.sqrt+1 ∧ d < n.sqrt.sqrt+1 := by
  have sub (x : ℕ) (hx : x^4 ≤ n) : x < n.sqrt.sqrt+1 := by
    apply Nat.lt_succ_of_le
    rw [Nat.le_sqrt,Nat.le_sqrt]
    simpa only [show x*x*(x*x)=x^4 by ring] using hx
  exact ⟨sub c (by omega),sub d (by omega)⟩

lemma grid (n i j L : ℕ) (ho : n%4=1) (hn : 384*L^4 ≤ n) (hi : i<L) (hj : j<L) :
    let Q := fun x : ℕ × ℕ => x.1^4+4*x.2^4+x.1^2*x.2^2
    let F := fun x : ℕ × ℕ => n-Q x
    let W := fun x : ℕ × ℕ => F x / 2^(F x).factorization 2
    let S := ((Finset.range (n.sqrt.sqrt+1)) ×ˢ (Finset.range (n.sqrt.sqrt+1))).filter
      fun x => Q x < n ∧ (W x%8=1 ∨ W x%8=3)
    (4*i,2*j+n%8/4) ∈ S := by
  intro Q F W S
  let c := 4*i
  let d := 2*j+n%8/4
  have hc : c < 4*L := by unfold c;omega
  have hd : d < 2*L := by unfold d;omega
  have hq : c^4+4*d^4+c^2*d^2 < n := by
    have h₁ := Nat.pow_lt_pow_left hc (by decide : 4 ≠ 0)
    have h₂ := Nat.pow_lt_pow_left hd (by decide : 4 ≠ 0)
    have h₃ := Nat.mul_le_mul (Nat.pow_le_pow_left hc.le 2) (Nat.pow_le_pow_left hd.le 2)
    linarith
  have hr : (n-(c^4+4*d^4+c^2*d^2))%8=1 := by
    have h1 : 8 ∣ c^4 := ⟨32*i^4,by unfold c;ring⟩
    have h2 : 8 ∣ c^2*d^2 := ⟨2*i^2*d^2,by unfold c;ring⟩
    have h3 : d^4%2=n%8/4 := by
      rw [Nat.pow_mod]
      rw [show d%2=n%8/4 by unfold d;omega]
      rcases show n%8/4=0 ∨ n%8/4=1 by omega with h|h <;> rw [h]
    omega
  have hx := inside _ _ _ hq
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hx.1,Finset.mem_range.mpr hx.2⟩,hq,.inl ?_⟩
  let m := n-(c^4+4*d^4+c^2*d^2)
  change (m / 2^m.factorization 2)%8 = 1
  have hh : ¬2 ∣ m := by unfold m;omega
  rw [Nat.factorization_eq_zero_of_not_dvd hh,pow_zero,Nat.div_one]
  exact hr


/-- An explicit lower bound for the main term. The grid uses the
even or odd values of d according to n modulo eight. -/
theorem main_term (n L : ℕ) (ho : n%4=1) (hn : 384*L^4 ≤ n) :
    let Q := fun x : ℕ × ℕ => x.1^4+4*x.2^4+x.1^2*x.2^2
    let F := fun x : ℕ × ℕ => n-Q x
    let W := fun x : ℕ × ℕ => F x / 2^(F x).factorization 2
    let S := ((Finset.range (n.sqrt.sqrt+1)) ×ˢ (Finset.range (n.sqrt.sqrt+1))).filter
      fun x => Q x < n ∧ (W x%8=1 ∨ W x%8=3)
    L^2 ≤ S.card := by
  intro Q F W S
  let A := Finset.range L ×ˢ Finset.range L
  let f (x : ℕ × ℕ) := (4*x.1,2*x.2+n%8/4)
  have hm : Set.MapsTo f (↑A) (↑S) := by
    intro x hx
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp hx
    exact grid n x.1 x.2 L ho hn (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
  have hi : Set.InjOn f (↑A) := by
    rintro ⟨i,j⟩ _ ⟨k,l⟩ _ h
    change (4*i,2*j+n%8/4)=(4*k,2*l+n%8/4) at h
    simp only [Prod.mk.injEq] at h ⊢
    omega
  simpa [A,sq] using Finset.card_le_card_of_injOn f hm hi

lemma square_shift (n : ℕ) (h : ∃ c d : ℕ, c^4+4*d^4+c^2*d^2 ≤ n ∧
      let m := n-(c^4+4*d^4+c^2*d^2)
      IsSquare (m / 2^m.factorization 2)) :
    ∃ c d : ℕ, c^4+4*d^4+c^2*d^2 ≤ n ∧
      (∀ p ∈ (n-(c^4+4*d^4+c^2*d^2)).primeFactors, p%8=5 ∨ p%8=7 → Even (padicValNat p (n-(c^4+4*d^4+c^2*d^2)))) := by
  obtain ⟨c,d,hl,hs⟩ := h
  exact ⟨c,d,hl,square_case _ hs⟩

theorem reduction (n : ℕ) (hf : ¬ (∃ c d : ℕ, c^4+4*d^4+c^2*d^2 ≤ n ∧
      let m := n-(c^4+4*d^4+c^2*d^2)
      IsSquare (m / 2^m.factorization 2))) :
    (∃ c d : ℕ, c^4+4*d^4+c^2*d^2 ≤ n ∧
      (∀ p ∈ (n-(c^4+4*d^4+c^2*d^2)).primeFactors, p%8=5 ∨ p%8=7 → Even (padicValNat p (n-(c^4+4*d^4+c^2*d^2))))) ↔
    (let Q := fun x : ℕ × ℕ => x.1^4+4*x.2^4+x.1^2*x.2^2
    let F := fun x : ℕ × ℕ => n-Q x
    let W := fun x : ℕ × ℕ => F x / 2^(F x).factorization 2
    let S := ((Finset.range (n.sqrt.sqrt+1)) ×ˢ (Finset.range (n.sqrt.sqrt+1))).filter
      fun x => Q x < n ∧ (W x%8=1 ∨ W x%8=3)
    0 < (S.card : ℤ) + ∑ j ∈ Finset.Icc 2 n.sqrt,
      ZMod.χ₈' j * ((S.filter fun x => j^2 < W x ∧ j ∣ F x).card : ℤ)) := by
  let Q := fun x : ℕ × ℕ => x.1^4+4*x.2^4+x.1^2*x.2^2
  let F := fun x : ℕ × ℕ => n-Q x
  let W := fun x : ℕ × ℕ => F x / 2^(F x).factorization 2
  let S := ((Finset.range (n.sqrt.sqrt+1)) ×ˢ (Finset.range (n.sqrt.sqrt+1))).filter
      fun x => Q x < n ∧ (W x%8=1 ∨ W x%8=3)
  have hns (x : ℕ × ℕ) (hx : Q x ≤ n) : ¬ IsSquare (W x) :=
    fun h => hf ⟨x.1,x.2,hx,h⟩
  have hdata (x : ℕ × ℕ) (hx : x ∈ S) :
      F x ≠ 0 ∧ F x ≤ n ∧ W x = F x / 2^(F x).factorization 2 ∧
      (W x%8=1 ∨ W x%8=3) ∧ ¬IsSquare (W x) := by
    obtain ⟨_,hl,hr⟩ := Finset.mem_filter.mp hx
    exact ⟨(Nat.sub_pos_of_lt hl).ne',Nat.sub_le _ _,rfl,hr,hns x hl.le⟩
  refine Iff.trans ?_ (average n S F W hdata).symm
  constructor
  · rintro ⟨c,d,hl,h⟩
    have hlt : c^4+4*d^4+c^2*d^2 < n := by
      by_contra! hh
      have he : n-(c^4+4*d^4+c^2*d^2)=0 := by omega
      apply hf
      refine ⟨c,d,hl,?_⟩
      dsimp only
      rw [he,Nat.zero_div]
      exact ⟨0,rfl⟩
    obtain ⟨hc,hd⟩ := inside _ _ _ hlt
    exact ⟨(c,d),Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hc, Finset.mem_range.mpr hd⟩,
        hlt,necessary_class _ (Nat.sub_pos_of_lt hlt).ne' h⟩,h⟩
  rintro ⟨x,hx,h⟩
  exact ⟨x.1,x.2,(Finset.mem_filter.mp hx).2.1.le,h⟩

/-- The possible residues of a shift follow from the two bases mod 8. -/
lemma shift_mod (q : ℕ) (hq : ∃ c d : ℕ, q = c^4+4*d^4+c^2*d^2) :
    q%8 = 0 ∨ q%8 = 1 ∨ q%8 = 4 ∨ q%8 = 5 ∨ q%8 = 6 := by
  obtain ⟨c,d,rfl⟩ := hq
  have cert : ∀ a b : Fin 8,
      let r := (a.val^4+4*b.val^4+a.val^2*b.val^2)%8
      r=0 ∨ r=1 ∨ r=4 ∨ r=5 ∨ r=6 := by decide +kernel
  have e : (c^4+4*d^4+c^2*d^2)%8 = ((c%8)^4+4*(d%8)^4+(c%8)^2*(d%8)^2)%8 := by
    have h₁ : Nat.ModEq 8 c (c%8) := by simp [Nat.ModEq]
    have h₂ : Nat.ModEq 8 d (d%8) := by simp [Nat.ModEq]
    exact ((h₁.pow 4).add ((h₂.pow 4).mul_left 4)).add ((h₁.pow 2).mul (h₂.pow 2))
  rw [e]
  exact cert ⟨c%8,by omega⟩ ⟨d%8,by omega⟩


/-- For the two odd progressions the filter on the odd part is
automatic or impossible unless the shift is 1 mod 4. -/
lemma sieve (n : ℕ) (hn : n%4=1) :
    let Q := fun x : ℕ × ℕ => x.1^4+4*x.2^4+x.1^2*x.2^2
    let F := fun x : ℕ × ℕ => n-Q x
    let W := fun x : ℕ × ℕ => F x / 2^(F x).factorization 2
    let S := ((Finset.range (n.sqrt.sqrt+1)) ×ˢ (Finset.range (n.sqrt.sqrt+1))).filter
      fun x => Q x < n ∧ (W x%8=1 ∨ W x%8=3)
    S = ((Finset.range (n.sqrt.sqrt+1)) ×ˢ (Finset.range (n.sqrt.sqrt+1))).filter
      fun x => Q x < n ∧ ((n%8=1 ∧ (Q x%8=0 ∨ Q x%8=6)) ∨
        (n%8=5 ∧ Q x%8=4) ∨ (Q x%4=1 ∧ (W x%8=1 ∨ W x%8=3))) := by
  intro Q F W S
  ext x
  unfold S
  simp only [Finset.mem_filter]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro hl
  have hq := shift_mod (Q x) ⟨x.1,x.2,rfl⟩
  by_cases he : Q x%4=1
  · have hno : Q x%8 ≠ 0 ∧ Q x%8 ≠ 6 ∧ Q x%8 ≠ 4 := by omega
    simp only [he,hno.1,hno.2.1,hno.2.2,true_and,or_self,and_false,false_or]
  have hd : ¬2 ∣ F x := by unfold F;omega
  have hw : W x=n-Q x := by
    unfold W
    rw [Nat.factorization_eq_zero_of_not_dvd hd,pow_zero,Nat.div_one]
  rw [hw]
  omega

lemma easier (h : OMA.R_oeis_a352627_R2_H1_R1.H2) (n : ℕ) (hl : 16777216 ≤ n)
    (ho : n%4=1) (hf : ∀ k : ℕ, 1 < k → ¬ k^4 ∣ n) :
    ∃ c d : ℕ, c^4+4*d^4+c^2*d^2 ≤ n ∧
      (∀ p ∈ (n-(c^4+4*d^4+c^2*d^2)).primeFactors, p%8=5 ∨ p%8=7 → Even (padicValNat p (n-(c^4+4*d^4+c^2*d^2)))) := by
  by_contra hn
  apply hn
  apply h n (by omega) ho hf
  intro c d hc hd
  by_contra! h'
  have h₁ := Nat.pow_le_pow_left hc 4
  have h₂ := Nat.pow_le_pow_left hd 4
  have h₃ := Nat.mul_le_mul (Nat.pow_le_pow_left hc 2) (Nat.pow_le_pow_left hd 2)
  norm_num at h₁ h₂ h₃
  exact hn ⟨c,d,by omega,h'⟩

lemma form1 (n : ℕ) (hn : n%8=1) (hf : ¬ (∃ c d : ℕ, c^4+4*d^4+c^2*d^2 ≤ n ∧
      let m := n-(c^4+4*d^4+c^2*d^2)
      IsSquare (m / 2^m.factorization 2))) :
    (∃ c d : ℕ, c^4+4*d^4+c^2*d^2 ≤ n ∧
      (∀ p ∈ (n-(c^4+4*d^4+c^2*d^2)).primeFactors, p%8=5 ∨ p%8=7 → Even (padicValNat p (n-(c^4+4*d^4+c^2*d^2))))) ↔
    (let Q := fun x : ℕ × ℕ => x.1^4+4*x.2^4+x.1^2*x.2^2
    let F := fun x : ℕ × ℕ => n-Q x
    let W := fun x : ℕ × ℕ => F x / 2^(F x).factorization 2
    let S := ((Finset.range (n.sqrt.sqrt+1)) ×ˢ (Finset.range (n.sqrt.sqrt+1))).filter
      fun x => Q x < n ∧ ((Q x%8=0 ∨ Q x%8=6) ∨ (Q x%4=1 ∧ (W x%8=1 ∨ W x%8=3)))
    0 < (S.card : ℤ) + ∑ j ∈ Finset.Icc 2 n.sqrt,
      ZMod.χ₈' j * ((S.filter fun x => j^2 < W x ∧ j ∣ F x).card : ℤ)) := by
  have hr := reduction n hf
  have he := sieve n (by omega)
  dsimp only at hr he
  rw [he] at hr
  simpa only [hn,show (1:ℕ) ≠ 5 by decide,eq_self,true_and,false_and,false_or] using hr

def H1 : Prop :=
  ∀ n : ℕ, 16777216 ≤ n → n%8=1 →
    (∀ k : ℕ, 1 < k → ¬ k^4 ∣ n) →
    ¬ (∃ c d : ℕ, c^4+4*d^4+c^2*d^2 ≤ n ∧
      let m := n-(c^4+4*d^4+c^2*d^2)
      IsSquare (m / 2^m.factorization 2)) →
    let Q := fun x : ℕ × ℕ => x.1^4+4*x.2^4+x.1^2*x.2^2
    let F := fun x : ℕ × ℕ => n-Q x
    let W := fun x : ℕ × ℕ => F x / 2^(F x).factorization 2
    let S := ((Finset.range (n.sqrt.sqrt+1)) ×ˢ (Finset.range (n.sqrt.sqrt+1))).filter
      fun x => Q x < n ∧ ((Q x%8=0 ∨ Q x%8=6) ∨ (Q x%4=1 ∧ (W x%8=1 ∨ W x%8=3)))
    0 < (S.card : ℤ) + ∑ j ∈ Finset.Icc 2 n.sqrt,
      ZMod.χ₈' j * ((S.filter fun x => j^2 < W x ∧ j ∣ F x).card : ℤ)

lemma form5 (n : ℕ) (hn : n%8=5) (hf : ¬ (∃ c d : ℕ, c^4+4*d^4+c^2*d^2 ≤ n ∧
      let m := n-(c^4+4*d^4+c^2*d^2)
      IsSquare (m / 2^m.factorization 2))) :
    (∃ c d : ℕ, c^4+4*d^4+c^2*d^2 ≤ n ∧
      (∀ p ∈ (n-(c^4+4*d^4+c^2*d^2)).primeFactors, p%8=5 ∨ p%8=7 → Even (padicValNat p (n-(c^4+4*d^4+c^2*d^2))))) ↔
    (let Q := fun x : ℕ × ℕ => x.1^4+4*x.2^4+x.1^2*x.2^2
    let F := fun x : ℕ × ℕ => n-Q x
    let W := fun x : ℕ × ℕ => F x / 2^(F x).factorization 2
    let S := ((Finset.range (n.sqrt.sqrt+1)) ×ˢ (Finset.range (n.sqrt.sqrt+1))).filter
      fun x => Q x < n ∧ (Q x%8=4 ∨ (Q x%4=1 ∧ (W x%8=1 ∨ W x%8=3)))
    0 < (S.card : ℤ) + ∑ j ∈ Finset.Icc 2 n.sqrt,
      ZMod.χ₈' j * ((S.filter fun x => j^2 < W x ∧ j ∣ F x).card : ℤ)) := by
  have hr := reduction n hf
  have he := sieve n (by omega)
  dsimp only at hr he
  rw [he] at hr
  simpa only [hn,show (5:ℕ) ≠ 1 by decide,eq_self,true_and,false_and,false_or] using hr

def H2 : Prop :=
  ∀ n : ℕ, 16777216 ≤ n → n%8=5 →
    (∀ k : ℕ, 1 < k → ¬ k^4 ∣ n) →
    ¬ (∃ c d : ℕ, c^4+4*d^4+c^2*d^2 ≤ n ∧
      let m := n-(c^4+4*d^4+c^2*d^2)
      IsSquare (m / 2^m.factorization 2)) →
    let Q := fun x : ℕ × ℕ => x.1^4+4*x.2^4+x.1^2*x.2^2
    let F := fun x : ℕ × ℕ => n-Q x
    let W := fun x : ℕ × ℕ => F x / 2^(F x).factorization 2
    let S := ((Finset.range (n.sqrt.sqrt+1)) ×ˢ (Finset.range (n.sqrt.sqrt+1))).filter
      fun x => Q x < n ∧ (Q x%8=4 ∨ (Q x%4=1 ∧ (W x%8=1 ∨ W x%8=3)))
    0 < (S.card : ℤ) + ∑ j ∈ Finset.Icc 2 n.sqrt,
      ZMod.χ₈' j * ((S.filter fun x => j^2 < W x ∧ j ∣ F x).card : ℤ)

theorem main : H1 → H2 → OMA.R_oeis_a352627_R2_H1_R1.H2 := by
  intro h₁ h₂ n hn ho hp _
  by_cases hl : n < 16777216
  · obtain ⟨c,d,_,_,h⟩ := box n (by omega) hl ho
    exact ⟨c,d,h⟩
  by_cases hf : ∃ c d : ℕ, c^4+4*d^4+c^2*d^2 ≤ n ∧
      let m := n-(c^4+4*d^4+c^2*d^2)
      IsSquare (m / 2^m.factorization 2)
  · exact square_shift n hf
  rcases show n%8=1 ∨ n%8=5 by omega with h|h
  · exact (form1 n h hf).mpr (h₁ n (by omega) h hp hf)
  exact (form5 n h hf).mpr (h₂ n (by omega) h hp hf)

theorem converse (h : OMA.R_oeis_a352627_R2_H1_R1.H2) : H1 ∧ H2 := by
  constructor
  · intro n hn ho hp hf
    exact (form1 n ho hf).mp (easier h n hn (by omega) hp)
  intro n hn ho hp hf
  exact (form5 n ho hf).mp (easier h n hn (by omega) hp)


/-- Uniform main term bound on the entire residual range. -/
theorem grid_bound (n : ℕ) (hn : 16777216 ≤ n) (ho : n%4=1) :
    let Q := fun x : ℕ × ℕ => x.1^4+4*x.2^4+x.1^2*x.2^2
    let F := fun x : ℕ × ℕ => n-Q x
    let W := fun x : ℕ × ℕ => F x / 2^(F x).factorization 2
    let S := ((Finset.range (n.sqrt.sqrt+1)) ×ˢ (Finset.range (n.sqrt.sqrt+1))).filter
      fun x => Q x < n ∧ (W x%8=1 ∨ W x%8=3)
    n.sqrt < 24*S.card := by
  intro Q F W S
  let L := (n/384).sqrt.sqrt
  have test (a : ℕ) : a ≤ L ↔ a^4*384 ≤ n := by
    unfold L
    rw [Nat.le_sqrt,Nat.le_sqrt,Nat.le_div_iff_mul_le (by decide)]
    ring_nf
  have h₁ : 384*L^4 ≤ n := by rw [mul_comm];exact (test _).mp le_rfl
  have h₂ : n < (L+1)^4*384 := lt_of_not_ge fun h => by
    have := (test _).mpr h
    omega
  have h₃ : 14 ≤ L := (test _).mpr (by omega)
  have h₄ : n.sqrt < 20*(L+1)^2 := by
    rw [Nat.sqrt_lt]
    exact h₂.trans_le (by nlinarith [Nat.zero_le ((L+1)^4)])
  have h₅ : 20*(L+1)^2 ≤ 24*L^2 := by nlinarith
  have h₆ : L^2 ≤ S.card := main_term n L ho h₁
  omega

/-- In particular, even a negative contribution of the nontrivial
moduli of magnitude at most floor(sqrt n)/24 is tolerable. -/
theorem sufficient (n : ℕ) (hn : 16777216 ≤ n) (ho : n%4=1)
    (h : let Q := fun x : ℕ × ℕ => x.1^4+4*x.2^4+x.1^2*x.2^2
    let F := fun x : ℕ × ℕ => n-Q x
    let W := fun x : ℕ × ℕ => F x / 2^(F x).factorization 2
    let S := ((Finset.range (n.sqrt.sqrt+1)) ×ˢ (Finset.range (n.sqrt.sqrt+1))).filter
      fun x => Q x < n ∧ (W x%8=1 ∨ W x%8=3)
    0 - (n.sqrt : ℤ) ≤ 24 * (∑ j ∈ Finset.Icc 2 n.sqrt,
      ZMod.χ₈' j * ((S.filter fun x => j^2 < W x ∧ j ∣ F x).card : ℤ))) :
    ∃ c d : ℕ, c^4+4*d^4+c^2*d^2 ≤ n ∧
      (∀ p ∈ (n-(c^4+4*d^4+c^2*d^2)).primeFactors, p%8=5 ∨ p%8=7 → Even (padicValNat p (n-(c^4+4*d^4+c^2*d^2)))) := by
  by_cases hf : ∃ c d : ℕ, c^4+4*d^4+c^2*d^2 ≤ n ∧
      let m := n-(c^4+4*d^4+c^2*d^2)
      IsSquare (m / 2^m.factorization 2)
  · exact square_shift n hf
  have hg := grid_bound n hn ho
  apply (reduction n hf).mpr
  dsimp only at hg h ⊢
  omega

end OMA.R_oeis_a352627_R2_H1_R1_H2_R1
