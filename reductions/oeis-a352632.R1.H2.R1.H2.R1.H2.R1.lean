import OMAReductions.R_oeis_a352632_R1_H2_R1_H2_R1

-- Source: https://oeis.org/A352632 (Sun, 25 March 2022)
-- Credit: @dogaozden, @Alewawa, @kimihiro64 (parent reductions)
-- Credit: @kumagi (dyadic criterion and the square-divisor test)
-- Builds on my https://github.com/lefttosolve2/open-math-agents/pull/383728
-- Geometric bitsets from my https://github.com/lefttosolve2/open-math-agents/pull/383613
-- The shift/OR convolution uses the method of @chenran818 in
-- https://github.com/lefttosolve2/open-math-agents/pull/183579
-- also adapted in my https://github.com/lefttosolve2/open-math-agents/pull/383392

/-!
# A352632 for n congruent to 2 modulo 4

For even inputs 2q and even c, divide the product by two. The new
factor interval is open at both ends and has ratio four. This gives
a single geometric row starting at x(x+1) for each x.

For the tail write the shifted product as 2^k w with w odd. The
factor ratio bound on w is K = 2^(k+1). For nonsquare w, a failed
search requires a prime p at least K times the product of all the
smaller prime factors of w, counted with multiplicity. For w = z² and
odd k, use the multiplicative gaps between divisors of z instead.
The two remaining hypotheses split by the original input modulo 8.
-/

namespace OMA.R_oeis_a352632_R1_H2_R1_H2_R1_H2_R1

lemma geometric (u k : ℕ) (hu : 0 < u) :
    (2^u-1)*((2^(u*k)-1)/(2^u-1))+1 = 2^(u*k) ∧
    (∀ i : ℕ, ((2^(u*k)-1)/(2^u-1)).testBit i = true →
      ∃ j : ℕ, j < k ∧ i = u*j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    let q := (2^(u*k)-1)/(2^u-1)
    have hp : 1 < 2^u := lt_of_le_of_lt hu (Nat.lt_two_pow_self)
    have eq : (2^u-1)*q+1 = 2^(u*k) := ih.1
    have he : (2^u-1)*(1+(q <<< u))+1 = 2^(u*(k+1)) := by
      rw [Nat.shiftLeft_eq,mul_add u k,mul_one,pow_add,← eq]
      have hlow : 2^u-1+1 = 2^u := by omega
      linarith
    have hq : (2^(u*(k+1))-1)/(2^u-1) = 1+(q <<< u) :=
      Nat.div_eq_of_eq_mul_right (by omega) (by omega)
    rw [hq]
    refine ⟨he,?_⟩
    intro i h
    cases i with
    | zero => exact ⟨0,by omega,by simp⟩
    | succ i =>
      have h2 : 2 ∣ (q <<< u) := by
        rw [Nat.shiftLeft_eq]
        exact dvd_mul_of_dvd_right (dvd_pow_self 2 hu.ne') _
      have hbit : (q <<< u).testBit (i+1) = true := by
        rw [Nat.testBit_succ] at h ⊢
        rwa [show (q <<< u)/2 = (1+(q <<< u))/2 by omega]
      rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hbit
      obtain ⟨j,hj,hj'⟩ := ih.2 _ hbit.2
      refine ⟨j+1,by omega,?_⟩
      rw [mul_add,mul_one]
      omega

lemma row (x i : ℕ) (hx : 0 < x)
    (hit : (((((1 <<< (x*(3*x-1)))-1)/((1 <<< x)-1)) <<< (x*(x+1))) : ℕ).testBit i = true) :
    ∃ y : ℕ, x < y ∧ y < 4*x ∧ i=x*y := by
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hit
  simp only [Nat.shiftLeft_eq,one_mul] at hit
  obtain ⟨j,hj,he⟩ := (geometric x (3*x-1) hx).2 _ hit.2
  exact ⟨x+1+j,by omega,by omega,by rw [mul_add x (x+1)];omega⟩

lemma low_bits (v n m : ℕ) (hn : 0 < n) (hl : n < m)
    (ha : n ≠ 1) (hb : n ≠ 5) (hc : n ≠ 47) (hd : n ≠ 202)
    (he : (v ||| 1 ||| (1 <<< 1) ||| (1 <<< 5) ||| (1 <<< 47) ||| (1 <<< 202)) % (1 <<< m) = (1 <<< m)-1) :
    v.testBit n = true := by
  have ht := congrArg (fun x : ℕ => x.testBit n) he
  simp only [Nat.shiftLeft_eq,one_mul] at ht
  rw [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one] at ht
  have hzero : Nat.testBit 1 n = false := by
    simpa [Ne.symm hn.ne'] using (Nat.testBit_two_pow (n:=0) (m:=n))
  simp only [Nat.testBit_or,Nat.testBit_two_pow] at ht
  simp [hl,hzero,ha.symm,hb.symm,hc.symm,hd.symm] at ht
  exact ht

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem finitePrefix (q : ℕ) (hn : 0 < q) (hl : q ≤ 67108864)
    (ha : q ≠ 1) (hb : q ≠ 5) (hc : q ≠ 47) (hd : q ≠ 202) :
    ∃ a d x y : ℕ, 0 < x ∧ x ≤ 1130 ∧ x < y ∧ y < 4*x ∧
      q = x*y + 8*a^4 + d^4 := by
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


  let rows (L : List ℕ) : ℕ :=
    L.foldr (fun k s =>
      let x := k+1
      ((((1 <<< (x*(3*x-1)))-1)/((1 <<< x)-1)) <<< (x*(x+1))) ||| s) 0
  have rows_test (L : List ℕ) (i : ℕ) (h : (rows L).testBit i = true) :
      ∃ k ∈ L, ∃ y : ℕ, k+1 < y ∧ y < 4*(k+1) ∧ i=(k+1)*y := by
    induction L with
    | nil => simp [rows] at h
    | cons k L ih =>
      simp only [rows,List.foldr_cons,Nat.testBit_or,Bool.or_eq_true] at h
      rcases h with h|h
      · exact ⟨k,List.mem_cons_self,row (k+1) i (by omega) h⟩
      obtain ⟨a,ha,t⟩ := ih h
      exact ⟨a,List.mem_cons_of_mem _ ha,t⟩
  let A := (List.range 54).map (fun a => 8*a^4)
  let B := (List.range 91).map (fun d => d^4)
  let V := shifts B (shifts A (rows (List.range 1130)))
  have he : (V ||| 1 ||| (1 <<< 1) ||| (1 <<< 5) ||| (1 <<< 47) ||| (1 <<< 202)) % (1 <<< 67108865) =
      (1 <<< 67108865)-1 := by decide +kernel
  have hit := low_bits V q 67108865 hn (by omega) ha hb hc hd he
  obtain ⟨b,hbL,hbn,ha⟩ := (shifts_test _ _ _).mp hit
  obtain ⟨a,haL,han,ht⟩ := (shifts_test _ _ _).mp ha
  obtain ⟨k,hk,y,hy,hh,hp⟩ := rows_test (List.range 1130) _ ht
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp haL
  obtain ⟨d,_,rfl⟩ := List.mem_map.mp hbL
  simp only [List.mem_range] at hk
  exact ⟨c,d,k+1,y,by omega,by omega,hy,hh,by omega⟩

/-- Convert between the parent condition and a positive product. -/
lemma balanced (n : ℕ) :
    (∃ c d u : ℕ, c^4+2*d^4 < n ∧
      let m := n-(c^4+2*d^4)
      u ∣ m ∧ u^2 ≤ m ∧ m < 2*u^2) ↔
    (∃ c d u v : ℕ, 0 < u ∧ u ≤ v ∧ v < 2*u ∧ n = u*v+c^4+2*d^4) := by
  constructor
  · rintro ⟨c,d,u,hl,hd,hu,hv⟩
    obtain ⟨v,he⟩ := hd
    have hp : 0 < u := Nat.pos_of_ne_zero (by intro e;rw [e,zero_mul] at he;omega)
    refine ⟨c,d,u,v,hp,?_,?_,by omega⟩
    · apply (Nat.mul_le_mul_left_iff hp).mp
      rwa [← he,← sq]
    apply (Nat.mul_lt_mul_left hp).mp
    rw [← he]
    nlinarith
  rintro ⟨c,d,u,v,hp,hu,hv,he⟩
  have hpos := Nat.mul_pos hp (hp.trans_le hu)
  have e : n-(c^4+2*d^4) = u*v := by omega
  refine ⟨c,d,u,by omega,?_,?_,?_⟩
  · exact ⟨v,e⟩
  · rw [e,sq]
    exact Nat.mul_le_mul_left _ hu
  rw [e]
  nlinarith


theorem twice (q : ℕ) :
    (∃ u v : ℕ, 0 < u ∧ u ≤ v ∧ v < 2*u ∧ 2*q=u*v) ↔
    (∃ x y : ℕ, 0 < x ∧ x < y ∧ y < 4*x ∧ q=x*y) := by
  constructor
  · rintro ⟨u,v,hu,hl,hh,he⟩
    rcases Nat.prime_two.dvd_mul.mp (show 2 ∣ u*v from ⟨q,he.symm⟩) with ⟨x,rfl⟩|⟨x,rfl⟩
    · exact ⟨x,v,by omega,by omega,by omega,by linarith⟩
    exact ⟨x,u,by omega,by omega,by omega,by linarith⟩
  rintro ⟨x,y,hx,hl,hh,rfl⟩
  by_cases h : y < 2*x
  · exact ⟨y,2*x,by omega,by omega,by omega,by ring⟩
  exact ⟨2*x,y,by omega,by omega,by omega,by ring⟩


theorem even_first (q : ℕ) :
    (∃ a d u v : ℕ, 0 < u ∧ u ≤ v ∧ v < 2*u ∧ 2*q=u*v+(2*a)^4+2*d^4) ↔
    (∃ a d x y : ℕ, 0 < x ∧ x < y ∧ y < 4*x ∧ q=x*y+8*a^4+d^4) := by
  constructor
  · rintro ⟨a,d,u,v,hu,hl,hh,he⟩
    have h : 2*(q-(8*a^4+d^4))=u*v := by
      have : 2*q=u*v+2*(8*a^4+d^4) := by linarith
      omega
    obtain ⟨x,y,hx,hy,ht,heq⟩ := (twice _).mp ⟨u,v,hu,hl,hh,h⟩
    exact ⟨a,d,x,y,hx,hy,ht,by linarith⟩
  rintro ⟨a,d,x,y,hx,hy,ht,rfl⟩
  obtain ⟨u,v,hu,hl,hh,he⟩ := (twice (x*y)).mpr ⟨x,y,hx,hy,ht,rfl⟩
  exact ⟨a,d,u,v,hu,hl,hh,by linarith⟩

set_option maxHeartbeats 0 in
lemma holes (q : ℕ) (h : q=1 ∨ q=5 ∨ q=47 ∨ q=202) :
    ¬ (∃ a d u v : ℕ, 0 < u ∧ u ≤ v ∧ v < 2*u ∧ 2*q=u*v+(2*a)^4+2*d^4) := by
  rw [even_first]
  rintro ⟨a,d,x,y,hx,hy,ht,he⟩
  have ha : a < 3 := by
    by_contra! hh
    have := Nat.pow_le_pow_left hh 4
    omega
  have hd : d < 4 := by
    by_contra! hh
    have := Nat.pow_le_pow_left hh 4
    omega
  have hu : x < 15 := by
    by_contra! hh
    have := Nat.mul_le_mul hh (hh.trans hy.le)
    omega
  have test : ∀ a : Fin 3, ∀ d : Fin 4, ∀ x : Fin 15, ∀ i : Fin 4,
      let q := if i.val=0 then 1 else if i.val=1 then 5 else if i.val=2 then 47 else 202
      let m := q-(8*a.val^4+d.val^4)
      ¬ (0 < x.val ∧ x.val ∣ m ∧ x.val < m/x.val ∧ m/x.val < 4*x.val) := by decide +kernel
  let i : Fin 4 := if q=1 then 0 else if q=5 then 1 else if q=47 then 2 else 3
  have eq : (if i.val=0 then 1 else if i.val=1 then 5 else if i.val=2 then 47 else 202) = q := by
    unfold i
    rcases h with rfl|rfl|rfl|rfl <;> decide
  have bad := test ⟨a,ha⟩ ⟨d,hd⟩ ⟨x,hu⟩ i
  dsimp only at bad
  rw [eq,show q-(8*a^4+d^4)=x*y by omega,Nat.mul_div_cancel_left y hx] at bad
  exact bad ⟨hx,dvd_mul_right _ _,hy,ht⟩

/-- Among positive even inputs up to 2^27, precisely 2, 10, 94 and 404
require the first fourth-power variable to be odd. -/
theorem classified (q : ℕ) (hq : 0 < q) (hl : q ≤ 67108864) :
    (∃ a d u v : ℕ, 0 < u ∧ u ≤ v ∧ v < 2*u ∧ 2*q=u*v+(2*a)^4+2*d^4) ↔
    q ≠ 1 ∧ q ≠ 5 ∧ q ≠ 47 ∧ q ≠ 202 := by
  constructor
  · intro h
    by_contra! hn
    exact holes q (by omega) h
  rintro ⟨ha,hb,hc,hd⟩
  obtain ⟨a,d,x,y,hx,_,hy,ht,he⟩ := finitePrefix q hq hl ha hb hc hd
  exact (even_first q).mpr ⟨a,d,x,y,hx,hy,ht,he⟩

theorem full_prefix (q : ℕ) (hq : 0 < q) (hl : q ≤ 67108864) :
    ∃ c d u v : ℕ, 0 < u ∧ u ≤ v ∧ v < 2*u ∧ 2*q = u*v+c^4+2*d^4 := by
  by_cases h : q ≠ 1 ∧ q ≠ 5 ∧ q ≠ 47 ∧ q ≠ 202
  · obtain ⟨a,d,u,v,hu,hv,ht,he⟩ := (classified q hq hl).mpr h
    exact ⟨2*a,d,u,v,hu,hv,ht,he⟩
  rcases show q=1 ∨ q=5 ∨ q=47 ∨ q=202 by omega with rfl|rfl|rfl|rfl
  · exact ⟨1,0,1,1,by decide⟩
  · exact ⟨1,0,3,3,by decide⟩
  · exact ⟨1,1,7,13,by decide⟩
  exact ⟨3,0,17,19,by decide⟩


lemma split_twos (k w u v : ℕ) (he : 2^k*w=u*v) :
    ∃ i j x y : ℕ, i+j=k ∧ u=2^i*x ∧ v=2^j*y ∧ w=x*y := by
  induction k generalizing u v with
  | zero => exact ⟨0,0,u,v,rfl,by simp,by simp,by simpa using he⟩
  | succ k ih =>
    rw [pow_succ] at he
    rcases Nat.prime_two.dvd_mul.mp (show 2 ∣ u*v from ⟨2^k*w,by linarith⟩)
      with ⟨a,rfl⟩|⟨a,rfl⟩
    · obtain ⟨i,j,x,y,hk,hx,hy,h⟩ := ih a v (by linarith)
      exact ⟨i+1,j,x,y,by omega,by rw [hx,pow_succ];ring,hy,h⟩
    obtain ⟨i,j,x,y,hk,hx,hy,h⟩ := ih u a (by linarith)
    exact ⟨i,j+1,x,y,by omega,hx,by rw [hy,pow_succ];ring,h⟩

lemma unscale (k w : ℕ) (h : ∃ u v : ℕ, 0 < u ∧ u ≤ v ∧ v < 2*u ∧ 2^k*w = u*v) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ y < 2^(k+1)*x ∧ (k%2=0 ∨ x<y) ∧ w=x*y := by
  obtain ⟨u,v,hu,hl,hh,he⟩ := h
  obtain ⟨i,j,x,y,hk,rfl,rfl,hw⟩ := split_twos k w u v he
  have hx : 0 < x := Nat.pos_of_ne_zero (by intro e;rw [e,mul_zero] at hu;omega)
  have hy : 0 < y := Nat.pos_of_ne_zero (by intro e;rw [e,mul_zero] at hl;omega)
  have hi : x ≤ 2^i*x := Nat.le_mul_of_pos_left _ (by positivity)
  have hj : y ≤ 2^j*y := Nat.le_mul_of_pos_left _ (by positivity)
  have hd : x=y → k%2=0 := by
    rintro rfl
    have h₁ : i ≤ j := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      ((Nat.mul_le_mul_right_iff hx).mp hl)
    have h₂ : j ≤ i := by
      by_contra! lt
      have := Nat.mul_le_mul_right x (Nat.pow_le_pow_right (by decide : 0 < 2)
        (show i+1 ≤ j from lt))
      rw [pow_succ] at this
      linarith
    omega
  rcases le_total x y with h|h
  · refine ⟨x,y,hx,h,?_,by omega,hw⟩
    apply (hj.trans_lt hh).trans_le
    rw [pow_succ,mul_comm (2^k),mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
      (by decide) (by omega)))
  refine ⟨y,x,hy,h,?_,by omega,hw.trans (mul_comm _ _)⟩
  apply (hi.trans hl).trans_lt
  exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by decide) (by omega)) hy

lemma rescale (k w : ℕ) (ho : w%2=1) (h : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ y < 2^(k+1)*x ∧ (k%2=0 ∨ x<y) ∧ w=x*y) :
    ∃ u v : ℕ, 0 < u ∧ u ≤ v ∧ v < 2*u ∧ 2^k*w = u*v := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    obtain ⟨x,y,hx,hl,hh,hd,rfl⟩ := h
    match k with
    | 0 => exact ⟨x,y,hx,hl,by simpa using hh,by simp⟩
    | 1 =>
      rw [pow_one,twice]
      exact ⟨x,y,hx,by omega,by simpa using hh,rfl⟩
    | k+2 =>
      by_cases hb : y < 2^(k+1)*x
      · obtain ⟨u,v,hu,hv,ht,he⟩ := ih k (by omega) ⟨x,y,hx,hl,hb,by omega,rfl⟩
        refine ⟨2*u,2*v,by omega,by omega,by omega,?_⟩
        rw [pow_add]
        linarith
      have hne : y ≠ 2^(k+1)*x := by
        intro e
        have : 2 ∣ x*y := ⟨x*2^k*x,by rw [e,pow_succ];ring⟩
        omega
      have e : 2^(k+2)*x=2*(2^(k+1)*x) := by rw [pow_succ 2 (k+1)]; ring
      have e' : 2^(k+2+1)*x=2*(2^(k+2)*x) := by rw [pow_succ 2 (k+2)]; ring
      have hp : 0 < 2^(k+2)*x := by positivity
      rcases le_total y (2^(k+2)*x) with h|h
      · exact ⟨y,2^(k+2)*x,by omega,h,by omega,by ring⟩
      exact ⟨2^(k+2)*x,y,hp,h,by omega,by ring⟩

/-- The ratio bound on the odd part doubles at each step.
The diagonal survives precisely at even valuations. -/
theorem dyadic (k w : ℕ) (ho : w%2=1) :
    (∃ u v : ℕ, 0 < u ∧ u ≤ v ∧ v < 2*u ∧ 2^k*w = u*v) ↔
    (∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ y < 2^(k+1)*x ∧ (k%2=0 ∨ x<y) ∧ w=x*y) := ⟨unscale k w,rescale k w ho⟩


/-- Divide x/z into lowest terms. When xy=z² its reduced numerator
and denominator both divide z. Conversely two close divisors suffice,
even when they have a common factor. -/
theorem square_spacing (L z : ℕ) (hz : 0 < z) :
    (∃ x y : ℕ, 0 < x ∧ x < y ∧ y < L^2*x ∧ z^2=x*y) ↔
    (∃ a b : ℕ, 0 < a ∧ a < b ∧ b < L*a ∧ a ∣ z ∧ b ∣ z) := by
  constructor
  · rintro ⟨x,y,hx,hl,hh,he⟩
    have h₁ : x < z := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp (by
      rw [he,sq]
      exact Nat.mul_lt_mul_of_pos_left hl hx)
    have h₂ : z < L*x := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp (by
      rw [he]
      calc
        x*y < x*(L^2*x) := Nat.mul_lt_mul_of_pos_left hh hx
        _ = (L*x)^2 := by ring)
    let g := Nat.gcd x z
    let a := x/g
    let b := z/g
    have hg : 0 < g := Nat.gcd_pos_of_pos_left z hx
    have ex : g*a=x := Nat.mul_div_cancel' (Nat.gcd_dvd_left x z)
    have ez : g*b=z := Nat.mul_div_cancel' (Nat.gcd_dvd_right x z)
    have hab : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hg
    have ha : 0 < a := Nat.pos_of_ne_zero (by intro e;rw [e,mul_zero] at ex;omega)
    refine ⟨a,b,ha,(Nat.mul_lt_mul_left hg).mp (by omega),?_,?_,⟨g,by rw [mul_comm,ez]⟩⟩
    · apply (Nat.mul_lt_mul_left hg).mp
      rwa [ez,mul_left_comm g L,ex]
    apply hab.dvd_of_dvd_mul_left
    refine ⟨y, Nat.mul_left_cancel hg ?_⟩
    rw [← mul_assoc,ez,← sq,he,← mul_assoc,ex]
  rintro ⟨a,b,ha,hl,hh,⟨r,hr⟩,⟨s,hs⟩⟩
  have hp : 0 < s := Nat.pos_of_ne_zero (by intro e;rw [e,mul_zero] at hs;omega)
  let x := a*s
  let y := b*r
  have hx : 0 < x := Nat.mul_pos ha hp
  have he : z^2=x*y := by
    dsimp [x,y]
    calc
      z^2 = (a*r)*(b*s) := by rw [← hr,← hs,sq]
      _ = _ := by ring
  have h₁ : x < z := by rw [hs];exact Nat.mul_lt_mul_of_pos_right hl hp
  have h₂ : z < L*x := by
    rw [hs]
    exact (Nat.mul_lt_mul_of_pos_right hh hp).trans_eq (mul_assoc _ _ _)
  refine ⟨x,y,hx,(Nat.mul_lt_mul_left hx).mp ?_,(Nat.mul_lt_mul_left hx).mp ?_,he⟩
  · rw [← he,← sq]
    exact Nat.pow_lt_pow_left h₁ (by decide)
  rw [← he,show x*(L^2*x)=(L*x)^2 by ring]
  exact Nat.pow_lt_pow_left h₂ (by decide)

/-- Odd valuation and square odd part: an exact test on the divisors
of the square root, with no product search and no diagonal. -/
theorem odd_square (j z : ℕ) (ho : z^2%2=1) :
    (∃ u v : ℕ, 0 < u ∧ u ≤ v ∧ v < 2*u ∧ 2^(2*j+1)*z^2 = u*v) ↔
    (∃ a b : ℕ, 0 < a ∧ a < b ∧ b < 2^(j+1)*a ∧ a ∣ z ∧ b ∣ z) := by
  have hz : 0 < z := Nat.pos_of_ne_zero (by intro e;rw [e] at ho;contradiction)
  rw [dyadic _ _ ho,← square_spacing (2^(j+1)) z hz,← pow_mul,
    show (j+1)*2=2*j+1+1 by omega]
  constructor
  · rintro ⟨x,y,hx,_,hh,hd,he⟩
    exact ⟨x,y,hx,by omega,hh,he⟩
  rintro ⟨x,y,hx,hl,hh,he⟩
  exact ⟨x,y,hx,hl.le,hh,.inr hl,he⟩


lemma separation (L : ℕ) (S : Finset ℕ)
    (hp : ∀ a ∈ S, 0 < a)
    (hs : ∀ a ∈ S, ∀ b ∈ S, a < b → L*a ≤ b)
    (hn : S.Nonempty) :
    ∃ a ∈ S, L^(S.card-1) ≤ a := by
  induction S using Finset.induction_on_max with
  | empty => simp at hn
  | insert b S h ih =>
    have hne : b ∉ S := fun hb => (lt_irrefl b) (h b hb)
    refine ⟨b,Finset.mem_insert_self _ _,?_⟩
    rw [Finset.card_insert_of_notMem hne,Nat.add_sub_cancel]
    by_cases he : S.Nonempty
    · have mem (a : ℕ) (ha : a ∈ S) : a ∈ insert b S := Finset.mem_insert_of_mem ha
      obtain ⟨a,ha,hl⟩ := ih (fun a ha => hp a (mem a ha))
        (fun a ha c hc => hs a (mem a ha) c (mem c hc)) he
      have heq : L^S.card = L*L^(S.card-1) := by
        have := Finset.card_pos.mpr he
        rw [mul_comm,← pow_succ,show S.card-1+1=S.card by omega]
      rw [heq]
      exact (Nat.mul_le_mul_left L hl).trans
        (hs a (mem a ha) b (Finset.mem_insert_self _ _) (h a ha))
    simp only [Finset.not_nonempty_iff_eq_empty.mp he,Finset.card_empty,pow_zero]
    exact hp b (Finset.mem_insert_self _ _)

/-- Many divisors force a short multiplicative gap. -/
lemma close_divisors (L z : ℕ) (hz : 0 < z)
    (h : z < L^(z.divisors.card-1)) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ b < L*a ∧ a ∣ z ∧ b ∣ z := by
  by_contra! hno
  have hs : ∀ a ∈ z.divisors, ∀ b ∈ z.divisors, a < b → L*a ≤ b := by
    intro a ha b hb hl
    exact le_of_not_gt (fun hh => hno a b (Nat.pos_of_mem_divisors ha) hl hh
      (Nat.dvd_of_mem_divisors ha) (Nat.dvd_of_mem_divisors hb))
  obtain ⟨a,ha,hb⟩ := separation L z.divisors (fun _ => Nat.pos_of_mem_divisors)
    hs ⟨z,Nat.mem_divisors_self z hz.ne'⟩
  exact (not_lt_of_ge (hb.trans (Nat.le_of_dvd hz (Nat.dvd_of_mem_divisors ha)))) h


/-- Process primes from largest to smallest. Multiplying the smaller
side by p cannot overshoot if p is strictly below K times the product
of the primes still to come. This allows primes much larger than K. -/
lemma distribute (K w a b : ℕ) (hw : 0 < w) (ha : 0 < a) (hb : a ≤ b)
    (h : b < K*(w*a))
    (good : ¬ (∃ p t r : ℕ, Nat.Prime p ∧ w=p*t*r ∧ K*t ≤ p ∧
      (∀ q : ℕ, Nat.Prime q → q ∣ r → p ≤ q))) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ y < K*x ∧ w*(a*b)=x*y := by
  induction w using Nat.strong_induction_on generalizing a b with
  | h w ih =>
    by_cases he : w=1
    · subst w
      exact ⟨a,b,ha,hb,by simpa using h,by simp⟩
    have hne : w.primeFactors.Nonempty := by
      obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd he
      exact ⟨q,Nat.mem_primeFactors.mpr ⟨hq,hd,hw.ne'⟩⟩
    let p := w.primeFactors.max' hne
    have hp : p ∈ w.primeFactors := Finset.max'_mem _ _
    have hmax (q : ℕ) (hq : Nat.Prime q) (hd : q ∣ w) : q ≤ p :=
      Finset.le_max' _ _ (Nat.mem_primeFactors.mpr ⟨hq,hd,hw.ne'⟩)
    obtain ⟨hpr,⟨t,ht⟩,_⟩ := Nat.mem_primeFactors.mp hp
    have ht0 : 0 < t := Nat.pos_of_ne_zero (by intro e;rw [e,mul_zero] at ht;omega)
    have htw : t < w := by
      calc
        t < p*t := by simpa using Nat.mul_lt_mul_of_pos_right hpr.one_lt ht0
        _ = w := ht.symm
    have hbound : p < K*t := by
      by_contra! hh
      exact good ⟨p,t,1,hpr,by simpa using ht,hh,fun q hq hd => False.elim (hq.not_dvd_one hd)⟩
    have hgood : ¬ (∃ p s r : ℕ, Nat.Prime p ∧ t=p*s*r ∧ K*s ≤ p ∧
      (∀ q : ℕ, Nat.Prime q → q ∣ r → p ≤ q)) := by
      rintro ⟨q,s,r,hq,hqr,hks,hr⟩
      have hqp : q ≤ p := hmax q hq ⟨p*s*r,by rw [ht,hqr];ring⟩
      refine good ⟨q,s,r*p,hq,by rw [ht,hqr];ring,hks,?_⟩
      intro z hz hd
      rcases hz.dvd_mul.mp hd with hzr|hzp
      · exact hr z hz hzr
      rwa [(Nat.prime_dvd_prime_iff_eq hz hpr).mp hzp]
    rcases le_total (p*a) b with hpa|hpa
    · have hh : b < K*(t*(p*a)) := by
        rw [show t*(p*a)=w*a by rw [ht];ring]
        exact h
      obtain ⟨x,y,hx,hy,hh,eq⟩ := ih t htw (p*a) b ht0 (Nat.mul_pos hpr.pos ha) hpa hh hgood
      exact ⟨x,y,hx,hy,hh,by rw [← eq,ht];ring⟩
    have hh : p*a < K*(t*b) := calc
      p*a < K*t*a := Nat.mul_lt_mul_of_pos_right hbound ha
      _ ≤ K*t*b := Nat.mul_le_mul_left _ hb
      _ = _ := mul_assoc _ _ _
    obtain ⟨x,y,hx,hy,hh,eq⟩ := ih t htw b (p*a) ht0 (ha.trans_le hb) hpa hh hgood
    exact ⟨x,y,hx,hy,hh,by rw [← eq,ht];ring⟩


/-- If there is a prime gap but a balanced pair still exists, both
factors must reach the large prime, and the upper tail is nonempty. -/
lemma gap_filter (K w x y : ℕ) (hx : 0 < x) (hl : x ≤ y)
    (hh : y < K*x) (he : w=x*y) (hg : ∃ p t r : ℕ, Nat.Prime p ∧ w=p*t*r ∧ K*t ≤ p ∧
      (∀ q : ℕ, Nat.Prime q → q ∣ r → p ≤ q)) :
    ∃ p t r : ℕ, Nat.Prime p ∧ w=p*t*r ∧ K*t ≤ p ∧ p ≤ x ∧ 1 < r ∧
      (∀ q : ℕ, Nat.Prime q → q ∣ r → p ≤ q) := by
  obtain ⟨p,t,r,hp,hw,hk,hr⟩ := hg
  have py : p ≤ y := by
    have h : p ∣ x*y := ⟨t*r,by rw [← he,hw,mul_assoc]⟩
    rcases hp.dvd_mul.mp h with h|h
    · exact (Nat.le_of_dvd hx h).trans hl
    exact Nat.le_of_dvd (hx.trans_le hl) h
  have ht : t < x := by
    by_contra! h
    have := Nat.mul_le_mul_left K h
    omega
  have ht0 : 0 < t := Nat.pos_of_ne_zero (by
    intro e
    have := Nat.mul_pos hx (hx.trans_le hl)
    rw [e,mul_zero,zero_mul] at hw
    omega)
  have he' : x*y=t*(p*r) := by rw [← he,hw];ring
  obtain ⟨a,b,ha,hb,hab⟩ := Nat.dvd_mul.mp (show x ∣ t*(p*r) from ⟨y,he'.symm⟩)
  have hbt : b ≠ 1 := by
    intro h
    rw [h,mul_one] at hab
    have := Nat.le_of_dvd ht0 ha
    omega
  obtain ⟨q,hq,hqb⟩ := Nat.exists_prime_and_dvd hbt
  have hpq : p ≤ q := by
    rcases hq.dvd_mul.mp (hqb.trans hb) with h|h
    · rw [(Nat.prime_dvd_prime_iff_eq hq hp).mp h]
    exact hr q hq h
  have hpx : p ≤ x :=
    hpq.trans (Nat.le_of_dvd hx (hqb.trans ⟨a,by rw [mul_comm,hab]⟩))
  refine ⟨p,t,r,hp,hw,hk,hpx,?_,hr⟩
  by_contra! h
  have hpr : p*r ≤ y := (Nat.mul_le_mul_left p h).trans (by simpa using py)
  have := Nat.mul_le_mul_left t hpr
  have := Nat.mul_lt_mul_of_pos_right ht (hx.trans_le hl)
  omega

lemma no_gap (k w : ℕ) (ho : w%2=1)
    (hd : k%2=0 ∨ ¬ IsSquare w)
    (hg : ¬ (∃ p t r : ℕ, Nat.Prime p ∧ w=p*t*r ∧ 2^(k+1)*t ≤ p ∧
      (∀ q : ℕ, Nat.Prime q → q ∣ r → p ≤ q))) :
    ∃ u v : ℕ, 0 < u ∧ u ≤ v ∧ v < 2*u ∧ 2^k*w = u*v := by
  have hK : 1 < 2^(k+1) := Nat.one_lt_two_pow (by omega)
  have hw : 0 < w := by omega
  obtain ⟨x,y,hx,hl,hh,he⟩ := distribute (2^(k+1)) w 1 1 hw (by decide) le_rfl
    (by simpa using hK.trans_le (Nat.le_mul_of_pos_right _ hw)) hg
  simp only [mul_one] at he
  refine rescale k w ho ⟨x,y,hx,hl,hh,?_,he⟩
  rcases hd with h|h
  · exact .inl h
  exact .inr (lt_of_le_of_ne hl (by rintro rfl;exact h ⟨x,he⟩))


lemma branches (n c d k w : ℕ) (hn : n%4=2) (ho : w%2=1)
    (he : n=2^k*w+c^4+2*d^4) :
    (¬2 ∣ c ∧ k=0) ∨ (2 ∣ c ∧ 2 ∣ d ∧ k=1) ∨
      (2 ∣ c ∧ ¬2 ∣ d ∧ ((n%8=6 ∧ k=2) ∨ (n%8=2 ∧ 3 ≤ k))) := by
  have fourth (x : ℕ) : x^4%8=x%2 := by
    rw [Nat.pow_mod]
    have := Nat.mod_lt x (by decide : 0 < 8)
    interval_cases e : x%8 <;> norm_num <;> omega
  have hc := fourth c
  have hd := fourth d
  by_cases h : k < 3
  · interval_cases k <;> norm_num at he <;> omega
  have h8 : 8 ∣ 2^k*w := dvd_mul_of_dvd_left
    (pow_dvd_pow 2 (show 3 ≤ k by omega)) _
  omega

lemma even_square (k z : ℕ) (hk : k%2=0) (ho : z^2%2=1) :
    ∃ u v : ℕ, 0 < u ∧ u ≤ v ∧ v < 2*u ∧ 2^k*z^2 = u*v := by
  have hz : 0 < z := Nat.pos_of_ne_zero (by intro e;rw [e] at ho;contradiction)
  refine rescale _ _ ho ⟨z,z,hz,le_rfl,?_,.inl hk,sq _⟩
  simpa using Nat.mul_lt_mul_of_pos_right (Nat.one_lt_two_pow (by omega : k+1 ≠ 0)) hz


/-- If a shift escapes either of the two obstruction tests, we can
already construct an admissible product at that very shift. -/
lemma automatic (n : ℕ) (h : ¬ (∀ c d k w : ℕ, w%2=1 → n=2^k*w+c^4+2*d^4 →
      ((¬ IsSquare w → ∃ p t r : ℕ, Nat.Prime p ∧ w=p*t*r ∧ 2^(k+1)*t ≤ p ∧
      (∀ q : ℕ, Nat.Prime q → q ∣ r → p ≤ q)) ∧
       (∀ z : ℕ, w=z^2 → k%2=1 ∧ (2^(k/2+1))^(z.divisors.card-1) ≤ z)))) :
    ∃ c d u v : ℕ, 0 < u ∧ u ≤ v ∧ v < 2*u ∧ n = u*v+c^4+2*d^4 := by
  by_contra hno
  apply h
  intro c d k w ho he
  have bad : ¬ (∃ u v : ℕ, 0 < u ∧ u ≤ v ∧ v < 2*u ∧ 2^k*w = u*v) := by
    rintro ⟨u,v,hu,hl,hh,hp⟩
    exact hno ⟨c,d,u,v,hu,hl,hh,by omega⟩
  constructor
  · intro hns
    by_contra hg
    exact bad (no_gap k w ho (.inr hns) hg)
  rintro z rfl
  have hk : k%2=1 := by
    by_contra hk
    exact bad (even_square k z (by omega) ho)
  refine ⟨hk,?_⟩
  by_contra! hsmall
  have hz : 0 < z := Nat.pos_of_ne_zero (by intro e;rw [e] at ho;contradiction)
  have hsol := (odd_square (k/2) z ho).mpr (close_divisors _ _ hz hsmall)
  rw [show 2*(k/2)+1=k by omega] at hsol
  exact bad hsol

lemma residual (n : ℕ) (hn : n%4=2)
    (hparent : ¬ ∃ t e c d : ℕ, 0 < e ∧ 3*e^2 ≤ t ∧ n + 2*e^4 = 2*t^2 + c^4 + 2*d^4)
    (hf : ∀ c d k w : ℕ, w%2=1 → n=2^k*w+c^4+2*d^4 →
      ((¬ IsSquare w → ∃ p t r : ℕ, Nat.Prime p ∧ w=p*t*r ∧ 2^(k+1)*t ≤ p ∧
      (∀ q : ℕ, Nat.Prime q → q ∣ r → p ≤ q)) ∧
       (∀ z : ℕ, w=z^2 → k%2=1 ∧ (2^(k/2+1))^(z.divisors.card-1) ≤ z))) :
    (∃ c d u v : ℕ, 0 < u ∧ u ≤ v ∧ v < 2*u ∧ n = u*v+c^4+2*d^4) ↔
    (∃ c d k w x y : ℕ, w%2=1 ∧ n=2^k*w+c^4+2*d^4 ∧
      ((¬2 ∣ c ∧ k=0) ∨ (2 ∣ c ∧ 2 ∣ d ∧ k=1) ∨
      (2 ∣ c ∧ ¬2 ∣ d ∧ ((n%8=6 ∧ k=2) ∨ (n%8=2 ∧ 3 ≤ k)))) ∧
      ¬ IsSquare w ∧ w=x*y ∧ x < y ∧ y < 2^(k+1)*x ∧
      ∃ p t r : ℕ, Nat.Prime p ∧ w=p*t*r ∧ 2^(k+1)*t ≤ p ∧ p ≤ x ∧ 1 < r ∧
      (∀ q : ℕ, Nat.Prime q → q ∣ r → p ≤ q)) ∨
    (∃ c d j z : ℕ, z^2%2=1 ∧ n=2^(2*j+1)*z^2+c^4+2*d^4 ∧
      (2 ∣ c ∧ 0 < d ∧ ((2 ∣ d ∧ j=0) ∨ (¬2 ∣ d ∧ n%8=2 ∧ 1 ≤ j))) ∧
      (2^(j+1))^(z.divisors.card-1) ≤ z ∧
      ∃ a b : ℕ, 0 < a ∧ a < b ∧ b < 2^(j+1)*a ∧ a ∣ z ∧ b ∣ z) := by
  constructor
  · rintro ⟨c,d,u,v,hu,hl,hh,he⟩
    obtain ⟨k,w,ho,hw⟩ := Nat.exists_eq_two_pow_mul_odd
      (Nat.mul_pos hu (hu.trans_le hl)).ne'
    rw [Nat.odd_iff] at ho
    rw [hw] at he
    have hbr := branches n c d k w hn ho he
    by_cases hs : IsSquare w
    · obtain ⟨z,hz⟩ := hs
      rw [← sq] at hz
      obtain ⟨hk,hcard⟩ := (hf c d k w ho he).2 z hz
      subst w
      have hsol : ∃ u v : ℕ, 0 < u ∧ u ≤ v ∧ v < 2*u ∧ 2^(2*(k/2)+1)*z^2 = u*v :=
        ⟨u,v,hu,hl,hh,by rw [show 2*(k/2)+1=k by omega,hw]⟩
      have hdiv := (odd_square (k/2) z ho).mp hsol
      have hd : 0 < d := by
        by_contra! h
        obtain ⟨a,b,ha,hab,_,_,hb⟩ := hdiv
        have hz : 0 < z := Nat.pos_of_ne_zero (by intro e;rw [e] at ho;contradiction)
        have hbz := Nat.le_of_dvd hz hb
        have hz3 : 3 ≤ z := by
          by_contra! h2
          rw [show z=2 by omega] at ho
          contradiction
        have htz : z ≤ 2^(k/2)*z := Nat.le_mul_of_pos_left _ (by positivity)
        apply hparent
        refine ⟨2^(k/2)*z,1,c,1,by decide,by omega,?_⟩
        have ep : 2^k=2*(2^(k/2))^2 := by
          rw [← pow_mul,mul_comm 2,← pow_succ,show k/2*2+1=k by omega]
        rw [he,show d=0 by omega,ep]
        ring
      refine .inr ⟨c,d,k/2,z,ho,?_,by omega,hcard,hdiv⟩
      rwa [show 2*(k/2)+1=k by omega]
    obtain ⟨x,y,hx,hxy,ht,_,hp⟩ := unscale k w ⟨u,v,hu,hl,hh,hw.symm⟩
    have hlt : x < y := lt_of_le_of_ne hxy (by rintro rfl; exact hs ⟨x,hp⟩)
    exact .inl ⟨c,d,k,w,x,y,ho,he,hbr,hs,hp,hlt,ht,
      gap_filter _ _ _ _ hx hxy ht hp ((hf c d k w ho he).1 hs)⟩
  rintro (⟨c,d,k,w,x,y,ho,he,_,_,hp,hl,hh,p,t,r,hpr,_,_,hpx,_,_⟩|
    ⟨c,d,j,z,ho,he,_,_,hd⟩)
  · obtain ⟨u,v,hu,hv,ht,hw⟩ := rescale k w ho
      ⟨x,y,hpr.pos.trans_le hpx,hl.le,hh,.inr hl,hp⟩
    exact ⟨c,d,u,v,hu,hv,ht,by omega⟩
  obtain ⟨u,v,hu,hv,ht,hw⟩ := (odd_square j z ho).mpr hd
  exact ⟨c,d,u,v,hu,hv,ht,by omega⟩


/- The two residue classes differ in the even c, odd d case:
the valuation is at least three in H1 and exactly two in H2. -/
def H1 : Prop :=
  ∀ n : ℕ, 134217728 < n → n%8=2 →
    (∀ k : ℕ, 1 < k → ¬ k^4 ∣ n) →
    (¬ ∃ t e c d : ℕ, 0 < e ∧ 3*e^2 ≤ t ∧ n + 2*e^4 = 2*t^2 + c^4 + 2*d^4) →
    (∀ c d k w : ℕ, w%2=1 → n=2^k*w+c^4+2*d^4 →
      ((¬ IsSquare w → ∃ p t r : ℕ, Nat.Prime p ∧ w=p*t*r ∧ 2^(k+1)*t ≤ p ∧
      (∀ q : ℕ, Nat.Prime q → q ∣ r → p ≤ q)) ∧
       (∀ z : ℕ, w=z^2 → k%2=1 ∧ (2^(k/2+1))^(z.divisors.card-1) ≤ z))) →
    (∃ c d k w x y : ℕ, w%2=1 ∧ n=2^k*w+c^4+2*d^4 ∧
      ((¬2 ∣ c ∧ k=0) ∨ (2 ∣ c ∧ 2 ∣ d ∧ k=1) ∨
      (2 ∣ c ∧ ¬2 ∣ d ∧ 3 ≤ k)) ∧
      ¬ IsSquare w ∧ w=x*y ∧ x < y ∧ y < 2^(k+1)*x ∧
      ∃ p t r : ℕ, Nat.Prime p ∧ w=p*t*r ∧ 2^(k+1)*t ≤ p ∧ p ≤ x ∧ 1 < r ∧
      (∀ q : ℕ, Nat.Prime q → q ∣ r → p ≤ q)) ∨
    (∃ c d j z : ℕ, z^2%2=1 ∧ n=2^(2*j+1)*z^2+c^4+2*d^4 ∧
      (2 ∣ c ∧ 0 < d ∧ ((2 ∣ d ∧ j=0) ∨ (¬2 ∣ d ∧ 1 ≤ j))) ∧
      (2^(j+1))^(z.divisors.card-1) ≤ z ∧
      ∃ a b : ℕ, 0 < a ∧ a < b ∧ b < 2^(j+1)*a ∧ a ∣ z ∧ b ∣ z)

def H2 : Prop :=
  ∀ n : ℕ, 134217728 < n → n%8=6 →
    (∀ k : ℕ, 1 < k → ¬ k^4 ∣ n) →
    (¬ ∃ t e c d : ℕ, 0 < e ∧ 3*e^2 ≤ t ∧ n + 2*e^4 = 2*t^2 + c^4 + 2*d^4) →
    (∀ c d k w : ℕ, w%2=1 → n=2^k*w+c^4+2*d^4 →
      ((¬ IsSquare w → ∃ p t r : ℕ, Nat.Prime p ∧ w=p*t*r ∧ 2^(k+1)*t ≤ p ∧
      (∀ q : ℕ, Nat.Prime q → q ∣ r → p ≤ q)) ∧
       (∀ z : ℕ, w=z^2 → k%2=1 ∧ (2^(k/2+1))^(z.divisors.card-1) ≤ z))) →
    (∃ c d k w x y : ℕ, w%2=1 ∧ n=2^k*w+c^4+2*d^4 ∧
      ((¬2 ∣ c ∧ k=0) ∨ (2 ∣ c ∧ 2 ∣ d ∧ k=1) ∨
      (2 ∣ c ∧ ¬2 ∣ d ∧ k=2)) ∧
      ¬ IsSquare w ∧ w=x*y ∧ x < y ∧ y < 2^(k+1)*x ∧
      ∃ p t r : ℕ, Nat.Prime p ∧ w=p*t*r ∧ 2^(k+1)*t ≤ p ∧ p ≤ x ∧ 1 < r ∧
      (∀ q : ℕ, Nat.Prime q → q ∣ r → p ≤ q)) ∨
    (∃ c d j z : ℕ, z^2%2=1 ∧ n=2^(2*j+1)*z^2+c^4+2*d^4 ∧
      (2 ∣ c ∧ 0 < d ∧ 2 ∣ d ∧ j=0) ∧
      (2^(j+1))^(z.divisors.card-1) ≤ z ∧
      ∃ a b : ℕ, 0 < a ∧ a < b ∧ b < 2^(j+1)*a ∧ a ∣ z ∧ b ∣ z)

theorem main : H1 → H2 → OMA.R_oeis_a352632_R1_H2_R1_H2_R1.H2 := by
  intro h₁ h₂ n hn ho hp hs
  by_cases hl : n ≤ 134217728
  · obtain ⟨q,rfl⟩ := show 2 ∣ n by omega
    exact (balanced _).mpr (full_prefix q (by omega) (by omega))
  apply (balanced n).mpr
  by_cases hf : ∀ c d k w : ℕ, w%2=1 → n=2^k*w+c^4+2*d^4 →
      ((¬ IsSquare w → ∃ p t r : ℕ, Nat.Prime p ∧ w=p*t*r ∧ 2^(k+1)*t ≤ p ∧
      (∀ q : ℕ, Nat.Prime q → q ∣ r → p ≤ q)) ∧
       (∀ z : ℕ, w=z^2 → k%2=1 ∧ (2^(k/2+1))^(z.divisors.card-1) ≤ z))
  · have hr := residual n ho hs hf
    rcases show n%8=2 ∨ n%8=6 by omega with hm|hm
    · simp only [hm, show (2:ℕ) ≠ 6 by decide, eq_self, true_and, false_and, false_or] at hr
      exact hr.mpr (h₁ n (by omega) hm hp hs hf)
    simp only [hm, show (6:ℕ) ≠ 2 by decide, eq_self, true_and, false_and, or_false, and_false] at hr
    exact hr.mpr (h₂ n (by omega) hm hp hs hf)
  exact automatic n hf

theorem converse (h : OMA.R_oeis_a352632_R1_H2_R1_H2_R1.H2) : H1 ∧ H2 := by
  constructor
  · intro n hn hm hp hs hf
    have hr := residual n (by omega) hs hf
    simp only [hm, show (2:ℕ) ≠ 6 by decide, eq_self, true_and, false_and, false_or] at hr
    exact hr.mp ((balanced n).mp (h n (by omega) (by omega) hp hs))
  intro n hn hm hp hs hf
  have hr := residual n (by omega) hs hf
  simp only [hm, show (6:ℕ) ≠ 2 by decide, eq_self, true_and, false_and, or_false, and_false] at hr
  exact hr.mp ((balanced n).mp (h n (by omega) (by omega) hp hs))

end OMA.R_oeis_a352632_R1_H2_R1_H2_R1_H2_R1
