import OMAReductions.R_oeis_a352632_R1_H2_R1_H2_R1

-- Source: https://oeis.org/A352632 (Sun, 25 March 2022)
-- Credit: @dogaozden, @Alewawa, @kimihiro64 (parent reductions)
-- Credit: @kumagi (dyadic criteria, smooth inputs and even-shift certificate)
-- Geometric bitsets from my https://github.com/lefttosolve2/open-math-agents/pull/383613
-- The shift/OR convolution uses the method of @chenran818 in
-- https://github.com/lefttosolve2/open-math-agents/pull/183579
-- also adapted in my https://github.com/lefttosolve2/open-math-agents/pull/383392

/-!
# A352632 on multiples of four

A pair with product 4q and ratio in [1,2) can be divided by 2 on
both sides, or by 4 on just one side. Thus q has a factor pair
with ratio in [1,8) excluding exactly 2. This wider interval lets
us certify an entire range even with both quartic variables even.
-/

namespace OMA.R_oeis_a352632_R1_H2_R1_H2_R1_H1_R1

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
    (hit : (((((1 <<< (x*x))-1)/((1 <<< x)-1)) <<< (x*x)) |||
      ((((1 <<< (x*(6*x-1)))-1)/((1 <<< x)-1)) <<< (x*(2*x+1))) : ℕ).testBit i = true) :
    ∃ y : ℕ, x ≤ y ∧ y < 8*x ∧ y ≠ 2*x ∧ i=x*y := by
  rw [Nat.testBit_or,Bool.or_eq_true] at hit
  rcases hit with h|h
  · rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
    simp only [Nat.shiftLeft_eq,one_mul] at h
    obtain ⟨j,hj,he⟩ := (geometric x x hx).2 _ h.2
    exact ⟨x+j,by omega,by omega,by omega,by rw [mul_add];omega⟩
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
  simp only [Nat.shiftLeft_eq,one_mul] at h
  obtain ⟨j,hj,he⟩ := (geometric x (6*x-1) hx).2 _ h.2
  exact ⟨2*x+1+j,by omega,by omega,by omega,by rw [mul_add x (2*x+1)];omega⟩

lemma low_bits (v n m : ℕ) (hn : 0 < n) (hl : n < m)
    (h₂ : n ≠ 2) (h₁ : n ≠ 101) (h₃ : n ≠ 1631)
    (he : (v ||| 1 ||| (1 <<< 2) ||| (1 <<< 101) ||| (1 <<< 1631)) % (1 <<< m) = (1 <<< m)-1) :
    v.testBit n = true := by
  have ht := congrArg (fun x : ℕ => x.testBit n) he
  simp only [Nat.shiftLeft_eq,one_mul] at ht
  rw [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one] at ht
  have hzero : Nat.testBit 1 n = false := by
    simpa [Ne.symm hn.ne'] using (Nat.testBit_two_pow (n:=0) (m:=n))
  simp only [Nat.testBit_or,Nat.testBit_two_pow] at ht
  simp [hl,hzero,h₂.symm,h₁.symm,h₃.symm] at ht
  exact ht

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem finitePrefix (q : ℕ) (hn : 0 < q) (hl : q ≤ 67108864)
    (h₂ : q ≠ 2) (h₁ : q ≠ 101) (h₃ : q ≠ 1631) :
    ∃ a b x y : ℕ, 0 < x ∧ x ≤ 1080 ∧ x ≤ y ∧ y < 8*x ∧ y ≠ 2*x ∧
      q = x*y + 4*a^4 + 8*b^4 := by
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
      (((((1 <<< (x*x))-1)/((1 <<< x)-1)) <<< (x*x)) |||
      ((((1 <<< (x*(6*x-1)))-1)/((1 <<< x)-1)) <<< (x*(2*x+1)))) ||| s) 0
  have rows_test (L : List ℕ) (i : ℕ) (h : (rows L).testBit i = true) :
      ∃ k ∈ L, ∃ y : ℕ, k+1 ≤ y ∧ y < 8*(k+1) ∧ y ≠ 2*(k+1) ∧ i=(k+1)*y := by
    induction L with
    | nil => simp [rows] at h
    | cons k L ih =>
      simp only [rows,List.foldr_cons,Nat.testBit_or,Bool.or_eq_true] at h
      rcases h with h|h
      · apply Exists.intro k
        refine ⟨List.mem_cons_self, row (k+1) i (by omega) ?_⟩
        simpa only [Nat.testBit_or,Bool.or_eq_true] using h
      obtain ⟨a,ha,t⟩ := ih h
      exact ⟨a,List.mem_cons_of_mem _ ha,t⟩
  let A := (List.range 65).map (fun a => 4*a^4)
  let B := (List.range 54).map (fun b => 8*b^4)
  let V := shifts B (shifts A (rows (List.range 1080)))
  have he : (V ||| 1 ||| (1 <<< 2) ||| (1 <<< 101) ||| (1 <<< 1631)) % (1 <<< 67108865) =
      (1 <<< 67108865)-1 := by decide +kernel
  have hb := low_bits V q 67108865 hn (by omega) h₂ h₁ h₃ he
  obtain ⟨b,hbL,hbn,ha⟩ := (shifts_test _ _ _).mp hb
  obtain ⟨a,haL,han,ht⟩ := (shifts_test _ _ _).mp ha
  obtain ⟨k,hk,y,hy,hh,hd,hp⟩ := rows_test (List.range 1080) _ ht
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp haL
  obtain ⟨d,_,rfl⟩ := List.mem_map.mp hbL
  simp only [List.mem_range] at hk
  exact ⟨c,d,k+1,y,by omega,by omega,hy,hh,hd,by omega⟩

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


/-- Exact transfer for a factor of four, including the missing ray y=2x. -/
theorem four (q : ℕ) :
    (∃ u v : ℕ, 0 < u ∧ u ≤ v ∧ v < 2*u ∧ 4*q = u*v) ↔
    (∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ y < 8*x ∧ y ≠ 2*x ∧ q = x*y) := by
  constructor
  · rintro ⟨u,v,hu,hl,hh,he⟩
    have h : 2 ∣ u*v := ⟨2*q, by omega⟩
    rcases Nat.prime_two.dvd_mul.mp h with ⟨a,rfl⟩|⟨b,rfl⟩
    · have h' : 2 ∣ a*v := ⟨q,by linarith⟩
      rcases Nat.prime_two.dvd_mul.mp h' with ⟨x,rfl⟩|⟨y,rfl⟩
      · exact ⟨x,v,by omega,by omega,by omega,by omega,by linarith⟩
      exact ⟨a,y,by omega,by omega,by omega,by omega,by linarith⟩
    have h' : 2 ∣ u*b := ⟨q,by linarith⟩
    rcases Nat.prime_two.dvd_mul.mp h' with ⟨x,rfl⟩|⟨y,rfl⟩
    · exact ⟨x,b,by omega,by omega,by omega,by omega,by linarith⟩
    exact ⟨y,u,by omega,by omega,by omega,by omega,by linarith⟩
  rintro ⟨x,y,hx,hl,hh,hn,rfl⟩
  by_cases h : y < 2*x
  · exact ⟨2*x,2*y,by omega,by omega,by omega,by ring⟩
  by_cases h' : y < 4*x
  · exact ⟨y,4*x,by omega,by omega,by omega,by ring⟩
  exact ⟨4*x,y,by omega,by omega,by omega,by ring⟩

/-- Both fourth-power coordinates even. -/
theorem even_shifts (q : ℕ) :
    (∃ a b u v : ℕ, 0 < u ∧ u ≤ v ∧ v < 2*u ∧ 4*q = u*v+(2*a)^4+2*(2*b)^4) ↔
    (∃ a b x y : ℕ, 0 < x ∧ x ≤ y ∧ y < 8*x ∧ y ≠ 2*x ∧
      q=x*y+4*a^4+8*b^4) := by
  constructor
  · rintro ⟨a,b,u,v,hu,hl,hh,he⟩
    have h : 4*(q-(4*a^4+8*b^4))=u*v := by
      have : 4*q=u*v+4*(4*a^4+8*b^4) := by linarith
      omega
    obtain ⟨x,y,hx,hy,ht,hd,hp⟩ := (four _).mp ⟨u,v,hu,hl,hh,h⟩
    exact ⟨a,b,x,y,hx,hy,ht,hd,by linarith⟩
  rintro ⟨a,b,x,y,hx,hy,ht,hd,rfl⟩
  obtain ⟨u,v,hu,hl,hh,he⟩ := (four (x*y)).mpr ⟨x,y,hx,hy,ht,hd,rfl⟩
  exact ⟨a,b,u,v,hu,hl,hh,by linarith⟩


set_option maxHeartbeats 0 in
lemma three_holes (q : ℕ) (h : q=2 ∨ q=101 ∨ q=1631) :
    ¬ (∃ a b u v : ℕ, 0 < u ∧ u ≤ v ∧ v < 2*u ∧ 4*q = u*v+(2*a)^4+2*(2*b)^4) := by
  rw [even_shifts]
  rintro ⟨a,b,x,y,hx,hy,ht,hd,he⟩
  have ha : a < 5 := by
    by_contra! hh
    have := Nat.pow_le_pow_left hh 4
    omega
  have hb : b < 4 := by
    by_contra! hh
    have := Nat.pow_le_pow_left hh 4
    omega
  have hu : x < 41 := by
    by_contra! hh
    have := Nat.mul_le_mul hh (hh.trans hy)
    omega
  have test : ∀ a : Fin 5, ∀ b : Fin 4, ∀ x : Fin 41, ∀ i : Fin 3,
      let q := if i.val = 0 then 2 else if i.val = 1 then 101 else 1631
      let m := q-(4*a.val^4+8*b.val^4)
      ¬ (0 < x.val ∧ x.val ∣ m ∧ x.val ≤ m/x.val ∧ m/x.val < 8*x.val ∧
        m/x.val ≠ 2*x.val) := by decide +kernel
  let i : Fin 3 := if q=2 then 0 else if q=101 then 1 else 2
  have eq : (if i.val = 0 then 2 else if i.val = 1 then 101 else 1631) = q := by
    unfold i
    rcases h with rfl|rfl|rfl <;> decide
  have bad := test ⟨a,ha⟩ ⟨b,hb⟩ ⟨x,hu⟩ i
  dsimp only at bad
  rw [eq,show q-(4*a^4+8*b^4)=x*y by omega,Nat.mul_div_cancel_left y hx] at bad
  exact bad ⟨hx,dvd_mul_right _ _,hy,ht,hd⟩

/-- Exactly 8, 404 and 6524 fail the even-shift restriction among
the positive multiples of four through 2^28. -/
theorem classified (q : ℕ) (hq : 0 < q) (hl : q ≤ 67108864) :
    (∃ a b u v : ℕ, 0 < u ∧ u ≤ v ∧ v < 2*u ∧ 4*q = u*v+(2*a)^4+2*(2*b)^4) ↔
    q ≠ 2 ∧ q ≠ 101 ∧ q ≠ 1631 := by
  constructor
  · intro h
    by_contra! hn
    exact three_holes q (by omega) h
  rintro ⟨h₂,h₁,h₃⟩
  obtain ⟨a,b,x,y,hx,_,hy,ht,hd,he⟩ := finitePrefix q hq hl h₂ h₁ h₃
  exact (even_shifts q).mpr ⟨a,b,x,y,hx,hy,ht,hd,he⟩

theorem full_prefix (q : ℕ) (hq : 0 < q) (hl : q ≤ 67108864) :
    ∃ c d u v : ℕ, 0 < u ∧ u ≤ v ∧ v < 2*u ∧ 4*q = u*v+c^4+2*d^4 := by
  by_cases h : q ≠ 2 ∧ q ≠ 101 ∧ q ≠ 1631
  · obtain ⟨a,b,u,v,hu,hv,ht,he⟩ := (classified q hq hl).mpr h
    exact ⟨2*a,2*b,u,v,hu,hv,ht,he⟩
  rcases show q=2 ∨ q=101 ∨ q=1631 by omega with rfl|rfl|rfl
  · exact ⟨0,1,2,3,by decide⟩
  · exact ⟨3,0,17,19,by decide⟩
  exact ⟨0,7,41,42,by decide⟩


/-- Distribute the prime divisors of s over an ordered pair a,b.
Before balance is reached it is optimal to attach everything to a.
Once reached it persists on multiplying the smaller side by p < K. -/
lemma distribute (K s a b : ℕ) (_hK : 1 < K) (hs : 0 < s)
    (ha : 0 < a) (hb : a ≤ b) (h : b < K*(s*a))
    (smooth : ∀ p : ℕ, Nat.Prime p → p ∣ s → p < K) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ y < K*x ∧ s*(a*b)=x*y := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    by_cases hsa : s*a ≤ b
    · exact ⟨s*a,b,by positivity,hsa,h,by ring⟩
    obtain ⟨p,hp,hps⟩ := Nat.exists_prime_and_dvd (show s ≠ 1 by
      intro he; rw [he,one_mul] at hsa; exact hsa hb)
    have hpK := smooth p hp hps
    obtain ⟨t,rfl⟩ := hps
    have ht : 0 < t := Nat.pos_of_ne_zero (by intro e;rw [e,mul_zero] at hs;omega)
    have ht' : t < p*t := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt ht
    have h' : b < K*(t*a) := by
      apply lt_trans (lt_of_not_ge hsa)
      rw [mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right hpK (by positivity)
    obtain ⟨x,y,hx,hxy,hy,he⟩ := ih t ht' ht h'
      (fun q hq hqt => smooth q hq (dvd_mul_of_dvd_right hqt _))
    have eq : p*t*(a*b)=p*x*y := by rw [mul_assoc,he,mul_assoc]
    have hsx : x ≤ p*x := by simpa using Nat.mul_le_mul_right x hp.one_lt.le
    by_cases hpx : p*x ≤ y
    · exact ⟨p*x,y,hx.trans_le hsx,hpx,hy.trans_le (Nat.mul_le_mul_left K hsx),eq⟩
    exact ⟨y,p*x,hx.trans_le hxy,by omega,
      (Nat.mul_lt_mul_of_pos_right hpK hx).trans_le (Nat.mul_le_mul_left K hxy),
      eq.trans (mul_comm _ _)⟩


/-- Exact removal of a smooth divisor s. Only the complementary
factor r needs to be split, with the ratio bound increased by s. -/
theorem strip (K s r : ℕ) (hK : 1 < K) (hs : 0 < s)
    (smooth : ∀ p : ℕ, Nat.Prime p → p ∣ s → p < K) :
    (∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ y < K*x ∧ s*r=x*y) ↔
    (∃ a b : ℕ, 0 < a ∧ a ≤ b ∧ b < K*(s*a) ∧ r=a*b) := by
  constructor
  · rintro ⟨x,y,hx,hl,hh,he⟩
    obtain ⟨a,b,⟨c,rfl⟩,⟨d,rfl⟩,rfl⟩ := Nat.dvd_mul.mp
      (show r ∣ x*y from ⟨s,by rw [← he,mul_comm]⟩)
    have ha : 0 < a := Nat.pos_of_ne_zero (by intro e;rw [e,zero_mul] at hx;omega)
    have hb : 0 < b := Nat.pos_of_ne_zero (by intro e;rw [e,zero_mul] at hl;omega)
    have hc : 0 < c := Nat.pos_of_ne_zero (by intro e;rw [e,mul_zero] at hx;omega)
    have hd : 0 < d := Nat.pos_of_ne_zero (by intro e;rw [e,mul_zero] at hl;omega)
    have es : s=c*d := Nat.mul_right_cancel (Nat.mul_pos ha hb) (he.trans (by ring))
    have hca : a*c ≤ s*a := by
      rw [es,mul_comm a c]
      exact Nat.mul_le_mul_right a (Nat.le_mul_of_pos_right c hd)
    have hdb : b*d ≤ s*b := by
      rw [es,mul_comm b d]
      exact Nat.mul_le_mul_right b (Nat.le_mul_of_pos_left d hc)
    rcases le_total a b with hab|hba
    · exact ⟨a,b,ha,hab,(Nat.le_mul_of_pos_right b hd).trans_lt
        (hh.trans_le (Nat.mul_le_mul_left K hca)),rfl⟩
    refine ⟨b,a,hb,hba,?_,mul_comm _ _⟩
    exact ((Nat.le_mul_of_pos_right a hc).trans (hl.trans hdb)).trans_lt
      (by simpa using Nat.mul_lt_mul_of_pos_right hK (Nat.mul_pos hs hb))
  rintro ⟨a,b,ha,hb,hh,rfl⟩
  exact distribute K s a b hK hs ha hb hh smooth

lemma odd_four (w : ℕ) (hw : w%2=1) :
    (∃ u v : ℕ, 0 < u ∧ u ≤ v ∧ v < 2*u ∧ 4*w = u*v) ↔
    (∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ y < 8*x ∧ w=x*y) := by
  rw [four]
  constructor
  · rintro ⟨x,y,hx,hl,hh,_,he⟩
    exact ⟨x,y,hx,hl,hh,he⟩
  rintro ⟨x,y,hx,hl,hh,rfl⟩
  refine ⟨x,y,hx,hl,hh,?_,rfl⟩
  rintro rfl
  have h : 2 ∣ x*(2*x) := ⟨x*x,by ring⟩
  omega

lemma odd_eight (w : ℕ) (hw : w%2=1) :
    (∃ u v : ℕ, 0 < u ∧ u ≤ v ∧ v < 2*u ∧ 8*w = u*v) ↔
    (∃ x y : ℕ, 0 < x ∧ x < y ∧ y < 16*x ∧ w=x*y) := by
  rw [show 8*w=4*(2*w) by ring,four]
  constructor
  · rintro ⟨x,y,hx,hl,hh,hd,he⟩
    rcases Nat.prime_two.dvd_mul.mp (show 2 ∣ x*y from ⟨w,he.symm⟩) with ⟨a,rfl⟩|⟨b,rfl⟩
    · exact ⟨a,y,by omega,by omega,by omega,by linarith⟩
    rcases le_total x b with h|h
    · exact ⟨x,b,hx,by omega,by omega,by linarith⟩
    exact ⟨b,x,by omega,by omega,by omega,by linarith⟩
  rintro ⟨x,y,hx,hl,hh,rfl⟩
  by_cases h : 2*x ≤ y
  · refine ⟨2*x,y,by omega,h,by omega,?_,by ring⟩
    rintro rfl
    have : 2 ∣ x*(2*(2*x)) := ⟨2*x*x,by ring⟩
    omega
  exact ⟨x,2*y,hx,by omega,by omega,by omega,by ring⟩


lemma dyadic (M K w : ℕ) (hm : (M=4 ∧ K=8) ∨ (M=8 ∧ K=16)) (hw : w%2=1) :
    (∃ u v : ℕ, 0 < u ∧ u ≤ v ∧ v < 2*u ∧ M*w=u*v) ↔
    (∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ y < K*x ∧ (M=4 ∨ x<y) ∧ w=x*y) := by
  rcases hm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [odd_four w hw]
    simp
  rw [odd_eight w hw]
  constructor
  · rintro ⟨x,y,hx,hl,hh,he⟩
    exact ⟨x,y,hx,hl.le,hh,.inr hl,he⟩
  rintro ⟨x,y,hx,_,hh,hd,he⟩
  exact ⟨x,y,hx,by omega,hh,he⟩

lemma decompose (K w : ℕ) (hw : 0 < w) :
    ∃ s r : ℕ, 0 < s ∧ 0 < r ∧ w=s*r ∧
      (∀ p : ℕ, Nat.Prime p → p ∣ s → p < K) ∧
      (∀ p : ℕ, Nat.Prime p → p ∣ r → K ≤ p) := by
  induction w using Nat.strong_induction_on with
  | h w ih =>
    by_cases h : ∀ p : ℕ, Nat.Prime p → p ∣ w → K ≤ p
    · refine ⟨1,w,by decide,hw,by simp,?_,h⟩
      intro p hp hd
      exact False.elim (hp.not_dvd_one hd)
    push Not at h
    obtain ⟨p,hp,⟨t,rfl⟩,hk⟩ := h
    have ht : 0 < t := Nat.pos_of_ne_zero (by intro e;rw [e,mul_zero] at hw;omega)
    obtain ⟨s,r,hs,hr,he,hsm,hro⟩ := ih t
      (by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt ht) ht
    refine ⟨p*s,r,Nat.mul_pos hp.pos hs,hr,by rw [he,mul_assoc],?_,hro⟩
    intro q hq hd
    rcases hq.dvd_mul.mp hd with hh|hh
    · rwa [(Nat.prime_dvd_prime_iff_eq hq hp).mp hh]
    exact hsm q hq hh

/-- For nonsquares there is no diagonal to exclude. For M=4 even
the diagonal is admissible. In either case we can strip s exactly. -/
lemma transfer (M K s r : ℕ) (hm : (M=4 ∧ K=8) ∨ (M=8 ∧ K=16))
    (hw : (s*r)%2=1) (hs : 0 < s) (hd : M=4 ∨ ¬ IsSquare (s*r))
    (smooth : ∀ p : ℕ, Nat.Prime p → p ∣ s → p < K) :
    (∃ u v : ℕ, 0 < u ∧ u ≤ v ∧ v < 2*u ∧ M*(s*r)=u*v) ↔
    (∃ a b : ℕ, 0 < a ∧ a ≤ b ∧ b < K*(s*a) ∧ r=a*b) := by
  rw [dyadic M K (s*r) hm hw,← strip K s r (by omega) hs smooth]
  constructor
  · rintro ⟨x,y,hx,hl,hh,_,he⟩
    exact ⟨x,y,hx,hl,hh,he⟩
  rintro ⟨x,y,hx,hl,hh,he⟩
  refine ⟨x,y,hx,hl,hh,?_,he⟩
  rcases hd with h|h
  · exact .inl h
  exact .inr (lt_of_le_of_ne hl (by rintro rfl; exact h ⟨x,he⟩))


/-- If the remaining cofactor is small enough it need not be split. -/
theorem smooth_family (M K n : ℕ) (hm : (M=4 ∧ K=8) ∨ (M=8 ∧ K=16))
    (h : ∃ c d s r : ℕ, n=M*(s*r)+16*c^4+32*d^4 ∧ (s*r)%2=1 ∧
      0 < s ∧ (M=4 ∨ ¬ IsSquare (s*r)) ∧
      (∀ p : ℕ, Nat.Prime p → p ∣ s → p < K) ∧ r < K*s) :
    ∃ c d u v : ℕ, 0 < u ∧ u ≤ v ∧ v < 2*u ∧ n = u*v+c^4+2*d^4 := by
  obtain ⟨c,d,s,r,he,ho,hs,hd,hsm,hr⟩ := h
  have hp : 0 < r := Nat.pos_of_ne_zero (by intro e;rw [e,mul_zero] at ho;omega)
  obtain ⟨u,v,hu,hl,hh,hp⟩ := (transfer M K s r hm ho hs hd hsm).mpr
    ⟨1,r,by decide,hp,by simpa using hr,by simp⟩
  exact ⟨2*c,2*d,u,v,hu,hl,hh,by linarith⟩

/-- A failed smooth-family test forces a genuinely composite rough
cofactor in the nonsquare branch. For M=4 this applies to squares too. -/
lemma residual (M K n : ℕ) (hm : (M=4 ∧ K=8) ∨ (M=8 ∧ K=16))
    (hn : n%(2*M)=M)
    (hf : ¬ (∃ c d s r : ℕ, n=M*(s*r)+16*c^4+32*d^4 ∧ (s*r)%2=1 ∧
      0 < s ∧ (M=4 ∨ ¬ IsSquare (s*r)) ∧
      (∀ p : ℕ, Nat.Prime p → p ∣ s → p < K) ∧ r < K*s)) :
    (∃ c d u v : ℕ, 0 < u ∧ u ≤ v ∧ v < 2*u ∧ n = u*v+c^4+2*d^4) ↔
    ((∃ c d u v : ℕ, (¬2 ∣ c ∨ ¬2 ∣ d) ∧ 0 < u ∧ u ≤ v ∧ v < 2*u ∧
        n=u*v+c^4+2*d^4) ∨
    (M=8 ∧ ∃ c d x y : ℕ, n=M*(x*y)+16*c^4+32*d^4 ∧ (x*y)%2=1 ∧
        IsSquare (x*y) ∧ 0 < x ∧ x < y ∧ y < K*x) ∨
    (∃ c d s r a b : ℕ, n=M*(s*r)+16*c^4+32*d^4 ∧ (s*r)%2=1 ∧
        0 < s ∧ (M=4 ∨ ¬ IsSquare (s*r)) ∧
        (∀ p : ℕ, Nat.Prime p → p ∣ s → p < K) ∧
        (∀ p : ℕ, Nat.Prime p → p ∣ r → K ≤ p) ∧
        r=a*b ∧ K ≤ a ∧ a ≤ b ∧ b < K*(s*a))) := by
  constructor
  · rintro ⟨c,d,u,v,hu,hl,hh,he⟩
    by_cases h : ¬2 ∣ c ∨ ¬2 ∣ d
    · exact .inl ⟨c,d,u,v,h,hu,hl,hh,he⟩
    push Not at h
    obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩ := h
    have e : n=u*v+16*a^4+32*b^4 := by linarith
    have hw : ∃ w : ℕ, M*w=u*v ∧ w%2=1 := by
      rcases hm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨u*v/4,by omega,by omega⟩
      exact ⟨u*v/8,by omega,by omega⟩
    obtain ⟨w,hw,ho⟩ := hw
    by_cases hd : M=4 ∨ ¬ IsSquare w
    · obtain ⟨s,r,hs,hr,rfl,hsm,hro⟩ := decompose K w (by omega)
      obtain ⟨x,y,hx,hy,ht,heq⟩ := (transfer M K s r hm ho hs hd hsm).mp
        ⟨u,v,hu,hl,hh,hw⟩
      have en : n=M*(s*r)+16*a^4+32*b^4 := by omega
      have hne : x ≠ 1 := by
        intro h1
        rw [h1,one_mul] at heq
        rw [h1,mul_one] at ht
        exact hf ⟨a,b,s,r,en,ho,hs,hd,hsm,by omega⟩
      obtain ⟨p,hp,hpx⟩ := Nat.exists_prime_and_dvd hne
      have hK := hro p hp (heq ▸ dvd_mul_of_dvd_left hpx y)
      exact .inr (.inr ⟨a,b,s,r,x,y,en,ho,hs,hd,hsm,hro,heq,
        hK.trans (Nat.le_of_dvd hx hpx),hy,ht⟩)
    push Not at hd
    obtain ⟨x,y,hx,_,ht,hd',rfl⟩ := (dyadic M K w hm ho).mp ⟨u,v,hu,hl,hh,hw⟩
    exact .inr (.inl ⟨by omega,a,b,x,y,by omega,ho,hd.2,hx,by omega,ht⟩)
  rintro (⟨c,d,u,v,_,hu,hl,hh,he⟩|⟨_,c,d,x,y,he,ho,_,hx,hy,ht⟩|
    ⟨c,d,s,r,a,b,he,ho,hs,hd,hsm,_,heq,ha,hb,ht⟩)
  · exact ⟨c,d,u,v,hu,hl,hh,he⟩
  · obtain ⟨u,v,hu,hl,hh,hp⟩ := (dyadic M K (x*y) hm ho).mpr
      ⟨x,y,hx,hy.le,ht,.inr hy,rfl⟩
    exact ⟨2*c,2*d,u,v,hu,hl,hh,by linarith⟩
  obtain ⟨u,v,hu,hl,hh,hp⟩ := (transfer M K s r hm ho hs hd hsm).mpr
    ⟨a,b,by omega,hb,ht,heq⟩
  exact ⟨2*c,2*d,u,v,hu,hl,hh,by linarith⟩


lemma reform (M K n : ℕ) (hm : (M=4 ∧ K=8) ∨ (M=8 ∧ K=16)) (hn : n%(2*M)=M) :
    (∃ c d u : ℕ, c^4+2*d^4 < n ∧
      let m := n-(c^4+2*d^4)
      u ∣ m ∧ u^2 ≤ m ∧ m < 2*u^2) ↔
    (¬ (∃ c d s r : ℕ, n=M*(s*r)+16*c^4+32*d^4 ∧ (s*r)%2=1 ∧
      0 < s ∧ (M=4 ∨ ¬ IsSquare (s*r)) ∧
      (∀ p : ℕ, Nat.Prime p → p ∣ s → p < K) ∧ r < K*s) →
    (∃ c d u v : ℕ, (¬2 ∣ c ∨ ¬2 ∣ d) ∧ 0 < u ∧ u ≤ v ∧ v < 2*u ∧
        n=u*v+c^4+2*d^4) ∨
    (M=8 ∧ ∃ c d x y : ℕ, n=M*(x*y)+16*c^4+32*d^4 ∧ (x*y)%2=1 ∧
        IsSquare (x*y) ∧ 0 < x ∧ x < y ∧ y < K*x) ∨
    (∃ c d s r a b : ℕ, n=M*(s*r)+16*c^4+32*d^4 ∧ (s*r)%2=1 ∧
        0 < s ∧ (M=4 ∨ ¬ IsSquare (s*r)) ∧
        (∀ p : ℕ, Nat.Prime p → p ∣ s → p < K) ∧
        (∀ p : ℕ, Nat.Prime p → p ∣ r → K ≤ p) ∧
        r=a*b ∧ K ≤ a ∧ a ≤ b ∧ b < K*(s*a))) := by
  rw [balanced]
  constructor
  · exact fun h hf => (residual M K n hm hn hf).mp h
  intro h
  by_cases hf : ∃ c d s r : ℕ, n=M*(s*r)+16*c^4+32*d^4 ∧ (s*r)%2=1 ∧
      0 < s ∧ (M=4 ∨ ¬ IsSquare (s*r)) ∧
      (∀ p : ℕ, Nat.Prime p → p ∣ s → p < K) ∧ r < K*s
  · exact smooth_family M K n hm hf
  exact (residual M K n hm hn hf).mpr (h hf)

lemma reform4 (n : ℕ) (hn : n%8=4) :
    (∃ c d u : ℕ, c^4+2*d^4 < n ∧
      let m := n-(c^4+2*d^4)
      u ∣ m ∧ u^2 ≤ m ∧ m < 2*u^2) ↔
    (¬ (∃ c d s r : ℕ, n=4*(s*r)+16*c^4+32*d^4 ∧ (s*r)%2=1 ∧
      0 < s ∧
      (∀ p : ℕ, Nat.Prime p → p ∣ s → p < 8) ∧ r < 8*s) →
    (∃ c d u v : ℕ, (¬2 ∣ c ∨ ¬2 ∣ d) ∧ 0 < u ∧ u ≤ v ∧ v < 2*u ∧
        n=u*v+c^4+2*d^4) ∨
    (∃ c d s r a b : ℕ, n=4*(s*r)+16*c^4+32*d^4 ∧ (s*r)%2=1 ∧
        0 < s ∧
        (∀ p : ℕ, Nat.Prime p → p ∣ s → p < 8) ∧
        (∀ p : ℕ, Nat.Prime p → p ∣ r → 8 ≤ p) ∧
        r=a*b ∧ 8 ≤ a ∧ a ≤ b ∧ b < 8*(s*a))) := by
  simpa only [show (4:ℕ) ≠ 8 by decide, true_or, true_and, false_and, false_or, eq_self] using
    reform 4 8 n (.inl ⟨rfl,rfl⟩) hn

def H1 : Prop :=
  ∀ n : ℕ, 268435456 < n → n%8=4 →
    (∀ k : ℕ, 1 < k → ¬ k^4 ∣ n) →
    (¬ ∃ t e c d : ℕ, 0 < e ∧ 3*e^2 ≤ t ∧ n + 2*e^4 = 2*t^2 + c^4 + 2*d^4) →
    ¬ (∃ c d s r : ℕ, n=4*(s*r)+16*c^4+32*d^4 ∧ (s*r)%2=1 ∧
      0 < s ∧
      (∀ p : ℕ, Nat.Prime p → p ∣ s → p < 8) ∧ r < 8*s) →
    (∃ c d u v : ℕ, (¬2 ∣ c ∨ ¬2 ∣ d) ∧ 0 < u ∧ u ≤ v ∧ v < 2*u ∧
        n=u*v+c^4+2*d^4) ∨
    (∃ c d s r a b : ℕ, n=4*(s*r)+16*c^4+32*d^4 ∧ (s*r)%2=1 ∧
        0 < s ∧
        (∀ p : ℕ, Nat.Prime p → p ∣ s → p < 8) ∧
        (∀ p : ℕ, Nat.Prime p → p ∣ r → 8 ≤ p) ∧
        r=a*b ∧ 8 ≤ a ∧ a ≤ b ∧ b < 8*(s*a))

lemma reform8 (n : ℕ) (hn : n%16=8) :
    (∃ c d u : ℕ, c^4+2*d^4 < n ∧
      let m := n-(c^4+2*d^4)
      u ∣ m ∧ u^2 ≤ m ∧ m < 2*u^2) ↔
    (¬ (∃ c d s r : ℕ, n=8*(s*r)+16*c^4+32*d^4 ∧ (s*r)%2=1 ∧
      0 < s ∧ ¬ IsSquare (s*r) ∧
      (∀ p : ℕ, Nat.Prime p → p ∣ s → p < 16) ∧ r < 16*s) →
    (∃ c d u v : ℕ, (¬2 ∣ c ∨ ¬2 ∣ d) ∧ 0 < u ∧ u ≤ v ∧ v < 2*u ∧
        n=u*v+c^4+2*d^4) ∨
    (∃ c d x y : ℕ, n=8*(x*y)+16*c^4+32*d^4 ∧ (x*y)%2=1 ∧
        IsSquare (x*y) ∧ 0 < x ∧ x < y ∧ y < 16*x) ∨
    (∃ c d s r a b : ℕ, n=8*(s*r)+16*c^4+32*d^4 ∧ (s*r)%2=1 ∧
        0 < s ∧ ¬ IsSquare (s*r) ∧
        (∀ p : ℕ, Nat.Prime p → p ∣ s → p < 16) ∧
        (∀ p : ℕ, Nat.Prime p → p ∣ r → 16 ≤ p) ∧
        r=a*b ∧ 16 ≤ a ∧ a ≤ b ∧ b < 16*(s*a))) := by
  simpa only [show (8:ℕ) ≠ 4 by decide, false_or, true_and, eq_self] using
    reform 8 16 n (.inr ⟨rfl,rfl⟩) hn

def H2 : Prop :=
  ∀ n : ℕ, 268435456 < n → n%16=8 →
    (∀ k : ℕ, 1 < k → ¬ k^4 ∣ n) →
    (¬ ∃ t e c d : ℕ, 0 < e ∧ 3*e^2 ≤ t ∧ n + 2*e^4 = 2*t^2 + c^4 + 2*d^4) →
    ¬ (∃ c d s r : ℕ, n=8*(s*r)+16*c^4+32*d^4 ∧ (s*r)%2=1 ∧
      0 < s ∧ ¬ IsSquare (s*r) ∧
      (∀ p : ℕ, Nat.Prime p → p ∣ s → p < 16) ∧ r < 16*s) →
    (∃ c d u v : ℕ, (¬2 ∣ c ∨ ¬2 ∣ d) ∧ 0 < u ∧ u ≤ v ∧ v < 2*u ∧
        n=u*v+c^4+2*d^4) ∨
    (∃ c d x y : ℕ, n=8*(x*y)+16*c^4+32*d^4 ∧ (x*y)%2=1 ∧
        IsSquare (x*y) ∧ 0 < x ∧ x < y ∧ y < 16*x) ∨
    (∃ c d s r a b : ℕ, n=8*(s*r)+16*c^4+32*d^4 ∧ (s*r)%2=1 ∧
        0 < s ∧ ¬ IsSquare (s*r) ∧
        (∀ p : ℕ, Nat.Prime p → p ∣ s → p < 16) ∧
        (∀ p : ℕ, Nat.Prime p → p ∣ r → 16 ≤ p) ∧
        r=a*b ∧ 16 ≤ a ∧ a ≤ b ∧ b < 16*(s*a))

theorem main : H1 → H2 → OMA.R_oeis_a352632_R1_H2_R1_H2_R1.H1 := by
  intro h₁ h₂ n hn hm hp hf
  by_cases hl : n ≤ 268435456
  · obtain ⟨q,rfl⟩ := Nat.dvd_of_mod_eq_zero hm
    exact (balanced _).mpr (full_prefix q (by omega) (by omega))
  have hd : ¬16 ∣ n := hp 2 (by decide)
  rcases show n%8=4 ∨ n%16=8 by omega with h|h
  · exact (reform4 n h).mpr (h₁ n (by omega) h hp hf)
  exact (reform8 n h).mpr (h₂ n (by omega) h hp hf)

theorem converse (h : OMA.R_oeis_a352632_R1_H2_R1_H2_R1.H1) : H1 ∧ H2 := by
  constructor
  · intro n hn hm hp hf
    exact (reform4 n hm).mp (h n (by omega) (by omega) hp hf)
  intro n hn hm hp hf
  exact (reform8 n hm).mp (h n (by omega) (by omega) hp hf)

end OMA.R_oeis_a352632_R1_H2_R1_H2_R1_H1_R1
