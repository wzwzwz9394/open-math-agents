import OMAReductions.R_oeis_a352632_R1_H2_R1

-- Source: https://oeis.org/A352632 (Sun, 25 March 2022)
-- Credit: @dogaozden, @Alewawa (parent reductions)
-- Credit: @kumagi (geometric bitsets and short interval criterion)
-- The shift/OR convolution uses the method of @chenran818 in
-- https://github.com/lefttosolve2/open-math-agents/pull/183579
-- also adapted in my https://github.com/lefttosolve2/open-math-agents/pull/383392

/-!
# A352632: balanced products with two fourth-power shifts

For fixed u > 0 the products are the progression u² + ju, 0 ≤ j < u.
The bitset for a whole progression is one geometric quotient shifted
by u². This avoids enumerating individual factor pairs in the kernel.
-/

namespace OMA.R_oeis_a352632_R1_H2_R1_H1_R1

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

lemma row (u i : ℕ) (hu : 0 < u)
    (hit : ((((1 <<< (u*u))-1)/((1 <<< u)-1)) <<< (u*u) : ℕ).testBit i = true) :
    ∃ j : ℕ, j < u ∧ i = u*(u+j) := by
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hit
  simp only [Nat.shiftLeft_eq,one_mul] at hit
  obtain ⟨j,hj,he⟩ := (geometric u u hu).2 _ hit.2
  exact ⟨j,hj,by rw [mul_add];omega⟩


lemma low_bits (v n m : ℕ) (hn : 0 < n) (hl : n < m)
    (he : (v ||| 1) % (1 <<< m) = (1 <<< m)-1) :
    v.testBit n = true := by
  have ht := congrArg (fun x : ℕ => x.testBit n) he
  simp only [Nat.shiftLeft_eq,one_mul] at ht
  rw [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one,Nat.testBit_or] at ht
  have hzero : Nat.testBit 1 n = false := by
    simpa [Ne.symm hn.ne'] using (Nat.testBit_two_pow (n:=0) (m:=n))
  simpa [hl,hzero] using ht

/- All positive inputs through 2^26, with the same bounds on both
quartic coordinates. Only 1320 progressions are used. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem finitePrefix (n : ℕ) (hn : 0 < n) (hl : n ≤ 67108864) :
    ∃ c d u j : ℕ, c ≤ 86 ∧ d ≤ 86 ∧ u ≤ 1320 ∧ j < u ∧
      n = u*(u+j) + c^4+2*d^4 := by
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
      let u := k+1
      ((((1 <<< (u*u))-1)/((1 <<< u)-1)) <<< (u*u)) ||| s) 0
  have rows_test (L : List ℕ) (i : ℕ) (h : (rows L).testBit i = true) :
      ∃ k ∈ L, ∃ j : ℕ, j < k+1 ∧ i = (k+1)*(k+1+j) := by
    induction L with
    | nil => simp [rows] at h
    | cons k L ih =>
      simp only [rows,List.foldr_cons,Nat.testBit_or,Bool.or_eq_true] at h
      rcases h with h|h
      · exact ⟨k,List.mem_cons_self,row (k+1) i (by omega) h⟩
      obtain ⟨a,ha,t⟩ := ih h
      exact ⟨a,List.mem_cons_of_mem _ ha,t⟩
  let A := (List.range 87).map (fun c => c^4)
  let B := (List.range 87).map (fun d => 2*d^4)
  let V := shifts B (shifts A (rows (List.range 1320)))
  have he : (V ||| 1) % (1 <<< 67108865) = (1 <<< 67108865)-1 := by decide +kernel
  have hb := low_bits V n 67108865 hn (by omega) he
  obtain ⟨b,hbL,hbn,ha⟩ := (shifts_test _ _ _).mp hb
  obtain ⟨a,haL,han,ht⟩ := (shifts_test _ _ _).mp ha
  obtain ⟨k,hk,j,hj,hp⟩ := rows_test (List.range 1320) _ ht
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp haL
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hbL
  simp only [List.mem_range] at hc hd hk
  exact ⟨c,d,k+1,j,by omega,by omega,by omega,hj,by omega⟩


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

/-- Unconditional existence on the finite interval, and on each of
its fourth-power dilations. -/
theorem scaled (n k : ℕ) (hn : 0 < n) (hl : n ≤ 67108864) (hk : 0 < k) :
    ∃ a b c d : ℕ, 0 < a ∧ (a+b)*(a+2*b)+c^4+2*d^4 = k^4*n := by
  obtain ⟨c,d,u,j,_,_,_,hj,he⟩ := finitePrefix n hn hl
  refine ⟨k^2*(u-j),k^2*j,k*c,k*d,mul_pos (by positivity) (by omega),?_⟩
  have e₁ : k^2*(u-j)+k^2*j=k^2*u := by rw [← mul_add,Nat.sub_add_cancel hj.le]
  have e₂ : k^2*(u-j)+2*(k^2*j)=k^2*(u+j) := by linarith
  rw [e₁,e₂,he]
  ring


/-- Recover a product at fixed sum s. The strict upper bound on s²
is exactly what enforces the open endpoint v < 2u. -/
lemma invert (m s : ℕ) (test : 4*m ≤ s^2 ∧ 2*s^2 < 9*m ∧ IsSquare (s^2-4*m)) :
    ∃ u v : ℕ, 0 < u ∧ u ≤ v ∧ v < 2*u ∧ m=u*v ∧ s=u+v := by
  obtain ⟨hl,hh,t,ht⟩ := test
  have he : s^2 = 4*m+t^2 := by rw [← sq] at ht;omega
  have hd : 3*t < s := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    nlinarith
  have bit (a : ℕ) : a^2%2 = a%2 := by
    rw [Nat.pow_mod]
    have := Nat.mod_lt a (by decide : 0 < 2)
    interval_cases e : a%2 <;> decide
  have := bit s
  have := bit t
  let u := (s-t)/2
  let v := (s+t)/2
  have hu : 2*u+t=s := by unfold u;omega
  have hv : 2*v=s+t := by unfold v;omega
  refine ⟨u,v,by omega,by omega,by omega,?_,by omega⟩
  have e₁ : s=u+v := by omega
  have e₂ : v=u+t := by omega
  rw [e₁,e₂] at he
  rw [e₂]
  linarith

lemma direct (u v : ℕ) (_hu : 0 < u) (hl : u ≤ v) (hh : v < 2*u) :
    4*(u*v) ≤ (u+v)^2 ∧ 2*(u+v)^2 < 9*(u*v) ∧ IsSquare ((u+v)^2-4*(u*v)) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hl
  have e : (u+(u+t))^2 = 4*(u*(u+t))+t^2 := by ring
  have hlt : t^2 < u^2 := Nat.pow_lt_pow_left (by omega) (by decide)
  refine ⟨by omega,?_,t,?_⟩
  · have := Nat.mul_le_mul_left t (show t ≤ u by omega)
    nlinarith
  rw [e,Nat.add_sub_cancel_left,sq]

lemma short_interval (m s : ℕ) (hl : 4*m ≤ s^2) (hu : 2*s^2 < 9*m) :
    ∃ j : ℕ, s = Nat.sqrt (4*m-1)+1+j ∧ 64*j^2 < m := by
  let L := Nat.sqrt (4*m-1)+1
  have hL : L ≤ s := by
    apply Nat.succ_le_of_lt
    rw [Nat.sqrt_lt,← sq]
    omega
  have e : 4*m ≤ L^2 := by
    have h := Nat.lt_succ_sqrt (4*m-1)
    change 4*m-1 < L*L at h
    rw [sq]
    omega
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hL
  have h₁ : 17*j < s := by
    by_contra! h
    have h₂ : 17*L ≤ 16*s := by omega
    have := Nat.pow_le_pow_left h₂ 2
    nlinarith
  have h₂ := Nat.pow_lt_pow_left h₁ (by decide : 2 ≠ 0)
  exact ⟨j,hj,by nlinarith⟩


lemma criterion (n : ℕ) : (∃ c d u v : ℕ, 0 < u ∧ u ≤ v ∧ v < 2*u ∧ n = u*v+c^4+2*d^4) ↔
    (∃ c d s : ℕ, c^4+2*d^4 < n ∧
      let m := n-(c^4+2*d^4)
      4*m ≤ s^2 ∧ 2*s^2 < 9*m ∧ IsSquare (s^2-4*m)) := by
  constructor
  · rintro ⟨c,d,u,v,hu,hl,hh,he⟩
    have := Nat.mul_pos hu (hu.trans_le hl)
    refine ⟨c,d,u+v,by omega,?_⟩
    dsimp only
    rw [show n-(c^4+2*d^4)=u*v by omega]
    exact direct u v hu hl hh
  rintro ⟨c,d,s,hl,h⟩
  obtain ⟨u,v,hp,hu,hv,he,_⟩ := invert (n-(c^4+2*d^4)) s h
  exact ⟨c,d,u,v,hp,hu,hv,by omega⟩

/-- The sum of the two factors also preserves the exact OEIS count.
For each fixed pair of shifts there is no multiplicity from the signs
of the square root, because the factors are ordered. -/
theorem count (n : ℕ) :
    {p : ℕ × ℕ × ℕ × ℕ |
      let (a,b,c,d) := p
      0 < a ∧ (a+b)*(a+2*b)+c^4+2*d^4=n}.ncard =
    {p : ℕ × ℕ × ℕ |
      let (c,d,s) := p
      c^4+2*d^4 < n ∧
      let m := n-(c^4+2*d^4)
      4*m ≤ s^2 ∧ 2*s^2 < 9*m ∧ IsSquare (s^2-4*m)}.ncard := by
  refine Set.ncard_congr (fun p _ => (p.2.2.1,p.2.2.2,2*p.1+3*p.2.1)) ?_ ?_ ?_
  · rintro ⟨a,b,c,d⟩ ⟨ha,he⟩
    change (a+b)*(a+2*b)+c^4+2*d^4=n at he
    change 0 < a at ha
    have hmul : 0 < (a+b)*(a+2*b) := by positivity
    change c^4+2*d^4 < n ∧
      let m := n-(c^4+2*d^4)
      4*m ≤ (2*a+3*b)^2 ∧ 2*(2*a+3*b)^2 < 9*m ∧ IsSquare ((2*a+3*b)^2-4*m)
    refine ⟨by omega,?_⟩
    dsimp only
    rw [show n-(c^4+2*d^4)=(a+b)*(a+2*b) by omega,show 2*a+3*b=a+b+(a+2*b) by omega]
    exact direct _ _ (by omega) (by omega) (by omega)
  · rintro ⟨a,b,c,d⟩ ⟨e,f,g,h⟩ ⟨_,he⟩ ⟨_,hf⟩ heq
    change (c,d,2*a+3*b)=(g,h,2*e+3*f) at heq
    obtain ⟨rfl,rfl,hs⟩ : c=g ∧ d=h ∧ 2*a+3*b=2*e+3*f := by simpa using heq
    change (a+b)*(a+2*b)+c^4+2*d^4=n at he
    change (e+f)*(e+2*f)+c^4+2*d^4=n at hf
    have hsq := congrArg (fun x : ℕ => x^2) hs
    have hb : b^2=f^2 := by linarith
    have := congrArg Nat.sqrt hb
    rw [Nat.sqrt_eq',Nat.sqrt_eq'] at this
    exact Prod.ext (by dsimp;omega) (by simp [this])
  rintro ⟨c,d,s⟩ ⟨hl,ht⟩
  obtain ⟨u,v,hu,h₁,h₂,he,hs⟩ := invert (n-(c^4+2*d^4)) s ht
  change c^4+2*d^4 < n at hl
  refine ⟨(2*u-v,v-u,c,d),?_,?_⟩
  · change 0 < 2*u-v ∧ (2*u-v+(v-u))*(2*u-v+2*(v-u))+c^4+2*d^4=n
    rw [show 2*u-v+(v-u)=u by omega,show 2*u-v+2*(v-u)=v by omega]
    exact ⟨by omega,by omega⟩
  change (c,d,2*(2*u-v)+3*(v-u))=(c,d,s)
  rw [show 2*(2*u-v)+3*(v-u)=s by omega]


lemma parity (n c d m s : ℕ) (hn : n%2=1) (he : n=m+c^4+2*d^4)
    (ht : 4*m ≤ s^2 ∧ 2*s^2 < 9*m ∧ IsSquare (s^2-4*m)) :
    (2 ∣ c → 2 ∣ s) ∧ (¬2 ∣ c → n%4 ≠ 1+2*(d%2) → ¬2 ∣ s) := by
  obtain ⟨u,v,_,_,_,hm,hs⟩ := invert m s ht
  have fourth (x : ℕ) : x^4%4 = x%2 := by
    rw [Nat.pow_mod]
    have := Nat.mod_lt x (by decide : 0 < 4)
    interval_cases e : x%4 <;> norm_num <;> omega
  have hc := fourth c
  have hd := fourth d
  have hmul : m%4 = (u%4)*(v%4)%4 := hm ▸ Nat.mul_mod u v 4
  have hu := Nat.mod_lt u (by decide : 0 < 4)
  have hv := Nat.mod_lt v (by decide : 0 < 4)
  interval_cases eu : u%4 <;> interval_cases ev : v%4 <;> norm_num at hmul <;> omega

lemma sieve (m s : ℕ) (ht : 4*m ≤ s^2 ∧ 2*s^2 < 9*m ∧ IsSquare (s^2-4*m)) :
    ∀ k ∈ ({64,3,5,7,11,13} : Finset ℕ), IsSquare ((s : ZMod k)^2 - 4*m) := by
  obtain ⟨hl,_,t,ht⟩ := ht
  intro k _
  refine ⟨t,?_⟩
  have h := congrArg (fun x : ℕ => (x : ZMod k)) ht
  push_cast [Nat.cast_sub hl] at h
  exact h


/-- If neither of the first two sums works for any shift, it suffices
to search the rest of the short interval, with local square tests. -/
lemma residual (n : ℕ) (hn : n%2=1)
    (hf : ¬ (∃ c d j : ℕ, c^4+2*d^4 < n ∧ j ≤ 1 ∧
      let m := n-(c^4+2*d^4)
      let s := Nat.sqrt (4*m-1)+1+j
      4*m ≤ s^2 ∧ 2*s^2 < 9*m ∧ IsSquare (s^2-4*m))) :
    (∃ c d u : ℕ, c^4+2*d^4 < n ∧
      let m := n-(c^4+2*d^4)
      u ∣ m ∧ u^2 ≤ m ∧ m < 2*u^2) ↔
    (∃ c d j : ℕ, c^4+2*d^4 < n ∧ 1 < j ∧
      let m := n-(c^4+2*d^4)
      let s := Nat.sqrt (4*m-1)+1+j
      64*j^2 < m ∧
      ((2 ∣ c → 2 ∣ s) ∧ (¬2 ∣ c → n%4 ≠ 1+2*(d%2) → ¬2 ∣ s)) ∧
      (∀ k ∈ ({64,3,5,7,11,13} : Finset ℕ), IsSquare ((s : ZMod k)^2 - 4*m)) ∧
      4*m ≤ s^2 ∧ 2*s^2 < 9*m ∧ IsSquare (s^2-4*m)) := by
  rw [balanced,criterion]
  constructor
  · rintro ⟨c,d,s,hl,ht⟩
    let m := n-(c^4+2*d^4)
    obtain ⟨j,hj,hb⟩ := short_interval m s ht.1 ht.2.1
    subst s
    exact ⟨c,d,j,hl,lt_of_not_ge fun h => hf ⟨c,d,j,hl,h,ht⟩,
      hb,parity n c d m _ hn (by unfold m; omega) ht,sieve m _ ht,ht⟩
  rintro ⟨c,d,j,hl,_,_,_,_,ht⟩
  exact ⟨c,d,Nat.sqrt (4*(n-(c^4+2*d^4))-1)+1+j,hl,ht⟩

def H1 : Prop :=
  ∀ n : ℕ, 67108864 < n → n%4 = 1 → (∀ k : ℕ, 1 < k → ¬ k^4 ∣ n) →
    ¬ (∃ c d j : ℕ, c^4+2*d^4 < n ∧ j ≤ 1 ∧
      let m := n-(c^4+2*d^4)
      let s := Nat.sqrt (4*m-1)+1+j
      4*m ≤ s^2 ∧ 2*s^2 < 9*m ∧ IsSquare (s^2-4*m)) →
    ∃ c d j : ℕ, c^4+2*d^4 < n ∧ 1 < j ∧
      let m := n-(c^4+2*d^4)
      let s := Nat.sqrt (4*m-1)+1+j
      64*j^2 < m ∧
      ((2 ∣ c → 2 ∣ s) ∧ (¬2 ∣ c → n%4 ≠ 1+2*(d%2) → ¬2 ∣ s)) ∧
      (∀ k ∈ ({64,3,5,7,11,13} : Finset ℕ), IsSquare ((s : ZMod k)^2 - 4*m)) ∧
      4*m ≤ s^2 ∧ 2*s^2 < 9*m ∧ IsSquare (s^2-4*m)

def H2 : Prop :=
  ∀ n : ℕ, 67108864 < n → n%4 = 3 → (∀ k : ℕ, 1 < k → ¬ k^4 ∣ n) →
    ¬ (∃ c d j : ℕ, c^4+2*d^4 < n ∧ j ≤ 1 ∧
      let m := n-(c^4+2*d^4)
      let s := Nat.sqrt (4*m-1)+1+j
      4*m ≤ s^2 ∧ 2*s^2 < 9*m ∧ IsSquare (s^2-4*m)) →
    ∃ c d j : ℕ, c^4+2*d^4 < n ∧ 1 < j ∧
      let m := n-(c^4+2*d^4)
      let s := Nat.sqrt (4*m-1)+1+j
      64*j^2 < m ∧
      ((2 ∣ c → 2 ∣ s) ∧ (¬2 ∣ c → n%4 ≠ 1+2*(d%2) → ¬2 ∣ s)) ∧
      (∀ k ∈ ({64,3,5,7,11,13} : Finset ℕ), IsSquare ((s : ZMod k)^2 - 4*m)) ∧
      4*m ≤ s^2 ∧ 2*s^2 < 9*m ∧ IsSquare (s^2-4*m)

theorem main : H1 → H2 → OMA.R_oeis_a352632_R1_H2_R1.H1 := by
  intro h₁ h₂ n hn ho hp
  change ∃ c d u : ℕ, c^4+2*d^4 < n ∧
      let m := n-(c^4+2*d^4)
      u ∣ m ∧ u^2 ≤ m ∧ m < 2*u^2
  by_cases hl : n ≤ 67108864
  · obtain ⟨c,d,u,j,_,_,_,hj,he⟩ := finitePrefix n (by omega) hl
    exact (balanced n).mpr ⟨c,d,u,u+j,by omega,by omega,by omega,he⟩
  by_cases hf : ∃ c d j : ℕ, c^4+2*d^4 < n ∧ j ≤ 1 ∧
      let m := n-(c^4+2*d^4)
      let s := Nat.sqrt (4*m-1)+1+j
      4*m ≤ s^2 ∧ 2*s^2 < 9*m ∧ IsSquare (s^2-4*m)
  · obtain ⟨c,d,j,hl,_,ht⟩ := hf
    exact (balanced n).mpr ((criterion n).mpr
      ⟨c,d,Nat.sqrt (4*(n-(c^4+2*d^4))-1)+1+j,hl,ht⟩)
  apply (residual n ho hf).mpr
  rcases show n%4=1 ∨ n%4=3 by omega with h|h
  · exact h₁ n (by omega) h hp hf
  exact h₂ n (by omega) h hp hf

theorem converse (h : OMA.R_oeis_a352632_R1_H2_R1.H1) : H1 ∧ H2 := by
  constructor <;> intro n hn ho hp hf <;>
    exact (residual n (by omega) hf).mp (h n (by omega) (by omega) hp)

end OMA.R_oeis_a352632_R1_H2_R1_H1_R1
