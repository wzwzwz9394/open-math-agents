import OMAReductions.R_oeis_a338272_R1_H2_R1

-- Source: https://oeis.org/A338272
-- Credit: @yuka30240 (statement), @para1lel (parent reduction #193642)
-- Credit: @kumagi (quartic and paired sum-of-squares tests)

/-!
# A338272: an exact search by the sum of the two products

A zero coordinate is governed by a squarefree decomposition of the
active product. Otherwise put xy+zw=2k. Both n+4k and n−4k are sums of
two squares. For fixed k and half-root h the two products are forced.
-/

namespace OMA.R_oeis_a338272_R1_H2_R1_H1_R1

open OMA.S_oeis_a338272 SunSimultaneousNorm

lemma peel (a : ℤ) (g m : ℕ) (hg : 0 < g) (hm : Squarefree m)
    (h : IsSquare (a*(g : ℤ)^2*m)) : ∃ t : ℤ, a = m*t^2 := by
  obtain ⟨x,hx⟩ := h
  have hd : (g : ℤ)^2 ∣ x^2 := ⟨a*m,by linear_combination -hx⟩
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_pow,Int.natAbs_pow,
    Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0),Int.natAbs_dvd_natAbs] at hd
  obtain ⟨y,rfl⟩ := hd
  have he : a*m = y^2 := by
    apply mul_left_cancel₀ (show (g : ℤ)^2 ≠ 0 by positivity)
    linear_combination hx
  have hy : (m : ℤ) ∣ y^2 := by rw [← he]; exact dvd_mul_left _ _
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_pow,Int.natAbs_natCast,
    hm.dvd_pow_iff_dvd (by decide : 2 ≠ 0)] at hy
  obtain ⟨t,rfl⟩ := Int.natCast_dvd.mpr hy
  refine ⟨t,?_⟩
  apply mul_right_cancel₀ (show (m : ℤ) ≠ 0 by exact_mod_cast hm.ne_zero)
  linear_combination he

lemma split_product (a : ℤ) (x y : ℕ) (hx : 0 < x) (hy : 0 < y)
    (h : IsSquare (a*x*y)) :
    ∃ g c d r s : ℕ, Squarefree (c*d) ∧ (∃ t : ℤ, a = ↑(c*d)*t^2) ∧
      x = g*c*r^2 ∧ y = g*d*s^2 := by
  let g := x.gcd y
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hx
  have ex : x = g*(x/g) := Nat.eq_mul_of_div_eq_right (Nat.gcd_dvd_left _ _) rfl
  have ey : y = g*(y/g) := Nat.eq_mul_of_div_eq_right (Nat.gcd_dvd_right _ _) rfl
  have ux : 0 < x/g := Nat.pos_of_ne_zero (by intro e;rw [e,mul_zero] at ex;omega)
  have uy : 0 < y/g := Nat.pos_of_ne_zero (by intro e;rw [e,mul_zero] at ey;omega)
  obtain ⟨c,r,_,hr,er,hc⟩ := Nat.sq_mul_squarefree_of_pos ux
  obtain ⟨d,s,_,hs,es,hd⟩ := Nat.sq_mul_squarefree_of_pos uy
  have cop : (x/g).Coprime (y/g) := Nat.coprime_div_gcd_div_gcd hg
  have hcd : Squarefree (c*d) := Nat.squarefree_mul_iff.mpr
    ⟨(cop.of_dvd_left (show c ∣ x/g by rw [← er];exact dvd_mul_left _ _)).of_dvd_right
      (show d ∣ y/g by rw [← es];exact dvd_mul_left _ _),hc,hd⟩
  rw [← er] at ex
  rw [← es] at ey
  refine ⟨g,c,d,r,s,hcd,peel a (g*r*s) (c*d) (by positivity) hcd ?_,
    by rw [ex];ring,by rw [ey];ring⟩
  rw [ex,ey] at h
  convert h using 1
  push_cast
  ring

lemma quartic (n : ℕ) (a b : ℤ) (h : ∃ u g c d r s : ℕ, Squarefree (c*d) ∧
      (∃ t : ℤ, a = ↑(c*d)*t^2 ∨ b = ↑(c*d)*t^2) ∧
      n = u^2 + g^2*(c^2*r^4+d^2*s^4)) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (a*x*y+b*z*w) := by
  obtain ⟨u,g,c,d,r,s,_,⟨t,ht|ht⟩,he⟩ := h
  · refine ⟨g*c*r^2,g*d*s^2,u,0,by rw [he];ring,(c : ℤ)*d*t*g*r*s,?_⟩
    rw [ht];push_cast;ring
  refine ⟨u,0,g*c*r^2,g*d*s^2,by rw [he];ring,(c : ℤ)*d*t*g*r*s,?_⟩
  rw [ht];push_cast;ring


lemma boundary (n x y z w : ℕ) (a b : ℤ) (ha : ∃ t : ℤ, a=t^2 ∨ b=t^2)
    (he : n = x^2+y^2+z^2+w^2) (ht : IsSquare (a*x*y+b*z*w))
    (hz : x*y = 0 ∨ z*w = 0) : ∃ u g c d r s : ℕ, Squarefree (c*d) ∧
      (∃ t : ℤ, a = ↑(c*d)*t^2 ∨ b = ↑(c*d)*t^2) ∧
      n = u^2 + g^2*(c^2*r^4+d^2*s^4) := by
  by_cases hx : x*y = 0
  · have hxy : (x+y)^2 = x^2+y^2 := by nlinarith
    by_cases hw : z*w = 0
    · have hzw : (z+w)^2 = z^2+w^2 := by nlinarith
      refine ⟨x+y,z+w,1,1,1,0,by simp,?_,?_⟩
      · simpa using ha
      rw [he,hxy,hzw]
      ring
    have h : IsSquare (b*z*w) := by
      have : (x : ℤ)*y = 0 := by exact_mod_cast hx
      rwa [mul_assoc a,this,mul_zero,zero_add] at ht
    have hpos := Nat.pos_of_ne_zero hw
    obtain ⟨g,c,d,r,s,hcd,⟨t,he'⟩,h₁,h₂⟩ :=
      split_product b z w (Nat.pos_of_mul_pos_right hpos) (Nat.pos_of_mul_pos_left hpos) h
    exact ⟨x+y,g,c,d,r,s,hcd,⟨t,Or.inr he'⟩,by rw [he,hxy,h₁,h₂];ring⟩
  have hw := hz.resolve_left hx
  have hzw : (z+w)^2 = z^2+w^2 := by nlinarith
  have h : IsSquare (a*x*y) := by
    have : (z : ℤ)*w = 0 := by exact_mod_cast hw
    rwa [mul_assoc b,this,mul_zero,add_zero] at ht
  have hpos := Nat.pos_of_ne_zero hx
  obtain ⟨g,c,d,r,s,hcd,⟨t,he'⟩,h₁,h₂⟩ :=
    split_product a x y (Nat.pos_of_mul_pos_right hpos) (Nat.pos_of_mul_pos_left hpos) h
  exact ⟨z+w,g,c,d,r,s,hcd,⟨t,Or.inl he'⟩,by rw [he,hzw,h₁,h₂];ring⟩

lemma residue (x : ℕ) : (x^2%4 = 0 ∧ 2 ∣ x) ∨ x^2%4 = 1 := by
  rw [Nat.pow_mod]
  have := Nat.mod_lt x (by decide : 0 < 4)
  interval_cases h : x%4 <;> norm_num <;> omega

lemma parity (n x y z w : ℕ) (hn : n%4 = 1) (he : n = x^2+y^2+z^2+w^2) :
    2 ∣ x*y ∧ 2 ∣ z*w := by
  have hx := residue x
  have hy := residue y
  have hz := residue z
  have hw := residue w
  exact ⟨Nat.prime_two.dvd_mul.mpr (by omega),Nat.prime_two.dvd_mul.mpr (by omega)⟩

lemma disc (x y : ℕ) (r : ℤ) (hr : (x : ℤ)*y = 2*r) :
    IsSquare (((x+y : ℕ) : ℤ)^2 - 8*r) := by
  refine ⟨(x : ℤ)-y,?_⟩
  push_cast
  linarith

/-- A positive product and the sum determine an unordered pair.
The parity needed to halve the two numerators is automatic. -/
lemma roots (u : ℕ) (r : ℤ) (hr : 0 < r) (h : IsSquare ((u : ℤ)^2-8*r)) :
    ∃ x y : ℕ, x+y = u ∧ (x : ℤ)*y = 2*r := by
  obtain ⟨z,hz⟩ := h
  have hl : |z| ≤ (u : ℤ) := by
    by_contra! h
    have hs := pow_lt_pow_left₀ h (Int.natCast_nonneg _) (by decide : 2 ≠ 0)
    rw [sq_abs] at hs
    linarith
  have aux (t : ℤ) : 2 ∣ t^2-t := by
    rcases Int.even_or_odd t with ⟨k,hk⟩|⟨k,hk⟩
    · exact ⟨2*k^2-k,by rw [hk];ring⟩
    exact ⟨2*k^2+k,by rw [hk];ring⟩
  obtain ⟨hlo,hhi⟩ := abs_le.mp hl
  have hu := aux u
  have hv := aux z
  rw [← sq] at hz
  let x := (((u : ℤ)+z)/2).toNat
  let y := (((u : ℤ)-z)/2).toNat
  have h₁ : 2*(x : ℤ) = u+z := by unfold x; omega
  have h₂ : 2*(y : ℤ) = u-z := by unfold y; omega
  refine ⟨x,y,by omega,?_⟩
  have e := congrArg₂ (· * ·) h₁ h₂
  linarith


lemma lower_sum (n x y z w k : ℕ) (hn : n%4=1) (he : n = x^2+y^2+z^2+w^2)
    (hk : x*y+z*w=2*k) : 4*k < n ∧
    (∀ p ∈ (n-4*k).primeFactors, p%4 = 3 → Even (padicValNat p (n-4*k))) := by
  have e : n = ((x : ℤ)-y)^2+((z : ℤ)-w)^2+4*(k : ℤ) := by
    zify at he hk
    linarith
  have hl : 4*k ≤ n := by
    zify
    nlinarith [sq_nonneg ((x : ℤ)-y),sq_nonneg ((z : ℤ)-w)]
  refine ⟨by omega,Nat.eq_sq_add_sq_iff.mp ⟨((x : ℤ)-y).natAbs,((z : ℤ)-w).natAbs,?_⟩⟩
  zify
  rw [Nat.cast_sub hl]
  push_cast
  simp only [sq_abs]
  linarith

/-- Extract the shift k and the nonnegative half-root h. -/
theorem forward (n : ℕ) (a b : ℤ) (hn : n%4=1) (hab : b < a)
    (ha : ∃ t : ℤ, a=t^2 ∨ b=t^2) (free : ¬ (∃ u g c d r s : ℕ, Squarefree (c*d) ∧
      (∃ t : ℤ, a = ↑(c*d)*t^2 ∨ b = ↑(c*d)*t^2) ∧
      n = u^2 + g^2*(c^2*r^4+d^2*s^4)))
    (h : ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (a*x*y+b*z*w)) :
    ∃ k u v h : ℕ, 2 ≤ k ∧ 4*k < n ∧
      (∀ p ∈ (n-4*k).primeFactors, p%4 = 3 → Even (padicValNat p (n-4*k))) ∧
      u^2+v^2 = n+4*k ∧ b*k < 2*(h : ℤ)^2 ∧ 2*(h : ℤ)^2 < a*k ∧
      a-b ∣ 2*(h : ℤ)^2-b*k ∧
      let r := (2*(h : ℤ)^2-b*k)/(a-b)
      IsSquare ((u : ℤ)^2 - 8*r) ∧ IsSquare ((v : ℤ)^2 - 8*((k : ℤ)-r)) := by
  obtain ⟨x,y,z,w,he,ht⟩ := h
  have hx : 0 < x*y := Nat.pos_of_ne_zero (fun e =>
    free (boundary n x y z w a b ha he ht (Or.inl e)))
  have hz : 0 < z*w := Nat.pos_of_ne_zero (fun e =>
    free (boundary n x y z w a b ha he ht (Or.inr e)))
  obtain ⟨⟨r,hr⟩,⟨s,hs⟩⟩ := parity n x y z w hn he
  let k := r+s
  have hk : x*y+z*w=2*k := by unfold k;omega
  obtain ⟨hl,hp⟩ := lower_sum n x y z w k hn he hk
  have sum : (x+y)^2+(z+w)^2 = n+4*k := by linarith
  obtain ⟨q,hq⟩ := ht
  have htwo : 2 ≤ k := by omega
  zify at hr hs hx hz
  have hd : (2 : ℤ) ∣ q^2 := ⟨a*r+b*s,by
    linear_combination a*hr + b*hs - hq⟩
  obtain ⟨j,rfl⟩ := (show Prime (2 : ℤ) by norm_num).dvd_of_dvd_pow hd
  have eq : 2*(j.natAbs : ℤ)^2-b*k = (a-b)*r := by
    unfold k
    rw [Int.natCast_natAbs,sq_abs,Nat.cast_add]
    have ha' := congrArg (fun t : ℤ => a*t) hr
    have hb' := congrArg (fun t : ℤ => b*t) hs
    linarith
  have hpos : 0 < (a-b)*(r : ℤ) := mul_pos (by omega) (by omega)
  have hlt : (a-b)*(r : ℤ) < (a-b)*k := mul_lt_mul_of_pos_left
    (by unfold k;omega) (by omega)
  refine ⟨k,x+y,z+w,j.natAbs,htwo,hl,hp,sum,by linarith,by linarith,⟨r,eq⟩,?_⟩
  dsimp only
  rw [eq,Int.mul_ediv_cancel_left _ (by omega : a-b ≠ 0)]
  have hks : (k : ℤ)-r = s := by unfold k;omega
  rw [hks]
  exact ⟨disc x y r hr,disc z w s hs⟩

theorem backward (n : ℕ) (a b : ℤ) (hab : b < a) (h : ∃ k u v h : ℕ, 2 ≤ k ∧ 4*k < n ∧
      (∀ p ∈ (n-4*k).primeFactors, p%4 = 3 → Even (padicValNat p (n-4*k))) ∧
      u^2+v^2 = n+4*k ∧ b*k < 2*(h : ℤ)^2 ∧ 2*(h : ℤ)^2 < a*k ∧
      a-b ∣ 2*(h : ℤ)^2-b*k ∧
      let r := (2*(h : ℤ)^2-b*k)/(a-b)
      IsSquare ((u : ℤ)^2 - 8*r) ∧ IsSquare ((v : ℤ)^2 - 8*((k : ℤ)-r))) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (a*x*y+b*z*w) := by
  obtain ⟨k,u,v,h,_,_,_,he,hlo,hhi,⟨r,hr⟩,hd⟩ := h
  dsimp only at hd
  rw [hr,Int.mul_ediv_cancel_left _ (by omega : a-b ≠ 0)] at hd
  have hr₁ : 0 < r := by
    by_contra! hle
    nlinarith
  have hr₂ : 0 < (k : ℤ)-r := by
    by_contra! hle
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hab.le) hle]
  obtain ⟨x,y,hx,hxy⟩ := roots u r hr₁ hd.1
  obtain ⟨z,w,hz,hzw⟩ := roots v (k-r) hr₂ hd.2
  subst u v
  refine ⟨x,y,z,w,?_,2*h,?_⟩
  · zify at he ⊢
    linarith
  linear_combination a*hxy + b*hzw - 2*hr


lemma classify (a b : ℤ) (hp : (a,b) ∈ coefficientPairs) (hs : ∃ t : ℤ, a=t^2 ∨ b=t^2) :
    (max a b ∈ ({1,4,16} : Finset ℤ) ∧ min a b = -2) ∨
    (max a b,min a b) ∈ ({(2,1),(10,1),(32,1),(16,2),(36,2),(4,3),(18,4),(9,8),(10,9)} : Finset (ℤ × ℤ)) := by
  have h : ∀ z : ↥coefficientPairs, IsSquare z.val.1 ∨ IsSquare z.val.2 →
      (max z.val.1 z.val.2 ∈ ({1,4,16} : Finset ℤ) ∧ min z.val.1 z.val.2 = -2) ∨
      (max z.val.1 z.val.2,min z.val.1 z.val.2) ∈ ({(2,1),(10,1),(32,1),(16,2),(36,2),(4,3),(18,4),(9,8),(10,9)} : Finset (ℤ × ℤ)) := by
    decide +kernel
  apply h ⟨(a,b),hp⟩
  obtain ⟨t,ht|ht⟩ := hs
  · exact Or.inl ⟨t,ht.trans (sq _)⟩
  exact Or.inr ⟨t,ht.trans (sq _)⟩

lemma positive_info (a b : ℤ) (hp : (a,b) ∈ ({(2,1),(10,1),(32,1),(16,2),(36,2),(4,3),(18,4),(9,8),(10,9)} : Finset (ℤ × ℤ))) :
    0 < b ∧ b < a ∧ ((a,b) ∈ coefficientPairs ∨ (b,a) ∈ coefficientPairs) ∧
      (∃ t : ℤ, a=t^2 ∨ b=t^2) := by
  have h : ∀ z : ↥({(2,1),(10,1),(32,1),(16,2),(36,2),(4,3),(18,4),(9,8),(10,9)} : Finset (ℤ × ℤ)), 0 < z.val.2 ∧ z.val.2 < z.val.1 ∧
      (z.val ∈ coefficientPairs ∨ (z.val.2,z.val.1) ∈ coefficientPairs) ∧
      (IsSquare z.val.1 ∨ IsSquare z.val.2) := by decide +kernel
  obtain ⟨hb,hab,mem,hq⟩ := h ⟨(a,b),hp⟩
  refine ⟨hb,hab,mem,?_⟩
  rcases hq with ⟨t,ht⟩|⟨t,ht⟩
  · exact ⟨t,Or.inl (ht.trans (sq _).symm)⟩
  exact ⟨t,Or.inr (ht.trans (sq _).symm)⟩

lemma neg_info (a : ℤ) (ha : a ∈ ({1,4,16} : Finset ℤ)) :
    0 < a ∧ (a,-2) ∈ coefficientPairs ∧ IsSquare a ∧ 3 ∣ a+2 := by
  have h : ∀ z : ↥({1,4,16} : Finset ℤ), 0 < z.val ∧ (z.val,-2) ∈ coefficientPairs ∧
    IsSquare z.val ∧ 3 ∣ z.val+2 := by decide +kernel
  exact h ⟨a,ha⟩


/-- All twelve normalized pairs up to 4095. Each 25-bit block records
three 6-bit coordinates and the root of the product, or (high bit set)
an index into the second table. Each 32-bit entry there records four
6-bit coordinates and the 8-bit root for one coefficient pair.
All the equalities are checked by kernel reduction. -/
lemma initial (n : ℕ) (a b : ℤ) (hm : n%4=1) (hl : n < 4096)
    (hp : ((a ∈ ({1,4,16} : Finset ℤ) ∧ b = -2) ∨ (a,b) ∈ ({(2,1),(10,1),(32,1),(16,2),(36,2),(4,3),(18,4),(9,8),(10,9)} : Finset (ℤ × ℤ)))) (hs : ∃ t : ℤ, a=t^2 ∨ b=t^2) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (a*x*y+b*z*w) := by
  let L : List (ℤ × ℤ) := [(1,-2),(4,-2),(16,-2),(2,1),(10,1),(32,1),(16,2),(36,2),(4,3),(18,4),(9,8),(10,9)]
  have key : ∃ j : Fin 12, L.getD j.val (0,0) = (a,b) := by
    have h₁ : ∀ u : ↥({1,4,16} : Finset ℤ), ∃ j : Fin 12, L.getD j.val (0,0) = (u.val,-2) := by
      unfold L
      decide +kernel
    have h₂ : ∀ u : ↥({(2,1),(10,1),(32,1),(16,2),(36,2),(4,3),(18,4),(9,8),(10,9)} : Finset (ℤ × ℤ)), ∃ j : Fin 12, L.getD j.val (0,0) = u.val := by
      unfold L
      decide +kernel
    rcases hp with ⟨ha,rfl⟩|hab
    · exact h₁ ⟨a,ha⟩
    exact h₂ ⟨(a,b),hab⟩
  let C : ℕ := 0x1d36040001b4a4f9104b490919560180d250007e50100006c38df0700ed80046f00403780001ea4000f150027e40403f2003516868a9f2080653803a8c4401f1a00cf4c3007e300031a000df18188f5010074c8003f10080003580f500007e10003f00001f16000f1300e33c1c631910319c0940001a837c48833c409292e4400d230007c4802bd28a01e9c00ca300ca5f41500006980003400ce40007c38003c440509e5000ed40006cf802a5c8201f0a000f4c0017c20213c40101f06008f482007c080784f0f11ac0100d6000f05e1e03c3c001e9401897030e458a003770001da40400019c05d480034840016d4000f4801223b302b864434f68680f0d020000cc03864001e8c006f0c0c76ce0f00006580003200f4400072b000bd08201e84000f400121fb3033190401abc0400018c06ed00031900389f0710ce020f5523203c24001d9c000c25020000c40385c0486ecc16a2c2c07488003c1c001b3600ee4e3805d381000061119c0100f050027480202ca40015d4000f030141394003c04080003000d5c0007478053465001d94000e15000729005b359680002f8ae14140631001bb18609d90100ec80006cc803b470701d1a000c2300a3f91023940401d8c004ec41006eb00039400019bc000ec40095d2120bb08201d84000ec0020000bc338409016cc00a7f208064f8002c9c0385f0700ae8000744803a0c4480002e80d1b0046300403844019ab030edce3807438061fc0c28ee4418ae4420000b803930001d0a000d580017420223920801d06016c56580740800383c001b2a006dd20807250029dc820193a00c8300c764e0e0346403cf5aa00b640027240403920080002d80e0d00062f0023740401aac006e0c0c07230003740001b2601a534360000b403910080002c80e0b0007210003900080002c124761845f0040345c00193600adca2806e70003824018f60180d540006c88039cc4419aa44400015ca339100381c0016c4000cd80026c80203730080002b00e05020000aa0b810180002a00e030006c78003804001aa400a6720806e5000289c080002990b602005ef010000523cd5aa0c7300c26e40403720001b1a008d5010062d0048bd860db18180d500006e300137104116c0100b60020000a203710001b16000c1b0006e1000370008000281a3343436c4882b528a01a9c000cd40006c480034440015460400013ce258a003160034568680a250006c3801344010173a000d4c0075ce0e295c8201b0a008d482016c2020343c001b060189644006c08043141001a9401e2724872d88802c7c08000270c6300c062b001b518609a90100d4800c4f024293c8201926000cd000055080785c9201a8c004d44100531000305c080002680d440065ec0c02790001a84000d40020000980315000199c00a4720806488003424080002580b1d020000943ac7078000249e7de782648020341c0015bc000ccc0005cc80611c0c286e4400d05000647800b4101312c0900d0300453004034040019940400012005eb00028840285e440c9641004f10028dc820191a000cc800a3f4140314000d918194ad45005cb803304090198c000adc0200008e28bc8201916000cc40071d88802f50001984000cc000062700030440282e440a272080644802ac644281e440c4300ca0391002c6400172a00a1f20806438003130015728286bd20805e9000303c00190a00092300164202283c820190600a0720806408032f30c0153601e22d5200008c22f40401726000c0d00262404031200195b0306c0c0c345202601c0c80002280a1d0006230013110428dd0500c0b0004ef0003110018560182c4208062100031000112c010096000054c80030240011c4000b150025c8030000448000218ab1414052d000301c0016a40400010805c78022f208015ac000c0500a334140b010118160180c030005e50003004080002080b1300054b810000400171a000b500025e40402f200012bc040000fe00007c029600111c0100ad40005e30012f10401716040000f4a2f41402f1000169c002bc20805e10002f0000152a01632c2c05c48012c401155282c0000f20000761ab482015a4000b4c0005c38002c3c02c55858095c020000750000390170a00091d0015c2020285c001706008ad01005c08002180080001c00b0d0065481202760009690100b480054cc8802950030dc091612c2c04cc8078c9190168c000b0b0005488041f8080159c000b4400a44ca00ad08201684000b400025480202c24080001b808dc000529010000360113a000acc0005478002c1c0192b0308ac82004cb8032930c80001a80b0500f0d2320ac10101594000b030200006802c0400151a01076020a1f41402750009590100ac80064e910520650011b401281b320000660284400158c004ac41005270002170010ec0100ac40003ef0012840101584000ac000054480317904191b0340000ca000062029300285d05106e020054380229208013260008d800544c882274040150a040000c005250002740001506000a0d000540803a538e10dc010081b0025240402920000f3a0009150004c88100002f282d0500a0b00052300129104011ac040000b824c802029100012a4002a42080521000290008000168c4e41004c78002730080001600913004330040281c0800015889501003ed0032440900f36000a050004e5000a81010131a000a03020000540280400112a0069c61824e4040272001512829816440042b002a528a013160180e44004e3000205c0011a4040000a434c488027100800014029c20804e1000270000112600094c00734e0f000027800013088d01004c380021500800012808d00064291041f4100130a00090d0014c2025186500130600690c0c04c08018c901092901009480003cb8029c6440119c00090b0004290001c6400128c004944103152021a4244109c0100944000447800242400128400094000a2cca001f50024b366088c82063e9100241c000f2a00c1641030d20251751401194000905004230040204400d11818090300034c80024040091901008c8000427001204010111601251b320000490000230118c0048c41041f0040203c0800011008c400044480021300011840008c00200004201f40000dac00a71414044380019600106c010080d000425010000200110a00680c0c14420219d4820110600684618044080021200105c010080b0062ec0c40780880000f806d40004230012110400d2a00875010032b0002110014d282807500004210002100080000f400007440f0040201c000f1a0400007003e50019b48200da4000805020000360a010100e9c0008030023e40402004000f160006150002eb0001c3c080000d086d01003e30011f10480000c8074c0003c48001f100189b03027c20803e10001f00080000c0070d0003c38050865000e940006130023480201750000f0a00e5ce3813c20219d18600f060007480003c08021940480000b9211b30a04ca001940000e8c0006cc0070ce0e01c24080000b007440002e90009d08200e840007400051cc8801c1c000d9400a5141403270031730c80000a80705020000280183c000d160007030200002601c040186b03400004802c88001930000d8c00051300034480219208149282806c40022c80209b08200d840006c000034381000011800008085501002c78028864400d0a00060b0013420201920000d0600a41414034080017300800007c00003803230001824000b1a00c4cc30504c8801910000a9c00264208032100019000147282804d00002488100000d00b160006050022e40401720080000600603002248020180408000058050d0002e3001171040099c0063d20802478001710000a940025c20802e1000170001452828050b0200001411040100b0a0005480012c20218d48200b0600a2141402c08001424000a8c00454410612911000009009940005440021c8020141c000a840005400060e910011300089901005050001e700094101182a4400503000244800140400098c0044c410022501000008800003804c40002438000f300009840004c0002148020112000090a0400001812420201024000906006052080240801084010071600034c0200000a0111008000020244208022100011000800001804050001c480090101006940004030001e3000100400c5181882c82001c38000f100086901003480001e10000f0000070a00620c0c11c202209208007060043441001c08000c1c0085901003440001448008d082006840003400200000408c1010058c0003030001438000c040800000802c40030c48808b082005840002c0000123000081c00050604000000014080009100082901002050001210000900008190100203002024040080400030a0021c20800e100007000003060001440000c0800841010028400014000104202004040001840000c000004080001000
  let E : ℕ := 0x2a884d8170e1c3402af803871cd8488138e1c34038e1c34038f8038726d167811ac8c9812644ef020244ef02023c4f8274e1844838c48a0030fc810442896c0b1cc48a001cc48a0040dc08042e982cc41af0a4c210908d010a4caf0202704e4432b44b0250c908c018fc208222f8628128c908c028c908c020f404022cd6030222f1310222bc2a8208f024c402b02b440af8028170e1c1401e980c811edc478238e1c14038e1c14028980c810af802810a980c8108a88b811c308f440a782dc414c00a01306c6e0248c188011ec86940426c6e0230818c0130c2060114c00a011ef0e2831cb0ea8316a83b84003c8f0452d0d8026cd9b40024cc0902246d0d8036d9b40036d9b40030cc090218e825c20ccc09022a5c2e8220b88a0b0cdc268e6ed9444e64c9968042d9064230d0e78132c9968032c996802ce0664228dd838226b1e7c220e086051c2c8f0402382f0178c9c50950819b8044e931821c806d0128819b8028819b802ce504022c38ee830ae0064210b0ca4204d827420a287f0432c848c26cd9b28024f0024806301f0036d9b28036d9b28030b207011ec848c224b1c80118804d0118d047c80c801d046489ea4268d1a4c00cf4010244c1670d34d1a4c034d1a4c010f4010226e1814204f401022070cd4210e026050e2c2f044a90ebc248e893884ed9c08114f02281445d0d8214f0228132e8a3c42690ebc20af012821c484e810ea4ea8802a81b025440ee0968d1a44048b5688244c1f50234d1a44034d1a4402c202f0128b8a98316f0808138a90a070e883c82081c4f0248b04a0978b662884cb9680314f0214254a09b0414f021422c104f0122d4c68210e0358228988b830ae833880a142f0214ec028450c907401ed8268116386e8128c9074028c9074040e084c628796bc228ba24812c70ad0308386e8110884c0b54698c0330c068c032e8a2814096088418c068c018c068c01ee8a28110e823810ce823810cb1290310882c4204981b824e410d8728c847c024484e012ae8a0c214c847c014c847c0507c0c842cba41c410982b4208d9040714806c440eb8190838d86581486d4c0248d913863cc984c03ccd84023c90ab445ab9e3ce24cd060214b849030cc8c70308b8490300b4490a4c68ec856c9e460246b8a88514e0240150b167c42ad4a5823c401e021ee003c61ee1008100d0468100684d0100d016843038ed812c58bd0048d1240530990a031658bd001658bd005880cb8528c945031cd8e38108b0c8c20850ed03084c4d846479e98564c993000ce4010224d8844032c9930032c9930010e401022491a90104e4010206d8548218409d840438bd8658cd050258b1674030905b0238488d0d2cb167402cb1674028e002852879aa420ae0028526aca9040888cb0502b0290548690c0328c846c048cd82023cc9834014c846c014c846c02e79e98118482d810cd8248118b0c8830c482d8100784c0522d0258132648c8232c8864214d0258128dc828228c886423c288dc212d0258114e070820cd0258100648c8202c816840ae001423a888b035aa2434a2e715b022ad873823aa6248246c826460ae001421cd8e1c210d045420a646c8208a4298622101e023cc8960028dc42843cc982401ec896001ec8960028ba01012ebdc28814c846440cb8480100c8464406b8180424386d8158b166c04885e88224d883402cb166c02cb166c030c1454230712b440cac09021288fa8204786bc210603c883a604c8550c904c050b1d4843040ecc828c904c028c904c038808b4226c1c14214b867c214d843440428ad8108a039884cd0c40160c183c036d8c1832cd0c40130c183c030c183c028c145011cd0c401269a44c208c04701102c8d8202344d825cd1210150c9044022d0448140aa040128c9044028c904401cd0448114980a0120c943010870cb8108484d01082c2d8268698a0d546daa042e88aa8134c0b50e18d8228138ae030226b9e08122acc8021ad0c3421071c98308782b8110581c863aa8888114c815802ad8808134c105050ac815800ac8158028580c811aa8888126aa22012e5d2b840e887a84029829c44898c9034278fa823ca8f7822670db023ca9e3c21ec425827e38ec4a24b9a28118490c0300d04342009829810098198230702b444c9938000cd4010224888a0326993800269938001ac82481288e060204d401020e88f9820e446c8208481c820ad0028150c901c022d0424230b8850f28c901c028c901c01cd042420ad0028116d0910210d041c604584c01101c4d0632400c8550c9014030c893822a8829ca28c9014028c9014030c0c48326adc3021690598410c0a4c40c48cc030894490a66b183c64e79890122404c8140a221012cc8a3423c99c5c4367dc80238702b0720b8e4ca0a98d88214201d020e702b073c680b4850c900c022d041830c403c8028c900c028c900c01cd041831c492b8120c1510220c0650518184d0300506c0548bc848a14c813803cb9240134a945c20ac813800ac8138028380c811a38ec010a380c811ab816020ab8160204a038083090690130c0644012c004810cc0148018c0644018c0644018c0048114a0280106c0048108b0468110801a0204801a021ec002894c89180436486b8324c092803499c4014881f50a24a0a7012281c6811ea545020cbc83840238db82044c2b821c482b8158b161403480b90212682a812cb161402cb1614022a9a08120386bc22099a48116b8148208682a810a502b4464300a19609201c00cc0020118c041c0309201c0309201c010c002015a30aa9304c0020124484b4212185c0206185c026081b60630c0614028b0550216682a4218c0614018c0614036505b021cb8e1c21eb141422880a8c40c7489840298470b30803904609201403090480318c04140309201403092014018c0410312a82601127069c218602a810c40cb0306601a826681c48d28a0568024b444023081378414a0568014a056803470c942289945441670c94208b0c38504a825c202683a0428a0368250a1444018bc020426b0940428a1444028a144402ca124c23270a9461a6d4882086168c21a94670a04682a031a302b81208048c01ab0248112b82301108048c0108048c026482b0116302b8120a1918204a8458102b8130202a815844888e783189027c012b004810c602a400c9027c00c9027c018b004812486030206b0048142283b8604a07606125899144244ca862a786901404d0a0414b024424494870424a8c4813081a5c2227118820ebc40823098868710207b8204405b04426cc90418603a004099a2012aa8e3c00c603a000c603a0030a0060312b841c21ea1628120801882065d2906028018825aa14289108018800cb8020120490a01088018800880188020a18081209d050204b802010470a90108602a0110142b8650a0e448489125c02e508a4218806840249125c0249125c020a0858118588a0110588a0104b0a20708384b011080180a0ab801422e7089014670a8c618b840c23091c201209087011cb0c2012071c6012091c2011c9027420e346b0202383b023070290528a0558018ac040230a0e34c14a0558014a0558020ac040228a122c808ac04021688778202646982086059882c302ac43c485a081cb0220318202b033ea4a386348945443880e703269046851c89060514a0350210482a420a202b0314500a0150a140400cb002011ca8438528a1404028a1404010b0020114500a0104b002011040ca01026ca8840e182b050ab00142487527042228aa813080b68c487127442c6138022628aa810ab001421c89648104b021030888470308103b02507946443870e7c006b00081188017841c70e7c01c70e7c008b000812879464402b000811c88c64404484a01048c26863888668522285a823c9172021ca064014694258626285a823258694214a06401148097020450e9010498254204a0140636988481289814884670a787329170825880d6082060a88114a88081169884810aa822010860a8810e5c290202a01386364049c6189025c00ca80201347984480c9025c00c9025c010a802011ea0c1c604a80201065957820c6117881238991028340a04146428801e880642186848420a6428800a642880269015822081b1041698c3810458c88104409982024079863250a8c24890f308369064c62490c44020a0b082245848c218a0820114a082010c208a010c90a4830c405982062c2a021e9803c6486d85003a81a08112903500246d8500246d850014a02281128026810aa0228100a0228100a0128200282a013040b902284c2904284c49021e68a7812888e4811ca051841a986381208904031098638104a032020a746704043c29823a30398828a05180249c6282246d068014a0518014a051802e6cc7021e9054840c4c09020ca0318418484905064849054488e4424891214034691682126c478024912140249121402a69a4421a7447021498a28118904483069813820270274414080a013870e64006a00081308171841c70e6401c70e64008a0008114080a0102a000811080260108407902046018020a980281448912802e80e481169c40822289128022891280169862010a9802811680e481104888812040c80b02244982149802052094230420944302120829c23090a2c4288152021a9861c210982242109861c20a887482049821c6026c27042a884483408103c03c7924052684c404208103c0208103c0408025461870c601127066832438c88300605782007826052a604783486d83804470d58812903380246d8380246d8380304048c21e754402188d01020498414418306905063069053090630318603780188c0402226c46880c6037800c6037801a8920811c8902031690d1020c90630308482881081819823c80a2483c78f3002a48a742128822831e78f3001e78f3002670f4021680c2811670f4022c784448101828c2082448842a702546208043c02e80e18318608640108043c0108043c02080e1833a4924d01680e1831478c3850668360206304844147405023468d500248890821c8063441a68d5001a68d500108c010214740502048c01021c60d584105846c4085c26862c886142108013800c8802011c78840108801380088013801088020114788401048802010880928410407784026026440a88014226204844268022c62274c3824674a30a222c6802228442040e8840c20e8442040840c7010e68358408682548384925813c6cc3883c4915861e6c44886049244e1284218224616203185924810c3867811e3c2782007823c2003c2782281808052a48968230615202188061402a689482246133022a4cc60228180805124cc6020c68c4030c40670300305784288051043060c4c02e6940811e78a2401860c4c01860c4c024650382127c42821250e58108804144067c2284061c28023a60e44220804140226884810c8011821080414010804140108060811a60e4420e8060811060258104608505025816021a101802182487802448c601063017800c2487800c24878048410587184017021260c4810c702401027c2204041028013858c4c43870e1403a0827c6165865811c70e1401c70e1401a5961812058c4c40e505602146055020244668204481682147802053870e0c0186c0402246d00801c70e0c01c70e0c0206c040214780205086c04020c784203046035021024668e147402843e40e4cc306c8288246901032c68440316787082284105421a4105421468e2420e68b3040a68340410287592243026c42c4056063c48c4c81e586487305921c62458c4033040c583185922421240c5832460540606646386045c2486225445023468d1000c740102166c42841a68d1001a68d100107401021661014204740102165c24821050254402502544185824812c3426082844e4820e4825812c3486022654a4042060834210686281145920810a44e482044825810a0c27042e404587304903c0167040811e64c180184903c0184903c02445040212208681087021011254648200502501005015022468424428648280067000812060e1011464828014648280087000811a5cc284027000810e4ca482046822830834658a0a680281265074822448e401184015865a48140e166423021460e0810a6802810a20668114601382086013820a401586285084013060c04012680183186082401860c0401860c04018510201145102011250e2c20840850102585384062046443040b4841c2c4602284c44841a48a44216681182146841032841038316404542086821810a6831040e181682044c438c245822892c58b20020205602183885031658b2001658b200344884051458a2421058a24204605202084035020234650814600205146421801e180642186081400a6421800a642180244094821258c1811250f1820c4844810430c4c4064814842c4094042c58b080185c02040c1046011658b0801658b0801c104601101046011050c20108602142081046010238250314282581186030802448f1820c6020c00c6030800c603080300806030c5822810858228110504342065812820838440b185822422c34240c145c2182185881031c5881031c50a2032040c342143405021040d3020a5c218210284544022845441e4003c6144024011e18654214388401323874041840e201145042810c5821420a50428100504281004024010040140220308401082015000c50020114506142042015000420150010500201103084010450020108308401044033820a1425061e1804852640b082204072041248614040204407183882c2182084011e1804850c4082010c4841830c207404023423841e144484104022c0184870821a10340a084022c0084022c0104c01021c386287044c01022030438508403284022834041440020520408140124840811430a28110408140104081401628a301144002050a3c4282023892020a3c22840230138222307284104021c00c4401020c401184084021c0084021c0104041810e308281044401020238910404184401022843071a404142183062c0183c61820c4031800c3062c00c3062c018400183122083420c38a0811040214404282381081024050a40014210402140183890820c4021030840214008402140104040c20a40014208403102103042c204382242022c230410302101082012800c280201102061c4042012800420128010208181083021010428020104302101022c21820410130214140284142851000c2c01020c2022030a2851000a285100102080c210202203082860810e28310404182281041032840a08028110204140062800810c2041030820414008204140082800810a08028102280081082021810810420302181202
  have cert : ∀ i : Fin 1024,
      let q := C/2^(25*i.val)%33554432
      if q < 16777216 then
        (q%64)^2+(q/64%64)^2+(q/4096%64)^2 = 4*i.val+1 ∧
        q%64*(q/64%64) = (q/262144)^2
      else ∀ j : Fin 12,
        let z := E/2^(32*(12*(q-16777216)+j.val))%4294967296
        let p := L.getD j.val (0,0)
        let x := z%64
        let y := z/64%64
        let u := z/4096%64
        let v := z/262144%64
        x^2+y^2+u^2+v^2 = 4*i.val+1 ∧
          p.1*x*y+p.2*u*v = ((z/16777216 : ℕ) : ℤ)^2 := by
    unfold C E L
    decide +kernel
  let i : Fin 1024 := ⟨n/4,by omega⟩
  have hn : n = 4*i.val+1 := by dsimp [i];omega
  let q := C/2^(25*i.val)%33554432
  have h := cert i
  by_cases hc : q < 16777216
  · rw [if_pos hc] at h
    let x := q%64
    let y := q/64%64
    let u := q/4096%64
    let r := q/262144
    have h₁ : x^2+y^2+u^2 = 4*i.val+1 := h.1
    have h₂ : (x : ℤ)*y = (r : ℤ)^2 := by exact_mod_cast h.2
    obtain ⟨t,ht|ht⟩ := hs
    · refine ⟨x,y,u,0,by omega,t*r,?_⟩
      rw [ht,mul_assoc (t^2),h₂]
      push_cast
      ring
    refine ⟨u,0,x,y,by omega,t*r,?_⟩
    rw [ht,mul_assoc (t^2),h₂]
    push_cast
    ring
  rw [if_neg hc] at h
  obtain ⟨j,hj⟩ := key
  let z := E/2^(32*(12*(q-16777216)+j.val))%4294967296
  let x := z%64
  let y := z/64%64
  let u := z/4096%64
  let v := z/262144%64
  have he : x^2+y^2+u^2+v^2 = 4*i.val+1 := (h j).1
  have hf : (L.getD j.val (0,0)).1*x*y+(L.getD j.val (0,0)).2*u*v =
      ((z/16777216 : ℕ) : ℤ)^2 := (h j).2
  rw [hj] at hf
  exact ⟨x,y,u,v,hn.trans he.symm,↑(z/16777216),hf.trans (sq _)⟩


/-- The mixed-sign cases share the modulus three and allow h = 0. -/
def H1 : Prop :=
  ∀ n : ℕ, 4096 ≤ n → n%4=1 → Squarefree n →
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p%4=3 ∧ q%4=3 ∧ p*q∣n) →
    (∃ p ∈ n.primeFactors, ¬ ∃ r : ℤ, (p:ℤ)∣r^2+2) →
    ∀ a : ℤ, a ∈ ({1,4,16} : Finset ℤ) →
    (¬ (∃ u g c d r s : ℕ, Squarefree (c*d) ∧
      (∃ t : ℤ, a = ↑(c*d)*t^2 ∨ (-2 : ℤ) = ↑(c*d)*t^2) ∧
      n = u^2 + g^2*(c^2*r^4+d^2*s^4))) →
    ∃ k u v h : ℕ, 2 ≤ k ∧ 4*k < n ∧ k%3 ≠ 1 ∧
      (∀ p ∈ (n-4*k).primeFactors, p%4 = 3 → Even (padicValNat p (n-4*k))) ∧
      u^2+v^2 = n+4*k ∧ 2*(h : ℤ)^2 < a*k ∧
      a+2 ∣ 2*((h : ℤ)^2+k) ∧
      let r := 2*((h : ℤ)^2+k)/(a+2)
      IsSquare ((u : ℤ)^2 - 8*r) ∧ IsSquare ((v : ℤ)^2 - 8*((k : ℤ)-r))

/-- The nine positive pairs, with the larger coefficient first. The
quadratic-residue test can be run before enumerating the half-roots. -/
def H2 : Prop :=
  ∀ n : ℕ, 4096 ≤ n → n%4=1 → Squarefree n →
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p%4=3 ∧ q%4=3 ∧ p*q∣n) →
    (∃ p ∈ n.primeFactors, ¬ ∃ r : ℤ, (p:ℤ)∣r^2+2) →
    ∀ a b : ℤ, (a,b) ∈ ({(2,1),(10,1),(32,1),(16,2),(36,2),(4,3),(18,4),(9,8),(10,9)} : Finset (ℤ × ℤ)) →
    (¬ (∃ u g c d r s : ℕ, Squarefree (c*d) ∧
      (∃ t : ℤ, a = ↑(c*d)*t^2 ∨ b = ↑(c*d)*t^2) ∧
      n = u^2 + g^2*(c^2*r^4+d^2*s^4))) →
    ∃ k u v h : ℕ, 2 ≤ k ∧ 4*k < n ∧
      IsSquare (((2*b*k : ℤ)) : ZMod (a-b).natAbs) ∧
      (∀ p ∈ (n-4*k).primeFactors, p%4 = 3 → Even (padicValNat p (n-4*k))) ∧
      u^2+v^2 = n+4*k ∧ b*k < 2*(h : ℤ)^2 ∧ 2*(h : ℤ)^2 < a*k ∧
      a-b ∣ 2*(h : ℤ)^2-b*k ∧
      let r := (2*(h : ℤ)^2-b*k)/(a-b)
      IsSquare ((u : ℤ)^2 - 8*r) ∧ IsSquare ((v : ℤ)^2 - 8*((k : ℤ)-r))

lemma negative_test (n : ℕ) (a : ℤ) (ha : a ∈ ({1,4,16} : Finset ℤ)) :
    (∃ k u v h : ℕ, 2 ≤ k ∧ 4*k < n ∧
      (∀ p ∈ (n-4*k).primeFactors, p%4 = 3 → Even (padicValNat p (n-4*k))) ∧
      u^2+v^2 = n+4*k ∧ (-2)*k < 2*(h : ℤ)^2 ∧ 2*(h : ℤ)^2 < a*k ∧
      a-(-2) ∣ 2*(h : ℤ)^2-(-2)*k ∧
      let r := (2*(h : ℤ)^2-(-2)*k)/(a-(-2))
      IsSquare ((u : ℤ)^2 - 8*r) ∧ IsSquare ((v : ℤ)^2 - 8*((k : ℤ)-r))) ↔
    ∃ k u v h : ℕ, 2 ≤ k ∧ 4*k < n ∧ k%3 ≠ 1 ∧
      (∀ p ∈ (n-4*k).primeFactors, p%4 = 3 → Even (padicValNat p (n-4*k))) ∧
      u^2+v^2 = n+4*k ∧ 2*(h : ℤ)^2 < a*k ∧
      a+2 ∣ 2*((h : ℤ)^2+k) ∧
      let r := 2*((h : ℤ)^2+k)/(a+2)
      IsSquare ((u : ℤ)^2 - 8*r) ∧ IsSquare ((v : ℤ)^2 - 8*((k : ℤ)-r)) := by
  have eq (k h : ℕ) : 2*(h : ℤ)^2 - (-2)*k = 2*((h : ℤ)^2+k) := by ring
  simp only [eq,sub_neg_eq_add]
  constructor
  · rintro ⟨k,u,v,h,hk,hl,hp,he,_,hu,hd,ht⟩
    have h3 := dvd_trans (neg_info a ha).2.2.2 hd
    have hh : (h : ℤ)^2%3 = 0 ∨ (h : ℤ)^2%3 = 1 := by
      simp only [sq]
      rw [Int.mul_emod (h : ℤ) h]
      have := Int.emod_nonneg (h : ℤ) (by decide : (3 : ℤ) ≠ 0)
      have := Int.emod_lt_of_pos (h : ℤ) (by decide : (0 : ℤ) < 3)
      interval_cases e : (h : ℤ)%3 <;> norm_num
    exact ⟨k,u,v,h,hk,hl,by omega,hp,he,hu,hd,ht⟩
  rintro ⟨k,u,v,h,hk,hl,_,hp,he,hu,hd,ht⟩
  exact ⟨k,u,v,h,hk,hl,hp,he,by nlinarith [sq_nonneg (h : ℤ)],hu,hd,ht⟩

lemma positive_test (n : ℕ) (a b : ℤ) :
    (∃ k u v h : ℕ, 2 ≤ k ∧ 4*k < n ∧
      (∀ p ∈ (n-4*k).primeFactors, p%4 = 3 → Even (padicValNat p (n-4*k))) ∧
      u^2+v^2 = n+4*k ∧ b*k < 2*(h : ℤ)^2 ∧ 2*(h : ℤ)^2 < a*k ∧
      a-b ∣ 2*(h : ℤ)^2-b*k ∧
      let r := (2*(h : ℤ)^2-b*k)/(a-b)
      IsSquare ((u : ℤ)^2 - 8*r) ∧ IsSquare ((v : ℤ)^2 - 8*((k : ℤ)-r))) ↔
    ∃ k u v h : ℕ, 2 ≤ k ∧ 4*k < n ∧
      IsSquare (((2*b*k : ℤ)) : ZMod (a-b).natAbs) ∧
      (∀ p ∈ (n-4*k).primeFactors, p%4 = 3 → Even (padicValNat p (n-4*k))) ∧
      u^2+v^2 = n+4*k ∧ b*k < 2*(h : ℤ)^2 ∧ 2*(h : ℤ)^2 < a*k ∧
      a-b ∣ 2*(h : ℤ)^2-b*k ∧
      let r := (2*(h : ℤ)^2-b*k)/(a-b)
      IsSquare ((u : ℤ)^2 - 8*r) ∧ IsSquare ((v : ℤ)^2 - 8*((k : ℤ)-r)) := by
  constructor
  · rintro ⟨k,u,v,h,hk,hl,hp,he,h₁,h₂,hd,ht⟩
    refine ⟨k,u,v,h,hk,hl,?_,hp,he,h₁,h₂,hd,ht⟩
    have hz : ((2*(h : ℤ)^2-b*k : ℤ) : ZMod (a-b).natAbs) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd,Int.natCast_natAbs,abs_dvd]
      exact hd
    refine ⟨2*(h : ZMod (a-b).natAbs),?_⟩
    push_cast at hz ⊢
    linear_combination -2*hz
  rintro ⟨k,u,v,h,hk,hl,_,hp,he,h₁,h₂,hd,ht⟩
  exact ⟨k,u,v,h,hk,hl,hp,he,h₁,h₂,hd,ht⟩


lemma normalized (h₁ : H1) (h₂ : H2) (n : ℕ) (hm : n%4=1) (hs : Squarefree n)
    (hpq : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p%4=3 ∧ q%4=3 ∧ p*q∣n)
    (obs : ∃ p ∈ n.primeFactors, ¬ ∃ r : ℤ, (p:ℤ)∣r^2+2)
    (a b : ℤ) (hp : ((a ∈ ({1,4,16} : Finset ℤ) ∧ b = -2) ∨ (a,b) ∈ ({(2,1),(10,1),(32,1),(16,2),(36,2),(4,3),(18,4),(9,8),(10,9)} : Finset (ℤ × ℤ)))) (ha : ∃ t : ℤ, a=t^2 ∨ b=t^2) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (a*x*y+b*z*w) := by
  by_cases hl : n < 4096
  · exact initial n a b hm hl hp ha
  by_cases h : ∃ u g c d r s : ℕ, Squarefree (c*d) ∧
      (∃ t : ℤ, a = ↑(c*d)*t^2 ∨ b = ↑(c*d)*t^2) ∧
      n = u^2 + g^2*(c^2*r^4+d^2*s^4)
  · exact quartic n a b h
  rcases hp with ⟨hap,rfl⟩|hab
  · have := (neg_info a hap).1
    exact backward n a (-2) (by omega)
      ((negative_test n a hap).mpr (h₁ n (by omega) hm hs hpq obs a hap h))
  exact backward n a b (positive_info a b hab).2.1
    ((positive_test n a b).mpr (h₂ n (by omega) hm hs hpq obs a b hab h))

theorem main : H1 → H2 → OMA.R_oeis_a338272_R1_H2_R1.H1 := by
  intro h₁ h₂ n _ hm hs hpq a b hab ha obs
  have hp := classify a b hab ha
  rcases le_total a b with e|e
  · rw [max_eq_right e,min_eq_left e] at hp
    obtain ⟨t,ht⟩ := ha
    exact swap (normalized h₁ h₂ n hm hs hpq obs b a hp ⟨t,ht.symm⟩)
  rw [max_eq_left e,min_eq_right e] at hp
  exact normalized h₁ h₂ n hm hs hpq obs a b hp ha

/-- Both arithmetic questions follow in turn from the assigned branch. -/
theorem converse (h : OMA.R_oeis_a338272_R1_H2_R1.H1) : H1 ∧ H2 := by
  constructor
  · intro n hn hm hs hpq obs a ha free
    obtain ⟨hl,hp,⟨t,ht⟩,_⟩ := neg_info a ha
    have sq : ∃ t : ℤ, a=t^2 ∨ (-2 : ℤ)=t^2 := ⟨t,Or.inl (ht.trans (sq _).symm)⟩
    exact (negative_test n a ha).mp
      (forward n a (-2) hm (by omega) sq free (h n (by omega) hm hs hpq a (-2) hp sq obs))
  intro n hn hm hs hpq obs a b hp free
  obtain ⟨_,hab,mem,ha⟩ := positive_info a b hp
  apply (positive_test n a b).mp
  apply forward n a b hm hab ha free
  rcases mem with h'|h'
  · exact h n (by omega) hm hs hpq a b h' ha obs
  obtain ⟨t,ht⟩ := ha
  exact swap (h n (by omega) hm hs hpq b a h' ⟨t,ht.symm⟩ obs)

end OMA.R_oeis_a338272_R1_H2_R1_H1_R1
