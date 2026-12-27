import OMAReductions.R_mo_191889_R2_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Gaussian charts and bit masks from the contributors to mo-191889.R1.H3.R1.

namespace OMA.P_mo_191889_R2_H2_R1_H3

open OMA.R_mo_191889_R2_H2_R1 (not_four powerful_descent)

private theorem all_of_two_ranges (n k : ℕ) (f : ℕ → Bool)
    (left : (List.range k).all f = true)
    (right : (List.range (n-k)).all (fun j => f (k+j)) = true) :
    (List.range n).all f = true := by
  apply List.all_eq_true.mpr
  intro j hj
  have hjn := List.mem_range.mp hj
  by_cases h : j < k
  · exact List.all_eq_true.mp left _ (List.mem_range.mpr h)
  have hsub : j - k < n - k := by omega
  have got := List.all_eq_true.mp right _ (List.mem_range.mpr hsub)
  simpa only [show k + (j-k) = j by omega] using got

private theorem prime_residue {x y p : ℕ} (hc : x.Coprime y) (hp : p.Prime)
    (hne : p ≠ 2) (hd : p ∣ x^4+y^4) : p%8 = 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hz := (ZMod.natCast_eq_zero_iff (x^4+y^4) p).mpr hd
  push_cast at hz
  have hy : (y : ZMod p) ≠ 0 := by
    intro hy
    have hx : (x : ZMod p) = 0 := by simpa [hy] using hz
    have gd := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff x p).mp hx)
      ((ZMod.natCast_eq_zero_iff y p).mp hy)
    rw [show x.gcd y = 1 from hc] at gd
    exact hp.not_dvd_one gd
  let u := (x : ZMod p) / y
  have hu4 : u^4 = -1 := by
    change ((x : ZMod p) / y)^4 = -1
    rw [div_pow,div_eq_iff (pow_ne_zero _ hy)]
    linear_combination hz
  have hu8 : u^8 = 1 := by rw [show 8 = 4*2 by decide,pow_mul,hu4]; norm_num
  have hnot : u^4 ≠ 1 := by
    rw [hu4]
    intro he
    have htwo : (2 : ZMod p) = 0 := by linear_combination -he
    have hle := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 p).mp htwo)
    have := hp.two_le
    omega
  have hd8 := orderOf_dvd_of_pow_eq_one hu8
  have hd4 : ¬ orderOf u ∣ 4 := fun h => hnot (orderOf_dvd_iff_pow_eq_one.mp h)
  have order : orderOf u = 8 := by
    have le := Nat.le_of_dvd (by decide : 0 < 8) hd8
    generalize hh : orderOf u = m at *
    interval_cases m <;> norm_num at *
  have une : u ≠ 0 := by intro h; simp [h] at hu8
  have div := ZMod.orderOf_dvd_card_sub_one une
  rw [order] at div
  obtain ⟨j,hj⟩ := div
  have := hp.two_le
  omega

/-- There is just one Gaussian cubic chart for cofactor 17 if the two square
coordinates may be interchanged. Its signed parameters have norm b. -/
theorem gaussian_seventeen {b x y : ℕ} (hb : Odd b) (hc : x.Coprime y)
    (he : x^4+y^4=b^3*17^2) :
    ∃ m n X Y : ℤ, m^2+n^2=(b:ℤ) ∧
      ((X=(x:ℤ) ∧ Y=(y:ℤ)) ∨ (X=(y:ℤ) ∧ Y=(x:ℤ))) ∧
      X^2= -15*(m^3-3*m*n^2)-8*(3*m^2*n-n^3) ∧
      Y^2= 8*(m^3-3*m*n^2)-15*(3*m^2*n-n^3) := by
  obtain ⟨⟨m,n⟩,⟨e,f⟩,fac,bn,wn⟩ := powerful_descent hb (by decide : 0<17) hc he
  have ex := congrArg Zsqrtd.re fac
  have ey := congrArg Zsqrtd.im fac
  simp [pow_succ] at ex ey
  have norm : m^2+n^2=(b:ℤ) := by simpa [Zsqrtd.norm,pow_two] using bn
  have qr : e^2+f^2=17 := by simpa [Zsqrtd.norm,pow_two] using wn
  have lim {c d : ℤ} (eq : c^2+d^2=17) : -4≤c ∧ c≤4 := by
    constructor
    · by_contra! h
      nlinarith [sq_nonneg d,mul_nonneg (show 0≤ -c-5 by omega) (show 0≤ -c+5 by omega)]
    · by_contra! h
      nlinarith [sq_nonneg d,mul_nonneg (show 0≤c-5 by omega) (show 0≤c+5 by omega)]
  have ec := lim qr
  have fc := lim (by rw [add_comm]; exact qr : f^2+e^2=17)
  have cases : (e=-4 ∧ f=-1) ∨ (e=-4 ∧ f=1) ∨ (e=-1 ∧ f=-4) ∨ (e=-1 ∧ f=4) ∨ (e=1 ∧ f=-4) ∨ (e=1 ∧ f=4) ∨ (e=4 ∧ f=-1) ∨ (e=4 ∧ f=1) := by
    obtain ⟨_,_⟩ := ec
    obtain ⟨_,_⟩ := fc
    interval_cases e <;> interval_cases f <;> norm_num at *
  rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · refine ⟨n,m,y,x,by linear_combination norm,Or.inr ⟨rfl,rfl⟩,?_,?_⟩
    · linear_combination ey
    · linear_combination ex
  · refine ⟨(-m),(-n),x,y,by linear_combination norm,Or.inl ⟨rfl,rfl⟩,?_,?_⟩
    · linear_combination ex
    · linear_combination ey
  · refine ⟨m,n,x,y,by linear_combination norm,Or.inl ⟨rfl,rfl⟩,?_,?_⟩
    · linear_combination ex
    · linear_combination ey
  · refine ⟨(-n),(-m),y,x,by linear_combination norm,Or.inr ⟨rfl,rfl⟩,?_,?_⟩
    · linear_combination ey
    · linear_combination ex
  · refine ⟨(-n),(-m),y,x,by linear_combination norm,Or.inr ⟨rfl,rfl⟩,?_,?_⟩
    · linear_combination ey
    · linear_combination ex
  · refine ⟨m,n,x,y,by linear_combination norm,Or.inl ⟨rfl,rfl⟩,?_,?_⟩
    · linear_combination ex
    · linear_combination ey
  · refine ⟨(-m),(-n),x,y,by linear_combination norm,Or.inl ⟨rfl,rfl⟩,?_,?_⟩
    · linear_combination ex
    · linear_combination ey
  · refine ⟨n,m,y,x,by linear_combination norm,Or.inr ⟨rfl,rfl⟩,?_,?_⟩
    · linear_combination ey
    · linear_combination ex

set_option maxRecDepth 20000 in
/-- A primitive point on the cubic chart lies in eight signed lattice classes
modulo 48, and its norm lies in six classes modulo 3120. -/
private theorem chart_residues {b : ℕ} {m n X Y : ℤ} (odd : b%2=1)
    (d3 : b%3≠0) (d5 : b%5≠0) (d13 : b%13≠0) (bn : m^2+n^2=(b:ℤ))
    (ex : X^2= -15*(m^3-3*m*n^2)-8*(3*m^2*n-n^3))
    (ey : Y^2=8*(m^3-3*m*n^2)-15*(3*m^2*n-n^3)) :
    b%3120 ∈ [17,257,1169,1889,2129,2417] ∧
      (m%48,n%48) ∈ [(8,23),(8,47),(17,8),(17,20),(41,8),(41,20),(44,23),(44,47)] := by
  let chart (p : ℕ) (a c : ZMod p) : Prop :=
    (∃ X : ZMod p, X^2=-15*(a^3-3*a*c^2)-8*(3*a^2*c-c^3)) ∧
    (∃ Y : ZMod p, Y^2=8*(a^3-3*a*c^2)-15*(3*a^2*c-c^3))
  have point (p : ℕ) : chart p m n := by
    refine ⟨⟨(X : ZMod p),?_⟩,⟨(Y : ZMod p),?_⟩⟩
    · simpa using congrArg (fun z : ℤ => (z : ZMod p)) ex
    · simpa using congrArg (fun z : ℤ => (z : ZMod p)) ey
  have hn (p : ℕ) : (m : ZMod p)^2+(n : ZMod p)^2=(b : ZMod p) := by
    simpa using congrArg (fun z : ℤ => (z : ZMod p)) bn
  have t16 : ∀ a c : ZMod 16, chart 16 a c → (a^2+c^2).val%2=1 →
      (a^2+c^2).val=1 ∧ ((a.val:ℤ),(c.val:ℤ)) ∈ [(1,4),(1,8),(8,7),(8,15),(9,4),(9,8),(12,7),(12,15)] := by
    unfold chart
    decide +kernel
  have s16 := t16 _ _ (point 16)
  simp only [hn,ZMod.val_natCast,ZMod.val_intCast] at s16
  obtain ⟨b16,m16⟩ := s16 (by omega)
  have t9 : ∀ a c : ZMod 9, chart 9 a c → (a^2+c^2).val%3≠0 →
      (a^2+c^2).val%3=2 ∧ (a.val:ℤ)%3=2 ∧ (c.val:ℤ)%3=2 := by
    unfold chart
    decide +kernel
  have s9 := t9 _ _ (point 9)
  simp only [hn,ZMod.val_natCast,ZMod.val_intCast] at s9
  obtain ⟨b3,m3,n3⟩ := s9 (by omega)
  have t5 : ∀ a c : ZMod 5, chart 5 a c → (a^2+c^2).val≠0 →
      (a^2+c^2).val ∈ [2,4] := by
    unfold chart
    decide +kernel
  have s5 := t5 _ _ (point 5)
  simp only [hn,ZMod.val_natCast] at s5
  have b5 := s5 d5
  have t13 : ∀ a c : ZMod 13, chart 13 a c → (a^2+c^2).val≠0 →
      (a^2+c^2).val ∈ [4,10,12] := by
    unfold chart
    decide +kernel
  have s13 := t13 _ _ (point 13)
  simp only [hn,ZMod.val_natCast] at s13
  have b13 := s13 d13
  constructor
  · have all : ∀ i : Fin 3120, i.val%16=1 → i.val%3=2 →
        i.val%5 ∈ [2,4] → i.val%13 ∈ [4,10,12] → i.val ∈ [17,257,1169,1889,2129,2417] := by decide +kernel
    apply all ⟨b%3120,Nat.mod_lt _ (by decide)⟩ <;>
      simp only [Nat.mod_mod_of_dvd _ (by decide : 16∣3120),
        Nat.mod_mod_of_dvd _ (by decide : 3∣3120),Nat.mod_mod_of_dvd _ (by decide : 5∣3120),
        Nat.mod_mod_of_dvd _ (by decide : 13∣3120)]
    · exact b16
    · omega
    · exact b5
    · exact b13
  · have tab : ∀ a c : Fin 48, a.val%3=2 → c.val%3=2 →
        (((a.val:ℤ)%16),((c.val:ℤ)%16)) ∈ [(1,4),(1,8),(8,7),(8,15),(9,4),(9,8),(12,7),(12,15)] →
        ((a.val:ℤ),(c.val:ℤ)) ∈ [(8,23),(8,47),(17,8),(17,20),(41,8),(41,20),(44,23),(44,47)] := by decide +kernel
    have lift (t : ℤ) : ((t%48).toNat:ℤ)=t%48 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
    have take (t : ℤ) : (t%48).toNat < 48 := by have := lift t; omega
    have h := tab ⟨_,take m⟩ ⟨_,take n⟩
    simp only [lift] at h
    apply h
    · have := lift m; omega
    · have := lift n; omega
    · simpa only [Nat.cast_ofNat,Int.emod_emod_of_dvd _ (by decide : (16:ℤ)∣48)] using m16

/-- There is just one Gaussian cubic chart for cofactor 41 if the two square
coordinates may be interchanged. Its signed parameters have norm b. -/
theorem gaussian_fortyone {b x y : ℕ} (hb : Odd b) (hc : x.Coprime y)
    (he : x^4+y^4=b^3*41^2) :
    ∃ m n X Y : ℤ, m^2+n^2=(b:ℤ) ∧
      ((X=(x:ℤ) ∧ Y=(y:ℤ)) ∨ (X=(y:ℤ) ∧ Y=(x:ℤ))) ∧
      X^2= 9*(m^3-3*m*n^2)-40*(3*m^2*n-n^3) ∧
      Y^2= 40*(m^3-3*m*n^2)-(-9)*(3*m^2*n-n^3) := by
  obtain ⟨⟨m,n⟩,⟨e,f⟩,fac,bn,wn⟩ := powerful_descent hb (by decide : 0<41) hc he
  have ex := congrArg Zsqrtd.re fac
  have ey := congrArg Zsqrtd.im fac
  simp [pow_succ] at ex ey
  have norm : m^2+n^2=(b:ℤ) := by simpa [Zsqrtd.norm,pow_two] using bn
  have qr : e^2+f^2=41 := by simpa [Zsqrtd.norm,pow_two] using wn
  have lim {c d : ℤ} (eq : c^2+d^2=41) : -6≤c ∧ c≤6 := by
    constructor
    · by_contra! h
      nlinarith [sq_nonneg d,mul_nonneg (show 0≤ -c-7 by omega) (show 0≤ -c+7 by omega)]
    · by_contra! h
      nlinarith [sq_nonneg d,mul_nonneg (show 0≤c-7 by omega) (show 0≤c+7 by omega)]
  have ec := lim qr
  have fc := lim (by rw [add_comm]; exact qr : f^2+e^2=41)
  have cases : (e=-5 ∧ f=-4) ∨ (e=-5 ∧ f=4) ∨ (e=-4 ∧ f=-5) ∨ (e=-4 ∧ f=5) ∨ (e=4 ∧ f=-5) ∨ (e=4 ∧ f=5) ∨ (e=5 ∧ f=-4) ∨ (e=5 ∧ f=4) := by
    have table : ∀ i j : Fin 13, ((i.val:ℤ)-6)^2+((j.val:ℤ)-6)^2=41 →
        ((i.val:ℤ)-6,(j.val:ℤ)-6) ∈ [(-5,-4),(-5,4),(-4,-5),(-4,5),(4,-5),(4,5),(5,-4),(5,4)] := by
      decide +kernel
    let I : Fin 13 := ⟨(e+6).toNat,by omega⟩
    let J : Fin 13 := ⟨(f+6).toNat,by omega⟩
    have ie : (I.val:ℤ)-6=e := by dsimp [I];omega
    have jf : (J.val:ℤ)-6=f := by dsimp [J];omega
    have h := table I J (by simpa only [ie,jf] using qr)
    simpa only [ie,jf,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] using h
  rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · refine ⟨m,n,x,y,by linear_combination norm,Or.inl ⟨rfl,rfl⟩,?_,?_⟩
    · linear_combination ex
    · linear_combination ey
  · refine ⟨(-n),(-m),y,x,by linear_combination norm,Or.inr ⟨rfl,rfl⟩,?_,?_⟩
    · linear_combination ey
    · linear_combination ex
  · refine ⟨n,m,y,x,by linear_combination norm,Or.inr ⟨rfl,rfl⟩,?_,?_⟩
    · linear_combination ey
    · linear_combination ex
  · refine ⟨(-m),(-n),x,y,by linear_combination norm,Or.inl ⟨rfl,rfl⟩,?_,?_⟩
    · linear_combination ex
    · linear_combination ey
  · refine ⟨(-m),(-n),x,y,by linear_combination norm,Or.inl ⟨rfl,rfl⟩,?_,?_⟩
    · linear_combination ex
    · linear_combination ey
  · refine ⟨n,m,y,x,by linear_combination norm,Or.inr ⟨rfl,rfl⟩,?_,?_⟩
    · linear_combination ey
    · linear_combination ex
  · refine ⟨(-n),(-m),y,x,by linear_combination norm,Or.inr ⟨rfl,rfl⟩,?_,?_⟩
    · linear_combination ey
    · linear_combination ex
  · refine ⟨m,n,x,y,by linear_combination norm,Or.inl ⟨rfl,rfl⟩,?_,?_⟩
    · linear_combination ex
    · linear_combination ey

set_option maxRecDepth 20000 in
/-- The cofactor-41 chart meets only these 24 residue pairs modulo 48. -/
private theorem fortyone_classes {b : ℕ} {m n X Y : ℤ} (odd : b%2=1) (d3 : b%3≠0)
    (bn : m^2+n^2=(b:ℤ))
    (ex : X^2=9*(m^3-3*m*n^2)-40*(3*m^2*n-n^3))
    (ey : Y^2=40*(m^3-3*m*n^2)-(-9)*(3*m^2*n-n^3)) :
    (m%48,n%48) ∈ [(1,4),(1,24),(1,36),(1,40),(9,4),(9,40),(12,7),(12,31),(24,7),(24,31),(25,4),(25,24),(25,36),(25,40),(28,7),(28,15),(28,31),(28,39),(33,4),(33,40),(40,7),(40,15),(40,31),(40,39)] := by
  let chart (p : ℕ) (a c : ZMod p) : Prop :=
    (∃ X : ZMod p, X^2=9*(a^3-3*a*c^2)-40*(3*a^2*c-c^3)) ∧
    (∃ Y : ZMod p, Y^2=40*(a^3-3*a*c^2)-(-9)*(3*a^2*c-c^3))
  have point (p : ℕ) : chart p m n := by
    refine ⟨⟨(X : ZMod p),?_⟩,⟨(Y : ZMod p),?_⟩⟩
    · simpa using congrArg (fun z : ℤ => (z : ZMod p)) ex
    · simpa using congrArg (fun z : ℤ => (z : ZMod p)) ey
  have hn (p : ℕ) : (m : ZMod p)^2+(n : ZMod p)^2=(b : ZMod p) := by
    simpa using congrArg (fun z : ℤ => (z : ZMod p)) bn
  have t16 : ∀ a c : ZMod 16, chart 16 a c → (a^2+c^2).val%2=1 →
      ((a.val:ℤ),(c.val:ℤ)) ∈ [(1,4),(1,8),(8,7),(8,15),(9,4),(9,8),(12,7),(12,15)] := by unfold chart; decide +kernel
  have s16 := t16 _ _ (point 16)
  simp only [hn,ZMod.val_natCast,ZMod.val_intCast] at s16
  have m16 := s16 (by omega)
  have t9 : ∀ a c : ZMod 9, chart 9 a c → (a^2+c^2).val%3≠0 →
      ((a.val:ℤ)%3,(c.val:ℤ)%3) ∈ [(0,1),(1,0),(1,1)] := by unfold chart; decide +kernel
  have s9 := t9 _ _ (point 9)
  simp only [hn,ZMod.val_natCast,ZMod.val_intCast] at s9
  have m3 := s9 (by omega)
  have tab : ∀ a c : Fin 48, ((a.val:ℤ)%16,(c.val:ℤ)%16) ∈ [(1,4),(1,8),(8,7),(8,15),(9,4),(9,8),(12,7),(12,15)] →
      ((a.val:ℤ)%3,(c.val:ℤ)%3) ∈ [(0,1),(1,0),(1,1)] → ((a.val:ℤ),(c.val:ℤ)) ∈ [(1,4),(1,24),(1,36),(1,40),(9,4),(9,40),(12,7),(12,31),(24,7),(24,31),(25,4),(25,24),(25,36),(25,40),(28,7),(28,15),(28,31),(28,39),(33,4),(33,40),(40,7),(40,15),(40,31),(40,39)] := by decide +kernel
  have lift (t : ℤ) : ((t%48).toNat:ℤ)=t%48 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have take (t : ℤ) : (t%48).toNat < 48 := by have := lift t; omega
  have h := tab ⟨_,take m⟩ ⟨_,take n⟩
  simp only [lift] at h
  apply h
  · simpa only [Nat.cast_ofNat,Int.emod_emod_of_dvd _ (by decide : (16:ℤ)∣48)] using m16
  · simpa only [Nat.cast_ofNat,Int.emod_emod_of_dvd _ (by decide : (3:ℤ)∣48),
      Int.emod_emod_of_dvd _ (by decide : (3:ℤ)∣9)] using m3

/-- Doubling a bit pattern preserves every residue from the first period. -/
private theorem extend_bits (p : ℕ) (seed : ℕ) (k i : ℕ) (hi : i<p*2^k)
    (hit : seed.testBit (i%p)=true) :
    (Nat.rec (motive:=fun _ => ℕ) seed (fun k w => w ||| (w <<< (p*2^k))) k).testBit i=true := by
  induction k generalizing i with
  | zero => simpa [Nat.mod_eq_of_lt (by simpa using hi : i<p)] using hit
  | succ k ih =>
    simp only [Nat.testBit_or,Bool.or_eq_true]
    by_cases h : i<p*2^k
    · exact Or.inl (ih i h hit)
    · right
      rw [Nat.testBit_shiftLeft,Bool.and_eq_true]
      refine ⟨by simp;omega,ih _ ?_ ?_⟩
      · have eq : p*2^(k+1)=p*2^k+p*2^k := by ring
        omega
      · have eq : (i-p*2^k)%p=i%p := by
          calc (i-p*2^k)%p = (i-p*2^k+p*2^k)%p := (Nat.add_mul_mod_self_left _ _ _).symm
               _ = i%p := by rw [Nat.sub_add_cancel (by omega)]
        rwa [eq]

/-- Pack one full row period. The bit index is width times row plus column. -/
private theorem period_bit (w : ℕ) (f : ℕ → ℕ) (n i j : ℕ) (hi : i<n) (hj : j<w)
    (h : (f i).testBit j=true) :
    (Nat.rec (motive:=fun _ => ℕ) 0 (fun r v => v ||| (((f r) &&& ((1<<<w)-1)) <<< (w*r))) n).testBit
      (w*i+j)=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [Nat.testBit_or,Bool.or_eq_true]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
    · exact Or.inl (ih lt)
    · right
      have clip : ((1<<<w)-1).testBit j=true := by
        simpa only [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one] using decide_eq_true hj
      rw [Nat.testBit_shiftLeft,Bool.and_eq_true]
      exact ⟨decide_eq_true (by omega),by rw [show w*i+j-w*i=j by omega,Nat.testBit_and,h,clip];rfl⟩

private theorem sheet_bit (w p k : ℕ) (f : ℕ → ℕ) (i j : ℕ) (hi : i<p*2^k) (hj : j<w)
    (h : (f (i%p)).testBit j=true) :
    let base := Nat.rec (motive:=fun _ => ℕ) 0 (fun r v => v ||| (((f r) &&& ((1<<<w)-1)) <<< (w*r))) p
    (Nat.rec (motive:=fun _ => ℕ) base (fun h v => v ||| (v <<< ((w*p)*2^h))) k).testBit (w*i+j)=true := by
  intro base
  have hp : 0<p := by by_contra! e; simp [show p=0 by omega] at hi
  have bound (t N : ℕ) (lt : t<N) : w*t+j<w*N := calc
    w*t+j < w*t+w := Nat.add_lt_add_left hj _
    _ = w*(t+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ lt
  have eq : (w*i+j)%(w*p)=w*(i%p)+j := by
    have de : w*i+j = (w*(i%p)+j)+(w*p)*(i/p) := by
      calc w*i+j = w*(i%p+p*(i/p))+j := by rw [Nat.mod_add_div]
           _ = _ := by ring
    rw [de,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (bound _ _ (Nat.mod_lt _ hp))]
  apply extend_bits
  · simpa only [Nat.mul_assoc] using bound _ _ hi
  · rw [eq]; exact period_bit w f p _ j (Nat.mod_lt _ hp) hj h

/-- A row containing every column except possibly one needs a single
residue check. For any other row, check every column omitted by its mask. -/
private theorem sparse_row_covers (p row j : ℕ) (pass : ℕ → Bool) (hj : j<p) (hit : pass j=true) :
    let clip := (1<<<p)-1
    let missing := (clip-row).log2
    let entry (c : ℕ) := row.testBit c || !(pass c)
    (if (row ||| (1<<<missing)) == clip then entry missing else (List.range p).all entry) = true →
      row.testBit j=true := by
  intro clip missing entry ok
  by_cases eq : (row ||| (1<<<missing))=clip
  · rw [if_pos (beq_iff_eq.mpr eq)] at ok
    by_cases same : j=missing
    · subst j
      simpa only [entry,hit,Bool.not_true,Bool.or_false] using ok
    · have full : clip.testBit j=true := by
        simpa only [clip,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one] using decide_eq_true hj
      have other : ((1:ℕ)<<<missing).testBit j=false := by
        simp [Nat.shiftLeft_eq,Ne.symm same]
      simpa only [←eq,Nat.testBit_or,other,Bool.or_false] using full
  · rw [if_neg (fun e => eq (beq_iff_eq.mp e))] at ok
    have t := List.all_eq_true.mp ok j (List.mem_range.mpr hj)
    simpa only [entry,hit,Bool.not_true,Bool.or_false] using t

/-- Check the two cubics modulo each prime. The rectangular certificate intersects
periodic masks in bounded strips and requires each intersection to be zero. -/
private theorem grid_sieve (realNeg cross : ℤ) (width origin height : ℕ) (classes : List (ℤ × ℤ))
    (gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) :
    let F (m n : ℤ) := (-realNeg)*(m^3-3*m*n^2)-cross*(3*m^2*n-n^3)
    let G (m n : ℤ) := cross*(m^3-3*m*n^2)-realNeg*(3*m^2*n-n^3)
    let res (a : ℤ) (p : ℕ) := (a%(p:ℤ)).toNat
    let seed (code p i : ℕ) := (code >>> (p*i)) &&& ((1 <<< p)-1)
    let valid (g : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
      let (p,inv,k,v,sq,code) := g
      decide (1<p ∧ width+p≤p*2^k ∧ height+p≤p*2^v ∧ (48*inv)%p=1) &&
      (List.range p).all (fun z => sq.testBit (z^2%p)) &&
      (List.range p).all (fun i =>
        let row := seed code p i
        let clip := (1<<<p)-1
        let missing := (clip-row).log2
        let entry (j : ℕ) :=
          let a := res (F i (48*(j:ℤ))) p
          let b := res (G i (48*(j:ℤ))) p
          row.testBit j || !(decide (a≠0 ∨ b≠0) && sq.testBit a && sq.testBit b)
        if (row ||| (1<<<missing)) == clip then entry missing else (List.range p).all entry)
    let sheets (c : ℤ × ℤ) := gates.map (fun g =>
      let (p,inv,k,v,_,code) := g
      let wave (i : ℕ) :=
        let s := seed code p (res (48*(i:ℤ)+c.1-origin) p)
        (Nat.rec (motive:=fun _ => ℕ) s (fun h t => t ||| (t <<< (p*2^h))) k) >>> res ((c.2-origin)*inv) p
      let base := Nat.rec (motive:=fun _ => ℕ) 0 (fun r t => t ||| ((wave r &&& ((1<<<width)-1)) <<< (width*r))) p
      (p,Nat.rec (motive:=fun _ => ℕ) base (fun h t => t ||| (t <<< ((width*p)*2^h))) v))
    let plane (c : ℤ × ℤ) (lo : ℕ) := (sheets c).foldl (fun bits g =>
      if bits == 0 then 0 else bits &&& (g.2 >>> (width*(lo%g.1)))) ((1 <<< (width*height))-1)
    0<height → gates.all valid=true →
    (∀ c ∈ classes, (List.range (width/height+1)).all (fun t => plane c (height*t) == 0)=true) →
    ∀ m n X Y : ℤ, X.natAbs.Coprime Y.natAbs →
    X^2=F m n → Y^2=G m n → ∀ c ∈ classes, ∀ i j : ℕ, i<width → j<width →
    m=48*(i:ℤ)+c.1-origin → n=48*(j:ℤ)+c.2-origin → False := by
  intro F G res seed valid sheets plane tall good empty m n X Y cop ex ey c cm i j hi hj me ne
  have reduced (a : ℤ) {p : ℕ} (hp : 0<p) : (res a p : ℤ)=a%(p:ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hp.ne'))
  have small (a : ℤ) {p : ℕ} (hp : 0<p) : res a p<p := by
    have := reduced a hp
    have := Int.emod_lt_of_pos a (by exact_mod_cast hp : (0:ℤ)<p)
    omega
  have congr (a : ℤ) {p : ℕ} (hp : 0<p) : (res a p : ℤ) ≡ a [ZMOD (p:ℤ)] := by
    rw [reduced a hp]; exact Int.mod_modEq _ _
  let lo := height*(i/height)
  let r := i%height
  have split : r+lo=i := Nat.mod_add_div _ _
  have rh : r<height := Nat.mod_lt _ tall
  have hit : ∀ g ∈ sheets c, (g.2 >>> (width*(lo%g.1))).testBit (width*r+j)=true := by
    intro g member
    obtain ⟨⟨p,inv,k,v,sq,code⟩,mem,rfl⟩ := List.mem_map.mp member
    have test := List.all_eq_true.mp good _ mem
    change (decide (1<p ∧ width+p≤p*2^k ∧ height+p≤p*2^v ∧ (48*inv)%p=1) && _ && _)=true at test
    simp only [Bool.and_eq_true,decide_eq_true_eq] at test
    obtain ⟨⟨⟨pp,cover,vcover,inverse⟩,quadratic⟩,table⟩ := test
    have hp : 0<p := by omega
    let off := res ((c.2-origin)*inv) p
    let col := (j+off)%p
    have shift : (48:ℤ)*(inv:ℤ) ≡ 1 [ZMOD (p:ℤ)] :=
      Int.natCast_modEq_iff.mpr (show 48*inv ≡ 1 [MOD p] from inverse.trans (Nat.mod_eq_of_lt pp).symm)
    have left : (res m p : ℤ) ≡ m [ZMOD (p:ℤ)] := congr _ hp
    have right : 48*(col:ℤ) ≡ n [ZMOD (p:ℤ)] := by
      have base : (col:ℤ) ≡ (j:ℤ)+(off:ℤ) [ZMOD (p:ℤ)] :=
        Int.natCast_modEq_iff.mpr (Nat.mod_modEq _ _)
      have s := (congr ((c.2-origin)*inv) hp).mul_left 48
      have t := shift.mul_left (c.2-origin)
      have o : (48:ℤ)*off ≡ c.2-origin [ZMOD (p:ℤ)] := by
        calc (48:ℤ)*off ≡ 48*((c.2-origin)*inv) [ZMOD (p:ℤ)] := s
             _ = (c.2-origin)*(48*inv) := by ring
             _ ≡ (c.2-origin)*1 [ZMOD (p:ℤ)] := t
             _ = c.2-origin := by ring
      calc (48:ℤ)*col ≡ 48*((j:ℤ)+off) [ZMOD (p:ℤ)] := base.mul_left 48
           _ = 48*(j:ℤ)+48*off := by ring
           _ ≡ 48*(j:ℤ)+(c.2-origin) [ZMOD (p:ℤ)] := o.add_left _
           _ = n := by rw [ne];ring
    have u := (left.pow 3).sub (((left.mul (right.pow 2)).mul_left 3))
    have vcong := (((left.pow 2).mul right).mul_left 3).sub (right.pow 3)
    have f : F (res m p) (48*(col:ℤ)) ≡ F m n [ZMOD (p:ℤ)] := by
      dsimp only [F]; convert (u.mul_left (-realNeg)).sub (vcong.mul_left cross) using 1 <;> ring
    have g' : G (res m p) (48*(col:ℤ)) ≡ G m n [ZMOD (p:ℤ)] := by
      dsimp only [G]; convert (u.mul_left cross).sub (vcong.mul_left realNeg) using 1 <;> ring
    have sqhit (Z : ℤ) {a : ℤ} (he : a ≡ Z^2 [ZMOD (p:ℤ)]) : sq.testBit (res a p)=true := by
      have h := List.all_eq_true.mp quadratic (res Z p) (List.mem_range.mpr (small Z hp))
      have eq : (res Z p)^2%p=res a p := by
        have w := ((congr Z hp).pow 2).trans he.symm
        dsimp only [Int.ModEq] at w
        apply Int.natCast_inj.mp
        simpa only [Int.natCast_mod,Nat.cast_pow,reduced a hp] using w
      simpa only [eq] using h
    rw [←ex] at f
    rw [←ey] at g'
    have nonzero : res (F (res m p) (48*(col:ℤ))) p≠0 ∨
        res (G (res m p) (48*(col:ℤ))) p≠0 := by
      by_contra! h
      have div {a Z : ℤ} (hz : res a p=0) (e : a ≡ Z^2 [ZMOD (p:ℤ)]) : p∣Z.natAbs^2 := by
        have z : a%(p:ℤ)=0 := by rw [←reduced a hp,hz];rfl
        have d : (p:ℤ) ∣ Z^2 := Int.dvd_of_emod_eq_zero (Eq.trans (show Z^2%(p:ℤ)=a%(p:ℤ) from e.symm) z)
        have dn := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr d)
        simpa only [Int.natAbs_pow] using dn
      exact (Nat.not_coprime_of_dvd_of_dvd pp (div h.1 f) (div h.2 g')) ((cop.pow_left 2).pow_right 2)
    let pass (j : ℕ) :=
      let a := res (F (res m p) (48*(j:ℤ))) p
      let b := res (G (res m p) (48*(j:ℤ))) p
      decide (a≠0 ∨ b≠0) && sq.testBit a && sq.testBit b
    have actual : pass col=true := by
      simp only [pass,nonzero,decide_true,sqhit X f,sqhit Y g',Bool.true_and]
    have cell := sparse_row_covers p (seed code p (res m p)) col pass (Nat.mod_lt _ hp) actual
      (List.all_eq_true.mp table _ (List.mem_range.mpr (small m hp)))
    let wave (t : ℕ) := (Nat.rec (motive:=fun _ => ℕ) (seed code p (res (48*(t:ℤ)+c.1-origin) p))
      (fun h w => w ||| (w <<< (p*2^h))) k) >>> off
    have index : (lo%p+r)%p=i%p := by rw [Nat.mod_add_mod, Nat.add_comm lo r,split]
    have hitrow : (wave ((lo%p+r)%p)).testBit j=true := by
      have cong : (48:ℤ)*(i%p:ℕ)+c.1-origin ≡ m [ZMOD (p:ℤ)] := by
        rw [me]
        exact (((Int.natCast_modEq_iff.mpr (Nat.mod_modEq i p)).mul_left 48).add_right c.1).sub_right _
      have same : res (48*(i%p:ℕ)+c.1-origin) p=res m p := congrArg Int.toNat cong
      dsimp only [wave]
      rw [index,same,Nat.testBit_shiftRight]
      apply extend_bits
      · have := small ((c.2-origin)*inv) hp
        dsimp only [off];omega
      · simpa only [col,Nat.add_comm] using cell
    have lim : lo%p+r < p*2^v := by have := Nat.mod_lt lo hp;omega
    have b := sheet_bit width p v wave (lo%p+r) j lim hj hitrow
    rw [Nat.testBit_shiftRight,show width*(lo%p)+(width*r+j)=width*(lo%p+r)+j by ring]
    exact b
  have all (gs : List (ℕ × ℕ)) (v : ℕ) (hv : v.testBit (width*r+j)=true)
      (h : ∀ g ∈ gs, (g.2 >>> (width*(lo%g.1))).testBit (width*r+j)=true) :
      (gs.foldl (fun bits g => if bits == 0 then 0 else bits &&& (g.2 >>> (width*(lo%g.1)))) v).testBit (width*r+j)=true := by
    induction gs generalizing v with
    | nil => exact hv
    | cons g gs ih =>
      have hv0 : (v == 0) = false := by
        cases h0 : (v == 0)
        · rfl
        · rw [beq_iff_eq.mp h0] at hv; simp at hv
      apply ih
      · dsimp only
        rw [if_neg (by rw [hv0]; decide)]
        simp only [Nat.testBit_and,hv,h _ List.mem_cons_self,Bool.true_and]
      · exact fun g hg => h g (List.mem_cons_of_mem _ hg)
  have pos : width*r+j<width*height := calc
    width*r+j < width*r+width := Nat.add_lt_add_left hj _
    _ = width*(r+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ rh
  have alive : (plane c lo).testBit (width*r+j)=true := all _ _
    (by simpa only [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one] using decide_eq_true pos) hit
  have cleared := List.all_eq_true.mp (empty c cm) (i/height)
    (List.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hi.le)))
  rw [beq_iff_eq.mp cleared] at alive
  simp at alive

set_option maxRecDepth 16000 in
private theorem zero_seventeen_grid :
    ∀ m n X Y : ℤ, X.natAbs.Coprime Y.natAbs →
    X^2= -15*(m^3-3*m*n^2)-8*(3*m^2*n-n^3) →
    Y^2= 8*(m^3-3*m*n^2)-15*(3*m^2*n-n^3) →
    ∀ c ∈ ([(8,23),(8,47),(17,8),(17,20),(41,8),(41,20),(44,23),(44,47)] : List (ℤ × ℤ)), ∀ i j : ℕ, i<19556 → j<19556 →
    m=48*(i:ℤ)+c.1-469344 → n=48*(j:ℤ)+c.2-469344 → False := by
  let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
    (5,2,12,6,0x13,0xc08592),
    (7,6,12,6,0x17,0x18a122450368),
    (11,3,11,5,0x23b,0x1254105433c39140800240063404000),
    (13,3,11,5,0x161b,0x1212000d028c300010008004002618a0500064249e4),
    (17,11,11,5,0x1a317,0x1a0b973a0c173a74162e74e82e5ce8105cf9d050b9d3a0b973a14173e74102e74e82e5ce8),
    (19,2,11,4,0x30af3,0x2581130241460440a1905220e804065408b0411809055804a018c030921108401e034900720930408888530af2),
    (23,12,10,4,0x5335f,0x166666b1e1e3707e0e5ab56900000ff003f02004199ce646d9b6100002810081557aa91cf38800c009000096b4b58020404b6db400240110002210008402100800000),
    (29,26,10,4,0x13d122f3,0x20201422e4142180451ad420048308000a2200440702000822830d04662404300a4020d9e84c00e70a21382016204004591c889c4d10410234000e42287380190bcd82012c06101213105861a20800207011002228000860900205ac5100c21413a614020213d122f2),
    (31,11,10,4,0x121d47b7,0x1268911818494e042380220196a104913b206400607400085802978c11c6481d38100310f4d0400c00120d81400152000a6484231caa00860400b5a09215161404005d1054280866301c9805d1048048810c0d20028a4030881400198829508291a0a08204c12821018262701419024044840142280000000),
    (37,27,10,3,0x165e211e9b,0xe4233131c406004e00c27e05690a35c423e801520812019600000c8c0faa51c088c1001113f080c0cba22929c96c3949870a52c9a98512401121023134040020cc02144100ee9a045951814100803201948800800894c02600804140e54d102cba80411420198200101646204244032450cac9a52870c94e1b49ca4a22e9818087c44400418981c52af81098000034c0240825420be211d6284b503f210039003015c646621389a1dee164),
    (41,6,9,3,0x1b382b50737,0xa011a8203031020042d1481280199a014842298084283b22000410a0e1b2028289b102220264b0042018028008f4860310015149c47083002e00e29300188248125c03908112125041ac82485380010d061005400a0d660050202b9815010b506110050089c0d81c880500443056840540cea02050033582801500430584000e509209ac10524244084e01d2409208c0064a3803a00608711c94540046030978800a00c0210069320222046c8a0a026c382841000226e0a1080ca2109402ccc00a40945a100204606020ac40280000000000),
    (43,26,9,3,0x35883a3ee53,0x1b01400687442214a0040905200c8414011a3b46040300004085d225c40841298a26420240100008182092c8d2884263069944710005c15a0a040970060301409847102d808a5213200db10806169a2c11c201cc8198248818150b2d080a0011151e08052200032206002840e20c513001c44640204217210110524738610331c02042c4b1c0640108103d40788248008000180412c11006010524840181003c41004a09835125208204202a81822a20081000311d400114542450b030d0a21581474022043108000817816b4e4910240400581049120ba023b008b45500c29080c000000000000),
    (47,1,9,3,0x4351b2753df,0xc600601402200509c00021041026404a00c0000110241c50694914244481009220414202008320430d080020800a8140e602100009188164918488b8c9080195242010800c904112c0502a5c682040802c00863110858a351204000222402060106006803108054140648411f0100ba4921c0e00920811000ec0400604540f0c99094053722212410042821800140c090a2001881032658ac42504000424034400628100ba882012405c0601ca52303a5022d0950c111010602120920300e897104800e00140a20805544637010088d01884001000128c808be9040900123c162083031c9443a410421d28005400fa9c4006a290108005244a9804598003e803831a10e808ca10b438ac3120211800000000000),
    (53,21,9,3,0x12dd703303aed3,0x51aa2e9084130218180022200c00080aa180810881c06092ec8580202e000824148a06664f0428422e06561300ca000c9000562010a20138619d130a10c64d4488347cc0642240429a000110a0808698860b608850782d480881800002018161d512e130070018b176504442bcc2181640004a070840243201012400421200a088942020011640404800a008849210a004005a800c0010410c931f8408a10888397c12e810080a400070200a28020700012808040ba41f4e0888428810fc64984104001800ad00100284249088028009010134400202148882802421001240402612010870290001340c219ea1110537468c00700643a455c340c0200000c088095a0f05088368308cb080828440002ca1012213019f16089159318428645cc30e40228402350004980029806435303a210a1079333028941208003a0200d09ba48301c0884080c2a80800180222000c0c20641084ba2ac500000000000000),
    (59,16,9,3,0x22b62183e7b92bb,0x1728e12f8000102c204a0400a26980184d12cf0024a09d8113081090a8ba916739420228884203a0804c030c00518142c5302ac9a0a016240805004073301e6a410817041483400084030703100001440cce4138208188358b450058488a0080282204a018011886b038a10cc0c9013961b80420e3202e701d0902888684010a4000b9328060445a0229d64058bc01a8812d1806200471a32b0885c48a41120a286c78000986c21a8800a2c014628000111048b158081d85448168c58bc430208000d6d0ad10d4302069692641b08a1006487c003c6d49084870001042600c4b0204040a445212080c9010820100590000990918200085840e0432480e22d4180b0552cc042511489b82282810342215000154402604082903940061180100141902800100882f07500816143588a683044084889800240512200448046a000911224062114c2998805293204887458404b1a308006806d4002c2099b20346a00520a1185c1d859010c469c030005402100ac81c9812085355010c298504080149449831c10052e040240308030c90010a0ce1808c0012104e2090a0101dc412054044151c5ac03081200820000000000000000),
    (61,14,9,3,0x1713e6940a59f23b,0x1180c8285a2c7254158fc90b071c66119117240a275431163b05600b0b1245130b015f014261c4079417323692d66633673c8194548398862c17f0005f53538510143505d016b4b34e8d5a0126360b2f966480e1038fc00d22951215b5bd0043512040a8baf0222a60188a51030ab5b220d9020407c1b0ce414700688d9a7f00cd1c16289607bb15172068cd38c2dc20421db006204492b2c8de15a58d50984a420e1a6c64184a2561b83ca9c1520c399681202396dfe1051524f230b584100630a28b1d33f91710f04110fb840505ca06ca916c98d4a02322ad7c455d81178e86994446ab6ab1114cb0b8f440dd511f5aa26202958c9b44a9b029d05010ef84410784744fe65c68a286300410d6862792545043fdb4e20240b4ce182541ca9e0ec352290c131b2c3821290c8558d2d43d89a6a491023006dc21021da18e598b0274546ef0348a341c59807f2cd88b0071413986c1f010204d8226d6a86045288c032a2207ae8a81024561005ed6d42454a25801f8e043809334fa683632402d58b96696b405d056140450e5657d0007f41a308ce09514c09e73663335a4b6267414f011c321407d4068645124686803506e3446157228127444c4331c706849f8d415271a2d0a0980c4000000000000000),
    (67,7,9,3,0x359c281ba27ebc653,0x42200401286862ccd001300510b41490410900c5c0024501122250428324436002ad34080805850008626429808030c4022ca10409610a50c8010cb00240640480b0041c20085441003398c002206f01260b310c130680380411428020188001e09ca00605098e20200828310004a010018368314d8922082828360c5032c104090c10124e86c15801000053c215d000581411484a0a1100620939100e87010d1450031c1422000002864339008d014cac00071421310c09b18152802028344c11885502104e032503c360107284c00020c68c0001102533252940000918132116a0034840948c0030c405412e00cad000212502613090028612012019800d92008221251a03a11400408820a2210802ad330014408a42081335400446018e82182100344306201b3600a3808228046206804a69048c494000151581082a2282212800ce3800ba022402e80ce98002402068548d048110040cc518001e0620050a00000c87a0804ab828001603100c8805408806702143001028c04140023016a201747828c04a08201e41000040047700c891b0ac28004035024002848d0a0f500802500038c00083441608981228412011484120510482902308c22a20005865614022828c0805064290785442208074254360220a048004003341b60cc400401008d31811c804401a29124249426900306d0c41022835301422030c01002ca0e280542468008310208361022881268121162a0290042b8282980a00ca40984103002009331614100000000000000000),
    (71,37,9,3,0x1164729716b1d977f,0x4104024881346100001083881a008410404407210150004080482001204805c048014c12624082000950006010001d042100093102001b431ac11041d0a0a80009240010c82810408a0849018081022104348c9000400e000020842360469468a48180000021d38090060904070910b90609c10080814d10ad816650140c048008052100a244408028204324108048205d4090262801b810a0406400c0124307100a00600420140441001805106a5041000109045b16098c2809080e20c81a24271c20014214e41223a83220a9c2a0002080000e0030202806660000203063a0900a1520e901800e0100e0020a9022002268a0408b1a59810810ba040000211441211008d2009040220248c0280818d01516541018128248008460041483e0802a2074188890420e02315110a2e68922100890a050a96001284400920816900140000826311c0808150902004488001c0803138008c0594949c00b22088148009101004854186c80218a68220120e12812314521902082040d62200310024208560e80f84201503040400340082062820312a62112d61201010c15e54186a410404461500444002a0004300c138502108004020f00040004420016928622801088004c76e09c87442a618000e41a5028c0e6104040c180025422218002560011828222815008d998202684b648e4a0108049025410000238014040010245c48818008020c09c00127b922484218108004253040219580a025c200400aeb068d0008cc08a48890995802aa50001c0d421000160090e40041848a01794808604d4222312400fdc00e02022887c008817003018e2c18890848076022e1a60a1042c0e007044b4c063040c812220ca01164729716b1d977e)]
  apply grid_sieve 15 8 19556 469344 256 [(8,23),(8,47),(17,8),(17,20),(41,8),(41,20),(44,23),(44,47)] gates (by decide)
  · simp only [gates,List.all_cons,List.all_nil,Bool.and_eq_true]
    repeat' apply And.intro
    all_goals decide +kernel
  · intro c hc
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> apply all_of_two_ranges _ 39 <;> decide +kernel


/-- The entire cofactor-17 range below the census cutoff is impossible. -/
theorem no_cofactor_seventeen {b x y : ℕ} (bound : b≤220261480241)
    (cop : x.Coprime y) (he : x^4+y^4=b^3*17^2) : False := by
  have odd : Odd b := by
    rcases Nat.even_or_odd b with h|h
    · have d := even_iff_two_dvd.mp h
      have q : 4∣b^3 := (pow_dvd_pow_of_dvd d 2).trans (pow_dvd_pow b (by decide : 2≤3))
      exact (not_four cop (he ▸ dvd_mul_of_dvd_left q _)).elim
    · exact h
  have unit (p : ℕ) (hp : p.Prime) (two : p≠2) (bad : p%8≠1) : b%p≠0 := by
    intro h
    have d := dvd_pow (Nat.dvd_of_mod_eq_zero h) (by decide : 3≠0)
    exact bad (prime_residue cop hp two (he ▸ dvd_mul_of_dvd_left d _))
  obtain ⟨m,n,X,Y,bn,orient,ex,ey⟩ := gaussian_seventeen odd cop he
  have xy : X.natAbs.Coprime Y.natAbs := by
    rcases orient with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · simpa using cop
    · simpa using cop.symm
  obtain ⟨_,hit⟩ := chart_residues (Nat.odd_iff.mp odd)
    (unit 3 (by decide) (by decide) (by decide)) (unit 5 (by decide) (by decide) (by decide))
    (unit 13 (by decide) (by decide) (by decide)) bn ex ey
  have box {a c : ℤ} (hn : a^2+c^2=(b:ℤ)) :
      -469320≤a ∧ a≤469320 := by
    have bb : (b:ℤ)≤220261480241 := by exact_mod_cast bound
    constructor
    · by_contra! h
      nlinarith [sq_nonneg c,mul_nonneg (show 0≤ -a-469321 by omega) (show 0≤ -a+469321 by omega)]
    · by_contra! h
      nlinarith [sq_nonneg c,mul_nonneg (show 0≤a-469321 by omega) (show 0≤a+469321 by omega)]
  have index (a : ℤ) (h : -469320≤a ∧ a≤469320) :
      ∃ i : ℕ, i<19556 ∧ a=48*(i:ℤ)+a%48-469344 := by
    let i := ((a+469344)/48).toNat
    have e : (i:ℤ)=(a+469344)/48 := Int.toNat_of_nonneg (by omega)
    exact ⟨i,by omega,by omega⟩
  obtain ⟨i,hi,mi⟩ := index m (box bn)
  obtain ⟨j,hj,nj⟩ := index n (box (by rw [add_comm];exact bn : n^2+m^2=(b:ℤ)))
  exact zero_seventeen_grid m n X Y xy ex ey (m%48,n%48) hit i j hi hj mi nj

set_option maxRecDepth 16000 in
private theorem zero_fortyone_grid :
    ∀ m n X Y : ℤ, X.natAbs.Coprime Y.natAbs →
    X^2= 9*(m^3-3*m*n^2)-40*(3*m^2*n-n^3) →
    Y^2= 40*(m^3-3*m*n^2)-(-9)*(3*m^2*n-n^3) →
    ∀ c ∈ ([(1,4),(1,24),(1,36),(1,40),(9,4),(9,40),(12,7),(12,31),(24,7),(24,31),(25,4),(25,24),(25,36),(25,40),(28,7),(28,15),(28,31),(28,39),(33,4),(33,40),(40,7),(40,15),(40,31),(40,39)] : List (ℤ × ℤ)), ∀ i j : ℕ, i<14584 → j<14584 →
    m=48*(i:ℤ)+c.1-350016 → n=48*(j:ℤ)+c.2-350016 → False := by
  let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
    (5,2,12,6,0x13,0x19482c),
    (7,6,12,6,0x17,0x18144890a3016),
    (11,3,11,5,0x23b,0x1112101c030950088006501210245c4),
    (13,3,11,5,0x161b,0x149200040021e046223103c0001000a49000361a),
    (17,11,10,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
    (19,2,10,4,0x30af3,0x10b81040b108c8c04444a301848810858212a044381031120216025c0483802151388105102401a8b010930af2),
    (23,12,10,4,0x5335f,0x74200a15102004d0c4811315200128803823102090c280201b0911048201680442e000882c840701504140432051060180a6802000c981092100a8090e20017acca0),
    (29,26,9,4,0x13d122f3,0xa29b12408060c102201188130979c1708241a462a4703402b00c330000a8d39021c50001318001020c02288a63a0289448000009148a02e3288a2018204000c6400051c204e58a8000661806a0160712a312c1208741cf486408c4022041830081246ca2800000000),
    (31,11,9,4,0x121d47b7,0x8c0310002c0d0014b00d290288450104204208138c72080918900080cc0404a00052108120424099990380b87407a019805e020c101034992c128400850309990c4104c82008a00510300480302a8615470a0c143929819494a88454ab00000d1e40009e9a224459c008400cd40902b6087384180000000),
    (37,27,9,3,0x165e211e9b,0x11050020613d0c290bc3001120054482a5000208cd2cd4c489a75d023100480095216ef60400b0021141004c6100184b0300085045028203864d0c9464881fd1130d86310fc0101c084824e38c60e8d542922a362a24a1558b8318e39009081c0411f84630d86445fc089314985930c020a05105080060690c0043190041442006821037bb424480090046a05d72c891959a5988000052a0915002440069e84a185e030200504765e211e9a),
    (41,6,9,3,0x1b382b50737,0x1a95f1904c7f1904c7d4a84c7d4af8cbd4af8c8262f8c8263ea58263ea57c63ea57c641317c64131f524131f52be31f52be3209abe32098fab2098fa95f18fa95f190495f1904c7d1904c7d4af8c7d4af8c834af8c8263e8c8263ea57a63ea57c642a57c64131fc64131f52b131f52be32752be32098fe32098fa94098fa95f19fa95f1904c5f1904c7d4904c7d4af8c7d4af8c826af8c8263ea48263ea57c63ea57c641257c64131f564131f52be31f52be32092be32098fa32098fa95f98fa95f190295f1904c7f1904c7d4ae4c7d4af8c8),
    (43,26,9,3,0x35883a3ee53,0x4c822100249230521007890330094351001609300b1b10009258260103a001610d640a0411901027a2811a26c42440800801600da800c404180e028278a42401390000208ec012c0103803280014e90020848a462008028a80810d1480b88061286405524807730510421428100a9014a04264554801805188a284012022088838401094524220408b10970df06001880940a110361924a03053140c90d0271408e54a21000040402840fa8a0800a30965e2171048103c28d1002820860184110900236942218474204060c041ba014061120380cc0440c2480414301808286119180000000000),
    (47,1,9,3,0x4351b2753df,0x30040603b680a0502a29a2002248b436082224620b30200388641c5042288068e106044c0d0a101840426869016042251210c8a8000ad48c01c1402c1352008c42e40c00a144900850c4036b210d000f1080034429210b22090049e401d0820888865c0842c312324006440c4513080280044f910d608407c401098820450212d40902803828e10047610885814b148021980690800429b2088c08a8c1125042b80d120018442a09700a0820590328604190d06844424aa490000b8408048a8ad4120600e08e8408619b8401020c2128658050a8ba0408025081c9092807002218025322a082ee080803892e004254843bc0840108031484570103409c04204823882040418bc461002e102246a7bcae4d8ac20),
    (53,21,9,3,0x12dd703303aed3,0x582030010003b9000412df3404b0c890de2201000800040458a2e191a0329484482400000047208260c00000034650674314911102094002018201800080100c2218820408008220c538515d008344244002000a051bb022850392300800004c02280e122000203040304500000300c1048721a193e80755407a00a1120174c90b0452159c2040b49ca106a21028cb03a8088c080d1b5a1842220060041020013023008801181ac80d02743617205809ac0c000880620640020410030022211c2d6c580818880ae0698a0422b0429c9681021cd42510684997402442802f0155700be4c2c2709001806000005106010602000224380a20190000088624e050a206e85028002001123160805d450e508220800810208c221804008000c020c020014822444494617305216000000183208271000000120d1094a602c4c3828d101000080140223d84898690167da410004ea0004006020d02d228fccfc512c),
    (59,16,8,3,0x22b62183e7b92bb,0x4000241a6002220cd14969181040840600029060260040520c4280020086004024201a00300e643518019c020060862042510004813c41909a0c104000615a8000241488a6006cc01c25062a20c040f430160022045108080080791a3583120102c8204a4a032704ce020004042408524008801092001210180018114084ca0ed894804202000a8b01108004805100000806e0434404448020204088800a81000468051c560044963084e22009918097408007202100e10001620820004149040408209061100408240088510c04000248025416100350402006b432a13a0868041cc209889c8320c00470c84509257800a628332414040501bd0000c040802073024050c80200a0809428426ec0520110aa2e00990b80060802f04406869b081c50ef20450201130850000000988700002a7462325520129549a084303a38200c132009c04050242258020040024a04c8000c091142b0f05400a6001c150a04000038400018a0005808115cd00831a0a090140841100098a8cc258640880844400a08005a00324160b5030a820304d106112114b42850422c034172a108184800000a18900464140914cda5d49de7c1846d44),
    (61,14,8,3,0x1713e6940a59f23b,0x143020a81030a000103402000a002c15450c29002008012c3400084d18000012054800025501401100002994041402820030422460000004212b004406051442841000254040b0184000000714600c24210001400ca404090c0482008418010304d1020b024008260c0202050510c00004515050451010441d0008000080293400981000011114065020200580e000148682828408410212142011a320088010008022640110306801109006110218010102110412160010009030283816000000680240011e104410a11461400080122041400980500c02a000080460c44008020912400550012448200801118310080002a0180500c8014102240080014314428411043c4001200b000000340e0a0604800400342410442040400c2044300484400b060440132200800400880262c402142420410810a0a0b094000380d00202053014444000040c80164a00800008005c11040451050545100001845050202018320801206820459060400c1080209018481012980140004212180314700000010c06810152000410a114503011006a42100000031221060020a0141014ca000044014055200009502400000c590800161a400802004a1851541a002800201604000286040a820614000000000000000),
    (67,7,8,3,0x359c281ba27ebc653,0x503801c080444a11044023022790024968228c26440020351d601212008ca115200098074a20c05044a6a097105810000e004027a12c0980001a38065ce0160028220a001112414991a140378000450020b208802834302088902d8980022920a901e221b198c5091204c280048808802109cd081112c000081cee01040031e42842401005084008a4031284411c02c049020c4820c5682040e5d001a005040088e580390a060c2128001861821420c9049109204483010920c1240129049203098107a20001809810d2850802200c41a0090ac0024007a200c002851a540c8420a9184004c02b0a9113231532540018a0400040109183600a31d08a620384180096429dc00a8802110052d342a030460600883030214371208c20042890264010750142088600c02c60841004c0060020000a9ec3a1431d0422080248a4a06000842682a48421121111c20082c04501040198168705094508a9a232e000060ca0490c4ae000208d80420be122400f1020c0a3c8116084c084803ab740200904068190900828800d5143484a04820800274f00126109a120a08220252282220205cc1980085c159850000f12c291001d00c510a81ce100455040a0950b8081c48060808405100b815104006444090241044428452448c6135022050680612448418e80a0488c00086320610882d004542145506c400012b07268140c4040054b20001a010068074a608348400030ba10c0040938201197002035088207420110a481a8a00c816040a80000000000000000),
    (71,37,8,3,0x1164729716b1d977f,0x4704081081d040020810bd80180040030060050849100042920a80010845514280014a0e024002066900004a000019026092412320485101a2580501103b88022100401099330102880c430002820e025e20841000000c22108068820852217e209020820801c3028614038601420594200555704019810081c406b3824c00002c0741828040408024a4838280100838882b094431009d0004426002503a0505160400408020a430441154040068120300944204461d010024a3c8c20214caea0600609102e0341008173a09a8068042240a40880020a42005080812a030a5c8160001188c889b0a000ea002920002452010a809414a2382a01c24040028210740a8041ad800a0022004410500286e4420b445182012a042200410c40461259206aa04284420c80d42c0c00465a8c980b00420e519221102088012b2041c80002200193830940840310116003208029008200d200078d10c31451a21019310029000208692147480800c1e059010840012183603f9200610980a002390026a72040a04011a506100084c436208002481012004de82a7102181c4021725086407414c40221c4020300405303c19011002004008240064108622001380006704c09300aa06b04491f06029342020aa8c04c25090420b504502648200005446084240682400300cd25b990488230246e00262410a3058102440014002215204900a980020811424101a0730a39462001003465140080050890f1c0b2850027a09081300228c481c9064042938882042cd034204000904c428188040314d81624434140a3236010c13610c084066a41a4a214008b804285040085b18a6605c33402c8a24818042506b4880e5820210800000000000000000)]
  apply grid_sieve (-9) 40 14584 350016 256 [(1,4),(1,24),(1,36),(1,40),(9,4),(9,40),(12,7),(12,31),(24,7),(24,31),(25,4),(25,24),(25,36),(25,40),(28,7),(28,15),(28,31),(28,39),(33,4),(33,40),(40,7),(40,15),(40,31),(40,39)] gates (by decide)
  · simp only [gates,List.all_cons,List.all_nil,Bool.and_eq_true]
    repeat' apply And.intro
    all_goals decide +kernel
  · intro c hc
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel


/-- The entire cofactor-41 range below the census cutoff is impossible. -/
theorem no_cofactor_fortyone {b x y : ℕ} (bound : b≤122475323887)
    (cop : x.Coprime y) (he : x^4+y^4=b^3*41^2) : False := by
  have odd : Odd b := by
    rcases Nat.even_or_odd b with h|h
    · have d := even_iff_two_dvd.mp h
      have q : 4∣b^3 := (pow_dvd_pow_of_dvd d 2).trans (pow_dvd_pow b (by decide : 2≤3))
      exact (not_four cop (he ▸ dvd_mul_of_dvd_left q _)).elim
    · exact h
  have unit (p : ℕ) (hp : p.Prime) (two : p≠2) (bad : p%8≠1) : b%p≠0 := by
    intro h
    have d := dvd_pow (Nat.dvd_of_mod_eq_zero h) (by decide : 3≠0)
    exact bad (prime_residue cop hp two (he ▸ dvd_mul_of_dvd_left d _))
  obtain ⟨m,n,X,Y,bn,orient,ex,ey⟩ := gaussian_fortyone odd cop he
  have xy : X.natAbs.Coprime Y.natAbs := by
    rcases orient with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · simpa using cop
    · simpa using cop.symm
  have hit := fortyone_classes (Nat.odd_iff.mp odd) (unit 3 (by decide) (by decide) (by decide)) bn ex ey
  have box {a c : ℤ} (hn : a^2+c^2=(b:ℤ)) :
      -349964≤a ∧ a≤349964 := by
    have bb : (b:ℤ)≤122475323887 := by exact_mod_cast bound
    constructor
    · by_contra! h
      nlinarith [sq_nonneg c,mul_nonneg (show 0≤ -a-349965 by omega) (show 0≤ -a+349965 by omega)]
    · by_contra! h
      nlinarith [sq_nonneg c,mul_nonneg (show 0≤a-349965 by omega) (show 0≤a+349965 by omega)]
  have index (a : ℤ) (h : -349964≤a ∧ a≤349964) :
      ∃ i : ℕ, i<14584 ∧ a=48*(i:ℤ)+a%48-350016 := by
    let i := ((a+350016)/48).toNat
    have e : (i:ℤ)=(a+350016)/48 := Int.toNat_of_nonneg (by omega)
    exact ⟨i,by omega,by omega⟩
  obtain ⟨i,hi,mi⟩ := index m (box bn)
  obtain ⟨j,hj,nj⟩ := index n (box (by rw [add_comm];exact bn : n^2+m^2=(b:ℤ)))
  exact zero_fortyone_grid m n X Y xy ex ey (m%48,n%48) hit i j hi hj mi nj

/-- Each coordinate is smaller in magnitude than a strict bound for the Euclidean norm. -/
private theorem signed_coordinate {u v h : ℤ} (hp : 0<h) (small : u^2+v^2<h^2) :
    -h<u ∧ u<h := by
  constructor
  · by_contra! he
    nlinarith [sq_nonneg v,mul_nonneg (show 0≤ -u-h by omega) (show 0≤ -u+h by omega)]
  · by_contra! he
    nlinarith [sq_nonneg v,mul_nonneg (show 0≤u-h by omega) (show 0≤u+h by omega)]

/-- A common divisor of the coordinates of W would divide the two square
coordinates of B³W². This also removes the axial representations at k=17². -/
private theorem multiplier_primitive {e f u v : ℤ} {x y : ℕ} (hc : x.Coprime y)
    (xx : (x:ℤ)^2=(e^2-f^2)*u-(2*e*f)*v) (yy : (y:ℤ)^2=(2*e*f)*u+(e^2-f^2)*v) :
    e.natAbs.Coprime f.natAbs := by
  apply Nat.coprime_of_dvd
  intro p hp de df
  obtain ⟨a,ea⟩ := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr de)
  obtain ⟨c,fc⟩ := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr df)
  have dx : (p:ℤ) ∣ (x:ℤ)^2 :=
    ⟨(p:ℤ)*((a^2-c^2)*u-2*a*c*v),by rw [xx,ea,fc];ring⟩
  have dy : (p:ℤ) ∣ (y:ℤ)^2 :=
    ⟨(p:ℤ)*(2*a*c*u+(a^2-c^2)*v),by rw [yy,ea,fc];ring⟩
  have x2 : p∣x^2 := by exact_mod_cast dx
  have y2 : p∣y^2 := by exact_mod_cast dy
  exact (Nat.not_coprime_of_dvd_of_dvd hp.one_lt (hp.dvd_of_dvd_pow x2) (hp.dvd_of_dvd_pow y2)) hc

/-- The four sign and conjugation choices for W² give one chart, after
rotating B and, when needed, interchanging x and y. -/
private theorem fixed_cubic_chart (k h : ℕ) (A D : ℤ) (pos : 0<k) (hp : 0<h)
    (bound : (k:ℤ)<(h:ℤ)^2)
    (forms : ∀ i j : Fin (2*h+1), let e := (i.val:ℤ)-h; let f := (j.val:ℤ)-h
      e^2+f^2=(k:ℤ) → e.natAbs.Coprime f.natAbs →
      (e^2-f^2,2*e*f) ∈ [(-A,D),(A,-D),(-A,-D),(A,D)])
    {b x y : ℕ} (odd : Odd b) (hc : x.Coprime y) (he : x^4+y^4=b^3*k^2) :
    ∃ m n X Y : ℤ, m^2+n^2=(b:ℤ) ∧ X.natAbs.Coprime Y.natAbs ∧
      X^2=(-A)*(m^3-3*m*n^2)-D*(3*m^2*n-n^3) ∧
      Y^2=D*(m^3-3*m*n^2)-A*(3*m^2*n-n^3) := by
  obtain ⟨⟨m,n⟩,⟨e,f⟩,fac,bn,wn⟩ := powerful_descent odd pos hc he
  have ex := congrArg Zsqrtd.re fac
  have ey := congrArg Zsqrtd.im fac
  simp [pow_succ] at ex ey
  have xx : (x:ℤ)^2=(e^2-f^2)*(m^3-3*m*n^2)-(2*e*f)*(3*m^2*n-n^3) := by linear_combination ex
  have yy : (y:ℤ)^2=(2*e*f)*(m^3-3*m*n^2)+(e^2-f^2)*(3*m^2*n-n^3) := by linear_combination ey
  have norm : m^2+n^2=(b:ℤ) := by simpa [Zsqrtd.norm,pow_two] using bn
  have qr : e^2+f^2=(k:ℤ) := by simpa [Zsqrtd.norm,pow_two] using wn
  have boundE := signed_coordinate (by exact_mod_cast hp) (qr ▸ bound)
  have boundF := signed_coordinate (u:=f) (v:=e) (h:=(h:ℤ)) (by exact_mod_cast hp) (by rw [add_comm,qr]; exact bound)
  let i : Fin (2*h+1) := ⟨(e+h).toNat,by omega⟩
  let j : Fin (2*h+1) := ⟨(f+h).toNat,by omega⟩
  have ei : (i.val:ℤ)-h=e := by dsimp [i];omega
  have fj : (j.val:ℤ)-h=f := by dsimp [j];omega
  have choices := forms i j
  dsimp only at choices
  rw [ei,fj] at choices
  have candidates := choices qr (multiplier_primitive hc xx yy)
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at candidates
  rcases candidates with ⟨er,fr⟩|⟨er,fr⟩|⟨er,fr⟩|⟨er,fr⟩ <;> rw [er,fr] at xx yy
  · exact ⟨m,n,x,y,norm,by simpa using hc,xx,by linear_combination yy⟩
  · exact ⟨-m,-n,x,y,by linear_combination norm,by simpa using hc,
      by linear_combination xx,by linear_combination yy⟩
  · exact ⟨-n,-m,y,x,by linear_combination norm,by simpa using hc.symm,
      by linear_combination yy,by linear_combination xx⟩
  · exact ⟨n,m,y,x,by linear_combination norm,by simpa using hc.symm,
      by linear_combination yy,by linear_combination xx⟩

/-- The separate square tests modulo 16 and 9 give the chart classes modulo 48. -/
private theorem cubic_classes (A D : ℤ) (c16 c3 classes : List (ℤ × ℤ)) :
    let point (p : ℕ) (a c : ZMod p) : Prop :=
      (∃ X : ZMod p, X^2=(-A:ZMod p)*(a^3-3*a*c^2)-(D:ZMod p)*(3*a^2*c-c^3)) ∧
      (∃ Y : ZMod p, Y^2=(D:ZMod p)*(a^3-3*a*c^2)-(A:ZMod p)*(3*a^2*c-c^3))
    (∀ a c : ZMod 16, point 16 a c → (a^2+c^2).val%2=1 → ((a.val:ℤ),(c.val:ℤ)) ∈ c16) →
    (∀ a c : ZMod 9, point 9 a c → (a^2+c^2).val%3≠0 → ((a.val:ℤ)%3,(c.val:ℤ)%3) ∈ c3) →
    (∀ a c : Fin 48, ((a.val:ℤ)%16,(c.val:ℤ)%16) ∈ c16 → ((a.val:ℤ)%3,(c.val:ℤ)%3) ∈ c3 →
      ((a.val:ℤ),(c.val:ℤ)) ∈ classes) →
    ∀ {b : ℕ} {m n X Y : ℤ}, b%2=1 → b%3≠0 → m^2+n^2=(b:ℤ) →
      X^2=(-A)*(m^3-3*m*n^2)-D*(3*m^2*n-n^3) →
      Y^2=D*(m^3-3*m*n^2)-A*(3*m^2*n-n^3) → (m%48,n%48) ∈ classes := by
  intro point t16 t9 crt b m n X Y odd d3 bn ex ey
  have P (p : ℕ) : point p m n := by
    refine ⟨⟨(X:ZMod p),?_⟩,⟨(Y:ZMod p),?_⟩⟩
    · simpa using congrArg (fun z : ℤ => (z:ZMod p)) ex
    · simpa using congrArg (fun z : ℤ => (z:ZMod p)) ey
  have hn (p : ℕ) : (m:ZMod p)^2+(n:ZMod p)^2=(b:ZMod p) := by
    simpa using congrArg (fun z : ℤ => (z:ZMod p)) bn
  have h16 := t16 _ _ (P 16)
  have h9 := t9 _ _ (P 9)
  simp only [hn,ZMod.val_natCast,ZMod.val_intCast,Nat.cast_ofNat] at h16 h9
  have r16 := h16 (by omega)
  have r3 := h9 (by omega)
  have lift (t : ℤ) : ((t%48).toNat:ℤ)=t%48 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have take (t : ℤ) : (t%48).toNat<48 := by have := lift t;omega
  have t := crt ⟨_,take m⟩ ⟨_,take n⟩
  simp only [lift] at t
  apply t
  · simpa only [Int.emod_emod_of_dvd _ (by decide : (16:ℤ)∣48)] using r16
  · simpa only [Int.emod_emod_of_dvd _ (by decide : (3:ℤ)∣48),
      Int.emod_emod_of_dvd _ (by decide : (3:ℤ)∣9)] using r3

/-- An empty signed Gaussian grid excludes the entire stated norm range. -/
private theorem exclude_fixed_cofactor (k B h width origin : ℕ) (A D : ℤ) (classes : List (ℤ × ℤ))
    (dims : 0<k ∧ 0<h ∧ (k:ℤ)<(h:ℤ)^2 ∧ 0<origin ∧ (B:ℤ)<(origin:ℤ)^2 ∧ (origin:ℤ)%48=0 ∧
      2*(origin:ℤ)=48*(width:ℤ))
    (forms : ∀ i j : Fin (2*h+1), let e := (i.val:ℤ)-h; let f := (j.val:ℤ)-h
      e^2+f^2=(k:ℤ) → e.natAbs.Coprime f.natAbs →
      (e^2-f^2,2*e*f) ∈ [(-A,D),(A,-D),(-A,-D),(A,D)])
    (residues : ∀ {b : ℕ} {m n X Y : ℤ}, b%2=1 → b%3≠0 → m^2+n^2=(b:ℤ) →
      X^2=(-A)*(m^3-3*m*n^2)-D*(3*m^2*n-n^3) →
      Y^2=D*(m^3-3*m*n^2)-A*(3*m^2*n-n^3) → (m%48,n%48) ∈ classes)
    (grid : ∀ m n X Y : ℤ, X.natAbs.Coprime Y.natAbs →
      X^2=(-A)*(m^3-3*m*n^2)-D*(3*m^2*n-n^3) →
      Y^2=D*(m^3-3*m*n^2)-A*(3*m^2*n-n^3) → ∀ c ∈ classes, ∀ i j : ℕ, i<width → j<width →
      m=48*(i:ℤ)+c.1-origin → n=48*(j:ℤ)+c.2-origin → False)
    {b x y : ℕ} (bound : b≤B) (cop : x.Coprime y) (he : x^4+y^4=b^3*k^2) : False := by
  obtain ⟨kp,hp,kh,op,bo,omod,wide⟩ := dims
  have odd : Odd b := by
    rcases Nat.even_or_odd b with ev|od
    · have d := even_iff_two_dvd.mp ev
      have q : 4∣b^3 := (pow_dvd_pow_of_dvd d 2).trans (pow_dvd_pow b (by decide : 2≤3))
      exact (not_four cop (he ▸ dvd_mul_of_dvd_left q _)).elim
    · exact od
  have unit : b%3≠0 := by
    intro z
    have d := dvd_pow (Nat.dvd_of_mod_eq_zero z) (by decide : 3≠0)
    exact (by decide : 3%8≠1) (prime_residue cop (by decide : Nat.Prime 3) (by decide)
      (he ▸ dvd_mul_of_dvd_left d _))
  obtain ⟨m,n,X,Y,bn,xy,ex,ey⟩ := fixed_cubic_chart k h A D kp hp kh forms odd cop he
  have cs := residues (Nat.odd_iff.mp odd) unit bn ex ey
  have bb : (b:ℤ)<(origin:ℤ)^2 := lt_of_le_of_lt (by exact_mod_cast bound) bo
  have index (v : ℤ) (hv : -(origin:ℤ)<v ∧ v<(origin:ℤ)) :
      ∃ i : ℕ, i<width ∧ v=48*(i:ℤ)+v%48-origin := by
    let i := ((v+origin)/48).toNat
    have vi : (i:ℤ)=(v+origin)/48 := Int.toNat_of_nonneg (by omega)
    exact ⟨i,by omega,by omega⟩
  obtain ⟨i,hi,mi⟩ := index m (signed_coordinate (by exact_mod_cast op) (bn ▸ bb))
  obtain ⟨j,hj,nj⟩ := index n (signed_coordinate (v:=m) (h:=(origin:ℤ)) (by exact_mod_cast op)
    (by rw [add_comm,bn];exact bb))
  exact grid m n X Y xy ex ey (m%48,n%48) cs i j hi hj mi nj

set_option maxRecDepth 16000 in
/-- Exclude the full cofactor-73 range using W=8+3i. -/
theorem no_cofactor_73 {b x y : ℕ} (bound : b≤83372455837) (cop : x.Coprime y)
    (he : x^4+y^4=b^3*73^2) : False := by
  let classes : List (ℤ × ℤ) := [(7,20),(7,32),(16,17),(16,41),(28,17),(28,41),(31,20),(31,32)]
  refine exclude_fixed_cofactor 73 83372455837 9 12032 288768 (-55) 48 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply cubic_classes (-55) 48 [(0,1),(0,9),(7,0),(7,4),(12,1),(12,9),(15,0),(15,4)] [(1,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,12,6,0x13,0xc08592),
      (7,6,11,6,0x17,0x40bc039ad00),
      (11,3,11,5,0x23b,0x1090959507011210ea63c262185ca3a),
      (13,3,10,5,0x161b,0x149200040021e046223103c0001000a49000361a),
      (17,11,10,5,0x1a317,0xd69034c5002a294c84060222000381386530e40e00022203010994a2a00519604b580000),
      (19,2,10,4,0x30af3,0x1808480351288127102010a889070012e04042c81888887010950210b0c24409460602222119082058217030af2),
      (23,12,10,4,0x5335f,0xb050008c504c0022808c0421d0450520240c20b68004842242084095c60123300130816801200728938811448204168461806026814106098b60086509602800000),
      (29,26,9,4,0x13d122f3,0x20201422e4142180451ad420048308000a2200440702000822830d04662404300a4020d9e84c00e70a21382016204004591c889c4d10410234000e42287380190bcd82012c06101213105861a20800207011002228000860900205ac5100c21413a614020213d122f2),
      (31,11,9,4,0x121d47b7,0x4200a1143204808c131380a82504203050410252a105232000cc4148061102069001450091021cc02e88210cc6038e882a142c280800ad0490a810c08016118e55000014c90c0a000a91800241a87a68203a702006608e32400b0052f0303a00067640c804b50824847004402c24a70224d1223000000000),
      (37,27,9,3,0x165e211e9b,0x430301090005200002405280d0000240218c40000410a001000006140c01470008080082015440004141411041442002804a6048009181430000220000400202840008a000001a2001340040202040001210041004240001020201001640022c000002880010a0200100002200006140c48009032900a0021141044141410001154020800808007140181430000040028410000118c20120000580a5012000025000484060610000000000),
      (41,6,9,3,0x1b382b50737,0x1651c2138004586e054010033404400440cd805158b005aa50c00080941440800c10211440408949cf049262a40623348802c5100060180164800980810608024208830020094884b04202042048824a83a90d0480020412618410f03028d00002841436c18908848c1b61400a000058a0e078410c320102000905a4ae0a92088021020210690894802006088212008304080c80093400c03000c51a00896623012a3249079c94881001442041800811414808041852ad0068d4500d98100011016600c01503b0d1000e421c535b382b50736),
      (43,26,9,3,0x35883a3ee53,0x23e00c22a04420008c8d20216104110ace03004111761900440282a2824c2408c82b80020880423064034030100c98784601c94012cf1c4009212180ac01028610128a074094a8a123080cc38044846c11102d9120266484432a01400102a40f200a14cc002414930600110008301d21d60a2020081e069d2000523945010a418600ab00a1c2c0a066208120036840120a180b8802410085c448041212a304028010c0064846dc422cb0000000890502532c3800620402216020561544a37204402980712042018050890cc2882280c29084249b8228020008dd4842e550206200200000000000),
      (47,1,9,3,0x4351b2753df,0x1220a3c6d40aa90e2c88442219541c9280ac6461085c06403401c0a4806c21c331102350600094bec2701cb8140b082a081b211c3800271820015c006301201136d084815207882090015092718836aa280220109a90401115880172c56090cac24e2882864480e803e02020d01054300200041589ec34921d8822108200148582800d2860808914d982401ae120298c5e6400408c80618208408f9c80668723426005164050406091056480090041c4c0b8000444858b9368488a0044800400c4e6492a526470002648a03080146a341012ea00ba8588360a0004800c88538e00088402a308008ca020aa52c480280404f8a5304306030281d200201188600ca002318904101c004a0020512460800000000000),
      (53,21,8,3,0x12dd703303aed3,0x422e41c4824220a4c02c24000080910c0025021788e10816000e8082001066420521006232083f41601a533080608800140500c08e823a685409a00ac04042e443901220c520d020f00800029c016120400a4136741c480182402408888465c0962441044509162286451400908860f2c006c1400088909400041050a80c00031401102d2620002808504370400b0008810e04848212000451063aa260b000a00c0833c588402505301440008001140650520508d1e608180280068322ae3044100024209090384088006801076105080a0002325a0440146000180a85041000148488800141b005a783088480145130a23448511041123481d3108088120120c0095c17364128010043401ca000081782058251822404e113a10101a802c8150b2e2098818050140009830086652c03417e082623004210213304002082b80034084388e42052001844808000121a019286212091c13a2112dd703303aed2),
      (59,16,8,3,0x22b62183e7b92bb,0x90289a08425c82010c61580408200102b15490188220828632816880840528d80c805060bc0008a190224003c8410802c20854dc200880214808000ca18a010aa0b0204438242211010000017418111d0084a8410828087c1920a200221248028829023045020091044113a3002c20089040ec14928246822136344000b346010900800256e0034040030586408c0ba10010700b34028005453120454a50c1700020900005091416487513c000808400100404206781a683808048c093080b098218624028ac00113d045282070038810102909ac20690840446004444009046206046803101158020d040000c24c20490d000c006802c5020483aa1084449804800a02008c031a695173a0202000a002462091000822416005603018084200a40128c80050286c8508cc942000108186042068082004840082601d1400200462a0a8848226018018069d431245047014220100440608080035e8084300807263a0800f1426411082a041022c00110b4641c05084ca2400200a19601a4100191901c4e0012080028980914084a011085094030000e0284d018205000c4586a64803048009010902008729022b62183e7b92ba),
      (61,14,8,3,0x1713e6940a59f23b,0x40028050000c092408048014827b001040004098200000010102a0c0000820000840000144301888460124a2606262076308103004804204236b02b00480002108004040920936230c0610338006482d00a500090200001041100040010250020080400001070400002020040808410010001810100008110000800a53dc253004291808b12203220280002480002101040000242080200000de09807e008400000a080500202011110006232279b08642800308760802801005020040001a80007b41118c0000050302000500209144023c884c840e24607481040a9122911380162014023400e444a244a81040970312381099089e20114482005000206050000018c4416f0000ac00010020500400a00837086000a13086cf226230004444020200500828000010803f00c83d80000200821200001040420000920000a022602246880c4a1006521de52800800044080004040c000400410808100202000010704000010080200520400100044104000020480052805a093000e604301862364824810100084200009006a06b6210210090060408637023230322924031088c061140000108000208000182a040400000020c81000104006f2094009008124818000500a001000000000000000000)]
    apply grid_sieve (-55) 48 12032 288768 256 classes gates (by decide)
    · simp only [gates,List.all_cons,List.all_nil,Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes,List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

private theorem census_cap {b k B K : ℕ} (small : b^3*k^2<3088257489493360278725196965477359217)
    (le : K≤k) (cut : 3088257489493360278725196965477359217 ≤ (B+1)^3*K^2) : b≤B := by
  by_contra! h
  have lower := Nat.mul_le_mul (Nat.pow_le_pow_left (show B+1≤b by omega) 3) (Nat.pow_le_pow_left le 2)
  omega

private def knownCofactors : List ℕ := [17,41,73]

private def accepts (m : ℕ) : Bool :=
  decide ((∀ p ∈ m.primeFactors, p % 8 = 1) → m ∈ knownCofactors)

private theorem small_mem {m : ℕ} (hlo : 17 ≤ m) (hhi : m < 89)
    (hm : ∀ p ∈ m.primeFactors, p % 8 = 1) : m ∈ knownCofactors := by
  have accept : accepts m = true := by
    have chunk17 : ∀ i : Fin 36, accepts (i.val+17) = true := by decide +kernel
    by_cases h : m < 53
    · have he : m - 17 + 17 = m := by omega
      simpa only [he] using chunk17 ⟨m-17, by omega⟩
    have chunk53 : ∀ i : Fin 36, accepts (i.val+53) = true := by decide +kernel
    have he : m - 53 + 53 = m := by omega
    simpa only [he] using chunk53 ⟨m-53, by omega⟩
  have hit : (∀ p ∈ m.primeFactors, p % 8 = 1) → m ∈ knownCofactors :=
    of_decide_eq_true accept
  exact hit hm

theorem cofactorProof : OMA.R_mo_191889_R2_H2_R1.H3 := by
  intro d m x y hd hlo hhi hm xy eqn small
  have choices : m = 17 ∨ m = 41 ∨ m = 73 := by
    simpa only [knownCofactors, List.mem_cons, List.not_mem_nil, or_false] using small_mem hlo hhi hm
  rcases choices with rfl | rfl | rfl
  · exact no_cofactor_seventeen hd xy eqn
  · exact no_cofactor_fortyone (census_cap small (le_refl 41) (by decide)) xy eqn
  · exact no_cofactor_73 (census_cap small (le_refl 73) (by decide)) xy eqn

end OMA.P_mo_191889_R2_H2_R1_H3

theorem OMA.solution : OMA.R_mo_191889_R2_H2_R1.H3 :=
  OMA.P_mo_191889_R2_H2_R1_H3.cofactorProof
