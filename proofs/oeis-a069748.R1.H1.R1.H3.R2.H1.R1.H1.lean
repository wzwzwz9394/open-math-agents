import OMAReductions.R_oeis_a069748_R1_H1_R1_H3_R2_H1_R1

-- Step oeis-a069748.R1.H1.R1.H3.R2.H1.R1.H1: hypothesis H1 of reduction oeis-a069748.R1.H1.R1.H3.R2.H1.R1
-- Credit: @amp2600
-- H1 := ∀ g u : ℕ, 17≤g →     (∀ d < g, u/10^d%10=0 ∨ u/10^d%10=2 ∨ u/10^d%10=9) →     u/10^(g-2)%100=92 →     let n := 7+10^g*u     ((Nat.digits 10 n).length-4*g,u%10^15,u/10^g%10^15) ∈       ([(11,292292,2908401610480),(11,292292,202908401610480),       (11,292292,922908401610480),(21,29202920292,809414908981480),       (25,2922920292292,323235013610480),(25,2922920292292,545455013610480),       (26,292292,922908401610480)] : List (ℕ × ℕ × ℕ)) →     (Nat.digits 10 n).reverse = Nat.digits 10 n →     (Nat.digits 10 (n^3)).reverse ≠ Nat.digits 10 (n^3)

open Finset
open OMA.R_oeis_a069748_R1_H1_R1_H3_R2 OMA.R_oeis_a069748_R1_H1_R1_H3_R2_H1_R1

private def scan (n r : ℕ) :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i a => 10*a+n/10^i%10) r
private lemma rz : ∀ n, scan n 0 = 0 := fun _ => rfl
private lemma rs : ∀ n i, scan n (i+1) = 10*scan n i+n/10^i%10 := fun _ _ => rfl

-- State = quadratic carry, signed discrepancy scaled by 10^15,
-- number of middle digits still prescribed, low digits determining them.
private abbrev St := ℕ × ℤ × ℕ × ℕ
private def P : ℤ := 1000000000000000
private def tag (r b : ℕ) := if r=0 then 0 else b
private def choices (r b : ℕ) : List ℕ :=
  if r=0 then [0,2,9] else [b/10^(r-1)%10]
private def pool : List St := [
  (0,0,0,0),
  (4,40000000000000000,0,0),
  (29,-106000000000000000,0,0),
  (30,-96000000000000000,0,0),
  (33,-66000000000000000,0,0),
  (42,24000000000000000,0,0),
  (135,63000000000000000,0,0),
  (135,63000000000000000,11,922908401610480),
  (302,10400000000000000,1,323235013610480),
  (302,10400000000000000,1,545455013610480),
  (302,10400000000000000,1,809414908981480),
  (1852,-36560000000000000,2,809414908981480),
  (1853,-26560000000000000,2,323235013610480),
  (1853,-26560000000000000,2,545455013610480),
  (17936,-22456000000000000,3,809414908981480),
  (17943,-51456000000000000,3,323235013610480),
  (17943,-51456000000000000,3,545455013610480),
  (179222,73054400000000000,4,809414908981480),
  (179436,54854400000000000,4,323235013610480),
  (179436,54854400000000000,4,545455013610480),
  (1791046,-90294560000000000,5,809414908981480),
  (1794220,60785440000000000,5,323235013610480),
  (1794220,60785440000000000,5,545455013610480),
  (17909140,-111329456000000000,6,809414908981480),
  (17941318,-82121456000000000,6,323235013610480),
  (17941318,-82121456000000000,6,545455013610480),
  (179412739,-52312145600000000,7,323235013610480),
  (179412739,-52312145600000000,7,545455013610480),
  (1794127245,68785440000000,8,323235013610480),
  (1794127245,68785440000000,8,545455013610480),
  (17941272451,10006878544000000,9,323235013610480),
  (17941272455,50006878544000000,9,545455013610480),
  (179412723784,17500687854400000,10,323235013610480),
  (179412723817,-48499312145600000,10,545455013610480)]

private def starts : List (ℕ × ℕ × ℕ) := [(11,292292,2908401610480),(11,292292,202908401610480),(11,292292,922908401610480),(21,29202920292,809414908981480),(25,2922920292292,323235013610480),(25,2922920292292,545455013610480),(26,292292,922908401610480)]
private def poly (a b : ℕ) := 147*b+135+21*a^2
private def diff (t b l : ℕ) : ℤ := 63*(10:ℤ)^t+147*scan b t-100*scan l t
private def first (a b : ℕ) : ℤ :=
  P*diff 15 b (poly a b)+210*(scan a 15:ℤ)^2

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private lemma initial : ∀ z ∈ starts,
    let d := z.1
    let a := z.2.1
    let b := z.2.2
    1 ≤ d ∧ d ≤ 26 ∧ a%10=2 ∧ a%1000=292 ∧
    122*10^15 ≤ 420*scan a 15 ∧ 420*scan a 15 ≤ 123*10^15 ∧
    (poly a b/10^15,first a b,d-15,tag (d-15) b) ∈ pool := by
  decide +kernel

private def nextErr (e : ℤ) (y z : ℕ) : ℤ :=
  10*e+P*(147*(y:ℤ)-100*z)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
private lemma transition : ∀ st ∈ pool, ∀ i ∈ ([0,2,9] : List ℕ),
    ∀ y ∈ choices st.2.2.1 st.2.2.2,
    let h := st.1
    let e := st.2.1
    let r := st.2.2.1
    let b := st.2.2.2
    let v := nextErr e y ((h+147*y+84*i)%10)
    (-282*P ≤ v+123*i*P) → v+122*i*P < 100*P →
    i = 0 ∧ ((h+147*y)/10,v,r-1,tag (r-1) b) ∈ pool := by
  decide +kernel

private lemma updateErr {w s D i y z e : ℤ} (hw : 20000 ≤ w) (hi : 0 ≤ i) (hi' : i ≤ 9)
    (hs : 122*w ≤ 420*s) (hs' : 420*s ≤ 123*w)
    (inv : P*(D*w+210*s^2) = e*w)
    (lo : (10*D+147*y-100*z)*(10*w)+210*(10*s+i)^2 < 100*(10*w))
    (up : 0 < (10*D+147*y-100*z+157)*(10*w)+210*(10*s+i+1)^2) :
    let v := 10*e+P*(147*y-100*z)
    (-282*P ≤ v+123*i*P ∧ v+122*i*P < 100*P) ∧
    (i=0 → P*((10*D+147*y-100*z)*(10*w)+210*(10*s+i)^2) = v*(10*w)) := by
  intro v
  have hp : 0<P := by decide
  have eq : P*((10*D+147*y-100*z)*(10*w)+210*(10*s+i)^2) =
      v*(10*w)+P*(4200*s*i+210*i^2) := by
    unfold v
    linear_combination 100*inv
  have cut : 210*(i+1)^2 ≤ 20*w := by nlinarith
  have pos : 0<10*w := by omega
  refine ⟨⟨?_,?_⟩,?_⟩
  · apply (mul_le_mul_iff_left₀ pos).mp
    linarith only [eq,mul_lt_mul_of_pos_left up hp,
      mul_le_mul_of_nonneg_left cut hp.le,
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs' (by omega : 0 ≤ i+1)) hp.le]
  · apply (mul_lt_mul_iff_left₀ pos).mp
    linarith only [eq,mul_lt_mul_of_pos_left lo hp,
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs hi) hp.le,
      mul_nonneg hp.le (sq_nonneg i)]
  · intro h
    simpa [h] using eq

-- The parent's tight bound with one fewer spare digit and tenfold error.
private lemma near {m p w A B s a b : ℕ} (hw : 0 < w) (hm : 10*w ≤ m) (h : p=m*w)
    (hl : s*p ≤ A*w) (hu : (A+1)*w ≤ (s+1)*p) (hp : A < p)
    (ha : 10*a = 7*(m*p) + 10*A) (hb : 1000*b = 343*(m*p) + 1000*B)
    (lo : a^3 < (b+1)*(m*p)^2) (hi : b*(m*p)^2 < (a+1)^3) :
    147*A*w+210*s^2 < (100*B+100)*w ∧
    100*B*w < (147*(A+1)+10)*w+210*(s+1)^2 := by
  obtain ⟨x,y⟩ := unpack ha hb lo hi
  have u := Nat.mul_le_mul_right (m^2) (Nat.pow_le_pow_left hl 2)
  have v := Nat.mul_le_mul_right (m^2) (Nat.pow_le_pow_left hu 2)
  have z := Nat.mul_le_mul_right w (Nat.pow_le_pow_left (show A+1 ≤ p from hp) 3)
  have k := Nat.mul_le_mul_right (m^3*w^3) hm
  have l := Nat.mul_lt_mul_of_pos_right x hw
  have r := Nat.mul_lt_mul_of_pos_right y hw
  subst p
  constructor
  · apply Nat.lt_of_mul_lt_mul_right (a := (m*(m*w))^2)
    linarith only [l,u,Nat.zero_le (A^3*w)]
  · apply Nat.lt_of_mul_lt_mul_right (a := (m*(m*w))^2)
    linarith only [r,v,z,k]

-- The transported window and carry 135 follow the proof of joint in #382014.
private lemma ranges {g u v N : ℕ} (hg : 17 ≤ g) (hu : u%1000=292)
    (hv : v=147*u+10^g*(21*u^2+10^g*u^3))
    (pal : (Nat.digits 10 (7+10^g*u)).reverse = Nat.digits 10 (7+10^g*u))
    (cp : (Nat.digits 10 ((7+10^g*u)^3)).reverse = Nat.digits 10 ((7+10^g*u)^3))
    (len : (Nat.digits 10 (7+10^g*u)).length=N)
    (cl : (Nat.digits 10 ((7+10^g*u)^3)).length=3*N) (hN : 4*g ≤ N) :
    147*(u%10^g)/10^g=135 ∧
    ∀ t < g,
      diff t (u/10^g) (v/10^g)*(10:ℤ)^t+210*(scan u t:ℤ)^2 < 100*(10:ℤ)^t ∧
      0 < (diff t (u/10^g) (v/10^g)+157)*(10:ℤ)^t+210*((scan u t:ℤ)+1)^2 := by
  have h6 : 6 ≤ g := by omega
  have ht : (7+10^g*u)^3=343+10^g*v := by rw [hv]; ring
  have win := fun (r : ℕ) (h : g+r≤N) =>
    transported_window rz rs h6 ht pal cp len cl h
  have h2 : u%10=2 := by omega
  have bnd := fun (r : ℕ) (hr : 0<r) (e : r ≤ g) =>
    linear_difference rz rs h6 hr e (Or.inr h2) (win r (by omega))
  obtain ⟨_,state⟩ := propagate_state rz rs hv (le_refl g) bnd
  obtain ⟨_,_,_,h3,h4⟩ := force_four rz rs h6 hv h2 (bnd 4 (by decide) (by omega))
  have late := quadratic_difference rz rs h6 h3 h4 (win (g+3) (by omega))
  have hc := (quadratic_digits rz rs h6 hv hu state late).1
  have he : 147*scan u g = 100*scan v g + 63 := by
    rw [hc] at state
    simp at state
    omega
  refine ⟨hc,?_⟩
  intro t tg
  obtain ⟨a,b,ha,hb,lo,hi⟩ := win (g+t) (by omega)
  obtain ⟨lower,upper⟩ := reader_top rz rs u (g+t) t (by omega)
  have hm : 10*10^t ≤ (10:ℕ)^g := by
    rw [mul_comm,← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have pair := near (by positivity) hm (pow_add 10 g t) lower upper
    (reader_bound rz rs u (g+t)) ha hb lo hi
  rw [reader_split rz rs u g t,reader_split rz rs v g t] at pair
  have ec := congrArg (fun x => x*(10^t)^2) he
  have h1 := Int.ofNat_lt.mpr pair.1
  have h2' := Int.ofNat_lt.mpr pair.2
  have h3' := congrArg (fun x : ℕ => (x:ℤ)) ec
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] at h1 h2' h3'
  unfold diff
  constructor <;> linarith only [h1,h2',h3']

private lemma reflected {g u N : ℕ} (hg : 17 ≤ g)
    (digits : ∀ d < g, u/10^d%10=0 ∨ u/10^d%10=2 ∨ u/10^d%10=9)
    (pal : (Nat.digits 10 (7+10^g*u)).reverse = Nat.digits 10 (7+10^g*u))
    (len : (Nat.digits 10 (7+10^g*u)).length=N) (hn : 4*g ≤ N)
    (hd : N-4*g ≤ 26) (t : ℕ) (ht : 15 ≤ t) (htg : t<g) :
    let r := N-4*g-t
    u/10^g/10^t%10 ∈ choices r (tag r (u/10^g%10^15)) := by
  intro r
  let n := 7+10^g*u
  have at_digit (i : ℕ) : u/10^g/10^i%10 = n/10^(2*g+i)%10 := by
    unfold n
    rw [show 2*g+i=g+(g+i) by omega,after_gap (by omega) u,pow_add,Nat.div_div_eq_div_mul]
  rw [at_digit t,digit_reflect pal len (by omega : 2*g+t<N)]
  by_cases h : r=0
  · let x := N-1-(2*g+t)-g
    have hx : x<g := by unfold r at h; unfold x; omega
    rw [show N-1-(2*g+t)=g+x by unfold x; omega,after_gap (by omega) u]
    simpa [choices,h] using digits x hx
  · have hr : r-1 < 15 := by unfold r; omega
    rw [show N-1-(2*g+t)=2*g+(r-1) by unfold r at *; omega,← at_digit]
    simp only [choices,tag,if_neg h,List.mem_singleton]
    rw [← Nat.mod_mul_right_div_self (u/10^g%10^15) (10^(r-1)) 10,
      Nat.mod_mod_of_dvd _ (by rw [← pow_succ]; exact pow_dvd_pow 10 hr),
      Nat.mod_mul_right_div_self]

private lemma addDigit (x t : ℕ) :
    x%10^(t+1) = x%10^t+10^t*(x/10^t%10) := by rw [pow_succ,Nat.mod_mul]

private lemma digitPoly {a b i y t : ℕ} (ht : 15 ≤ t) (ha : a%10=2) :
    poly (a+10^t*i) (b+10^t*y)/10^t%10 =
    (poly a b/10^t+147*y+84*i)%10 := by
  have h : poly (a+10^t*i) (b+10^t*y) =
      poly a b+10^t*(147*y+42*a*i+21*10^t*i^2) := by unfold poly; ring
  have he : 10^t%10 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self _ (by omega : t≠0))
  rw [h,Nat.add_mul_div_left _ _ (by positivity)]
  simp only [Nat.add_mod,Nat.mul_mod,he,ha,mul_zero,zero_mul,Nat.zero_mod,add_zero,Nat.mod_mod]
  norm_num [Nat.add_mod,Nat.mul_mod]
  omega

private lemma nextCarry (a b t y : ℕ) :
    poly a (b+10^t*y)/10^(t+1) = (poly a b/10^t+147*y)/10 := by
  rw [show poly a (b+10^t*y)=poly a b+10^t*(147*y) by unfold poly; ring,
    pow_succ,← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by positivity)]

private def ready (d u j l t : ℕ) : Prop :=
  u%10^t=u%10^15 ∧
  122*(10:ℤ)^t ≤ 420*scan u t ∧ 420*(scan u t:ℤ) ≤ 123*(10:ℤ)^t ∧
  ∃ e : ℤ, (poly (u%10^t) (j%10^t)/10^t,e,d-t,tag (d-t) (j%10^15)) ∈ pool ∧
    P*(diff t j l*(10:ℤ)^t+210*(scan u t:ℤ)^2)=e*(10:ℤ)^t

private lemma initReady {d u j l : ℕ} (h : (d,u%10^15,j%10^15) ∈ starts)
    (hl : l%10^15=poly (u%10^15) (j%10^15)%10^15) : ready d u j l 15 := by
  obtain ⟨_,_,_,_,hs,hs',st⟩ := initial _ h
  dsimp only at hs hs' st
  rw [reader_mod rz rs] at hs hs'
  refine ⟨rfl,by exact_mod_cast hs,by exact_mod_cast hs',_,st,?_⟩
  have eq : scan l 15 = scan (poly (u%10^15) (j%10^15)) 15 := by
    rw [← reader_mod rz rs l,hl,reader_mod rz rs]
  unfold first diff
  rw [eq,reader_mod rz rs j,reader_mod rz rs u]
  change P*(_*P+_) = _*P
  ring

private lemma tick {d u j l t : ℕ} (ht : 15 ≤ t) (ha : u%10^15%10=2)
    (hi : u/10^t%10 ∈ [0,2,9])
    (hy : j/10^t%10 ∈ choices (d-t) (tag (d-t) (j%10^15)))
    (hl : l%10^(t+1)=poly (u%10^(t+1)) (j%10^(t+1))%10^(t+1))
    (hlo : diff (t+1) j l*(10:ℤ)^(t+1)+210*(scan u (t+1):ℤ)^2 < 100*(10:ℤ)^(t+1))
    (hup : 0 < (diff (t+1) j l+157)*(10:ℤ)^(t+1)+210*((scan u (t+1):ℤ)+1)^2)
    (prev : ready d u j l t) : ready d u j l (t+1) := by
  obtain ⟨aa,hs,hs',e,st,inv⟩ := prev
  let i := u/10^t%10
  let y := j/10^t%10
  let z := l/10^t%10
  have he : z = (poly (u%10^t) (j%10^t)/10^t+147*y+84*i)%10 := by
    unfold z
    rw [← Nat.mod_mul_right_div_self l (10^t) 10,← pow_succ,hl,addDigit u,addDigit j]
    rw [pow_succ,Nat.mod_mul_right_div_self]
    exact digitPoly ht (by rw [aa]; exact ha)
  have ed : diff (t+1) j l = 10*diff t j l+147*y-100*z := by
    unfold diff y z
    rw [rs,rs,pow_succ]
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    ring
  have es : (scan u (t+1):ℤ) = 10*scan u t+i := by
    rw [rs]
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,i]
  have hw : (20000:ℤ) ≤ 10^t := by
    exact le_trans (by decide : (20000:ℤ) ≤ 10^15) (pow_le_pow_right₀ (by decide) ht)
  have ep : (10:ℤ)^(t+1)=10*10^t := by rw [pow_succ,mul_comm]
  rw [ed,es,ep] at hlo hup
  obtain ⟨⟨low,high⟩,eq⟩ := updateErr hw (by positivity : 0 ≤ (i:ℤ))
    (by unfold i; omega) hs hs' inv hlo hup
  have next := transition _ st _ hi _ hy
  dsimp only at next
  rw [← he] at next
  obtain ⟨zero,mem⟩ := next low high
  change i=0 at zero
  have au : u%10^(t+1)=u%10^t := by rw [addDigit]; change _+_*i=_; simp [zero]
  have es' : (scan u (t+1):ℤ)=10*scan u t := by simp [es,zero]
  refine ⟨au.trans aa,?_,?_,nextErr e y z,?_,?_⟩
  · rw [es',ep]; linarith only [hs]
  · rw [es',ep]; linarith only [hs']
  · rw [au,addDigit j,nextCarry,show d-(t+1)=d-t-1 by omega]
    by_cases h : d-t=0
    · simpa only [tag,h,if_true,Nat.zero_sub] using mem
    · simpa only [tag,if_neg h] using mem
  · rw [ed,es,ep]
    exact eq (by simp [zero])

theorem OMA.solution : OMA.R_oeis_a069748_R1_H1_R1_H3_R2_H1_R1.H1 := by
  intro g u hg digits last n cases7 pal cp
  let N := (Nat.digits 10 n).length
  let d := N-4*g
  let v := 147*u+10^g*(21*u^2+10^g*u^3)
  change (d,u%10^15,u/10^g%10^15) ∈ starts at cases7
  obtain ⟨hd,hd',ha,hu,_⟩ := initial _ cases7
  dsimp only at hd hd' ha hu
  have hn : 4*g ≤ N := by unfold d at hd; omega
  have end7 : n%10=7 := by
    have hz : 10^g%10=0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self _ (by omega : g≠0))
    unfold n
    rw [Nat.add_mod,Nat.mul_mod,hz]
    simp
  have cl := width end7 pal
  have len : (Nat.digits 10 (7+10^g*u)).length=N := rfl
  obtain ⟨hc,ranges'⟩ := ranges (v:=v) hg (by omega) rfl pal cp len cl hn
  have run : ∀ t, 15 ≤ t → t<g → ready d u (u/10^g) (v/10^g) t := by
    intro t ht
    induction t,ht using Nat.le_induction with
    | base =>
      intro _
      exact initReady cases7 (offset (by omega) (v:=v) rfl hc)
    | succ t ht ih =>
      intro f
      exact tick ht ha (by simpa using digits t (by omega))
        (reflected hg digits pal len hn hd' t ht (by omega))
        (offset (by omega) (v:=v) rfl hc)
        (ranges' _ f).1 (ranges' _ f).2 (ih (by omega))
  have k := (run (g-1) (by omega) (by omega)).1
  have h : u%10^(g-1) < 10^(g-2) := by
    rw [k]
    exact (Nat.mod_lt _ (by positivity : 0<10^15)).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))
  have z : u/10^(g-2)%10=0 := by
    rw [← Nat.mod_mul_right_div_self,← pow_succ,show g-2+1=g-1 by omega]
    exact Nat.div_eq_of_lt h
  omega
