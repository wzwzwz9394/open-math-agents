import OMAReductions.R_oeis_a351871_R3_H1_R1

-- Reduction oeis-a351871.R3.H1.R1.H2.R1 of step oeis-a351871.R3.H1.R1.H2
-- Credit: @PythonProgrammer77

/-!
# A square test, a unitary divisor, and short-period obstructions for A351871

Keep only the first m of the n = m+1 supplied gcds. Writing h for
the omitted gcd, the alignment after the final update is precisely
b*t = s*c + s*q*h² in the prefix coefficients. Thus h is forced.

The 2-by-2 determinant of each numerator matrix is ±q. In the aligned
case, elimination of the affine column gives (b+s)x = (s*h ± 1)y.
But h divides x, so h divides y as well. It even has to be a unitary
divisor of d = gcd(x,y) because (p/h,x/h) is coprime at the last
input (p,x), while y is h plus the sum of those two quotients.

Parity leaves just m = 1,2 mod 3. The first length in each class is
impossible. In particular, for m=2 the three gcds u,v,h must satisfy
v² = u² + (u+1)h². Modulo 8 this forces u ≥ 7. A growth bound now
places both inputs of the v-step below 3v, so both must be v, which
contradicts the gap v ≥ u+4.

The remaining tests take a shorter word, check an exact square and
a unitary divisor, and compare the predecessor against a single pair.
-/

namespace OMA.R_oeis_a351871_R3_H1_R1_H2_R1

open OMA.S_oeis_a351871
open OMA.R_oeis_a351871_R3_H1_R1

theorem invariant (g : ℕ → ℕ) (m : ℕ) (ho : ∀ i < m, Odd (g i)) :
    let (q,a,b,_,r,s,_) := Nat.rec (motive := fun _ => Nat × Nat × Nat × Nat × Nat × Nat × Nat)
      (1,1,0,0,0,1,0) (fun i w =>
        let (q,a,b,c,r,s,t) := w
        let v := g i
        (q*v, r*v, s*v, t*v, a+r, b+s, c+t+q*v*v)) m
    0 < s ∧ 0 < q ∧ (a*s = b*r + q ∨ b*r = a*s + q) ∧
    ((m%3 = 0 ∧ b%2 = 0 ∧ s%2 = 1) ∨
     (m%3 = 1 ∧ b%2 = 1 ∧ s%2 = 1) ∨
     (m%3 = 2 ∧ b%2 = 1 ∧ s%2 = 0)) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    specialize ih fun i hi => ho i (by omega)
    let M := Nat.rec (motive := fun _ => Nat × Nat × Nat × Nat × Nat × Nat × Nat)
      (1,1,0,0,0,1,0) (fun i w =>
        let (q,a,b,c,r,s,t) := w
        let v := g i
        (q*v, r*v, s*v, t*v, a+r, b+s, c+t+q*v*v)) m
    obtain ⟨q,a,b,c,r,s,t,eq⟩ : ∃ q a b c r s t, M=(q,a,b,c,r,s,t) := by
      obtain ⟨q,a,b,c,r,s,t⟩ := M
      exact ⟨q,a,b,c,r,s,t,rfl⟩
    dsimp only [M] at eq
    simp only [eq] at ih ⊢
    obtain ⟨hs,hq,det,par⟩ := ih
    have hg := Nat.odd_iff.mp (ho m (by omega))
    refine ⟨by omega, Nat.mul_pos hq (by omega), ?_, ?_⟩
    · rcases det with h|h
      · right
        have := congrArg (· * g m) h
        grind only
      · left
        have := congrArg (· * g m) h
        grind only
    · rw [Nat.mul_mod, hg, mul_one, Nat.mod_mod]
      omega

theorem last (p x y h d : ℕ) (yx : y ≤ x) (ox : Odd x)
    (prev : p.gcd x = h) (gd : x.gcd y = d)
    (out : y = h + (p+x)/h) (divy : h ∣ y) :
    3 ≤ h ∧ h ∣ d ∧ Nat.Coprime h (x/h) ∧ Nat.Coprime h (d/h) := by
  have hx : h ∣ x := prev ▸ Nat.gcd_dvd_right p x
  have hp : h ∣ p := prev ▸ Nat.gcd_dvd_left p x
  have hd : h ∣ d := gd ▸ Nat.dvd_gcd hx divy
  have oh := Nat.odd_iff.mp (ox.of_dvd_nat hx)
  have hh : 3 ≤ h := by
    by_contra! hc
    have he : h = 1 := by omega
    rw [he, Nat.div_one] at out
    omega
  have cp : Nat.Coprime (p/h) (x/h) := by
    rw [← prev]
    exact Nat.coprime_div_gcd_div_gcd (by rw [prev]; omega)
  rw [Nat.add_div_of_dvd_left hx] at out
  have dv : h ∣ p/h + x/h := (Nat.dvd_add_right (dvd_refl h)).mp (out ▸ divy)
  have co : Nat.Coprime h (x/h) := by
    apply Nat.Coprime.of_dvd_left dv
    simpa [Nat.Coprime] using cp
  refine ⟨hh,hd,co,co.of_dvd_right ?_⟩
  apply Nat.dvd_of_mul_dvd_mul_left (show 0 < h by omega)
  rw [Nat.mul_div_cancel' hd, Nat.mul_div_cancel' hx, ← gd]
  exact Nat.gcd_dvd_left x y


theorem plane (q a b c r s t y z x h : ℕ)
    (hq : 0 < q) (ph : 0 < h) (ox : Odd x) (oy : Odd y)
    (det : a*s = b*r + q ∨ b*r = a*s + q)
    (eq : (b+s)*(t*h) = (s*h)*(c+t+q*h*h))
    (hx : h ∣ x)
    (u : q*h*x = r*h*y+s*h*z+t*h)
    (v : q*h*y = (a+r)*y+(b+s)*z+(c+t+q*h*h)) :
    h ∣ y ∧ b%2 = 1 := by
  have lin : (b+s)*x = s*h*y + y ∨ s*h*y = (b+s)*x + y := by
    have e := congrArg ((b+s) * ·) u
    have f := congrArg ((s*h) * ·) v
    rcases det with d|d
    · right
      apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hq ph)
      have w := congrArg (· * (h*y)) d
      grind only
    · left
      apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hq ph)
      have w := congrArg (· * (h*y)) d
      grind only
  have hh : h ∣ s*h*y := dvd_mul_of_dvd_left (dvd_mul_left h s) _
  have hy : h ∣ (b+s)*x := dvd_mul_of_dvd_right hx _
  have hodd := Nat.odd_iff.mp (ox.of_dvd_nat hx)
  have xp := Nat.odd_iff.mp ox
  have yp := Nat.odd_iff.mp oy
  constructor
  · rcases lin with e|e
    · exact (Nat.dvd_add_right hh).mp (e ▸ hy)
    · exact (Nat.dvd_add_right hy).mp (e ▸ hh)
  · have ub : ((b+s)*x)%2 = (b+s)%2 := by rw [Nat.mul_mod, xp, mul_one, Nat.mod_mod]
    have vb : (s*h*y)%2 = s%2 := by
      rw [Nat.mul_mod, yp, mul_one, Nat.mod_mod, Nat.mul_mod, hodd, mul_one, Nat.mod_mod]
    omega

theorem output (p x y h : ℕ) (prev : p.gcd x = h) (out : y = h + (p+x)/h) :
    h*y = h*h+p+x := by
  have dv : h ∣ p+x := prev ▸ Nat.dvd_add (Nat.gcd_dvd_left p x) (Nat.gcd_dvd_right p x)
  rw [out, Nat.mul_add, Nat.mul_div_cancel' dv, add_assoc]

theorem rigid (q b c s t h : ℕ) (hq : 0 < q) (hs : 0 < s) (ph : 0 < h)
    (eq : (b+s)*(t*h) = (s*h)*(c+t+q*h*h)) :
    b*t = s*c+s*q*(h*h) ∧ h = Nat.sqrt ((b*t-s*c)/(s*q)) := by
  have e : b*t = s*c+s*q*(h*h) := by
    apply Nat.eq_of_mul_eq_mul_right ph
    grind only
  refine ⟨e, ?_⟩
  rw [e, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ (Nat.mul_pos hs hq), Nat.sqrt_eq]

theorem short3 (x y z h : ℕ) (hy : 0 < y) (hh : 3 ≤ h)
    (first : z = x.gcd y + (x+y)/x.gcd y)
    (u : h*x=h*h+y+z) (v : h*y=h*h+z+x) (dv : h ∣ z) (dy : h ∣ y) :
    False := by
  have eq : x = y := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < h+1 by omega)
    rw [add_mul, add_mul, one_mul, one_mul]
    omega
  subst x
  rw [Nat.gcd_self, ← Nat.two_mul, Nat.mul_div_cancel _ hy] at first
  rw [first] at dv
  have bad := Nat.le_of_dvd (show 0 < 2 by decide) ((Nat.dvd_add_right dy).mp dv)
  omega

theorem odd8 (x : ℕ) (o : Odd x) : x*x%8 = 1 := by
  have := Nat.odd_iff.mp o
  rw [Nat.mul_mod]
  have H : x%8=1 ∨ x%8=3 ∨ x%8=5 ∨ x%8=7 := by omega
  rcases H with e|e|e|e <;> rw [e]

theorem small_odd (v x : ℕ) (ox : Odd x) (dv : v ∣ x) (size : x < 3*v) :
    x = v := by
  obtain ⟨k,rfl⟩ := dv
  have ko := Nat.odd_iff.mp (ox.of_dvd_nat (dvd_mul_left k v))
  have kl : k < 3 := by
    by_contra! bad
    have := Nat.mul_le_mul_left v bad
    rw [mul_comm 3] at size
    omega
  rw [show k = 1 by omega,mul_one]

theorem short4 (x y z p d u v h : ℕ)
    (yx : y ≤ x) (dx : d ≤ x) (hd : 3 ≤ d) (hh : 3 ≤ h)
    (ou : Odd u) (ov : Odd v) (oh : Odd h) (op : Odd p) (oz : Odd z)
    (dz : v ∣ z) (dp : v ∣ p)
    (first : d*z = d*d+x+y)
    (second : p = u+(y+z)/u)
    (sec : u*p = u*u+y+z)
    (third : v*x = v*v+z+p)
    (rel : v*v = u*u+(u+1)*(h*h)) : False := by
  have hu : 7 ≤ u := by
    have e := congrArg (· % 8) rel
    simp only [Nat.add_mod (u*u), Nat.mul_mod (u+1), odd8 u ou, odd8 v ov,
      odd8 h oh, mul_one, Nat.mod_mod] at e
    omega
  have gap : u+4 ≤ v := by
    by_contra! bad
    have hp : 9 ≤ h*h := Nat.mul_le_mul hh hh
    have t := Nat.mul_le_mul_left (u+1) hp
    have l := Nat.mul_le_mul (show v ≤ u+3 by omega) (show v ≤ u+3 by omega)
    nlinarith
  have sz : z ≤ x+2 := by
    have := Nat.mul_le_mul_right (x-d) (show 2 ≤ d by omega)
    rw [Nat.mul_sub, Nat.mul_sub] at this
    have l := Nat.mul_le_mul_left d dx
    apply Nat.le_of_mul_le_mul_left _ (show 0 < d by omega)
    rw [first,mul_add]
    omega
  have sp : 7*p ≤ 7*v+2*x+2 := by
    rw [second, mul_add]
    have := Nat.mul_le_mul_right ((y+z)/u) hu
    have := Nat.mul_div_le (y+z) u
    omega
  have sx : x < 2*v := by
    by_contra! bad
    have l := Nat.mul_le_mul_left v bad
    have k := Nat.mul_le_mul_right x (show 11 ≤ v by omega)
    nlinarith
  have ez := small_odd v z oz dz (by omega)
  have ep := small_odd v p op dp (by omega)
  rw [ep,ez] at third
  have ex : x = v+2 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < v by omega)
    rw [third]
    ring
  rw [ep,ez] at sec
  have a := Nat.mul_le_mul_right (v-u-4) hu
  simp only [Nat.mul_sub] at a
  have b := Nat.mul_le_mul_left u gap
  rw [mul_add] at b
  have c := Nat.mul_le_mul_left u (show u ≤ v by omega)
  omega


theorem rows (g : ℕ → ℕ) (n x y : ℕ) (hy : 0 < y)
    (word : ∀ i < n, g i = Nat.gcd (st x y (i+1)).1 (st x y (i+1)).2)
    (ret : st x y (n+1)=(x,y)) :
    let (q,a,b,c,r,s,t) := Nat.rec (motive := fun _ => Nat × Nat × Nat × Nat × Nat × Nat × Nat)
      (1,1,0,0,0,1,0) (fun i w =>
        let (q,a,b,c,r,s,t) := w
        let v := g i
        (q*v, r*v, s*v, t*v, a+r, b+s, c+t+q*v*v)) n
    ∃ z, q*x=a*y+b*z+c ∧ q*y=r*y+s*z+t := by
  let d := Nat.gcd x y
  let z := d+(x+y)/d
  have hz : 0 < z := Nat.add_pos_left (Nat.gcd_pos_of_pos_right x hy) _
  let f := fun i => Nat.gcd (st y z i).1 (st y z i).2
  have same (i : Nat) : st y z i = st x y (i+1) := restart x y i
  let M := fun (F : ℕ → ℕ) (k : ℕ) => Nat.rec (motive := fun _ => Nat × Nat × Nat × Nat × Nat × Nat × Nat)
      (1,1,0,0,0,1,0) (fun i w =>
        let (q,a,b,c,r,s,t) := w
        let v := F i
        (q*v, r*v, s*v, t*v, a+r, b+s, c+t+q*v*v)) k
  have aux : ∀ k ≤ n, M g k = M f k := by
    intro k
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih =>
      intro hk
      have hk' : g k=f k := by rw [word k hk]; unfold f; rw [same]
      specialize ih (by omega)
      dsimp only [M] at ih ⊢
      simp only [ih, hk']
  have eq := aux n le_rfl
  dsimp only [M,f] at eq
  rw [eq]
  have e := affine_tail y z n hy hz
  rw [same n,ret] at e
  simp only at e
  exact ⟨z,e.2.2.2.2.2⟩

theorem lengths (g : ℕ → ℕ) (m x y d : ℕ)
    (yx : y ≤ x) (ox : Odd x) (oy : Odd y) (gd : x.gcd y = d)
    (word : ∀ i < m+1, g i = Nat.gcd (st x y (i+1)).1 (st x y (i+1)).2)
    (ret : st x y (m+1+1) = (x,y))
    (hh : 3 ≤ g m) (hd : 3 ≤ d)
    (par : m%3 ≠ 0)
    (rig : (m = 1 → g 0 = g m) ∧
      (m = 2 → g 1*g 1 = g 0*g 0+(g 0+1)*(g m*g m))) :
    4 ≤ m := by
  let T := term x y
  have ot := OMA.R_oeis_a351871_R3.term_odd ox oy
  have hy : 0 < y := Nat.pos_of_ne_zero (by have := Nat.odd_iff.mp oy; omega)
  have k (i : ℕ) (hi : i < m+1) : (T (i+1)).gcd (T (i+2)) = g i := (word i hi).symm
  have E (i : ℕ) (hi : i < m+1) :
      T (i+3) = g i + (T (i+1)+T (i+2))/g i := by rw [← k i hi]; rfl
  have C (i : ℕ) (hi : i < m+1) := output _ _ _ _ (k i hi) (E i hi)
  have fx : T (m+1+1) = x := congrArg Prod.fst ret
  have fy : T (m+1+1+1) = y := congrArg Prod.snd ret
  have f1 : T 1 = y := rfl
  have t2 : T 2 = x.gcd y + (x+y)/x.gcd y := rfl
  by_contra! bad
  rcases (show m=1 ∨ m=2 by omega) with e|e
  · subst m
    have u := C 0 (by decide)
    have v := C 1 (by decide)
    have a := k 0 (by decide)
    change T 3 = x at fx
    change T 4 = y at fy
    change g 0*(T 3)=g 0*g 0+T 1+T 2 at u
    change g 1*(T 4)=g 1*g 1+T 2+T 3 at v
    change Nat.gcd (T 1) (T 2)=g 0 at a
    rw [fx,f1,rig.1 rfl] at u
    rw [fy,fx] at v
    rw [f1,rig.1 rfl] at a
    exact short3 x y _ _ hy hh t2 u v (a ▸ Nat.gcd_dvd_right y (T 2)) (a ▸ Nat.gcd_dvd_left y (T 2))
  · subst m
    have u := C 0 (by decide)
    have v := C 1 (by decide)
    have a := k 1 (by decide)
    have e := E 0 (by decide)
    change T 4 = x at fx
    change g 0*(T 3)=g 0*g 0+T 1+T 2 at u
    change g 1*(T 4)=g 1*g 1+T 2+T 3 at v
    change T 3=g 0+(T 1+T 2)/g 0 at e
    change Nat.gcd (T 2) (T 3)=g 1 at a
    rw [fx] at v
    rw [f1] at u e
    have odd (i : ℕ) (hi : i < 2+1) : Odd (g i) :=
      (ot (i+1)).of_dvd_nat ((k i hi) ▸ Nat.gcd_dvd_left (T (i+1)) (T (i+2)))
    have dx : d ≤ x := Nat.le_of_dvd (by omega) (gd ▸ Nat.gcd_dvd_left x y)
    exact short4 x y (T 2) (T 3) d _ _ _ yx dx hd hh
      (odd 0 (by decide)) (odd 1 (by decide)) (odd 2 (by decide)) (ot 3) (ot 2)
      (a ▸ Nat.gcd_dvd_left (T 2) (T 3)) (a ▸ Nat.gcd_dvd_right (T 2) (T 3))
      (output x y _ d gd (by rw [← gd];exact t2)) e u v (rig.2 rfl)

theorem early (g : ℕ → ℕ) (m : ℕ) (hp : ∀ i < m, 0 < g i) :
    let (q,_,b,c,_,s,t) := Nat.rec (motive := fun _ => Nat × Nat × Nat × Nat × Nat × Nat × Nat)
      (1,1,0,0,0,1,0) (fun i w =>
        let (q,a,b,c,r,s,t) := w
        let v := g i
        (q*v, r*v, s*v, t*v, a+r, b+s, c+t+q*v*v)) m
    b*t=s*c+s*q*(g m*g m) →
    (m = 1 → g 0 = g m) ∧
    (m = 2 → g 1*g 1 = g 0*g 0+(g 0+1)*(g m*g m)) := by
  intro H
  constructor
  · rintro rfl
    have hg := hp 0 (by decide)
    norm_num at H
    have e : g 0*g 0=g 1*g 1 := by
      apply Nat.eq_of_mul_eq_mul_left hg
      grind only
    nlinarith
  · rintro rfl
    have hg := Nat.mul_pos (hp 0 (by decide)) (hp 1 (by decide))
    rw [show (2:ℕ) = Nat.succ (Nat.succ 0) from rfl] at H
    dsimp only at H
    norm_num at H
    apply Nat.eq_of_mul_eq_mul_left hg
    grind only

def H1 : Prop :=
  ∀ m : Nat, 4 ≤ m → m%3 = 1 → ∀ g : Nat → Nat,
    (∀ i < m, 0 < g i ∧ g i ≤ 256^(2^(m+2)*3)*3^(i+1)) →
    (∀ i < m, Odd (g i)) →
    let (q,a,b,c,r,s,t) := Nat.rec (motive := fun _ => Nat × Nat × Nat × Nat × Nat × Nat × Nat)
      (1,1,0,0,0,1,0) (fun i w =>
        let (q,a,b,c,r,s,t) := w
        let v := g i
        (q*v, r*v, s*v, t*v, a+r, b+s, c+t+q*v*v)) m
    let h := Nat.sqrt ((b*t-s*c)/(s*q))
    3 ≤ h → Odd h → h ≤ 256^(2^(m+2)*3)*3^(m+1) →
    b*t=s*c+s*q*(h*h) →
    let k := (b+s)*(q*h)
    let l := (b+s)*(r*h)+s*h*(q*h)-s*h*(a+r)
    let j := Nat.gcd k l
    let d := ((b+s)*(k+l)+(c+t+q*h*h)*j)/(q*h*k-((a+r)*k+(b+s)*j))
    let x := l*d/j
    let y := k*d/j
    0 < d → x ≤ 256^(2^(m+2)*3) → y ≤ x → Odd x → Odd y → Nat.gcd x y = d →
    h ∣ d → Nat.Coprime h (d/h) → Nat.Coprime h (x/h) →
    (∀ i < m, g i = Nat.gcd (st x y (i+1)).1 (st x y (i+1)).2) →
    Nat.gcd (h*y-(h*h+x)) x = h →
    st x y (m+1) ≠ (h*y-(h*h+x),x)

def H2 : Prop :=
  ∀ m : Nat, 5 ≤ m → m%3 = 2 → ∀ g : Nat → Nat,
    (∀ i < m, 0 < g i ∧ g i ≤ 256^(2^(m+2)*3)*3^(i+1)) →
    (∀ i < m, Odd (g i)) →
    let (q,a,b,c,r,s,t) := Nat.rec (motive := fun _ => Nat × Nat × Nat × Nat × Nat × Nat × Nat)
      (1,1,0,0,0,1,0) (fun i w =>
        let (q,a,b,c,r,s,t) := w
        let v := g i
        (q*v, r*v, s*v, t*v, a+r, b+s, c+t+q*v*v)) m
    let h := Nat.sqrt ((b*t-s*c)/(s*q))
    3 ≤ h → Odd h → h ≤ 256^(2^(m+2)*3)*3^(m+1) →
    b*t=s*c+s*q*(h*h) →
    let k := (b+s)*(q*h)
    let l := (b+s)*(r*h)+s*h*(q*h)-s*h*(a+r)
    let j := Nat.gcd k l
    let d := ((b+s)*(k+l)+(c+t+q*h*h)*j)/(q*h*k-((a+r)*k+(b+s)*j))
    let x := l*d/j
    let y := k*d/j
    0 < d → x ≤ 256^(2^(m+2)*3) → y ≤ x → Odd x → Odd y → Nat.gcd x y = d →
    h ∣ d → Nat.Coprime h (d/h) → Nat.Coprime h (x/h) →
    (∀ i < m, g i = Nat.gcd (st x y (i+1)).1 (st x y (i+1)).2) →
    Nat.gcd (h*y-(h*h+x)) x = h →
    st x y (m+1) ≠ (h*y-(h*h+x),x)

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → OMA.R_oeis_a351871_R3_H1_R1.H2 := by
  intro one two n hn g bound
  obtain _|m := n
  · omega
  let M := Nat.rec (motive := fun _ => Nat × Nat × Nat × Nat × Nat × Nat × Nat)
      (1,1,0,0,0,1,0) (fun i w =>
        let (q,a,b,c,r,s,t) := w
        let v := g i
        (q*v, r*v, s*v, t*v, a+r, b+s, c+t+q*v*v)) m
  obtain ⟨q,a,b,c,r,s,t,eq⟩ : ∃ q a b c r s t, M=(q,a,b,c,r,s,t) := by
    obtain ⟨q,a,b,c,r,s,t⟩ := M
    exact ⟨q,a,b,c,r,s,t,rfl⟩
  dsimp only [M] at eq
  simp only [eq]
  let h := g m
  let k := (b+s)*(q*h)
  let l := (b+s)*(r*h)+s*h*(q*h)-s*h*(a+r)
  let j := Nat.gcd k l
  let d := ((b+s)*(k+l)+(c+t+q*h*h)*j)/(q*h*k-((a+r)*k+(b+s)*j))
  let x := l*d/j
  let y := k*d/j
  change (b+s)*(t*h)=s*h*(c+t+q*h*h) →
    0 < d → x ≤ 256^(2^(m+2)*3) → y ≤ x → Odd x → Odd y → Nat.gcd x y = d →
    (∀ i < m+1, g i = Nat.gcd (st x y (i+1)).1 (st x y (i+1)).2) →
    st x y (m+1+1) ≠ (x,y)
  intro aligned hd xb yx ox oy gd word ret
  have hy : 0 < y := by have := Nat.odd_iff.mp oy; exact Nat.pos_of_ne_zero (by intro hz; rw [hz] at this; contradiction)
  have og (i : ℕ) (hi : i < m+1) : Odd (g i) := by
    rw [word i hi]
    exact (OMA.R_oeis_a351871_R3.term_odd ox oy (i+1)).of_dvd_nat (Nat.gcd_dvd_left _ _)
  have po := fun i (hi : i < m) => og i (by omega)
  have pb := fun i (hi : i < m) => bound i (by omega)
  have inv := invariant g m po
  have row := rows g (m+1) x y hy word ret
  have ri := early g m (fun i hi => (pb i hi).1)
  simp only [eq] at inv row ri
  obtain ⟨hs,hq,det,par⟩ := inv
  obtain ⟨z,u,v⟩ := row
  let p := (st x y (m+1)).1
  have ex : (st x y (m+1)).2 = x := congrArg Prod.fst ret
  have prev : Nat.gcd p x = h := by
    rw [← ex]
    exact (word m (by omega)).symm
  have out : y = h+(p+x)/h := by
    have e : y = Nat.gcd p (st x y (m+1)).2 + (p+(st x y (m+1)).2)/Nat.gcd p (st x y (m+1)).2 :=
      (congrArg Prod.snd ret).symm
    rw [ex,prev] at e
    exact e
  have dv : h ∣ x := prev ▸ Nat.gcd_dvd_right p x
  obtain ⟨ph,bh⟩ := bound m (by omega)
  obtain ⟨dy,parity⟩ := plane q a b c r s t y z x h hq ph ox oy det aligned dv u v
  obtain ⟨hh,divd,cx,cd⟩ := last p x y h d yx ox prev gd out dy
  obtain ⟨sq,root⟩ := rigid q b c s t h hq hs ph aligned
  have len := lengths g m x y d yx ox oy gd word ret hh
    (le_trans hh (Nat.le_of_dvd hd divd)) (by omega) (ri sq)
  have pe : h*y-(h*h+x)=p := by have := output p x y h prev out; omega
  have stop : st x y (m+1) = (h*y-(h*h+x),x) := by rw [pe]; exact Prod.ext rfl ex
  have cp : Nat.gcd (h*y-(h*h+x)) x = h := by rw [pe,prev]
  have pw := fun i (hi : i < m) => word i (by omega)
  have oh := og m (by omega)
  rcases (show m%3 = 1 ∨ m%3 = 2 by omega) with i|i
  · have bad := one m len i g pb po
    simp only [eq,← root] at bad
    exact bad hh oh bh sq hd xb yx ox oy gd divd cd cx pw cp stop
  · have bad := two m (by omega) i g pb po
    simp only [eq,← root] at bad
    exact bad hh oh bh sq hd xb yx ox oy gd divd cd cx pw cp stop

end OMA.R_oeis_a351871_R3_H1_R1_H2_R1
