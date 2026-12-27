import OMAReductions.R_oeis_a233592_R3_H2_R1_H1_R1
-- Step oeis-a233592.R3.H2.R1.H1.R1.H1
-- Credit: @SNHazelMak

namespace A233592EvenPair
open OMA.S_oeis_a233592 Sykora A233592Astra

def scan (k q : ℕ) : ℕ → (ℤ × ℤ × ℤ) × Finset ℤ :=
  Nat.rec (motive:=fun _ => (ℤ × ℤ × ℤ) × Finset ℤ) ((1,0,-(k:ℤ)),∅)
    (fun _ T =>
      let P := T.1
      let m : ℤ := Nat.findGreatest (fun t : ℕ => P.1*(t:ℤ)^2+P.2.1*t+P.2.2 ≤ 0) q
      if P.1*((q:ℤ)+1)^2+P.2.1*((q:ℤ)+1)+P.2.2 ≤ 0 then T else
        ((-(m*(m*P.1)+m*P.2.1+(m*P.2.2)/m), -(2*m*(m*P.1)+m*P.2.1), -m*(m*P.1)),
         if m < (q:ℤ) then (if m ∈ T.2 then T.2.erase m else insert m T.2) else T.2))

variable {k q : ℕ}

lemma bounds (hk : 1 ≤ k) (hs : ¬IsSquare k) (i : ℕ) :
    (b k i:ℝ) < r k i ∧ r k i < (b k i:ℝ)+1 :=
  ⟨lt_of_le_of_ne (Int.floor_le _) ((orbit hk hs i).1.ne_int _).symm, Int.lt_floor_add_one _⟩

lemma step (hk : 1 ≤ k) (hs : ¬IsSquare k) (i : ℕ) :
    r k i = (b k i:ℝ) + b k i / r k (i+1) := by
  have p := zero_lt_one.trans_le (orbit hk hs (i+1)).2
  have s : r k (i+1)*(r k i-b k i)=b k i :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr ((orbit hk hs i).1.ne_int _))
  field_simp
  linarith

def good (P : ℤ × ℤ × ℤ) (x : ℝ) : Prop :=
  ∃ h : ℤ, 0 ≤ h ∧ 0 < P.1 ∧ P.2.2 < 0 ∧ (P.1:ℝ)*x^2+P.2.1*x+P.2.2 = 0 ∧
    P.2.1^2-4*P.1*P.2.2 ≤ h^2

def frozen (q : ℕ) (P : ℤ × ℤ × ℤ) : Prop :=
  P.1*((q:ℤ)+1)^2+P.2.1*((q:ℤ)+1)+P.2.2 ≤ 0

lemma overshoot {P : ℤ × ℤ × ℤ} {x : ℝ} (g : good P x)
    (big : (q:ℝ)+1 ≤ x) : frozen q P := by
  obtain ⟨_,_,ap,cn,root,_⟩ := g
  have a : (0:ℝ) < P.1 := by exact_mod_cast ap
  have c : (P.2.2:ℝ) < 0 := by exact_mod_cast cn
  have xp : 0 < x := lt_of_lt_of_le (by positivity) big
  have aux : 0 < (P.1:ℝ)*x+P.2.1 := by
    apply pos_of_mul_pos_left _ xp.le
    nlinarith only [root,c]
  have h := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr big)
    (add_pos aux (show 0 < (P.1:ℝ)*(q+1) by positivity)).le
  unfold frozen
  rw [← Int.cast_nonpos (R:=ℝ)]
  push_cast
  nlinarith only [h,root]

lemma hit (hk : 1 ≤ k) (hs : ¬IsSquare k) (N : ℕ)
    (e : (scan k q N).1.2.1+q*(scan k q N).1.1=0)
    (f : (scan k q N).1.2.2+q*(scan k q N).1.1=0) :
    r k N ^ 2 = (q:ℝ)*(r k N+1) := by
  have inv (i : ℕ) : good (scan k q i).1 (r k i) ∨
      (0 < (scan k q i).1.1 ∧ frozen q (scan k q i).1) := by
    induction i with
    | zero =>
      left
      change good (1,0,-(k:ℤ)) (r k 0)
      have sq : r k 0 ^ 2=(k:ℝ) := Real.sq_sqrt (by positivity)
      refine ⟨4*(k:ℤ), by omega, by simp, by dsimp; omega, ?_, ?_⟩
      · simp [sq]
      · dsimp
        nlinarith [show 1 ≤ (k:ℤ) by omega]
    | succ i ih =>
      have stay (h : frozen q (scan k q i).1) : scan k q (i+1) = scan k q i := by
        unfold frozen at h
        unfold scan at h ⊢
        simp only [if_pos h]
      rcases ih with g | ⟨p,h⟩
      · by_cases le : b k i ≤ (q:ℤ)
        · exact Or.inl (ZTime.scan_step (T:=scan k q i) g (digit_pos hk hs i) le
            (bounds hk hs i) (zero_lt_one.trans_le (orbit hk hs _).2) (step hk hs i)).1
        · have lo : (q:ℝ)+1 ≤ b k i := by exact_mod_cast (show (q:ℤ)+1 ≤ b k i by omega)
          have h := overshoot g (lo.trans (bounds hk hs i).1.le)
          rw [stay h]
          exact Or.inr ⟨(Exists.choose_spec g).2.1,h⟩
      · rw [stay h]
        exact Or.inr ⟨p,h⟩
  rcases inv N with ⟨_,_,ap,_,root,_⟩ | ⟨ap,h⟩
  · have a : (0:ℝ) < (scan k q N).1.1 := by exact_mod_cast ap
    apply mul_left_cancel₀ a.ne'
    rw [show (scan k q N).1.2.1 = -(q*(scan k q N).1.1) by omega,
        show (scan k q N).1.2.2 = -(q*(scan k q N).1.1) by omega] at root
    push_cast at root
    linear_combination root
  · unfold frozen at h
    exfalso
    nlinarith only [ap,h,congrArg (fun z : ℤ => z*(q+1)) e,f]

lemma tail (hk : 1 ≤ k) (hs : ¬IsSquare k) (qp : 0 < q) {n : ℕ}
    (eq : r k n ^ 2 = (q:ℝ)*(r k n+1)) : ∀ i ≥ n, b k i = (q:ℤ) := by
  obtain ⟨lo,hi,_⟩ := root_bounds (orbit hk hs _).2 (by exact_mod_cast qp : (0:ℝ)<q) eq
  have dig : b k n = q := Int.floor_eq_iff.mpr (by push_cast; exact ⟨lo.le,hi⟩)
  intro i hi
  have same : r k i = r k n := by
    induction i, hi using Nat.le_induction with
    | base => rfl
    | succ i _ ih =>
      change (b k i:ℝ)/(r k i-b k i) = r k n
      have bd : b k i = b k n := by unfold b; rw [ih]
      rw [ih,bd,dig,Int.cast_natCast]
      apply (div_eq_iff (sub_ne_zero.mpr lo.ne')).mpr
      nlinarith
  unfold b at *
  rw [same,dig]

lemma first (hk : 1 ≤ k) (hs : ¬IsSquare k) {m : ℕ}
    (mp : 0 < m) (dig : b k 0 = m) (ku : k < (m+1)^2)
    {n : ℕ} (hn : 5 ≤ n) (last : b k (n-1) < b k n) : b k 0 < b k 1 := by
  apply lt_of_le_of_ne (digit_mono hk hs (by decide : 0 ≤ 1))
  intro same
  have hi := (SykoraSplitAux.digit_window hk hs (show 1 < m+1 by omega)
    (by simp [dig])).2
  simp only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right,← same,dig] at hi
  have val : k = m^2+2*m := by
    have lo : m^2+2*m ≤ k := by
      by_contra! bad
      have h : (k:ℤ)+1 ≤ (m:ℤ)^2+2*m := by exact_mod_cast (Nat.succ_le_of_lt bad)
      nlinarith only [hi,mul_le_mul_of_nonneg_right h (sq_nonneg ((m:ℤ)+1))]
    nlinarith
  have p : (0:ℝ) < m := by exact_mod_cast mp
  have sq : r k 0 ^ 2 = (m:ℝ)^2+2*m := by
    rw [show r k 0 ^ 2=(k:ℝ) from Real.sq_sqrt (by positivity)]
    exact_mod_cast val
  have low := (bounds hk hs 0).1
  rw [dig,Int.cast_natCast] at low
  have e1 : r k 1 = (r k 0 + m)/2 := by
    change (b k 0:ℝ)/(r k 0-b k 0) = _
    rw [dig,Int.cast_natCast]
    apply (div_eq_iff (sub_pos.mpr low).ne').mpr
    nlinarith
  have e2 : r k 2 = r k 0 + m := by
    change (b k 1:ℝ)/(r k 1-b k 1) = _
    rw [←same,dig,Int.cast_natCast,e1]
    apply (div_eq_iff (by linarith)).mpr
    nlinarith
  have e : r k 2 ^ 2 = ((2*m:ℕ):ℝ)*(r k 2 + 1) := by
    rw [e2]
    push_cast
    nlinarith
  have t := tail hk hs (by omega : 0 < 2*m) e
  exact last.ne ((t _ (by omega)).trans (t _ (by omega)).symm)

lemma endpoint (hk : 1 ≤ k) (hs : ¬IsSquare k) (qp : 0 < q) (i : ℕ)
    (prev : r k (i+2)^2 ≠ (q:ℝ)*(r k (i+2)+1))
    (eq : r k (i+3)^2 = (q:ℝ)*(r k (i+3)+1)) :
    b k (i+2) < (q:ℤ) ∧ 2*b k (i+1)+2 ≤ (q:ℤ) ∧
    b k (i+1)*((q:ℤ)-b k (i+2)) < b k (i+2) := by
  let y (a : ℕ) (n : ℕ) : ℝ := Nat.rec (motive := fun _ => ℝ) (r a 0)
    (fun l z => (b a l : ℝ) / (b a l + z)) n
  have y0 (a : ℕ) : y a 0 = r a 0 := rfl
  have ys (a l : ℕ) : y a (l+1) = (b a l : ℝ) / (b a l + y a l) := rfl
  obtain ⟨lo,hi,_⟩ := root_bounds (orbit hk hs _).2 (by exact_mod_cast qp : (0:ℝ)<q) eq
  obtain ⟨lt,ee⟩ := predecessor y y0 ys hk hs prev eq lo hi
  refine ⟨lt,BlazysSieve.gap y y0 ys hk hs qp i prev eq,?_⟩
  have bp : (0:ℝ)<b k (i+1) := by exact_mod_cast digit_pos hk hs _
  have tp : (0:ℝ)<b k (i+2) := by exact_mod_cast digit_pos hk hs _
  have yp := y_pos y y0 ys hk hs (i+1)
  rw [ys k (i+1),← mul_div_assoc,eq_div_iff (by positivity)] at ee
  have yl := y_lt_one y y0 ys hk hs i
  have h : (b k (i+1):ℝ)*(q-b k (i+2)) < b k (i+2) := by
    nlinarith only [ee,mul_lt_mul_of_pos_right lo bp,mul_lt_mul_of_pos_left yl tp]
  exact_mod_cast h

open Finset

def toggles (u : ℕ → ℤ) (S : ℕ → Finset ℤ) : Prop :=
  S 0 = ∅ ∧ ∀ i, S (i+1) = if u i ∈ S i then (S i).erase (u i) else insert (u i) (S i)

variable {u : ℕ → ℤ} {S : ℕ → Finset ℤ}

lemma occurred (tog : toggles u S) (n : ℕ) {d : ℤ} (hd : d ∈ S n) :
    ∃ i < n, u i = d := by
  induction n with
  | zero => simp [tog.1] at hd
  | succ n ih =>
    by_cases h : d ∈ S n
    · obtain ⟨i,l,e⟩ := ih h
      exact ⟨i,by omega,e⟩
    rw [tog.2 n] at hd
    split at hd
    · exact (h (mem_erase.mp hd).2).elim
    · exact ⟨n,by omega,((mem_insert.mp hd).resolve_right h).symm⟩

lemma endpoints (tog : toggles u S) (mono : Monotone u) (start : u 0 < u 1)
    (j : ℕ) (stop : u j < u (j+1)) :
    u 0 ∈ S (j+1) ∧ u (j+1) ∉ S (j+1) ∧ S (j+2) = insert (u (j+1)) (S (j+1)) := by
  have keep (i : ℕ) : u 0 ∈ S (i+1) := by
    induction i with
    | zero => simp [tog.2 0,tog.1]
    | succ i ih =>
      have lt := start.trans_le (mono (show 1 ≤ i+1 by omega))
      rw [tog.2 (i+1)]
      split
      · exact mem_erase.mpr ⟨lt.ne,ih⟩
      · exact mem_insert_of_mem ih
  have fresh : u (j+1) ∉ S (j+1) := by
    intro h
    obtain ⟨i,l,e⟩ := occurred tog _ h
    exact (lt_of_le_of_lt (mono (Nat.le_of_lt_succ l)) stop).ne e
  exact ⟨keep j,fresh,by rw [tog.2 (j+1),if_neg fresh]⟩

lemma peel (tog : toggles u S) (mono : Monotone u) (start : u 0 < u 1)
    {j : ℕ} (endset : S (j+2) = {u 0}) :
    u (j+1) = u j ∧ S j = {u 0} := by
  have lt := start.trans_le (mono (show 1 ≤ j+1 by omega))
  have mem : u (j+1) ∈ S (j+1) := by
    by_contra h
    rw [tog.2 (j+1),if_neg h] at endset
    have h' : u (j+1) ∈ ({u 0} : Finset ℤ) := by rw [←endset]; exact mem_insert_self _ _
    exact lt.ne (mem_singleton.mp h').symm
  obtain ⟨i,l,e⟩ := occurred tog _ mem
  have eq : u (j+1) = u j :=
    le_antisymm (e ▸ mono (Nat.le_of_lt_succ l)) (mono (Nat.le_succ _))
  have fresh : u j ∉ S j := by
    intro h
    rw [eq,tog.2 j,if_pos h] at mem
    exact notMem_erase _ _ mem
  rw [tog.2 (j+1),if_pos mem,eq,tog.2 j,if_neg fresh,erase_insert fresh] at endset
  exact ⟨eq,endset⟩

-- Tracking the linear span of the original coefficients will give a
-- Bezout identity when the terminal defect is one.
def Lin (m g z : ℤ) : Prop := ∃ u v : ℤ, z = u*g + v*m^2

variable {m g A B C : ℤ}

lemma combine (a : Lin m g A) (b : Lin m g B) (c : Lin m g C) (u v w : ℤ) :
    Lin m g (u*A + v*B + w*C) := by
  obtain ⟨a₁,a₂,rfl⟩ := a
  obtain ⟨b₁,b₂,rfl⟩ := b
  obtain ⟨c₁,c₂,rfl⟩ := c
  exact ⟨u*a₁+v*b₁+w*c₁,u*a₂+v*b₂+w*c₂,by ring⟩

def Form (m g : ℤ) (x : ℝ) : Prop :=
  ∃ A B C : ℤ, Lin m g A ∧ Lin m g B ∧ Lin m g C ∧
    B^2-4*A*C=4*m^2*(m^2+g) ∧ (A:ℝ)*x^2+B*x+C=0

lemma base (hk : 1 ≤ k) (hs : ¬IsSquare k) (dig : b k 0 = m) (kg : (k:ℤ) = m^2+g) :
    Form m g (r k 1) := by
  refine ⟨g,-2*m^2,-m^2,⟨1,0,by ring⟩,⟨0,-2,by ring⟩,⟨0,-1,by ring⟩,by ring,?_⟩
  have sq : r k 0 ^ 2 = (m:ℝ)^2+g := by
    rw [show r k 0 ^ 2=(k:ℝ) from Real.sq_sqrt (by positivity)]
    exact_mod_cast kg
  have st := step hk hs 0
  rw [dig] at st
  have rp := zero_lt_one.trans_le (orbit hk hs 1).2
  rw [st] at sq
  field_simp at sq
  push_cast
  linear_combination -sq

-- Two equal digits give the substitution ((d+1)z+d)/(z+1), of determinant one.
set_option maxHeartbeats 800000 in
lemma pair {x z : ℝ} (d : ℤ) (form : Form m g x)
    (rel : x*(z+1)=((d:ℝ)+1)*z+d) : Form m g z := by
  obtain ⟨a,b,c,ha,hb,hc,disc,root⟩ := form
  refine ⟨_,_,_,combine ha hb hc ((d+1)^2) (d+1) 1,
    combine ha hb hc (2*d*(d+1)) (2*d+1) 2,
    combine ha hb hc (d^2) d 1,?_,?_⟩
  · rw [←disc]
    ring
  · push_cast
    linear_combination (z+1)^2*root -
      ((a:ℝ)*(x*(z+1)+((d:ℝ)+1)*z+d)+b*(z+1))*rel

lemma paired (hk : 1 ≤ k) (hs : ¬IsSquare k) (start : b k 0 < b k 1)
    (tog : toggles (b k) S) (init : Form m g (r k 1)) (n : ℕ)
    (endset : S n = {b k 0}) : Form m g (r k n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [tog.1] at endset
    | 1 => exact init
    | j+2 =>
      obtain ⟨same,prev⟩ := peel tog (digit_mono hk hs) start endset
      apply pair (b k j) (ih j (by omega) prev)
      have st := step hk hs j
      have st' := step hk hs (j+1)
      rw [same] at st'
      have d : (0:ℝ) < b k j := by exact_mod_cast digit_pos hk hs j
      have z := zero_lt_one.trans_le (orbit hk hs (j+2)).2
      rw [st,st']
      field_simp
      ring

lemma terminal {z x : ℝ} {t : ℤ} (qp : 0 < q) (tp : 0 < t)
    (eq : x^2=(q:ℝ)*(x+1)) (lo : (q:ℝ)<x) (hi : x<(q:ℝ)+1)
    (rel : z=(t:ℝ)+t/x) (form : Form m g z) :
    ∃ H J : ℤ, Lin m g H ∧ Lin m g J ∧
      (H*t)^2+4*H*J=4*m^2*(m^2+g) ∧ (q:ℤ)*J=H*t^2 := by
  obtain ⟨a,b,c,ha,_,hc,disc,root⟩ := form
  have qr : (0:ℝ) < q := by exact_mod_cast qp
  have xp := qr.trans lo
  have ez : (q:ℝ)*z=t*x := by
    rw [rel]
    field_simp
    linear_combination -eq
  have quad : (q:ℝ)*z^2=t*q*z+(t:ℝ)^2 := by
    apply mul_left_cancel₀ qr.ne'
    linear_combination ((q:ℝ)*z+t*x-t*q)*ez + (t:ℝ)^2*eq
  have l : (((a*t+b)*t:ℤ):ℝ)*x = ((-c*q-a*t^2:ℤ):ℝ) := by
    push_cast
    linear_combination (q:ℝ)*root - (a:ℝ)*quad - ((a:ℝ)*t+b)*ez
  have zero := ZTime.fixed_linear ⟨lo,hi⟩ eq l
  rw [zero,Int.cast_zero,zero_mul] at l
  have ec : -c*(q:ℤ)-a*t^2 = 0 := by exact_mod_cast l.symm
  have eb : a*t+b = 0 := (mul_eq_zero.mp zero).resolve_right tp.ne'
  refine ⟨a,-c,ha,?_,?_,by linarith⟩
  · obtain ⟨u,v,h⟩ := hc
    exact ⟨-u,-v,by rw [h];ring⟩
  · rw [show b = -(a*t) by omega] at disc
    nlinarith only [disc]

lemma halve {x z : ℤ} (eq : x^2=2*z) : ∃ y, x=2*y := by
  refine ⟨x/2,?_⟩
  by_contra bad
  have odd : x=2*(x/2)+1 := by omega
  rw [odd] at eq
  have : 2*(z-2*((x/2)^2+x/2))=1 := by nlinarith only [eq]
  omega

variable {H J h R t a Q : ℤ}

set_option maxHeartbeats 600000 in
lemma equal_case (hp : 0 < H) (rp : 0 < R) (gp : 0 < g)
    (rh : R+1=H*h) (big : 17 ≤ H*h^2)
    (bez : Lin m g 1) (small : 2*m^2 < g*R)
    (same : R*(R+1)+2*H = 2*m^2+g) (sq : g^2=4*H*(R+H)) : False := by
  obtain ⟨u,v,bez⟩ := bez
  have div : H ∣ 4 := by
    have id : 2 = (2*u-v)*g + H*(v*(R*h+2)) := by
      linear_combination 2*bez - v*same + v*R*rh
    refine ⟨(2*u-v)^2*4*(R+H)+2*(2*u-v)*g*(v*(R*h+2))+H*(v*(R*h+2))^2,?_⟩
    linear_combination (2+((2*u-v)*g + H*(v*(R*h+2))))*id + (2*u-v)^2*sq
  obtain ⟨w,hw⟩ := div
  have wp : 0 < w := pos_of_mul_pos_right (by omega : 0 < H*w) hp.le
  have cases : H = 1 ∨ H = 2 ∨ H = 4 := by
    have ub : H ≤ 4 := by nlinarith
    interval_cases H <;> omega
  rcases cases with rfl | even
  · have rg : R < g := by
      by_contra! e
      nlinarith only [same,small,mul_le_mul_of_nonneg_right e rp.le,e,rp]
    have ub : R+1 ≤ 4 := by nlinarith [show R+1 ≤ g by omega]
    have hh : h ≤ 4 := by omega
    nlinarith
  · obtain ⟨s,gs⟩ := halve (x:=g) (z:=2*H*(R+H)) (by linarith)
    have ss : s^2 = H*(R+H) := by rw [gs] at sq; nlinarith only [sq]
    obtain ⟨z,hz⟩ : ∃ z, H=2*z := by
      rcases even with e|e
      · exact ⟨1,by omega⟩
      · exact ⟨2,by omega⟩
    obtain ⟨y,sy⟩ := halve (x:=s) (z:=z*(R+H)) (by rw [ss]; nth_rw 1 [hz]; ring)
    rcases even with e|e
    · rw [sy,e] at ss
      rw [e] at rh
      have : 2*(y^2-h) = 1 := by nlinarith only [ss,rh]
      omega
    · rw [e] at same rh
      have mm : m^2 = 2*(R*h+2-y) := by
        rw [rh,gs,sy] at same
        linarith only [same]
      rw [mm,gs,sy] at bez
      have : 2*(2*u*y+v*(R*h+2-y))=1 := by linarith only [bez]
      omega

set_option maxHeartbeats 600000 in
lemma rigidity (mp : 0 < m) (gp : 0 < g) (gu : g ≤ 2*m) (hp : 0 < H) (rp : 0 < R)
    (rh : R+1=H*h) (big : 17 ≤ H*h^2) (hh : 2 ≤ h)
    (bez : Lin m g 1) (small : 2*m^2 < g*R)
    (disc : (R*(R+1))^2+4*H*R^2=4*m^2*(m^2+g)) : False := by
  let P := R*(R+1)+2*H
  let W := 2*m^2+g
  let D := 4*m^2*(m^2+g)
  have pp : 0 < P := by unfold P; positivity
  have wp : 0 < W := by unfold W; positivity
  have ps : P^2-D=4*H*(R+H) := by unfold P D; linear_combination disc
  have ws : W^2-D=g^2 := by unfold W D; ring
  have below : (W-1)^2 < D := by
    unfold W D
    nlinarith only [mul_pos (show 0 < 2*m-g+1 by omega) (show 0 < 2*m+g-1 by omega)]
  have le : W ≤ P := by
    by_contra! bad
    nlinarith only [ps,below,show 0 < 4*H*(R+H) by positivity,
      pow_le_pow_left₀ pp.le (show P ≤ W-1 by omega) 2]
  have same : P=W := by
    by_contra ne
    have gt : W+1 ≤ P := by omega
    rcases eq_or_lt_of_le hh with h2|h3
    · subst h
      have re : R = 2*H-1 := by omega
      have aux : 4*H*(R+H) < 4*P-4 := by
        unfold P
        rw [re]
        nlinarith
      have eq : P=W+1 := by
        by_contra no
        have e := pow_le_pow_left₀ wp.le (show W ≤ P-2 by omega) 2
        nlinarith only [ps,ws,aux,e,sq_nonneg g]
      have sq : g^2=R^2 := by
        rw [show W=P-1 by omega] at ws
        unfold P at ws ps
        rw [re] at ws ps ⊢
        nlinarith only [ws,ps]
      have gr := (sq_eq_sq₀ gp.le rp.le).mp sq
      unfold P W at eq
      rw [gr] at eq small
      nlinarith only [small,eq,rh,rp]
    · have lo : 3*H-1 ≤ R := by nlinarith [show 3 ≤ h by omega]
      have aux : 4*H*(R+H) < 2*P-1 := by
        unfold P
        nlinarith only [sq_nonneg (R-(3*H-1)),mul_nonneg (sub_nonneg.mpr lo)
          (show 0 ≤ 8*H-2 by omega),sq_nonneg H,show 1 ≤ H by omega]
      have e := pow_le_pow_left₀ wp.le (show W ≤ P-1 by omega) 2
      nlinarith only [ps,ws,aux,e,sq_nonneg g]
  rw [same] at ps
  exact equal_case hp rp gp rh big bez small same (ws.symm.trans ps)

lemma orient (mp : 0 < m) (gp : 0 < g) (ha : Lin m g H) (hj : Lin m g J)
    (disc : (H*t)^2+4*H*J=4*m^2*(m^2+g)) (eq : Q*J=H*t^2) :
    ∃ A C : ℤ, 0 < A ∧ Lin m g A ∧ Lin m g C ∧
      (A*t)^2+4*A*C=4*m^2*(m^2+g) ∧ Q*C=A*t^2 := by
  rcases lt_trichotomy H 0 with hn|hz|hp
  · refine ⟨-H,-J,by omega,?_,?_,?_,?_⟩
    · obtain ⟨u,v,l⟩ := ha
      exact ⟨-u,-v,by rw [l];ring⟩
    · obtain ⟨u,v,l⟩ := hj
      exact ⟨-u,-v,by rw [l];ring⟩
    · linear_combination disc
    · linear_combination -eq
  · rw [hz] at disc
    have : 0 < 4*m^2*(m^2+g) := by positivity
    nlinarith only [disc,this]
  · exact ⟨H,J,hp,ha,hj,disc,eq⟩

set_option maxHeartbeats 600000 in
lemma defect (mp : 0 < m) (gp : 0 < g) (gu : g ≤ 2*m) (qbig : 17 ≤ Q)
    (tq : t < Q) (ma : m < a) (gap : 2*a+2 ≤ Q) (less : a*(Q-t) < t)
    (small : 2*m^2 < g*(a+1)) (hp : 0 < H) (ha : Lin m g H) (hj : Lin m g J)
    (disc : (H*t)^2+4*H*J=4*m^2*(m^2+g)) (eq : Q*J=H*t^2) : False := by
  let h := Q-t
  have qp : 0 < Q := by omega
  have ap : 0 < a := by omega
  have ph : 0 < h := by unfold h; omega
  have tp := (mul_pos ap ph).trans less
  have jp : 0 < J := pos_of_mul_pos_right (by rw [eq];positivity : 0 < Q*J) qp.le
  have upper : H*t < 2*m*(m+1) := by
    by_contra! e
    have ku : m^2+g < (m+1)^2 := by nlinarith
    nlinarith only [disc, mul_pos hp jp,
      mul_lt_mul_of_pos_left ku (show 0 < 4*m^2 by positivity),
      pow_le_pow_left₀ (by positivity) e 2]
  let L := (Q-2*t)*H+J
  have lq : Q*L = H*h^2 := by
    unfold L h
    linear_combination eq
  have lp : 0 < L := pos_of_mul_pos_right (by rw [lq];positivity : 0 < Q*L) qp.le
  have l1 : L=1 := by
    have cmp : a^2*(Q*L) < 2*a^2*Q := by
      calc
        a^2*(Q*L) = H*(a*h)^2 := by rw [lq];ring
        _ < H*t^2 := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ less (mul_pos ap ph).le
          (by decide : (2:ℕ)≠0)) hp
        _ = H*t*t := by ring
        _ < 2*a^2*Q := mul_lt_mul_of_pos_right
            (show H*t < 2*a^2 from upper.trans (by nlinarith [show m+1 ≤ a by omega])) tp
          |>.trans (mul_lt_mul_of_pos_left tq (by positivity))
    have l2 : L < 2 := by
      apply lt_of_mul_lt_mul_left _ (show 0 ≤ a^2*Q by positivity)
      linarith only [cmp]
    omega
  have bez : Lin m g 1 := by
    rw [←l1]
    obtain ⟨u,v,h₁⟩ := ha
    obtain ⟨w,z,h₂⟩ := hj
    exact ⟨(Q-2*t)*u+w,(Q-2*t)*v+z,by unfold L;rw [h₁,h₂];ring⟩
  rw [l1,mul_one] at lq
  let R := H*h-1
  have rh : R+1 = H*h := by unfold R;ring
  have tr : t=h*R := by
    have hd : h=Q-t := rfl
    unfold R
    linear_combination lq + hd
  have ar : a < R := by
    apply lt_of_mul_lt_mul_left _ ph.le
    rw [←tr,mul_comm]
    exact less
  have rp := ap.trans ar
  have hh : 2 ≤ h := by
    by_contra! e
    have one : h=1 := by omega
    rw [one, one_mul] at tr
    rw [one,one_pow,mul_one] at lq
    rw [←lq] at upper
    nlinarith only [upper,
      mul_le_mul_of_nonneg_left (show 2*m+2 ≤ Q by omega) tp.le,
      mul_le_mul_of_nonneg_right (show m ≤ t by omega) (show 0 ≤ 2*m+2 by omega)]
  have jval : J=R^2 := by
    apply mul_left_cancel₀ qp.ne'
    rw [eq,lq,tr]
    ring
  have ht : H*t = R*(R+1) := by rw [tr,rh];ring
  rw [jval,ht] at disc
  rw [lq] at qbig
  exact rigidity mp gp gu hp rp rh qbig hh bez
    (small.trans_le (mul_le_mul_of_nonneg_left (by omega) gp.le)) disc

lemma second (hk : 1 ≤ k) (hs : ¬IsSquare k) {M : ℕ} (mp : 0 < M)
    (dig : b k 0 = M) (kg : (k:ℤ) = (M:ℤ)^2+g) :
    2*(M:ℤ)^2 < g*(b k 1+1) := by
  have hi := (SykoraSplitAux.digit_window hk hs (show 1 < M+1 by omega)
    (by simp [dig])).2
  simp only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right] at hi
  rw [kg] at hi
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ b k 1+1 by have := digit_pos hk hs 1;omega)
  nlinarith only [hi,sq_nonneg (M:ℤ)]

set_option maxHeartbeats 800000 in
lemma impossible (hk : 1 ≤ k) (hs : ¬IsSquare k) (hq : 17 ≤ q)
    {M : ℕ} (mp : 0 < M) (dig : b k 0 = M) (kl : M^2 < k) (ku : k < (M+1)^2)
    (noM : ¬∃ z : ℕ, k*q=z^2*(q+4)) (N : ℕ)
    (e : (scan k q N).1.2.1+q*(scan k q N).1.1=0)
    (f : (scan k q N).1.2.2+q*(scan k q N).1.1=0)
    (card : (scan k q N).2.card=2) : False := by
  classical
  have qp : 0 < q := by omega
  have existsHit : ∃ n : ℕ, r k n ^ 2 = (q:ℝ)*(r k n+1) :=
    ⟨N,hit hk hs N e f⟩
  let n := Nat.find existsHit
  have hn : n ≤ N := Nat.find_min' existsHit (hit hk hs N e f)
  have sq : r k n ^ 2 = (q:ℝ)*(r k n+1) := Nat.find_spec existsHit
  have len : 5 ≤ n := by
    by_contra! bad
    exact noM (SykoraSplitAux.early_tail hk hs fun i hi => tail hk hs qp sq i (by omega))
  obtain ⟨i,ni⟩ : ∃ i, n = i+3 := ⟨n-3,by omega⟩
  have prev := Nat.find_min existsHit (show i+2 < Nat.find existsHit by change i+2<n;omega)
  rw [ni] at hn sq len
  obtain ⟨tq,gap,less⟩ := endpoint hk hs qp i prev sq
  have mono := digit_mono hk hs
  have stop : b k (i+1) < b k (i+2) := by
    have p := digit_pos hk hs (i+1)
    nlinarith only [less,mul_le_mul_of_nonneg_left
      (show 1 ≤ (q:ℤ)-b k (i+2) by omega) p.le]
  have start := first hk hs mp dig ku len (by
    rw [show i+3-1=i+2 by omega,tail hk hs qp sq _ le_rfl]
    exact tq)
  obtain ⟨lo,hi,_⟩ := root_bounds (orbit hk hs _).2 (by exact_mod_cast qp : (0:ℝ)<q) sq
  obtain ⟨S,empty,tog⟩ := OMA.R_oeis_a233592_R3_H2_R1_H1_R1.sequence (b k)
  have digits (j : ℕ) (l : j < i+3) : 0 < b k j ∧ b k j < (q:ℤ) :=
    ⟨digit_pos hk hs _,(mono (show j ≤ i+2 by omega)).trans_lt tq⟩
  have eq : (scan k q N).2=S (i+3) :=
    (ZTime.reaches (r k) (b k) S empty tog hk qp digits (fun j _ => bounds hk hs j)
      (fun j _ => step hk hs j) (Real.sq_sqrt (by positivity)) ⟨lo,hi⟩ sq hn).2.2
  obtain ⟨keep,fresh,last⟩ := endpoints (S:=S) ⟨empty,tog⟩ mono start (i+1) stop
  rw [eq,last,card_insert_of_notMem fresh] at card
  have singleton : S (i+2) = {b k 0} := by
    obtain ⟨d,hd⟩ := card_eq_one.mp (show (S (i+2)).card=1 from Nat.succ.inj card)
    rw [hd] at keep ⊢
    rw [mem_singleton.mp keep]
  let g := (k:ℤ)-(M:ℤ)^2
  have kg : (k:ℤ) = (M:ℤ)^2+g := by unfold g;ring
  have gp : 0 < g := sub_pos.mpr (by exact_mod_cast kl)
  have gu : g ≤ 2*M := by
    have ku' : (k:ℤ) < ((M:ℤ)+1)^2 := by exact_mod_cast ku
    nlinarith only [kg,ku',show (k:ℤ)+1 ≤ ((M:ℤ)+1)^2 by omega]
  have form := paired hk hs start ⟨empty,tog⟩ (base hk hs dig kg) _ singleton
  have mp' : 0 < (M:ℤ) := by omega
  obtain ⟨_,_,ha,hj,disc,jq⟩ := terminal qp (digit_pos hk hs (i+2)) sq lo hi
    (step hk hs _) form
  obtain ⟨_,_,hp,ha,hj,disc,jq⟩ := orient mp' gp ha hj disc jq
  have le := mono (show 1 ≤ i+1 by omega)
  have small := (second hk hs mp dig kg).trans_le (mul_le_mul_of_nonneg_left
    (add_le_add_left le 1) gp.le)
  exact defect mp' gp gu (by exact_mod_cast hq) tq (by omega) gap less small hp ha hj disc jq

end A233592EvenPair

theorem OMA.solution : OMA.R_oeis_a233592_R3_H2_R1_H1_R1.H1 := by
  intro q c j D m s hq _ cp _ fac nq _ sl su rel _ _ k mp kl ku N T e f card
  have hk : 1 ≤ k := by omega
  have hs : ¬ IsSquare k := by
    rintro ⟨x,h⟩
    rcases le_or_gt x m with l|l
    · nlinarith
    · nlinarith [show m+1 ≤ x by omega]
  have rad : c^2*k=j^2*(q*(q+4)) := by rw [fac];unfold k;ring
  have dig := (SykoraSplit.initial_digit (by omega : 2*j < s) su rel rad).2.2
  have noM := SykoraSplit.excludes_ratio (by omega) cp rad nq
  exact (A233592EvenPair.impossible hk hs hq mp dig kl ku noM N e f card).elim
