import OMAStatements.S_mo_336138
import Mathlib

-- Problem: mo-336138
-- Upstream: https://mathoverflow.net/questions/336138
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Cubic

variable {A B x y u v w p q r : ℤ}

def P (B u v w : ℤ) := u^2 + 2*B*v*w
def Q (A B u v w : ℤ) := 2*u*v + 2*A*v*w + B*w^2
def R (A u v w : ℤ) := v^2 + 2*u*w + A*w^2

lemma reduced (hd : 4*A^3 ≠ 27*B^2) (hp : P B u v w = 0)
    (hq : Q A B u v w = 0) (hr : R A u v w = 0) :
    u = 0 ∧ v = 0 ∧ w = 0 := by
  unfold P at hp
  unfold Q at hq
  unfold R at hr
  by_cases hw : w = 0
  · subst w
    simp_all
  have h : B*w^3 = v^3 - A*v*w^2 := by
    linear_combination w*hq - v*hr
  have e : (3*v^2-A*w^2)^2 = 0 := by
    linear_combination 4*w^2*hp - (2*u*w-v^2-A*w^2)*hr - 8*v*h
  have d := sq_eq_zero_iff.mp e
  apply False.elim
  apply hd
  apply mul_right_cancel₀ (pow_ne_zero 6 hw)
  linear_combination -(9*v^4 - 15*A*v^2*w^2 + 4*A^2*w^4)*d -
    27*(B*w^3 + v^3 - A*v*w^2)*h

lemma label (hy : y^2 = x^3-A*x-B) (ha : y ∣ u+v*x+w*x^2) :
    ∃ p q r : ℤ, P B u v w = x*p-B*r ∧ Q A B u v w = x*q-p-A*r ∧
      R A u v w = x*r-q := by
  obtain ⟨k,hk⟩ := ha
  let r := k^2 - (2*v*w + x*w^2)
  let q := x*r-R A u v w
  refine ⟨x*q-A*r-Q A B u v w,q,r,?_,by ring,by unfold q; ring⟩
  unfold q r P Q R
  linear_combination (u+v*x+w*x^2+y*k)*hk + k^2*hy


variable {H L K : ℤ}

lemma short (hy : 0 < |y|) (hL : 0 < L) (hK : 0 < K) (hb : |y| < K*L^3)
    (x : ℤ) : ∃ u v w : ℤ, y ∣ u+v*x+w*x^2 ∧ |u| ≤ K*L ∧ |v| ≤ L ∧
      |w| ≤ L ∧ ¬(u = 0 ∧ v = 0 ∧ w = 0) := by
  let T := Fin (K*L).toNat × Fin L.toNat × Fin L.toNat
  let f (a : T) : ℤ := a.1.val + (a.2.1.val : ℤ)*x + (a.2.2.val : ℤ)*x^2
  let g (a : T) : Fin |y|.toNat :=
    ⟨(f a % |y|).toNat, by have := Int.emod_lt_of_pos (f a) hy; omega⟩
  have hc : Fintype.card (Fin |y|.toNat) < Fintype.card T := by
    simp only [T, Fintype.card_prod, Fintype.card_fin]
    zify
    rw [Int.toNat_of_nonneg hy.le, Int.toNat_of_nonneg (mul_pos hK hL).le,
      Int.toNat_of_nonneg hL.le]
    linarith
  obtain ⟨a,b,hn,he⟩ := Fintype.exists_ne_map_eq_of_card_lt g hc
  refine ⟨(a.1.val : ℤ)-b.1.val,(a.2.1.val : ℤ)-b.2.1.val,
    (a.2.2.val : ℤ)-b.2.2.val,?_,by rw [abs_le]; omega,by rw [abs_le]; omega,
    by rw [abs_le]; omega,?_⟩
  · have hh := congrArg Fin.val he
    change (f a % |y|).toNat = (f b % |y|).toNat at hh
    have hm : f a % |y| = f b % |y| := by
      have := Int.emod_nonneg (f a) hy.ne'
      have := Int.emod_nonneg (f b) hy.ne'
      omega
    rw [← abs_dvd]
    convert Int.modEq_iff_dvd.mp (show f b ≡ f a [ZMOD |y|] from hm.symm) using 1 <;> try rfl
    unfold f
    ring
  · rintro ⟨e,g',i⟩
    exact hn (Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))))

lemma squareBound {D : ℤ} (h : 100 ≤ H) (ha : |A| ≤ H) (hb : |B| ≤ H)
    (hu : |u| ≤ D) (hv : |v| ≤ D) (hw : |w| ≤ D) :
    |P B u v w| ≤ 5*H*D^2 ∧ |Q A B u v w| ≤ 5*H*D^2 ∧ |R A u v w| ≤ 5*H*D^2 := by
  have hd := (abs_nonneg _).trans hu
  have hh : D^2 ≤ H*D^2 := le_mul_of_one_le_left (sq_nonneg _) (by omega)
  have := sq_nonneg D
  unfold P Q R
  refine ⟨(abs_add_le _ _).trans ?_,(abs_add_le _ _).trans ?_,(abs_add_le _ _).trans ?_⟩
  · simp only [abs_mul, abs_pow, abs_of_nonneg (show (0:ℤ) ≤ 2 by decide)]
    calc
      _ ≤ D^2 + 2*H*D*D := by gcongr
      _ ≤ _ := by linarith
  · apply (add_le_add_left (abs_add_le _ _) _).trans
    simp only [abs_mul, abs_pow, abs_of_nonneg (show (0:ℤ) ≤ 2 by decide)]
    calc
      _ ≤ 2*D*D + 2*H*D*D + H*D^2 := by gcongr
      _ ≤ _ := by linarith
  · apply (add_le_add_left (abs_add_le _ _) _).trans
    simp only [abs_mul, abs_pow, abs_of_nonneg (show (0:ℤ) ≤ 2 by decide)]
    calc
      _ ≤ D^2 + 2*D*D + H*D^2 := by gcongr
      _ ≤ _ := by linarith

def size (p q r : ℤ) := max |p| (max |q| |r|)

lemma parts (p q r : ℤ) : |p| ≤ size p q r ∧ |q| ≤ size p q r ∧ |r| ≤ size p q r := by
  unfold size
  omega

lemma inverseBound {D : ℤ} (h : 100 ≤ H) (ha : |A| ≤ H) (hb : |B| ≤ H)
    (hx : 4*H ≤ x) (hp : |x*p-B*r| ≤ D) (hq : |x*q-p-A*r| ≤ D)
    (hr : |x*r-q| ≤ D) : x*size p q r ≤ 2*D := by
  obtain ⟨a,b,c⟩ := parts p q r
  let S := size p q r
  have hs : 0 ≤ S := (abs_nonneg _).trans a
  have h1 : |B*r| ≤ H*S := by rw [abs_mul]; gcongr
  have h2 : |A*r| ≤ H*S := by rw [abs_mul]; gcongr
  have h3 : S ≤ H*S := le_mul_of_one_le_left hs (by omega)
  have e : x*S ≤ D + 2*H*S := by
    have ep := abs_sub_abs_le_abs_sub (x*p) (B*r)
    have eq := abs_sub_abs_le_abs_sub (x*q-p) (A*r)
    have eq' := abs_sub_abs_le_abs_sub (x*q) p
    have er := abs_sub_abs_le_abs_sub (x*r) q
    rw [abs_mul,abs_of_nonneg (show 0 ≤ x by omega)] at ep eq' er
    have h4 : 0 ≤ H*S := by positivity
    unfold S at *
    unfold size at *
    rw [mul_max_of_nonneg _ _ (by omega),mul_max_of_nonneg _ _ (by omega)]
    exact max_le (by linarith) (max_le (by linarith) (by linarith))
  change x*S ≤ _
  linarith [mul_le_mul_of_nonneg_right hx hs]

structure Good (A B H K L x p q r u v w : ℤ) : Prop where
  lo : 10*H*L ≤ u
  hi : u ≤ K*L
  vsmall : |v| ≤ L
  wsmall : |w| ≤ L
  eq1 : P B u v w = x*p-B*r
  eq2 : Q A B u v w = x*q-p-A*r
  eq3 : R A u v w = x*r-q

lemma makeGood (h : 100 ≤ H) (ha : |A| ≤ H) (hb : |B| ≤ H)
    (hd : 4*A^3 ≠ 27*B^2) (hL : 0 < L) (hk : K = H^11)
    (hx : H^6*L^2 ≤ x) (hx' : x < 4*H^6*L^2) (hy : y^2 = x^3-A*x-B) :
    ∃ p q r : ℤ, size p q r ≤ 10*H*K^2 ∧ ∃ u v w, Good A B H K L x p q r u v w := by
  have hK : 0 < K := by rw [hk]; positivity
  have hx0 : 4*H ≤ x := by
    calc
      _ ≤ H^5*H := by gcongr; exact le_trans (by norm_num : (4:ℤ) ≤ 100^5) (by gcongr)
      _ ≤ H^6*L^2 := by rw [← pow_succ]; exact le_mul_of_one_le_right (by positivity) (by nlinarith)
      _ ≤ _ := hx
  have hxx : 0 ≤ x := by omega
  have ht : |A*x+B| < x^3 := by
    calc
      _ ≤ |A*x|+|B| := abs_add_le _ _
      _ ≤ H*x+H := by rw [abs_mul,abs_of_nonneg (show 0 ≤ x by omega)]; gcongr
      _ < x^3 := by nlinarith [mul_nonneg (show 0 ≤ x-2 by omega) (sq_nonneg x)]
  rw [abs_lt] at ht
  have hy0 : 0 < |y| := abs_pos.mpr (by intro e; rw [e] at hy; linarith)
  have hy1 : |y| < K*L^3 := by
    have e : y^2 < 2*(4*H^6*L^2)^3 := by
      have hh : x^3 < (4*H^6*L^2)^3 := by gcongr
      linarith
    have hh : 128*H^18*L^6 ≤ H^4*H^18*L^6 := by
      gcongr
      exact le_trans (by norm_num : (128:ℤ) ≤ 100^4) (by gcongr)
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [sq_abs,hk]
    linarith
  obtain ⟨u,v,w,d,a,b,c,n⟩ := short hy0 hL hK hy1 x
  obtain ⟨p,q,r,e,f,g⟩ := label hy d
  have hn : 1 ≤ size p q r := by
    obtain ⟨i,j,k⟩ := parts p q r
    by_contra! hh
    rw [abs_le] at i j k
    have ep : p = 0 := by omega
    have eq : q = 0 := by omega
    have er : r = 0 := by omega
    simp only [ep,eq,er,mul_zero,sub_zero] at e f g
    exact n (reduced hd e f g)
  have bound : ∀ D, |u| ≤ D → L ≤ D → x*size p q r ≤ 2*(5*H*D^2) := by
    intro D i j
    obtain ⟨i,j,k⟩ := squareBound h ha hb i (b.trans j) (c.trans j)
    rw [e] at i
    rw [f] at j
    rw [g] at k
    exact inverseBound h ha hb hx0 i j k
  have lo : 10*H*L ≤ |u| := by
    by_contra! hh
    have i := bound _ hh.le (le_mul_of_one_le_left hL.le (by omega))
    have j : 1000*H^3*L^2 < H^3*H^3*L^2 := by
      gcongr
      exact lt_of_lt_of_le (by norm_num : (1000:ℤ) < 100^3) (by gcongr)
    linarith only [i,j,hx,le_mul_of_one_le_right (show 0 ≤ x by omega) hn]
  refine ⟨p,q,r,?_,?_⟩
  · have i := bound _ a (le_mul_of_one_le_left hL.le (by omega))
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hL)
    have j : L^2 ≤ x := (le_mul_of_one_le_left (sq_nonneg L)
      (show 1 ≤ H^6 by exact one_le_pow₀ (by omega))).trans hx
    linarith only [i,mul_le_mul_of_nonneg_right j (show 0 ≤ size p q r by omega)]
  · rcases le_total 0 u with hu|hu
    · rw [abs_of_nonneg hu] at lo a
      exact ⟨u,v,w,lo,a,b,c,e,f,g⟩
    · rw [abs_of_nonpos hu] at lo a
      refine ⟨-u,-v,-w,lo,a,by rwa [abs_neg],by rwa [abs_neg],?_,?_,?_⟩
      · rw [← e]; unfold P; ring
      · rw [← f]; unfold Q; ring
      · rw [← g]; unfold R; ring


section RealBounds
variable {a b h T D s t i d e f : ℝ}

lemma prodBound (hh : 1 ≤ h) (ha : |a| ≤ h) (hb : |b| ≤ h) (ht : 0 ≤ T)
    (hs : 10*h*T ≤ s) (hv : |t| ≤ T) (hw : |i| ≤ T)
    (hp : |s*d + b*(t*f+i*e)| ≤ D)
    (hq : |s*e + t*d + a*(t*f+i*e) + b*i*f| ≤ D)
    (hr : |s*f + i*d + t*e + a*i*f| ≤ D) :
    h*T*max |d| (max |e| |f|) ≤ D := by
  let m := max |d| (max |e| |f|)
  have md : |d| ≤ m := le_max_left .. 
  have me : |e| ≤ m := le_max_of_le_right (le_max_left ..)
  have mf : |f| ≤ m := le_max_of_le_right (le_max_right ..)
  have hm := (abs_nonneg _).trans md
  have sm : 0 ≤ s := (by positivity : 0 ≤ 10*h*T).trans hs
  have tf : |t*f+i*e| ≤ T*m+T*m := by
    apply (abs_add_le ..).trans
    simp only [abs_mul]
    gcongr
  have aux (j k : ℝ) : |j| ≤ |j+k|+|k| := by
    simpa using abs_sub (j+k) k
  have le : T*m ≤ h*T*m := by
    rw [mul_assoc]
    exact le_mul_of_one_le_left (by positivity) hh
  have p1 : |b*(t*f+i*e)| ≤ h*(T*m+T*m) := by rw [abs_mul]; gcongr
  have p2 : |a*(t*f+i*e)| ≤ h*(T*m+T*m) := by rw [abs_mul]; gcongr
  have p3 : |b*i*f| ≤ h*T*m := by simp only [abs_mul]; gcongr
  have p4 : |a*i*f| ≤ h*T*m := by simp only [abs_mul]; gcongr
  have p5 : |t*d| ≤ T*m := by rw [abs_mul]; gcongr
  have p6 : |i*d| ≤ T*m := by rw [abs_mul]; gcongr
  have p7 : |t*e| ≤ T*m := by rw [abs_mul]; gcongr
  have h1 := aux (s*d) (b*(t*f+i*e))
  have h2 := aux (s*e) (t*d)
  have h3 := aux (s*f) (i*d)
  rw [abs_mul,abs_of_nonneg sm] at h1 h2 h3
  have j : s*m ≤ D+4*h*T*m := by
    change s*max _ _ ≤ _
    rw [mul_max_of_nonneg _ _ sm,mul_max_of_nonneg _ _ sm]
    refine max_le ?_ (max_le ?_ ?_)
    · linarith only [h1,hp,p1,le,show 0 ≤ T*m by positivity]
    · linarith only [h2,hq,p2,p3,p5,le,aux (s*e+t*d) (a*(t*f+i*e)),
        aux (s*e+t*d+a*(t*f+i*e)) (b*i*f)]
    · linarith only [h3,hr,p4,p6,p7,le,aux (s*f+i*d) (t*e),
        aux (s*f+i*d+t*e) (a*i*f),show 0 ≤ T*m by positivity]
  change h*T*m ≤ D
  linarith only [j,mul_le_mul_of_nonneg_right hs hm,show 0 ≤ h*T*m by positivity]

end RealBounds

lemma cancelVec {d e f : ℤ} (h : 100 ≤ H) (ha : |A| ≤ H) (hb : |B| ≤ H)
    (hL : 0 < L) (g : Good A B H K L x p q r u v w)
    (i : u*d + B*(v*f+w*e) = 0)
    (j : u*e + v*d + A*(v*f+w*e) + B*w*f = 0)
    (k : u*f + w*d + v*e + A*w*f = 0) : d = 0 ∧ e = 0 ∧ f = 0 := by
  have hh : 1 ≤ H := by omega
  have z : (H : ℝ)*L*max |(d : ℝ)| (max |(e : ℝ)| |(f : ℝ)|) ≤ 0 :=
    prodBound (a := A) (b := B) (s := u) (t := v) (i := w)
      (by exact_mod_cast hh) (by exact_mod_cast ha) (by exact_mod_cast hb)
      (by positivity) (by exact_mod_cast g.lo) (by exact_mod_cast g.vsmall)
      (by exact_mod_cast g.wsmall) (by exact_mod_cast (abs_nonpos_iff.mpr i))
      (by exact_mod_cast (abs_nonpos_iff.mpr j)) (by exact_mod_cast (abs_nonpos_iff.mpr k))
  have z' : H*L*size d e f ≤ 0 := by unfold size; exact_mod_cast z
  have zz : size d e f ≤ 0 := nonpos_of_mul_nonpos_right z' (by positivity)
  simp [size] at zz
  exact zz

lemma independent {m n : ℤ} (h : 100 ≤ H) (ha : |A| ≤ H) (hb : |B| ≤ H)
    (hL : 0 < L) (g : Good A B H K L x p q r u v w)
    (i : m*p+n*B*r = 0) (j : m*q+n*(p+A*r) = 0) (k : m*r+n*q = 0) :
    m = 0 ∧ n = 0 := by
  have e1 := g.eq1
  have e2 := g.eq2
  have e3 := g.eq3
  unfold P at e1
  unfold Q at e2
  unfold R at e3
  have hh : m*u+n*B*w = 0 ∧ m*v+n*(u+A*w) = 0 ∧ m*w+n*v = 0 := by
    apply cancelVec h ha hb hL g
    · linear_combination m*e1+n*B*e3+x*i-B*k
    · linear_combination m*e2+n*e1+n*A*e3+x*j-i-A*k
    · linear_combination m*e3+n*e2+x*k-j
  obtain ⟨i',j',k'⟩ := hh
  have := cancelVec (d := m) (e := n) (f := 0) h ha hb hL g
    (by linear_combination i') (by linear_combination j') (by linear_combination k')
  exact ⟨this.1,this.2.1⟩

variable {z U V W : ℤ}

lemma uniqueProp (h : 100 ≤ H) (ha : |A| ≤ H) (hb : |B| ≤ H)
    (hL : 0 < L) (g : Good A B H K L x p q r u v w)
    (G : Good A B H K L z p q r U V W) (ev : U*v = u*V) (ew : U*w = u*W) :
    x = z := by
  have aux : U^2*x-u^2*z = 0 ∧ u^2-U^2 = 0 := by
    apply independent h ha hb hL g
    · have a := g.eq1
      have b := G.eq1
      unfold P at a b
      linear_combination -U^2*a + u^2*b + 2*B*U*w*ev + 2*B*u*V*ew
    · have a := g.eq2
      have b := G.eq2
      unfold Q at a b
      linear_combination -U^2*a + u^2*b + (2*u*U+2*A*U*w)*ev +
        (2*A*u*V+B*(U*w+u*W))*ew
    · have a := g.eq3
      have b := G.eq3
      unfold R at a b
      linear_combination -U^2*a + u^2*b + (U*v+u*V)*ev + (2*u*U+A*(U*w+u*W))*ew
  have hu : 0 < u := lt_of_lt_of_le (by positivity) g.lo
  apply mul_left_cancel₀ (sq_pos_of_pos hu).ne'
  linear_combination aux.1 + x*aux.2


lemma gapReal {a b h l k x z X Z u v w U V W p q r M : ℝ}
    (hh : 1 ≤ h) (ha : |a| ≤ h) (hb : |b| ≤ h) (hl : 0 < l) (hk : 1 ≤ k)
    (hx : 0 < X) (hz : 0 < Z) (ex : X^2 = x) (ez : Z^2 = z)
    (hu : 10*h*l ≤ u) (hu' : u ≤ k*l) (hv : |v| ≤ l) (hw : |w| ≤ l)
    (hU : 10*h*l ≤ U) (hV : |V| ≤ l) (hW : |W| ≤ l)
    (hp : |p| ≤ M) (hq : |q| ≤ M) (hr : |r| ≤ M)
    (cl : 4*k*|x-z| *M < x)
    (i : u^2+2*b*v*w = x*p-b*r) (j : 2*u*v+2*a*v*w+b*w^2 = x*q-p-a*r)
    (m : v^2+2*u*w+a*w^2 = x*r-q)
    (I : U^2+2*b*V*W = z*p-b*r) (J : 2*U*V+2*a*V*W+b*W^2 = z*q-p-a*r)
    (N : V^2+2*U*W+a*W^2 = z*r-q) :
    |U*v-u*V| < 1 ∧ |U*w-u*W| < 1 := by
  let D := |x-z| *(2*h*M)
  have hm := (abs_nonneg _).trans hp
  have sm (v V : ℝ) (e : |v| ≤ l) (f : |V| ≤ l) :
      |Z*v+X*V| ≤ (Z+X)*l := by
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul,abs_of_pos hz,abs_of_pos hx,add_mul]
    gcongr
  have h1 : |b*r| ≤ h*M := by rw [abs_mul]; gcongr
  have h2 : |a*r| ≤ h*M := by rw [abs_mul]; gcongr
  have h3 : M ≤ h*M := le_mul_of_one_le_left hm hh
  have aux (c : ℝ) (hc : |c| ≤ 2*h*M) : |(x-z)*c| ≤ D := by
    unfold D
    rw [abs_mul]
    gcongr
  let R := max |Z*u-X*U| (max |Z*v-X*V| |Z*w-X*W|)
  have bound : h*((Z+X)*l)*R ≤ D := by
    apply prodBound (s := Z*u+X*U) hh ha hb (by positivity) _
      (sm v V hv hV) (sm w W hw hW)
    · apply le_trans _ (aux (b*r) (by linarith))
      apply le_of_eq
      congr 1
      linear_combination Z^2*i-X^2*I+(x*p-b*r)*ez-(z*p-b*r)*ex
    · apply le_trans _ (aux (p+a*r) (by linarith [abs_add_le p (a*r)]))
      apply le_of_eq
      congr 1
      linear_combination Z^2*j-X^2*J+(x*q-p-a*r)*ez-(z*q-p-a*r)*ex
    · apply le_trans _ (aux q (by linarith))
      apply le_of_eq
      congr 1
      linear_combination Z^2*m-X^2*N+(x*r-q)*ez-(z*r-q)*ex
    · linarith only [mul_le_mul_of_nonneg_left hu hz.le,mul_le_mul_of_nonneg_left hU hx.le]
  have rd : |Z*u-X*U| ≤ R := le_max_left ..
  have rr := (abs_nonneg _).trans rd
  have small : 2*k*l*R < X := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ h*X by positivity)
    have t := mul_le_mul_of_nonneg_left bound (show 0 ≤ 2*k by positivity)
    unfold D at t
    linarith only [t,mul_lt_mul_of_pos_left cl (show 0 < h by positivity),
      congrArg (fun y => h*y) ex,show 0 ≤ h*Z*l*R*k by positivity]
  have finish (v V : ℝ) (e : |v| ≤ l) (f : |Z*v-X*V| ≤ R) : |U*v-u*V| < 1 := by
    apply lt_of_mul_lt_mul_left _ hx.le
    rw [mul_one,← abs_of_pos hx,← abs_mul,abs_of_pos hx]
    rw [show X*(U*v-u*V) = u*(Z*v-X*V)-v*(Z*u-X*U) by ring]
    apply (abs_sub ..).trans_lt
    rw [abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ u by linarith [show 0 ≤ h*l by positivity])]
    calc
      _ ≤ k*l*R+k*l*R := by
        have ev := e.trans (le_mul_of_one_le_left hl.le hk)
        gcongr
      _ < X := by linarith only [small]
  exact ⟨finish v V hv (le_max_of_le_right (le_max_left ..)),
    finish w W hw (le_max_of_le_right (le_max_right ..))⟩


lemma gap (h : 100 ≤ H) (ha : |A| ≤ H) (hb : |B| ≤ H)
    (hL : 0 < L) (hk : 1 ≤ K) (hx : 0 < x) (hz : 0 < z)
    (g : Good A B H K L x p q r u v w)
    (G : Good A B H K L z p q r U V W)
    (cl : 4*K*|x-z| *size p q r < x) : x = z := by
  obtain ⟨i,j,m⟩ := parts p q r
  have hh : 1 ≤ H := by omega
  have e : |U*v-u*V| < 1 ∧ |U*w-u*W| < 1 := by
    have e1 := g.eq1
    have e2 := g.eq2
    have e3 := g.eq3
    have f1 := G.eq1
    have f2 := G.eq2
    have f3 := G.eq3
    unfold P at e1 f1
    unfold Q at e2 f2
    unfold R at e3 f3
    have ee := gapReal (a := A) (b := B) (h := H) (l := L) (k := K)
      (x := x) (z := z) (u := u) (v := v) (w := w) (U := U) (V := V) (W := W)
      (p := p) (q := q) (r := r) (M := size p q r)
      (by exact_mod_cast hh) (by exact_mod_cast ha) (by exact_mod_cast hb)
      (by positivity) (by exact_mod_cast hk)
      (Real.sqrt_pos.mpr (show 0 < (x : ℝ) by positivity))
      (Real.sqrt_pos.mpr (show 0 < (z : ℝ) by positivity))
      (Real.sq_sqrt (by positivity)) (Real.sq_sqrt (by positivity))
      (by exact_mod_cast g.lo) (by exact_mod_cast g.hi) (by exact_mod_cast g.vsmall)
      (by exact_mod_cast g.wsmall) (by exact_mod_cast G.lo) (by exact_mod_cast G.vsmall)
      (by exact_mod_cast G.wsmall) (by exact_mod_cast i) (by exact_mod_cast j)
      (by exact_mod_cast m) (by exact_mod_cast cl) (by exact_mod_cast e1)
      (by exact_mod_cast e2) (by exact_mod_cast e3) (by exact_mod_cast f1)
      (by exact_mod_cast f2) (by exact_mod_cast f3)
    exact_mod_cast ee
  rw [abs_lt,abs_lt] at e
  exact uniqueProp h ha hb hL g G (by omega) (by omega)

def cap (H : ℤ) := 10*H*(H^11)^2
def bins (H : ℤ) := 4*H^11*cap H
def width (H : ℤ) := H^6+H+4*bins H+cap H

lemma scale {M : ℕ} (h : 100 ≤ H) (hx : H^6 ≤ x) (hm : x < (M+1 : ℤ)*H^6) :
    ∃ j : ℕ, j ≤ Nat.log 4 M ∧ H^6*(2^j)^2 ≤ x ∧ x < 4*H^6*(2^j)^2 := by
  let n := (x/H^6).toNat
  have hh : 0 < H^6 := by positivity
  have hn : 1 ≤ x/H^6 := (Int.le_ediv_iff_mul_le hh).mpr (by simpa)
  have he : (n : ℤ) = x/H^6 := Int.toNat_of_nonneg (by omega)
  have hM : x/H^6 < M+1 := (Int.ediv_lt_iff_lt_mul hh).mpr hm
  let j := Nat.log 4 n
  have hl : (4 : ℤ)^j ≤ n := by exact_mod_cast Nat.pow_log_le_self 4 (show n ≠ 0 by omega)
  have hu : (n : ℤ) < 4^(j+1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 4) n
  rw [he] at hl hu
  rw [Int.le_ediv_iff_mul_le hh] at hl
  rw [Int.ediv_lt_iff_lt_mul hh,pow_succ] at hu
  have e : ((2 : ℤ)^j)^2 = 4^j := by rw [← pow_mul,mul_comm,pow_mul]; norm_num
  refine ⟨j,Nat.log_mono_right (show n ≤ M by omega),?_,?_⟩
  · rw [e,mul_comm]; exact hl
  · rw [e]; linarith

abbrev Code := ℕ × ℤ × ℤ × ℤ × ℤ

noncomputable def codes (H : ℤ) (M : ℕ) : Finset Code :=
  let I := Finset.Icc (-width H) (width H)
  Finset.range (Nat.log 4 M+2) ×ˢ I ×ˢ I ×ˢ I ×ˢ I

def Fits (A B H x : ℤ) (c : Code) : Prop :=
  match c with
  | (0,b,_,_,_) => x = b
  | (j+1,b,p,q,r) =>
    let L : ℤ := 2^j
    let T := H^6*L^2
    T ≤ x ∧ bins H*x/T = b ∧ size p q r ≤ cap H ∧
      ∃ u v w, Good A B H (H^11) L x p q r u v w

lemma encode {M : ℕ} (h : 100 ≤ H) (ha : |A| ≤ H) (hb : |B| ≤ H)
    (hd : 4*A^3 ≠ 27*B^2) (hy : y^2 = x^3-A*x-B) (hx : -H ≤ x)
    (hm : x < (M+1 : ℤ)*H^6) : ∃ c ∈ codes H M, Fits A B H x c := by
  have hc : 0 < cap H := by unfold cap; positivity
  have hb' : 0 < bins H := by unfold bins; positivity
  have ht : 0 < H^6 := by positivity
  have hw : width H = H^6+H+4*bins H+cap H := rfl
  by_cases i : x < H^6
  · refine ⟨(0,x,0,0,0),?_,rfl⟩
    simp only [codes,Finset.mem_product,Finset.mem_range,Finset.mem_Icc]
    omega
  obtain ⟨j,hj,e,f⟩ := scale h (le_of_not_gt i) hm
  obtain ⟨p,q,r,hc',g⟩ := makeGood h ha hb hd (by positivity) rfl e f hy
  let T := H^6*(2^j)^2
  have hT : 0 < T := by unfold T; positivity
  have x0 : 0 < x := hT.trans_le e
  have i1 : 0 ≤ bins H*x/T := Int.ediv_nonneg (by positivity) hT.le
  have i2 : bins H*x/T < 4*bins H := by
    rw [Int.ediv_lt_iff_lt_mul hT]
    unfold T
    linarith only [mul_lt_mul_of_pos_left f hb']
  refine ⟨(j+1,bins H*x/T,p,q,r),?_,e,rfl,hc',g⟩
  change size p q r ≤ cap H at hc'
  simp only [size,max_le_iff,abs_le] at hc'
  simp only [codes,Finset.mem_product,Finset.mem_range,Finset.mem_Icc]
  omega

lemma decode {c : Code} (h : 100 ≤ H) (ha : |A| ≤ H) (hb : |B| ≤ H)
    (a : Fits A B H x c) (b : Fits A B H z c) : x = z := by
  obtain ⟨j,t,p,q,r⟩ := c
  cases j with
  | zero => exact (show x = t from a).trans (show z = t from b).symm
  | succ j =>
    simp only [Fits] at a b
    obtain ⟨hx,ex,hs,u,v,w,g⟩ := a
    obtain ⟨hz,ez,_,U,V,W,G⟩ := b
    let T := H^6*(2^j)^2
    have ht : 0 < T := by unfold T; positivity
    have hc : 0 < cap H := by unfold cap; positivity
    have hB : 0 < bins H := by unfold bins; positivity
    have aux (n : ℤ) (e : bins H*n/T = t) :
        t*T ≤ bins H*n ∧ bins H*n < (t+1)*T := by
      rw [← e]
      exact ⟨Int.ediv_mul_le _ ht.ne',Int.lt_ediv_add_one_mul_self _ ht⟩
    obtain ⟨i,k⟩ := aux x ex
    obtain ⟨l,m⟩ := aux z ez
    have diff : bins H*|x-z| < T := by
      rw [← abs_of_pos hB,← abs_mul,abs_lt]
      constructor <;> linarith
    apply gap h ha hb (by positivity) (one_le_pow₀ (by omega)) (ht.trans_le hx)
      (ht.trans_le hz) g G
    calc
      _ ≤ 4*H^11*|x-z| *cap H := by gcongr
      _ = bins H*|x-z| := by unfold bins; ring
      _ < T := diff
      _ ≤ x := hx



open S_mo_336138

def X (E : WeierstrassCurve ℤ) (x : ℕ) : ℤ := 36*x+3*E.b₂
def Y (E : WeierstrassCurve ℤ) (x y : ℕ) : ℤ := 108*(2*y+E.a₁*x+E.a₃)
def ca (E : WeierstrassCurve ℤ) := 27*E.c₄
def cb (E : WeierstrassCurve ℤ) := 54*E.c₆
def ht (E : WeierstrassCurve ℤ) := 100+|ca E|+|cb E|+|3*E.b₂|

lemma transform {E : WeierstrassCurve ℤ} {x y : ℕ}
    (h : E.toAffine.Equation x y) :
    Y E x y ^ 2 = X E x ^ 3-ca E*X E x-cb E := by
  rw [WeierstrassCurve.Affine.equation_iff] at h
  change (y : ℤ)^2+E.a₁*x*y+E.a₃*y =
    (x : ℤ)^3+E.a₂*(x : ℤ)^2+E.a₄*x+E.a₆ at h
  unfold X Y ca cb WeierstrassCurve.c₄ WeierstrassCurve.c₆
    WeierstrassCurve.b₂ WeierstrassCurve.b₄ WeierstrassCurve.b₆
  linear_combination 46656*h

lemma nonsing {E : WeierstrassCurve ℤ} (h : E.Δ ≠ 0) : 4*ca E^3 ≠ 27*cb E^2 := by
  intro e
  unfold ca cb at e
  apply h
  linarith only [e,E.c_relation]

lemma ht_spec (E : WeierstrassCurve ℤ) :
    100 ≤ ht E ∧ |ca E| ≤ ht E ∧ |cb E| ≤ ht E ∧ |3*E.b₂| ≤ ht E := by
  unfold ht
  have := abs_nonneg (ca E)
  have := abs_nonneg (cb E)
  have := abs_nonneg (3*E.b₂)
  omega

lemma count (E : WeierstrassCurve ℤ) (M : ℕ) (hd : E.Δ ≠ 0) :
    boxPointCount E M ≤ (codes (ht E) M).card * 2 := by
  classical
  let s := ((Finset.range (M+1)) ×ˢ (Finset.range (M+1))).filter
    fun t => E.toAffine.Equation (t.1 : ℤ) (t.2 : ℤ)
  obtain ⟨h,ha,hb,hc⟩ := ht_spec E
  have eqn (t : ↥s) := transform (x := t.val.1) (y := t.val.2)
    (Finset.mem_filter.mp t.property).2
  have rep (t : ↥s) : ∃ c : ↥(codes (ht E) M), Fits (ca E) (cb E) (ht E) (X E t.val.1) c := by
    have le : t.val.1 ≤ M := Nat.le_of_lt_succ (Finset.mem_range.mp
      (Finset.mem_product.mp (Finset.mem_filter.mp t.property).1).1)
    rw [abs_le] at hc
    have lower : -(ht E) ≤ X E t.val.1 := by unfold X; omega
    have upper : X E t.val.1 < (M+1 : ℤ)*ht E^6 := by
      have hh : ht E < ht E^6 := by
        exact lt_self_pow₀ (by omega) (by decide)
      unfold X
      linarith [mul_le_mul_of_nonneg_left (show 36 ≤ ht E^6 by omega)
        (show 0 ≤ (M : ℤ) by positivity),show (t.val.1 : ℤ) ≤ M by exact_mod_cast le]
    obtain ⟨c,i,j⟩ := encode h ha hb (nonsing hd) (eqn t) lower upper
    exact ⟨⟨c,i⟩,j⟩
  choose f hf using rep
  let g (t : ↥s) : ↥(codes (ht E) M) × Bool := (f t,decide (0 ≤ Y E t.val.1 t.val.2))
  have inj : Function.Injective g := by
    intro a b e
    have i : f a = f b := congrArg Prod.fst e
    have j : decide (0 ≤ Y E a.val.1 a.val.2) = decide (0 ≤ Y E b.val.1 b.val.2) :=
      congrArg Prod.snd e
    simp only [decide_eq_decide] at j
    have k := hf a
    rw [i] at k
    have ex := decode h ha hb k (hf b)
    have ey := eqn a
    rw [ex,← eqn b] at ey
    have ee : Y E a.val.1 a.val.2 = Y E b.val.1 b.val.2 := by
      rcases eq_or_eq_neg_of_sq_eq_sq _ _ ey with he|he
      · exact he
      · omega
    apply Subtype.ext
    apply Prod.ext
    · unfold X at ex
      omega
    · unfold X at ex
      have e1 : a.val.1 = b.val.1 := by omega
      unfold Y at ee
      rw [e1] at ee
      omega
  have hh := Fintype.card_le_of_injective g inj
  have sc : boxPointCount E M = s.card := by
    unfold boxPointCount s
    apply congrArg Finset.card
    ext t
    simp only [Finset.mem_filter]
  rw [sc]
  simpa only [Fintype.card_prod,Fintype.card_coe,Fintype.card_bool] using hh

open Filter

def Slow (f : ℕ → ℤ) := subpolynomial fun n => |(f n : ℝ)|

lemma eventualPower (c ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, c ≤ (n : ℝ)^ε :=
  ((tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop c)

lemma slowConst (c : ℤ) : Slow (fun _ => c) :=
  fun ε he => eventualPower _ ε he

variable {f g : ℕ → ℤ}

lemma Slow.mul (a : Slow f) (b : Slow g) : Slow (fun n => f n*g n) := by
  intro ε he
  filter_upwards [a (ε/2) (by positivity),b (ε/2) (by positivity),
    eventually_ge_atTop 1] with n i j hn
  simp only [Int.cast_mul,abs_mul]
  apply (mul_le_mul i j (abs_nonneg _) (by positivity)).trans
  rw [← Real.rpow_add (by positivity : 0 < (n : ℝ)),add_halves]

lemma Slow.add (a : Slow f) (b : Slow g) : Slow (fun n => f n+g n) := by
  intro ε he
  filter_upwards [a (ε/2) (by positivity),b (ε/2) (by positivity),
    eventualPower 2 (ε/2) (by positivity),eventually_ge_atTop 1] with n i j k hn
  simp only [Int.cast_add]
  apply (abs_add_le ..).trans
  apply (add_le_add i j).trans
  rw [← two_mul]
  apply (mul_le_mul_of_nonneg_right k (by positivity)).trans
  rw [← Real.rpow_add (by positivity : 0 < (n : ℝ)),add_halves]

lemma Slow.neg (a : Slow f) : Slow (fun n => -f n) := by
  simpa only [Slow,Int.cast_neg,abs_neg] using a

lemma Slow.sub (a : Slow f) (b : Slow g) : Slow (fun n => f n-g n) := by
  simpa only [sub_eq_add_neg] using a.add b.neg

lemma Slow.absolute (a : Slow f) : Slow (fun n => |f n|) := by
  simpa only [Slow,Int.cast_abs,abs_abs] using a

lemma Slow.pow (a : Slow f) (k : ℕ) : Slow (fun n => f n^k) := by
  induction k with
  | zero => simpa only [pow_zero] using slowConst 1
  | succ k ih => simpa only [pow_succ] using ih.mul a

lemma slowLog : Slow (fun n => Nat.log 4 n) := by
  intro ε he
  let d := ε/2
  have hd : 0 < d := by unfold d; positivity
  have hl : 0 < Real.log 4 := Real.log_pos (by norm_num)
  filter_upwards [eventually_ge_atTop 1,eventualPower (1/d/Real.log 4) d hd] with n hn hc
  have hn' : 0 < (n : ℝ) := by positivity
  have a : (4 : ℝ)^(Nat.log 4 n) ≤ n := by
    exact_mod_cast Nat.pow_log_le_self 4 (show n ≠ 0 by omega)
  have i := Real.log_le_log (by positivity) a
  rw [Real.log_pow] at i
  simp only [Int.cast_natCast,Nat.abs_cast]
  calc
    _ ≤ Real.log n / Real.log 4 := (le_div_iff₀ hl).mpr i
    _ ≤ ((n : ℝ)^d/d)/Real.log 4 := by gcongr; exact Real.log_natCast_le_rpow_div n hd
    _ = (n : ℝ)^d*(1/d/Real.log 4) := by ring
    _ ≤ (n : ℝ)^d*(n : ℝ)^d := by gcongr
    _ = _ := by rw [← Real.rpow_add hn',show d+d = ε from add_halves ε]



lemma slowHeight (E : ℕ → WeierstrassCurve ℤ)
    (h : subpolynomial fun n => (coefficientHeight (E n) : ℝ)) :
    Slow (fun n => ht (E n)) := by
  have coeff (f : WeierstrassCurve ℤ → ℤ)
      (hf : ∀ W, f W ∈ ({W.a₁,W.a₂,W.a₃,W.a₄,W.a₆} : Finset ℤ)) :
      Slow (fun n => f (E n)) := by
    intro ε he
    filter_upwards [h ε he] with n i
    have le : (f (E n)).natAbs ≤ coefficientHeight (E n) := Finset.le_sup (f := Int.natAbs) (hf _)
    have z : |f (E n)| ≤ (coefficientHeight (E n) : ℤ) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast le
    exact le_trans (by exact_mod_cast z : |(f (E n) : ℝ)| ≤ (coefficientHeight (E n) : ℝ)) i
  have a := coeff WeierstrassCurve.a₁ (by simp)
  have b := coeff WeierstrassCurve.a₂ (by simp)
  have c := coeff WeierstrassCurve.a₃ (by simp)
  have d := coeff WeierstrassCurve.a₄ (by simp)
  have e := coeff WeierstrassCurve.a₆ (by simp)
  have b2 := (a.pow 2).add ((slowConst 4).mul b)
  have b4 := ((slowConst 2).mul d).add (a.mul c)
  have b6 := (c.pow 2).add ((slowConst 4).mul e)
  have c4 := (b2.pow 2).sub ((slowConst 24).mul b4)
  have c6 := ((b2.pow 3).neg.add (((slowConst 36).mul b2).mul b4)).sub ((slowConst 216).mul b6)
  exact (( (slowConst 100).add ((slowConst 27).mul c4).absolute).add
    ((slowConst 54).mul c6).absolute).add ((slowConst 3).mul b2).absolute

lemma slowWidth (a : Slow f) : Slow (fun n => width (f n)) := by
  have c := ((slowConst 10).mul a).mul ((a.pow 11).pow 2)
  have b := ((slowConst 4).mul (a.pow 11)).mul c
  exact (((a.pow 6).add a).add ((slowConst 4).mul b)).add c

lemma codeCount (h : 100 ≤ H) (M : ℕ) :
    ((codes H M).card : ℤ) = ((Nat.log 4 M : ℤ)+2)*(width H+1- -width H)^4 := by
  have hw : 0 ≤ width H := by unfold width bins cap; positivity
  simp only [codes,Finset.card_product,Finset.card_range,Int.card_Icc,
    Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Int.toNat_of_nonneg (show 0 ≤ width H+1- -width H by omega)]
  ring

end OMA.Cubic

open OMA.Cubic in
theorem OMA.solution : type_of% @OMA.S_mo_336138.main := by
  intro E hd he ε hε
  have w := slowWidth (slowHeight E he)
  have c := (((slowLog.add (slowConst 2)).mul
    (((w.add (slowConst 1)).sub w.neg).pow 4)).mul (slowConst 2))
  filter_upwards [c ε hε] with M i
  have hc := count (E M) M (hd M)
  have le : (S_mo_336138.boxPointCount (E M) M : ℤ) ≤
      ((Nat.log 4 M : ℤ)+2)*(width (ht (E M))+1- -width (ht (E M)))^4*2 := by
    rw [← codeCount (ht_spec (E M)).1]
    exact_mod_cast hc
  apply le_trans _ i
  apply le_trans _ (le_abs_self _)
  exact_mod_cast le
