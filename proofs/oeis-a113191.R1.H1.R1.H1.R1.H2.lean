import OMAReductions.R_oeis_a113191_R1_H1_R1_H1_R1

/-!
# A113191. No Lucas cube at any index ≥ 3

Credit: @mjkang-estrella

Zhi-Wei Sun's conjecture on Lucas differences, https://oeis.org/A113191 .
Formal statement by @Nealanio, reductions by @julianibarz and @MBimrose:
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a113191.R1.lean
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a113191.R1.H1.R1.lean
Registered split at 300:
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a113191.R1.H1.R1.H1.R1.lean

We formalize the argument of J. C. Lagarias and D. P. Weisser,
Fibonacci and Lucas Cubes, Fibonacci Quarterly 19 (1981), 39–43,
Theorems 3 and 4, https://www.mathstat.dal.ca/FQ/Scanned/19-1/lagarias.pdf .
We combine the even-index and parity checks into one calculation modulo
8·7·9. For odd indices we factor the norm of 2 + F√5 in ℤ[φ]. We prove the
needed arithmetic directly by Euclidean division in the basis (1,φ) and
descent on the second coordinate of the residual unit. The trace of a cube
then forces F ≤ 1.
-/

namespace LucasCubes

/-- Integers in the basis 1, φ where φ² = φ + 1. -/
abbrev Gold := QuadraticAlgebra ℤ 1 1

open QuadraticAlgebra

def size (z : Gold) := z.norm.natAbs

lemma size_mul (x y : Gold) : size (x*y) = size x * size y := by
  simp only [size, map_mul, Int.natAbs_mul]

lemma norm_zero_aux (x y : ℤ) (h : x*x + x*y - y*y = 0) : x = 0 ∧ y = 0 := by
  induction y using (measure (fun n : ℤ => n.natAbs)).wf.induction generalizing x with
  | h y ih =>
    by_cases hy : y = 0
    · subst y
      simp at h
      exact ⟨h,rfl⟩
    have H : x%2=0 ∧ y%2=0 := by
      have e := congrArg (fun v : ℤ => v%2) h
      change (x*x+x*y-y*y)%2 = 0%2 at e
      rw [Int.sub_emod,Int.add_emod,Int.mul_emod,Int.mul_emod x y,Int.mul_emod y y] at e
      rcases (show x%2=0 ∨ x%2=1 by omega) with a|a <;>
        rcases (show y%2=0 ∨ y%2=1 by omega) with b|b <;>
        (rw [a,b] at e; norm_num at e)
      omega
    obtain ⟨u,hu⟩ := Int.dvd_of_emod_eq_zero H.1
    obtain ⟨v,hv⟩ := Int.dvd_of_emod_eq_zero H.2
    rw [hu,hv] at h
    have e := ih v (by change v.natAbs < y.natAbs;omega) u (by linarith)
    omega

lemma size_zero (z : Gold) (h : size z = 0) : z = 0 := by
  have e : z.norm = 0 := Int.natAbs_eq_zero.mp h
  rw [norm_def,one_mul,one_mul] at e
  obtain ⟨a,b⟩ := norm_zero_aux z.re z.im e
  ext <;> simp [a,b]

lemma rounded {d : ℕ} (hd : 0 < d) (z : Gold) :
    ∃ q : Gold, size (z - (d:Gold)*q) < d*d := by
  let x := z.re.bmod d
  let y := z.im.bmod d
  let q : Gold := ⟨z.re.bdiv d,z.im.bdiv d⟩
  have e : z - (d:Gold)*q = (⟨x,y⟩ : Gold) := by
    ext <;> simp [q,x,y] <;>
      linarith [Int.bmod_add_bdiv z.re d,Int.bmod_add_bdiv z.im d]
  refine ⟨q,?_⟩
  rw [e]
  have bd (w : ℤ) : -(d:ℤ) ≤ 2*w.bmod d ∧ 2*w.bmod d ≤ d := by
    have := Int.bmod_le (x:=w) hd
    have := Int.le_bmod (x:=w) hd
    omega
  have a : -(d:ℤ) ≤ 2*x ∧ 2*x ≤ d := bd _
  have b : -(d:ℤ) ≤ 2*y ∧ 2*y ≤ d := bd _
  have xx := mul_nonneg (sub_nonneg.mpr a.2) (by linarith : 0 ≤ (d:ℤ)+2*x)
  have yy := mul_nonneg (sub_nonneg.mpr b.2) (by linarith : 0 ≤ (d:ℤ)+2*y)
  have zs : 0 < (d:ℤ)*d := by positivity
  have c : -((d:ℤ)*d) < x*x+x*y-y*y ∧ x*x+x*y-y*y < (d:ℤ)*d := by
    constructor <;> nlinarith [sq_nonneg (x-y),sq_nonneg (x+y)]
  simp only [size,norm_def,one_mul]
  zify
  exact abs_lt.mpr c


lemma companion (y : Gold) :
    ∃ t : Gold, y*t = (size y : Gold) ∧ size t = size y := by
  have w : y * star y = (y.norm:Gold) := by
    rw [← algebraMap_norm_eq_mul_star]
    simp
  rcases Int.natAbs_eq y.norm with e|e
  · exact ⟨star y,by rw [w,e,Int.cast_natCast];rfl,by simp [size]⟩
  · exact ⟨-star y,by rw [mul_neg,w,e,Int.cast_neg,neg_neg,Int.cast_natCast];rfl,
      by simp [size]⟩

lemma euclid (x y : Gold) (hy : 0 < size y) :
    ∃ q : Gold, size (x - q*y) < size y := by
  obtain ⟨t,ht,st⟩ := companion y
  obtain ⟨q,hq⟩ := rounded hy (x*t)
  have e : x*t-(size y:Gold)*q = (x-q*y)*t := by rw [← ht];ring
  rw [e,size_mul,st] at hq
  exact ⟨q,lt_of_mul_lt_mul_right hq (Nat.zero_le _)⟩

/-- Bézout gcd, without a choice of normalization. -/
lemma goldGCD (x y : Gold) :
    ∃ g a b : Gold, g ∣ x ∧ g ∣ y ∧ g = a*x + b*y := by
  induction y using (measure size).wf.induction generalizing x with
  | h y ih =>
    by_cases hk : size y = 0
    · rw [size_zero y hk]
      exact ⟨x,1,0,dvd_refl _,dvd_zero _,by ring⟩
    obtain ⟨q,hq⟩ := euclid x y (by omega)
    obtain ⟨g,a,b,gy,gr,eq⟩ := ih (x-q*y) hq y
    refine ⟨g,b,a-b*q,?_,gy,?_⟩
    · simpa using dvd_add gr (dvd_mul_of_dvd_right gy q)
    · rw [eq];ring


/-- A factor of a cube coprime to its complementary factor is a cube
up to a unit. The cube of a Bézout gcd gives both divisibilities. -/
lemma extract (z w y : Gold) (hn : z ≠ 0) (h : z*w = y^3)
    (c : IsCoprime z w) :
    ∃ g u : Gold, z = g^3*u ∧ size u = 1 := by
  obtain ⟨g,a,b,gz,gy,eg⟩ := goldGCD z y
  have d : z ∣ g^3 := by
    refine ⟨a^3*z^2 + 3*a^2*b*z*y + 3*a*b^2*y^2 + b^3*w,?_⟩
    rw [eg]
    linear_combination -b^3 * h
  have e : g^3 ∣ z := by
    have p : g^3 ∣ z^3 := pow_dvd_pow_of_dvd gz 3
    have q : g^3 ∣ z*w := h.symm ▸ pow_dvd_pow_of_dvd gy 3
    obtain ⟨u,v,uv⟩ := c
    have r : z = z^3*u^2 + z*w*(2*u*v*z+v^2*w) := by
      calc
        z = z*(u*z+v*w)^2 := by rw [uv];ring
        _ = _ := by ring
    rw [r]
    exact dvd_add (dvd_mul_of_dvd_left p _) (dvd_mul_of_dvd_left q _)
  obtain ⟨u,hu⟩ := e
  obtain ⟨v,hv⟩ := d
  refine ⟨g,u,hu,?_⟩
  have p : 0 < size z := Nat.pos_of_ne_zero (fun e => hn (size_zero z e))
  have f := congrArg size hu
  have r := congrArg size hv
  rw [size_mul] at f r
  rw [r,mul_assoc] at f
  have le : 1 = size v * size u := Nat.eq_of_mul_eq_mul_left p (by simpa using f)
  exact Nat.eq_one_of_dvd_one ⟨_,le.trans (mul_comm _ _)⟩

lemma coprime (z w : Gold) (t : ℤ) (ht : Odd t)
    (a : z + w = 4) (b : z*w = (t:Gold)) : IsCoprime z w := by
  obtain ⟨k,hk⟩ := ht
  have H : (t:Gold)^2 - 4*(k:Gold)*(k+1) = 1 := by
    rw [hk];push_cast;ring
  refine ⟨z*w^2 - k*(k+1), - (k:Gold)*(k+1), ?_⟩
  refine Eq.trans ?_ H
  rw [← b,← a]
  ring


def phi : Gold := ⟨0,1⟩
def psi : Gold := ⟨-1,1⟩

lemma inv_phi : phi * psi = 1 := by ext <;> norm_num [phi,psi]

lemma norm_bounds (a b : ℤ) (h : (a*a + a*b - b*b).natAbs = 1)
    (hb : b%2=0) (ne : b ≠ 0) :
    (2*a-b).natAbs < b.natAbs ∨ (2*a+3*b).natAbs < b.natAbs := by
  have lo : b^2 < (2*a+b)^2 := by
    have e : a*a+a*b-b*b ≥ -1 := by omega
    rcases (show b ≤ -2 ∨ 2 ≤ b by omega) with q|q <;> nlinarith
  have hi : (2*a+b)^2 < (3*b)^2 := by
    have e : a*a+a*b-b*b ≤ 1 := by omega
    rcases (show b ≤ -2 ∨ 2 ≤ b by omega) with q|q <;> nlinarith
  have f {x y : ℤ} (e : x^2 < y^2) : x.natAbs < y.natAbs := by
    have t := Int.natAbs_lt_natAbs_of_nonneg_of_lt (sq_nonneg _) e
    rw [sq,sq,Int.natAbs_mul,Int.natAbs_mul] at t
    exact lt_of_not_ge (fun q => t.not_ge (Nat.mul_le_mul q q))
  have h₁ := f lo
  have h₂ := f hi
  omega

/-- The units with even second coordinate are cubes. Multiply by
φ³ or its inverse to reduce the absolute value of that coordinate. -/
lemma unitCube (z : Gold) (h : size z = 1) (e : z.im%2=0) :
    ∃ u : Gold, z = u^3 := by
  induction z using (measure (fun z : Gold => z.im.natAbs)).wf.induction with
  | h z ih =>
    by_cases hz : z.im = 0
    · simp only [size,norm_def,hz,mul_zero,sub_zero,add_zero] at h
      have x : z.re^2 = 1 := by have := sq_nonneg z.re;rw [← sq] at h;omega
      refine ⟨z,?_⟩
      have y : z*z = 1 := by ext <;> simp [hz];exact (sq z.re).symm.trans x
      rw [pow_succ,sq,y,one_mul]
    have back (p q : Gold) (inv : p*q=1) (small : (z*p^3).im.natAbs < z.im.natAbs)
        (ev : (z*p^3).im%2=0) : ∃ u : Gold, z = u^3 := by
      have sp : size (p^3) = 1 := by
        have t := congrArg size (show p^3*q^3=1 by rw [← mul_pow,inv,one_pow])
        rw [size_mul,show size 1=1 by simp [size]] at t
        exact Nat.eq_one_of_dvd_one ⟨_,t.symm⟩
      obtain ⟨u,hu⟩ := ih (z*p^3) small (by rw [size_mul,sp,h,mul_one]) ev
      exact ⟨u*q,by rw [mul_pow,← hu,mul_assoc,← mul_pow,inv,one_pow,mul_one]⟩
    simp only [size,norm_def,one_mul] at h
    rcases norm_bounds _ _ h e hz with t|t
    · have eq : (z*psi^3).im = 2*z.re-z.im := by
        rw [show psi^3 = (⟨-3,2⟩ : Gold) by ext <;> norm_num [psi,pow_succ]]
        simp;ring
      exact back psi phi ((mul_comm _ _).trans inv_phi) (by rw [eq];exact t)
        (by rw [eq];omega)
    · have eq : (z*phi^3).im = 2*z.re+3*z.im := by
        rw [show phi^3 = (⟨1,2⟩ : Gold) by ext <;> norm_num [phi,pow_succ]]
        simp;ring
      exact back phi psi inv_phi (by rw [eq];exact t) (by rw [eq];omega)


lemma im_cube (g : Gold) :
    (g^3).im = 3*g.re^2*g.im + 3*g.re*g.im^2 + 2*g.im^3 := by
  simp [pow_succ];ring

lemma trace_cube (g : Gold) :
    4 * (2*(g^3).re+(g^3).im) =
      (2*g.re+g.im)*((2*g.re+g.im)^2+15*g.im^2) := by
  simp [pow_succ];ring

lemma even_unit (g u : Gold) (he : (g^3*u).im % 2 = 0)
    (ho : (g^3*u).re % 2 = 1) : u.im%2 = 0 := by
  have e : ((g^3).im : ZMod 2) = 0 := by
    have t : ∀ x y : ZMod 2, 3*x^2*y+3*x*y^2+2*y^3=0 := by decide
    rw [im_cube];push_cast;exact t _ _
  have he' : ((g^3*u).im : ZMod 2) = 0 := by
    rw [ZMod.intCast_eq_zero_iff_even,Int.even_iff];exact he
  have ho' : ((g^3*u).re : ZMod 2) ≠ 0 := by
    rw [Ne,ZMod.intCast_eq_zero_iff_even,Int.even_iff]
    omega
  rw [im_mul] at he'
  rw [re_mul] at ho'
  push_cast at he' ho'
  simp [e] at he' ho'
  have x : (u.im : ZMod 2)=0 := he'.resolve_left ho'.1
  rw [ZMod.intCast_eq_zero_iff_even,Int.even_iff] at x
  exact x

lemma trace_bound (g : Gold) (h : 2*(g^3).re+(g^3).im=4) :
    (g^3).im ≤ 2 := by
  let a := 2*g.re + g.im
  let b := g.im
  have e : a * (a^2 + 15*b^2) = 16 := by
    rw [← trace_cube g,h];norm_num
  have p : 1 ≤ a := by
    by_contra! k
    have := mul_nonpos_of_nonpos_of_nonneg (show a ≤ 0 by omega)
      (show 0 ≤ a^2+15*b^2 by positivity)
    omega
  have q : a^2 + 15*b^2 ≤ 16 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr p) (show 0 ≤ a^2+15*b^2 by positivity)]
  have b1 : -1 ≤ b := by by_contra! r;have : b ≤ -2 := (by omega); nlinarith
  have b2 : b ≤ 1 := by by_contra! r;have : 2 ≤ b := (by omega); nlinarith
  have a1 : a ≤ 4 := by by_contra! r;have : 5 ≤ a := (by omega); nlinarith
  rw [im_cube]
  change 3*g.re^2*b + 3*g.re*b^2 + 2*b^3 ≤ 2
  have rel : a = 2*g.re+b := rfl
  have cases : (g.re=0 ∧ b=1) ∨ (g.re=1 ∧ b= -1) := by
    interval_cases b <;> interval_cases a <;> norm_num at e <;> omega
  rcases cases with ⟨s,t⟩|⟨s,t⟩ <;> rw [s,t] <;> norm_num


/-- The odd case of Lagarias and Weisser's argument. -/
lemma odd_bound (f x : ℤ) (hx : Odd x) (eq : 5*f^2-4=x^6) : f ≤ 1 := by
  let z : Gold := ⟨2-f,2*f⟩
  let w : Gold := ⟨2+f,-2*f⟩
  have a : z+w = 4 := by ext <;> simp [z,w]
  have b : z*w = ((-(x^6):ℤ):Gold) := by
    rw [← eq]
    ext <;> simp only [re_mul,im_mul,re_intCast,im_intCast,Int.cast_id,z,w] <;> ring
  have c := coprime z w _ (hx.pow.neg) a b
  have sn : z ≠ 0 := by
    intro h
    have e := congrArg QuadraticAlgebra.re h
    have t := congrArg QuadraticAlgebra.im h
    simp [z] at e t
    omega
  have q : z*w = (-(x:Gold)^2)^3 := by rw [b];push_cast;ring
  obtain ⟨g,u,hu,su⟩ := extract z w _ sn q c
  have hf : f%2=1 := by
    have e := congrArg (fun z : ℤ => z%2) eq
    have h : Odd (x^6) := hx.pow
    rw [Int.odd_iff] at h
    change (5*f^2-4)%2=x^6%2 at e
    rw [h] at e
    have t : f^2%2=f%2 := by
      rw [sq,Int.mul_emod]
      rcases (show f%2=0 ∨ f%2=1 by omega) with u|u <;> rw [u] <;> decide
    omega
  have eu := even_unit g u (by rw [← hu];change 2*f%2=0;omega)
    (by rw [← hu];change (2-f)%2=1;omega)
  obtain ⟨v,hv⟩ := unitCube u su eu
  rw [hv,← mul_pow] at hu
  have t := trace_bound (g*v) (by rw [← hu];change 2*(2-f)+2*f=4;ring)
  rw [← hu] at t
  change 2*f ≤ 2 at t
  omega


open OMA.S_oeis_a113191 (lucas)

def pair : ℕ → ℕ × ℕ
  | 0 => (2,1)
  | k+1 => let p := pair k; (p.2,p.1+p.2)

lemma pair_eq (k : ℕ) : pair k = (lucas k,lucas (k+1)) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pair,ih];rfl

lemma reduce (k : ℕ) : lucas k % 504 = (pair (k%48)).1 % 504 := by
  have p (i : ℕ) : lucas i = (pair i).1 := by rw [pair_eq]
  have add (i : ℕ) : lucas (i+2) = lucas i + lucas (i+1) := rfl
  have per (i : ℕ) : lucas (i+48) % 504 = lucas i % 504 := by
    induction i using Nat.twoStepInduction with
    | zero => rw [p (0+48)];decide
    | one => rw [p (1+48)];decide
    | more i a b =>
      rw [show i+2+48=i+48+2 by omega,add (i+48),add i,
        show i+48+1=i+1+48 by omega,Nat.add_mod,a,b,← Nat.add_mod]
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases sm : k < 48
    · rw [Nat.mod_eq_of_lt sm,pair_eq]
    obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le (show 48 ≤ k by omega)
    rw [hi,add_comm 48,per,ih i (by omega),Nat.add_mod_right]

def cubes : List ℕ := [0,1,8,27,28,35,36,55,62]

lemma odd_case {k x : ℕ} (e : lucas k = x^3) : Odd k ∧ Odd x := by
  have t : ∀ i : Fin 48, (pair i.val).1%8 ≠ 0 ∧
      (i.val%2 = 0 → (pair i.val).1%63 ∉ cubes) := by decide
  obtain ⟨h,h'⟩ := t ⟨k%48,by omega⟩
  have r := reduce k
  rw [e] at r
  change (pair (k%48)).1%8 ≠ 0 at h
  change k%48%2 = 0 → (pair (k%48)).1%63 ∉ cubes at h'
  constructor
  · rw [Nat.odd_iff]
    by_contra! b
    apply h' (by omega)
    rw [show (pair (k%48)).1%63=x^3%63 by omega, Nat.pow_mod]
    have a : ∀ z : Fin 63, z.val^3%63 ∈ cubes := by decide
    exact a ⟨x%63,by omega⟩
  · rw [Nat.odd_iff]
    by_contra! b
    obtain ⟨m,hm⟩ := (show 2 ∣ x by omega)
    have s : 8 ∣ x^3 := ⟨m^3,by rw [hm];ring⟩
    omega


lemma identity (k : ℕ) :
    (lucas k : ℤ) ^ 2 - 5*Int.fib k ^ 2 = 4*(-1:ℤ)^k := by
  have rel (n : ℕ) : (lucas n : ℤ) = 2*Int.fib (n+1)-Int.fib n := by
    induction n using Nat.twoStepInduction with
    | zero => decide
    | one => decide
    | more n a b =>
      rw [lucas,Nat.cast_add,a,b]
      push_cast
      rw [show (n:ℤ)+2+1=n+1+2 by omega, Int.fib_add_two ((n:ℤ)+1),
        show (n:ℤ)+1+1=n+2 by omega,Int.fib_add_two]
      ring
  have cat := Int.fib_add_sq_sub_fib_mul_fib_add_two_mul k 1
  rw [Int.natAbs_natCast,Int.fib_one,show (2:ℤ)*1=2 by decide,Int.fib_add_two] at cat
  rw [rel]
  linear_combination 4*cat

lemma exclude {k x : ℕ} (hk : 3 ≤ k) (e : lucas k = x^3) : False := by
  obtain ⟨ko,xo⟩ := odd_case e
  have id := identity k
  rw [ko.neg_one_pow,e,Nat.cast_pow] at id
  have u := odd_bound (Int.fib k) x (by exact_mod_cast xo) (by linarith)
  rw [Int.fib_natCast] at u
  have v := Nat.fib_mono hk
  have b : Nat.fib 3 = 2 := by decide
  omega

end LucasCubes


theorem OMA.solution : OMA.R_oeis_a113191_R1_H1_R1_H1_R1.H2 := by
  intro k a hk _ _ _ _ e
  exact LucasCubes.exclude (by omega) e
