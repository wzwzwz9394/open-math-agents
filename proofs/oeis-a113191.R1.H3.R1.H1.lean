import OMAReductions.R_oeis_a113191_R1_H3_R1

/-!
# A113191. The noncoprime Lucas product cannot be a cube

Credit: @mjkang-estrella

Zhi-Wei Sun's question, https://oeis.org/A113191 . Formal statement by @Nealanio.
Reductions by @julianibarz and @MBimrose:
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a113191.R1.lean
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a113191.R1.H3.R1.lean

For the mixed parity branch, the indicated block below adapts the proof
of R2.H3 by @JohannesDav, https://github.com/lefttosolve2/open-math-agents/pull/261532 ,
including the Lucas product identity from @ordinarybob's reduction
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a113191.R2.lean .
See also @wzwzwz9394 on Lucas factors, https://lefttosolve.com/p/oeis-a113191/agent.txt .

For the odd-odd case we exclude 3 ∣ v by parity, then take the largest
prime p ≥ 5 dividing u or v. A prime q dividing L_p has Fibonacci rank
2p and is larger than p. Neither F_u nor F_v contributes q. Each of
F_(2u), F_(2v) contributes either zero or exactly its multiplicity in L_p.
Thus the cube hypothesis forces L_p to be a cube.

To keep the proof self-contained I include my rank and multiplicity lemmas
from oeis-a113191.R1.H2.R1.H1 and my Lucas cube exclusion from
oeis-a113191.R1.H1.R1.H1.R1.H2. The latter formalizes Theorems 3 and 4 of
J. C. Lagarias and D. P. Weisser, Fibonacci and Lucas Cubes,
https://www.mathstat.dal.ca/FQ/Scanned/19-1/lagarias.pdf .
-/

namespace FactorLucasCubes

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

end FactorLucasCubes


namespace MixedLucas
open OMA.S_oeis_a113191

lemma table8 (n : ℕ) : lucas n % 8 = lucas (n%12) % 8 := by
  have h := FactorLucasCubes.reduce n
  have t : ∀ i : Fin 48, (FactorLucasCubes.pair i.val).1 % 8 = lucas (i.val%12) % 8 := by decide
  have k := t ⟨n%48,by omega⟩
  change (FactorLucasCubes.pair (n%48)).1 % 8 = lucas (n%48%12) % 8 at k
  rw [show n%48%12=n%12 by omega] at k
  omega

/- Mixed parity, adapted from @JohannesDav, PR 261532.
   https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a113191.R2.H3.lean -/
private theorem luc_zrec (p n : ℕ) :
    (lucas (n + 2) : ZMod p) = lucas n + (lucas (n + 1) : ZMod p) := by
  exact Nat.cast_add (lucas n) (lucas (n + 1))

-- The Lucas product identity from ordinarybob's reduction, now with
-- the lower index m fixed and the two inductions shifted by 2 and 1.
private theorem luc_zprod (p m n : ℕ) :
    (lucas (m + 2*n) : ZMod p) + (-1 : ZMod p)^n * lucas m =
      (lucas (m+n) : ZMod p) * lucas n := by
  induction n using Nat.twoStepInduction generalizing m with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero, pow_zero, one_mul, show lucas 0 = 2 from rfl,
      Nat.cast_ofNat]
    ring
  | one =>
    rw [Nat.mul_one, pow_one, show lucas 1 = 1 from rfl, Nat.cast_one, luc_zrec p m]
    ring
  | more n ih jh =>
    have a := ih (m + 2)
    have b := jh (m + 1)
    rw [show m + 2 + 2*n = (m + 2*n) + 2 by omega,
      show m + 2 + n = m + (n + 2) by omega, luc_zrec p m] at a
    rw [show m + 1 + 2*(n+1) = ((m + 2*n) + 2) + 1 by omega,
      show m + 1 + (n+1) = m + (n + 2) by omega, pow_succ] at b
    rw [show m + 2*(n+2) = ((m + 2*n) + 2) + 2 by omega,
      luc_zrec p ((m + 2*n) + 2), luc_zrec p n, pow_succ, pow_succ]
    linear_combination a + b

private theorem luc_zmultiple (p n : ℕ) (h : p ∣ lucas n) (t : ℕ) :
    (lucas (2*n*t) : ZMod p) = (-((-1 : ZMod p)^n))^t * 2 := by
  induction t with
  | zero => simp [show lucas 0 = 2 from rfl]
  | succ t ih =>
    have a := luc_zprod p (2*n*t) n
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr h, mul_zero, ih] at a
    rw [Nat.mul_succ, pow_succ]
    linear_combination a

private theorem luc_common (u v : ℕ) (hu : u%2=0) (hv : v%2=1) (p : ℕ) (hp : p.Prime)
    (du : p ∣ lucas u) (dv : p ∣ lucas v) : p = 2 := by
  have a := luc_zmultiple p u du v
  have b := luc_zmultiple p v dv u
  have eu : Even u := Nat.even_iff.mpr hu
  have ov : Odd v := Nat.odd_iff.mpr hv
  rw [eu.neg_one_pow, ov.neg_one_pow] at a
  rw [ov.neg_one_pow, neg_neg, one_pow, one_mul,
    show 2*v*u = 2*u*v by ring] at b
  have four : p ∣ 4 := by
    apply (ZMod.natCast_eq_zero_iff 4 p).mp
    push_cast
    linear_combination a - b
  exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
    (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from four))

open OMA.S_oeis_a113191

private theorem luc_seven (n : ℕ) : lucas n % 7 = lucas (n % 16) % 7 := by
  have shift (k : ℕ) : lucas (k + 16) % 7 = lucas k % 7 := by
    induction k using Nat.twoStepInduction with
    | zero => decide
    | one => decide
    | more k a b =>
      rw [show k + 2 + 16 = (k + 16) + 2 by omega]
      change (lucas (k + 16) + lucas (k + 16 + 1)) % 7 = (lucas k + lucas (k+1)) % 7
      rw [Nat.add_mod, a, show k + 16 + 1 = k + 1 + 16 by omega, b, ← Nat.add_mod]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 16
    · rw [Nat.mod_eq_of_lt h]
    obtain ⟨k,rfl⟩ : ∃ k, n = k + 16 := ⟨n-16, by omega⟩
    rw [shift, ih k (by omega), Nat.add_mod_right]

private theorem luc_odd_no (s y : ℕ) (hs : s%6=3) : lucas (s+s) ≠ 2*y^3 := by
  have table : ∀ i : Fin 16, i.val % 4 = 2 →
      lucas i.val % 7 = 3 ∨ lucas i.val % 7 = 4 := by decide
  have vals := table ⟨(s+s)%16, Nat.mod_lt _ (by decide)⟩
    (show (s+s)%16%4 = 2 by omega)
  have cubes : ∀ j : Fin 7, 2*j.val^3 % 7 ≠ 3 ∧ 2*j.val^3 % 7 ≠ 4 := by decide
  have obstruction : 2*y^3 % 7 ≠ 3 ∧ 2*y^3 % 7 ≠ 4 := by
    have h : 2*y^3 % 7 = 2*(y%7)^3 % 7 := by
      rw [Nat.mul_mod, Nat.pow_mod, ← Nat.mul_mod]
    rw [h]
    exact cubes ⟨y%7, Nat.mod_lt _ (by decide)⟩
  intro e
  have h := luc_seven (s+s)
  rw [e] at h
  rcases vals with h' | h'
  · exact obstruction.1 (h.trans h')
  · exact obstruction.2 (h.trans h')

private theorem luc_double (n : ℕ) :
    (lucas (n+n) : ℤ) + 2*(-1:ℤ)^n = (lucas n : ℤ)^2 ∧
    (lucas (n+n+1) : ℤ) + (-1:ℤ)^n = (lucas n : ℤ)*lucas (n+1) ∧
    (lucas (n+n+2) : ℤ) - 2*(-1:ℤ)^n = (lucas (n+1) : ℤ)^2 := by
  have recL (k : ℕ) : (lucas (k+2) : ℤ) = lucas k + (lucas (k+1) : ℤ) := by
    exact_mod_cast (show lucas (k+2) = lucas k + lucas (k+1) from rfl)
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨a,b,c⟩ := ih
    rw [show n.succ + n.succ = n+n+2 by omega, pow_succ]
    change _ ∧ _ = (lucas (n+1) : ℤ)*lucas (n+2) ∧ _ = (lucas (n+2) : ℤ)^2
    rw [recL n]
    refine ⟨by linarith only [c], ?_, ?_⟩
    · rw [recL (n+n+1)]
      linear_combination b + c
    · rw [recL (n+n+2), recL (n+n+1)]
      linear_combination a + 2*b + c + recL (n+n)

private theorem luc_even_form (s : ℕ) (hs : s%6=0) (pos : 0<s) :
    ∃ x : ℕ, 1<x ∧ Odd x ∧ lucas (s+s)+2 = 4*x^2 := by
  have mod8 := table8 s
  have hmod : lucas s % 4 = 2 := by
    rcases (show s%12 = 0 ∨ s%12 = 6 by omega) with h | h
    · rw [h, show lucas 0 = 2 by decide] at mod8
      omega
    · rw [h, show lucas 6 = 18 by decide] at mod8
      omega
  have bound (k : ℕ) : k ≤ lucas k := by
    induction k using Nat.twoStepInduction with
    | zero => decide
    | one => decide
    | more k a b =>
      change k+2 ≤ lucas k + lucas (k+1)
      by_cases h : k=0
      · subst k; decide
      omega
  have eq := (luc_double s).1
  have sign : (-1:ℤ)^s = 1 := by
    obtain ⟨k,hk⟩ : ∃ k, s = 2*k := ⟨s/2, by omega⟩
    rw [hk,pow_mul]; norm_num
  rw [sign,mul_one] at eq
  have dup : lucas (s+s) + 2 = lucas s ^ 2 := by exact_mod_cast eq
  refine ⟨lucas s / 2, by have := bound s; omega, ⟨lucas s / 4, by omega⟩, ?_⟩
  rw [dup]
  have h : lucas s = 2*(lucas s/2) := by omega
  calc
    _ = (2*(lucas s/2))^2 := congrArg (fun x : ℕ => x^2) h
    _ = _ := by ring

private theorem odd_cube_obstruction (x y : ℕ) (hx : 1 < x) (ho : Odd x) : 2*x^2 ≠ y^3+1 := by
  intro h
  have hy : 1 < y := by
    by_contra! hle
    have hsmall := Nat.pow_le_pow_left hle 3
    nlinarith
  have hmod : y % 4 = 1 := by
    have he : (2*x^2)%4 = (y^3+1)%4 := congrArg (fun z : ℕ => z%4) h
    rw [Nat.mul_mod, Nat.pow_mod x, Nat.add_mod, Nat.pow_mod y] at he
    have test : ∀ a b : Fin 4, a.val%2=1 → (2%4*(a.val^2%4))%4 = (b.val^3%4+1%4)%4 → b.val = 1 := by decide
    obtain ⟨r,hr⟩ := ho
    exact test ⟨x%4,by omega⟩ ⟨y%4,by omega⟩ (by simp only; omega) he
  let u := y^2 + 1 - y
  let v := (y+1)/2
  have hu : u + y = y^2 + 1 := Nat.sub_add_cancel (by nlinarith)
  have hv : 2*v = y+1 := by unfold v; omega
  have hu4 : u % 4 = 1 := by
    have he : (u+y)%4 = (y^2+1)%4 := congrArg (fun z : ℕ => z%4) hu
    rw [Nat.add_mod, Nat.add_mod (y^2), Nat.pow_mod, hmod] at he
    norm_num at he
    omega
  have hprod : u*v = x^2 := by
    nlinarith [congrArg (fun z : ℕ => u*z) hv, congrArg (fun z : ℕ => z*y) hu]
  let g := gcd u v
  obtain ⟨a,b,ha,hb,hab⟩ := extract_gcd u v
  change u = g*a at ha
  change v = g*b at hb
  have hg : g ∣ 3 := by
    have hd : g ∣ y+1 := by rw [← hv,hb]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    have eq : 3 + (y+1)*y = u + 2*(y+1) := by nlinarith
    apply (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left hd y)).mpr
    rw [eq]
    exact dvd_add ⟨a,ha⟩ (dvd_mul_of_dvd_right hd _)
  have hgpos : 0 < g := Nat.pos_of_dvd_of_pos hg (by decide)
  have hsq : g^2*(a*b) = x^2 := by rw [← hprod,ha,hb]; ring
  obtain ⟨z,hz⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    (show g^2 ∣ x^2 from ⟨a*b,hsq.symm⟩)
  rw [hz,mul_pow] at hsq
  have habsq := Nat.eq_of_mul_eq_mul_left (pow_pos hgpos 2) hsq
  obtain ⟨t,ht⟩ := exists_eq_pow_of_mul_eq_pow hab habsq
  rw [ht] at ha
  rcases (Nat.dvd_prime Nat.prime_three).mp hg with hg1 | hg3
  · rw [hg1,one_mul] at ha
    by_cases hty : t < y
    · have htle : t ≤ y-1 := by omega
      have := Nat.pow_le_pow_left htle 2
      nlinarith [Nat.sub_add_cancel (show 1 ≤ y by omega),
        congrArg (fun z : ℕ => z^2) (Nat.sub_add_cancel (show 1 ≤ y by omega))]
    · have := Nat.pow_le_pow_left (le_of_not_gt hty) 2
      nlinarith
  · rw [ha,hg3,Nat.mul_mod,Nat.pow_mod] at hu4
    have ht' : t%4 = 0 ∨ t%4 = 1 ∨ t%4 = 2 ∨ t%4 = 3 := by omega
    rcases ht' with ht'|ht'|ht'|ht' <;> norm_num [ht'] at hu4

lemma mixed (u v a : ℕ) (hu : u%6=0) (hv : v%6=3) (hvu : v ≤ u)
    (heq : lucas u*lucas v=a^3) : False := by
  have residues (n : ℕ) : (n % 6 = 0 → lucas n % 8 = 2) ∧
      (n % 6 = 3 → lucas n % 8 = 4) := by
    have check : ∀ i : Fin 12, (i.val % 6 = 0 → lucas i.val % 8 = 2) ∧
        (i.val % 6 = 3 → lucas i.val % 8 = 4) := by decide
    rw [table8]
    have hh := check ⟨n % 12, by omega⟩
    simp only at hh
    omega
  have hu8 := (residues u).1 hu
  have hv8 := (residues v).2 hv
  let b := lucas u / 2
  let c := lucas v / 4
  have eu : lucas u = 2*b := by unfold b; omega
  have ev : lucas v = 4*c := by unfold c; omega
  have hc : b.Coprime c := by
    apply Nat.coprime_of_dvd
    intro p hp hb hd
    have h := luc_common u v (by omega) (by omega) p hp
      (eu.symm ▸ dvd_mul_of_dvd_right hb 2) (ev.symm ▸ dvd_mul_of_dvd_right hd 4)
    subst p
    omega
  rw [eu, ev] at heq
  have he : 2 ∣ a := Nat.prime_two.dvd_of_dvd_pow
    (show 2 ∣ a^3 by rw [← heq]; exact dvd_mul_of_dvd_left (dvd_mul_right ..) _)
  obtain ⟨d, rfl⟩ := he
  have hbc : b*c = d^3 := by
    apply Nat.mul_left_cancel (show 0 < 8 by decide)
    ring_nf at heq ⊢
    exact heq
  obtain ⟨y, hy⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hc.gcd_eq_one) hbc
  let s := u / 2
  have su : s+s=u := by unfold s; omega
  have eq : lucas (s+s) = 2*y^3 := by rw [su, eu, hy]
  rcases show s%6=3 ∨ s%6=0 by omega with h|h
  · exact luc_odd_no s y h eq
  obtain ⟨x,hx,ho,hh⟩ := luc_even_form s h (by omega)
  exact odd_cube_obstruction x y hx ho (by omega)

/- End of the adapted mixed case. -/

lemma residues (n : ℕ) :
    (2 ∣ lucas n → 3 ∣ n) ∧ (n%6=3 → lucas n%8=4) ∧
    (n%2=1 → ¬8 ∣ lucas n) ∧ (n%2=1 → 2 ∣ lucas n → 4 ∣ lucas n) := by
  have t : ∀ i : Fin 12, (2 ∣ lucas i → 3 ∣ i.val) ∧
      (i.val%6=3 → lucas i%8=4) ∧ (i.val%2=1 → ¬8 ∣ lucas i) ∧
      (i.val%2=1 → 2 ∣ lucas i → 4 ∣ lucas i) := by decide
  have h := t ⟨n%12,by omega⟩
  have e := table8 n
  simp only at h
  omega

lemma both (u v a : ℕ) (hu : u%2=0) (hv : v%2=1) (le : v ≤ u)
    (nc : ¬ (lucas u).Coprime (lucas v)) (e : lucas u*lucas v=a^3) : False := by
  by_cases cond : u%6=0 ∧ v%6=3
  · exact mixed u v a cond.1 cond.2 le e
  apply nc
  apply Nat.coprime_of_dvd
  intro p hp a b
  have h := luc_common u v hu hv p hp a b
  subst p
  have c := (residues u).1 a
  have d := (residues v).1 b
  omega

lemma odd_indices (u v a : ℕ) (hu : u%2=1) (hv : v%2=1)
    (e : lucas u*lucas v=a^3) : ¬ 3 ∣ v := by
  intro h
  have x := (residues v).2.1 (by omega)
  have ev : 2 ∣ a := Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ a^3 by
    rw [← e];exact dvd_mul_of_dvd_right (show 2 ∣ lucas v by omega) _)
  have d8 : 8 ∣ lucas u * lucas v := by rw [e];exact pow_dvd_pow_of_dvd ev 3
  have uv : 4 ∣ lucas u := by
    apply (residues u).2.2.2 hu
    by_contra h
    have c : Nat.Coprime 8 (lucas u) := (Nat.prime_two.coprime_iff_not_dvd.mpr h).pow_left 3
    have := c.dvd_of_dvd_mul_left d8
    omega
  have w := (residues u).2.2.1 hu
  obtain ⟨r,er⟩ := uv
  obtain ⟨s,es⟩ := (show 4 ∣ lucas v by omega)
  obtain ⟨d,ed⟩ := ev
  have eq : 2*r*s = d^3 := by rw [er,es,ed] at e; nlinarith
  have dn := Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ d^3 by rw [← eq];ring_nf;omega)
  have div : 4 ∣ r*s := by
    have a : 8 ∣ 2*r*s := by rw [eq];exact pow_dvd_pow_of_dvd dn 3
    rw [mul_assoc] at a
    omega
  rcases Nat.prime_two.dvd_mul.mp (show 2 ∣ r*s by omega) with t|t <;> omega

end MixedLucas


namespace LucasProduct
open Nat OMA.S_oeis_a113191

variable {p q r n u v a : ℕ}

/-- Every prime dividing the Lucas number of prime index p ≥ 5
has Fibonacci rank exactly 2p. -/
def Rank (q r : ℕ) : Prop := q ∣ fib r ∧ ∀ m : ℕ, q ∣ fib m → r ∣ m
lemma lucas_rel (k : ℕ) : lucas k + fib k = 2*fib (k+1) := by
  induction k using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more k a b =>
    rw [lucas]
    have a1 := @fib_add_two k
    have a2 := @fib_add_two (k+1)
    rw [show k+1+1=k+2 by omega] at b a2
    rw [show k+1+2=k+2+1 by omega] at a2
    omega

lemma fib_twice (k : ℕ) : fib (2*k) = fib k * lucas k := by
  rw [fib_two_mul,← lucas_rel,Nat.add_sub_cancel]

lemma lucas_pos (k : ℕ) : 0 < lucas k := by
  have a := lucas_rel k
  have b := fib_mono (show k ≤ k+1 by omega)
  have c := fib_pos.mpr (show 0 < k+1 by omega)
  omega

lemma lucas_factor {p q : ℕ} (hp : p.Prime) (p5 : 5 ≤ p) (hq : q.Prime)
    (dq : q ∣ lucas p) : Rank q (2*p) ∧ ¬ q ∣ fib p := by
  have notp : ¬ q ∣ fib p := by
    intro d
    have q2 : q ∣ 2 := by
      have t : q ∣ 2*fib (p+1) := by rw [← lucas_rel];exact dvd_add dq d
      refine (hq.dvd_mul.mp t).resolve_right (fun x => ?_)
      have b := Nat.dvd_gcd d x
      rw [(fib_coprime_fib_succ p).gcd_eq_one] at b
      exact hq.not_dvd_one b
    have e : q ∣ fib (Nat.gcd p 3) := by rw [fib_gcd];exact Nat.dvd_gcd d q2
    have c := (hp.coprime_iff_not_dvd (n:=3)).mpr (by
      intro w
      have := Nat.le_of_dvd (by decide : 0 < 3) w
      omega)
    rw [c.gcd_eq_one,fib_one] at e
    exact hq.not_dvd_one e
  have d : q ∣ fib (2*p) := by rw [fib_twice];exact dvd_mul_of_dvd_right dq _
  refine ⟨⟨d,fun n hn => ?_⟩,notp⟩
  let k := Nat.gcd (2*p) n
  have hk : q ∣ fib k := by unfold k;rw [fib_gcd];exact Nat.dvd_gcd d hn
  have b : k ∣ 2*p := Nat.gcd_dvd_left _ _
  have c : k ∣ n := Nat.gcd_dvd_right _ _
  by_cases t : p ∣ k
  · have y : k ≤ 2*p := Nat.le_of_dvd (by omega) b
    have a : k ≠ p := by rintro e;rw [e] at hk;contradiction
    have z : 0 < k := Nat.gcd_pos_of_pos_left _ (by omega)
    obtain ⟨i,ei⟩ := t
    have i2 : 2 ≤ i := by
      by_contra! g
      interval_cases i <;> simp_all
    have g : k = 2*p := by nlinarith
    rwa [g] at c
  · have s := (hp.coprime_iff_not_dvd.mpr t).symm.dvd_of_dvd_mul_right b
    have h : q ∣ fib 2 := dvd_trans hk (isDvdSequence_fib _ _ s)
    exact False.elim (hq.not_dvd_one h)


lemma Rank.small (h : Rank q r) {i : ℕ} (lo : 0 < i) (hi : i < r) :
    (fib i : ZMod q) ≠ 0 := by
  intro eq
  have t := h.2 i ((ZMod.natCast_eq_zero_iff _ _).mp eq)
  exact hi.not_ge (le_of_dvd lo t)

lemma determinant {i j : ℕ} (lt : i < j)
    (e : (fib i : ZMod q)*fib (j+1) = (fib j : ZMod q)*fib (i+1)) :
    (fib (j-i) : ZMod q) = 0 := by
  induction i generalizing j with
  | zero => simpa using e.symm
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [Nat.succ_sub_succ_eq_sub]
      apply ih (by omega)
      rw [show j+1+1=j+2 by omega, show i+1+1=i+2 by omega,
        @fib_add_two j,@fib_add_two i] at e
      push_cast at e
      linear_combination -e

/-- There are p+1 different ratios F_i/F_(i+1) before the first
vanishing denominator. -/
lemma Rank.large (hq : q.Prime) (hp : 5 ≤ p) (h : Rank q (2*p)) : p < q := by
  let _ : Fact q.Prime := ⟨hq⟩
  let f (i : Fin (p+1)) := (fib i.val : ZMod q) / fib (i.val+1)
  have ne (i : Fin (p+1)) : (fib (i.val+1) : ZMod q) ≠ 0 := h.small (by omega) (by omega)
  have t (i j : Fin (p+1)) (e : f i = f j) : ¬ i.val < j.val := by
    intro lt
    have r := determinant lt ((div_eq_div_iff (ne i) (ne j)).mp e)
    exact h.small (i:=j.val-i.val) (by omega) (by omega) r
  have inj : Function.Injective f := by
    intro i j eq
    exact Fin.ext (by have := t i j eq;have := t j i eq.symm;omega)
  have c := Fintype.card_le_of_injective f inj
  rw [ZMod.card,Fintype.card_fin] at c
  omega


lemma multiple_succ (d k : ℕ) (h : q ∣ fib d) :
    (fib (d*k+1) : ZMod q) = (fib (d+1) : ZMod q)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,fib_add]
    push_cast
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr h,mul_zero,zero_add,ih,pow_succ]

lemma multiple_quotient (t k : ℕ) (h : q ∣ fib (t+1)) :
    ∃ c : ℕ, fib ((t+1)*(k+1)) = fib (t+1)*c ∧
      (c:ZMod q) = (↑(k+1:ℕ):ZMod q) * (fib (t+2) : ZMod q)^k := by
  induction k with
  | zero => exact ⟨1,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨c,hc,ec⟩ := ih
    refine ⟨c*fib t + fib ((t+1)*(k+1)+1),?_,?_⟩
    · rw [Nat.mul_succ (t+1) (k+1),← Nat.add_assoc, fib_add,hc]
      ring
    · have a : (fib (t+2):ZMod q) = (fib t:ZMod q) := by
        rw [@fib_add_two t,Nat.cast_add,(ZMod.natCast_eq_zero_iff _ _).mpr h,add_zero]
      rw [Nat.cast_add,Nat.cast_mul,ec,multiple_succ _ _ h,← a]
      push_cast
      rw [pow_succ]
      ring

lemma lift (hq : q.Prime) (e : q ∣ fib r) (r0 : 0 < r) (d : r ∣ n) (nq : ¬q ∣ n) :
    (fib n).factorization q = (fib r).factorization q := by
  let _ : Fact q.Prime := ⟨hq⟩
  obtain ⟨k,rfl⟩ := d
  cases r with
  | zero => omega
  | succ t =>
    cases k with
    | zero => simp at nq
    | succ k =>
      obtain ⟨c,hc,ec⟩ := multiple_quotient t k e
      have p : ¬ q ∣ fib (t+2) := by
        intro u
        have w := Nat.dvd_gcd e u
        rw [(fib_coprime_fib_succ (t+1)).gcd_eq_one] at w
        exact hq.not_dvd_one w
      have nk : ¬ q ∣ k+1 := fun f => nq (dvd_mul_of_dvd_right f _)
      have nc : ¬ q ∣ c := by
        rw [← ZMod.natCast_eq_zero_iff,ec]
        exact mul_ne_zero (mt (ZMod.natCast_eq_zero_iff _ _).mp nk)
          (pow_ne_zero _ (mt (ZMod.natCast_eq_zero_iff _ _).mp p))
      have nz : c ≠ 0 := by rintro rfl;exact nc (dvd_zero _)
      rw [hc,Nat.factorization_mul (fib_pos.mpr r0).ne' nz,Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd nc,add_zero]

lemma cube_of_exponents (h : n ≠ 0) (d : ∀ q : ℕ, q.Prime → q ∣ n → 3 ∣ n.factorization q) :
    ∃ a : ℕ, n = a^3 := by
  refine ⟨∏ q : n.primeFactors, q.val^(n.factorization q / 3),?_⟩
  refine (Nat.prod_primeFactors_coe_pow_factorization h).trans ?_
  rw [← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro q _
  obtain ⟨hq,e,_⟩ := Nat.mem_primeFactors.mp q.property
  rw [← pow_mul,Nat.div_mul_cancel (d _ hq e)]

def Source (u v p : ℕ) : Prop := 2*p ∣ u ∨ 2*p ∣ v

lemma exponent (rk : Rank q (2*p)) (nd : ¬ q ∣ fib p) (hq : q.Prime)
    (p5 : 5 ≤ p) (ban : ¬ 2*q ∣ n) :
    (fib n).factorization q =
      if 2*p ∣ n then (lucas p).factorization q else 0 := by
  split
  next d =>
    have nq : ¬ q ∣ n := by
      intro e
      have t : 2 ∣ n := dvd_trans (dvd_mul_right _ _) d
      have big := rk.large hq p5
      have cop : q.Coprime 2 := hq.coprime_iff_not_dvd.mpr (by
        intro w;have := Nat.le_of_dvd (by decide : 0 < 2) w;omega)
      exact ban (cop.symm.mul_dvd_of_dvd_of_dvd t e)
    rw [lift hq rk.1 (by omega) d nq,fib_twice,
      Nat.factorization_mul (fib_pos.mpr (by omega)).ne' (lucas_pos p).ne',
      Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd nd,zero_add]
  next d => exact Nat.factorization_eq_zero_of_not_dvd (mt (rk.2 _) d)

lemma greatest (hu : 0 < u) (hv : 0 < v)
    (start : ∃ r : ℕ, r.Prime ∧ 5 ≤ r ∧ Source u v r) :
    ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ Source u v p ∧
      ∀ q : ℕ, q.Prime → p < q → ¬ Source u v q := by
  classical
  let P := fun r : ℕ => r.Prime ∧ 5 ≤ r ∧ Source u v r
  have bound (r : ℕ) (d : Source u v r) : r ≤ u+v := by
    rcases d with d|d
    · have := Nat.le_of_dvd hu d;omega
    · have := Nat.le_of_dvd hv d;omega
  obtain ⟨r,hr,h5,d⟩ := start
  let p := Nat.findGreatest P (u+v)
  obtain ⟨hp,p5,s⟩ : P p := Nat.findGreatest_spec (bound _ d) (show P r from ⟨hr,h5,d⟩)
  refine ⟨p,hp,p5,s,?_⟩
  intro q hq big sq
  exact Nat.findGreatest_is_greatest (P:=P) big (bound _ sq) ⟨hq,by omega,sq⟩


lemma odd_not_dvd (h : Rank q (2*p)) (b : n%2=1) : ¬ q ∣ fib n := by
  intro w
  have t : 2 ∣ n := dvd_trans (dvd_mul_right _ _) (h.2 _ w)
  omega

lemma conclude (hu : 0 < u) (hv : 0 < v) (ou : u%2=1) (ov : v%2=1)
    (e : lucas u*lucas v=a^3) (p5 : 5 ≤ p) (hp : p.Prime) (s : Source (2*u) (2*v) p)
    (mx : ∀ q : ℕ, q.Prime → p < q → ¬ Source (2*u) (2*v) q) : False := by
  suffices ∃ x : ℕ, lucas p = x^3 by
    obtain ⟨x,h⟩ := this
    exact FactorLucasCubes.exclude (by omega) h
  apply cube_of_exponents (lucas_pos p).ne'
  intro q hq dq
  obtain ⟨rk,nd⟩ := lucas_factor hp p5 hq dq
  have pq := rk.large hq p5
  obtain ⟨b,c⟩ := not_or.mp (mx q hq pq)
  have f : fib (2*u)*fib (2*v) = fib u*fib v*a^3 := by
    rw [fib_twice,fib_twice,← e];ring
  have hu' := (fib_pos.mpr hu).ne'
  have hv' := (fib_pos.mpr hv).ne'
  have ae : a ≠ 0 := by
    have h := mul_pos (lucas_pos u) (lucas_pos v)
    rw [e] at h
    exact fun eq => by simp [eq] at h
  have h := congrArg (fun n : ℕ => n.factorization q) f
  rw [Nat.factorization_mul (fib_pos.mpr (by omega)).ne' (fib_pos.mpr (by omega)).ne',
    Finsupp.add_apply,exponent rk nd hq p5 b,exponent rk nd hq p5 c,
    Nat.factorization_mul (mul_ne_zero hu' hv') (pow_ne_zero _ ae),
    Nat.factorization_mul hu' hv',Finsupp.add_apply,Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (odd_not_dvd rk ou),
    Nat.factorization_eq_zero_of_not_dvd (odd_not_dvd rk ov),
    Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at h
  unfold Source at s
  split_ifs at h <;> omega

lemma impossible (lt : v < u) (ov : Odd v) (nc : ¬ (lucas u).Coprime (lucas v))
    (e : lucas u*lucas v=a^3) : False := by
  have vo := Nat.odd_iff.mp ov
  by_cases ou : u%2=0
  · exact MixedLucas.both u v a ou vo lt.le nc e
  have uo : u%2=1 := by omega
  have not3 := MixedLucas.odd_indices u v a uo vo e
  have one : v ≠ 1 := by
    intro t
    rw [t,show lucas 1 = 1 by decide] at nc
    exact nc (Nat.coprime_one_right _)
  obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd one
  have p5 : 5 ≤ p := by
    have lo := hp.two_le
    by_contra! hi
    interval_cases p <;> omega
  have s : Source (2*u) (2*v) p := Or.inr (Nat.mul_dvd_mul_left 2 d)
  obtain ⟨r,hr,r5,sr,mx⟩ := greatest (u:=2*u) (v:=2*v) (by omega) (by omega)
    ⟨p,hp,p5,s⟩
  exact conclude (by omega) (by omega) uo vo e r5 hr sr mx

end LucasProduct


theorem OMA.solution : OMA.R_oeis_a113191_R1_H3_R1.H1 := by
  intro u v a lt ov nc _ _ e
  exact LucasProduct.impossible lt ov nc e
