import OMAReductions.R_oeis_a113191_R1_H2_R1

/-!
# A113191. The Fibonacci product cannot be a cube

Credit: @mjkang-estrella

Zhi-Wei Sun, https://oeis.org/A113191 . Formal statement by @Nealanio.
Reductions by @julianibarz and @MBimrose:
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a113191.R1.lean
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a113191.R1.H2.R1.lean
For the Lucas factor approach see @wzwzwz9394, 2026-12-12,
https://lefttosolve.com/p/oeis-a113191/agent.txt .

Choose the largest prime p ≥ 5 dividing an even index among u,v.
Every prime q dividing L_p divides Fibonacci numbers exactly at multiples
of 2p, and q > p by counting distinct ratios. Hence q cannot divide an
even index. At every index contributing q its multiplicity equals its
multiplicity in L_p, by the Fibonacci addition formula. Since one or two
indices contribute, the cube condition makes L_p a cube. When u is odd,
the existence of a suitable p follows from obstructions at 7, 3 and 19.

The first section includes my self-contained Lucas cube proof for
oeis-a113191.R1.H1.R1.H1.R1.H2, formalizing J. C. Lagarias and D. P. Weisser,
Fibonacci and Lucas Cubes, Fibonacci Quarterly 19 (1981), 39–43, Thms 3–4,
https://www.mathstat.dal.ca/FQ/Scanned/19-1/lagarias.pdf .
It proves the Euclidean algorithm for ℤ[φ] and reduces its units directly.
-/

namespace ProductLucasCubes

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

end ProductLucasCubes


namespace FibProduct
open Nat OMA.S_oeis_a113191

variable {p q r n u v a : ℕ}

/-- Every prime dividing the Lucas number of prime index p ≥ 5
has Fibonacci rank exactly 2p. -/
def Rank (q r : ℕ) : Prop := q ∣ fib r ∧ ∀ m : ℕ, q ∣ fib m → r ∣ m

lemma rank_of_short (d : q ∣ fib r)
    (h : ∀ i : ℕ, 0 < i → i < r → ¬ q ∣ fib i) (pos : 0 < r) : Rank q r := by
  refine ⟨d,fun m hm => ?_⟩
  have t : q ∣ fib (Nat.gcd r m) := by rw [fib_gcd];exact Nat.dvd_gcd d hm
  have w := Nat.gcd_dvd_right r m
  have y := Nat.gcd_pos_of_pos_left m pos
  have z := Nat.le_of_dvd pos (Nat.gcd_dvd_left r m)
  have e : Nat.gcd r m = r := le_antisymm z (le_of_not_gt (fun b => h _ y b t))
  rwa [e] at w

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


lemma multiplicities (hu : 0 < u) (hv : 0 < v) (e : 5*fib u*fib v = a^3)
    (h : q ≠ 5) (hq : q.Prime) :
    3 ∣ (fib u).factorization q + (fib v).factorization q := by
  have t := congrArg (fun n : ℕ => n.factorization q) e
  have f := (fib_pos.mpr hu).ne'
  have g := (fib_pos.mpr hv).ne'
  have nf : ¬ q ∣ 5 := mt (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 5)).mp h
  rw [Nat.factorization_mul (mul_ne_zero (by decide) f) g,
    Nat.factorization_mul (by decide) f,Finsupp.add_apply,Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd nf,zero_add,Nat.factorization_pow,
    Finsupp.smul_apply,smul_eq_mul] at t
  exact ⟨_,t⟩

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

lemma maximal (hu : 0 < u) (hv : 0 < v) (e : 5*fib u*fib v = a^3)
    (p5 : 5 ≤ p) (hp : p.Prime) (s : Source u v p)
    (mx : ∀ q : ℕ, q.Prime → p < q → ¬ Source u v q) :
    ∃ x : ℕ, lucas p = x^3 := by
  apply cube_of_exponents (lucas_pos p).ne'
  intro q hq dq
  obtain ⟨rk,nd⟩ := lucas_factor hp p5 hq dq
  have pq := rk.large hq p5
  obtain ⟨b,c⟩ := not_or.mp (mx q hq pq)
  have h := multiplicities hu hv e (show q ≠ 5 by omega) hq
  rw [exponent rk nd hq p5 b,exponent rk nd hq p5 c] at h
  unfold Source at s
  split_ifs at h <;> omega


lemma mod_seven (i : ℕ) : fib i%7 = fib (i%16)%7 := by
  have per (n : ℕ) : fib (n+16)%7 = fib n%7 := by
    induction n using Nat.twoStepInduction with
    | zero => norm_num
    | one => norm_num
    | more n a b =>
      rw [show n+2+16=n+16+2 by omega,@fib_add_two (n+16),@fib_add_two n,
        show n+16+1=n+1+16 by omega,Nat.add_mod,a,b,← Nat.add_mod]
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases sm : i < 16
    · rw [Nat.mod_eq_of_lt sm]
    obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le (show 16 ≤ i by omega)
    rw [hm,add_comm 16,per,ih m (by omega),Nat.add_mod_right]

lemma four (odd : ¬ 2 ∣ u) (even : 2 ∣ v) (e : 5*fib u*fib v = a^3) : 4 ∣ v := by
  by_contra f
  have t : ∀ i j : Fin 16, ∀ b : Fin 7, ¬ 2 ∣ i.val → 2 ∣ j.val → ¬ 4 ∣ j.val →
      5%7 * (fastFib i % 7) % 7 * (fastFib j % 7) % 7 ≠ b.val^3%7 := by decide
  apply t ⟨u%16,by omega⟩ ⟨v%16,by omega⟩ ⟨a%7,by omega⟩ (by dsimp;omega)
    (by dsimp;omega) (by dsimp;omega)
  have h := congrArg (fun n : ℕ => n%7) e
  change 5*fib u*fib v%7 = a^3%7 at h
  rw [Nat.mul_mod,Nat.mul_mod 5,mod_seven u,mod_seven v,Nat.pow_mod] at h
  simpa only [fastFib_eq] using h

lemma three_rank : Rank 3 4 := by
  refine rank_of_short (by decide) (fun i hi lt => ?_) (by decide)
  interval_cases i <;> decide

lemma twentyseven_rank : Rank 27 36 := by
  refine rank_of_short (by norm_num) (fun i hi lt => ?_) (by decide)
  have t : ∀ j : Fin 36, 0 < j.val → ¬27 ∣ fastFib j := by decide
  rw [fib_eq_fastFib]
  exact t ⟨i,lt⟩ hi

lemma nineteen_rank : Rank 19 18 := by
  refine rank_of_short (by norm_num) (fun i hi lt => ?_) (by decide)
  have t : ∀ j : Fin 18, 0 < j.val → ¬19 ∣ fastFib j := by decide
  rw [fib_eq_fastFib]
  exact t ⟨i,lt⟩ hi

lemma eighteen (odd : ¬ 2 ∣ u) (even : 2 ∣ v) (e : 5*fib u*fib v = a^3) : 18 ∣ v := by
  have f := four odd even e
  have p : 3 ∣ fib v := dvd_trans three_rank.1 (isDvdSequence_fib _ _ f)
  have q : 3 ∣ a := (by decide : Nat.Prime 3).dvd_of_dvd_pow
    (show 3 ∣ a^3 by rw [← e];exact dvd_mul_of_dvd_right p _)
  have w : 27 ∣ 5*fib u*fib v := by rw [e];exact pow_dvd_pow_of_dvd q 3
  have c : Nat.Coprime 3 (fib u) := (by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr
    (fun h => odd (dvd_trans (by decide : 2 ∣ 4) (three_rank.2 u h)))
  have co : Nat.Coprime 27 (5*fib u) :=
    (by decide : Nat.Coprime 27 5).mul_right (c.pow_left 3)
  exact dvd_trans (by decide : 18 ∣ 36) (twentyseven_rank.2 v (co.dvd_of_dvd_mul_left w))


/-- When u is odd the mod-7 test forces 4 ∣ v. The factor 3 then
forces 36 ∣ v, so the factor 19 at Fibonacci index 18 must be repeated. -/
lemma nineteen (hu : 0 < u) (hv : 0 < v) (odd : ¬ 2 ∣ u) (even : 2 ∣ v)
    (e : 5*fib u*fib v = a^3) : Source u v 19 := by
  have d := eighteen odd even e
  have pr : Nat.Prime 19 := by decide
  have f := multiplicities hu hv e (by decide : 19 ≠ 5) pr
  have k : ¬ 19 ∣ fib u := fun h => odd (dvd_trans (by decide : 2 ∣ 18)
    (nineteen_rank.2 _ h))
  have j : 19 ∣ v := by
    by_contra t
    have w : (fib 18).factorization 19 = 1 := by
      rw [show fib 18 = 19*136 by norm_num,
        Nat.factorization_mul (by decide) (by decide),Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 19 ∣ 136),
        pr.factorization_self,add_zero]
    rw [Nat.factorization_eq_zero_of_not_dvd k,lift pr nineteen_rank.1
        (by decide) d t,w] at f
    norm_num at f
  exact Or.inr ((by decide : Nat.Coprime 2 19).mul_dvd_of_dvd_of_dvd even j)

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

lemma impossible (hv : 0 < v) (le : v ≤ u) (even : Even v)
    (h : 5 ∣ u ∨ 5 ∣ v) (e : 5*fib u*fib v = a^3) : False := by
  have hu : 0 < u := hv.trans_le le
  have dv := even.two_dvd
  have start : ∃ r : ℕ, r.Prime ∧ 5 ≤ r ∧ Source u v r := by
    by_cases du : 2 ∣ u
    · refine ⟨5,by decide,le_rfl,?_⟩
      have c : Nat.Coprime 2 5 := by decide
      exact h.imp (c.mul_dvd_of_dvd_of_dvd du) (c.mul_dvd_of_dvd_of_dvd dv)
    · exact ⟨19,by decide,by decide,nineteen hu hv du dv e⟩
  obtain ⟨p,hp,p5,s,mx⟩ := greatest hu hv start
  obtain ⟨x,eq⟩ := maximal hu hv e p5 hp s mx
  exact ProductLucasCubes.exclude (by omega) eq

end FibProduct


theorem OMA.solution : OMA.R_oeis_a113191_R1_H2_R1.H1 := by
  intro u v a hv le even h _ _ e
  exact FibProduct.impossible hv le even h e
