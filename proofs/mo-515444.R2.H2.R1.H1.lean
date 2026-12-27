import OMAReductions.R_mo_515444_R2_H2_R1

-- Credit: @mjkang-estrella
/-!
# Shifted Pascal matrices of orders 1 through 301

Philip Weiss, https://mathoverflow.net/questions/515444 . The question
reports checks through 100. Peter Taylor and Fred Hucht identified the
signed Touchard coefficients there. See also Peđa Terzić, Irreducible
Polynomials, Claim 0.44. Thanks to @bigdegenenergy for R2 and @walterreade
for registering this range. The last section reuses the determinant
and change of variables from @masmt555's R1, with attribution there.

For each order n ≥ 2 below, the certificate supplies a prime p, a digit
width parameter, the quotient J of X^(2n) by the normalized Touchard
polynomial F modulo p, and an inverse W modulo F. No factorization
from a computer algebra system is assumed. We check the identity

  W ∏_{i=1}^{⌊n/2⌋} (X^(p^i) - X) = 1 mod F.

An irreducible factor of degree i would force its corresponding term
to vanish in the field obtained by adjoining a root. A reducible
polynomial must have such a factor with i between 1 and n/2.
The prime field reduction therefore suffices, by monicity and Gauss.

To carry out the checks in the kernel, we encode natural polynomials by
evaluation at b = 2^(2d). The bounds ensure that integer multiplication
gives the exact coefficient convolution without carries. Multiplication
by J followed by a right shift computes the quotient modulo p. We reduce
each digit t by subtracting p times ⌊t ⌊2^d / p⌋ / 2^d⌋, a simultaneous
operation using a bit mask. The resulting digits are below 2p. The tables
were generated with Python and FLINT. All identities, primality checks
and bounds are proved here, including correctness of the packed arithmetic.
-/


open Polynomial Finset
namespace BellCheck

/-- A bound on the number of digits and on each digit. -/
structure Small (l h : ℕ) (f : ℕ[X]) : Prop where
  zero : ∀ i, l ≤ i → f.coeff i = 0
  bd : ∀ i, f.coeff i ≤ h

variable {l m h k b : ℕ} {f g : ℕ[X]}

theorem Small.mono (hf : Small l h f) (hl : l ≤ m) (hh : h ≤ k) : Small m k f :=
  ⟨fun i hi => hf.zero i (hl.trans hi), fun i => (hf.bd i).trans hh⟩

theorem Small.add (hf : Small l h f) (hg : Small m k g) :
    Small (max l m) (h+k) (f+g) := by
  constructor
  · intro i hi
    rw [coeff_add, hf.zero i (by omega), hg.zero i (by omega), add_zero]
  · intro i
    rw [coeff_add]
    exact Nat.add_le_add (hf.bd i) (hg.bd i)

set_option maxHeartbeats 1500000 in
theorem Small.mul (hf : Small l h f) (hg : Small m k g) :
    Small (l+m-1) ((l+m)*h*k) (f*g) := by
  have hz : ∀ i, l+m-1 ≤ i → (f*g).coeff i = 0 := by
    intro i hi
    rw [coeff_mul]
    apply sum_eq_zero
    rintro ⟨u,v⟩ huv
    change f.coeff u * g.coeff v = 0
    have he : u+v=i := by simpa using huv
    by_cases h1 : l ≤ u
    · rw [hf.zero u h1, zero_mul]
    · rw [hg.zero v (by omega), mul_zero]
  refine ⟨hz, ?_⟩
  intro i
  by_cases hc : i < l+m-1
  · rw [coeff_mul]
    calc
      _ ≤ ∑ _a ∈ Finset.HasAntidiagonal.antidiagonal i, h*k :=
        sum_le_sum fun t _ => Nat.mul_le_mul (hf.bd _) (hg.bd _)
      _ = (i+1)*(h*k) := by simp
      _ ≤ (l+m)*h*k := by rw [Nat.mul_assoc (l+m)];exact Nat.mul_le_mul_right _ (by omega)
  · rw [hz i (by omega)]
    omega

theorem Small.tail (hf : Small (l+1) h f) : Small l h (divX f) := by
  constructor
  · intro i hi
    rw [coeff_divX, hf.zero _ (by omega)]
  · intro i
    rw [coeff_divX]
    exact hf.bd _

theorem Small.nil (hf : Small 0 h f) : f = 0 := by
  ext i
  rw [hf.zero _ (Nat.zero_le i), coeff_zero]

theorem horner (b : ℕ) (f : ℕ[X]) :
    f.eval b = f.coeff 0 + b * (divX f).eval b := by
  simpa only [eval_add, eval_mul, eval_X, eval_C, add_comm] using
    (congrArg (eval b) (X_mul_divX_add f)).symm

theorem Small.pack_lt (hf : Small l h f) (hb : h < b) : f.eval b < b^l := by
  induction l generalizing f with
  | zero => simp [hf.nil]
  | succ l ih =>
    rw [horner, pow_succ']
    calc
      _ < b + b * (divX f).eval b := Nat.add_lt_add_right ((hf.bd _).trans_lt hb) _
      _ = b * ((divX f).eval b + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (ih hf.tail)

noncomputable def top : ℕ → ℕ[X] → ℕ[X]
  | 0, f => f
  | n+1, f => top n (divX f)
noncomputable def low : ℕ → ℕ[X] → ℕ[X]
  | 0, _ => 0
  | n+1, f => X * low n (divX f) + C (f.coeff 0)

theorem coeff_top (d i : ℕ) (f : ℕ[X]) : (top d f).coeff i = f.coeff (i+d) := by
  induction d generalizing f with
  | zero => simp [top]
  | succ k ih => simp [top, ih, Nat.add_assoc]

theorem coeff_low (d i : ℕ) (f : ℕ[X]) :
    (low d f).coeff i = if i<d then f.coeff i else 0 := by
  induction d generalizing f i with
  | zero => simp [low]
  | succ k ih =>
    cases i with
    | zero => simp [low]
    | succ i => simp [low, ih]

theorem split_poly (d : ℕ) (f : ℕ[X]) : low d f + top d f * X ^ d = f := by
  ext i
  rw [coeff_add, coeff_low, coeff_mul_X_pow', coeff_top]
  split_ifs <;> first | omega | simp_all [Nat.sub_add_cancel]

theorem Small.low' (hf : Small l h f) (d : ℕ) : Small d h (low d f) := by
  constructor
  · intro i hi
    rw [coeff_low, if_neg (not_lt.mpr hi)]
  · intro i
    rw [coeff_low]
    split
    exacts [hf.bd _, Nat.zero_le _]

theorem Small.top' (hf : Small l h f) (d : ℕ) : Small (l-d) h (top d f) := by
  constructor
  · intro i hi
    rw [coeff_top, hf.zero _ (by omega)]
  · intro i
    rw [coeff_top]
    exact hf.bd _

set_option maxHeartbeats 1500000 in
theorem Small.pack_split (hf : Small l h f) (hb : h < b) (d : ℕ) :
    f.eval b / b^d = (top d f).eval b ∧ f.eval b % b^d = (low d f).eval b := by
  have he := congrArg (eval b) (split_poly d f).symm
  simp only [eval_add, eval_mul, eval_pow, eval_X] at he
  rw [he, Nat.mul_comm ((top d f).eval b), Nat.add_mul_div_left _ _ (pow_pos (Nat.zero_lt_of_lt hb) _),
    Nat.div_eq_of_lt ((hf.low' d).pack_lt hb), Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt ((hf.low' d).pack_lt hb), Nat.zero_add]
  exact ⟨rfl,rfl⟩

def dig (b z i : ℕ) : ℕ := z / b^i % b

theorem Small.dig_eq (hf : Small l h f) (hb : h < b) (i : ℕ) :
    dig b (f.eval b) i = f.coeff i := by
  rw [dig,(hf.pack_split hb i).1,horner,Nat.add_mul_mod_self_left,coeff_top,zero_add,
    Nat.mod_eq_of_lt ((hf.bd _).trans_lt hb)]

end BellCheck

open Polynomial
namespace BellCheck

def half (d : ℕ) := 2^d
def radix (d : ℕ) := 2^(2*d)
def blocks (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => half d - 1 + radix d * blocks d m

theorem rad_eq (d : ℕ) : radix d = half d * half d := by
  simp [radix, half, two_mul, pow_add]
theorem half_pos (d : ℕ) : 0 < half d := pow_pos (by decide) _
theorem half_le (d : ℕ) : half d ≤ radix d := by
  rw [rad_eq]
  exact Nat.le_mul_of_pos_left _ (half_pos _)

set_option maxHeartbeats 1500000 in
theorem mask_digit {u : ℕ} (d v z : ℕ) (hu : u < radix d) :
    ((u + radix d*v) / half d &&& (half d - 1 + radix d*z)) =
    u / half d + radix d * ((v / half d) &&& z) := by
  have hd := half_pos d
  have hh := half_le d
  have hb : 0 < radix d := hd.trans_le hh
  let Y := (u + radix d*v) / half d
  have h1 : Y / radix d = v / half d := by
    dsimp [Y]
    rw [Nat.div_div_eq_div_mul, mul_comm (half d), ← Nat.div_div_eq_div_mul,
      Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt hu, zero_add]
  have h0 : Y % half d = u / half d := by
    have ht : u / half d < half d :=
      (Nat.div_lt_iff_lt_mul hd).mpr (by rwa [rad_eq] at hu)
    dsimp [Y]
    rw [rad_eq, mul_assoc, Nat.add_mul_div_left _ _ hd,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht]
  let Z := half d - 1 + radix d*z
  have hZ0 : Z % radix d = half d-1 := by
    dsimp [Z]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hZ1 : Z / radix d = z := by
    dsimp [Z]
    rw [Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt (by omega), zero_add]
  have h2 : (Y &&& Z) % radix d = u / half d := by
    rw [show (Y &&& Z) % radix d = Y % radix d &&& Z % radix d from Nat.and_mod_two_pow, hZ0]
    change (Y % radix d &&& 2^d-1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (by
      change half d ∣ radix d
      rw [rad_eq]
      exact dvd_mul_right _ _)]
    exact h0
  have h3 : (Y &&& Z) / radix d = (v / half d &&& z) := by
    rw [show (Y &&& Z) / radix d = Y / radix d &&& Z / radix d from Nat.and_div_two_pow, hZ1, h1]
  exact (Nat.mod_add_div (Y &&& Z) (radix d)).symm.trans (by rw [h2, h3])

set_option maxHeartbeats 1500000 in
theorem approx {p D t : ℕ} (hp : 0 < p) (ht : t < D) :
    let q := t * (D/p) / D
    p * q ≤ t ∧ t < p*q + 2*p := by
  have hd : 0 < D := by omega
  let w := D/p
  let q := t*w/D
  have hq : q*D ≤ t*w := Nat.div_mul_le_self _ _
  have hq' : t*w < (q+1)*D := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
  have hw : w*p ≤ D := Nat.div_mul_le_self _ _
  have hw' : D < (w+1)*p := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
  change p*q ≤ t ∧ t < p*q+2*p
  constructor
  · apply Nat.le_of_mul_le_mul_right _ hd
    calc p*q*D = q*D*p := by ring
         _ ≤ t*w*p := Nat.mul_le_mul_right _ hq
         _ = t*(w*p) := mul_assoc _ _ _
         _ ≤ t*D := Nat.mul_le_mul_left _ hw
  · apply Nat.lt_of_mul_lt_mul_right (a := D)
    calc
      t*D ≤ t*((w+1)*p) := Nat.mul_le_mul_left _ hw'.le
      _ = (t*w+t)*p := by ring
      _ < ((q+1)*D+D)*p := Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add hq' ht) hp
      _ = (p*q+2*p)*D := by ring

def tidy (d l p z : ℕ) : ℕ :=
  z - p * ((z * (half d / p) / half d) &&& blocks d l)

noncomputable def red (p : ℕ) (f : ℕ[X]) : (ZMod p)[X] :=
  f.map (Nat.castRingHom (ZMod p))

set_option maxHeartbeats 1500000 in
theorem tidy_ok {p d l h : ℕ} {f : ℕ[X]} (hp : 0 < p)
    (hh : h < half d) (hf : Small l h f) :
    ∃ r : ℕ[X], Small l (2*p) r ∧
      tidy d l p (f.eval (radix d)) = r.eval (radix d) ∧ red p r = red p f := by
  induction l generalizing f with
  | zero =>
    exact ⟨0,⟨by simp,by simp⟩,by simp [hf.nil,tidy],by rw [hf.nil]⟩
  | succ l ih =>
    obtain ⟨s, hs, he, hm⟩ := ih hf.tail
    let t := f.coeff 0
    let w := half d / p
    let q := t*w/half d
    have ht : t < half d := (hf.bd _).trans_lt hh
    have hq : p*q ≤ t ∧ t < p*q+2*p := approx hp ht
    have hu : t*w < radix d := by
      rw [rad_eq]
      exact Nat.mul_lt_mul_of_lt_of_le ht (Nat.div_le_self _ _) (half_pos _)
    refine ⟨X*s + C (t-p*q), ⟨?_,?_⟩, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero => omega
      | succ i => simp [hs.zero i (by omega)]
    · intro i
      cases i with
      | zero => simp;omega
      | succ i => simpa using hs.bd i
    · rw [tidy,horner,blocks,add_mul,Nat.mul_assoc (radix d),mask_digit _ _ _ hu,
        eval_add,eval_mul,eval_X,eval_C,← he,tidy]
      have hv : p * ((divX f).eval (radix d) * (half d / p) / half d &&& blocks d l)
          ≤ (divX f).eval (radix d) := by
        let a := (divX f).eval (radix d)
        have hz : p * (a*w/half d) ≤ a := by
          apply Nat.le_of_mul_le_mul_right _ (half_pos d)
          rw [Nat.mul_assoc]
          calc
            _ ≤ p*(a*w) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
            _ = a*(w*p) := by ring
            _ ≤ a * half d := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
        exact (Nat.mul_le_mul_left p Nat.and_le_left).trans hz
      rw [mul_add p, mul_left_comm p (radix d), Nat.mul_sub (radix d)]
      have hvm := Nat.mul_le_mul_left (radix d) hv
      change t + _ - (p * q + _) = _
      omega
    · have ht' : ((t-p*q : ℕ) : ZMod p) = (t : ZMod p) := by
        rw [Nat.cast_sub hq.1]
        simp
      calc
        _ = X * red p s + C (t : ZMod p) := by
          simp [red]
          simpa using congrArg (C : ZMod p →+* (ZMod p)[X]) ht'
        _ = red p f := by
          rw [hm]
          simpa [red,t] using congrArg (red p) (X_mul_divX_add f)

end BellCheck


open Polynomial
namespace BellCheck

variable {p n l h : ℕ} {f g : ℕ[X]}

@[simp] theorem red_coeff (p : ℕ) (f : ℕ[X]) (i : ℕ) :
    (red p f).coeff i = (f.coeff i : ZMod p) := by simp [red]

theorem Small.deg (hf : Small l h f) (hl : 0 < l) (p : ℕ) :
    (red p f).natDegree < l := by
  by_cases hz : red p f = 0
  · simpa [hz] using hl
  rw [natDegree_lt_iff_degree_lt hz, degree_lt_iff_coeff_zero]
  intro i hi
  rw [red_coeff,hf.zero i hi,Nat.cast_zero]

theorem red_low (h : (red p f).natDegree < n) : red p (low n f) = red p f := by
  ext i
  rw [red_coeff,coeff_low]
  split
  · rw [red_coeff]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : (red p f).natDegree < i),Nat.cast_zero]

set_option maxHeartbeats 1500000 in
theorem deg_triple {R : Type*} [CommRing R] [IsDomain R] {P J A L Q : R[X]}
    (hn : 1 < n) (hp : P.natDegree < 2*n)
    (ha : A.natDegree ≤ n) (hl : L.natDegree < 2*n)
    (hh : (J*A+X^(2*n)).natDegree < n)
    (hq : L + Q*X^(2*n) = P*J) : (P+Q*A).natDegree < n := by
  have hi : (P+Q*A)*X^(2*n) = P*(J*A+X^(2*n))-L*A := by
    linear_combination A * hq
  have hb : ((P+Q*A)*X^(2*n)).natDegree < 3*n := by
    rw [hi]
    refine lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt ?_ ?_)
    · exact natDegree_mul_le.trans_lt (by omega)
    · exact natDegree_mul_le.trans_lt (by omega)
  by_cases he : P+Q*A=0
  · simp [he];omega
  rw [natDegree_mul he (pow_ne_zero _ X_ne_zero),natDegree_X_pow] at hb
  omega

/-- The configuration stores the packed *negative* modulus and an approximate
inverse in the reverse direction. If A is the negative modulus, then J*A
agrees with -X^(2n) in every degree at least n. -/
structure Spec where
  n : ℕ
  p : ℕ
  d : ℕ
  a : ℕ
  j : ℕ

def pbound (n p : ℕ) := (n+n)*(2*p)*(2*p)
def qbound (n p : ℕ) := (n+n-1+(n+1))*pbound n p*p
def tbound (n p : ℕ) := pbound n p + (n-1+(n+1))*qbound n p*p

structure Good (c : Spec) (A J : ℕ[X]) : Prop where
  hn : 1 < c.n
  hp : c.p.Prime
  room : tbound c.n c.p < half c.d
  roomQ : qbound c.n c.p < radix c.d
  roomXY : 2*c.p < radix c.d
  sa : Small (c.n+1) c.p A
  sj : Small (c.n+1) c.p J
  ea : c.a = A.eval (radix c.d)
  ej : c.j = J.eval (radix c.d)
  rev : (red c.p J * red c.p A + X^(2*c.n)).natDegree < c.n

def times (c : Spec) (x y : ℕ) : ℕ :=
  let P := x*y
  let Q := (P*c.j) / radix c.d ^ (2*c.n)
  let T := (P+Q*c.a) % radix c.d ^ c.n
  tidy c.d c.n c.p T

variable {c : Spec} {A J : ℕ[X]}
set_option maxHeartbeats 1500000 in
theorem Good.mul_ok (hc : Good c A J)
    (hf : Small c.n (2*c.p) f) (hg : Small c.n (2*c.p) g) :
    ∃ r q : ℕ[X], Small c.n (2*c.p) r ∧
      times c (f.eval (radix c.d)) (g.eval (radix c.d)) = r.eval (radix c.d) ∧
      red c.p r = red c.p f * red c.p g + red c.p q * red c.p A := by
  let b := radix c.d
  let P := f*g
  let Q := top (2*c.n) (P*J)
  let T := P+Q*A
  have hn := hc.hn
  have : Fact c.p.Prime := ⟨hc.hp⟩
  have hP : Small (c.n+c.n-1) (pbound c.n c.p) P := hf.mul hg
  have hJ : Small (c.n+c.n-1+(c.n+1)-1) (qbound c.n c.p) (P*J) := hP.mul hc.sj
  have hQ : Small (c.n-1) (qbound c.n c.p) Q :=
    ((hJ.top' (2*c.n)).mono (by omega) le_rfl)
  have hT : Small (2*c.n) (tbound c.n c.p) T :=
    (hP.add (hQ.mul hc.sa)).mono (by omega) le_rfl
  have hb : tbound c.n c.p < b := hc.room.trans_le (half_le _)
  have e : times c (f.eval b) (g.eval b) = tidy c.d c.n c.p ((low c.n T).eval b) := by
    change tidy c.d c.n c.p ((f.eval b*g.eval b+
        ((f.eval b*g.eval b*c.j)/b^(2*c.n))*c.a)%b^c.n) = _
    rw [hc.ej,hc.ea]
    change tidy c.d c.n c.p ((f.eval b*g.eval b+
        ((f.eval b*g.eval b*J.eval b)/b^(2*c.n))*A.eval b)%b^c.n) = _
    rw [← eval_mul, ← eval_mul, (hJ.pack_split hc.roomQ (2*c.n)).1,
      ← eval_mul, ← eval_add, (hT.pack_split hb c.n).2]
  obtain ⟨r,hr,he,hm⟩ := tidy_ok hc.hp.pos hc.room (hT.low' c.n)
  refine ⟨r,Q,hr,e.trans he,?_⟩
  have hi : (red c.p P+red c.p Q*red c.p A).natDegree < c.n := by
    let L := low (2*c.n) (P*J)
    apply deg_triple (L := red c.p L) hc.hn ((hP.deg (by omega) _).trans_le (by omega))
      (Nat.le_of_lt_succ (hc.sa.deg (by omega) _))
      ((hJ.low' _).deg (by omega) _) hc.rev
    simpa only [red, L, Q, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_X] using
      congrArg (red c.p) (split_poly (2*c.n) (P*J))
  have ht : (red c.p T).natDegree < c.n := by simpa [red,T] using hi
  rw [hm,red_low ht]
  simp [red,T,P]

end BellCheck


open Polynomial
namespace BellCheck

def xp (c : Spec) (x : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => x
  | t+1, e =>
    if e ≤ 1 then x else
    let y := xp c x t (e/2)
    let z := times c y y
    if e%2 == 0 then z else times c x z

def subX (c : Spec) (x : ℕ) : ℕ :=
  tidy c.d c.n c.p (x + radix c.d * (c.p-1))

def sweep (c : Spec) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | m+1, x, acc =>
    let y := xp c x 17 c.p
    sweep c m y (times c (subX c y) acc)

variable {K : Type} [Field K] {p : ℕ}
variable {c : Spec} {A J : ℕ[X]}
variable {φ : (ZMod c.p)[X] →+* K}

def Rep {c : Spec} (φ : (ZMod c.p)[X] →+* K) (z : ℕ) (v : K) : Prop :=
  ∃ f : ℕ[X], Small c.n (2*c.p) f ∧ z = f.eval (radix c.d) ∧ φ (red c.p f) = v

variable {x y a : ℕ} {u v w : K}

theorem rep_mul (hc : Good c A J) (hφ : φ (red c.p A) = 0)
    (hx : Rep (c := c) φ x u) (hy : Rep (c := c) φ y v) :
    Rep (c := c) φ (times c x y) (u*v) := by
  obtain ⟨f,hf,rfl,hu⟩ := hx
  obtain ⟨g,hg,rfl,hv⟩ := hy
  obtain ⟨r,q,hr,he,hm⟩ := hc.mul_ok hf hg
  exact ⟨r,hr,he,by rw [hm,map_add,map_mul,map_mul,hφ,hu,hv,mul_zero,add_zero]⟩

theorem rep_pow (hc : Good c A J) (hφ : φ (red c.p A) = 0)
    (hx : Rep (c := c) φ x u) {e t : ℕ} (he : 0 < e) (ht : e < 2^t) :
    Rep (c := c) φ (xp c x t e) (u^e) := by
  induction t generalizing e with
  | zero => simp at ht; omega
  | succ t ih =>
    rw [xp]
    split
    · have : e=1 := by omega
      rwa [this,pow_one]
    · rw [pow_succ] at ht
      have h := ih (e := e/2) (by omega) (by omega)
      have hs := rep_mul hc hφ h h
      split
      · rename_i hev
        simp at hev
        rw [← pow_add] at hs
        rwa [show e / 2 + e / 2 = e by omega] at hs
      · rename_i hodd
        simp at hodd
        have hh := rep_mul hc hφ hx hs
        rw [← pow_add, ← pow_succ', show e/2+e/2+1=e by omega] at hh
        exact hh

theorem repX (hc : Good c A J) :
    Rep (c := c) φ (radix c.d) (φ X) := by
  refine ⟨X,⟨?_,?_⟩,by simp,by simp [red]⟩
  · intro i hi
    have := hc.hn
    rw [coeff_X, if_neg (by omega)]
  · intro i
    have := hc.hp.pos
    rw [coeff_X]
    split <;> omega

theorem rep_one (hc : Good c A J) : Rep (c := c) φ 1 1 := by
  refine ⟨1,⟨?_,?_⟩,by simp,by simp [red]⟩
  · intro i hi
    have := hc.hn
    rw [coeff_one, if_neg (by omega)]
  · intro i
    have := hc.hp.pos
    rw [coeff_one]
    split <;> omega

set_option maxHeartbeats 1500000 in
theorem rep_subX (hc : Good c A J) (hr : 2*c.p + c.p < half c.d)
    (hx : Rep (c := c) φ x u) : Rep (c := c) φ (subX c x) (u-φ X) := by
  obtain ⟨f,hf,rfl,hu⟩ := hx
  let g : ℕ[X] := X * C (c.p-1)
  have hg : Small c.n c.p g := by
    constructor
    · intro i hi
      have := hc.hn
      simp [g,coeff_X,show 1 ≠ i by omega]
    · intro i
      simp [g,coeff_X]
      split <;> simp
  have hfg : Small c.n (2*c.p+c.p) (f+g) :=
    (hf.add hg).mono (max_self _).le le_rfl
  obtain ⟨r,hr',he,hm⟩ := tidy_ok hc.hp.pos hr hfg
  refine ⟨r,hr',?_,?_⟩
  · simpa only [subX, g, eval_add, eval_mul, eval_C, eval_X] using he
  · have hn : ((c.p-1:ℕ) : ZMod c.p) = -1 := by
      rw [Nat.cast_sub hc.hp.pos];simp
    have hneg : red c.p g = -X := by
      simp only [red,g,Polynomial.map_mul,map_C,map_X]
      change X * C ((c.p-1:ℕ) : ZMod c.p) = _
      rw [hn]
      simp
    have ha : red c.p (f+g) = red c.p f + red c.p g := by simp [red]
    rw [hm,ha,hneg,map_add,map_neg,hu,sub_eq_add_neg]

theorem sweep_ok (hc : Good c A J) (hφ : φ (red c.p A) = 0)
    (hr : 2*c.p+c.p < half c.d) (ht : c.p < 2^17)
    (m : ℕ) (hx : Rep (c := c) φ x u) (ha : Rep (c := c) φ a v) :
    ∃ r : K, Rep (c := c) φ (sweep c m x a) r ∧
      (r ≠ 0 → v ≠ 0 ∧ ∀ i : ℕ, 0 < i → i ≤ m → u^(c.p^i) ≠ φ X) := by
  induction m generalizing x u a v with
  | zero =>
    exact ⟨v,ha,fun h => ⟨h,fun i hi hle => by omega⟩⟩
  | succ m ih =>
    have hy := rep_pow hc hφ hx hc.hp.pos ht
    have hprod := rep_mul hc hφ (rep_subX hc hr hy) ha
    obtain ⟨r,hrep,he⟩ := ih hy hprod
    refine ⟨r,hrep,fun hne => ?_⟩
    obtain ⟨hm,hq⟩ := he hne
    refine ⟨right_ne_zero_of_mul hm, ?_⟩
    rintro (_|i) hi hle
    · omega
    by_cases hi' : i=0
    · rw [hi',pow_one]
      exact sub_ne_zero.mp (left_ne_zero_of_mul hm)
    rw [pow_succ',pow_mul]
    exact hq i (by omega) (by omega)

end BellCheck

open Polynomial
namespace BellCheck

/-- Decode digits in base p and space them out for multiplication. -/
def unpack (p b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | m+1, z => z%p + b * unpack p b m (z/p)

theorem unpack_ok {p : ℕ} (hp : 0 < p) (b m z : ℕ) :
    ∃ f : ℕ[X], Small m p f ∧ unpack p b m z = f.eval b := by
  induction m generalizing z with
  | zero => exact ⟨0,⟨by simp,by simp⟩,by simp [unpack]⟩
  | succ m ih =>
    obtain ⟨f,hf,he⟩ := ih (z/p)
    refine ⟨X*f + C (z%p),⟨?_,?_⟩,?_⟩
    · rintro (_|i) hi
      · omega
      · simp [hf.zero i (by omega)]
    · rintro (_|i)
      · simp only [coeff_add,coeff_X_mul_zero,zero_add,coeff_C_zero]
        exact (Nat.mod_lt _ hp).le
      · simpa using hf.bd i
    · simp [unpack, he, add_comm]

def allNat (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | m+1 => f m && allNat f m

theorem allNat_ok {f : ℕ → Bool} {m : ℕ} (h : allNat f m = true) :
    ∀ i < m, f i = true := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [allNat,Bool.and_eq_true] at h
    intro i hi
    by_cases he : i=m
    · exact he.symm ▸ h.1
    · exact ih h.2 _ (by omega)

def revTest (c : Spec) : Bool :=
  let b := radix c.d
  let z := c.j*c.a+b^(2*c.n)
  allNat (fun i => dig b z (c.n+i) % c.p == 0) (c.n+1)

def oneTest (c : Spec) (z : ℕ) : Bool :=
  allNat (fun i => dig (radix c.d) z i % c.p == (if i=0 then 1 else 0)) c.n

variable {c : Spec} {A J f : ℕ[X]}

set_option maxHeartbeats 1500000 in
theorem revTest_ok (hn : 1 < c.n) (_hp : c.p.Prime)
    (sa : Small (c.n+1) c.p A) (sj : Small (c.n+1) c.p J)
    (ea : c.a = A.eval (radix c.d)) (ej : c.j = J.eval (radix c.d))
    (hb : (c.n+1+(c.n+1))*c.p*c.p+1 < radix c.d)
    (ht : revTest c = true) :
    (red c.p J * red c.p A + X^(2*c.n)).natDegree < c.n := by
  have hx : Small (2*c.n+1) 1 (X^(2*c.n)) := by
    constructor
    · intro i hi
      simp [coeff_X_pow, show i ≠ 2*c.n by omega]
    · intro i
      rw [coeff_X_pow]; split <;> omega
  let P := J*A+X^(2*c.n)
  have hP : Small (2*c.n+1) ((c.n+1+(c.n+1))*c.p*c.p+1) P :=
    ((sj.mul sa).add hx).mono (by omega) le_rfl
  have hr : red c.p J * red c.p A + X^(2*c.n) = red c.p P := by
    simp [red,P]
  rw [hr]
  by_cases hz : red c.p P = 0
  · rw [hz,natDegree_zero];omega
  rw [natDegree_lt_iff_degree_lt hz,degree_lt_iff_coeff_zero]
  intro i hi
  rw [red_coeff]
  by_cases hh : 2*c.n+1 ≤ i
  · rw [hP.zero i hh,Nat.cast_zero]
  have ht' := allNat_ok ht (i-c.n) (by omega)
  change (dig (radix c.d) (c.j*c.a+radix c.d^(2*c.n)) (c.n+(i-c.n)) % c.p == 0) = true at ht'
  rw [beq_iff_eq,add_tsub_cancel_of_le hi,ej,ea,← eval_mul,← eval_X_pow,
    ← eval_add, hP.dig_eq hb] at ht'
  exact (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero ht')

set_option maxHeartbeats 1500000 in
theorem oneTest_ok (hc : Good c A J) {z : ℕ} (hf : Small c.n (2*c.p) f)
    (he : z = f.eval (radix c.d)) (ht : oneTest c z = true) : red c.p f = 1 := by
  have hn := hc.hn
  ext i
  rw [red_coeff,coeff_one]
  by_cases hi : i < c.n
  · have h := allNat_ok ht i hi
    change (dig (radix c.d) z i % c.p == (if i=0 then 1 else 0)) = true at h
    rw [beq_iff_eq,he,hf.dig_eq hc.roomXY] at h
    rw [← ZMod.natCast_mod (f.coeff i) c.p,h]
    split <;> simp_all
  · rw [hf.zero i (by omega), Nat.cast_zero, if_neg (by omega)]

def endTest (c : Spec) (w : ℕ) : Bool :=
  oneTest c (sweep c (c.n/2) (radix c.d) (unpack c.p (radix c.d) c.n w))

theorem forbid (hc : Good c A J) (hr : 2*c.p+c.p < half c.d)
    (ht : c.p < 2^17) {w : ℕ} (he : endTest c w = true)
    {K : Type} [Field K] (φ : (ZMod c.p)[X] →+* K) (hφ : φ (red c.p A) = 0) :
    ∀ i : ℕ, 0 < i → i ≤ c.n/2 → (φ X)^(c.p^i) ≠ φ X := by
  obtain ⟨f,hf,hv⟩ := unpack_ok hc.hp.pos (radix c.d) c.n w
  have hs : Rep (c := c) φ (unpack c.p (radix c.d) c.n w) (φ (red c.p f)) :=
    ⟨f,hf.mono le_rfl (by omega),hv,rfl⟩
  obtain ⟨r,⟨g,hg,hj,hd⟩,hr'⟩ := sweep_ok hc hφ hr ht (c.n/2) (repX hc) hs
  have ho := oneTest_ok hc hg hj he
  rw [ho,map_one] at hd
  exact (hr' (hd ▸ one_ne_zero)).2

end BellCheck

open Polynomial
namespace BellCheck

theorem root_period {p : ℕ} [Fact p.Prime] {g : (ZMod p)[X]}
    (hg : Irreducible g) :
    AdjoinRoot.mk g X ^ (p ^ g.natDegree) = AdjoinRoot.mk g X := by
  have : Fact (Irreducible g) := ⟨hg⟩
  let e := (AdjoinRoot.powerBasis hg.ne_zero).basis.equivFun.toEquiv
  let := Fintype.ofEquiv _ e.symm
  have hc : Fintype.card (AdjoinRoot g) = p ^ g.natDegree := by
    rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin, ZMod.card,
      AdjoinRoot.powerBasis_dim]
  rw [← hc]
  exact FiniteField.pow_card _

variable {c : Spec} {A J : ℕ[X]}
set_option maxHeartbeats 1500000 in
theorem prove_irreducible (hc : Good c A J) (hr : 2*c.p+c.p < half c.d)
    (ht : c.p < 2^17) {w : ℕ} (he : endTest c w = true)
    (F : (ZMod c.p)[X]) (hF : red c.p A = -F) (hd : F.natDegree = c.n) :
    Irreducible F := by
  have : Fact c.p.Prime := ⟨hc.hp⟩
  have hn := hc.hn
  have hz : F ≠ 0 := by
    intro h
    rw [h,natDegree_zero] at hd
    omega
  have hs : ∀ g : (ZMod c.p)[X], g ∣ F → g.natDegree ≤ c.n/2 → IsUnit g := by
    intro g hg hl
    by_contra hu
    obtain ⟨h,_,hi,hg'⟩ := exists_monic_irreducible_factor g hu
    have hh := dvd_trans hg' hg
    have ha : Fact (Irreducible h) := ⟨hi⟩
    have he' : AdjoinRoot.mk h (red c.p A) = 0 := by
      rw [hF,map_neg,AdjoinRoot.mk_eq_zero.mpr hh,neg_zero]
    exact forbid hc hr ht he (AdjoinRoot.mk h) he' _ hi.natDegree_pos
      ((natDegree_le_of_dvd hg' (ne_zero_of_dvd_ne_zero hz hg)).trans hl) (root_period hi)
  refine ⟨not_isUnit_of_natDegree_pos F (by omega), ?_⟩
  intro g h heq
  have hd1 := ne_zero_of_dvd_ne_zero hz (show g ∣ F from ⟨h,heq⟩)
  have hd2 := ne_zero_of_dvd_ne_zero hz (show h ∣ F from ⟨g,by rw [heq,mul_comm]⟩)
  rw [heq,natDegree_mul hd1 hd2] at hd
  by_cases hsmall : g.natDegree ≤ c.n / 2
  · exact Or.inl (hs g ⟨h,heq⟩ hsmall)
  · exact Or.inr (hs h ⟨g,by rw [heq,mul_comm]⟩ (by omega))

/-- The checker uses one prime and two packed coefficient lists. -/
def verify (c : Spec) (w : ℕ) : Prop :=
  1<c.n ∧ c.p.Prime ∧ c.p<2^17 ∧ tbound c.n c.p < half c.d ∧
  qbound c.n c.p < radix c.d ∧ 2*c.p < radix c.d ∧ 2*c.p+c.p < half c.d ∧
  (c.n+1+(c.n+1))*c.p*c.p+1 < radix c.d ∧
  revTest c = true ∧ endTest c w = true

def primeTest (p : ℕ) : Bool :=
  decide (2 ≤ p) && allNat (fun i => p % (i+2) != 0) (Nat.sqrt p - 1)

theorem primeTest_iff (p : ℕ) : p.Prime ↔ primeTest p = true := by
  rw [Nat.prime_def_le_sqrt,primeTest,Bool.and_eq_true,decide_eq_true_eq]
  apply and_congr_right
  intro _
  constructor
  · intro h
    suffices hu : ∀ n ≤ Nat.sqrt p - 1, allNat (fun i => p%(i+2) != 0) n = true from
      hu _ le_rfl
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [allNat,Bool.and_eq_true,bne_iff_ne]
      exact ⟨fun h0 => h (n+2) (by omega) (by omega) (Nat.dvd_of_mod_eq_zero h0),
        ih (by omega)⟩
  · intro h i hi hi' hdiv
    have ht := allNat_ok h (i-2) (by omega)
    simp [Nat.sub_add_cancel hi, Nat.mod_eq_zero_of_dvd hdiv] at ht

instance (c : Spec) (w : ℕ) : Decidable (verify c w) := by
  letI : Decidable c.p.Prime := decidable_of_iff' _ (primeTest_iff c.p)
  unfold verify
  infer_instance

set_option maxHeartbeats 1500000 in
theorem verify_ok {w z : ℕ} (hv : verify c w)
    (sa : Small (c.n+1) c.p A) (ea : c.a = A.eval (radix c.d))
    (ej : c.j = unpack c.p (radix c.d) (c.n+1) z)
    (F : (ZMod c.p)[X]) (ha : red c.p A = -F) (hd : F.natDegree = c.n) :
    Irreducible F := by
  obtain ⟨hn,hp,ht,hr,hq,hh,hu,hb,hm,he⟩ := hv
  obtain ⟨J,sj,hj⟩ := unpack_ok hp.pos (radix c.d) (c.n+1) z
  have hJ := ej.trans hj
  have hc : Good c A J :=
    ⟨hn,hp,hr,hq,hh,sa,sj,ea,hJ,revTest_ok hn hp sa sj ea hJ hb hm⟩
  exact prove_irreducible hc hu ht he F ha hd

end BellCheck

namespace BellCheck
def bump (k last : ℕ) : List ℕ → List ℕ
  | [] => [last]
  | v::L => (k*v + last) :: bump (k+1) v L
def S : ℕ → List ℕ
  | 0 => [1]
  | n+1 => bump 1 0 (S n)
def bits (b p : ℕ) : List ℕ → ℕ
  | [] => 0
  | x::L => p-x%p + b*bits b p L

def build (n p d z : ℕ) : Spec :=
  ⟨n,p,d,bits (radix d) p (S n),unpack p (radix d) (n+1) z⟩
def chk (n p d z w : ℕ) : Prop := verify (build n p d z) w
instance (n p d z w : ℕ) : Decidable (chk n p d z w) := by
  unfold chk
  infer_instance

open Polynomial Finset

def at0 (L : List ℕ) (i : ℕ) := (L[i]?).getD 0

theorem bump_len (L : List ℕ) (k a : ℕ) : (bump k a L).length = L.length + 1 := by
  induction L generalizing k a with
  | nil => simp [bump]
  | cons x xs ih => simp [bump,ih]

theorem S_len (n : ℕ) : (S n).length = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [S,bump_len,ih]

theorem bump_get (L : List ℕ) (k a i : ℕ) :
    at0 (bump k a L) i = (k+i) * at0 L i + (if i=0 then a else at0 L (i-1)) := by
  induction L generalizing k a i with
  | nil => cases i <;> simp [at0,bump]
  | cons x xs ih =>
    cases i with
    | zero => simp [at0,bump]
    | succ i =>
      change at0 (bump (k+1) x xs) i = _
      rw [ih]
      cases i <;> simp [at0,Nat.add_left_comm,Nat.add_comm]

theorem S_get (n i : ℕ) : at0 (S n) i = Nat.stirlingSecond (n+1) (i+1) := by
  induction n generalizing i with
  | zero =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [Nat.stirlingSecond_eq_zero_of_lt (by omega)]
      rfl
  | succ n ih =>
    rw [S,bump_get,Nat.stirlingSecond_succ_succ]
    cases i <;> simp [ih,add_comm,add_left_comm]

noncomputable def negList (p : ℕ) : List ℕ → ℕ[X]
  | [] => 0
  | v::L => C (p-v%p) + X*negList p L

theorem neg_ok (p b : ℕ) (L : List ℕ) :
    Small L.length p (negList p L) ∧ bits b p L = (negList p L).eval b := by
  induction L with
  | nil => exact ⟨⟨by simp [negList],by simp [negList]⟩,by simp [bits,negList]⟩
  | cons v L ih =>
    refine ⟨⟨?_,?_⟩,by simp [bits,negList,ih.2]⟩
    · rintro (_|i) hi
      · simp at hi
      · simp only [List.length_cons] at hi
        simp [negList,ih.1.zero i (by omega)]
    · rintro (_|i)
      · simp [negList]
      · simpa [negList] using ih.1.bd i

theorem neg_coeff (p : ℕ) (hp : 0 < p) (L : List ℕ) (i : ℕ) :
    (red p (negList p L)).coeff i = -(at0 L i : ZMod p) := by
  induction L generalizing i with
  | nil => simp [red,negList,at0]
  | cons v L ih =>
    rw [red_coeff]
    cases i with
    | zero =>
      simp only [negList, coeff_add,coeff_C_zero,coeff_X_mul_zero,add_zero]
      rw [Nat.cast_sub (Nat.mod_lt v hp).le]
      simp [at0]
    | succ i =>
      simpa [negList,at0,red_coeff] using ih i

noncomputable def touchard (R : Type) [CommRing R] (n : ℕ) : R[X] :=
  ∑ k ∈ range (n+1), C (Nat.stirlingSecond (n+1) (k+1) : R) * X^k

set_option maxHeartbeats 1500000 in
theorem neg_row (p n : ℕ) (hp : 0 < p) :
    red p (negList p (S n)) = -touchard (ZMod p) n := by
  ext i
  rw [neg_coeff p hp,S_get,coeff_neg,touchard,finsetSum_coeff]
  by_cases hi : i<n+1
  · rw [Finset.sum_eq_single_of_mem i (mem_range.mpr hi)]
    · simp
    · intro j _ hji
      simp [coeff_X_pow,hji.symm]
  · rw [Nat.stirlingSecond_eq_zero_of_lt (by omega),Nat.cast_zero]
    rw [Finset.sum_eq_zero]
    intro j hj
    have := mem_range.mp hj
    simp [coeff_X_pow,show i ≠ j by omega]

set_option maxHeartbeats 1500000 in
theorem touchard_monic (R : Type) [CommRing R] [Nontrivial R] (n : ℕ) :
    (touchard R n).Monic ∧ (touchard R n).natDegree = n := by
  rw [touchard,sum_range_succ, Nat.stirlingSecond_self, Nat.cast_one, map_one, one_mul, add_comm]
  have hh : (∑ k ∈ range n, C (Nat.stirlingSecond (n+1) (k+1) : R) * X^k).degree < ↑n := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => C (Nat.stirlingSecond (n+1) (k+1) : R) * X^k)]
    exact degree_sum_fin_lt _
  refine ⟨monic_X_pow_add hh, natDegree_eq_of_degree_eq_some ?_⟩
  rw [degree_add_eq_left_of_degree_lt,degree_X_pow]
  rwa [degree_X_pow]

set_option maxHeartbeats 1500000 in
theorem check_ok (n p d z w : ℕ) (hv : chk n p d z w) : Irreducible (touchard ℚ n) := by
  have hp : Fact p.Prime := ⟨hv.2.1⟩
  have h : Irreducible (touchard (ZMod p) n) := by
    obtain ⟨hs,he⟩ := neg_ok p (radix d) (S n)
    rw [S_len] at hs
    exact verify_ok (c := build n p d z) (z := z) hv hs he rfl _
      (neg_row p n hp.out.pos) (touchard_monic (ZMod p) n).2
  have hZ := (touchard_monic ℤ n).1
  have hi : Irreducible (touchard ℤ n) := by
    apply Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod p)) _ hZ
    simpa [touchard,Polynomial.map_sum] using h
  have hh : Irreducible ((touchard ℤ n).map (algebraMap ℤ ℚ)) :=
    hZ.irreducible_iff_irreducible_map_fraction_map.mp hi
  simpa [touchard,Polynomial.map_sum] using hh

end BellCheck

namespace BellCheck
open Polynomial

private theorem first_one : Irreducible (touchard ℚ 1) := by
  obtain ⟨hm,hd⟩ := touchard_monic ℚ 1
  apply Polynomial.irreducible_of_degree_eq_one
  rw [degree_eq_natDegree hm.ne_zero,hd,Nat.cast_one]

private def SpanOK (l h : ℕ) : Prop := ∀ n : ℕ, l ≤ n → n ≤ h → Irreducible (touchard ℚ n)

private theorem singleOK (l : ℕ) (h : Irreducible (touchard ℚ l)) : SpanOK l l := by
  intro n h1 h2
  exact (le_antisymm h1 h2) ▸ h

private theorem joinOK {l m h : ℕ} (h1 : SpanOK l m) (h2 : SpanOK (m+1) h) : SpanOK l h := by
  intro n hl hh
  by_cases hnm : n ≤ m
  · exact h1 _ hl hnm
  · exact h2 _ (by omega) hh

private theorem block1 : SpanOK 1 1 := singleOK 1 first_one

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem blk1to38 : SpanOK 1 38 :=
  (@joinOK 1 19 38
    (@joinOK 1 10 19
      (@joinOK 1 5 10
        (@joinOK 1 3 5
          (@joinOK 1 2 3
            (@joinOK 1 1 2
              block1
              (singleOK 2 (check_ok 2 2 13 0x6 0x1 (by decide +kernel))))
            (singleOK 3 (check_ok 3 2 15 0xb 0x3 (by decide +kernel))))
          (@joinOK 4 4 5
            (singleOK 4 (check_ok 4 3 18 0x8b 0x10 (by decide +kernel)))
            (singleOK 5 (check_ok 5 2 17 0x35 0x12 (by decide +kernel)))))
        (@joinOK 6 8 10
          (@joinOK 6 7 8
            (@joinOK 6 6 7
              (singleOK 6 (check_ok 6 2 18 0x79 0x28 (by decide +kernel)))
              (singleOK 7 (check_ok 7 13 29 0x728e4bb 0x534958 (by decide +kernel))))
            (singleOK 8 (check_ok 8 5 24 0xbc8bb 0x4bc46 (by decide +kernel))))
          (@joinOK 9 9 10
            (singleOK 9 (check_ok 9 2 20 0x3ca 0x1a4 (by decide +kernel)))
            (singleOK 10 (check_ok 10 17 32 0x33de9df0dc1 0xb2f8b6fa76 (by decide +kernel))))))
      (@joinOK 11 15 19
        (@joinOK 11 13 15
          (@joinOK 11 12 13
            (@joinOK 11 11 12
              (singleOK 11 (check_ok 11 2 20 0xb1d 0x5f2 (by decide +kernel)))
              (singleOK 12 (check_ok 12 11 31 0x57ea3f2ee21 0x116dee778d (by decide +kernel))))
            (singleOK 13 (check_ok 13 131 45 0xe27ae72adda75497ac14005 0x75c50393533824d243f8f0b (by decide +kernel))))
          (@joinOK 14 14 15
            (singleOK 14 (check_ok 14 2 22 0x7f86 0xe60 (by decide +kernel)))
            (singleOK 15 (check_ok 15 7 29 0x82fa82fefb2 0x2a14a3a32e9 (by decide +kernel)))))
        (@joinOK 16 17 19
          (@joinOK 16 16 17
            (singleOK 16 (check_ok 16 97 44 0x4d7681889955cd59a6aaea755be 0x2998eed373237a542f0b4316b6e (by decide +kernel)))
            (singleOK 17 (check_ok 17 73 43 0x47b22f13016c77042a2da9cb55a 0x1f76d04295c6ec3d433c86e047e (by decide +kernel))))
          (@joinOK 18 18 19
            (singleOK 18 (check_ok 18 2 23 0x6ddcf 0x21767 (by decide +kernel)))
            (singleOK 19 (check_ok 19 127 47 0x29a4d5f26823c006790c5fbfbdd5954b0f 0xa5014faba3242814ae22873cfe757dae7 (by decide +kernel)))))))
    (@joinOK 20 29 38
      (@joinOK 20 24 29
        (@joinOK 20 22 24
          (@joinOK 20 21 22
            (@joinOK 20 20 21
              (singleOK 20 (check_ok 20 13 34 0x7b43ee54c1355550677 0x3d6db6c631e7e18263 (by decide +kernel)))
              (singleOK 21 (check_ok 21 109 46 0x83f3ab7a82059c09603336598cc7fbbc5a46 0x30f56dfd24a5d57bd80ed5fcc22c2f0ff16e (by decide +kernel))))
            (singleOK 22 (check_ok 22 47 42 0x76f6bd93eb8a7508e7efcd875d9114f 0x23599297e9fbac0a88b425624c7b583 (by decide +kernel))))
          (@joinOK 23 23 24
            (singleOK 23 (check_ok 23 2 24 0x8b019d 0x392eb6 (by decide +kernel)))
            (singleOK 24 (check_ok 24 41 41 0x28877f8fde9e1466147a7e53093fa0825 0xaea2cec2df0fc5666160f8b542111e86 (by decide +kernel)))))
        (@joinOK 25 27 29
          (@joinOK 25 26 27
            (@joinOK 25 25 26
              (singleOK 25 (check_ok 25 11 34 0x8843371f853bfbfbe35bca 0x280624688a19af07544523 (by decide +kernel)))
              (singleOK 26 (check_ok 26 2 24 0x6a459c5 0x1e8b25d (by decide +kernel))))
            (singleOK 27 (check_ok 27 23 38 0x6ef93cd5b1413703c5a78a6f6672729 0x37a3e9ff9b24aaac3cc7a48cf7ed109 (by decide +kernel))))
          (@joinOK 28 28 29
            (singleOK 28 (check_ok 28 89 46 0x39ab5c012dd8e9cc30439ddd5e8bbcee35173da8fd43e1 0x1fa8c0bf7e5b8ae90ccc5ce9bdfdeb353281e61cd9395d (by decide +kernel)))
            (singleOK 29 (check_ok 29 2 25 0x36db5b58 0x380f792 (by decide +kernel))))))
      (@joinOK 30 34 38
        (@joinOK 30 32 34
          (@joinOK 30 31 32
            (@joinOK 30 30 31
              (singleOK 30 (check_ok 30 2 25 0x7fff8079 0x24609ad5 (by decide +kernel)))
              (singleOK 31 (check_ok 31 79 46 0x127ec94113596fcaafed19641be6e7385e533c2b52cb031c0e 0x81453b0f3d4ab7343a6ba939b793c1617d7cdf4a1c04b98cd (by decide +kernel))))
            (singleOK 32 (check_ok 32 43 43 0x5686caf51182ce39eaa9f32a90ffcd5cdd4724d56ade 0x45094a39adc4d823c7672a8e12aa6ac75ebffbb2c39 (by decide +kernel))))
          (@joinOK 33 33 34
            (singleOK 33 (check_ok 33 2 25 0x3fffc03ca 0x283d066b (by decide +kernel)))
            (singleOK 34 (check_ok 34 19 38 0x246832c3d80ba837863d3c0f752d3245490c9 0x19ff832f33076b6b48734af21af685f93af9 (by decide +kernel)))))
        (@joinOK 35 36 38
          (@joinOK 35 35 36
            (singleOK 35 (check_ok 35 2 25 0xb9725c08a 0x3cc4c8c4c (by decide +kernel)))
            (singleOK 36 (check_ok 36 71 46 0x4415c5c24c72a34735ca4697e9c6afc06772c9651c9a9f083490f81d 0x1f0178d2504663e1773cffd4fbdb3eb91503f13ba908c81531fb16dd (by decide +kernel))))
          (@joinOK 37 37 38
            (singleOK 37 (check_ok 37 3 28 0xbb416d989f7e7ce 0x8670bacd29d918 (by decide +kernel)))
            (singleOK 38 (check_ok 38 179 52 0x26fa486cd383476359facc66f609dc4fb72e8fd5ba85e322258d1d4ba853cbfe90624191 0xc3efeb0b0d40ccbfe0dbf3c76162f8a83ef3bdcba87619340faba6f3b084e5a9ae631d7 (by decide +kernel))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem blk39to76 : SpanOK 39 76 :=
  (@joinOK 39 57 76
    (@joinOK 39 48 57
      (@joinOK 39 43 48
        (@joinOK 39 41 43
          (@joinOK 39 40 41
            (@joinOK 39 39 40
              (singleOK 39 (check_ok 39 2 26 0x8b819c03b3 0x226022ad47 (by decide +kernel)))
              (singleOK 40 (check_ok 40 107 49 0x4394e4b84ea8f39054332dff4e5cfac3488c49e02fbfcadf56f498ee3cae3054c623 0xdac11653145f99b827acca909d43b0b4eb83b8c3c519b5b8c7f4d161042943c3822 (by decide +kernel))))
            (singleOK 41 (check_ok 41 2 26 0x3caaf72e4e4 0x13103d6ab9b (by decide +kernel))))
          (@joinOK 42 42 43
            (singleOK 42 (check_ok 42 61 46 0x292f9daf6937412e1cb1f97bc4a1d28f18b934fc283012f25c6c907edfc7152 0x25532c6d16f157946d7df2e977d47b2a41370bd8857a04e2bb9fefd03160ab (by decide +kernel)))
            (singleOK 43 (check_ok 43 17 39 0x125c8f6bde6525c5834ea607f9083a5ca8c77332f0f56 0xb04a3f5c0a9fc54634bb6568c02778287b70704eac6f (by decide +kernel)))))
        (@joinOK 44 46 48
          (@joinOK 44 45 46
            (@joinOK 44 44 45
              (singleOK 44 (check_ok 44 67 47 0x933f376b3e950d5445e3a229c596167b3d19c1637ddd6cd31d9c527100fbce63c1e 0x71445e0f0881cf9fbde5cb802265aac420ca09906bc629cb8e3f404d5032c82a646 (by decide +kernel)))
              (singleOK 45 (check_ok 45 61 46 0x7b54f01d2616c6a79bd58d15751fce6f7626e4fa6ed07145be0348bed4d96fbacca 0x1ad624ed0e87014e628bdb1863e429e4ae17e834420cd90fe2a190aad0172ac460f (by decide +kernel))))
            (singleOK 46 (check_ok 46 107 50 0x83438a61e4452f89c61ef4d7fd337f62a2d14049de2c9ad7d80813151c3576cf3d93ca453012da 0xf2a24a5aeb6822ebd4736005e81be90b59929801b252315e8877f0d883e86a05d275e53542da7 (by decide +kernel))))
          (@joinOK 47 47 48
            (singleOK 47 (check_ok 47 11 37 0x92cda7e8c94305c9a226efc0f750dac9fb570a56d 0x355d6d33478e73c6424ccff2569c0f954a37a0968 (by decide +kernel)))
            (singleOK 48 (check_ok 48 233 54 0x574bc002835a278a66c9493b633fb87e1ed15a80d658f18c5389b235e055a1d2f603bcfca82bacf0eb5694f2a262844 0xf8e8ee39b0623979bea700e73786ef52f38fa6671f58c2fc82f218f06dfd69638d1b4b6ec0a1e70469b24b62e543d4 (by decide +kernel))))))
      (@joinOK 49 53 57
        (@joinOK 49 51 53
          (@joinOK 49 50 51
            (@joinOK 49 49 50
              (singleOK 49 (check_ok 49 149 52 0x5f50105e7571ba839d2c62c09d62bce9d989c0f94fe8d05b792680061da598e7a0b0f1bb910d32931b4757999 0x2d7397516420193d9228b63ba88ef270a412022cae90b5630b9b9ffce0a257163a94526a22ad8b31849fe7a32 (by decide +kernel)))
              (singleOK 50 (check_ok 50 2 27 0x6ddc9e7964ae4 0x12fb18c0c179 (by decide +kernel))))
            (singleOK 51 (check_ok 51 2 27 0xb9c3867fc03c3 0x6ed8ce9712e29 (by decide +kernel))))
          (@joinOK 52 52 53
            (singleOK 52 (check_ok 52 457 59 0x1613a29fde90d623b9fca3b307137b68d3351a5ac9d121a4813461b2f4a5ef836d520bb21d2548f7f85780800ed60c1f7e51b14797f28f876819 0x56780b1903ebeedf3d971a214e98aabafcc48cdfb9c9d466b12db3249afbc991f31e941148b6428fe0c23bef264eaa67983cd3b703eb876ca60 (by decide +kernel)))
            (singleOK 53 (check_ok 53 2 27 0x35142022ee2c2e 0x12eb993ad3c7e6 (by decide +kernel)))))
        (@joinOK 54 55 57
          (@joinOK 54 54 55
            (singleOK 54 (check_ok 54 3 30 0x3019af914b6f67356f5117 0x15b8ee90fed9b3b2002eec (by decide +kernel)))
            (singleOK 55 (check_ok 55 103 50 0xe3a4be5d4204803b73aebc9b97c18769648a6bbc10bc94653ae138264cbc6e9d38f350eb269308bf035395e9d50b 0x217609a9aca02d0c19bd5beb907549af4977ce1ba634f8f57293285655d9e67147da794d8c9af6b49d22898e1130 (by decide +kernel))))
          (@joinOK 56 56 57
            (singleOK 56 (check_ok 56 17 40 0x2223691ef7aa2856ceb388c7e0e013874ec89028cb8c944a2fec154383 0x9e63fa898ab41084d8143503c7f341b74478f5ddb4c50209d16606e78 (by decide +kernel)))
            (singleOK 57 (check_ok 57 337 57 0x6addced2efb823afdc4f91d7cdf6441561fb7c7d4354294ac7bbe6dc062e8fe6a90db4b9acfd4490544e9c01d189608d4d590d47e91ae782ef53ac51 0xe2e81041abe0f7e979c60e9d9b738acac0b2cc699fdc78c16385ea0d01209edf94b2f88b8b822e86fde6dc9059e0482066c36da156b14d82fd8ac58 (by decide +kernel)))))))
    (@joinOK 58 67 76
      (@joinOK 58 62 67
        (@joinOK 58 60 62
          (@joinOK 58 59 60
            (@joinOK 58 58 59
              (singleOK 58 (check_ok 58 1171 64 0xe62ad97b09425011e5073832f0bbb08e68584f8e90a70d9c54c980ffba379592e35ad41195051ff815ca8be7116cf8d184bc71dd688bf96ef638d930c7cf69786916c315312a65f3e278 0x4a59beb32901910fd3bcafd72a8368789bff179523a8a0c6e5ee65f8b24b1dd529d5f97484536e0c399d43dfc6848fa634260187351e91b70ed879aed59bc0cf363008ef73fc3d5dfb97 (by decide +kernel)))
              (singleOK 59 (check_ok 59 83 49 0x1d4c2b4deb957ca772e898b8fdeabd4c38eb46f4599644bc53badd0fee690e3779a71a5c9416f3f0981b865886f9670 0x10ff6c3e02455f539d47565bec995e487ffffa74b5ff5dda9020f1ec524c9eb525c2542f6b957a96b439cccf7882706 (by decide +kernel))))
            (singleOK 60 (check_ok 60 59 47 0x3dadf3a437032680c65381f37dac7074b4e2905c723cd9b05c9852d3ce1d21315ca57b8d839df7740ddba5a99 0x2f4830b2f5f251292f89355169f475747d036a33415cd84bf30c23a74488f6e375b87f9cff5cebfa14b0875 (by decide +kernel))))
          (@joinOK 61 61 62
            (singleOK 61 (check_ok 61 743 62 0x4f71a6781da035289a68065d97aaafece42886704d7b7e3d84171b9930b278d7bfdef2e9b682d25f892c5ef383f4129e4c685a016dc49fbc5cfee98887f8276b4195ef216ce67059e1 0x577a4af33dd8751fa0a5507acbb7ffbf02bc6f605003094bcac448cec53670a9ea031e3d365140c77290826dac38ca25f8055f1cb7716c2694cb6eac2d8c9c142e9302eced6cbbe20 (by decide +kernel)))
            (singleOK 62 (check_ok 62 13 39 0x4efbd8e3dc22e405ca7f525d4364633fb6806b0fabc2faca8e8a95650b 0x25cf4e93081a1bb378fa21784649a79675e40ab1417ea346cbbb86408 (by decide +kernel)))))
        (@joinOK 63 65 67
          (@joinOK 63 64 65
            (@joinOK 63 63 64
              (singleOK 63 (check_ok 63 673 62 0xe836fcab07ba70cd85291bc27c021ba5175db63922832160bd4591856d345e162e12d7c7764460fef5b1c1a36e113b9ca415913f3e42b8a50454faf60d3a59750e63bc351e253a7f8fcd 0x244f594e575c7af4d00ba0b9bb7f3e6c1dd3db14ec20abf9225dd1d5d9b27d292e66abdda966fb6601d8821f60305c127f892227ee9905b5b9a3e2dce99cacae970370a639d507bf2027 (by decide +kernel)))
              (singleOK 64 (check_ok 64 479 60 0x5f956a0c3f798ca20113594c98198faedb132fad0ae22540d37f5a9fcb1858d9c3d553a46a458af20de151c442dab102766a7366153e28dc1f6e75efbd6be28ff125c613ab61388 0x1d5b813a5aee21a6aeb952bac40bd24dd041fc04c49d46cd89281ac4014ff5251aeddcd72aa0ad444492c01e409a988a1bad15be1b4accf98da92fd5d4012b94d8e930d555423b5 (by decide +kernel))))
            (singleOK 65 (check_ok 65 2 28 0x3fffffffc0003fc35 0xb4384ee5a066528e (by decide +kernel))))
          (@joinOK 66 66 67
            (singleOK 66 (check_ok 66 233 56 0xc67d250b0537531432952a3183ec797cd6a67996f9ccfbd463fe8b5f64aca30744904bebe19e6012269f5798b8c25afaf3aac0850622d7570126e51095fd463a4d 0x76e42e2741080a18f093d0cb5a3ef0e754c0af5b0bd5615953b3412df2486222754a528508ee5a28f509551be3be2c0d9b8cc1d14be31702e56810289112c0eb34 (by decide +kernel)))
            (singleOK 67 (check_ok 67 3 31 0x7e5a3ea5175abbc38b82252b204 0x42de3b8cb4f673f5814d352113c (by decide +kernel))))))
      (@joinOK 68 72 76
        (@joinOK 68 70 72
          (@joinOK 68 69 70
            (@joinOK 68 68 69
              (singleOK 68 (check_ok 68 293 57 0x4b974d9c0a9c0aadac3766c0366cc0008e76721a5798d58d944720193291919af02cc87f19f10ae91bd0a1fc4547d4cf156267d69ea31b2fa5d16bb4de327ee28d4088e9bb74 0xe11bc4bfd8b833047a58a9b136009958029fdd81752c37dd557ee44731897cacc4ad5337217ea789511ba97a444d45f012687815c438ab181f2327d00c70516faadaa7ab000 (by decide +kernel)))
              (singleOK 69 (check_ok 69 2 28 0x3522fb385f67385cab 0x18f684feab615abe5b (by decide +kernel))))
            (singleOK 70 (check_ok 70 479 60 0x11815a1ee322f087cc40feca3dfe1fd367524903669320cedeab2312a01efaa231746d94220435c263242a895ebea6dd0bd6da8e73de71d18c0507c491e428587dda44c577b9c25ff97c751bcea9a 0x58de6ec70a014a4102ed27fd5c22b31f606b828293164346df874acbc84a017b62e0c17741ffe9dc24623f721f7a2e74fd43adcc36f5abf8db4f66b9844146ceb2070d21844a515706e957d4fdb (by decide +kernel))))
          (@joinOK 71 71 72
            (singleOK 71 (check_ok 71 79 50 0x13865a8b21c6b8678eef78908aabd15889fd1ab33804bd4ffab47fa45fba851f2d138038a9dbb141989dfa15d9fa9fbd914b85a49055c139c 0x9164fad3afe65cfc92f7aa0081bc94686bad47b06380120fb91619da8938fa0c14c584ce172a1977b2b5e018c2812defa1214a5dbe2e0def (by decide +kernel)))
            (singleOK 72 (check_ok 72 421 59 0x1671a5ca7a002dbff3715a18f7161e9ca72a43310e24e6e29eaf7627d4a15384ee0c39075b875a1f73702f33e9788efba095c238bb3af4bf7ce7ccb79f74a5a3dafcd7b9543731da850957e5df0bcb 0x31f63d2bb973546e19eef05fe31ce306194cd40e283f79ce107dc258f8e6c02c9224c476af3f1c8fc113da884b7d94bb04c37b9eaf2011dda7a6c1dacf003574f5aa52c7d67969a5fd8eace22a972 (by decide +kernel)))))
        (@joinOK 73 74 76
          (@joinOK 73 73 74
            (singleOK 73 (check_ok 73 197 55 0x1b6defec50f5a6c298fe382b590215d5c2ebd98758f8ee344935b294612799756c544883f09c86bfdc87330928d0bb0dcffaf4e5a12337f1fcd9ecbb8eacfba350974f269244 0xe680abf14209b5a7a9e7c7c191e929a6afe24f4c3f9afaed56a15960dff3fa2ce8698f5069497480cfe0755c5e38d020e9405d797590e5427280004c8829b771705c52c14e1 (by decide +kernel)))
            (singleOK 74 (check_ok 74 2 29 0x6a284045dc585c00fe7 0x3aedfefb7747ec5ed35 (by decide +kernel))))
          (@joinOK 75 75 76
            (singleOK 75 (check_ok 75 71 49 0x45dc5f89583187f7950219c9b668c2b89c03699100d753adf2e684bc16ef0fc15a2931fe898c6e2f472a5678420a95926fdbb38e947694a5a32d 0xbef103af0ad5828e015f5706b7fcf0abf05c67745902af1b25dc128ff18b35f1bc56389942883c46e0d3dc375c826338f6b684097f5f110546d (by decide +kernel)))
            (singleOK 76 (check_ok 76 37 46 0x1d1bd61f476224c6db1f23d706ee4972d20119acd7744dd6cfcaeaf7ed66f1f2c9592382e44c914317a64a7a690e8dccf599 0xef77ffa79a09832b576ddb6a8a8684053375be27fbe9b8a14ab3a796e0fd98b6af9e56ec089124bda36a66f98c171b6e577 (by decide +kernel))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem blk77to114 : SpanOK 77 114 :=
  (@joinOK 77 95 114
    (@joinOK 77 86 95
      (@joinOK 77 81 86
        (@joinOK 77 79 81
          (@joinOK 77 78 79
            (@joinOK 77 77 78
              (singleOK 77 (check_ok 77 349 59 0x77f29ac3138f20ab2a86ea61edf843dda54156fecdd4df2a2e192590e5bfea9e9b675ae7169aa4f8e983efe3f32441969e5fdc66189d7ef8f6271c1dae3add49cec8f7075973dd2d92b4dcec3cb71d40a77 0x50be14692396f697758474dd3a84cbb66383d32d734698193562f7ba1aa438eef860a09d4a682866116d0893fc53ade1bd18d9bc361bda1350c6d304de9b6e47c12140ecab63df2fdea22543f558b8918e7 (by decide +kernel)))
              (singleOK 78 (check_ok 78 109 52 0x1a5ab4d4262f22e9590bb551b8fd803206f183ab2401f5a7fd3a844d49a24407e08c8383c065c497713460ccc97fce1077fd6a94a55c3b570a123fadb0a1dddb03002 0x52b10de21c9811ac713e7613dd9f816503ab0bff4e107bafafb7079aab12f79ff3abdb09b13cc40f82a3d16ea4f249b3336ab480b1718600bad9a93bcafaa9208f66 (by decide +kernel))))
            (singleOK 79 (check_ok 79 677 63 0x989496e575fe07ba05c73cf59cb2322017b687d808c94fef36bbc2c2cfb49f49c26363ca82f9b5d6b573a137ebb7b48a9270f0f2a594da06259714ddaf9aff2fb16147a78e959064009b8907e4266375002bc2a68da807f170da70576a 0x38e2b04c89cb42c280479e9a1ef2fb086220b0ae12c7dac09e0c9d0aab42f486418b580547931e69bb831838872106a39f6eae94da1b37e39d234bfefa5a57539855d6c2673c5cc953667107c3803e20841df6d35c582af1b62f7f9a18 (by decide +kernel))))
          (@joinOK 80 80 81
            (singleOK 80 (check_ok 80 233 57 0x2681cab1df8ed627655ff5ca8a8c0d5356dd5b6dbf68f36d7209ac98ae043dbed26f38a8875c8217e18aa249f8a39455028d5772b2c31edca66f8f114e0fa385dd35c8198b5dd402759973b6325c78 0x17b4972df0022b07e5a3681ff2f6f51a11b3b08cf79ef7642a651c69edf0779a05acd2d4987bb908584f094c28549f10991015274e6e31bba1dd428656331a126f08056f3b0f22023a3822a8a1d700 (by decide +kernel)))
            (singleOK 81 (check_ok 81 2 29 0x3fc355550c91488821414 0xedb720690dfaef981fd1 (by decide +kernel)))))
        (@joinOK 82 84 86
          (@joinOK 82 83 84
            (@joinOK 82 82 83
              (singleOK 82 (check_ok 82 79 50 0x39fcf9689dcfcdd4cd8dea9447db83a56cddbb9b757de9edbb3f08227c0b3e13cc40ddd7d37efc2194c1cd6be18e24e854b2f6b1cbc8734cb2af50f43afef2db91 0x52fb9eb16becb567f055cc9dd6154bce0efca26835ad6f7e3acfe04b54c23716cc018b67769aebf5d99585a10f270083cc5d6995b9826ab931554306a3b666729 (by decide +kernel)))
              (singleOK 83 (check_ok 83 2 29 0xb9c33f0d25f670d4e6a43 0x3dac93101041eea1f6d (by decide +kernel))))
            (singleOK 84 (check_ok 84 1597 68 0x663da9c49bba505efb9ae7fe7d6cb7cbcc32341bb22f9f467be7a96bde91ae7db5700d4bbb88fab5da70e1d9847adeca9bf8f4b5f7c9e7b3266877d88074b1760dffceb33150f09202798abe4db7ccc271ecaccb7ac110213d233d192c1803826a6a63f7dbb6cabbf1b605c91f255506 0x2ef6d16b6097f86fd1a07913714d24490f4e0008526771fb04a3bc96598023f4a3c08acddf23fdd49e0dca26566ca85efb51bb2dbb9ff8c3016de29e990faa304f01fb1909697669fb72cb19212bd9dc7819efc8f7ebd7723e8fa81ef9bcce2e20c0e724a1e374b01720a521bcd39ae0 (by decide +kernel))))
          (@joinOK 85 85 86
            (singleOK 85 (check_ok 85 1663 68 0x4f8c0ca7308b6223ef2f1169d44744dece40eb97697b9dee6c2cbccd1dcce15188f2834788957b90097bd91e196fb5ad702b78039eae83b2e3e8c3fa938dbeab0b3516135a0a2090c4b3d5a9c09aad7d8f53941ab501d7157bad6dea3bfa0155f924f6d8880f329ccfe771cce18fcfb43b84 0x14523cdf31769870f73caa6fdee0385352ed9025ad33f8ef2b8ded579bbbedb719fed2210088218f21a2daba559364020c51a97eca505c25d089413b89fbee72124d44d707a6ef05fb1acd684bcc4650f84a3cfb0abae8f9ef3cc9c3b6d446bb63e277ff008614fd81f80d13b4fe61bba121 (by decide +kernel)))
            (singleOK 86 (check_ok 86 2 29 0x7955ee5c9c9e5cb9570957 0x22740b84d9108b1a868b5c (by decide +kernel))))))
      (@joinOK 87 91 95
        (@joinOK 87 89 91
          (@joinOK 87 88 89
            (@joinOK 87 87 88
              (singleOK 87 (check_ok 87 3 32 0x44d992256248d52231b1b28c34ce012981d 0x86fbf9b30a37ebe7115d856bd3cdb070ae (by decide +kernel)))
              (singleOK 88 (check_ok 88 929 65 0x163c8f7eaef85aecbdd98b93d167fdd109f37205a9aa712ed0bf369aeb6a5738666208a249815c810021a00b6fec9ea11e54db5c04a6431f4c795c9cedf60828cc3acc00150ec5612e36fb99b67feeb7bf95da98b2f96fedc96f18edf5735d1133fd19c2b7c7f4e93140d798da 0x72bb5b83357b1bb7b6818c09642cfb40756929b592ca11fcc2b0ab4d0feb89fbd2bf0b0e905338681bcb1d6e8d9457f1d6051f613c87bcab67c77d05d26f90b12893d2266aee6613acb63fee624f7942bbcdae14d35b78127a3721e54109490a5a7cdc6810991b024dff6c2a4 (by decide +kernel))))
            (singleOK 89 (check_ok 89 2 30 0x3c95088828802022d72e3b3 0x100bb4d2df96f005211d1ec (by decide +kernel))))
          (@joinOK 90 90 91
            (singleOK 90 (check_ok 90 2 30 0x6a459c58fe8b4ec1a116c1d 0x122bc1429e7c532a222fa04 (by decide +kernel)))
            (singleOK 91 (check_ok 91 1049 66 0x24473ecff26a115ac08a96ddea39228498745534b49a7674cbe6dda28a8f8114e7d3d279c4395107ebe44939225e5a2f3b2ba182a7cedae33368288be610a7a03f7a800d3d2e378459164c6cc59a4c46aa39755841c14793b6a3eb4a9aad3bab0924c76e221c19981b16acf1f85816e05b111 0x1a6affeb5cefd73092fe0ad6547011f4ac66e052a431730e12ec00a741ec36eabbf27e4c8275240c35b984f263e3e071b43647e865267e34282a4f65c5801974baddd9985e81d55c5e13d8debc66d2c2f0948baca86cc4cd689bd30b664939c6d917827643f736641a0ebb96936e37b946a81 (by decide +kernel)))))
        (@joinOK 92 93 95
          (@joinOK 92 92 93
            (singleOK 92 (check_ok 92 463 61 0xb0baaaed8adebd185364d63f10876f1114cc752c51081c82382e953580d132f6713097d13434e1a2b9813bb40bff8821bc3ee1a292a3c396f2213d0f6ba3e17789a6272b17816ff2aaee520485dcdb80ac40b40e1ed45118640b9c6d0d70911f75ae76ea98f7 0x22c044d2980b60ba90e751414db1fcb6396a05e2731ff9da1dc80c5dc4ee94255569c76d030edd20abb7ac6a8122967bc188a26b0c0a385fb3ea3f6b6779888374bae5eb33e7d8d68ef941bbb660b6d6f643594759d992f5147dc8f5ac3ae272f88cf3d01fc5 (by decide +kernel)))
            (singleOK 93 (check_ok 93 503 62 0x80eafc13e6d70f044436aa2810de381bb13324202432c46d4c4ccde52e1f2391ce90adcc75edbc2f138155b565c6f7281d9ae611bf9135741d4de3b5a5912c7e9e351d98e92e524e1f733ceefb2b3ff842fe509121061ea58b60b767002fcc2c9f38bbc3a045c0f5c 0x15bb64c49768d4ac129d8bcfd2358979657974bda6e41e74cd49a5e7ac173a4f96b465f743da95b51c3d9c29b2004fe71967e632b49046300276b85ca7ca4ed6c833d844be56c37b3943179da779c56d86e152e1736bbf67c132b1d77884c53b3f7e5114da292b175 (by decide +kernel))))
          (@joinOK 94 94 95
            (singleOK 94 (check_ok 94 1549 68 0x138fd7cb208aa00c059d801bd9dad1e6a6ba26bd8e03d384190d4addc340a3ea3ffae6ecd652a13d8e9065146a1fceb002d1f7adc996de5b7640f99eea3a2f037940b75344115c848db575710e73f36bbad0272fcfb657b1c75e1f1306d220cc60a22fad7702064ed854a4fecd0bf74c2281b930e8b5f160c8548271fe 0x132c564398b453afcd10fdc2d46521a83f55a5072cfa0258f38facfb945e2dd3bd053289ccf70334b5ff9d1ba2cab20f1b17b9e753a712541f05cd90805f59efbc7be4498d44b26d2ff87a02f91c61b81911bdaac0e239f3b45298e7fc6b756512a5a94a94c322a32449246d193c7a13ee374049440f520444d12162d (by decide +kernel)))
            (singleOK 95 (check_ok 95 2 30 0x8000808b000000018001819d 0x7a892ae08f161a445e522514 (by decide +kernel)))))))
    (@joinOK 96 105 114
      (@joinOK 96 100 105
        (@joinOK 96 98 100
          (@joinOK 96 97 98
            (@joinOK 96 96 97
              (singleOK 96 (check_ok 96 181 56 0x144b33f8c5f0d34bc3e3b7c47b21147949d82060e5492dadfd32e58b5b1bcb17a5e094bdfb2946cccb47f452935f7e2340e73f2476577253d7bccdae66d32556b051560b1706f06d7d6e096becfdac55af04f215825d6c708358f 0xfac22ca90bdc60f497ac237594a3fa74af0ca6ce200faa6a91775bf66bcd4b7419a5fbc672b42881b9ae868564f5e47b0d212b2be67ce79b042da4ab9478e7d13151e0c8d9a95146e3ed2f38ecdf0be2c1f566b4976791bfe57c (by decide +kernel)))
              (singleOK 97 (check_ok 97 347 60 0x7b3ea8ae58bd180fb728954a7626bdd64642240432ed01d6f33f0fbbd9f9beaf549e2e8bbe82ba0faa701fff282df3ec0330f426f3c4ee4b10185d5c05ef8184b8a44dcef246f54a2bba41e65d96a69c2ec7b9366bd6e33e109d6d166b5b3e04cac15c275b083 0x4bf08d6cf99a414a847234945b816b37f6284209656b53d01325a2574d24ec7a213851ad8238f7e88ccc3978fd7549ee4fa1650de15772f3bcd9df1c388a490eb2f2c7a630e9ec24bfdcb65f1db0883bb7b77b4208ffb2d839147744c73fd36396990c6986d73 (by decide +kernel))))
            (singleOK 98 (check_ok 98 2 30 0x6db6b6b128a28a28213290110 0xdb95eb2ea7bca5d23a274bcf (by decide +kernel))))
          (@joinOK 99 99 100
            (singleOK 99 (check_ok 99 2 30 0xb9725c0811504540cd0008088 0x4fc08a74847b28ca2cee72861 (by decide +kernel)))
            (singleOK 100 (check_ok 100 283 59 0x6628c31cd51b30b054efe0ee6a9b86551ac2e72838839cc8645052d9160a674e7d16dba716c1f6dc95317a7b523941f18c7a22a236ceba9508e91b05064e684eef6e0cc5a9de259bef072197a653183aa6c24f2434f43b15f21aba2c117cdaa4f4e092ad8545 0x240941aa3c539be6281e04bc1108c5957252096b13efc7e3fd73c0da971ea06624165055e6c475b4f715623d1707eee989ecbf4b4fdb755502353e6f4f886e9158ee30c6c4bc7766ea1c0802940b5b52bb8ad9d07a661c59cf5b6bdcbce8c355f2f4aaf52c4b (by decide +kernel)))))
        (@joinOK 101 103 105
          (@joinOK 101 102 103
            (@joinOK 101 101 102
              (singleOK 101 (check_ok 101 71 51 0x32e83447c378e58f52063dad227fea3c96142a35d36dea15ed8d7e3ba104ea8d43e7810999728e26e827904e208f6860fd89aab87b1d60ae4dd5700b631255de17b19a2742d631ab4a1d09782f45 0x17b5f1e254a9d44fdd4d6469309742ba1edcdd0aac8a562cf606501e5c91fdf0908f0ff84298c1f6932dbfafba503500f91455c155578f45abd3f248ee1b5ec76bd5f8771475f1ae10394863a1da (by decide +kernel)))
              (singleOK 102 (check_ok 102 89 52 0x2d94958aedcd17808bb0e0a15026fa3c59860462ea30fba920b22e6620eeef0e1931143ebb60897551ad5bf83bd6b9c9a083e0af860e724fe9e8de2f96a663596a7bcec783d704614c8d3c7cf1bf0c7b3e84ec 0x1f312eed3710bf1894e6980eb2266abb6f624492f89ebee85e2684907cbbe5e258beca1fad230aaa88dbe9b3c7a7747084b3d62b26c06bbadec5021ec2b27fd2d74ff2558817aa7164d49f18b44c44728c079 (by decide +kernel))))
            (singleOK 103 (check_ok 103 757 64 0x425d3eb324097decbdb43f65607106bb89914f1b792b6c4dda0aeef9abd42dcaa3f7322f574765753bc5406e5821a05c1df4509ca9ce944075c902e3a0cc2f415589c6834b207b9fa994d2714a7f1f1d83da596a61908ed6203d8cbd545d980cc3cdd032c2e32bd048411f1956cd9709be5409846a55e9d85fd39b0 0xaeb5cf1b84c7c7a0f4477eef36a2d6a57bd93b0aee08b8f73e304b6ccb75e62d7c983639706a5cdfe77142b7b5409cd056524b56f06020ba142defebe872ad088cc03b55960847705b9eeee35ff10d96dfd95e6a412cbd161fb5d89629475bc18e8cd61cd4ac7d26423128f8c2204b93e0cb7f4dd804145119d9b4 (by decide +kernel))))
          (@joinOK 104 104 105
            (singleOK 104 (check_ok 104 941 66 0xbf21cec35ff807084f39660462a0527f8f4a7716e018e5b84e1f59ca37d3cef0805fe2745263f0e12a41fb20ac79b7f59075224129fd0445d7bf284aad458fa02c699805d3a5e58c51a80b37de5eb565b90ef86ade010fb836e2355bcd5b682f05f07504b1253f75bbe6c1b1bfa984c82c2fd59261d6d3da652e6f825c240dc2f 0x9428457e24ae730f0eab2b1b2e43deddad4b050c3d5cfc562f0bc90b0a4be2057fa16d5f16f4f767abbf201254b33e3d35a665f2d04f487feef3d5051128205e774111fa988a068ac1385525dcd7257ba047f4451c9e662061c7196138d9d59940164c6e9ee079949ba953ba1a04eed090dd3c0fe64d810472a45afc83b3a146a (by decide +kernel)))
            (singleOK 105 (check_ok 105 2 30 0x3caaf72e72e5e5e7ed43f0cfe1b 0xd70651637fd698b5a76a265872 (by decide +kernel))))))
      (@joinOK 106 110 114
        (@joinOK 106 108 110
          (@joinOK 106 107 108
            (@joinOK 106 106 107
              (singleOK 106 (check_ok 106 127 54 0x25915c69c172ddab424b32fbed20c2c9f9856b9b9e683ae1b1e52a37178b1daffacd44f48d393ca149a53d1ac12798044c79a2f8af487be828fe9642f28f6735e36b1ffa32bd0e13e78827cf4b8a3ad6706941ee7e92b91c37a17e9fe2 0x116494a2736d589edc1faaf84b288da1b11504f9fa2eee5881337aab7ff82e8c752468f10868e12f682ef5c2e06c9cea503ef3cb5d6a25412dcec0a004293f938040d0f5ce8727aef8ac736ce1ea16adee8f7be6beb65ae534d55a179e (by decide +kernel)))
              (singleOK 107 (check_ok 107 17 43 0x2efa775db915f2f5758240ca2b179689ebc6ad48c0b72d2f136a0bfc52061b654a9301388309c065a851f38452b9a7b80a5b1c407b32d2 0x96e6f2548dedd9234fe82023bd9f063a4c77cb8caf41931336fe9d4dd8300ac5937bab12b8abd71881b5fc97b7eb97aa4f8d1c5c0f951 (by decide +kernel))))
            (singleOK 108 (check_ok 108 613 63 0x1733c26e9e878dc46428ccbe02889d2ed4f7290554b2ce8465f8734af632499e2d6bed8b863e87409a685a0734baf1cb08cad3ce74b8aba5ca35da342d92607b0c265303016c9f3fefbd697ba11d9a0ca97dd924c14acbf0dda34fb52706a883f3cba023aab487c8f190b826163cdc7da52c72aef8d2d9ec2351a1b08f5 0x20bc9752b136c5dead325eb4bf43600b9576d2e459ab654af1cfb8a58ca43d002e25e5cf4c69687c1a1d866f21d43ec482e9f0c89bbdb909f6c049e7ec9b69b77d5be5ba66f3f30527fc3479deaf29d4cef723050993d89c8fc88d1afb4b1d46fa6e9d4c4f5de971de7d966ccb75dfbfd2582f80895a86463f8584057d (by decide +kernel))))
          (@joinOK 109 109 110
            (singleOK 109 (check_ok 109 271 59 0x3a52af6271cc0a0293993c01d2c8663d6ee15c29851897f46ad0a5abed7c92dfd32fece7faea7ee787c9570130c6697d584637a1c905df0b4b2364c9c6e2df2fdb0e3585075aa4fd8ed29505252d17abc02581e70d6509d94185c295f99ee650aef2bbe424a4ae98eafa34a26ca39 0x12f54fbba75d59404d2769324845ded5b481be3a882967487f835725eff20815b15e61acd130d72b44ad346f08280e85ac9d6b2710e3a318d99a6508dde3c402c07a4d2de759005871cd4cdabbf77a65931af30afa3e34961bdb4c67659c91f56bfca430c33d1ebd06855d8ebfbcf (by decide +kernel)))
            (singleOK 110 (check_ok 110 17 43 0x5ce762d91902d087c08bda242f29d39825bba78904dc183ba3544517f21c04268e4d47b4c2ab352a5b71b6c68872680c0f4f6449ea06eb6b8 0x29033bbf3beb4ba08f5e990415c86bc3f372a81d01cc733f8ddf8fef746f2f0a4720b0844617c76f97b7dbaeaf5b0b2fb39595f35a59ae16b (by decide +kernel)))))
        (@joinOK 111 112 114
          (@joinOK 111 111 112
            (singleOK 111 (check_ok 111 53 49 0x17e8a7bbca0c68cd9e6af57ee6684adcc0b4ba7249a3eb4114fd4980a8a83be6bb17b157dce1cae7a4084810a7edc69be2a688d8a7a645a325d5a7eeff70f4cd4eed966e8f123a22409b66ed8b36fbc9 0x847f5669bd10070f3c0f65bcd86f5cdbf6d82f3b3e3d0756bfbac2cb8ed5126d5be17268e4b52f93bffda7e539b2e113e2d173717f13c44bf1888623c20f35f182d5e92befd8001bdb2b1679b622805 (by decide +kernel)))
            (singleOK 112 (check_ok 112 2143 71 0xa826722d61112e3391ce108f90b7b8b26d0a1bb4ca2bfad39dfafe246e11f3b30ff302a4d95bcc6df6960663db096ea8d06dae5dd0beb0a86a2fda10ebfc7075996c763c5db56cc1c8d16f02ae6650e2ddd1128fb4054ade90af8e4017739197a957431e934ed60488958c61f397053eddd054110d07dffff335442cf8d9e1b923c9933edac35d9c645faf5b6a6c5ca5a3de404521979a8e46ae2a 0x9e3463a422e770092373452bbca523c539eb167cd5dd7f9ffa279f097ca7e84ba1b1104de9e73e4b53fb77b7e022662349fe48a85253b579255ca2ecc806d255c1e14a873a0ce69a45a725cd21c03e80d08759b13950c42861dfc2a9cb8dccd8f065ecd82be4328003aa8cb5726c8b511ddc90d871c915e5cc4b7355bbc258e985c7efeb87aef68c2c8aece13645539868c28ec04eb759736935fa (by decide +kernel))))
          (@joinOK 113 113 114
            (singleOK 113 (check_ok 113 2 31 0x3fc36aaaccadbbbb7475ac6db5b5b 0x1de09af6de1ca0df49921c6c6987c (by decide +kernel)))
            (singleOK 114 (check_ok 114 191 57 0x17df10f9ec9816d301d37ee6f6018c3abd4795e931bde3c291e7e9d7b18cbd48327d5f0c18070b1b3ba0eef01d52849df2ad1d31281f228d9517639799599222b44f2bd4069632e792beaa6a46bfc5f572cde78f9613e43811a5f5b01368e85cd598356cc10401fc9d029a1a0 0x8abfe3faa5a35d3704c4a0ade395583499f8833fddb50ff3aa3bc1b49af843754f33e147191d5801cf6e84ed2b547a10fb24795391eb8255c8f29dcb1b31e4287b137ca8d3ef2b404effff5ae86f29f77e3b2547742f263483bf20e21fadebe9333f347184795f34213d1fd (by decide +kernel))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem blk115to151 : SpanOK 115 151 :=
  (@joinOK 115 133 151
    (@joinOK 115 124 133
      (@joinOK 115 119 124
        (@joinOK 115 117 119
          (@joinOK 115 116 117
            (@joinOK 115 115 116
              (singleOK 115 (check_ok 115 269 59 0x167c53fae7b8c16ad4d25f109261e95760126c48392619e05030bde374325a4fa2780efe44db65a21dbe0b0eefb11e984415eafffa9d59d0c77c1ab0d560e64751b6ae89b40e7e21f32249f38a2075f454fca926392ea793bb0df13ec6b4aeb344ef9dfe811b259ded6c318d236033327f201f309 0xbbb6bc32787b9d0b163bd6a97e81cb95cb251bd4637fd6ce9a26204d9e6a5371278ca0dd191d43819e26f9a7b8439ceb64797afa6fef6f1772f6bbef4bd1022ac24e4551f6e2064ff6fa1e84a1880a7b4c4b60d370199f5460d1c67f9143e0b95ec62ffb7b077efafd3d8d44fabc280c01fc439c (by decide +kernel)))
              (singleOK 116 (check_ok 116 1297 68 0x14bb9aab0bcb8a5ae4581bef0f5e4883cd16224bafd9233276fb0a7630543d6c33f35df2ab3b0bc7213fb6178dee8bdcb344f029282c596bc3a3a7af6d51d3f37776c5bbf4a1000918522cb7567316d635a609365debb117f30ad64570846c2c025254b46074e67e04ffd1c8c27e0808d2430c63d2249953e72599caec3a30ccfee090304695f4ddfeb3799cc1383ddf9f93b557e0775 0x863e4b40ad438299001d2d1c9116ac147b28b6b61115eaa31b0936f291fbea611fa6cfc4c25c9a84257e5a773af6ee61982368153e18ab7187ffab6ca3b8b1da39eedf255a19e589fdc36afac3c97a03243f72e4d9367d6e30354dc3da9e42eeb9fdd8574e4e2c09b7b3050f674d8fb25816a46f3dc0bd83c87c74492c0ec72c4f32a697e0df54b26800fbf69c2c75b958c7e3e50a29 (by decide +kernel))))
            (singleOK 117 (check_ok 117 61 50 0x6d9a52bc662b8b1659112e4cc1778ad277ccd5b61d4d7173b4ebc354b49800c4e1184f6a36274ea46e96d890b5b55faa5d1379ba8afe21978ecc167df5e9f482f78e85d99da830b0ff683f040a6f8647facedd4d79159d 0x2b5164379080cd4c6710c43769d62c37bd090b2d1edc99a46d12dbc81817056258a78c758712c294c60d4a4e34ce078cf11f858f7d589a4d8321180f4ec572f0b10b5a9b637be667027572537d3d957b806f06927d57a8 (by decide +kernel))))
          (@joinOK 118 118 119
            (singleOK 118 (check_ok 118 431 62 0x2bf43b80e117928e3c37528700dd64f920de38c302e5b8955c9932eedefe4edbe1d9f7dc7d955617da2e1800b10710d9360bffa600ff4437c052d8bc1443a05cd92982de2cbee7032c4591feec217cb593a876a70f084d96b1f11a033bc1569b072487969713b2bb2312d977a55a49ce50a8ba12760b8865005f6732b8d0c570cb9 0x12d748892ea62dc7831f265ff82ee8f466ad47c2dff2498dd39b7c3fd02077a84fb6085fc54c6dc0734cf5eaaaa1263be22b736fe880c4d8a6e4b4342937ed382746c0315e6dba8e1204a06f6aff2c9ef3b6361d29cbeac0429e2d5e9ab3ff6b610bfe45dbf6a77e1ed1401a892ea8f18c2c4e212fbbbca43332ad2c9c93ea2f832 (by decide +kernel)))
            (singleOK 119 (check_ok 119 2 31 0x8b0116022c0458083b107620674045 0x48547aba4c3574793a93fa4d611cd7 (by decide +kernel)))))
        (@joinOK 120 122 124
          (@joinOK 120 121 122
            (@joinOK 120 120 121
              (singleOK 120 (check_ok 120 653 64 0x824e5ee2059538d88696202c5fc9e889e3b58604291f7d5a9c1df3dfc22d2921bf0f6cfc51acf1b606daab59f12aa813966e6f3c496ef3f3aae91e6fc348a4cc070d3ca7c29c88e5afce4e720d5aba6cf5475973f9145e6fe14441bf4a245b3cfa8a6d4228595d1f4038ba96ff528536de84bce50f24dd0082555dc7098350e7f952c525f35c350a883a7eeb3 0x347601a080b33c1cded14eb777be3b22782da60ae1865a220074ef7bec8cc66be7475bcc9d9a32eb68f683a160969123b31533ebda442f5e71ad26e07b281abc3dbb72435e294751e21a1cdb70a89a1cefbfaa25f0c9c9e3bb727f941111fb4292e0f8b2b7a133bdc17a0b1ba4385fef3fa01dcb8a4b57281931284eeb7ffc26a12e828f90f3a917136169a0e (by decide +kernel)))
              (singleOK 121 (check_ok 121 317 60 0x441c78782500ad27dadfccda89e5a24a48279380f3caae6adb879d97287004c93585b82c1cabe4e5ec3a51a4f0888e1896a4c9df302bc6f343dfdb9e1eff27993bcbb22ffebdbce70947e74764363c5a23563d159ea47b84285407c0e196f5d79d1b5aba08c944678222d4d4fc2580bde6262bc366898cec42b010156da1 0x1ce940f214a06d99df3b62b1b5730dd87ee0f89fd6d94bc9243facc83340b455ad071b05c43b90fea00e41a8702feaf5ffccd7ce8f5bd532b3f0c5ad91d259819240804cc23f778eef817269f7fa50b1c85d7347f1501b28e7f82630386e672bae00aabd8eeb6232cb46211d4d9847af7082a4046291cd5a61e494948f11 (by decide +kernel))))
            (singleOK 122 (check_ok 122 151 56 0xb26b4d2297b9809908d9b47c3a8df8348884d711067a54ab55079a801f95910e3f501e14982297db37c9280b41dd46df89a6ba5e8a5c4ad51b66ae3cb5b7d734846f5d691e14a3e7c39add38ab31a3219903a4170612048ac4653792e8445fdc46444578000a64746e1db1c7c5891 0xb55c4168934fd1075409e2a43396c835ee9fd34286d6dba54093030bf37a74260d71c9afd54c20719cbcba8a6ab194e003c7aafa11216fde732b2f6e4116bf5d05b50dfa042d29492c44804e0ee9cafdfe09e510c6c6427a0f847a58e97bc503c723c172f3a59977870c34be3cde (by decide +kernel))))
          (@joinOK 123 123 124
            (singleOK 123 (check_ok 123 1063 67 0x2d51a7b6709dad5707ad04264eb84f7e7606e58d98f0b7fd07f52712a5b03cb916587a7303d522819a44cb21fafb89b793a932284a9b2b7a99a98357c7a5d399faf79ca91bc105608e512800d8d99540391f440e5d6e28ebacb5c75929eab086a88029a4be70176b980f5122208a31e6f439aa12b0dfedce88b6bb1275609475c5ea4cbce8c5080ab77379571ea411bf5e227a96536b281bf5ebec 0x60d45d840b832957782cecb5a2a53825e3eb28c03e46745451f87ff14c77ea741d2bf01211c802244e198bc52a9582ad4b5eb9d2cb8360ae8ec00d49d584018e9223ddcfae8daffe3e972e3a0ad23b808e5d6a83d1aeb350899e3337eff17c9d9f6aa7dfc1385267b3c0fb7d5251a43645b3e8382e23e0719d2a0fa5b425d7e966664b784bab9ed7ac246c16c4392c36a7693422cbe61e1b67be5 (by decide +kernel)))
            (singleOK 124 (check_ok 124 877 66 0x169036e2468c69596bc350335549249a4e61605f7967b84a0f3fdddb8228771a66d1271223aef78eb7e9d66c2cf518232fc8e538ac8424150d3ca82122efb241962cb7177469e0f09d20616f15aff7f45191dc89949c8977ba344cb30268aa1a7cb20ee31ece7a15a5242e83aff1c4335ffd67629df6230bb6e40f222284d9537f783dd85a94d6b14a0a9ff3aeffd885d28997ee3d8624a0 0x1331c18e4d1dedabda450b33f9941a1f2f561a4b3fc77627b9d27e20de19686ffcd03c87502f01f1bc99c7b8b7502de1c665f7b2352ee2f57e31df498ec3f65a669e19d162ad140fefe6745a29680cfce897d504f1ed7a4da5303a414700d6c61940ad68828d6af7e31eba1d994c80d765ebc8123679288d9b0114cc2c1fd10c0ccebd0da24237778cb834f55cd2546b237af08a887f7f17 (by decide +kernel))))))
      (@joinOK 125 129 133
        (@joinOK 125 127 129
          (@joinOK 125 126 127
            (@joinOK 125 125 126
              (singleOK 125 (check_ok 125 19 44 0xc5dc85848bba222c6c0ff59b1c0dc593ff3c0b082b7a2c6af70d2a76c611154ab61a6638e5f9936662788a66f898226fd1d6b5d60756dab18a99926c2a7e12af155fb 0x6da69ca8714a50843c4d39d359ec82616568a3ce7c44d80871a4eb0b1b4a9b8319593980bbaae0d4cfa69b0cc2325e6f4d0fc70cd0c360729ab7225425a7f837dc253 (by decide +kernel)))
              (singleOK 126 (check_ok 126 743 65 0x3f9107028838de6922f7dc6e0add894b0caa3a64313e79b5c9919df6965003de4ff0ea1390dce759fbecfb42f50d18354735ef3ba3f0298a4ec437aba75d97367f3d82c2535c6647edc390d9abf4a9cd7e305901512060f205349984301cde20ff64ff5683b16b3602710e5c9613556ec066c036bbd21e0e7e1f5519f53ba978fd35ad4b01157214f88e9b3df5f8329efbd12b1961dd8 0x1e435061d7782733e7590d4cffb9432b640a8e6fae1f89c622f158e4ab8237e985cbb186f690a5a0c3338e994fd58ef55992f7bcbb75fb32510fa97c599d82430f123d6dcbf18df4d1f371df47204a28b71d40742ea53ca63f0d96637a7a601e1843d79d8bddeb45a6c5be99dd7c53be0dd95f53bc64a744ca899bcffac6fdce862abbca1499983c8c6d492368474139c798e351aeb39 (by decide +kernel))))
            (singleOK 127 (check_ok 127 1787 70 0x1795cf32adad6209ce288e5635b18a80207e581642814fcc77f5aefc5faf6b3771341f1550fcbe505ecdeb868e8877f7bd5134bc10ea3813e7855d1fd152891e74d382d3fdd2a7aa4ea52e1c8d95041b0bc6874c5d0057c1a444827a58451b295e6f1852c22073a92a20054785dacc36acc58ae3d760bd3b9e5ed36cdb75cd614afd5d14ed7e568dd986591080a9565b62b53f2340b9c8c6e10b212cd0ef6d6d295f610aba9855450e68eafe 0x2434130815332c743cd089cc07b2c86b0652b2eaa8045e22cc59696f4ab868bcb5986c8682389c333f0c68d453f24ffc9a9afa40d9d696f33fde8a6f52215c5a30187e2f66a580e82677cce07155abdc9f1079e6b7d91b9554d6195eb724758e79f32c7be0867c8884d2ba177fa1d7affd3f8efc8e28287925fab768f9a54979a8c98100fd8913cae6cbd3604da113446fb1724d6dc72edda8658d5afeb24114c83375a390e44653923c881 (by decide +kernel))))
          (@joinOK 128 128 129
            (singleOK 128 (check_ok 128 1213 68 0xb97649fa0c96bb74fdd572abc9fbee6e157e4f950ae5185ca87de9380720fcdae10e64704479dd7543f87762704715356a9711c1f38e97926dcaa2f06d9ed1090e0f35542d66ec1286015ea709cb76ac566135c1d75a1443838ca5cccb92e950978301c649914e9b50f5301090d68fc7d9a7fe111ab7bc5f52dbb42a9db6b7bc2053625c4de64c6010831300d3ac957b6e174495b553c99e851e654f4ef5e0ece7a2e6bb 0x3baadb351212d56daa838996288476f12681c4b15856a058cd8432e46713e416b7a2db14780a2fbca485090283eba349a13fe5beab708dd60c3aa290931713816289205418ab35d05546ca40f9e0a1065c0381895a37e0d513e912a682fbce0632f5663e6e59a043a437ff17fe817543deedbd31e07ab89b5fa1ce057acf92a0e906f90075619c1ea4bf2a1430cbd1baeb50fc458f487cda01f2e431f98ec79383562ea1 (by decide +kernel)))
            (singleOK 129 (check_ok 129 23 45 0x10f74d64757d13c108cbdcc5261f45ea3a9e9d753de642a5654285be84f9e041ac6cf6424686b27003c0bc7c3a35f7fc3a54e7bd5033c38bf4c01962033d1b43f9e57bfd953258e2b72 0x4e3994750fd3e4e0959b90785144f95a77e34a6e341684ab4ef3c98807b6e241c650c1872a5267a89bd341670aee1940b6fee8b8278aa075e26bd1a0575686696d895992586b768d00 (by decide +kernel)))))
        (@joinOK 130 131 133
          (@joinOK 130 130 131
            (singleOK 130 (check_ok 130 137 56 0xc6a622222f21999d1ae121d211aa52faa358956ece3426201bdad4cdb6ac394c66673ba16e48c1bff8e86e0e69fe92d753d7d6000e9b195632e9e4c412dea23047e8e75bc5f6cefde491cc06f28769cf6f83431cc064565d6d172fa0d66553ea90accc246bc46501842b08b8493152cfead11f4 0x1f312d9a9bd7ee6bdb5edcd559aaeb2b7a9a6115ff215a7feff1322816d7087dcd8012f1d9456f771d81c2991ede3efe958af874404d0e088929ac7baa8df9c0fcf02b31181cd160352b9d64ef69809eb3b8203e3e8e90bb6a35685eb87dced10411085ef9fbfdce9b6afd1e88d2829072fdb96 (by decide +kernel)))
            (singleOK 131 (check_ok 131 2 31 0xb972e5cb972e5cb9cb972e5c0000b9c33 0x38e3d65a3d8263ca93cfe572a6fb58b14 (by decide +kernel))))
          (@joinOK 132 132 133
            (singleOK 132 (check_ok 132 71 52 0x12c63311de8289eb6a82987c6b2dcf6a07b893aa3c420283dbdc1269880c5cf1d0be7a2afb042a5e425d6a7de713b27e9751fdb12ae39ab897a2b4513bb11458df2e1906ed7558617d943dd1cec772ac1183727fb46d4a82af7523ee4f09fe1159efbcf4bd7f 0xb7ec25d9a00848a2eca4e5253b49e2c276650f20616863df3ba1e877cee5abc9086f6efa620747d64b8a6e03a88ba654ea941a1ded6bfd9a09a2455ddeb0f180ee2443a915b1d0450b49db4ebf1a845c87cfe99b38ed398519b510b1d5acf832cadf2722007 (by decide +kernel)))
            (singleOK 133 (check_ok 133 487 63 0x11ebafb6ee5ab0fdc4f23c16a1004d94f1e6b939b346c8927afdad52004232a8d6397a9404a5045e8655d310ace8cb2fe1970925e6fa0d17e8f064de768b3386f0b7ad776c33a5f81359fa7de41afb0541025ce4259fda69fbb8273e91bb81ea125924d7158e6c840ba95c40c4f7d1a2ae22e64ce3eb8bd243997f8a5eccaae558e0df217af88aaf51b0ea227f485cafd7f2336071 0x98e7e7570b21865595f128f653fffc6e292af9a29481c15d31006b9c5e522575d4805d2c36b3a0d89867be5bdfabad6a89c0425d78052792c84528338af5021ede6326d182a26a66614a0d82f1b39189b7a214a3fe6827a0aa070994f7edc58ef807df6f34f7abab4b1978a4144b7015f78dae90d620af4e9a309af9ca93fef43fe1ff43e58d79b3a14b9c681f9b63230560b8ab2 (by decide +kernel)))))))
    (@joinOK 134 142 151
      (@joinOK 134 138 142
        (@joinOK 134 136 138
          (@joinOK 134 135 136
            (@joinOK 134 134 135
              (singleOK 134 (check_ok 134 2 31 0x792a6845bf5c67608b7eb8ceb8ceb8b147 0x3e17195404fb3d0d328ee05f79491c8dd7 (by decide +kernel)))
              (singleOK 135 (check_ok 135 2 31 0x8b8117022e045c083390672045c000808a 0x7f5d7276ac476b5353dde7d75a910ecf36 (by decide +kernel))))
            (singleOK 136 (check_ok 136 1637 70 0x15aff6dea8666bf49820f530cccb014ff1f1bcb0df429dc613225326a3447abc7d1f32712589eba34e869ad4a320b8b135f9566c08c1aedb5af593d0ec6902dd5eaf3d52627a23be24a7c75007d35f522a9135861d5216d680bde565b6141f771391c42c575fae2d7f744a073401d81692575cfa9469699c4624a1457a2f4a4b56d7fb033529e852e4df2fd2313ebe4467a34cb1433ee0a52eca5fbf8ecf2c4f9f522281141b3274204d0937aa1ee2ce2a8056fe5748 0xd7dc257f17121b1d5d86571a13570a6fca28eaaf475516c232325a83865b2321817e6cc41b08e8157ff529f77cfa29de3ec3d842aa2930308facce6ce17633de1d2620d76cbc910648cd23c8c991d27d98270db260cdd9abc1e8cee72c33ba131d4ba718af3893df4e9d22ba273d3f4b5b35fb7aa4a19f658b4bd6853017af60bbcab0685d603fc69ac35c19fe0c88ec416380bf7baec7cfe72cd0b36fbddb568e766e73455d0b23fb12197db41b12b1299fb61a2ed (by decide +kernel))))
          (@joinOK 137 137 138
            (singleOK 137 (check_ok 137 691 65 0x19455ba3f88b7cb38f5366dd91fb10932c1b5c30c40881712c668c88b1bd5ef872494227f77a936d61ba360ca6cd40cfc8d4f399e806ca9d38f7b430fdbb86b0500f653657b19caf772613644d10113464ce0480c41909064a4c6de5f3ec058249340e3262229d3fa33cebc75dfc428f81f55a43d6c869fbec04631a2821ab9dceb35a5d2ba15cdbbebe9f3267b81a4c29e9d688186500ba86345c504bdc2544e582 0x107bb1e50a13412ce267ee82954eaa270da28634d36a45b0e5b77694f632352d1ded110c8389d4b1d3b942733a726884d2e17c61d4fa15f061267ad8a91ecb9b1dfb1d05611aae55f45ddbe7a35f581ab8282ce7147fb45d942401f2dbc6a4326a36544f9e4221357883af59aaf046d01a6985f91ea832432b0a1aa05dc213367a80cab470064ea2aabe9467fd706e3f3db919327a0ca8ff2880eed79f5f3080e956 (by decide +kernel)))
            (singleOK 138 (check_ok 138 1061 68 0x106e3e47bd6445acef8e98d890f57ce4e84f52f1b3d28443c5e6d126645d42904b388e779f6bc52873033ac7d476d2011c056d5135cee05339b1dea2dede862a9272794f0100ae2011578d07e6caa4a04b5280ac60082b7e01c2d7635640ea43037eb01fbde963794522ac90710afef7fdd6a9f4696179e8038a66ffdc39331673371dd09071c22aab31ea2eb60f6d7c0dfd2ebe18936eb9e9a42b66dd086470216008d2c4affd47d5cc5b1dec0f 0x72ddaa5cefb9eb6f589d195d9cb97390a97c911eb7ddcf60261118405a0df274f8a45fb39aacfbde2fdf51b925c7f85d92d75f12b72cb8b9567704b9647be7691724f53789597993754a043fa9e14ea30b8c59794372ea51da9918a999882a3039d58e941842bcaf0c8fe236312aa18a893fac54e34a1100a2079f2ec7c0ec4c0cbb9c27d88f0fbd81323af3cf75dd7715dd6d0df05de1896b899c0e017f940b228465083b67ed6f8b23a82e39b (by decide +kernel)))))
        (@joinOK 139 140 142
          (@joinOK 139 139 140
            (singleOK 139 (check_ok 139 1583 70 0x4bd0a4f43c3fd65aae686be95898a4223eee339584c4775b73f2681de538ca31cb4c40b2f52c5e5f0a24fbf65ba6ca47171d6152cd323761e0d3be182952f89c40e381b8c560c57d0067f93d69eec998552ea4e79d5212b2108b61c7d8bcbf3744fc6d492fe43384a777d1eec4f13d1cc66d837fd82e2ead4020ae60604680697245ef74bc1c0c68b983ebd444079f85c8cb6b5747d267b81c5d14820fb3403fb4a9d25c4ff34262144dbbb1020df4f852798f3f1b6288c540 0x143ae298b84ba1f5bf2dc13ccf1fd9f6e50318685d7ca3e1744dcfb98f9658bd01fb6459c8c24d041a2ed1834894dabf76932e6175de453c9ad1ba969a89c9c82490039b429485282b096f82f06765402c8c3707323d65404def25f27169f2a9d1a84d3beb1ec699c0776f0057810b83497f12f3f2c90f3e0c119f6383b0940e6381f9709b4e0a14ea7b0dca2a94319317ff54841b81847a88f3433b6ddffae01858bbb85ab8c55b45791b3fab4214d8511eb6e0a7ba77c0a (by decide +kernel)))
            (singleOK 140 (check_ok 140 907 67 0xc9b2229e8bd4b29767fbc09ac7678ef3efeadcb0e46099d3e9b3a9b8ed5cb439636af6fe4c37e906c01ae8dd6a5b0fd5c5be82d4015e53ed84e11ae50e5f71c96e5491cd20f5ad9776c7d8eb48c20e95c98cc80b315dfa6856c495adda48ddb845d494efc3b9a2544b34a4b390f4bf6a62d68e6f4245f5c28f047b9934d8dd8785d76c2fdd6d515cbcff266c983abfe490c18e56c4ab2494068d285e48966ee9957b3c1afb81a38d45400736 0x2371ec76cae04d8c95863e39f6c31a57fcd686bc7d95f52c47c07b8bb291ffb37a9156833b63764e3625a8da5778188a54d281a5899cd42de1d7986188e7932a475b593ac2032ac325f2072498e1df3873810d694bcc8550c449e3059ce1df6ec8278307dc161de06af3799c71a29446b72229915255c663df9aa5f9598c627426ec4c8770dd2abd18aaa23532b093f68b3304092226cce1cba71393f8600026aac32bb9e0cbb9a52bbd8f0b (by decide +kernel))))
          (@joinOK 141 141 142
            (singleOK 141 (check_ok 141 811 66 0x9c764f6af30f56848c71db1a118c6c06315437e6be3b986ab7a10c27702d02be2848dffcf5640359419c76a0bce652e02b4db3b89fe356d11531ebdb1a9011914969ae15f3eac68ec043b9639d8cb4b1261465284d8bec47ae0737095964e6169107326e52d067ca5a3ab817cb838b67636f3d285cc64f72a063e37c14cef1112442941efb7ae3f6b8acbc0157e108047c099700b505ed4e0bad812d9124ed6dcb1499c0a719a375d60bf 0x41c4c37978341a5c5151e5dfa33b668f33008081dd357b3240568e0664208cfac51ec538f783dc3987403d3aa49b3926d8b3fd8fd2d67c453d3220b9c3099118e4040528216f386edc4ed50d14d163f5dfddc351c8c0ed5044843b6632198a8037ff2ea67bebd2a1eed6409dcc7299764bcbccfbedb4ac7597c19790dca986773820439e5f8ff15feb6996926902a9111035be67c16e74d1168338e226f816d2248eb3aedeb89194937c2 (by decide +kernel)))
            (singleOK 142 (check_ok 142 23 46 0x8054168148b8c8e43e3d447542b4bf3f9b4fe9ca75aa43ee9aa375b9d12d30ee8610b03a642ca08519d9b07943bcdb924809b11cee76f8d29244081738952f5fa9d08a3733154f0c7655202837fe4d9c1 0x18639992444dfef24fd3e24cdef8a81e4a760a31079efb52c756953017daefa199f504b4f0db22a5ae44740013977f1b58678dc805fbaa71786ceecc0ddf5916bf8e1cf9adb5d1f93db04c397c8208bce (by decide +kernel))))))
      (@joinOK 143 147 151
        (@joinOK 143 145 147
          (@joinOK 143 144 145
            (@joinOK 143 143 144
              (singleOK 143 (check_ok 143 3 34 0x64b5345730a51e52672ef1cbc4c3ee5ba4a7c4008034962d2fa56f69a 0x17237e82d3445ae46ac3e667cec4b61e8b94ead5a9d707b83c6ef74b7 (by decide +kernel)))
              (singleOK 144 (check_ok 144 7 39 0x203969193e7caf6c14ca777d02b9a849c078e273ab512a9a7ff8e3d482e60d5ae2bb1bc6c63f3c7eb7d47caf9435730011d686 0x9ddac4c9b1a8f34d5511fb237361476c8ee80793f0d3feb1426fd3b273bb606e494c9ce05251620fd06b60228e12c0574c3fa (by decide +kernel))))
            (singleOK 145 (check_ok 145 1321 69 0x133d611602287266fc3976b34f74a0bcc59314830b148f3ea74eab5f304ea29935cf7c9e4a13a4acb75365851c3d12df3d6a85f1739f37f8b405e6abe789c46d0d1391e8d39ad5b1b15530b3fe781fc42811157997b36672c7ac11e83557f26fa70bf2e12b88fb8b7520cdb6c9765ebd40d59b16200487aff9a44865e403287e7868305fd7ed8d3b8e32363dcebee395e3bab9ffe1546ff322fd9f964846f4a8e7a33024d5c1a551d8465ecb5872a6874bf86b4d886476b08f7d66544 0x20ad1a39cb5477c751b919f8e5f4b408b4b1f718b5d9755d1522665e89810c093ee3399eabe38dec76ca0b488b7399664f703f80e58ba523856a15057f537b779619b1a5e5f75cecf1be59dc2021c45c677e10f5b36b0dff2b86244d09694658db9d1d4ac707338c8687aff83c188f107c6c803b06a02a27092a65de566b585d7a1ec1eba5f21943bf02f0325e5928feecf37c387670c248df22dfc2db8530e5bb6cf1f55734366c5d685c0f10449e456a83574b00011eeacefee888 (by decide +kernel))))
          (@joinOK 146 146 147
            (singleOK 146 (check_ok 146 2 32 0x6ddcf3cfd21fe1ffde233fffc03cfffff3c30 0xbeb22aca977ce4ebef5ea53541198a21603d (by decide +kernel)))
            (singleOK 147 (check_ok 147 373 62 0x1a10604df1f91063e3bcabc20ca9d755d60d12c4292b63e98c007592ec6732aa468f1420b233e378594003f817a2ff23b76ab72c78e5fd5a16e5db7f9fc3f8ed1407a9921dd2dccc7898111daaf9407b9d2c816bbbc8fd88ffff83663a944201616c336eb3ea08afd7f61ebd7e4b4e1067304a4f179017a90cce7b6a41c3e97ed24f7b09b3bacc61ffb7489ab727b66274b616bca24418af4e963202861 0x5308d2561e579b3fc8432fb531afeca961dd58ace449bbb5beb9aad45feadeb9a574d82dde90511084b04e21e606144e4ff29e06c743466f725ecfd13054c18d8d46d9a79d8ad589de7f9ee403e34db21961087369a34fa3de1ae88d57dc14fdbcd4638742e79fa74f1d9cbd1c905043abb3574bdbd20521e66299aab17ac404ca45898d59bd5a1c12f5f72baa01c072958fee0c0173525c1c02a7407f (by decide +kernel)))))
        (@joinOK 148 149 151
          (@joinOK 148 148 149
            (singleOK 148 (check_ok 148 251 60 0xed73d501cdaa505cf82089aaecd5caac946196d0afa0014dfcabd8002e455916a0f2f1a4906e750d8633e67a8988ff0d809502f3345939fe2d47a39ba7b7d40e98fb46096cf00009a7099f0157cd630b166d4f58041dadfb64a693c8dcb1a08faef5337963e943667188962c75453206834796a3cf190706e4798d22d92fa624e167832b505da3c9f7d7b360f316e9c7c4a1e25 0x742b33990944437aa78aea04c3864dc7570d9863051184efa7f56d0a3ec4379c6daf164b36f3e1f669a499a03518b5f8d86ffd6a3c4edd0b1b55af3d59b7f408a4743111bc82334920b07c44caa0b8b46b2ee8240f984e2fe3d65177dbaba6f078cac3d21f274fdec38e0e0ab5325c42cc6d6892a3562b963fe066e1770fdc3836db865138246015119524020b3717495065fdb (by decide +kernel)))
            (singleOK 149 (check_ok 149 1021 68 0x2b9eb86d162140471c16cea8c58bd9308827e6af310a49a913528f1a6c9dd152086f9f503cf0e12337e41ce48e7d2fe536de564cf9a2775394d58893a42436f0b53669c4b73f34d2be8725c87c1fd783bd28f96b365f88e1a1a6269423cf1fcf2e0ebc188ce69ed0335d3abb7145cd05b7d588a737a549e51da359ba840f89a3443ebfb84dc285002789f31647df327db3c70c7c797282a318aec71d1e3c73eba2b6c1c46b5ff61e9951e197a391c175f73fb8b34136397b24e3b 0x23dcaad3756e7a402b786ccd7160a9e54f1b18aee0e55b1c5da062906861325805a2dbe4493eed0f9caf6bc37fe5398ce017492e8c1249d25e90ef5feeffce8967afe379123e53d686fd7084fe3fa183d9b7f752c3e0ab1da8c624f56659a004e3bfeba15ed286aefb0d07647ca427fec76e40569a9748c104c3210a71f5073f121e32c56c490def161104467cd8c336cf9364ded772ac6628785eca09646107523657232a0f132cdf35b775fda1c94b949a0f6f7c609a3c87e24 (by decide +kernel))))
          (@joinOK 150 150 151
            (singleOK 150 (check_ok 150 947 67 0x8d458933b3d0f5a097f345490f0fdbf53b109ee5b11545e19d875ba647f907f641fe0e4753e7230cdd6bf54ada17edaa7baf102d5e9aae823dcaa1ab297cd7365e4c92397b86805fc72ee6dd4ff288a32bcf86470a964c9cda7758f1865ed8069761eb0d8713c6199f99d27d268101cf805905ae6d9e42493e77d8fb85f762cad870f9ca7de536042c3e739bd3f974132df1db24c02a1abd1f4b9b7b72e7e7191d41a01bb0b3e57989b1b2d309b87d905c829cf77102621514a 0x18e070deb65a6e2d08fb8178e8d424e99df7ac2d5c8352585203669e3d173acd4f9fefe10b6d02287885627d95892c2b014e15729c34eecd197954221fed682e22e18303b0745df79a0737760dec97fc9d13d58f3d0fe8da05c6248ed1f8ea8d9b4e81a30e1332cfb515cc6fac955c3029cf1fcf88d2002febf2b488874df812285c05d633fc0aac9756128bd7394425e4057c6e0ef486fc110d4ee272004c2b90548adebf13e3d4e5243871cd87504d566c70265a3ba1612c3 (by decide +kernel)))
            (singleOK 151 (check_ok 151 5 37 0xb74bd29233828ee1d4bfcf0e1908b9e603a0596f251fd42a3d8c906fe8bc9a2f972c4925e43a0bdef3fa9800 0x3139b66a39d4f0192ba9fd762f9901d7d8c7577652c7a57900bdfe5e547cfd545d8df179fb20213dcfcde19f (by decide +kernel))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem blk152to189 : SpanOK 152 189 :=
  (@joinOK 152 170 189
    (@joinOK 152 161 170
      (@joinOK 152 156 161
        (@joinOK 152 154 156
          (@joinOK 152 153 154
            (@joinOK 152 152 153
              (singleOK 152 (check_ok 152 743 66 0x442cd31d768e5b3116f19186c3a9940878c35910541ed364a355f01e4bf1d789b58d3ea288401ca1252824f376d123afb6cd57961a4c3aa40eae754573fc0b9c7967d60e2bf9100d58f9a2dc38c6bec7bbe15e1714776e25bd81927551f5d0bd77f28a019777cf7e79b94771983e77e2612299586aec1e4cc75e6a1a9d82f3c0ce39036982222b8092968470130ee0e66b464a702d9d97ecb501451e6f6334e8c2779cc42f97bb332c897fdf24d15f0e07823eabfe0 0x80250e175daa0e664f9b945c98a265f0f6b79507a28df2aed1c71ac552ae3f40bae10cec4c68a9d207a6eea49bfdce6f8277a8c297be381f74484c522f913cf248d9a1e8984e46d1c8f81ef8e1cdd693f0b81ffa99bd8f6c9cf4e01d59fae3672cbd323a94f11ee35b85f508f11be1b94510e3fd79e44cee1be6d127866e541bc5b101b73078ac8e99fe98d7db55e7212f9e4499c32743a97e006808ba64a29f3da83e8ee757a20382ee5ab1abfd02ba263bd65d6e (by decide +kernel)))
              (singleOK 153 (check_ok 153 311 61 0x8b699e510911b9547243c4552445e340f2a51743dc65193869d47e1ba29ae84f19f8e78aa9881c6ddd23567838f754d1a5610c71250347babfafe5fb476e5d4a03b5f2ccf577657d29f2fdf3ab5a160d05a472723fd92db04f05376aa09739e8f028a2b0f8a2c73cb7921bff1ffa57bab5e9274dc46b825652f5a47a1d513e2e3d6745baf03fd693e1537543a4aed864a4bb1d266be3fc11fb957051e8a9c 0x3e7eeb4f86057cabcf7911289edd43a355e5a6cf7d908fa2ffaa1d34ec5139d4318007dbfada22d68077640927783f3542a2d1def898d8b3f7dde590fcf09f0d9723447f4592a1dcd5ab3beec9b4e31556f89b8e315b30f2fb0e9a52e0d86062c6cde6a2003aebae018f02e7ed7a8ccf329737e8f3179000e7ea27f8c2dbffda59c4a63b55fe28e1e2e151556799418a8fb2b8718a41814771c6891844a7c (by decide +kernel))))
            (singleOK 154 (check_ok 154 163 57 0x173cd154b9fbc073ac4f149872f08ded803ed1b8bb5937ffe820b9fc1f68078f53249acddc476c624fc16a4c49bf65d6ec75ad4c4ee474e5de9e60018d074851b3ef2da7a765e4c8c63687b26ed066433b49b0c82bacad3b182430bb178514248a95f82523716a96cfa6037f41d41be56fa33787d011ccde938d1bb152f920041e57a4af44cd077c0c8f7e149860 0x6cc80bbfbe1d1e1d0b3465fed26d63753a678567f07b9789d3c404c9ad405424a3eff4e16ca74652ed170266d5432b63e743339a292f0fd50495235c2175fc88da507417fc9c0227a89d08273a123ecda87a88c4ca1fa2332f2e7e7a374c12954e9a2e1f0070767ba76dc6da9f18dc3e368190f27d1605ecc6d75d57f67a1064623dbd0118dcd3f597e14eda66d (by decide +kernel))))
          (@joinOK 155 155 156
            (singleOK 155 (check_ok 155 2 32 0xb1627450a022808bc22c0ce022c0ce012b68e44 0x609ef93a950fdb37479aaf97df48d468e11ce91 (by decide +kernel)))
            (singleOK 156 (check_ok 156 2689 74 0x3864938fe6f539802b099f1b3a4e74a32f50a70513e26e549e3224f9261419d6b357d8ff551e322c114be4450c242067bd3d0545fcfdb72ca35b8133da2ce1d09ba4c8861695a5934d405eb0535aed30e44a035d139dc4c910482bb8f6a6e0341805a33614af8c3d6d95112da011b54059572b744011f16226203ed065871f65ec3211701339212de5b02f4fb6020489b69caed60cb8f429eae628d4594c1400b8db5618a62a8b1d93d85c41bd16090ee91619f0746040a1a736c3c646932a1ea122c5dccd971a0311136c774800ecb42777bddd169e013127f248b511261 0x9060f591b9da6a27080bd38836b7e14a5a4ed46dd68453671e5bb31d8aa786554c222c069e1616cf2945d65eb99665ec53c16eed78412a054508058403d9f3ece6af0ae9489a72bd8489986c6c0aab1010b9feb199214db802761bc55034f4b66fecacc3bcd41391f7fe569052dab6010416279a010db384bf8cc8a868697cf8eac3879341e4ce16e74cdcd6e5cf8e7e32a0c362a33577455d2ff2ef58d83922cadad111f6209b7596725189040b9ac6f8f5f213796d519e54454d69133c7189b40d8d64a16a768609bd657ab5841a351552561ed333c73e3977abae4a76 (by decide +kernel)))))
        (@joinOK 157 159 161
          (@joinOK 157 158 159
            (@joinOK 157 157 158
              (singleOK 157 (check_ok 157 367 62 0x39c44183fae02528425e4c468e3cbe741f2a2355522965eefc2a985351f8dadb8eb7b5abb546a5854f60098b99201c44a29b02766e20bd0034f64b1dac873190b24bb3eac25fcc48f8a7f67a7fea822a917f9d2427a603c88493b653278c2395d18f40644b6197ea7247f68d1b11cc29ada9855842ca00ae9e294079e4f3ce33ce3658e92b0475250cb8e3c1f53bbba8ace03b639ec8e4b5337d219a1c86a530d51986f96641aed 0x1f78f9ca8112ee33ef13dc96564ea840ce2b6e148b1583cfac193222264299f725f28246de435844a89756015793167285599391f27a093601653a5304f5be3d07e2e6a58ca711e0d36f25df5ec3644619034a9602fc87355dd1d11409788a693e43ea6df7096ec1e81839994759dc4b4841c7168d1038b526defb390c7c5b750f4bf67a8448d21f1d38cba524f62cc1331642a2b933bb7f45b488fd39371c2ba10f4734cb28ee6 (by decide +kernel)))
              (singleOK 158 (check_ok 158 2 32 0x7fff80792aaaaaaa19992a111111111043c29051 0x2bb8c453871cdcd6d916cab035de78f0793129ec (by decide +kernel))))
            (singleOK 159 (check_ok 159 311 61 0x1b85374d56138ceabca407b958d9166f6d3ec0e4d7eee909fa743cf5b64229f0b14165283d3d92d81c5c0c4f0bc8df2ff658c8b8c703ab5a3f825f2a7f0cdc4533d883de5b1650a30833e34a03a626030ba7924d82b2e5e1ba9ec5bc2fceb36a395330d2d963bf86ffa4107b35209e783df8d6ed6460e71327127ebe81eae4a2147de5ce4b8bfbd2e5c316e508c2ec721fc2a4bba737af4403873f0466aa93a3edaf3b5210 0xb23e1377a889ed4d9765bb8cb86928569873c556942b3fd3c532457ed637afaf06bf174e320c3f5cd4b1874579ad5ad3ba280af16fb271ea84ea83beefdfca77cbb619dc21c31f3e1c94e3a86579b76a13620590e29dae45c7f4fa82066ec1b22d642896f9aceeef1a310fb33af8ded901c7dd989a62f971c1c61ebf611b00f6e553f83dfd771d6617e899002db856ba85ce1ebd513b1e8a8efa106ebd9b0d0726e3dec12 (by decide +kernel))))
          (@joinOK 160 160 161
            (singleOK 160 (check_ok 160 1013 68 0x3a7c057fc034642239df0004d927df0757784fb6ede34069066180f382ce539bdd137111ec04aa6dfbd0e004391dbcc609b5a4bf7d784bb83efb3b98f1bee71ba3434d7baa47857a79307da29df5824c83d2a3a80177a2d2da941a4beca49af06a894a8db1f3eecb39accf1417cc64034aa71dd6d69d856259666a47bdc3838d64a8f950f82fe26cf9f3183f77b0ca737623cdb164f8f63f520c66ba717cfdfb186e2e43612227c1a9f074ceb3fd838cdfb509cbab12cbc192c407bff1aca222aa8b03baa4a4fee6 0xccf9178babd5f6f9b166232d7679c9b8ace3dc3e565617f2598223117191efe1997e2e8e5b050a508acb7f9bf1d9ac14aefc84bed134be44594a863c3946f27ef30de575df0a628824bfce3dfd8996de371ddf3ede3014472a9f669ca31cab3acf70e5e9740f0b074bbfc0de138e2241190b17d2b14f412c2fa4a73b1a1a4d529a0dd4ff21aaf0b767050b66cf3cef6f57f031a15bb6153de9dcd29d4c171c3afdb27e6f6708bc3fe22eb59965c178ab42d78a05b64f9b53478b46b1f5063d3e21c219fcb19972c (by decide +kernel)))
            (singleOK 161 (check_ok 161 1373 70 0x689cc50b3207f7dfea8f2f2774d015a7a5d8c3471aa2796089a142ba00bf85fa5dbfe07436c7680577d2123b53403d1f8d445f58ecfb9c0065a69cf0d7ac7796bb1d5728abaea5219cb4b01ac4e19ea134f60edad49d0a99a9562edaa99a4a03c31f8a2c23019deea00103fba6eb1c9da1de44427182709694d536cd48559635ad28464a38304e1d5fbaf9831f6f82dd6aaf1a01bfcb2e6fd654a8f62bdd67b08cb472b50a8f6f632b6e2728a58668f57697d48f98d036a94e702cec8190c82906a13503663b6d72654a932bca525f00ee85 0x3a06e46bc2ec31eb8e67b5d64ef21954df470d03c94df703b33537fcfc9034b6d827ba4de3ec75264eed2fb4d9f6f2dbd8549dfe8af983fc0a7d40ec9bc4d12fe4b8d6866aa8126894147f865f83f125b8010a1ec120e94b661642b631ca25edafdb618deb6454c93709d1107b111d93d2200e09b0da28ba7a35d7f688eb5f199ab5287babf3a4d7089da01e952bc1416a19d1d7bd6e41fd4082d469e7302eb8881fdb337aafc155adeaad44d2115a9bafa0d4c51fab5817b00798e2b2aff867b022aa1b2b51a55977b77645ffbbf5529462 (by decide +kernel))))))
      (@joinOK 162 166 170
        (@joinOK 162 164 166
          (@joinOK 162 163 164
            (@joinOK 162 162 163
              (singleOK 162 (check_ok 162 167 58 0x22b1f5844f0334bab999e6b91a39e31c2c075d9f28d41e055957d2f021955523644cc6470b34072bb05d6a5d1bfbcc4dc1c747e77eaad365d13f29449fd91a201a8926a7e8b8dca2925ce376e23d756a31f67d9165881a536af494ba32b4bd90e9c6de968d851162dd11e10756b3dbd69fea131d76864e8bfe8caf5bbb289ce83ca2895f292389e51d237fb6a49a2ce30c8a347e1882 0xb47f4fa05350ac78910d414267b58222c21c0943fb1263bec9d06572773e8d84943b22d979145d5788ca5c57baf5c14378254b5205de6c77013883cb806c8b23a729e7f3ce3c1a5143d7dc62574dc311d158b48318f02475b2025c179b4eba8536da5f671ddce6aaf1b8755b827f2ec3f21287626f3a0cac96a61201a7eafdfa248c3bfecabd8aa1193e4fedb42d0754399c266a51e (by decide +kernel)))
              (singleOK 163 (check_ok 163 307 61 0x9a8fd1b12717e0d985e2d391188c8fedb88f703e9e54c00f2455787b7ceb2c8c5bcacd68874a549ab7531d16248975370b5348c1f92e62677793cc846afbbcaa8ea0b8ea125781864cb3df89f5ce9425a36c186e19d5f9338873ba682eda6b3e07ceed0b104f15c04dea45f8ae6d6b61d4853f5662c1c5d456baf694f9a6147c6b2646404ffdf3268b68aa54332c56fee77b56e3473f6545ebc12443670274f8669719c1cb7bf4f1c 0x97c5a96e76c0996d4dbebd46e84d2e0c5b24566e4285adc09a9d3430b52063b7f50ef51d3386aa0396fb0118af8c50e1ff006bbeddb5297ae3dfa8ceabf8ee11d1694cea83236efd2980fa24e224a8901946778ece0efc34cfff99c2051e8536ad89f1fae181727ac5deb8c949b8379c62b7ba03d4e1769219d7a81ad450623d152097c12929a511c0cf0bd6b84be13cb29b2f39f845813eb05564393a5a66cf4cbc7af24b392de (by decide +kernel))))
            (singleOK 164 (check_ok 164 971 68 0xb74f5485adaa0a7a0e29eb93d060013163c94345f91fa97a28eb26b73e429bad7291cad4f65c4f4d94287e14635b994f7637c4271c9bd26eb4c4a609c0ced134b0add202ed10cf3e8142ec31635cad3fa881b578a6bc43d768404c2bc396692cd9474d91ede21332afd2da30822fcb5ff93fe7833e8c0d0ca905e2c6866efd0e1ebc748e7546d1694d45c44a3fb6a1de1cb7e0d199be6bda3b8551cf921372dd843da2086a76de767c5e4b42cd599e09f99b98b9cddb3de8ff21c0a2301faec7ef9d02c51ea70c7bf6104ab 0x5faf03682a0dd658aa469f39581367621b61b9479edacb17745e3247fb014e829e7c7467fda137aa3b7822e408c29bc834f3fa464bdf94fe6208ca845a4a2b45cb9905a3826fdc375fa2587e2675c87be74a51c1da08553db0825b741e78faaa07bac47acd513776b1b947179772faad59006f9c05f1afe038f555f28b2787aa77e555a63fbfd81995e0d98eaf0205616b208d4cec6732aeae1e010021bccf1c2f15dee25005012f292b28f0e5c5dde695ce822bc2b400aab0908d02aaf7066a4cf59301dfef51647204b89 (by decide +kernel))))
          (@joinOK 165 165 166
            (singleOK 165 (check_ok 165 593 65 0x1db49eaf061969f5649adc94be0050671ce76ca6ea0a4b7ac3277c21ff6dad6c5e55c66927693c8e4d3aa231ae45784c85a168aec72d59b224365e7b8cd5bc96c4a7ac51f4c8d101af202bbb82bc4f5999fc74040e43cfda96443b00db886a94c360a80ed85f53c9272a735f94478b6ecb06979bf34024b02c1a3aa697684156ea85e758b0dfdf8e3741a51ef93427caf71af55ca851a20b8b5a566eddf7aeada665813c67e7d7596014a14bb35d695901c720b500dba659e5598acc36b89 0x8637bf444a286fb15642633b943602614d302f12f67177b16c51ea12bfb5edba272be35557c093dbe125f13b332af3b51c1ef578624d8d63551f81d2f8d511b096216ba4827430148f93e2810bbe959e1c58ae364a24b28ec46fb2f312331282de780a6eba99827a5c3b93ac53a822c10788101ff13f739e2af023b74d78323913152ad9bc16be45ab50d95c2e038f164fc945adb7246f0e803e3240d2586e59b77dc74c459a6783c2fed1d71fc640404535311063ca7490dad7348dc9e3 (by decide +kernel)))
            (singleOK 166 (check_ok 166 593 65 0x3ab8eef2bcdb4ff16910e1ff9a039eddaa825f0a6bebd98295145e5c6eb341dc22fa20abf22238999959e9e0909499da9cbbdf3cc3a12e6afa52cdc0071a1df68202e9200ef32b42a0182b0e6ea8c0985d078a7301c476d1e71f73d7e84e871e4c19fb15304f4457964c11017ecf8e7bad755cf11bb429de42c6104b8fa9c6bf9c0b1d17fc54367be98cec724636fd7cdbb77c0fc1921466b0d5f4aaa78bca2ae448f35418974ab066bb0b3a77bf5f5c20fe64d3e3c08a00d2abe87ee114afa 0xd96beaeb098bff82e58200a183788a6403a3447986dd8cf11e1bc57aadb891d5032ea6709f4280093d787dc508943c8f7d3b5da84787098758ff28acce7e97b20151e8bf02fd8398ecbb25aaddba99d381d3533911b082c029850a7ddcd4173d870db377ab5b375f43e8fece7600ce44285064a87e03b5c1bb0bc72afada63d05bf9fb64614fcdb613c34c9b231aa9c2b5580c0b05bb1201087650548b1e2032d5ab7f22e896db2780d0b0816397de98b1265c150135c940aa0504a0e24acb (by decide +kernel)))))
        (@joinOK 167 168 170
          (@joinOK 167 167 168
            (singleOK 167 (check_ok 167 73 53 0x5fa896d7c48852f1a22f727c39c50addc4c147e2edcde0e7b0507748d5a5d666e24518ece519de82ca90515d893a486c6ea7627e1c34496af425f3b1a0dbf375fc22649f92585e6a797e5a3552447dfa40bf0dc1dc316240869a6c19692a32746d6f53e62e2cae2ed2cca432825d203600f4161f8347d1ea3d77a3802641c427c36 0x769a41aa49b16051eb8c12ad685f8b499353dc8ee5f9d3ebc74bc76fe7d81008b99e33058d823b110e8dea5ad86d0ac92f1da6182dc00bab2ef7323e881e9eb826360c2bc7c44da9bb25be53f9c759fbd170a6f97b0b35db67829284279fe3ef9d49703cb266f9f50dd2352c113934c271e6a0c8537d74aa3fcf1dd617f7182bec (by decide +kernel)))
            (singleOK 168 (check_ok 168 101 55 0x8a710af8d58f4f3e438d9dd3bc6136f3b602741e8b358a537fc831832aeb5e191f13e4951b26004aae2ea9dd01e71f7d0948e07197ae86d1ae896b885cf43ad22fd974e100e3eb3a6ae3641c670b47cec99057819a12dc80ef86a0bb68082e7d54125bc3504019a66d243e46d5c3a541179190cceb3ae1ba0c710bdec21d504ccdfd0d359dc3ad8a588e5d0a 0xda90121b27b4afcc32a5d662d10481dc17c193cec31c8728892b343b2b4761aae5432ce35d87b6358cbe50bb18b3916ab65bc2480d26fcc3912ce7db6162361a673c036f6b27c067157fcf18df95eb85b55c19df2f3e8d4f7086fd06f81d4b9d6467d52d890828b3a737dd894228c1df95a68d8aab3d8a957c87d6803ed371a18e6afcd949a9c49b9fb8ea8 (by decide +kernel))))
          (@joinOK 169 169 170
            (singleOK 169 (check_ok 169 181 58 0x122cb441e146e7fa22ba866bc56ab48a598d139beaaf0f3248a7330d6590e2395dd21b7fb4ae1219e6b896559170ffe0917be8ee8659e58b1348927b03ac8a6e76eca2f50e1392076d86c37d4c4a83b3766a2554a0b27d399c12a8845db53574209fb84b3e2af5177fe328ea50954d9cc0d4c0c76b23041eba4ce02c1dfaed8b35ce98f606acc3d17aeb98bd9622ced820e2ce0d4870b1567e4d754afc6d7c 0x9e2057a69921dfbe5ca6ad8f8e2ee203224d123ed8be559d990f5d69d27324aac796cc2e2a5a89b6f8f3cb6f210026d057276d6ebcdfaea81773d9df55ec11c5cae2e8794418ae3a3cf585fe7bb6aff80a6433c2808eff94d23e81045a3e8bd3a3f7212f47fe52400712be59f1102a475415cba62ffbd6d863800ced99f36634db60b7f3860a388fde36944946fa8b9d5a8205583e04607cc23a625f4c0c7 (by decide +kernel)))
            (singleOK 170 (check_ok 170 2671 74 0xdb8343b44cd5cc00c1cde27c4d5946bface9bebcb7e4ba7878ea2a771b395b7bbf2b367e327a1fb1f60010415ef5429996300f48cf5e90455f9dfc8c6b5743b2cefa17ff7368c69639884f53f991b018b425a6c229bc9a5e4ca504252003b2cd60a444ff645ef2f8c95fe2fb1c4c571ac6514b5cd2c4f26006144b96d71fc548daa4836ada5708c6fda123dda82c1e41fb6380ef4e5456246fe89997adfab29f3e4c98cdfe335b0a2202a4529f38ff32ef6dcdf23fe14504bf453929eaf3bdd35a935df53c632b6ca0f81be924b8d1b85a19d11311b80223cd53b59408f60d31ad573cd5bc8d3553616475567c95963f7ead 0x56cddd310ecc5faba7297e2ba847461150684a7f403055c3848f1eed0ce47dc072982edd972015951e7de5df8d453751fe1d8595a4ab498985303aff564ca30e34fe952ad6558122636ff52134857643531ae8c90215661a7a42a347caa3bad70c2e38d3be720100515e4c78b9c15eadc69ef9750f1b3ada5605e8520a0855daf2a91c48eb3d224d54e3812456ef6aa9354b64ce883dcbe671dcf38a832b25cbae6030dce3c7ccb74f87798563210b44f89a81a136b08d78eebf8ebd51f7150bc69bd6abd2fa24ef52922ff13a3739b30c7b9986b4fba2dc02b0f5662f0f43ac085caa39ed23e66208d2fcd14feab3701293 (by decide +kernel)))))))
    (@joinOK 171 180 189
      (@joinOK 171 175 180
        (@joinOK 171 173 175
          (@joinOK 171 172 173
            (@joinOK 171 171 172
              (singleOK 171 (check_ok 171 571 65 0x4ac74da0fbd0c71db3eb5f55913b663ec8e44a3a4074faaac02aff7449666ae86690ba6d0fd15e2ea1271efbb192ef9f889dde47ade440f5906eac5679122cbca95cbbfd31065691f661d13c342fea4c50d0ca8d9213baddeeba9311b17b4f29e26e016836dd517dba4439940d60b4d2e18bf5996749483478279e6aa825e71b45082777c5c291c19b2b27f2908d71e41aa6562a0cb65a57bbc8f11c745167910abcf86a13fe16a766a1f8d353fbaf2fc1852cd4f4c71ed93888da5766d8d67ae76ed92f 0x13b0824f32189ccf00a98fef202577d391d91383c469b90a4bf28ddbd70bcc25a24a675c7a81972fc12beda78b7746ca41b5de8cd74b1b041c103ab1095345dc9a84f063fc86b3a9382b2a5107feda93c3d399325ecb2409f672e82429f528b0454e60b8ee95768d0a1f1f233471db8b349059b8a7af38895c5306681be274649f55b97298eff1256fea73ef7ff83f77d946d44ea4a05b164c4ec0ac76944ecbb9e4163bcc2ddea333b2543ab2685abfec470a40b980d2508f366c599221351ce9345d23 (by decide +kernel)))
              (singleOK 172 (check_ok 172 1033 68 0x732f67e9aee02d7a77efd172165e4139efb73d660f9faa4a345e486d9a06a4dbe3f6a1ec126158adbcde671e9f599135e2fec27d0dc386d512136e6b45a1a71c112794f7667516d53a9f203be5b36e86663cab17bb8fdb6eaecc9ba0ce63c6e2165102fe1ec2940de74abb9b5931a4dcbab3bf8a6dca4d21dad2b460285443f3a0849d6347731dacc5479783b1a4ac43499d973fa8c4d5f83c8f94a22c387fe6dba4a81a09c3cde2eb7dd29b8e517d41c7ce4a2bcc1875a50e800f6013c2b448e0e24dc38e35ad6f37cbd8436adf36e63d6723af26a80b4 0x423d40b309e2b8748dc21b5655075eb5c6f5c81cd2186c79a24fb4b5e75c00b277d3e27355869c94204bc85cabad1fd61dfeefcdf1d7d5ece41631f5431f564acc0e4b1e1bf8f985124aaadba4d3b26db3e81391af1933277f632b45dc15a5562992fb129979d6538808520d38a2b94c65214f84276228f01c862f1eb90851628cfad0dcd204ebdccaedff7ad69869044a8b38b876d2fea70f2b069a0390018e338bb42975bdcda2ebda636c557f65b4d12297c627ce7b3e5017e807949f060351e59b5bd54ccfdfab863a2027d7380ba3bc16c0f7cdf5b (by decide +kernel))))
            (singleOK 173 (check_ok 173 2 32 0x36ee79e7dfe1bfc36ba8c36abed57daaef7bcaccb9b7 0x7cfc1c7ee993e863a1f7a0d18c1fc87a363ca94d61 (by decide +kernel))))
          (@joinOK 174 174 175
            (singleOK 174 (check_ok 174 2 32 0x7f86aaaa192291104282828062a04045ec7dd7765745 0x20eff94cd41c3dfa3843460a9a62976f4522f7ba2002 (by decide +kernel)))
            (singleOK 175 (check_ok 175 1423 70 0x27bf0a4c155c53af7cb6b14f7c6d42591aaff55a6c546e62fc15167ffe3943cf504f9ce267a2720420eafb8272a3a6746af7a1d3b8ce2456df02c9870517748d2889dbf5779f1ea0bbed0481e81cf9ecf38068daa4ae61c5083b62252b7b00b98ed8e0394d3608adfb5bab9cecf29d010fd723ac81888e3d3da959df127104ff36ef55b21c91e998a526f2ec5eebcd3e61ebfd5337abd7cd4f005101dbc9fe533b3687df5d8b348672748074499950c2d32987328096edec0018eefacb7028a7d48c5a11c9d9b1ffe2b2c476b2bdb3ab1f722f83902b957f7df67f7fe2ec126021eaf51533b 0x1a24a2cdd79ba5e75fc178c39e0211402ae0b47ea0540084da241dbcb3806af4de517849820f01bcc401fef47d31fe6ebb93c5cca923494918430c9966057ae6996bb0aeaca02e8b9450de876b082be0ce094b39dffe05a426f4b65790c678465b9b41d7f0c6cfb6127de7b3b09fa7855c37a3612a71f21caa1f28ce90e62df56d30db7373cef39d967b18853c82721a3106613f91d4f28649c5a16e84a4c1af8b9035fab90a99eee7c5537a78254b8763eb7f8ccfcd7cc6aada10155bbdadf5660de0beee3e1cbb5ff9cdaeb82ae0cd24737c71208411bef3e78b57ef68c3c2522174af0b9 (by decide +kernel)))))
        (@joinOK 176 178 180
          (@joinOK 176 177 178
            (@joinOK 176 176 177
              (singleOK 176 (check_ok 176 1373 70 0x929a7d6af1c22178b7d5002bdda581b88f2bb4ff09a01351f6d8a8d24ed263cceeae1e6936226b9008379f4505ef9dbadedba2bb111c50465bbf3dc3250809cf70faeba28505b8a09bc1ae7c4c12e286a7777697249d572a91f0cc2f325d356994b726c9d22ea84367341a3c3a39e32f61ac1adefefca30634410cfa7baef4515ea85def0450d5142dfea2520ef67a97c04a7ba4132e7fd939c7592e0f521dee149b40e163e41f0f803f52527e60873990920a13e35821e57ef6b44ca8fa268dcd4170931451cf4d8d7d6b029fd7b074ec19377d4b74eaed4eeb89462366b4c1f826d6680d5 0x13b19781221c308cd21b85ee9af5cd558fc16bcf04bc9fd01dd99b3eea7b719745887119191d2d9f2a610d50727e2aa77193a64dad46adadd3249d4570ce0ba93049b0b3cce5a5ccdb2f18767751c722e89c3fe26924a9c3db687af14d07ff707dce3439ac05459e5ab5065e90d59233726a6512795b9d92eb22a7c83a03639a37dff56762eb4ba650b54c8ceb961a95a7c9026743a5658df83ad978984309d8fbb4afce72de44b639cd6c2e500c1e01c4d309504dff77ceaa2630919f7203f8368175e05781e325c4369ad07168a2f54aac43e2a36232fc95c245403091017f3ca6aaf3fea (by decide +kernel)))
              (singleOK 177 (check_ok 177 2063 73 0x27b6e67c437e7902b3e56dda0c523d34f75dfa01cc872bdf9fcb9cc03f65aa13f8a9044eabbf9b968b4b0043e4e50899331a13bf06324214c940098c190c933ab2e2fccbaa3319c55ee975abb00f082b3ddaa3e56af8231376944e65f4b3d01d22aefb40c7b56f18fa627ad6c51bea95a8326e03b3021d46b18212fdf530c0589fcbd44d8e46b324bbdb06376bf215a2b99e2d61703413358abcc181b563d54ce13d3b31b555534d5a0f30f67c5a762c7484ad2918489376e6b4296b9ea77b107892e2d151e2ffb95b2bb1e59383f71517c412062df244e5eedafa9e3ce95c52d8c19ec23d08b3eb7502262a2e0a01f39c46e5dd 0x10d3ddd8ffb181057c82a9c5f4953343cee06bed33263362618e0cd0a2132f659cb5ed5b9e580652da3b00302b139dcec3f36d23862ebc91737680de19380f2f27e2f9fbe90a0013801d4256e9364465316d16e9581d6ab3f280aaf65f2301942247a72a97153bcbcd811ec4eebf1fafedcbc8c2d1d9e2091acbcac833d73da34f2123fa78b7f2cbdd71f73d21556e7b08b76bf2275e327d0b85217edc3239d818347a1e519014a4bd17db71a38c10d4bd2f114a660046789de0b0693cfea3ab46b5d0cad42b5f5ebef5cfa598509ca067d596e8f2f478069287f2b89c4215abf968f850a08b90a057be87a25cc47b0aefafc2cd (by decide +kernel))))
            (singleOK 178 (check_ok 178 1549 71 0x86064c9bc1ca710701b21e502a3bdf3bff2914570f7d97bf1b670e8d1ab6552222cbd59534eb3ac81cee951d460fbdf78eb606f26bf95fb314d297eb979c25107325b716d59bbb6bcd7f493fe4830c3f634b78b09bacbc013d9c832d7b5e388d46d1e4d2481cf4f4f3293aec6ec735a162edcb64d21ec627937d6649766ffc05288091e8bff300e3cba9bf0e0bde99ecbd019bef99665504d63b72cce1f4bcbf648844c8acf8e7cfb6d4d59957de68fc935d3a2c44587cea36adad8bc0c3aa381307ecc8f84ff57faad15ac0ed5b98f5018ba49cf9225c1afd5b0678951b4a06771477504419c1b9aad9970a 0x3bbcaa9bdea92b92fe25b30f40dccba01428fb732c498f617e1f38d25dc88f12adbaf7c4de9ca9bb94f120942072438277a9f2b9f1a302ec55d0c5dfc69cd3c17d3a31f130726faaf28c9ef412885a3c148e34fd6887a89e410b1f0d64165e7162c8977b38321afbb0e62b1401c1db3c172a37062baa3bd5a56f0ec7f9219c8f548f723027b43c6318e3898193ff45ed85a0758e5f2789ed1a30492556dc6ea67c1bbd95ce6f02ebe6434c56918e3f786ea6fef451d238c7f8d25c0cb69456efa12465e433a58ddd2c61c9ee69c5b8614c0a863393faf155a9fa7081733e745b3e4d82959fde87a16c70b898 (by decide +kernel))))
          (@joinOK 179 179 180
            (singleOK 179 (check_ok 179 2 33 0xb9c3867fc03c3fff3fc3ffff0000ff0dda098f2a00a35 0x145a1ef91f5254d34a5309c5348cd736f7c701044fa4a (by decide +kernel)))
            (singleOK 180 (check_ok 180 277 61 0x1a88728077e149556258f4a2a35b758f1b09b8395d48b1dee16f350c426abad7ec1a1489388718f68cb99e4c56e08e6e8812aeebee4452621a12d975d6c34c61a5d22a5d10e43a8bc5b5f76ff4023f05e50cb0df3840a24c58d352322d1162999c22b25785bfea6082dbb871e6de6c41cf548a3801d824c3b06f29398f3ca6cf4811ce6235966a6d84ca73e0b7544a64f72e530893ccf3d03ce2a83f974788d1fc7fdb0248c8620696d5be41006164c814f3cf1610faad 0x3ab6f109721163bc38ea2a4563194f3fb3ba32b64e4e7f308a78a0e1ec99ff062692ece03342d0b361b29ae35bb9be4a239aee4ffdb364c9160c88e466ca960fa6cfa332bb5b79c8b7f74fb7c78c18f605e08785dd057cf5c8a9a6b52feb91dd8e8dd88822cc7890f5469d0f75d214752699cba7280eb51936746802605123ecf1ad66ce66b5e7d20c821d596a10e4e2392fbfe8d1540c533900c5b34c5091b8818864c5ad756838a93fb5ad19c9030a6a2c66302da01 (by decide +kernel))))))
      (@joinOK 181 185 189
        (@joinOK 181 183 185
          (@joinOK 181 182 183
            (@joinOK 181 181 182
              (singleOK 181 (check_ok 181 991 68 0x3c2a62ad205a11a0887172d437b6a56565e1ca2f1e6ceda6b318ab26788c86d3b76eaab0ebf76d0b505adce3014fca677ba33f100d20bc4edfc3149b668a446d4ab1d31bfed4dda68778affbf78c4103321a128bbd8290c852e7d4245988752d791d37db7c1a20cae340930155b24802abb82e44db4d397e0e2c6cf16779a1ff57f0fabbbc545489979b8c22295f5d4153e718a3373a260dc856cf375bb309b4539b929ad70323d5ccf101e2abd66250775421a7e548565fe1cdcf62fa325ceda319e4d22c6758f73ee6e3ec76a66e96516f7715f9400a8a1822b3c39bb6a4f34e2 0x23b14648445e29ebe2ae173687b3520fce2f67095dddb3d8ab3dd047777488e8556ce9bacf31fb244f701f4f42f9970c15f93b8c1a2c5aed9a2f267f0163d9d7a1a31eb1c8744b4c87b51f5e39189b3c2cd30d7ab64502480e71ea7aa9c905d32a131180fcf946d4286a0f0cf70b2371a0d2a9a5e1472498ce0f98099aecdb10038a094967dcff69c980bddef5d6e91baa580534020e42263ece0bef92778250240c931d3d37cc14793d5ee638d8a4ac491ed5aa940f3bbfbafa8780d84df349fa3e7f7b52298ce8dde91a7c27852300f3c7bc11208a8b3ede78637346e28a9ac8f (by decide +kernel)))
              (singleOK 182 (check_ok 182 1433 71 0x1a0746926c8f6e5fad4c1c3c0276d7f70e9082ce675ca1aadaeeecee979798252e6577595ac5b359e4b23ea2a30fc8e4c76cf3c3332472edeb053f4dcf402ce898e01d8c83551910d9a3d6fc08fc3bf9f74d90abf632e31b197b14f02e02a08981b152599a2bfd3518742b1481f7b0b329a8629b53288274f114a9a42d945437d57f5b01bf3acf918d668874ffed00985079de69f8ebcd55472a675f698f0edfd711c64abd943e692c6f1014eb0514e971277d31cff84ae6e44e58951796b61a405e8bd4f9506933cc4ae1d80dc9955210662abace1b29c4084a6b36c732996c8625859fcee498e2b7293f5bac5cc4 0xf553f173973f0ad0d5b8237e3286b6a5bc89ccd2a49aef456489720a41de94bbd2d97fda4403ca1d0e37c59a1bbf58ea4bcb13567c2217b50d3a6e5b2ab207bd1860c3d4913e3b83d25d7f794b9e3167114ac25f6ddb4011d899c32925c582962c14c3c0f7f6817dda8c33c6276fe57cef501f06fc254db0461df5bbafa7ff9ea51635d18a969379656461fd0e61335a154ba55ffed2d9d128f244e3fa4c97dab75c2ccb80d535a91e4af950b313be753823d4bb9ff719e17f4e7f631d68f8241d04a94d1978e892ed73ccacb7e6d31915b53dc30d04bfac486b7303442a86a7dee3a405ebc385d66654a2b4f8bde (by decide +kernel))))
            (singleOK 183 (check_ok 183 2 33 0x8b011602a705c58b0017162c005c58b19d7162c5c5c04e 0x76a0d2350e0a1fc8c948f575ae9c9c75d4f85ac762c131 (by decide +kernel))))
          (@joinOK 184 184 185
            (singleOK 184 (check_ok 184 347 62 0x3415ec0f8c601bdf6ddc3aaf346866ca62b18d1581c42a1bd7c430c949a12b1231b68a4e157d316962808e956890470285b5992bd4f0e9e39114f3ce91b0f89e975f0d7a482104822b7f3c0a97d77c3fae47766097ee5b013ee2c77d02e3c95bfa9ba5ca631bc2df17eba5a40560157563e716c367945be4d1a2fda27e173eb7c991a97d6bc64ef4b2a823a34c74e8c56987812e281b53eb069b33eb1980bdca2a79f28a8c4abd2f60a4f7eaa800c91576c43d72d7bf403f403e05e13c8371325c284 0xe33b5377c305294559629d6041cb4fd4279a9833d8743ee934529db822f52adcdd58ced46a0a49f53dc4098d6bf389f84eebbf393c62f8e9133de5e36ccd1e9179eb59cda9583e087d234b7f68ab959596cdf307262ebde46f20e25e3c31878857cc364fa69a94b0b48c249269138a16ca3016b5fc06e81e85d376c6e57f8679b2c1e58d44fede8dab659b71787e57c610ea444916d45be06c8f259ed5be285c67b8c1c54697603251571c14bdcc3ac27979a43166c9d22545a9c5431b23d6bb3300 (by decide +kernel)))
            (singleOK 185 (check_ok 185 4703 77 0x2794aeb26e825d87263b3fd6bb9bd92a27aee490f4d3e09d98b7e615a984740ed98f07e5d29c2e39f7394c2ac5cf5f8cc4df3f38645bc6c9ca0411572bf4942457e992687f9a2c9539b4659c73f2a5a7fea3e1a62cc5af2769ac4abf06d5a0a6f2e5745dd45be6a65c63cb2b7d4667de0a2ee5b37ddaf79c83bf581b949439cfe025a91c185daf5905803562916d8f09ce3740d8d3f4f454f25ffcd0f377edad1fd43e89698259853923f08e24f646210174c9afd2a00b29cdbad3802e0c9660226f3b141c9ed7967fe3b889df4a791255646c8dd9d0ecd402a608aebc83f97bd4a1c426f3f71a531f0c57c879c473489077b33f1968ecf0990a97308ed0735b84b8d1183d1f2dafe4aff66cfc84e5a6d9687c6fc8c3544d37541 0x14b9772e393b7e7ba0bb3a0789c6177047b1c607348b5b9b58cc962456ced1549091567c8a394eae3d13d099ec2397659b7b7d61272c0f5c1f1daafb6e1997c27ed60a7fa9696bc4f786f06df9fdc7b9a442c2fa7270af72791288b7a36d709a6df1222f45a78d40a7f2c959ba43a3c73fe3d45985770e04dd56abc36687b64999cf5b9878d19dd727b7c2f133c609243e38fe24f5f08aa7e0e1c53b1aac5e874fbe7a7053d9532f75fc74cd3e616916dbaff477c6165b0105f32ef8b3e491d545b485267e7068df4e7c7bbed65cc0879ea033dcdd013d5eceb9c55c3df96be9a9c01a8c4d4bd1c32e5a1d52df7794b7b48f6e2b5783098be87f3e9c0686cb9cfbcbbbca87aa11b56ed0da0b4effe73e804a5e0eeee5b4d8fc7fb (by decide +kernel)))))
        (@joinOK 186 187 189
          (@joinOK 186 186 187
            (singleOK 186 (check_ok 186 2 33 0x6a45f670bece70b9579c97027bb2c2e5d6f964b95ecbbb2 0x32062fc18959a1e088d2412a3b2a4d54a95f518369f5933 (by decide +kernel)))
            (singleOK 187 (check_ok 187 1019 69 0x2cd6b481d9579ff85b3653c916dc9ad21781c977be686c196cf11e07fd76b55b79a98bf4daa7cc82f40de5ee09d53d5a2407f98f5412b7d001db251e8cddbb808e84b225ff02a800d065f5a95ce51f6f77c01c4e58ff14aa862be688ed36b0feae597dcefa1dfb6e244649fc56646eefbb42612b02a00c3492eacded16c9875384a225a70f73e745e19aee372acff85c9b0eaa0bda30e1af5354cde498407222e7e47298dfd5f772623f64523d3412894dc0ec2adc707f6368b8b984d9f9092ed6c215c49f7796470c1be294878e7eec3bcdf63f510348bc6c0aad3ac2b2806b14ffe3136a66870b7db3 0x92e851f26e8ead2a959ef26244bcb37868c65eaed621742da4f55499b10aad570e38d567593fddb44bde7930578aa9b0cebfb0132d879ed4ba2de869ab04933a16a3448f8c9d4c2af4bab05d11e1a4c9cead66767f822220af607b03ad387de1eac87e8676a32d32a60271846f5ff03bfa4b5b229d03f0cfed05cfa95a11ffe1748cccbf379a1ffc88283feaa8f969b5f8aec12efac1fb2643c7ef57088ece84ed82d19ea2bf225c862c9341a0a72b95cd11ca0c36ec72e5046cc7a73c7dfd5b3f39a8b021acfd67d6e80e855d1548b3370995ee1ec7a695bd47e5d302287e2c08bd0e35793139e9a2d (by decide +kernel))))
          (@joinOK 188 188 189
            (singleOK 188 (check_ok 188 811 67 0x1d6cc82012558bca2524e226a91389c4dce03d0cfb949a35da21af486ca514ed995bf5e0c246f079fda25ccdd600dea7588519c5bdc22c8d1ac41867e76742d9eee7d62557f8e1f5e06335a424e10aa57fe3127eb2939d7cebd71e88d8d2b8762c8507d4fd08a9c55bf261a693951716a15d20306c7fa9c1f2084749c97605039899fb36d8b0ad088a3e926e5ba0797756efda3be782d89b55e3e078c6524bde5064f5305b5bba7c2c58668040596742b0cb618cceac1936a64713c2a46ae42f513de03286a8406c4cf15ad8db25ddfdf8328ba32b4f5480819454e77da85d687b9d640 0x144519788629913dd7bb62844e7137cbedb03d844a009382f7c992d5c5f8e9b7c3db313b36270b0cdbf98967b1ff4f64d7f2c9360ee3580cbb100940e792b01550956eed69f0f682e34d613bae713181129cfd3c8c6a9ca863438ceff2c13e37fe239f8d17abb94b7c0472785e622e9e574e23b3a20ef9073788ea4bf0b9bc1ab4b5775e1e8b2999f64a061d0638894c60d4986aa98d01aaed86c128b504fa4b26ddaac3bfd8fce2afae3b1c865b79cfdb08d238ead20b37a0e0c96466d8dbf506e0dee977205ef11c04a826a95e26a46028634688f84e1886b170fa67da9fe5f98ac45 (by decide +kernel)))
            (singleOK 189 (check_ok 189 2 33 0x36db6db6edb6ed83cf3cf3cf3cf3cf3cb213213252fd6e4a 0xfffc55d5380b4d184512c6560d70eec70e6776ef186b241 (by decide +kernel))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem blk190to226 : SpanOK 190 226 :=
  (@joinOK 190 208 226
    (@joinOK 190 199 208
      (@joinOK 190 194 199
        (@joinOK 190 192 194
          (@joinOK 190 191 192
            (@joinOK 190 190 191
              (singleOK 190 (check_ok 190 107 56 0x29dd72027c6968ecd6a6c4b45b9fb22448e6d34321bf5deef3218fc2b126a6b3cf955d047e022ab4ba2d9df82b96e22a99e1a2f406fa09c2ffa8ff827ede09aef6e0d06581b55ae9649d18594d0c7647362840027da63b40bd2ee72ca72c8b7991e5c3cb95c06d425d7a6a3a4ac9b1b62128e2500068a76270f50fcfb2f001dc780d97d4d5022825fc318dadcc4f10a32d537a11d737a56155979a649890d5b7d 0x65316c2f6d516fc2bec422a048de55ef1256ecd26b1d395781152c9b52b7e0d2819527f7b682178710a3527a3898a5cc82b65ee50f2d4a7f7244ad82e870c7a12496c64da704706db7b1fb2f2086ba2f94033903de47af19827fc8db9df8951b7482b3ec411a63caa7366835fb2d82c2aae8d91c03a87d1c851cb66e6f495f2489061f02034177be2503e160a691685183df5446ec32243906981a38e8fa63b (by decide +kernel)))
              (singleOK 191 (check_ok 191 2 33 0x800000008000808b0000000000000001800000018001819d 0x32994be312d875bcb9e25ec88907006681ed88db11a6cb75 (by decide +kernel))))
            (singleOK 192 (check_ok 192 4657 78 0xc0312282cbc883190a051452b4c22d0b96eab1fcc4a6e72b01ba790716e88dbf191fd001e9292ecdebd8e08e24ec31aac7177e1e3569683ef2ef35a3fcc8fef3100033d54cfa7e05418b3b84ec729495ca24a53c635a3f1799e176ae91af57791e3cf7fa9e11dc568efe3cc5a65af402e58c48d78634d54b5b1e4fb1a40dcaaf21c4bea036b1790d561705aad239203457d1067bc7871bdb43c5846aa9f281e3c7c333766ec55bb781368f9ddcb6fe2138fe68ed3ec0feb423ed5fb26ac60f6af9a000917f0fd9ae31940ce65f191665ce9a86d696509e675beab955f06f6070e13b606f067160612f93f37b15a0daebfe8698cb65226aeb5ba20596afd1e65078262c9dfd46ceac46d443ca7b270f7543962f855cc8983fa613edddf2271552f1efbfb2c 0x4f8dd41b415822f264b45b490b2cf1efde2bec9e2aba60818a785ba0d8ccce3b85deb2a368065b8cf8df19876124b0b2f0fac9e93d6b2ac707ab348174688efc40f72e2def89c1899794f42e37c68964284264750dfdfd9c5effbc512a558cdeb37de66b901b2aca96a52f6d164b695cbf8cf63ee3ff8ca2a7ebee0fb444056833834d3e030f35f5122d57fe56a8abbc1ac7377ed65fc32c06f9e32062bc1553042c85fb28e533412a4d622e8974a3bc687808e2edd18f4aab2b29611c9830adedc5dd141da4a614850ce7a3f235679c8fb6b6ced03dec5169658ccd659163ff60f26c10271675f1bf53e44d305048eae47dfca8b4ee1e19903b1774ac72aa050f3600c9793d01501992192576adf1fc9343e6fceb6a192e35b0137eaf49974862c2f49a3 (by decide +kernel))))
          (@joinOK 193 193 194
            (singleOK 193 (check_ok 193 773 67 0x173c2d78f4bdc862a773f674b069f5c6402a81e403db93b03fec035ee356cdb6c54383510844fa0db611b56aa565ba51fdf86c0187745498c27633a669be79864870f73976660d813a2776484320d37ef02128f092839ed08cb66d492ec51afed7e36b33f2bcc2652585df655cb9779745d22bca37b2508e0243d61c7ddf13f16fa03d01fb6ac7b954ed8b116715004e0f3616058c634039ef9cf98fc92c7a9630b9148da275286ff91c3db20e04779e91319beb730185dbcf670785dcd5449d6a474f870b8c18b1fcfa389236fa0a18a1a60c881e698a3f3976dbbddccecfb34ca9686f0e83898c 0x62ff32eca3d2af419efb00996622f7a3676d7bea3b6ff366f16a11d30792ff90fd2f4a43c37251928054699ecdbc5e6830504e9ef76637aa08b86f30ebcaf178a327b47602e194f3e03a51b35b25691879ca8742ced5007f5ea5ed7b2cd96c8db3ee0fed1d05a1cf3721d50dc22d047704ab402e042a19d48111d3af1fa576c84559c537264aecdf6b62e7b41f0993374b1e8ce60961b1177cad735613407f76b4670f6c8f778d212c72349bdccea66ff68d491320d721277258d3e4f9ba9a477c6f0efc20fec8f2d0088c69fd778199519d573e0b6f5a09b287767e927470ae99b4193448f2f1c (by decide +kernel)))
            (singleOK 194 (check_ok 194 2 33 0x6db6db6ddb6ddb07f3cf3cf3cf3cf3cfbf4bf4bfc84c07f87 0x7e54a2ab298c055f8c34b55ca5e7339c1e46d760543fb338 (by decide +kernel)))))
        (@joinOK 195 197 199
          (@joinOK 195 196 197
            (@joinOK 195 195 196
              (singleOK 195 (check_ok 195 571 66 0x4eb8795c998d64d3059d7ef01bf08f82446a3b9999cf1bc9f8bc32d9af0907e1745540b75264aaf8d80cb32d0323868bd78da333ad00b086cca1cdce0b2534b4a91ec000c1351bcebd2d603dc74e366ed250941857ee52c3272edfd020e78aa6cdf85262bc0420c6ecafdcdf2b7b5a1965ea9bb99ada3f9aa6abf698ea363bc625eb3f3a863ae980c0ae544c604993f326c725036e6130329f4c6fb1709154438ea4f63ad739e500ccdb6dfee34cde09c8ec48d9939a8a98fc044e0811ba977bca7bc26f402e55b9744266f7ba160d6a09e94859437b24f74a3ad68e456f172 0x3a7b9330a6c6528c7b6949c3ba9d6591b500fad5a051a321b1e0ad3c9e627dfbdd7d54b60d13f0c813c90347f6ccdd9de1cab956374d27f190c05ffdf6eb79ee5a7930f287c778899516742b91bb5723cd836a9a044e2540be06cf1f8329ad6c1bf1eea2934247a3e671fffe1f95582fe888eda6b8142b9072238a29c71ad48a4494a15c75e29c767ecbda8917f0e0d84133ddbc35eb0751d830570a1630545ac3713a5fbc13dc86e1dc792a9e4c0dcf56640451577ceab0cb88a892bd5229fc21cb1ebf97ea730cafb0c182461a3cd85123b85d70f4360830ee64c1454f8a (by decide +kernel)))
              (singleOK 196 (check_ok 196 6863 80 0x4930b3b5ea4e889a607102833d53b87fddfbe08de21b9dc6fda35b0d0f5866ad7a82ddc67a09768f5c544fbdbaa9582d4a7cfde3455e9e08a12d0cf5ab458992fd2c979981b51abeb9bac936d78520a9898f26627c80d79b93a64d8447dad5af4fd1fe7170e971e6bd9668930d0c45a4c30c355e8a11d0682dda42a2cbfc0e08c22a6a882beb3d1c405523ae9eab9b34e90d2ea8a35586b287630ce3eea94b2855b388e7d917175fedc8345e2cbda09e8328906574174af32d482f70826ff070ed6e1cd243dc4a7b1d7ef2f4d01c7c910b32ac7789f06ea7fbe88ddc9300b6d6893eaaac8fa306dbbbb0021ef05b7b98dd4d515acede64716f113f4f8892db7603d9fc9c4fed6ca4a27324c0c0bbf1a2b436eaddaa4a7275e6bca1c0c7bcb629d6fcbf8514b4301cccc9e0e030fd41481fb1210d20032a54c 0x2704369917066bdd5f18df9481abce0b7162005d9b6224484c829caeada6ab6629cebf16dca58aee29a4f17a5ac1e84bb41d0b528943b272cbf19201d197b4066de466c7c3a4ee10f8f6516536853d329ece1c617411501ffce2fe0423d43ab094c3a162ef7686c0d31bf132360b13a76a0e5c3b33dda628b050c4ea782f7036ac39dd571c1025c7e2906927084e5d6de8d7aff8f5e1b10553396cc871b6f16b542668b54c31084d731cc068b03d54f99199805b1387a0d3b7df5ec7316e9ab808ceb89f2b29f8e4ef49e5f5e1e92133c272910f5424e3f05c149b300b81f395b4b9fce728cdee140fda4b9468d0a0662b384ffe5aad2cec4ccbdbf61203267c706b7b3c8335cda5b23e3209ea18d22ab596f7eb769163d6799c823e8eb71c9597375e2055b1620df6d5c632d1625a16d0a82dae0091cde87 (by decide +kernel))))
            (singleOK 197 (check_ok 197 1907 73 0xbbc9c88860481d957f4628488819b97bea518a52ee869b135b780ea4bd1470d369791e115a080b2a19d4747fb8626b132e0d5d4e1f1c1ef93e1c0fd5818834ddc102d279d7f8a914512751589c2f139d8ba36f21925b516a3cadd32996505e106f929a233d5e975fb5e37a3ad59f2c121c489e279d98a03a1ae895aa416aa033d85da57f626af53f34c1b65a331fe1bd6d773a307b14706e2e87126267a6d8960077858a7eab9fa09330767b30895dd51d8a1187ff1f42e4fbbce3c0b44be3f010bc589770d98c90231655233278094e5978121a7bbc4a06a374c2e68840fe57a566f8bb86a6c910ee18782cb4440993d901bc1dba2dedae6d0d62dd4f3968adcf5189671f346c4248746b067 0x40c87aff0a705db8006f129c987158ce030366c2e7a527c90a70d4c3a3a2378a74cf41218071afa0508b6b6d3061814d4155c3109f0a120d28eddb1860476944d291d29dc8e8f43f6891785297b7fb8f217f9cf1192d2a1f2f61897608cae9314a91e4419d55a6a527824a04b8e7d85fd011a46779531d94ba1c6e0d37db653b37f7e713b2a888ecbb11a5de45c150f43a6cf43557ac0e085cac96db48e6fde29240ddec7a6f492adfef811365e5e4743de365069e17224bf77b280ae38b741521d62b17fb176e9c954c0eb2fd49c8f171644cc267f9adc1b518c8fc424bf9997e24529f5a385dc1be52e12317d682ddcbf55ded0a13cf9de53f0d336b55e7f752c0399216ea9770b24444002 (by decide +kernel))))
          (@joinOK 198 198 199
            (singleOK 198 (check_ok 198 2311 74 0x21a6ee5a91e6da23deaa53cff3259c07600dc6bff13ddeb489ed3840a845e38e83115d893a54653a471b5a790b7fe992c7aa5d305510fdaa9f1836ea15a237b646b2b6bf95cbb704410760d73bb349942c022f446a4533ba8056899ca29d39031a9f475b433343ee90e3dbbf98ee2d9b733439ef02426601959b3ddb9306ba2bb3ea6f5bf26b16d294c05c752a7101f29f183e998ab82af0cdbaa765a5381bc59b5f78e0acabfab5dc6c71df2e7b13a2ecb17f9e308f5f5bf8ab8af58a5c3b0e71de491b8ebb3ed9bee7243a2b066cab03781da894e079ee1dcf3fc777f6869912868c22a1befd035f21cd70e684a132a92558dbeb16e861ef4059559e858200ff4dbaf1e49d2584fa7d64e04933762696b96bda96 0x3190f1451a003834f0e6b3ff957ecb3a07c3e4f3809837ce3d7876cf5dcad2cf356f72e38667e3c139cccd09386fc8acbd9dc2062df0528ea9390a784b88b3cfe94902b28e406671466033bf54eecbacb6b3eee5ff5c44dc15d406a01daa866af13f492273d9e84ba225de5490e0bf9fb22c5aa75fa5532a7684e75e4e1369a642e32d04e3ecbe19749ef0cc5a32b902cd1bbfe99075fd6aaa52a4b18b01f3d1081ec741760e494a8873d761a23844a62de33ccad7812369d1efc64eb7a0de4628ea4670c763aed6f987a76b5e744e76a4346e2375c892033671d7180c285305e169849612bf639b7058d1f9c1ed5bf1b760d6a19336bb24756840def6514ad2cb868d38afbc8ee8e954937a9ed78966aba8b63f2 (by decide +kernel)))
            (singleOK 199 (check_ok 199 17 45 0x3e2a962699db58780ac7b47e5fdd24f431b1df932d2fc2a54fa2fe0dd19659317f05d72d3935d21e60148d37bfcf958c13b8dbb8b9d994db5b475b0ec3c841365e8da6a63b5b29e8c68028a0168f3f7ecc83544b49cfc03d26e0b349cd0d6e48bc150d7033f9 0x1eb9e01148eaecf3c4a4507f79d70e608d841d387a5781335705b623c12b3c7207ed5284d377a3099b44a18084c0d480bc1dae5d75cd66bf3b6898323fbe90f3435d94ff49459325147cf2126c74cba884b1f6cdbe0a0154aa992f74b028acb6c21d2be0565 (by decide +kernel))))))
      (@joinOK 200 204 208
        (@joinOK 200 202 204
          (@joinOK 200 201 202
            (@joinOK 200 200 201
              (singleOK 200 (check_ok 200 887 68 0x7e398245b60ae89717ba2542dc265dc8879399fbada9cb0a56a66b3b08d2d16435ddfa7f937790970fc543ad940fe57aaa5e2354330bb32ae83b2c7f4429b65be0acf8d5865c0254e457ae3cb98217a4bfb272bf8b0d43cd620a83ec223a1191765ba18ea398ccb06afe149cb45ad0d35df189c35c2158a00fb56f598ebaa54da18a17fda4ea112b8388f50ddfa5d3cafe12396b868177002254a9569cb7e5abb4c6fbf6d9391772aa4639630d759353a263a9068008e049a1c64807e22ba756eb78e55a2796ecbd141055a512367344d8b973ff0bf18d20102d40f7ce5991de062ac333bb1b2230b2613b02bf45a2a5ecc40cee31 0x2181c9155336c9e45399346728241de5871ae03d2e3798c89def8fe3fe6cde1d3a1cf53b0892f1d9122fa72a926153c7d57fc4b2848bd58f166dd7b5a86bc0614e58b856fb8930be232081d46e1d69a127debdae126204e5f0d34088bbad2d4d58c8a901355903b884198f5a58c6457531b96397f1c06d78f6156d8ca787f54423c3694c79119f70d7786c672282d4fe3c79e68f103f6716c384072a5f45245e07598e8de3e41bc47ca96cc09cefaa5589958665010ced665f978d089d8d554b8d6510a9df23cacca62aa49d54fb3e32ac6270dacd7d95e79d3e98cd7adc36873daba4a31a8309de37841ce576c3d80f8635a71eb (by decide +kernel)))
              (singleOK 201 (check_ok 201 347 63 0x1b7c64548a2afc5853a38985cdd20b7765addec962358d6edd16402ae5665badfa1255e113dbd27364ccd0b6f098246da8869f53d69e3651583b535bfaf62154d7187916a486de4988cf5725c91c28d1da3873de6e8814164945ff341e92e5f58bdcc87c9e75e4082cb9defe7016d4d84df8bf5c818297c3c94bec90196f46f852246527d4944ba64ab1176f8ea1642f260378ead6f79627a71742c05cd617209ddb1d829a5f9becd18452d223bf05dea24c652d003ebe1eec0f6b349fac8f3dcc3045c7a3e352166e9a2e872e34877b59548de75 0xab854b83dce6424b01a621bd84d9a421a89c9ef3865776a0b5eaeb0f1a8a663497127017ff2516c74fa084724448e2afbc99ae66e84e2af24aa62868fed20fc4dff58fb66810766a2c108aec187bde87b65d218c8a7e41666097173ca737159105759eda6c538f01ed1959c61027bad0beec73820d851844fefbbea0af0995d954366547dd9d178f3c6e08ccb2a148454f092d15f6574e50214b4427cd453faf393aa6cc7fd88c43371556408305d112d2c687c4e476906ea46aac5459c0c2033c67cc06d44cff857092e9ca586d9a320a530cb2 (by decide +kernel))))
            (singleOK 202 (check_ok 202 577 66 0x29b6ab52af8799f3df04f8935d01bf79feb53f5e22c6b08f74668f9dde914ffaef547261677d69f15066dbccad778940e007ea44debc92fd10990e84c677c5ff1563bc37425b801d0ea06e73cc8158041990a5b96eb73209f0d75fe06044903efe70dd96a90fc45f5ab6d3308e7c8fc02dd3556991cbb32d04554784816cac9347f670d816f3fbad612f838de05175afcef6e34dcee30414074fb6db38b99ab88c4ae77a57478fa463f94f6516443c3f0c499a758123e67cf6eaa539c02f9e4561ae3f8e3da2f0cf53161c41c6c9f7d00366250783ce205bc4e38c4fecb9f1714e548ae09d01c221 0xf897b745debd0abd0732a2ff5a559448b196b138284f004d240d404912a6da2e8f419236dd2d689e6c9530b5147ec4b35076793f3b6c5853de7c529908077e99860fb322e0681299ed65ffa398a67b2551acd163508ff5c3bde896bafbe24ade371f3eb7044b8b80dc19b69b3936aa64f39fdefbf16b2b691c30cac15166a41739194694290e7c5142e024ba0f6522f132ee15849318facbbf4b5f6bf9c8f8da5bf9d03e1e633dcc23bc7fb3fe1a3df1caea52d70d6ee61e8e78ac366572d851e0385503ff49b17b97bdd9f20c1ce1ba4be1bedf119037635ab6c6efc33d18688c3e7827ed8708 (by decide +kernel))))
          (@joinOK 203 203 204
            (singleOK 203 (check_ok 203 4567 78 0x158c49653677f850c3cc7f1a8f2d6edfacfe47725867834e8ab89b6aecdc6235d658894ef35a1314e9e57b51375fc5e049dddfa507d33078b1caa4945fd34fda84132ee2a0075e6859ae8a8e7a91e15213da8918e7060bd92e6b1f142eb7ff5fab8d958bf001b4f8a8138cabe2b59a99c8108911fe2822b34e16f77c392be7a6516c9ccaa34c9360782819768c3672873c90ae5aaa83a5aa30432ac99b0d9e14d7522760fc856b8f5fde3207de93f501bcd5339847a26a522333756f2ac490ca91f9d5194bb41714fc92edc7031a8faab0619fefefaea189056ae49d7e2432105504979a4b309a0115ef98a93fd83366b806591b7d2e906fd56903e57a3ae19395900d5c9042f12a744e9f2b61ef8e4edad906a2dc346783e2a637ee72f07d0828cb81fea71d06df4cd320a2d6571b736ea3087a78 0xca5ef551c07ed98a1df090e52c6568a01ebaf4c1e3398071e5a64b7faf0b7402bce522ac0e94b4daca737f0ed868f3952471b0d31d6d64aa2c08fff4e0fb328a4f2b30181d4dbfd3969d013434f62ab6f4c4c2892bc66b3fbf12ab625edf7b17baec85e4a0c9731819a3f2c5630f8401adb3d837082fb5bb92cc6139170b72bc4a0de7adeb5351feac9b8ba2aa0cf02d5213d489a27ff0285c3c33d73a9db56d87c2aa301569a7994bf82297ac1ecbd1cf2422acaf04b52c6bb12693d400f94b40177de8eb4e956db01ceec6b00edd437559baa1dececf23374f89d32780251ee3205be594778fe1a87369e669c0204ef70043d92796ccec591eb629c52f8758b73047766d2b43003cc01f328ccbc43925dd91f6439b8a544da9923bb2a2cb7462eb9dd4be7ec0194a56499dbeff58bed88e29cf2 (by decide +kernel)))
            (singleOK 204 (check_ok 204 1361 71 0x15bf60b11ddcd19edfe5c155545ee3f38957ff2e991f13eb5ee48368c7a09a4e20eaf5e10253e45456faaf8e73eab41d0994a643bf9b3aa406e378c39d9680a1d91a965e3ee93494d0afb867d30dc4d4cd69aa627274dc2b29c076242dd5ade65bef1398d111d610a970cdb15a44aac3c3f02faf6a44736d9df5b623d11600148a1867396a4c85bcb65debe1dfbaa387c1bfaae563e1726a14de343f21512321c4f7fede2312635cfc60cf7df80b2e88abafed4c6ebdfff1d5ad20287c10d61cba8a0f564bad2cdea8165bd133c34a4d98f9fdd9d20e945ba8ca7f67feb675db8f04019bab1a5df8e573f945b3235552f40546a8811079713a4b0eadc96fefc86fe638832720c82d99df 0x2c9f8270a3001b32e84c216c9bcf7074403e6207877900abbc79770bd3f32f05f119f4989dea036526b11faf3ca2c5ccce872d4dac6456bb5d7123d615a176e108365d1f6abfd66a8000c6b94a63ea4750fb1a07c664fdc3d45e4080ef0548afb117af8d92da4dbce3da46ea0d398e73ba0a2239348fd9bdd4c4f02e000f9b4514afa16d228c5ce192998c13e9030d954620f5a822b782cfef331431a0c09eeda95dc059aaf20512caeafef0fc3e5c7a301b22aa9f008ae7a06f6a1a4929ba74b310ab03e4233f55951518ed22be792164a171ce9b49e03b1b1df0dc6327d784464f6297dd2da759f8af9edd226d14bc7ff6b624e35c068ac1febf6d809967db70522e5caed18c93f5c (by decide +kernel)))))
        (@joinOK 205 206 208
          (@joinOK 205 205 206
            (singleOK 205 (check_ok 205 1259 70 0xa8fa47e7717ee8894d2cd8cd850ea04023ab20d22ecb3410018c4424ac0cf57719233a8a83523e66ceabd92e27512d68522ce7c74161d1b6039eb3a31bd4c45d2be3f50a8eea62a8c8ce4f130c2081fd98984b6495f2027d95cd665636cb8f292705bd643e1afb3ca8b090e1598886b8040b791771ef2a576b31cfd9fc4bc9ba18a667ce9668eb29209277c7ebd993a5f60d0af3ac8058b0be7026549e13a16721071d9b87cc11c77b4f589f9279dd29df419d111d9d15704c754702202c1a0f4586349db221d3d2b6db1ca344e1cb6862c679ac3fca2fc813afba0bd8955f6af89524e6da2f1e3fa278708e98ec048179b55cfebdaa327f989ca32bdeac07eed61859ff15c1ada8 0x670997b56c01d862a9e8a985cc15c1bbccc59011166e426d2fd744d4fc609b58c9dcec2f3ebb8a1e4c1eacea61cbb733d2a8b4d14fd74d43ade4f1ff2ba4fb93d5ab1b2a04cd2590d69c2e41a72dc03114fd017e67a0765c9fb97d4808a73aec217e426e019aa2898cfcb528d32bb06179b181128b8a3b31e202cf81e69866143401b340b9d6becbee1d8362bc68c04527cbcf69a1aa6f5eb0ab505dd9cf5809efb682d225fc29b739c11525bea0293d477431e5aa31b86f06903472ab23921d5440270f97fb20e019ae8a85fb4251cfc1043309550a491e8c748fd9fe893a0c1313dc84bf812a0ed04d1deb9b4eae90ad12c6dceb948152a3712b8d5b214cbf4ba8719ce22548d4 (by decide +kernel)))
            (singleOK 206 (check_ok 206 1051 69 0x16d2275e7739049151ad336d3d1c769ae90d42e95de9fb4710a7e78e0c6c6d70034d9f18768a039ca01343bf268d43c9267e55090948da63ec7833a94f6803b27a350f2a1f2d67b16523b950930626d871c82171537b852d226fd838c71cb17b194b5ca0253a0b9658c31f65c60a459bd8ac64d149939e981a436b9a3ce8a4e44db82bc7d1cb04d766561ff0f88fe24b09d08726c5fbfbb37b8eb656a8da7a1687ee40d0217b364b9c92d415402cf985db444816a773cb2415531d422ee104550eed1678aad1d9960b43bbf65b67d5d79fa9d2188795838054a63c17b00955643b890fd0d612856fb3312eb58185fd7ecbaf2a64ef4df294b573f7eb5ee2e5143c5565 0xc4da13270d616c2bd302599229e394aa2fad6e61ef8ddc1f6d173149efde7348d0a5275cbaf33a5186c214589616aeeee820b5b3ec32e05293b8448168911285de31e071fc2a12c0849c088b4b350bcb97ec7caa875e37d4d8f8d7bd43a0872c9d1d028374382837c064c82c38c7f71192dce2785f12cf09c847292d6f999f33fdbecf5df051bd6a1c83bfd42bcdad2967eb44d8c5ce34c30c47c747f3b829e6781063170d4a963bbbcf3529132f280cd09d7b4f511dba841f5ef82571075121a707fb23b4ab48967c604ad9e134988b676a02a6b597dc2c1f4a6ecc0f9f72aa24b93b87b823c41214908856bd095407520887b60365217b915c9e9d339b9369327ad (by decide +kernel))))
          (@joinOK 207 207 208
            (singleOK 207 (check_ok 207 1103 70 0x1b2337ecbfb8e3b4ee100dcb762a0dddf36887052b1cbee9df397f5b71c807b21badb9c77d4a6e3f7b16d381c4711ff2ad5ef1edb588f8002bc81bb715f6b9a8fcfd594bd918206dc51a77342f090f226515e8e048bc3cd217bfb16bec26aec77f552bb7511623c68c57cf459e1bd25210283e20cdb58b02e08ffc357b50cf3c45fd1734ceefc9173536bc050b234688ae57e0ccb74be747cdf19245427f21914b41ebfd8fe94674ff571f47423c9620036cb69287f8c5d5d3b3593dd0cd018f77022b0bc353c793dc235027fd3694a8484e934958278b30a972d460f505527af85dd778131139f46bd6907d44220861905905ade3c94eb80af82e4427e86b6d513db0b92cd5 0x1e2c1465fce77a1cfaf94edaea73ae0020c3d057353474e8ecf9ec5f5b7409280b9104d829b545c9a1b75b977032c20dec2e0632cb1f6b1e639c9dde77ec08a563c0ea4393c3e1221a6f828303d975e84efc8bba9f2d385d9a6e3e18228c5e46b5e06991e271c5760f4157240599c641d4829ca457850ddcc4a572d7a226ebb1fcf2b523fe074aea8798b6b74849174ac190e120759345859dfac67697587279e3ae2f4489b8e8fb99971decb793035be4cdd90ade6103e8ac7e5cf15651974751482e70955f5c23ba45c39041df02a6c4aa843c4738347d7807318acb9b9da1c54928ecc3a3a981d2e0f038e7880b6dc03f79bc3f4f570444b362ee8979f950e77ef3b8344 (by decide +kernel)))
            (singleOK 208 (check_ok 208 2857 75 0x14c5cb30fa8d584e2899daff81267a5b1e5f1c69aa46141116bd1889027f2fd6e44918d39ffd34e8a0c2ecf46553dba9da027bbe6abe6b509f1c9ac81ed395587b106d9027e66179d10d6f8863e25c0d530b83f10f53cc4f068dbb12559cd2a65bb62e28882396a10b97f9afeb83c1f273b30c900cc538f57ae95b269e1b99cd2b837b943d9d6aa800d9a88427b4976977ff9996179d129d102a3344dbaee3e9713fe51850f377fc8cf6dab3f698717de482926c0aa36ddebfafef2026c96fca760964c2d2f3730af0600c12a12ff5fc201d11060e8a357d11f46feaa5096f7d7c94d73cf5828b326a989f3f72b3613a8dc8bf38e8e63c773cbf032102ca3319805ceeea70233fd3a3a2b0fe0441b743ad1866e20452dde6548e0afd082adc4e7cd5e0add80750a3c1632f 0x5bed61ed473f3b5a8be30fa97ae714eb1499e5004f48e429593ca25ee2ba538f3be118cd3c82ded0252a5afab9c028c502a581418ea1f5fac812287ba9158af966bf8fc245fc522ba2ca8be30ae2ab3dff43fd43a777b59156a6801e9e22d69e46e71a1b0a95322cebe980cb2b9edd9527d40782f1d0c1a31a4730b8f2a99d5bd12e472a30e5ab7f33b9ff96b56bd1762744eacc9f448611df2803121f9baf2d8b4a027cc561160fbdb0e062e3cbf04aa644697176660812c19fe332ed0c4ab0c6cd7ca4951fb13d1e3342f78f3da72cb0db49e4a1b5ff897f512ba0fd4587f94f996366b493882c68b221316eac29a3e0ae3916b630675e0085ad822d62f52f51fcbcd5fafef0e572c7e4d94295f6a8d807b1c494ca8c75654f1616e5c6d6f57e4d702a11aef81740528 (by decide +kernel)))))))
    (@joinOK 209 217 226
      (@joinOK 209 213 217
        (@joinOK 209 211 213
          (@joinOK 209 210 211
            (@joinOK 209 209 210
              (singleOK 209 (check_ok 209 2 33 0x3fc355550c9148881e82141502020200241144150411400030115 0x11c49f0bff29e23678207c0b1972b372027468210f04019dcfb48 (by decide +kernel)))
              (singleOK 210 (check_ok 210 2 33 0x6ddcf3cfbfc37f86ba8d751aafb51aaa6d0859a90c9166a46a192 0xc1637709e76bd7d368033e06ba741e0e89e263d2bb9d93f0ec6d (by decide +kernel))))
            (singleOK 211 (check_ok 211 1039 69 0x7ed8e31f00b701e17b1d32b20739163c2f1ca849817c80241076aef2e14c4793709f3352e053ee27f33aba05ea8c1f46b736ad43eba0aca80b12a41d0c5ddfc0776b1ee8c6c34855d769e515f2c204f6c38bf480ae1ee5451458002e4cc8ce2db05b1c2a0acf1bf0cf12437280d53e78baa03d1fa8c4975316d00b5560c46eb304ee637f2cc44742ef02eaa9582c35aef67d0b86681a32f9e7b538adb5a27899a87fa87dd8fe67310f62fcc3d15346dabbd8fb5c59402b904fca5fdbef1a96a4dd342d43c26606a43bcf098edfa9c2b4f5b71b613468cdb98c117d80e7df758fef37078077f02bf0b446d3e70a562e5017a7d11b1e91a4db6f9a800e7f5684fa24da2931e2cb20b8e 0x2bff93312efafa5827fc544cf6edc4868b401fe372fa7548bb972c3c285b60106986c815432ebdf303f881cf519d91c982a5eca8bf23b1782a833e94e92f7d8ba819a9ef4359ccc8babb1521777e25a511c00f3ca57a9f7a8ce06bbb75de5215cdf274ddd68f46ba6cb2b7a0ea96e1521e4dab5cd7712c1063c126970f67c22fa4caced942d99db541d64eb35104ab09064e16843ada561fc59c62a922a6d62f361abf211a86833c5c51671ffe935cb8238abfa492747d059e6636d92327bb3253e72fed58e0cbc2806ac6fa0850d08adebaf4d8c2d887e08001229cfc1c0153e46e15afa9fe808d421b968463adce10a85cc1490bf7b0c94e2d406a3bf3d335f70f473f23451a79b (by decide +kernel))))
          (@joinOK 212 212 213
            (singleOK 212 (check_ok 212 1367 71 0x1e80105f15b1c2cf3872098bdc3e2ba176d2bc32da74d02b541f5aeac9ff2c78f84bc1a3c964a669f1fa37d10492f5274d6e33eedb354ae89723d3baad1aa62ed5208b3ea0cdb78e29066d9da5d7dfd14fcdf0bd14c4b178703756d4194ea04f1012c70538d7cebe1b1d59c384fb4b28aef389953e739753e0f4e80b1f6489e736ecbd148e09fe2eaeebea49bd7d2ece08fe2eefb4cda5052a0ed56ab72cc3bb0ea98c97ba7a1fd2832545e226a1af35b0896661895e06138c1eb16b441fedb24b280e4c594f3797e03a9c59360c1818a60c9a83d41438e890276e3b96b4cc2e70c203234f50198d1d91df5ebeea557c73e6eab6efa4e97e80b6f4e8ec243631b16236709cae9d787c967f3609306a6ca6492cdb5 0x633a873130e901d87ca9d8dacb3dc09e58108584f4b7f1016da5c211015e41f312fff430fe637fe0ef3caf0fad610452c6586c8ca08e583bfa7630cf319251ed2f42b76f9330b48f9bd7d02c961f598fb1339545f51712cb0fe7ec0e359210606d6d5403cbaa54ccae1f81eb121ac9f017152dfbc0da4ffe35bf284dc88395a19d0250a101b9fbcef7e9411cdf6bb274908863631881ed55c67f208008bdda178753b6f13c29dea8d37abd93fc79fcdcf057634358316704c848a2e421fbe433be3e7b8640bc5f940b012a5dd03a7cc29084017a7ece3dc908b55b1ae4b0b20a6c912c16cdb94ded76f72d5a39a13948a8c2148094340f2c161970d2bb6a4686bf23b468e1887101d75ff62343110c38b88013d3 (by decide +kernel)))
            (singleOK 213 (check_ok 213 71 54 0x3b8deddb783e3635d6a20ce191d3b8f5cf30ef18be34cdb9baffaa72e5f25e598d7b7b4a7d66f2fd0d6d11ddcc214ae723e8b2412774b7b4e4770fb79077db770e32ce42db145527a4cc3420b4cb4f7c21e1c3084cb7ea30bcd5688a3449f1f9fe2861efe67be97b4936c5f77cb85cb97900689fe731048cb7d713c0d896acde7f566813f80d2a66776126ae3001074bef72967b94f4b978c15becc0e1382262a68d5475 0x27dcf1c046e40b927c30ac58a2fe19b139a75f60f4190c36b55e7a29c58bf85d1e7fb2422c801a82ea01bc44ced4a4261650466f139a5c36da86e4b0874babdcbaaa6c88ded16405a1ac5f515cf684e6146c32bd25648ac2061ee8f3d59e33a650cc2f548310a03b1caa5f878205394b72092593fd2f97133ef86c706ce8f9f41b61e5c16912bc523b0e20e272defe1e33fd208863e9a38b0d404ed7c14f2ec2702657c5 (by decide +kernel)))))
        (@joinOK 214 215 217
          (@joinOK 214 214 215
            (singleOK 214 (check_ok 214 1741 72 0x19f01c2f02a86eb68c36db72c03e359efb00f10599633c71aa7dce96462d044b9e540bb3642717eb72d09b79ee4a6d015c80b5c6b8895051c3b6611be60caae1fe2b3556479065425803e6c364f6e5cf338fa27914878038454cd099b0957ef53b6500b9dfc629f7bb1606378f75eac065b73873546a26600461768f3598dfee9cc52a194e885f642a0b74c01c05c16764c6b91a9029018d3b757f299cc6637636698bea47ab3aba257efcb787edfd46ab863aca3bb03cdde9eed88ec8487878847a47b56b6fe67c18ca804353927588c59eca71940f351e6f957074fdd808cf9de0c57cdc922754f4c7b5ce1fd6d36ee92468265c07de631ce70de021758feb16441e6a961e7f74b874c2d067c3e6cf2d509ba1ee46a479b59ecd5132fd566e7 0x7db25705cf622218d55f49d1298d99f484762edeea46f5c7969e34c77ba883fc7a6d004ecd7b28dc923ac12ccc1af5e9b17f1c3447cdbcdb9856a20de79380628e66dc287ef18582d812582cebe689908cab1e248fb8827a3d7a2c8ea0b1ce04ae9c00c0e950237c3d09c3aa4034e3dd62dcd3856eaa8012dbd516ecf326df2a9581516cc0fe334fda129fd96af0097aebc6b7c8c08872c9d1778cd7687ef533e7d48e166ca3a9a092a3aeeaca6d0da5f573ca0ddaf2561ea1d34a4acc8aafe685a836a800b04814d5aff24fc5e82d7308cd88d2d847f16bc2dde340337da44946fd957e506cb5601165145046574b8378c0d4bc426450441e26f59ebc1941013c902f9743971868e3aba0ea89a2cb89e162e1fcea0842d0a3ebbd0a3424feb4 (by decide +kernel)))
            (singleOK 215 (check_ok 215 3583 77 0x890930550d8a124c8b738b22e2e6aabbb2265d0f4a1144eb678ef59b395cbfffe5439b7754e6c2e9ed4a4c0858019b6c4d236e34a1acdc2baad88db4d9b613f893e3e8130ea05b18a8ed6eadcf6697d851601880d350285f1812d9c4eb8c22acf884433603012ceff78245c7935441409526724467f1cbb7caa6ad89b02a73b34d371f660164c413a481b4b1608ad13ad6e938c27acb2b667ea5420174ee942a7018743509c1f4d82f01f28d4df13a683c64cf6cda853b61dd1dc682d206cace0fce8a74a3c988d9c0369d242e56129a9a6998884920c1b9b08929badcef394abd6e2276dc133b79ef251a04c20fd4bf414ae22915141722a32bcce368fdd3343d0c45bd00c0012e7929e71d3ce56ec2b85c108e1a965123dd76d7c81cd34cfebe27daa148b899923da525147c390c514005e73bedf308fabed26c73fc0 0x45a7d2c55723d77957e721a2244538ac6d24e45f419b5c5d8ca173d33fc4c2cdb90bfa8bd1d8a8a09ce814b4dafcfaf5dc1abac0ba41b76a3d86b0be0fc80af998719ad1272f217eb461b9e8ca89a0fbb20d6e7c4ed51ddda3d4a263da5eabc131d384172f4572f30ea2909239e64d5bc7bebcd2f27f4020c4c3e98e4ab541e105397d332a65d68de546139ed4ab205c4aea9e655304aa90b52a02d4df1546b799df643e03833938bc06b032ae9bad9c44b62e80e7f90119ec58a8ae2a02efd53f21f6e3aa6f4a594e65cd0d1bf91897bcd6d5d65c5e4c38d750a5ffe14aa47ede89ee02f79e3f998697cdfeca63d0c9d640d6aad0508c9417da45f748ebc5c39cd3c8e04d6a108913ae94e1c25142d7c7a4bc83d02c2dcc05802a8c60be2cbd18fb2fd5c0aecff381070c735f81382f7bd6278bc8b2b1f2ff76e7dfcb2 (by decide +kernel))))
          (@joinOK 216 216 217
            (singleOK 216 (check_ok 216 463 65 0x22c9da74f098c610e274d9f79e49886ba22a26b23d80ff0de022e63adcc7e5b931fd863a50108053767248ed1e9705f9f57be02a5ccf9c1f44f68cb368fd74415d7f43580cd62ba6ba1bff3f5d07181524cd154157931296ccdd76801ba1d49698f083bb44fcb36758827291af7c64d9b9a3b8969e8cf0a63d023ae4525726813a3a23938dca786c2c85f01687a90959d5322e5676a5d4f4a4f3476cd177051a6417733e705fefa64d7de00d5e59b0ebff96678c44849baee380ab592863ad06b31071d9de6b09a676cc66f884c98c6e30f7a865589675a1f74c3a588c18075a8b253433149dd5de4a04a7f859a00d0 0xdb0c6819d28c8c76c2518c42530b0757528d69bec452c93f28b77eeee8f44f45693c77c033839b9bb020bce061cba336c5577365781f1c09b42713167254c3a51b4fc3752ed3fdd65898789f5f10f6a582405e78fd805eb1b30696544ecc3eae5ad6edd836a2935862e9053533151bce995fed40d2d81fa2c7b4f7329ffcce75c405ecbbb4e3d5aff9a06efd1a30f165b77e15018d44408d8f9c9d64d1e1036e0b54f8537b0ec6521641aacba6e45f0be717125a35d363df322a19fcd10157f555d9faf510b461f107a44858c5a6b277639041656f031da3f4bafaadaf62014dd7516ffa9c4f725e5b5cefec9e04bb (by decide +kernel)))
            (singleOK 217 (check_ok 217 1451 71 0xeb7156f4501d6929b73c3929358b4950f00fe0f3ef41cf7dec9b7193b656c297b54356fc440a7605c8df2f76fab5615db1c81f240f12e332cc730b4d80fe788ef43d0ed26ef9b87bca6505bd653035f948a40a1a0638e4f16a16a66ab848fcb332409d57378c7f9ff3d4ea32152c43974ce9f88682dadd9c4dcf8a525db46e1a1a7bb837dc10690a3ad93cb235682472f9c4964cf38f915ff2bc3c857a1d6ad69f0c224ce213c62b84980aa341bcde2eb40883b0ad5728a992329f631edd9435f5189b2bf844a0fcf6245b9b36146bb1afa673ceb8b51683a809380220fce11bed4eae2968d268e93b47e80200df08c3859c6df470e550106f6c71fb239206548949c31471df48e2066dd719125c18ffcbde121d54e0e4608bd5c9f368 0x3b90355ad14cbceecc8ef4eab18888062ba3c2a8d1b0fe5e9b0a63f4af6c32acd705f3601fd81c26a82037609b60b709d2484a0e7213859eac2f72690e3d3434435f36f2434e5753b3cd0ed1a73aa0e7c1c23cd713b5f59923f0bb7d6faa3e940a4d67de4f0152e334d009c7c8055fe6534c7d573508f39d3e81d9385df3a6f3ac58846b5a0512f6b04902f86a3bb695e7f4bc0fbc5fae1250ef7bc302df276ecf5534f15bf6bfcb57e200205388bd2402b6cb889eff172c5e303712399b8bf03b54dcb06d2c1f88e2308c02007c2cb2407f13d91b0ee16e0f474b6e6857fcf2aa567a257fe6489a8064b68e868cfbe63090c5b569c773e87f014d657d99978d7aefd5ffd41c8e53eee6355c9be2688b235a50f83138d27f9961df2a08 (by decide +kernel))))))
      (@joinOK 218 222 226
        (@joinOK 218 220 222
          (@joinOK 218 219 220
            (@joinOK 218 218 219
              (singleOK 218 (check_ok 218 1667 72 0x4083b1f3556d086ea42f310edc66f97969d82016cbf9e620fd02d0313b03fcd4a8a1f5a9cd996755843823b2b68c484b3dcf1acac1bfa769162fb179ee0f1c77dff3f8c1ec6a1be22be07774c9a2571c1fdc04b1a190ca12aa3be59aa155863b3f8eae6295e5fd40741bfac11eb4e82243431e4171d519c52073b540e37bdf38cde52ad1d29943a32dc126123e18c44192cb6986613a3680fbed9b244be019515f541acd1268fc3eef533048d4d09217ea264b528a7c3001b5c720da09c3d19569d51351e8a9361ed8426a7ef9350548ff59886504718c14cb07053256cf4521b6565eaf3afae18fc4658c7c444dcd81e139220e6b2cf97beec5bc1e56bb1c6ac47e570337403184d61ed0541c8fcfcff4fc16a8a3409930caf27d571d887f31c6a43834 0x36ba36128ec556f59f628ee94e2d9867070d1f4d6aed1915408b93410ef26dce5e003f926b057481ce3234628b903cd84d67baa67e3f86eb8c9980ad5ae6371cda4996f4b35057ffebb851d5e4f606a135d46926714a2721ba9d1021282b8c6f77f8757554952578a6e8a5ced16101ef00152be1d4aa991c6ed7acaccb3d0a836fedd8eb65c12454b940d943b948ff8ac6c6dbce5f1fb90b0d769c72f1e752c6c4c92d0b619f72fe1514d4473ef7fa0d292534915f4c49a926b90ec4eeb6b623076592140baf38bb6ddfa19a8879ebd256e40f6b38b1f6f0a290fd92a58db4977a0b682270cc6d6ae2ae0c0121dd14ea91f1c49484c05fe0d54675e9fe9df7a9b6d0a64c53007431ec326dbd10675818791cd6261a8b3a983b4261c6ba92646ab5e13c1 (by decide +kernel)))
              (singleOK 219 (check_ok 219 3359 76 0x49552baf68dabf9463a49a56e18115a8e7a87f1ce840e77b4b02e954b0ec4b6e1a1fdded473a9c0af366ef89229c41fb98faf9c13bef48e350a0da37baddba267c369688daaa4171b7ec2c12b3e34f50df8cf797c297daa40b13fb145baf5407a73aeb502d8ca010a35cc4b1c253ae5783d693a03a4590d8d85b7dc50d152cff704690e135871420a7a8bf5e420e48815a72758c87e7f1a59592ca56faa8b023af85e9bbb0913170ed37018f395682db3bf513c09875495b33d519d72ce71b2ccc424da8939a0be884e9799a0eea6d32f4c63a727f2c21d592dbb4b064701c2448de402146564b02e55f88ddaa9e74b95c0c6a5d978893dafe8e188cedc844493cea17fc38e86c71dbd1712d196e30dae815c352c7f55f9f4edaa08eea7244504c984bcc23ef2b34d2882c7373f6c37e7168b210d1cfd4da0a2eb68b4760d679b3 0xcc3180da7d8c1966124ab7a3ef9b42f0911410a81135a55b72e8b9a279edec3157de501d546848fbbcd32d49379f09058352831a8c157e9b961547b9babd3735c8caf02b301ab85fabc673bd1cf4125193e84fead958907933eb0664da46244ec9657b11ff9cf49d4649dc89663c7f3f027ec306bb46258691a87d5947053befec77efc5fc62e06eb66b6b09cfacf3795383f637f0c0e926fcf00cfc0a18b42c47e7df8a3931783ac6155b1e0a5e65918c990e9d6946dd6bdc22bce77bf193e3242d846cac59465cb4cd8176387e2caeeaa8c191eb61c358a031bf13f23bafbfc298573ea43bd1b103f269b574504f2b3e48d4c1b15929c50f4a47cd8587427074350dc215f620a95df5ddbbd95832cf4a7b0cb7c2de3507c8e61672f7c2cb53957ecefde2f237e0c17026a4e357e9280ae62855260b2d7a966b2fd1c6845a589 (by decide +kernel))))
            (singleOK 220 (check_ok 220 431 64 0x40aaf94d9f028a34167f55840142c7ca12c50ae0899ee3086f7757cafb888f8aad51572d53205ccc45ca4831443198088d6fb8b5fb1d0de87851c382714cc3d60ef096776e1719724e49a1e2ab012effb32186005951386b820e0db0f9e1dcd3c0cb2f0ce39196af3d27d481c0c99d53dd221318a908bd9bfa01c6fb4dfc5e4642e9869b526360e272faaedd33ada9e15904e0643a97d7b28a9235904e6ac3721ae39808d6d2444017d60b7f71b11701fe0142a089132481dfb9a442363dbbed68e5b4f4023e99139482ce4ea37aeefea8f3a9bdf1a4d5e14cad29a50aa6f77a26b89a88fd4c1b28fa57a25e55b7044bc4 0x1c04209212a6fdd0f0e5c4e156b4fdef6ab588d2e19d2c1c3c6328526c7f196fe25d4457c46a7df4e1db439ca75121b8e967f90a69982e05136923365d52eb650c4661307a5d4a3ff8190f9aa5d01d1a195bc53bf408aa51bf5328d12dfdb48da13dd1b9e62aa00548ff6112432523cbfc5cac5a9924c381158b96a124814a1fb810d3b34e32d7e9d66580d24976fb644ad894bafb96a104c3b306e3a2cf5a5b1819bbd27f2d41e22ee79d97825748738eddf82a57d9bdeb0d54821fd3cd39273e1df351e8c3fac7c7716dba76a5ea7027c4dae4737411627b4607acab8ee80c295a9089be7c80c956e21cd1010f918b0a (by decide +kernel))))
          (@joinOK 221 221 222
            (singleOK 221 (check_ok 221 2 33 0x36db5b58a28a28a2fd2fa58b38b38b385386b532e6a442e7245f7b25 0x1e6bc4441f5a9da87776b339ecb79dbe5f7993cd0d896e6989ed069f (by decide +kernel)))
            (singleOK 222 (check_ok 222 11 43 0x1c95a443d512ef41157aa22823fb9184ded8b4cd4f3df20918a63d34cb54991040e28459fec0abb1739b3788b1706e7fb9bcae4891fcbeea9a84c104332c98319bc6dee7706463342f6cb57f1ee2f4673488b1e19e4453fa57731090429527612 0x6f852443fd68138c60a5509f94fae1f5ae407ba122fe30a74f08c00bfc9ef60e45e2603c0dc85a3efbc740614e756e069ae85f6fc120920ee14a0a0d4bac1103978ece994c5b3688f1ad9d1a1e6551d866e84ffd2c387658aac26873bd78db58 (by decide +kernel)))))
        (@joinOK 223 224 226
          (@joinOK 223 223 224
            (singleOK 223 (check_ok 223 631 67 0x6abf52fab7369bfebbe7db3a16f64d80bde325ca157beda80dc49ad8ac85a8e23efeb53b4438b1954e641cd714a6ad992d4828f84c2116d367197c307fc8b9e9a7f21a6299b6b8347667ec6945996933a4ab3dcff99416f2d4be7e61717a65d18bc7bcece4cc90d10a27050d618f6d0d00fc9db10b3173643191924c02f30f944f76486b399df33d587bd61e599495adf6482c5db21ba33cebc38ca5193210eb08c1a8a37c0419549f9ebee0cbf28ab4ccb4042ff75ac829aa312c90823df5909975845d5e7af1bda7f5d23351a0a1e740094c49919a69294225d7ebc6df2f1e639e06b6314077329907f56da4e3bca3093b83c8eb3fa1da09940d43d7231787c91732d 0x35caf7e478aafc686813139c60fcb3aff68549e8319c0e5ab32c03981e2a5d218c125e6ee58914168d18fcb5c7639499fd14bfa9fae24f9927d35bb295b9e65a48092967996a4dcf5320e106fb009245f019208084f19792cfe6233924c82648efb18391bd0006addc610dd98c180a675aefdf74b7881938c1b74f0db858b5d636b03e54fa812f04ddfc5136e26d9adceed58cf71a121738001f171636d4570cf08efe676fd50764a2465c23be597517c9424141394e967506758857e5881595ecf4cf90bb37fcdad5ab8a52502320a18d9ffd7c152bfa1b0690a395e44314af15bc6f64af94fe2c0482f344a070eb207a8bb4abdc66dc7a064740fa0802766d1da309d (by decide +kernel)))
            (singleOK 224 (check_ok 224 1423 71 0x686cf929c4d1ca30ebce92bda1b0ff696a0b37d6929d90dbbf6a9f9e6c8fe5b9cffbed71db30b7359345578b86c02d96e233a4d6749f152fc9546ace69d903cb7a37d87f988dd95de6b051b6b53a64a133284db3047b69ad6dcedd0e0a773896db285901d84bb9be2a1ba54677355a2dc6cb292a4a0ad82482342d295e1b670f708d817c5e49182fc4920f4a338d64be098b445655887329532d5f94db6f33d7d98dbd068d650005567ebc109b6fd2af59e2c0d9ed059393f728ad4069abde695caf7a6fd4f857f3b61eaa00bcbab131ff6a6f40f0cd24cad15832d1415babedd4944bce0c4157d753764d38ca0652ba720a1da2b20889cf5e2d61ad0e537bedc7ec5b3cea3fac12ea0523070ad318567c4681ddb893f59205612b82437ad6126d28fc6e730 0x411cec593ebdfaabe6561e560bd3d1ab3b418838d14a5638636843f76b8c3e5b30ec6c35620b6ba8b5c92a5abdfe52e0babe5fdbf4c1f0e0786ae72b4c02cbfe3020045f400e9ceb87ad05f469f65235f5e4245f59a896c7c8f5e1642bf3b787f9d4454c05448d1bce79ffc12379eb2d1c1f22a1c9add8a7b77aa74149ff26b2fdac03b928ac44e9ed579b06817e0da93dcdaf1fecfb8db2b29ba75bcbdbbff2b33ccb2d31afe3a45590c515ac6de357306ac3edca825f7f2c5329f2cbacd05ab481a18620bc006e72a357059d397a210ef47387575093714a603e6db816ffe5982fdb77fe7de6e2d8005c00dad84f154e16357aa195cd3573e312dc593bc16fe8df44fac7ec688a3ead84544ce73ebb2d0b7ef887f65e453b03cc3bc6444f399445080e1f1 (by decide +kernel))))
          (@joinOK 225 225 226
            (singleOK 225 (check_ok 225 157 59 0x29867550d07b378ebaffc230ea05a1f1c278d24db49a43c288c2e4d3d6c28027a9c81f43a29bda3afb52ed347d1227bdb9ef6aa5d412ed7733a103b170dd186009170ebdb5a4ba90b55fd74f0165821cd463d45e1f6fc579c37549c122d915ee1d444b1289111a0bfd76f9a230210aafcc3cb01a50134ba0b27f9ce0835b06c7fb744d0e3adb3f7269006763e1d7ccbf38c1bf273e8369c4ae5876a3a1b3c0456db352815f9ce41ed1515238cc22d0fca2a8fb299c7bc00a9b2277fd0bc5a7b532ccc2d43b950cd5267f8629a57 0x1d660352437e5c20416ea304fd28801614ad5fc773cc5386cb005b9477edc6b7f1bc8acdc5fb550d1b2c8b634506e3d3aac3a9f3039cacb5fe68bc91ba7afcdbbe171f20a739d88d707f0cb7c8be42b8fba976b5fc34ff1ead7890e008b076c2348fc4a3f3d8f55db54827e373f97c288f802590e8e6381d31cd634f764ffd994da781b63e2c2f09f9636121e3ba34faef94cd44adf35ab8a0f779ab6d06814e9669028faff2d56854fa227e4beb08b14b9ba61e06260bcf1d95e26c48293ad3605b5f0f28b84f1b1d067d2d2a1 (by decide +kernel)))
            (singleOK 226 (check_ok 226 613 67 0x1e10226e06c544a6316c15da2e289ec1b1461c2e0b56e376e12bf5674bdf9a6eedf98b4e95f924a46c149b2a7f11398c49b8993c2bb0b56cb2ebaf767abd9b545210e74f932c22e8dad5bea374985f0d0d6e1792cb7abcde3321c9629ebb4f854f3923b6c00651033b5469c9c9815ed5e3140da11d20f330d18729a9787d40d6643aeb7f7d798d410f0794a75e7fc93ad9e43078cbd10d964f96326985664d0648dd61740b5f26d02a95f6a185bfb880c417eb18461b9079a19073ba2a831eecda9cf7d0f9ba17d26a39cff9dab6590689a0c4ba4abd3b37e01bf62eb1763e4355b5d5da4dd0eef97a702077d9a22f7c0f8af5301dcb3f1a6c14084beb8ee59b603bd3f78992 0x198ae454c2eaa60b4221009ec3b5ed76da3969a9f06f4397452a98235e1b1a8df31aaee42967bb23fca8a1be0e904dde53688091c805fe04238eec05266c4d3f3a319b939d2af15ab5bfde6e178d1b768c381ebc00f7bb41e73801ad3550b4cece75916f766b7cb133eb7e01fdb45b733d105da5e559ae89584c52dbddbd960075357b52252aa7e7358923679c43951b78a5439f576b964b0f68616f4116d9935e612b44b6c5fe51dcd58337a1a2e0d034873c875f0d7357a95e942e723cbe2b8c8b5bb40d84f3aa427925531ed87c0f90944540839f8254085c7cb85a8087551e223c712c800b8f9a0cb4c87909e21ca4d88962b20725828920bb6cdf8c8c7cef7b08b4956b (by decide +kernel))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem blk227to264 : SpanOK 227 264 :=
  (@joinOK 227 245 264
    (@joinOK 227 236 245
      (@joinOK 227 231 236
        (@joinOK 227 229 231
          (@joinOK 227 228 229
            (@joinOK 227 227 228
              (singleOK 227 (check_ok 227 433 65 0x157351d2ded854a881c3a9ddb2ecafb5eed4bb6af75c7dedf494c4462af2b38870d1cc39d3a8c9bfd91229311edc8647771544e1564974e40586a4f76fcbaefa90a770fee12ff0cfbbca745af7b48185ccce6561fb032796d304886cf4627be7049c585e92770a8a1c6a29f6b4aaa056570feee35c9f178f7c6119ecfe1b16f7f9c9b2df17dc65e22428ff718e25ce4b70f9ef8f5a195d3f2f589d2aab1efc12401a900b7688ad044a37015b912f0c2ae157bef16696a6d03ba171d94af6ab65dfc671dcf04252a2e47503cb45cca17cb35b028a6d3a68f048ac047c23b98acb3c81198601813785a4024dd22041e63ade39901f21ae6b93d8 0xd213be99f30fcf7edd28a7c2c1f335fddbaf50408306860f68c24320b173d41035b1a71ee32d161ac362844984b7561b499281fb2ce20a78e71802e6bc966578ec5f8f6fc19e47e99bd82a4186b4fcd30cb24d4dce6d94c12a315f2ca283a965a407f9077a0923470983e36c8e174a1b7ef1256063dbc5f02dcd2e56f79dc5da344361ddd9336e9d249c993ede2560279321ae9c46e139f77e174af31462466d660010153d7abea0e306ec55571d5d079c7879ca34c57c8dd19efb0a4129cb86691ae5167bfe0f1162762ddc9f4822b1ecdb6f300d5720a6bfed6b06fae7bb21d21c612cce97b55eebde8465e15e05cb823090fe497c215a1 (by decide +kernel)))
              (singleOK 228 (check_ok 228 10181 83 0x103b91aec7797886f56475782ae162bbc66eb472e3c492d7b0f7c7f50b071788f51ed544ad8aab29fb0d463d5a2bf7af87dfc92aadea665c2f0cd038bbb54d4e4f2def22d3109844bd282d3596eaf87250a54338c7f011acd80353d8c321fe0f194c33d57ab79e2958cfa7e2c8c0658611afa37cc21ca4a1489ae0f829781c3c9336dbf60116a4441a906e860d29ebb47e1bd9d75b15fb6808398aeadda89cdcd1b761f2f3efe4a72e1969a1cbda09117713dc34efa118902d63ef225de133ab372435dad5c71233fee8267c133f1ad5cde5a71148d0b2b05396eb0cccb62904e1842071eaa1157a2fb0cd87dec9fec6f216cfa90f3c173fceb2ddf7891049be88e9971526a21d289a480e8cb3633d7143d41913c0d9a1318ffacbb51a7185d999897cd661839fe3049377b4f328e29c67695eb7d4ead9dd7b383910865f0dfeb81adc1015c7712eeed4189b5967e2383f1c7540618cecc8b540a71a68a9440c03c05f5145f839d23df5f131297aeaeb52f58e89668faaa92aaa3f44 0xaa7b5b4214cfd80d2dab8e8a32933afb0f5295c1c98f12431ba7029cb827faab2f140ece81f508ec02d453ceb8edd2204e6f2b2a8b963c4779dd5626cf6e6e1e054d41be8fbd87045c40b032a0f076cfc9bf63a2a0d281a2d43e24df8f1537d38d312340a9c18b62aee1659b6b47de3068e0bac9196636e392e8d740be83c71ce455154022a68ad9e62652ea6da23344039a7b31699578481f0536ace0bd679c46d200255a8653ef8c0ca84cbed7db2e5cce523ff7522106fda0fab2772dfef0d07bb0e4d84c45c986485d5327ca334a834536107ad11d680007303bb00bb6a46addd39c2ae36df6b7952fefaaeedd561ece0c334c0d0385a62b6e72dfe2503ebf5154fee16b6fd5343ac4b61f4830c446a951ef6e36f3d2c63e36ea200134b8bccf4fbf1e0699f9451711279770adeaa81868cdc255b89c10706959bd1f809849e79bd32c4a5f4edbb1b3272ac8afa1bf1b6a4d46c388987e007dc228a3af79df72fe9e962aaf081c02fff735f44ad204257e8f49a5285f8bf46df (by decide +kernel))))
            (singleOK 229 (check_ok 229 3733 77 0x4ee21351de8f627b5b91db48a8304fe68fdac8d01cf0a8df23f8a3c902333c154f31833b878f0b6dc03bd63a12c998dd31bdb47dbae24ceb0cfc6f850d5677dde0fa20fc0050c99fff9f5d03c00d4c0eb85a1e4c622d186c0c0263134eace4ccf622e9cacb4d1502896d9fb7938aa699417391a381102c0e6d7ce46e6453dbc2b28a2548eac6af3be5f1a5721751dc81f0b6979c71f2dc80d65412c26118c4ea1c90dd27508491fe57cc8f27bcc93d927c5e6dd5bc4d2108821cec1ac32c1642dcb0524d3a2d4b501c116536a3370638cf6fd9e83f0cecf1cbc7ba9f2c7483c8fed1a215ee7c5e5b15898a28a306d17c034dcf64b0c8a24a193094ba94eb346a7ad930647081296c6909638a0e6ca2127619d559a5537c0e9a52102be9d9f020a42c3a0f6d219f11f69c7ce93afc55f75799be651a4a68247027224a064edc2dea45cb518a355b90788c5b60f897db5e99df73fe 0x142763499160de09e7a075c5478a98bf7afd2f3088e332bd0ee36dda10c1fd068d1b1cb0ab8c457f6bd5d17609653ce656d52fd4b41b0a6bc2e3fd1a0d542b4d3c70f8c892dfbd8aeb02fd3d005b6d361fa9e6829fb2e8a0feab5e215ce8136d0d2f099bf7db66379a62d27ccf774f315402e9d2aacc9066cd9eedd1d715cdbcc395988eb9a53727ed425fe4c0c9a5572751171e7306ad9173418c6393524cd7230a7e44219d5ff80c1c6b1de8eb548721cc7c7f9af2661e2d6f9a35864483fbcdd34f6a13dd93cf9b46869cca36bf6a16bbdb59e35cb762884a2bf08ed2cd3808299810851658cfa5f5fc7ae3e3f16dbd4740f15d65f131d38314395186dc0d5aae4caad712d62943e3e0f7d4609a78735bb69d5782b4b3206d34bbd4c1aba543489244d815803c02ffcd842b7d315131c3559f5a8ff5d72e30ad2e0e4746df809b6cfae6720e5ac1f6ef05f4b750dbdb73f74e (by decide +kernel))))
          (@joinOK 230 230 231
            (singleOK 230 (check_ok 230 2 34 0x792a1110282a2800682a00004000404586767670707670007600767076 0x2b845fb47470d075ca5f062a700763a2e2cebcaff406e00b937a17345f (by decide +kernel)))
            (singleOK 231 (check_ok 231 2 34 0x8b819c033807670df61d9c35f67000dbb25c035807076ab6585c35b635 0x1801882c52080c63223fc07366e0a301c1e64127f3bd4af15a64efb037 (by decide +kernel)))))
        (@joinOK 232 234 236
          (@joinOK 232 233 234
            (@joinOK 232 232 233
              (singleOK 232 (check_ok 232 173 59 0x327f657b0ed295aece6854f05899b49e81af072ee6b64b050ba0a177b1a25635bc149db73278245ffc0fd17b4144b4cb7e79efac706cc4b7e306b04262532522c9dc2ff64727205921b3bd84faf9fc6efcaa885ef67d3b7a21b221b9760f7204dcb06fab8c1f88913a8a4ab1cf12282c100b8d07796062a95ecad623d4844ab804b0b4e76561b999f92baf3203c3e9fadf78e5c961d35f846cf7408710666789427cc354121fe580aaea443fd2e3361a0bc5cdecbe44d59316f1fe3174f9ad6f2148be761f7d6a9a7734516395c95491063973f58f1afa93 0x15d8883e44f265c35dba61a4e87a5e330a9de073b8d2828a6403d556359252ebff79c3662f898a8f6c786fbcda2f36deaea918e79b1ae70f961a0e10c33c350183cd91b9b7c774984148e4d47f77707c9750649b0625a0941debd130d30ed715b760c941b845adc2a9203a4a6c8ad4b192bedf722a38d4c9b579a8b927b977755606f6237bdff17f5ed31a3ec786ada1aff997f4632f7d50e017a60ff9cc2e9e18d9e2446ab2a2ad1bbba588471051c6d7e328c9690218398b5c8fdaf13342f5ba73b0d1b8aedc0a0c93a974e1e612a025af060ff8a1a29b (by decide +kernel)))
              (singleOK 233 (check_ok 233 2 34 0x3caaf72e72e5e5e7d1e907e1aff0cfc37cfb4486b8a35f6aafb54e1abed 0x178ae7af27665af1a145f68849bb90c82aebfa6fc61d3d8b662ee1215dc (by decide +kernel))))
            (singleOK 234 (check_ok 234 577 66 0x6df0ccd205df2e85064f186b25012983580d4c54d43de08644556a26e6ee0faf2b2bd4b87a8e9d77cc88251de70946c6d0705c9a37578c2f53a01e96a871a22eb1b5f9fc624dffb379711a9ae138df83dfd3c3690804b99de34c524980df6630c6bd4f2a202213229c4e5319b37937260e1b729373dd0abd76d9fe38518c655c1a64c28d54fe07eb8920b1e8381691a89eb07d6f988c5c5eda1289dce3875fafd900a85df4ff54af5958bce03cf1b1025e23bfd27f830cb19befd6ff9045050e59fad7a64c9104ec106da728d0785a224bab3b0ecfc9faa5571f04af9c6683b42e9441cedcdffed3e38f9e37779c95915556aeccc0125ec1e7fe601992f6741382cd4a20ecf2d9e3eec7c680a 0x1be0ba091c4977baa5bcc88a2a6259dfeabd24ee98a3a17498edbb298f13205c49feac0636d8c90b26946b3b69b513fe1ec8e2f810302aa48f8022cb08b6d301a13b5095735481a3df76a29e083767ef5024097b19d28573cb10722d564f79b18a0900c3b70fbb8eebe15be2403d7ac625e3a9995fb1c16316cfed877f4eba50386f26893a6ea8b2f4c14bf876c7c6c4931d208f38c31d216253206dc2963dc69f0a1caeed5a34c18ce07caf0cac9f68924ae2362418714a4d78a2bce4853a6d0d54b9b37ef52bc9f44db87b33af421d0deb64349061a9772ce15c02d17a1f1bf6bf8a3547c77afdb6a5f0d592f59d0cf454bd2edb245d2e131fa533011e6c51b4c6f742142f6c3d04a207ac6 (by decide +kernel))))
          (@joinOK 235 235 236
            (singleOK 235 (check_ok 235 16699 86 0x1d681d932c447ed870cc15c61bd9a97749741b6fed76c130e892d3a72256aa5d5cbee4297f351c5d10548ec22a221195b88199950c8c91025f937cdac9661b41cc185f42cb9929b2954e70be97afaa8eb7f49f54a0b74c7c0670f93533160bb28506cf201f686a2ca9872a9926d5059d4a710a8086adf6da5d8081da0684c09b601699129722ad1273f2ba4b0c5a815901190288f5002178e312971da0ed1419602d0491aece285c377de0d60529867774bec5c7f8ee2932ffb299fb4cbfbf484da05e1e71959445faafb27292c5f4aa15e03a923a21b5255fdaffff7168c399ebcf8e04c04d3ba395d341d8da0309fd0daeaec311850d7216bf16ad577b03912eb645668c9f71f05a43e0b13dce878f76e45b5e0a77b5b55a4bc3f252f1b0667d00764abb1244e92ce3566f3e9048628b0a50d6e79fdc22f4a7a81b6c4276f43d40d1079a8274cc07e445a2874f228ef4f42d425a5d4b4b6eaf7bb10d91ea0c0bba38e50762e6dd83d273a0d957730f66bd368f60730bc3c227074c0ca4c43bd23434f51e2a2635ee09eda51d79f61d67d004fba883a954c479fe769 0xdd84b9300c929acb727a76ced6ca2ae2f8b7edb7767b9bf6babe043432c8c3c814dd3aec7ecaafe14e9a0d88ef783a27b3d5f5a09426aac3beb290d2a42e79ae9a34143fffb516dae1dcd72b192da30f990cdef204a8b235797be49322b5568667ff47609a2222c256b7f61c42dc1c2067591f7c0aa090783ec7e687fd7e41077270ad3352033077890497fa09ebe0722adc916517b85b104907c124709d1a6d0b200d3a8e3831701ae0fb0fe1021eb5f5fe88bb73bbdfda3fff26841e91c0f56bd5255021d9e208a859b96164f508a97d0649900f0d18c78668ab9fdbad3809ec77d60e360569d66aa01ed52c9cf90182d8a39999cbc87c22506fb917c3a13baae704df8a2136c0033deef279c2d2cd9b0bd254fc345a8675411936f36ba0cd1a14504f01cf44b1c6de33686291ec27a4fffbf3eee00b939fb4a99f4c80f55bb2eb96b2f40fe2011f3e300ed8457e2bbc928defd085219f5daa1500db64b8efa51d6ee9ef238bbc4834467208bef0b52c6fb4fc173a5434310bae00097b137187d2d795f76c64534099a039787a55d500319feab12b490db1984b9a (by decide +kernel)))
            (singleOK 236 (check_ok 236 5867 80 0x6433a03b79c651875046a3e301540c991cf225cf851c3267afa9fcade08ff442a8e2723fc275fa0325d47125def49542bca7e36433bc17c695d3ecf5024ffdb5b68609c4705e9ea05c50a9acf59cb12ce6cd2b89919d21604aa4ee77eef6636a35d9b4ba474f3290c432ec9b054e995c086322fed7691441ba0f30944d867caf3245f585f99be2573e60f8a629aa3c225b99ddd8e99ad2ed60a20d79bf8df29fa4439777ceeaafced6df1527b9908cee291c4b205272743299edd6a1a6ba1bc96f1358db681aa5bd570c544d50e1ad867965c1ebaee389467d3e66d9e9e5bf42630dce9e24a308dc3879697748d2156b39b57fbb825cd38b6a89a2fc00fa62e1f11ff271713ae85ab46780afa030b2e9be87b4b88b8cbad85b104ed0608fe2a4e8a85a7c8b8c3569f5e911e60780cc9b951d2351aaaa911d156354ff4b0683d9cdfc9c3e08e9442d7a2e570c85d2077527852e42c3d53304021879e7889c1edacd49276684602cf2d49e0eac5485248325d 0x1d56dc1ff07c56a868e9e2dac83e17b6659747903c7e4215065829b8e8da555bd8c1ac0ed978454bce2ec46a0fa8b1dc73cf43cfb927953c05fb1d3760b0b3fcfbf5a123e612a40bc0bbddbd7f27af30b13d0e9efa45e8f28080c5f03f03843262f97a34f6a0a85b4f7a6fac477b9e62c5b043a0fdd508ca3a54ba6ea0dada1805bce9c3bd331d8aa0d5cb914fab1b349f362fb657fadf83e6d374ca6e94df1bf1bc49de5359054db2d622feb7ae254683174d0ae39386bdddf0205b00b79240d82574bc884cf2c7020998d43c51b4948915c23f70ef9f8fcc9d08815b7a0c0d6c97fa6020918dc432899b161da58e19c72657244d463b695727673cc2091e1f555f3c36498a867ea0f48bde6475edd483b3277f7ed568eead9bca1f45916b99c74d5778823087bc65c3d303dba2f56a1575d29a8a51fb053bbe0c2de018d99e2c882813cc8453389b505dc098c18527a4f921e91280bb3562d802b3914dcac16a81764a7bbdf5eefcc331c42631423d730 (by decide +kernel))))))
      (@joinOK 237 241 245
        (@joinOK 237 239 241
          (@joinOK 237 238 239
            (@joinOK 237 237 238
              (singleOK 237 (check_ok 237 6569 80 0x4d88c6afa49d0b0b58b901d1b3cdb573900f59514b6bdaa4e4adc90a2f2823fee435fa4714f3e486e2d0b61d9ee9acda13d593e7935d0890a150a90fde968b4c68dcd7ef4a4d547ebddefec2c38fae3dec093e2a41ed89f7cb0f7a2513e0d7c51afa501557285f3ca9b0ee4b28d23719be27d77adfcf09f114c098555b7f74a48aab6bf98c98ff49173223f95b870d5b937835e1bc0a0c07f3753eb8d349d34fb86b4976c112907c27a1e747a29da3d1ea3c44af629a31475602465d269d215ff8bbd46744db8022f570e96a08b63aaf53f8b3df40aaa1b573af43ffe71e2a77733a3c030297063d95510260389ef50bf2ac954682585c7f44efa549e599883736947609a43c3566fe77503a0a268e50b87b3a8d8bcc9c0629a4dcea0685db576bbfd2e22ffbb61b29bb19701f8aa97c28f560c394693b96cf93c789ed38179562fca327a84409a2e091da5a913a65bd0354db400f539b5840b272ea72e9256717304562b416f9619340deae80cca8d4383af79bce7abf26 0xf7b680930c566e4fb7359b44a9c60e21ffd72d9230027fef0d9844249186e5944bdc3d0471b8ea43138116012be67c394a5427611dc5e79a2c60807daaad6f70f2d23a849c0ea0b785a381b129ef95d15cd1c43c46e3d00bc422bc750c28d24d2c105e8c59d43d6c81e0a287213a87c78359baafe8cc595ded41242eb22f174a7239c728ecdf554148f798f539442a73c6872169b1cd693d4a41b624209e2847fc0de6878c946e63336b17d249bc0ec97086af6fc918b2b5e5b179ca393f4c7691650f0a46452230f011ab6e3ecda157ea6c3f3495b58f53612f16bcc147c98b5244473086515f68f805f676cd7fe445cd5d369ecc5cf32fe791cb86cf4606c35d68e7edd640ac72d8595c483e5cb241c9a4be68d58ad4fed88eea514096155d487ab914b65f8b8673616787e54930fb939444a56fb1e62474111d9462396ce5ec6d98346c360eff5a8407bbad7681316b1bbf69a0cb31b19031eabad20df99b2e10bc6e17f02659ce37e72383d35febe00d9cd4e47d55d (by decide +kernel)))
              (singleOK 238 (check_ok 238 17 46 0x1c2bdcda9239702a39f755303cdd27353fca6b9aec6ea3e059ec0ae4c52f20a572e3e79593bbaf0fbba91d90d1b491a626086de2ea71caaa82834b3cd3ac986b8ff155a86a390e6462eecfbe19b33c112bad23a0353ecaa20a52b04157bce4c165f57ce486b914aef40f79c534a1e600aa5ced4d5e5319d912ca 0x742a3bc2ab73265d4b4b8bd173815e8167df1fb923ab2166da68955b64a3cf3984ce6968576ebd419503d434a48823ab64b58f2f9ec943ff20ee3c13b096480025dc6e7d73b2a823b6b017c46c8b8dd4676ea153418745f093b6ad8ac34e6fe9a7a04ea20347cab53041056c06e90f37dca2e5b2a849fd1402d (by decide +kernel))))
            (singleOK 239 (check_ok 239 2 34 0x808b000101160002022c000404580008883b001110760022a0670045c045 0x46f46d704ea851e3253386fabedf94273811a98e3a0f64825b7f47764efa (by decide +kernel))))
          (@joinOK 240 240 241
            (singleOK 240 (check_ok 240 509 66 0x49ed8361214e2c486eba803625414986bf7acf2f2d24d9e69511a3bbae71cfaaf62b4ab40ae88523cc30723d750b5215dbda74a9fbb8b4c5070ebbe19a03c7d5a1b305290bbc7ffc044869cfb6a1b2457b8bc840bca11108b72cd9bf7926d0a9606e6f05b4a58db3e71aade9963f9973df30a26e614080b733f97d586a55e9d2df2edbdc9fdd85b5dad43052ad4998f7e85172e3f4ef933b6cc70a9324aea5b08786f60dc31456b3d45c2206662332769b35e1e4a8ccd5ff44d75a72312e62eacd847d0601b5ae2ee786d88d9d81025cc31c955aa1e0150e83eaeaa13c804726bc12fae10d4c7fad32c83ff98ce46153dda90b74849dc00b03391a6787ae79680d6f03857b1f20f120c0ed32816d 0x2dd8ea198ea3b9bc347fc2b44ca237186ed189e67b55931a28d0fc4624dab39121880c4388819999f87b35fd264348bced4f73cbb83ea63d99c9711ccd45251238d8e76c29e7fe83db64ea956cb4a75ee644d9d9fd863f1e60bf113fff16b8fca566e4c2539e67a0d5a3b3498c52439eda93ca59f64965c9c8c17b725f1652c91e1dcd31faffa356f16f539993187df70c178b2b9a9d6544b84242c34b3a47830f63dd7d1cad6398c240304e3573b7b798d1651ccfa51ddc045e4c7c3f4081cb3d2803f3676aff3c112a3a710b197627c6d48dbce8442c39b924bfdb8fa48f55cdef1edff68c16b75056677e5c75b0e54f85e185f642e2d85f1d3c3fd60d0b85f0cc0e14bf3693e0400003351116 (by decide +kernel)))
            (singleOK 241 (check_ok 241 809 68 0x2093da6cc21ed69ded3d1a8684a556bed7578c79e9eea3393406c4844d013b6b985c2b7aa1f14f60084e6a5e88de5b0daf5462b6760764d4abf8e81a43984dcfd181f37ff11d7979940b41fe6313f98d5f4af9ea410e482638a269f9b6470d61cbaa3c1e7cb35f0ece852200a77f5c0d499a3e040657244ed418738a7675a84a400743bbe919ac00fa2292466dc92e96f08959d35f9fdfcfb3415c95c131a5cbdfdb43f56966f3ca38282518e06ffad4fdea626f33de4dd5bf41b1d02a750c1bdef37645573b571aad86ca2eb1493239b9023de6d50b566d1168b98ca90ebf58b0f3f97c112b8f9a30bd31bf780d25aea7e493063c0d55b4c97d9f0baa94bec984926f071fb02b888a88f1a342577fe3a965520acf22414384d852e0d8350a56d91265e 0x5be0c9168d8975f696f68d7cb7ce3fc87da32470c67cdc532504dcd297c6a690e25b4d3c1c53941ea1a529537b8a07638bb2edb648ae23e2c74757e55c3e0412ead1bd79aa5fc52264dad3da16f4cac86ba18f31af1b64f67423c92687ab3fd9cacc7cbe68bfc5e87d49c0b25ecf707c004e12e181016db344d460bc4ffa777ed4f2cb6966c6fac0b859280b31038951cee9fa0fc1a177c42cf95b76e3c1d8d6df753671bf75f2f4ae66a4fed2547174f89e9347f2882be61188fc13d5e6b0dd1c8b03d0d35bb69a85c429940bfd47d12d3fd0a1908dbfc944a7c0c841f6bbeee15a5971a5fc79dd643c0518b05e096315afe2317a253811aac7a69dca57c5c45dd16174a90c6cab05be1bac363033a9cd5095838d2126038f92bbb847ffbdd2835a68 (by decide +kernel)))))
        (@joinOK 242 243 245
          (@joinOK 242 242 243
            (singleOK 242 (check_ok 242 1021 70 0x97532c95afe1c89896a24ffc23581cdb9b71fd7f579d9f497fff863a3ebede7cf0cb9098a613174cd6ce6e701fba18dd29713f5f5b67660c1de78f346c23e73e6255b49be0aa5e9a7dcb7619a9827b3634ce9275977cf6f35bb1089b110b3f7239b2821e8e0c0041423a591994ae2e3d10cde5ddb59769f68a2f09ec3a60a5152ac9b38d51b7a2638553b0c5928eb5ae6335aed9fdb0cd27a1d544b9236800dfdde2ddb17ce43cd0ecba55ee70a214bd5307bca6b6f943ef066373fd906e36c50eb99704636450b5001c8dc72b370fdd0895bc079084c414c7cdf329af760aef666ed0141294bfdbc5ad9f986d64287868b727caefd68948991b8ed0b854bf1e3acd302e7b78093e253c7cb1402a4b5d8690e8c83f294f215ee26323c6fdca29b92b022f1566b25b0a2b264f6b866 0x7ac3400abe29883f4b8651e33b35ab34e1810ab314917587fa6087491c71c8970df0e36617f051e0a3e99c630552986f815fbaf67d5f823aa6a16ea01da28e383c45536c3b85ae0cc7053a1eb8ee040472f075e8e57b0d9bce8f5b603a928bee411c40fdc34f8f90480e714a5298d26bf03855dfde5deccf478b146f325093581ff9dd1c5cbb8c84339f615689d870ac420f96994573da99cf87277a95b2f235e724d24fc5bc64976d08f4ba7698134934c4b5e93b38350ed153d0a82c738b5ba2082d2a816ba22e6dd60dda7bd0b481076e0152ca08b93d3e8602d3ab09efcd15877dab25f7e0252c8eee899c94f94e5345fa87f245e051add0384a7060a17710039ad8bdde8cee3690eed1ff4b40e939764ea0d5fb7ff71273533a984664fc4624f1a906c803c6b373c15d58de4 (by decide +kernel)))
            (singleOK 243 (check_ok 243 2 34 0xb9c3867f79ff00f21a358f2a3f609554d03adc1845325422992a1110cd088 0x76e32cc4ee1f95f34b736069fec65758f4420410f5ff49cb43716c4492b56 (by decide +kernel))))
          (@joinOK 244 244 245
            (singleOK 244 (check_ok 244 3709 77 0x40e3ab0f41f859bfcafd3921fcbc8a86078227a2a178fca278f86c65965f8bef39bdb4a1edbae2d4c65d8ebb58870a44a3918c42db627b7497e15e88570db87a4147b12675a5e522d5576633d05bf687b41bbca9dc5fb46ca817f9e04918b86d5f30b9884281c23d16146274fbcd74dff09f9f676d1068dfbbff69250ea7d21546bdb53c40d9378295dad9dc57eb281d2361c999394d2daafa70a4e0248df2d64ead7bd05522402c6018d63c8673511e617931f677b440dbb5408720d7967b380cdba69bc2f1e8b95531fab39c54ca4fb7e1e5178b1aa0f85472dae61f1f5aafa0de72815be05c55a15e11aaa97ea2264c706e5d7572de6b32c9e882b205f65055a83b8525f89d10607589960a207b3a6165b25fdc9e9a02282e09f2c5f98b926bf66b48b32ed84244f6011ad78c0d9b79289fddc018ee74db35bb86566f5f664ce703f55873dbda23a0843e754e80c8242617c5f4e1401791f8fedc924401744e51b6ece868bd9a0ff4 0x18dfc5dfbb1865efa1c6ce5143e214a0b87ea08ceb8f4bdd0a6b2a9538598a104113e9cf6e6446df9f3733f3de93cbabaa2085b23e56dbd8b2f7fe70ea3ce3b17828816a1993f69018719373f2da0e8d12fc2b3c5d63e7fb6a2af37152c4bed1f15e3cdc56f7d369fc9ba330fc0f29fde73cd1b22ab9bd7fa7751e519c1ccf7084a94fcaa723697296d056ea543271c845d27e534776e96896aad2a5aa0e28db3dec889baf3f7673ce8cb04916de0aebc2fe52699c30da624f591005fdcce23edfcc3479e86f809b344fca2fb9248557372c89a4c56af1505306f890a913b42ec289956a65d7801d773949e30bf75e90f3a5d25f69508ec9884431acca7d64e61f618199c7c0ca60bab88c85c5514b076fbfb1de597b540569f713651c52b69dd61505c2bb6ddedef15a2da5621c89e1d748dfc7bf404223ba96126b8bf581532b9c1fd591f73f3c6c709eb81aa8fb64bb975e6bf78fee1de3ebb8146268b5ca23d20c2ba724026c699b (by decide +kernel)))
            (singleOK 245 (check_ok 245 2 34 0x35142022db383b006a284045b6707600e144a0a9b7d8d701f79d6171819d80 0x62bcd9594b6cb6e54acb5f56f0e5bce046dc036b709dfe799dc11448083bf (by decide +kernel)))))))
    (@joinOK 246 255 264
      (@joinOK 246 250 255
        (@joinOK 246 248 250
          (@joinOK 246 247 248
            (@joinOK 246 246 247
              (singleOK 246 (check_ok 246 877 69 0x2b8a9cc12a5ae2310ac89515c39dd72b9330d00a53df195b488e5d72240c443055732748dab49141dbd0a03205a151338e8c3aa79a7ba903cf8885a4de02685af2ccee1d6140ce5c0b2e3233381694dc2a8102aa6a9f752cd5a1a70d108605c63c1a21748a39be907c7360861cb69b573306040341f711b83e01d4c29c09b6b52faa19bddaf8f262ed9a892200adcc891452ab5f095fa8a01f7d555425e88aad6310f277a8d11879228fd2a63d13bed289623e70fc87b48c2d20ca2bc7ad4f08e9195c9592efc771904b82ea71c13539cf92d16eaaa390d5441b45c6b8ad14da484bb37e76f1026be18555e33013cd99cb62694f5963c70abb4a148afdd9fbf226a475229613bf9bbd4f1450c7812d039a28d26ceee72ff143d3027f100961711c1af1e8d3f54b6a6774d0eab3 0xa06b6b951db5410f581bc9a8e58d4deb36dded9f9b0d833a9d0061806e3a29866e3dde1c2674c4527464c303412740181785d7ccf62011869b4bdb4b9d0d0c35d2889999437585da8ff9e220c853c90577da261d02947a1e81d3167505403d4a138718765f73195b42eeaac9a83fe4db70123f46487b5b84a03c7a577df250b4bb76846498863ef92a826c27b8e61b01ce565e32872b3e58374e03da8486acbc8f8d26cb766aa4158dfa3b360bdc1bf3dd2bbaa80e7f084ba2202f95e96f65630033799b52cb1208cf6dc78fc4aa8075599885c2eb6ccca2e684ff235273528ea938e0f4fa3e59be820da2d2fe3428acee4ee0429d81ea576d60d7c71e1852b6c967b7f05f5513288e2429bdc27421736ff765a788ee787d6e25b4d9fdc713f2fbca0a3305ac2681ac6949aea (by decide +kernel)))
              (singleOK 247 (check_ok 247 773 68 0x4caa62af50369a694d876bda907e6c0862bb0095b99f2b38b4bf2d74b1a65e7d5bdb2548d9b8ee522b569d4f44f90af3d3197ff7856e1b97b6c2dae87252111f317d867280303fdda73fa345a1428f6acb9a238c15b15e67274e9f4869238c62dcc8dd4a986f85956fdd849ebf704eade781c66ad8ab5dfd8cdc8576d63dee99d61fdda4785c53010a49720c7cf8b0bc640e8708ab4f38e028b35a960a83f640e33ae357c11c4c8e6e574c45b5b4e97fcdc9503e239a2393c31bff061f61ab0070f0cc69827ad8df0b50a118f5330cf53c9ba579cbb10db5e88700419b20030140ca84d7bbaef97056c9a9cff903576c4db8546dff39a37bf6b042f9a533179dc0a0448b2cbf18dc2485c3b88b4f0ccd52133f829cbf10f1e00bc65ba54d8331e8ea87a0af933962b 0x243c2ffc3a01d2bdfe158b75312be65e8c32f091b14fe596cd77b470de2979d968832e3e990cab194c88f5e6c513ea2dfbf515b128217b47403adbafa06713b4a2d94c23c715b3eb7bc44f2490d9fdb690bc1b6996feb5bd29fa1c891d01611c28d60c765fd6e3dacd82694304752069c7849c767d7a94b4c86d410abe3215d0d04e66a3444078046b80a20e5bb17337d0d855b14fba90daf1f4ed232d3dd226ddddfbda1838f9440b682ed47687d766be01bfc892b4a76855e3f76e9a90e7eb43f9c951efdc8e75213a0f7f335b07127767355e814efe08b36f13d5a7d8e263175c42acdeabb23981ff4b086ade93014f80f82a574b5bec5708177e03bd65f3b9da0c46d7bdc863db991154f58a178f1a1d7491ba5c680340ecfd329b9b5df4976959761418cc08a (by decide +kernel))))
            (singleOK 248 (check_ok 248 1471 72 0x3104973af509ec579d44a65b9f5df2158b540b8b5525d865231c47b6aa0a23914d6da424a2b74dff24f89a3805aec135f78a2d8a9e9b27930f2a7d6ce03853693f037f3ea0436ca7829683450890b2114a4c2799d934d70d73d84b00e8bfde04f2513fcd4e913b1082389f4c0b33bcab366678efafeafa867ee124a80281a627236cf992cabba992e590839de21025fd88553d0dc604a3168e676377a52561e6ae7ba9fff6dd986d23557d1ca6e49d2153e0d65b3b47935300ec665f6a203d03e63e9db0d38f0b6bb693497fd7851a5569b99abbdc198f873da1dc4fe52b62768d2eef6852ff908884e90eb53ae4596d6c1654e6ba3bb115d0005c27f6e5b64806bfa10f51c4673aa99cdb64a53b3d0683d5812e729de13726489a0eb745ca2375979eea9fbaadcc93d13fd3ed4c2ab1ca8bc3406f2f7275de517a46fa7d323572e4793a26e9f 0x2c4fdcb6717c861c01964accac25e7f7db1bfae7440660f07cd4610652b37ca3a1c00d4bd3fa047bc32a474d6ef5303d8d425762a1961cca7453e80881acd659cdf4a819833ad6211258681f87791a97c77e1a026fe1ecaf8b2f5d1b5430b8c6cab810fcb2572d23b3c18dfae8db990a2a298d29a11bcff371ba7fdc53f3cee9df14e56e1b9772fe67aef5f9681f44f092c75d4ddee2ff66e3055dd2112fc4414ca6cba6e4b04ff7e108ee6f23bce7cf9919abaa0d64353c83ca7081e808ff92491b311a06e6441f4baeefe00e128c3353165219739668db2dc30eab168807e109b438b3087feca8a0bd5817be022f62c9293ebc405f2def221293efec09322f10acc20c818e8a7bb182a5d102b4776cdd25f8410ccb75a5471ab555f762a3f4570510d543a8049c3299b2b138725bfb52694a6f339f397c297f51a1d9800487f3d7132a02e89 (by decide +kernel))))
          (@joinOK 249 249 250
            (singleOK 249 (check_ok 249 2281 75 0x46c84d6bd3d71d9db14edddb8fb066abb85ef6a7126e0e7c9255c1a4beca4b500fc4c055fcfcd52de6bdb09648a71f956c037814da1bbf50e9c3f00c481a7a0c32c4c9aa94e0e5afb64922d584e19e840f3cfe3f6dd42f48ebd594b8624dbc480d4fd04ea45a25f168ed965c30d052ef89a8c2028270f26b7cbacd5f1a3f2bfca1ae3cf95305df20caf3bd03a2609f01f8bffac63fe68126574f7718dddcc77000d5a0ca08041f1b5afe5144ee0a4d4cdabbb217f27909f75769f973da9e0c274e4d00bc2043696e799e377ae3e342b4c3bf7ca5e248da05a6e58d0be4ee749aa9edb7810cf4a269381616724d285cf2df3f3e4e46514434bd9cbcafd43ea746a0bf6a5737feacb3cf9706ae1e96762ad5265cde319a0c155a67227775fa5e1a746b85a5d23a4ee18a777c2965072299df6c5bec8642bfbbd6330265d33b2fd23a5e3d240712a738f4df6e9b8d6d1f468afe5e6461d9aa69a0a9006 0x1fab428038dd696dc87ac0385aab245e2331d9ba93864fce78059ddaccc7caf794fe808a3c81ed499b4345ee02ddc3f820f0d1d871efdfa7dcb7dd4f68def186f797cd8d2fc2a44cabcb12e611f0d0477e6257318279c1dcccc178b31bf0f09adb05b1a072ac31a782f94b1d83d6d86477241f343bb4a94d4d2f3d415c2f685ccd6796a9fb25ca08d49c86e0f1f141f6f9a1dafaa5014d99555f17dd5aa0c08702cbaed07f93c46350e5de405e31fcaf5f2590f3c193d7cef8140ec9915d0758be89cbde85243bffb6fba60af38a378e183f481ca42210dd20965815d46534510a7cec31ced8aaca426e96efcf3f5253836abac4694b357a52f7bcbb9e3f9d138879fd4760ae704bd1f8639ebf3d4fe2bb59afd31d67ac2a55dd2e3b7b977aa5577cacd8d986e08e2881fa34b9a07f912cee0e7e61cdb74067c3c2449d9d41a602fa11ffd58c3d45a1d6a49ada8ca7e8a1c7df4c072075b08029dc4 (by decide +kernel)))
            (singleOK 250 (check_ok 250 2843 76 0x26af439a966a2fa890419bbe3f8e2b4cf7f1a49b40e2194592cbdfa72117aa764e46e62efb9a44709ba449c80ae8003006f89907690b8480abc86831a5ae4846adb97c35dd1b280d9738ab5c6e7ed7c7508ba964af0c6bb8382ce532e0f43bbd65ab6f00a2d3dd986eeb894b191ab812081567d414c24c9378054c8d3d04c4cba44c29b1a315a39bf781212bc1ae825595e6d71b0086e461d66c686be6b6b685aa1014f67f4109a3748ae62be7b3f6a36a133718c6218626ad408a0c35599f378347abf89c7a5ebfcd2e41f9bdd9a160b485922d8e54ec3599213f1dc024ebe210012b872e84dcf372bb06ad270bc3c4cdafbeda5589f7c56af6facd7559c9339fd17626440e280be0427756f0baf384a25362d3f60965be8fe21602fb82ea85032ebb5d376b3f43d6c9e078cd1e172dc7b86704b0c5c50e480de1472a8d7d318f8593339ff4519b28473eed2927ebc22b57d12b5c9994b9ee0536497ec6282642e358d2511e2e 0x11870b491f8e6d1e3e973498e6b909bee30fcb9d856e0863601c47c38376630172a94bbec49c075971a5a7a3b2e5f55f3329ad6ad063e55e8a5f4b9beef573d494548f824d7f2d50f5f8ec0ead3c98bb9a0149fda2f7d21235c8899ea6afe3e151b4b22d9c5c01408b8720df054d04c43b3af31b7044bca77794f12cdd6933ea75ed3e656623ff3ec1481ae359c628e5709283a0ad01fa57e9d10155bc68f9a0ef9f070a334c8e1302e7644fa9f259513c7faca8753c5f23dc71e7e5e150cedef052a025c75d4d7c8dcfe8f5fc46b51435ea13d76afa000e639ee8c4616deb68c02acf66b194b49fbc24c72df127d27b60961859a5657e59c3fc487ae282caf6cd3379587429508bad0ae54c2c37bf477655af3972152b414a078ac593ee9298856d889d73989b2799c258f84c45e2d2143d6b71fe6c821a816b27396a1984ea2969432c445b49f38cc9506d3ab5d11c4b1c325d0abfd2d58a891ce91fa8710b5f001d137815d7 (by decide +kernel)))))
        (@joinOK 251 253 255
          (@joinOK 251 252 253
            (@joinOK 251 251 252
              (singleOK 251 (check_ok 251 2 34 0xb162c58b162c58b162c58b162c58b16274e9d3a74e9d3a7458b162c53a74580 0x55d56e512e751a66a30b7529bc72bf1bb343087243fc437e587364b4bbe232f (by decide +kernel)))
              (singleOK 252 (check_ok 252 9067 83 0x2c2b4019cfa920add9043cd7c6e1eac526d2a171e3ef31857be12e5d462e310b806c500bd5ceecda5bc9027af3ed49fd49f7d0b835329f661bf3d43147408b79070f72ca51f215e88f45e472391e0b43426af6b45ba31b86e1cc2723d72583482d9a76e5a3e9bbc0f35a8e88c93aba6778e65e523345f5759d86c8aa43cb6014a34b9ac137f21726ebc6b340ee04f28d0c3b11d7e469e41c15bf6251802bd9fa40e6294bb58a5ec7f1d7e45755648e6de9a0f356db978675108f2e8e1e5bc2107e3e25e04f9c19b4625b081a67fa2d1764df8ffb766527ac947ff97c9c71a817ea219129ac88d7913bd216afef86c91a54118710adb157e20c287f2cddb2034021bf246c7a426107ad93b1d13a079ef0c1514cc5ca2a9d22759e724f6ca28cc35af6d9223e885fba2b0ba9df17051c3e11ecd1ca4f8ed22bc4927f97ae02d9b4b03bd84b23627bb34b0f5f72e4856fa5257f215cb67c048dfd29dae9f9f79228a5d327576423827cf589ee2807cdf4d2fd51f60b49a8755cd4e84421639975c6bf3fd5dbfe9648f916ea50ae3b6bca9b9ad8c83478a37810e6cc03af896a5 0xef4c716271e5e647a112cb2104fbd93b1577569fd82355f372454693f1ac8d6747996cc7934a14e5c5c1614b48a029708b0327502db08d3248030a098b5aa508d6ae29fe96b4b420eff5a4ad9043af72625e07b51cec68c81f34392e3a3a73bbbffe6945fb4d76acdd6c02173c41326583ed4c447ad8b06f223bafe4e2f6810bde5eea3a67a4d69e3e720ce761d956daf37e09d0ed1cedff56b1c5c8274d509a926b4efbae600ac9f04571ca9d5988039c8d4e09c495da6a8462c5e4f7bb0f00bea5b188c1f9c6082c9b3465efce9b062cfc5e9c3e6c465b280e4172cfed3712128acda14e4c1cdbdbe02874b05a316f91684fdaef2f156bdbd56da09a13f000239c29c4da6e2b486157c9fe3afb5b183da2eabe1f9399c172dad19970ab5439ad5c1133c4367c8d64382bfff4aeb0f21ff0814f850c391d43db189639b2be3e2b1e48f650cf1681ae984ec5e44ea2bf4cd070c17c96c5369eda02ef81dccca812bcdf2d6ede1445587d3a58d4ea80ca826b5d484cb382fd746a612d064540d4b428f56c41619676ea24e4ccb0aa8d6e6f9da2d39dbc0c2f33f4d0b6ec7 (by decide +kernel))))
            (singleOK 253 (check_ok 253 1229 71 0x2d3b98eb12c67d4372411548fbfa07fd0fa9010220727ebf7d9af9244fe6888ed1bf1b7158261eaf6d5d13b539d7794f61e759bbc01d744a4df2fcbed74b5e8a94c385f6753527c5ae634c7a24607801bc0c32cf2f59f8bc49e763bed2fd7e8d9e05c2536cbb36c2b78a263ac48473db3637dd94e23bca3dd69ce42a199f47b5eb2e9ceaa19fed3974aa5965b0051dc22f09f97ff7372ec1f76cc22209a5dc6e75fefc74ff72dc6ac34e3671d8d8f52b9a8493318535c3b5ff7918bae728f1ccb9a9e69e6e2ee42fc9e829817fb9cbf5b881e917ddc3652514a33fc6138d2bf9538ea21e80cab5ed78ed615a0a11eff9523255a6b8ef6f04898be9325c694be2460104d77fb041abec0c0802d93732ad6ce4f02ba478b496d22a40417f39a9099ffba56981e424bc7ed55a27896e3d4b6584be2f6e054c1c46c8d6d8483de3b6371dc05ad5 0xac4e466c3208a7736199eeb1899a805fbe732b17269e65a3fa4573cfb1e32192cea5b7bedb9cc9cc461a8f8a21b04e31d4364a682226adb4cf5648e94fa34c6ce3eaed582fb7312ce0ec1b9f3b6bf9cb42929d6b9e6a6870d34afbd850bc1fda43edf0d7313fcb58f68babc44888cb48e1b1b0726235b74e54cf91be7404a60a64dd759e230eef36ff97dd8885e3e325abc43bde536a1984e78877624c8ef29678c1caa959189e99d6ffa39b0ca7e1c0b7d064a8d8711b5698b0c5ce003813535a5085c376932d8f86b05f020ca4f9e4b0c86e4766de10c8bb0285fb8316f0da1f9105ae11e15772fa0d81666fd49326d3df0bb4d1ccf76134f73c0271517305904f64da0a38b7ad98d4148876378c63b59e22112389fd8860e75c71524f9f60ed612b53a692a4d4b649aee9637f4516ca2a8bf288ed02b006040cd02f752f283b76ea3ea (by decide +kernel))))
          (@joinOK 254 254 255
            (singleOK 254 (check_ok 254 2 34 0x7fffffffffffffffffffffffffffffff80000000000000007fffffff80007f86 0x3153bdf637743adb2b03da3bd75832383bcfc85ff31e7243ffc28550387ea44c (by decide +kernel)))
            (singleOK 255 (check_ok 255 17 46 0x4ef566dc2fdc6c62f4f03c404b392420ca5444520db004076e68db3411682130de9449b8a08158cece7802bc25c43162740defcb73313951f49692a64f1347ce81e04f83eb462f6115c62f4c194d3649abac7a2783d3f278a025104e62cb11a29f5799a5976f15badf8446b105009d09886b74b485aa0f7ba4bdffbe0085147577ba2 0x2f2fa6be5d6707d8734cf8153e00b31df85e40b40d0fb7f876d0985dcb9df2f6b83f08fad309224bc571d1691d25a59ba6ace526e13787d5525ff794e523b9e068aee76aa9948d8307ac3fdea8aa77e8ef829735d07f60b67498ebd0f94799f16d59aa8dd1211387a2dd332286bb754dee157987d187438fcaa765c28200ca8b6a366 (by decide +kernel))))))
      (@joinOK 256 260 264
        (@joinOK 256 258 260
          (@joinOK 256 257 258
            (@joinOK 256 256 257
              (singleOK 256 (check_ok 256 461 65 0x3e6cd41aa4d0a0d9b53d470c993f5af83a00f344382c3440c34ece214eaec0e2d34e05334469b27d2cd295a80842bd864a811795c9dd2bf5d2aac853f8bb855487ae2dca926b47e9e6607592d51e17b87c024493698e573690f068085bc45959a36e9cf7d53899f722d5f113f57d1edd81f70bdb0dd61bee3fbdb877197dbcd7baadda4dd74d093494a0777830e03976615ab6d4772e11af83b2224d9d4275ae866d5bf7c4db22f9849973fbfbc78f9fcfd26caf42da15d8005f4db88fa80123a1dbd705451830ad1bfecf3988316a0ddc9515e5ae2e2271a84ce4f0bc05d8c4b2b299ee5f8f37d9bd37684d0ae9a0a77d417c185d0105234defbf7fdf3517712620e19437c466f61b93f9b56fab02beb62b382f3d31d57f282b35e 0xe1a1aed4652abf223ce4f3bab0fabd616a70d8e70f3012e5f88af9be044276970442c51525f8cf23b1cf73f9b0afc3ac36ab5aa8b2613d8d59308f8c61764df82d81779018f5781cdf67f3f576a0924409336523fe75409ba8bc7b6ef1b765ef1fe1413230b0f931a09f70ac0553252bbedb5ca47edcc65ba228c107b4ad56466b160601d5e962b78660e31c99309ad78fff3b9fe8fedd4cfc614701d3fe986afd18decbd7039c52c27ea9666f5f40278f4d3101b8703d5802154b85229a4cadf972842cabbf1a2b207677d1225b20d476f990d4e7bbdc3a30961c933c73faa59d517537c624e9240d62bf1f85025fec16b51de09334c01c7a92fb976a3f2a4bd7cbb445bcde0b93861a4ddd891b312040ce411f7ae970697ae5cc (by decide +kernel)))
              (singleOK 257 (check_ok 257 541 66 0x49fed6540e79ef447eff7694d49c848196b77fde3b3b8f7ae04b85c6b18e20d8a0e169037fd326734f9145f4adde988be2980a654c74425a4b15244b566d45d3a767e5c092739ffe1bbf226dac3fb8d2b0804a256ca476a405f8980ac72056e211a13e6c9650f8efe630679c78fc55bc4b1b04f5a662481a3bb7686b74ddbb5a69643dc61bab02a015b0dfc9b33bd24ec87fa5d45954e28f232e17d2d744d6b0acf206d7bce84fb44ba3db90aacab1f765e742bc66bec1db5ea4cd5208a6b2ba2b0e32e8539c664857fd2de55295885f9e312fc8d25cfa935797558d37cf451ca979a790492f6d1b9cf225c01b4dcd365f52404d1a1a4a27f9a363ec87a4d9b50fba0f174a0205985cef75196c97960d8f837d5751e8e95694ec033496bb90c6f95f6a28 0x7ce615f3ec143ff98af6a3329cab7387e342928916ab44388d7e3fdd4e7062dd587eeef2dd1a035e067613b2ea43b9db51bc723b98a9c8e619a1701b6fec33a75b81d0ca57ac584ca9f82169541e551f59dc3313ec5560f66ded03f0a15be1d3f71e8c80937379fa48feadfd1e1786a67242f0e19552504978caa1a3d9563bd6f889ea2ca5057e26a842e2823edcd8db590f572330501c326a21dd4d6537f427b81c4be301c6291cb481e4b55af749a85649194d44be62271f577e7ca706b3c9ddb5649320bdd01eaeb564cf273202fad908b926d6c659a591ab05de2bdc1e0b5e87b094217e2369238840cf924df729e94ac7c1b5c8072ee67ee4259774768a949cb55cb50fcc838f45abec469fecd0218033932ed968159bfb4557f7586ffa890a7b4 (by decide +kernel))))
            (singleOK 258 (check_ok 258 607 67 0x4ffc57b04aebb18f676e3b8c1e6366df462610da79f60eae206cbf35bb3ad5ad3825dda5eee4160c0736274a2b2167c0149914c60da62548aaf759a8ee132fd8cf8e8526ec34ce1dbde8517490a76864e0b873fdc141579928fb247f9fd50c4c698cb48f26180945b36abe5a520381ab1a0ecad78c3bfb7f012b73585b9488e772634554c6aa7343a5e0d22df1eb85fa759061fe48bfca166ce94d5d9a4dd3b018cb8ce0c414e425bf39d78c4142554038b084c120187f2bafff8cfc85f973b1c02060ab08d18c2d9800ac92dc2031bee45c5221a8d715f69a0b394a264e4b7f95baa0d5f00cd163679a7922ea5ec6ccdac0f24a3efaa56dc523ec51e4ff93a319bc6094ca492772830a67782e63c0f6b3d3a89d1c2476b1095a2204fa31f080068b65029a900ed29874c 0x3e0ce410004ba5788abdee4e183ff0201ab5d46a4f47dd3a2acf3a712cad5401d65c66e48ec2ecab02b747f165acd36a91fecf24cdf58237babac7886eacda7b8fc245376f4e088c185edd88f52febaa5b5a68f268b7739f4e41a6771f06d7e641d1a1de8404d660459f9690cd4a3af045a24d0a8ae591d78c8df0fb5ade272570770bf485c1754ad47690f99e3e926ac2f98bcdb5300375de85f470822094542f22984a1a28c5200931ec9a5f68c855a1f83ccbeb768d5669b56f9759b31f5c02c0d1c32e114aa107258c7944b31179b91b8af2d9fa4a9d52a8ff79060d13cdadd1fd7a41d72f9997d6484811178e40292054e8b22779c1764daef34a37c0c9523b36e34b77774162bddb6599db437cbdf790e0e21244c4fa99cba05441ce2795add64615286c364743 (by decide +kernel))))
          (@joinOK 259 259 260
            (singleOK 259 (check_ok 259 547 67 0x12e823087a6f4f699ca0b5c7a576ac04f6ef4fbb55b6f5c948cdb79291dc1f0f497ea2bdab08e25009a85aa4715b42ef9644309fde67d511e6fdcc7fd9150100d84cfa4138ba5a6674a7c6f407d40144597aa72d6644fba120e7803e8dc513f36757b7e557c03576ebb4fcfa6090aef7215eb7ad87c2fddfb8f215f608ec572d33cd645531c76c1d126769cf066f4acbf8cf4aec5b5f1d970919eed0a421ba84f6d65edb50a1a0bd39e1e8c81ee5b796aa2a63687aa3c668ab5cc0e7bda171ef89d10c79bd64295d95a88884a633c8900620abb9dd88f5e3d4afaef6577032864e3a841d9a265525f3b6aa66840bd99efc1734b8cb406370ef5c98bfa82b294345922356929131befcf3ef58219c62bccc607661a0dd9bd52e1f5fc9c06993968b1415b3360da2 0x80b8d604592962719cfd1c5417f53e2d363d81b27790229dbce19919a4ce995952e9ca4fb13b05e89d1412baff9fb4561001e2867a625cf6e3c12e39048d81ff6a9d45db52fe95110951e7b890d7adbac64e88d191bcff56ba1dba659dcf11d835464519e38b3285f26a5d206bcef84690778f016037f8b57b69cd12f179faf1a22d3917b7b3b524538e3b3434e485ac04a495ccf9ac54302c0ef43cbb1a13cf283c0462be21d4c016e8731957a2ffc8490cd99fa08dee3ff201fc6e86d24423f8a2e5e1eb253b56d2dfd80c8bdd2137033d3984df17f4f9f31890c178ea8c235eb80e1f1606742969d1aa6d579e5a8043ac1e34cfb3f5bbef2d492a73035333f2ccf006778f3a4a264403e3834a9a0d90eacbdf2051992c66cc7a968cc12342a01852ff13647 (by decide +kernel)))
            (singleOK 260 (check_ok 260 977 70 0x6998cc18ed6fd4cac68dda579e3c1319ed6449903c66b4fce2efe6f84a9071ba9ea29eb1b9c55dce869acedd0c13e295846d674f2600dcf90b93a278f5ed4d102be65491e28fb8848607adbc5267f6bbf90094ec23b46e45741e944f45261cd74b44b3cdc47ac23da52d40a63ca4f965b8887822e31366f37cf550f49352f1d64ff1ef72db19a6e1c65d1d106b4bc1e6e13749cacfca5536b5db81793fe3af4ca384b9fa435af7043c8d97b5e7a98d804c19e78cb322373f89aced60e43ec270bf8a04bf1769a3d9a5191bea986989a225bcceed5598f6bc4c82a4e2656f1923b12aeb3f86001b5d60b839d41d6f6406b689a0fe917f00e8a4250e3df8ae1ef32cca7940383d9499e4262d687f97b489ee1c6bc0e043979c309ccf81e9a26c62cad467c78cffb8d9f3593cfcf345e6e4a8809235eea7c194dcea67835e62cd2967ca44 0x4a11b5375eae1f109436114ee71b342bde834520b1273a36e2449d056ea389f47ac9d39dcb362ccb7c3999a0df43efcea18f3ff960efedf5262738f88adc31dd8d53638802855ea038989efbb99049663bcb811ad75a02fe3c56fdad406360116c283b8c4014c0e2bc319f7e043d293c2f1e9295b1a39598fc7c532ef1efebea109ea19b263a64c314d11a3337ea09fa5e89d9bfb2882cf594025a9e5cab8d48235c7f34573c15b939e426c345e13d5beb0923be742e8e8b3866d17d84c72313421659fc5f9dae400cef1ee4983ce0419fcf790f6cc1acb7ca5f8693c471ee629ba5cc0ef743c5009b9eed7f60568173d143bbb89463ea8749b49eab431f5a5e9b0a382ec2ebd916f8cde8f1849ababaaff7220b93c387499102b8662efc44acf726998a8f7ba0a3108dba9aa614a7542ee53943acfc19b32d9bc70e81aeb9ef942115 (by decide +kernel)))))
        (@joinOK 261 262 264
          (@joinOK 261 261 262
            (singleOK 261 (check_ok 261 2 34 0x3522fb386a45f670d48bece1a917d9c3670d48bece1a917da917d9c3670d7daadb 0xbf603227dc3a812bc9795ff87b70f474bc072b2acac5a73697c7afefda07bb160 (by decide +kernel)))
            (singleOK 262 (check_ok 262 3527 77 0xd9f22221cf45e2b69dcf331e596deaf09eed21c9f41237499ad18ae212ed1ddeeec04b36a8f25a4376baa0e88a1db2509d80120f37f891c7ddc77624cc7266468093083dd5f0da6782bd1f876e3125a453ff86481da8ea0ae4e514abb45bd7d718a9ca2c4580490e0f3b525166aa8a1f65780acf93aa4403dae06df33ce8f8aa3105c2e0e577a4fa8ba4fc9df41f1472e4a69fca3f433b232580a1709d6ecd8f9a68291dca59c68a631758502266dad1a529a9e5a79778af7ceef80e6d90792ae55ee56bb3539430e698713300b29e71291668b9a66dd588129c44c95b27987db306e5cf14bb86b724242548812fdd4a13a68ad67e727d362558bad593125dd2034548cde02d93a0abe478a0e6849f6be122ccc9b1a8a1f95ad6a350e1f05bf0b83d615ab4d109f12f5135ff0b305f036de3e8a1813e0b9598351dfbbd665d5332be8d0e9fc1bdd6c638aa19d12a34751b606e0accec0f140fb7951bbf32fab1f23ad8261894fca9d475ca858cfa3d9f709ad38b19aef17112f57ac9b9bf9774f39c 0xab332b7e48422c63bd06e5abc434d2e575825bf10e9ec2582173fcf21c646347bf05149d9f1529cbb9c871a5529981897031b969ce5684d8ba180616472ed9e688c05f0b0538b42bb8a5b85b49644193ecacc4b158a0343a4cbf74e93f40a82e7500cc294d3ad8117627d6af2c2ac31999bc1303df5d31877a07aa9b10c796c09e0b3400762592a7819e35944b2dc84d144c4ae806d881e8d0a487875c5efa7ac0ad1c629c98fe7ea1ccd561ae270f6bf2ab4299c84a40d97a0cba8269ce66bd6d35e1671ca6bb480e7edb41b7fe99a64e6dd649099a93be9ffe07b41f30534bf48c95cff94c4582646d301c47e4798acbad5e3e33cf353ca6a27644b1b3831ab11c92a0bccca9501cd62f9df5d5d0bca83bb159a6580b71fa824e4dbcde9d31aaf17b8f0b216113974c1acd8cb7d3b2c03b686a84a0cae689b13cce4c224875afa36b98304bf234de9a012fc1fbb978db03f766ad8f6ef4899cdc96b4409c6bafc9b429e024d6917e9532efc1b6004d8ad4b4a05be9dcefbda9149b4d1cab5e5331 (by decide +kernel))))
          (@joinOK 263 263 264
            (singleOK 263 (check_ok 263 1493 72 0x3ac4ae32f81b6ccfd1fd7ceb204ce9448df4d8e762754a2e2f696cd7585381dcfb4e241d5e2fbd0ebd38b81cde11c162e9b8f42ee81f831467b23172c92733a1345926a44b1bfd122c96a40325b7d0f634b8eeaef71234f462c8c27ba39794cac69d26132e8c55d1ced201f72bad6d2bd836058a177321eb40ab4d9cb510e59ea7cf82da0b0ab37e6785264245e05f60e1037ec8020d4f62967dc1b27493b9c50dba1943628263aca9c50c15f1b068297fe2bf4f5859662e1d746b7d6eda62435c9baf40e9ead71b24cbd21af4aa6e23a8f96ac105b790524f6b99a50def6c29fb141333bfb9e36c439905d7307790b561458a8e7ed75afec5b90ab3fbb47e822471c462e73c7510a3613d91a9cdac6f16c2cf268f09f5c4cba8975c4c7ab3af773898d5fb693f1f665fdc4ab918fa2734ab2c35c076e527ce132072bdb2203e21b36fc4d4e04efbd41f10f8190f80dd175c90fc4813113553a67d 0xb8da25d5eb0ee9fb0c2f975b0b5772a43c037bbfb254f7bad0efdb51947b3b560afa1f3e472f19e2fe4446421396cd8f603daa4806f6dfeb5c3474345a14f23f06546ee45cabeeb581537cb1f90af5771de6b2fe5394d6bcf8377941635190c627c3d7c742be5f7b58bb025546159ea107794850e916a06255baaa14582837dd5275db11154aee8dbf6eb08267124f804e0a0aeb6c923bb34bb75b50570afaedfc333c3ba168344a62d634c5c1bea85c1ca033a162283840b52fbddbd1b30b8b707641815e20f98ae88ad5f1d46c454bd256ee8f075a73b3acc120b996a1281306a1a05fd546634282871a3bca815affdde9eec5a711cd8d37e486d139873abe648d2d756588298c49ea5d1d24261a556b1cc71c7c96c53e6bc607c12b3f9812958724916d0d19caae5a419277d9cbb4026672e264d9f2964755e4f7efccaff7796e4095e52f6dc724418f36a5f784df32a21127432ba8311b23b (by decide +kernel)))
            (singleOK 264 (check_ok 264 1229 71 0x45c62e458035cbf3a7fe56f40ee4e7a3f84106dddf69ee30929ed41169237c6921e56e85f8b3043794b1c001bdb74a13b14cf1ad597cbec0692a57e6b9270d74a4400f88754fafd2657ddcfff36ca83c116f98778242cc770ed7fe8fc84f64d5e067e2dbdea34fb9a9384fc4f094e2e5f09e00b400e2750adfeb9c61078c45d6fd60fdbd6e91668d325f72bf48c891a17faf9a71701b6ba4ac2171f1b1b4c339d1347566a6baff7a2f70216d49b908e59a0faa293c4d8bc4f145cd1594d41a9fd924d138f57b86cee4da08001bd55ba969b399718ecbee44ff2ea1b17b1399890f13ba62631891fffefb90b68df7c671a82ac9d224168d1061496517dd8c9a768241d781fe2366d9e0057bf0de743a62143db3eb37968532695699286a5556934c7b04e2d764bf26454d6480c28488c039bd78fb9a9b70a187d1189fbc89430ae2affad5f4e646e07978c9ac11284503db9a83 0x9162a4881dd473d449c0c853f48751fd0da30e5cb927d9d60b5c985087f1b649c63b144c0bacffd241b4b5695d567c8c37edb05723c0fc8d6f29f65037d0e01aa057fcea8be88593025e5c23a9d4de42113c6c621118403ec51717ffdb8d5c7c1feb7c3a915918e8ec5b1cd23287e85d5b5ec9b15cd2c2f678cfcd8f5c67081dbfd1ed1ca431f46563cb9a9885b68d468f68a89010e04b9222d3b87db2f409b4723c402a39cdae465d1805d47550772f30dda3b2416edf88d0a5550fa9307b8bf5029057d5d6f296c463f7eddd31be588cb98dac5ad08c06f5dfa706d960dadb520910fd4c0765e06cebf0a35dfa54e8b7ddbdf9c2e67cbd531608cf888b3d00a8d23044bb9bd667fe6819f020abc247714946449b2b79aa8335e94135e46a271cd9dd815d872589104e2b5b5e9c3fbd36580ed5d74d894e7ace596817fcf2a872aad932942ba700d6f9cdb1af6907bd99bfd (by decide +kernel))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem blk265to301 : SpanOK 265 301 :=
  (@joinOK 265 283 301
    (@joinOK 265 274 283
      (@joinOK 265 269 274
        (@joinOK 265 267 269
          (@joinOK 265 266 267
            (@joinOK 265 265 266
              (singleOK 265 (check_ok 265 421 65 0x5d6f1ec52f4b40eaf9731f378171c4b28f7a7c37965163df342b7373a864a849c18c85fbec45550bbe1ec5179ff0a4c056495135119d8f0551bc39fa2aad2b408f68e3c501f5719a2db13e9af15768c547dd7c636d965a5b5e46157bb2068d7b7ad755cc936aa5d34a7e6f0aef0ea7ce270d9092229a9c8503d921c189e2ab1b8feab729c58a1b03af8cc76d4f98d122b769ac181a30242552a178ca459945836b6253cd24ac4ad6cf91c568cce1443cc4a8e86028b1dacd3ee942a4fe393fad8c63a2a8fda2271c8e166ae41bdf812f92b8ac5e2c4f88bcb339168492e210f47a541fa0b26cce78a11d848c0a9a77d474b256019f046778d5a65a72722711ef86b5aaa3392504eb4020770efe9bc40d87809b7eff87b4449eb3e5b6b46efce806 0x3e0c70059ba92176af3b405104f9f0aae671dfcf31e440c1aedfc20dd786769eea045e247cbff56ec441c737c1883e66c2efbaecdb44d1824f9144c459d177c7c3fe2c3fda5f172fc5ec0fa78a9475a05c0fb300f73a0a5f60d58f9566238c5301bf7130c8c7730c61c145732c566ca5e13411a9375d84a99ddf0503423edb4ad6be623b4f716ef47d1c4c2b8aff127c34b206fb3930507334986ee91b477127227b9141fd1e9d36196c48e699f71d2039b78eb4fd38921fa53fdba4ea06757a7ede56a47972b94ff7aa6990c60543eb284173d899c71a34ff9bc9899bb054be8605adcea438c16ec31c73f96e6c0551e5b5f2be7682137c044060ed6712cf6f0d38080c0381b0ffc63de35de8d0c5b7335f7596410c848c78fb9d748ac7f0d50f (by decide +kernel)))
              (singleOK 266 (check_ok 266 2579 76 0x6d24c9c35fb64e39593538f8133225a48c324d69bbbcd6f6f1f6eb6d0a8174becd2c3eea291319931ca98e0973dc2a870a77bb6096f383625ab70cdf629e37faec234b1029683726ceeb952298e55e972b493f8ca353ee1bbbdf3591d6906394987617e195ae733e58b34881ed2892ea1b3df6844db1955169fef0c45b31abdfccebae690675ef03611c8623aa594fe7a43d37e3c72e451f26e483861d651a5972114b2cdee68f4da95001fd312279ee0a11ab6aff45b6c98d6d249990943af582c68cc3d4c856056fc2e6515758f8fced8a46557a0a0534740e46702984742b8fbb60c8b7e94481e5a9dda8f331980880408a368e4df67bda3775105ea8154964fbc2b60aeeaf3b1750a838b7f01fe7ce44cbbfbc74513339db71a90a128548d7d3ce34188d1988da522d56cd742698f1cbc1a936c7728134053fbbe1b865b95ef9829bc56cfc40ae3b512b040150a740129acf0cda8e38f67ee2353a440a726d51810a7fd6ecb926555eadc9c138ad4eecc0bae1bb27b05a 0x54728900b8ef22c52a7803ddffddd6b8d6031ca5104016a16e1aa8ec84fafd9b07356529972f4f3a26ce73c7a93eb0e00eb7b32def7ef3320c86f842dfeb8e1e64cad83fb2aa1661d8920f82a4b4ef0d0dc8a198470ffc8d050795f1ba8e6518d673a2deed1345cfad1b6a0b4b02c32ee0276c840871df6cb5715ce1ddfe209fa6ba839f3a5d909a3108736c4b5505f482614efb3c890ebc8c46ba11d0114431313165e58aa7aafce3ac57f0720399454b4735278bb2a74db781d907a671da612f7ba50785e715ce1f6500c4e56e3518590112d95a65b77f34a3205fde69a95da1744b436513e19b877a17ac8bd4ae07c08da5e61f4db20d415826c9bd53810dbb837f4fdd99bf54c094898985050da6aba33432f35929edc809f6a31dc4706e948ba262eefe15dbefd48d3864b3419a0ddb5a532732cab3816a7b59bc255639e831fe3cfac1ddf31d71be8d138660ded6aadb4e438f8923ef486de15274b02920b16dffa9bd78bea60713b71b0c3d4a104177cf268d0f8fd2 (by decide +kernel))))
            (singleOK 267 (check_ok 267 659 68 0x1ff395b72d4bb710be60ca07afd8265451ecf9fac1a0f71592acd0d2af2624d1313417b048c6bb9b121acb5119b506135651d64ae2169392a96b0e0662ba889812ed5baa90aa42eef4fe80a2215c1638d1a1257de9776c5c41b6459d1c0c7e9241715312c879167fa46fdacb9c8cccf1de7de35d9cdd4e0d5363e2fcea3a41bcc7eea04de4308c342f92e9138b8eb8d1d77e1de6b88861e33bb09e5ee29944881980d4890b1d13217a7c2e88213a14325e1f5310e4dbafcb8a399b453908ad5628cff2a99bb1b3fbeb94f30d90b3acb553d57fb7b49e6aef059dae2f7921110e846b79ec2477bf6be427fc570d0f9bbb81667d90b1685d38b16dc23eca94b8a657852f37d831c8328b42c5f5845be9eb5632fab55c970e338f3f381750556d0a275ecce7cbbe7a01a24328cbeacdd8eba28f7442ecf7ac94d5 0x1249b2e7732b75d672d690639d08331f044e9366d9dae1ea0808df8af92f4e702207505a66682abbd788ad6f913ac1b24c873b7e7d41e5246dc4099a6e219d2b7db657c55ffc9598a78afe717e0a83b1863cad8621b7a30a664c6f0a4815ab9b56542c28a2223e9f098635288225ef8f9f06325821c5a8d228bf2e38cb292e6616727ccb0462c8847ca7ededc66bc7bb24733cd7b13197fe871569f263e4316575418daab7daf7d4511eb5d92c398978f4f3f439dc2c8a8516c566dee4241c9968cc169ba4351ea90d2848e765ba457b3813ae357ea240ec79803627caa0d240bfb6b12f12a5422f291738c9dd35f461ccbfa49ba0c5f2a740ad5f5254892e138bb8eef406ea2f4e4795b20835a5726f885aecf4a6995a039963b5a517c664250532c3e94f1c512b3f4462ad12ad5b8e22261ec927b047ce0a (by decide +kernel))))
          (@joinOK 268 268 269
            (singleOK 268 (check_ok 268 1447 72 0x3851ba111fee16cec360e41371d869afd0e82fda7c18717f38c0761e5dfdedf27bc847f6f96fdff4a103fcd6b3851ac8eb01f3473c8d96f94d2a5ea8f3f874f987600946c1f20e95131be4e57cef05ca23acfa7284ef2edbb9e80f7c86a4e3b51f9bab6eef71e8198ad73e31624e56b002cc3cf9a074831484bfc227442c75f8e1eb307ce5bb4b577e858ca2c48d1873b5d9affddf6b7b0f1c904c9c09fa284d97332bc06f7f909952e69c0f5c7d9042db22c7e9b37a4e772a166cb88c85431502dc61acf1f403ba9a8f56d2bc9f3b87db4ef753501f27e717d666bb0424816d210b7735a0741fed6481fec2f6da11a69b9d8b4861bfaf9d2def18f7276424f1735155093dc8d9a40e15a083af9f15eaa98d0cc3c2813f08c5a05f411d48376357a8c90d9f7384faff432bab540f874f9cdf299e55c3ee314b0d2687f35c995b97b25dc16d19d62dfa8fa507d5751ae9ef1ba0de5d605d46e3ee1389fb4532af 0x1d97c8369d4b27956a4c817d084fb452a94c746594ad60081ae108d7d3b6ff97515c0ed640b79c0fe89400b988b5a23dc4944c65fb7b423fb2c112f311b2f26ca8deb97b4c0e63b32ba3dd42d0f23a2d363c973bf298a6a1df160da4df256438056d6d181bb245b511870e62b09ba7f123bbbd197d3d9e8b7177a9010d7ecd7b3fd7ad277ae15e55cac32c58a1be27e7effb5e6c45a69b529c06dc329f51c5380dbaec98d24e27c44a2d480a718dbee2fe526a7ce50ff40af59e2d18fc15f0a88f9c776e6a5a6b1f47dac92592759bff3bf3aa523596d64760b427b79a902e908fa98ecc6ab3ddadbe7bfeb2d1adff2b797bad548a1322e6998aff35e88d7cddc1d278f2dfea160cf0d1ae5f53684c17d7c82e964bfeb408479b9b8dd01111fb44556afa295891ed16c9df0c88496d8434ef0c4abaf18eb627cb7985fd31585e04d2852f90dd3f3a804947fb5064f18c247923433fcddfb232b285580f05ff9 (by decide +kernel)))
            (singleOK 269 (check_ok 269 5171 80 0xac49ca418aca13d37c0f7c8197528f233cc160374353f137316dc359e6bf3f316fbb459a05563085a7e17eb14ef442b743f714b2a32722b8c9ae41da59ba366bc9d6ed6751d3ec9984315add933469101e2609f0313c39a1d63a7e2a5680707facb6a8c9067b5cce8680073cddbc670447c1c686a80e1c4b697ab94fe1f6dca75a3fe69f11231af24dd13ced12e4d9d57728d7753de7b4e889d4c17e898294dcf24e793298f39b8961623cefda63aea0c12518f154e883c42a1c92830027a21fd84b532b91f15d2111f658191c4925d1d685f652f6f3451590a38f51e50c57c7dd5bca6614ead8b0f9230d02542e1bcd9387050de727e0db6bb54024836a9658b26c1ece480ae1cf1348330a92f3bf63a33f5098df6cd999c7db856c724416e83afa09d901bae0d05984376e010a9ae57cb49952fa1c6d1e3d472fa9a81b5527dead810e7a1741dce7a7ac5818cafbf64188691d29c6c96d0739fbace0042e5c3c875163e4ea67e9cf0f9065de7d5f95729b9449dc94974c37fd133ed9839ae596ffa8651870d076b73598f7454c43827b1efecd9307ced8ac7401a01eb6a0 0x172dc15d4e1cc99c2eb913d4cbc2b9cc831892506bac0441eaddc4081809fdbd15f8d75ee111a94e8e4ce85a4dadfb6a3ed0809be80fad219e07d6c6949ced27ab61d0378429bb60c1d514851bfd032ca6e124101ea3ecd6547c3819126c6acdff575dce2d8ba12e2f889c9e5b2a2334f2e10ec9e6267eb9ae26d43f6d697df426971b84a5778c1b9ead92a542899d9b3a719c28883691baa2625474bc3d3e4517809d7aeb7d6722a89cc3db1764161802365ad70edbcb0c3b05c12b5609a37f07973c15f4ebaf4b1400d11523d3409147fbd4c57a643489540069b0bb943d530f6440f4ab391a8eab39064f1b2ff2e6494af707fe01865845d0e952ee49e50f115f12414f94c5492cd1016ad47a8060a689eb52f762fb5d5cc4870d7527f96d5a03a1684be4cdfd7139603a6439bd1294cd81caccbc67ef59c49414e7d8922b324b6a1a3ea48f00ae417595010a8ee2886785fd4155c77bb58daad27085f5d97b3c4d92d6dbe9b92444a70e24bdb429fb88fc1dcbb103ad58bad4aea559f1def5275f7a756e554675c44a4fc7ba67e6e862a6851707bc73d5683c35acbaf7 (by decide +kernel)))))
        (@joinOK 270 272 274
          (@joinOK 270 271 272
            (@joinOK 270 270 271
              (singleOK 270 (check_ok 270 2 34 0x7f86d555995b7776976d8d8e8db6b6b136a2a47d24510a628a513a513a513a2810fb 0x2bb56a26d27c98e8cb1df47d05db8144da4255147bb34b7e15c54b2996adb6787e30 (by decide +kernel)))
              (singleOK 271 (check_ok 271 353 64 0x4e0884c6a224f1534d96919f67a2fa8140cd8b84eca326273bee3f41e95c1c7c12f7d231c2294f0ff6fef93d519c03852b8c62b5dfc80e46a0a14745948fc23412ddc50df6fb52216c3fc2be155ea3a4d5e91ce0b8f205c1ee1047077fd37b40953a04f493034d934ca7c7ce1524e37dc5f23b15593bd5e5aa3aaa73aec26ccf0cb5f5bb67dd122141290ca839b229678f3d0c6dfec47a3b3faa35ab0896a42ef934d299bb034dff5268ee61db928fd92012658142cb9614cecbf28c1c202191f04b90cde85c8e43c89471a8cdcb7cf62a4e4b35c9d914e14e46ee3eecb8384d551480e19edbc32d1e5de5043a180438b24777c1b34ee34091a8713fcd84c8c0417a504aeacfb1b5fd37bf15819e8f71b9e29ebb71b06fa802c5a2212576e5 0x1fb002533677f5a2d456cb5d717cb86380be5c432ae0a67e2150b03033ea582d07dad874125efd29d474a1fbeff9de4d42979b6eeeb4dc5fb0c89dfc6c23bd30313a2c66aa5b88691a8a336732a23a5cec89a0295ab87f8618f32cb95897c48c9cdb2df0976efebd888959a94733c15a607f1ab3bd20a7d99d12acd5f50d06e9b124b689cfe5935a6ea8e42266863c28bfca700bf533a1aede2d02d612c48728a32f15e88b158000e0cf348b31dac17769d5ee0bf4c6317e8f7bf53e115ffb8e48258a71c7e9399896528fb201811bfea67586ff3599a368aaf914ec9b469274e1ad1aef561b64953bbe7d28be4fca1060c7acd6090011aa448782a15161089f3ce5920e31b0ac9d69b06e657ab12e2d3a6a1575d6a502dd59daa12bdfeda8 (by decide +kernel))))
            (singleOK 272 (check_ok 272 577 67 0xc5865f8b1436e0ba6f209bd510f3d19281074fbc35f1a97d7191ee9b4de2f50546a10c6d4b4711abea103ab18d57233c7296955cde0b0d493231d20098d34010785de2ce9143478b41d82f868c5181f83b8f0252cfc1bf7e75f8af2bb36b09a96e205670f41931fef7f44e31d36a43a63206ba0e9e85fd71c48a7de8330e0e2467a98aa11e1d785a9f1bc96ff2da77e4d9b80e0be3329df4cfc657ff63e1d76547b5202d1bd60f6d52336423d0c9d6c2d311be20a2d7d370de5a5bac733f54353aa516a9adccf4e58d84ac776de5db1fc1c8fdf31134996c057210819a3fb8ecd1646b625af7360f3ad7702ad82ae9516a6995028dc74d481f3614c91b9e71fa06d4825f3ab7b7bb479f49a2a3e6e8ee148d4977c7a9cdf684a491632deb7655daa4e3451d68a3fcd009d910ed1dad44b2f2ff7d429a5031 0x55aa13ac2ef0e9ff4c8ad7ec30d69b52653db65122ae229b00469560e69281f1e763b8e3d0b0184965a6d2bdf11f42df451f7c29916e0f5d3e1876de423cf43a5d6cb256c8717ac1973518c6147a00f9acc1dbdce1d945d42579647abdf52cfc1fcf3858d7fd06aa9dbd99cf842d44910a88ce88a49297d77c6216a75ba501b5f8d070fc9f1a7cb95de781e0b9b6ed856a71ae0fc25965118ba3c435f82ad84ce04686c67ec2b73e6f6dc598979790a18406e06f2c4a2c47d4cfe75702780fb6293bf9b356eb09eff72b203ddabfd23f1e92e2fc71123a9b2203c7fc3363ba40c3a302046472a13acd81135c285f10024544c6e7803a2ffac9d0253fa2ebbfe9a55e1e2a9d1dfc2faa1a2be010cbbce21a7ea9b2df53a885728452c79fc1adc79b38364745c9bf48bd131a09517a96dc9841b10643a80ef (by decide +kernel))))
          (@joinOK 273 273 274
            (singleOK 273 (check_ok 273 2 34 0x3fc3555533522222d22fafae2fb3b3b073ba792a793a6845a853bf5c7f45a760f235a 0x19f1d0503a9ed21601d1202dd9d0bd70e7c2a00c6da625566d901b84e9773b997d5 (by decide +kernel)))
            (singleOK 274 (check_ok 274 353 64 0xa39b46ba910c1be7238404498da2d5e475b164210f82578943060e3d0bc89cd4d480477f4d536fb5ef0f964c540900ce5dd45d886d21ffa9faef213609a3f7035b857c4159bfcb2e53afc6b80c3f3093ecfbe5a0144691377a6a41d99f2347f65114196d86451c47cd5f47269a509249bf0032a5dbbd99a9c91328c85de169c743c92351627c9a42ce8ae2f951a77d9a89558e5a0ad2965ae6c0bbf04ddffccac1e17115f6d3ce19e7547e70d2dc9bd7b5c799970e587b7ddad7e8a02ef656c4e329799a54f1f11586208ec145265b10bd73f41aaf02ed375a917bb0209fe320acc1874039d999591885b2f8e0c716ac5f9747013ef2fad17c082db357f157930cb7c17c89c24f42eee027bf7b9852cbce0de4bea0ae4ba11c119dd99c42d6ab3133 0x6ffd90861ae6c1d4d5da5ed809cf2203abef18a4fd67ffbcac1e2dd720b5386d9f40c0941d5912599242b0bc635a50dde9ef3340984b5a40f3def95e1eb29430d982dc833c033a811fb35da26af19e84d2acfbe40988c1a58ebf7afdfb702f2a6a3585250f8af2d28b6b8131e69390c6d43b8fbcb8afc32ea693fffc0cf1bfdb0ee0f92af6cb902b267bbdfe74c68c94f996bd334af3d21e12d038f745e93fc31919dce72e908d2daa7a60160b144b2e5829e5c456b2a6e2a9091590d3061b8cfcf4de60cba2c5483b92246db8de08e6ace21b41b5ae2223b66bff5e41efc607c563c92a44baf4961cd67b123b2bbb96655977cd574fdefe9adc4080eac67d42ff93173462705b59f5e32badee86669f83a5685056781f9a97421715526d23cf09ee (by decide +kernel))))))
      (@joinOK 275 279 283
        (@joinOK 275 277 279
          (@joinOK 275 276 277
            (@joinOK 275 275 276
              (singleOK 275 (check_ok 275 2699 76 0xb0748d136f2b7e98154bca59eeb1d61e60d8478ddc8cac63f04b0549628fcdaf8ae472120bf853c98258e392f778494ecc092b1e621fd6889d764047c80b1be00dd3349a69157729028af2d71af07b996577024f164c10ee3ebca63871c74478c10fb53ba4f4ffdf2e9234eaf2a5b0e3edb7bb16a4e6e547ed2fd0ded13cc3fef57698acf4fedd62b0600d2247ce56d4e3854ba23f17cc1f75957b4a827a988de2871b6a989cde856316127bcd8384760ff056f8674fa2e23efb1d14a9ad0033baec618c90f093b9a1b64212b9c324e3eacb2aa9d6b98e9fe912491c343bd5e3f903c3af672c51b00af7aa94959d6a99ca8aff4e2a4664c0c72daad77bc3110bf0ba0a7d9b1096521ab812f50c6b5e0065aa2413c1d10e061e0af4d3631896ea54819577c48767cedc401c1198dff9b1ff1bf4e68f90aa148d93f962a12e9f9d6d5d89e0692700933141f19d70181f4dd324bcf30ab47d5af8d335b0103511f3743ad5915737787b6a9f8e8536aab77c405c03b9baf4eab7132bed2a6bb6295a357002680f55ce88 0xadd501e21187c1dd76d173fa737b314f7d5db0519df2fc6a7f314eb6d695e97c2d19ba19b348a5b9a40293ac2dcc74101bce63e8ffc5af7acc1f32a2e4a27bed17f02496a21c67714ac56f9f3f83591637772ae4fd405eb1c14f12b7dbe9129fd0b66754bf42bc2c5987b06868b01ce873cfae67d7226eaf139fb9fd9615dedfbe88116a77d4315e5d24aa1c67d249807f88107ca233b16ffca01edd7d65c4e8f89889e48a5595e36e488a958898a9d99d2691c28c5e98bd06a895e7ccb95483a3c0d2c1f48928fa0262c431790da289292414f1323c52cd60e2b7b3bb0fdd67df89dd70487aaadae86bf8526c99ae776a0a52a1560c3c41e81cbcd329691568f8e039a7d9b4cf338e9338610d7fd89181d6883dd5d3b4c403441bc235a83b8ea407d130a4a0841821a2fdd7e881efd957f4c4f78b06e2c0859ffe23bc99b7d783e0d497b5eb189dcb5a58bb9e9d5208086ddeefea172f9e4ed8d2cf5349f457c764c5e699cc64a57471d53f967d090322585389c2461f505b807634d018c05b6d9d8cb3e4fe956 (by decide +kernel)))
              (singleOK 276 (check_ok 276 2221 75 0x22fff4ef1cbc7e68a355fc4c95e0ee9f5c8fbcb902b561d8234dc3de2c7b6bacfbd673b26ac1475a25d96095f69618587e650ca40f1d64edd745c1bf991e8a685e1facf1423c9ef404f9eced306052bfaf5c6d7ef4134b051286de3c93c7240894672b137548f7f5d916ae85594a1d9b82c68a141023e8304a1daa686f3a3bf9149cca6393e751e688c3808dd5cf880629bf7f999a4e60d63cb6a336cd09f06661b082bea1dcdfae6d3982fe5886e0cbfe9774e05deace060d0d5f8661bc449439f72ec0051886fd1d827c195cc72c63ba3e2f5e524f172b1c0e49b2be51abbcbd0c9750fb38a6fc7f6aaf61f5660abc030ee6e54681d384775e445ce89906436bd4a13e55f8b8291b868a3522b550c9a9af4686250ce83d4cf419c1749475b2fdf64c31d81ce51fe2a0cd4cafa771c318d1a92ee6f435842e0c7bad7800f479490ba25f0174f7a25014c580097f473fdfd80b099fdb59ce41874a4f79e3bf504f221554875954d75d2d013bd1e38346696c226627c882e1363b47c65ae7e5e0 0x82243321d104753d4952950f3fa68f25c64b899bdcb7ff2a947d880952c34de137a6831deeec2b654704909680e58409ec247f1cc320ec2b763911d581d8037751a3529026a4078c17356ed602106d4532952d10a82d326a23fc12959785350cffcfbb35ad920b84b7c8e57722a3db12eed51ec4ba19634226ffbb9ce3686563ac06ee27a2cb4793dcc0cb434ec94adeb91b96b83cb5099f803cbc715ec465c42fa4825d6064205edbaa602516cc7b05b98ceb73d17f9cb836376fd74d7f5282625c24bec3fbc03260d7e61ce3e71ef95f6ca65967c6135b92fedc59a281f8c24e0975c25d05ef210edd2843845fcaf538272d47d6a3aa59e5a2f920b4274dc102d6c741d5b957d543ca6691f996cd20608dde1e5a39ab6083c32ccf708af67629319d21fa0d8d84b5a14c2bd9b028a2b441797b58131caeb98760cc8c0267fc704db8c712d9d8768282fb537339ff345d287549f4375057ff6b93667a3620ebfbd076d43db49316a6e9f466d1bc4ad53408ea1d8d49a146dd8087b86a57823 (by decide +kernel))))
            (singleOK 277 (check_ok 277 3079 77 0x5c1050296acb4d4ae0587d051bfcb16637d9cb125a51c1e437b68563b815d1baa1526e7f2bb5d5b5a1bd7978c10cddf1d66fce1693c8ff34690a3375d9835a959209843201f01fed1e6197e06236d705d9081c553082384e541e8582b51a0876386c0d6271c0a8c5995b7a2fd8ccb043a05b32d9fcf86be9d3dd2fba145edf2dc02e7bf0fc7165fb8f6f511415389b42b101badfa7323c0aafb9e3e62b7df67a96f1b6be0e3a60a41fa5812ee9781f235615f94ab6c252b4cd0bf4d0c2a1ea021a0f4614c0845e45e870145ff4bca2d4fe65331f7634edb617375cc5f2a4fd65066d1268ed51015a31e2ba3d62132b87be6ddc419254e657030e3d58a8bbf109fef0dd775ae5f8e629c7246d23df2b41e402f33c0f205fb035774c961ddece71d35cb5cc6f8265231b9aea6a7c58f2c81034b0e520ed10e4e460d9006e90883db34742237bbb7610bfae5f5fc1e8dd2cbdbe258fa2ff9e5c9c86c831396c2d2b7891d4b328c47806afc9f2f80816b0632815bc715107468a4998cb308742124d0c3ac8235b075f983a28f66bfe7408e49a1 0x14e2df4bf2655c7f44d4a06ac8fa825a84201c03c04bc3de150f98949eb4029303092761e58895e7e1f209de1f473d4dbb986f8dd0542347ad88d5f82d0305649906c98550a0fb8368544ff559bfe3861bdec31786080ebca33ec7d9270aaa79d3c4acfcda20642d012290d6fd9acba782e62420c44ea30e8553e77c2c0935ac36d6923ef3a8aa08cb54c9e8c7d77301ff74b19f6a6373264b7359310e4f8894a126a872d7e197910d3c73d1bcf0ec6d5d645bf41b8b006f4cd2a7459f7de54e981c02d85c432917930d29c7a175614a5df50c6bdd5c88a3fd18884dabbdeebc8cabf4bf06cdbd4ca14a80baa6844152e83a9841b1692eec272081e60b3055f6f7842e66dfbe1503a8f45d25a921e816fa7d51929797ad64f5850255a89e2c9e11425bfff6318e3e667ed1ba8615ab2d06a2a4d7f0cc586d9f2c18e2fb425cdc0ab0c58f6db2688276bb0d3a7883e211193397e3201f9d3a55430e2e3796478d488579b65f8e0b274ff30303e63ca64c035461168c5e701ff0a47055cb8b5b15ea98a5d1db4af1e789f8acacdb366dd6cc4 (by decide +kernel))))
          (@joinOK 278 278 279
            (singleOK 278 (check_ok 278 2 34 0x7955ee5ce5cbcbcfa3d20fc35fe19f86f9f6890d7146bed55f6a9c357daafb55de54e8 0x218821cfbb55c5897d6c97b6199c8b69b2ae3f739af696d6ae377937db363eabb9f1bf (by decide +kernel)))
            (singleOK 279 (check_ok 279 3323 77 0x11902b7a7d4a20ae736a9f196c233716fe5c74e75c6c3a0e5ab26648cad36eda511ff6202c941d2c97c56999b3eb46b430d83bb6471681bf00804386cbc1767c4649d91a7d1ca7ee4761cf9b1a0347dff136b411b6a2a1adb83987fdaec2c3d90da4a4ddfdb4d224b1edfd36f157ff2371e32bcc2fbe0c45aaa09cb00f99d5537367bddfe23cc236bbfc03178dca762f868979cc073006ab764ee2d056a67d30b99ede85b67e499563adf0240bde6aec32ffaa0241d38c5fe3d78976804b92d77ad831e835c4b8aaae308482b8680ee566a4f676ba036c57a143aea8b4cdc087aaa2137c9abb2877742ac974f2e6caafa40634bb932a1d3fd178ab96e0f170485afa96e8dc6b54fe4796cf297b4d8a61fe2f6192802a4de8897be79425a8505624b8bf368ee38eba57d68d250b663ac3b1050f5c2d971cc04d9e75df1c2b233fe5b0147848f787c88845d4d1bbe63c460944ce934371ff6992b1b8fb27dabf53958c1c41850f94aac1b80f26280fd9d0c40db39b51d0b2dbdf06fd79f592b2a6b7acae6f0ab46eebf0d78ad8293f7ceeb6d4c4197bbeb00c7 0xcd8bd9e8bc28f1f78f4ecc7f809114455758e69996e3632c5fbda284edc51f921dcef76a1530b3186b17bc22ada08a2c628837a46e3f310d2e645d51f11266d2a5ab5bfbeee4488bf245250f93d65056193f5e6682724731c42d2486a27f28b69fcd63617bbcb1d83a604583376fddef1a1b2a30f2d86eb33c232ad03816b18968d067f7a7a017487e96051909ee621b8b9d22242c8024d9585bca85e198f12b5bead2b7e553f1d564135b458eea6ba427951dab571f37626e60f52d22138b8d628a23c31a8ae6336945c1a58fd4e6b68e1dfe30e69b2ff4597676ea0b8fe44b6923f74c29002914bdce643c7d60a5adc42d44d17a5a85f80de3c1b9fea112e4dce2b52085e94bb823212978f5d8d36e1668a0710eb43b457a43877cdaa442fade18c970a4dc07d73814ed16a95b3e17afbd9c9e5f115d285128116fefd93268a85e6a69725452b9f48dbe6f9d094be9fb7e1a6967b32daa3e1e7a1cde8ee3875a13d363ce88e70c1605a65f66901f9c406ca6353c431f206ae3b4170361c85bf879b63f2f52f96892579dba9501278e42e9c9850448fc09 (by decide +kernel)))))
        (@joinOK 280 281 283
          (@joinOK 280 280 281
            (singleOK 280 (check_ok 280 167 60 0xf826cbb2206eafe1e933212507d2f08dd85ba43e1ae85996a28864d5bad8949062b8336759423551a798f931d0fa00d06f9f84b99b29ecd4118643e578902b13995bf44baa05a62609e4da0cf6774ec8681c025c1f08d511bab8386ef09f94501f5de64963536c887a40048b3115313a0018cfc63e8f0a16dc89b9ae07bd403d1e595d1e309c8505c6f72eef2d5d39b0072627b9d9ab9ce5682144af51727eaa15519fb19ab5431858817f63bb6ff79b7987836996c61848d46f563a90928f94cea2e58e9b4651236ad349451b00d5a9ebb7f3fe8209e41684398d7128ea15f95ceab2937debcd21daf6fc1e318e280ede9e98f03f133e1e3e4bd155f747d9e40c0cd 0x844e9e53b23495ce55f052ac8bab0db6fcbcdb52330e352f1ceae7747eda4d05ac258317555b399d177a11ee97f839d006910d650a88b98d86a0cde823d324989acf29405f8c7bf633b4675961a46974e376f8513d20f9cd6f4eb19935b759ae861a66d50acc40614da25b1aa60bdc4066c21ae70d11a37f8efe761974906592e72d8dcd49802400c1012eb7c37d9c55d91526f1fe2be88f9004239a6abfb87d03c0c536ec1eb1981f74f3aba8b55304d31c83b6ce1b26b424bcbd436dd16d207289b6bc4c6677bcacdd8646dc5f16533551370d521be6ce200cdfff2e0b8b6cc8f2ba8240d046f547ee06ffd7f694a43d239133604f17efd45f5b1d88253f67e2896 (by decide +kernel)))
            (singleOK 281 (check_ok 281 2 34 0x3c950888141514003415000020002022c33b3b38383b38003b003b383b00000051aa199 0xfe180199b5aa58b7db876920efe95a7870c7d043ab54d7d693dd21bfa922ad04cc3901 (by decide +kernel))))
          (@joinOK 282 282 283
            (singleOK 282 (check_ok 282 241 62 0xf703d6f55bb4e07b332639bb09ac2016c19fca9fff682591956ecf8975c6fdafd2a1a477dc1227cb6f81a5bb879d600e201145c3aeed580d0a11d3745a3d857c49facd17bac2a082e484b1985113817eddeceda21653ae5ec4464e8925a5b16eebe190fee8ffc6451f21ea33c6a23f4cbabd3206c1fc44fa162ff93fd325c1310ca4381af133719ed93a9586067ea5ccdf13d7cc37cade2de106643e9df701497aabc2d2022897a836483ef14011faf3cc302074166961f1908bbd93ec6595f01a5bff393f59730295c1648101a11628d3e5595245d0d03f697d543813c8b9d15ccdc864eca493894db3e609e33d8c66ee37debacc0a4a2b21494dbe9933894c5df8dd01df2165644bf61d3438491c4e894edd0f715fcf 0x22e58f905c649cc233ee710b56d60f610a7f8afd811f2375094cb3ce1d7399c74f6689516b1faba895544d4701710bdc94c8a2d4e02b14de47f414892a81cff80bb25b6a5ea026b0dc348ad0c928ab3eabaa4ebbe0d5fe83e5a90612f75760f0e120b9d6397e549cba8d239def844fe69169c1967660d76a395f9935bb18c861affbc31fe58ade937126f684bd314e8faee42d8ac8d43cf395f2f32cc3b55f44c63b1c399a305d1e6dd084dc07e4664dc3db1b430b033e2e543a8951d65954ca2fa819519a1ee4887579e2ec5dc0276749eccdace249a2dcc02b21c0e6052001db7ad77c37f4731eb45a060aa5e705a8f08e4d6a726f12b39a599caba4c661adc1d24e517dfcef8b3dc87daa50081962d88864f211837b (by decide +kernel)))
            (singleOK 283 (check_ok 283 4397 79 0x3996f8910c0990973bb7abcfd663b0d7f84e99ba35f1e24d91a681a8b75c84e51dae20a4a4de6cf7b0c62d6de1a8369d53ce283c8bc7f8cb2838623178b20347f439d062dc77b3a75d8a8b14591cbbdac433f23f6f46b3a5ade9f55214adc14718aadc975ffe19c225e530a07427beca9849fdd9e8bd00d19fb2ce37aaa2a43ba2eedcfe71891571f1f06a1681ab93162e7a121545400f1b00fdc7ba2c56b48c231d2da9e1fa735732264e3534348e4651c15b88e27b266f1abacaec855373f62a7dca7d5e311659801f5e9027fca70c871a515a04f04970ff055ea7f310117759879fce5cfa7b899ae2414d09e4cfa099a0af3b8427bbdc2a49853428c35c5a2df012f65c495d33f15762282430f8283ffa05cd22bf5f9f8edc5d57875da53c2f22e42370b803df17bf011a8a02cf75ee09d8c4884c2bb5b2de02f2ebbc4a7881d5a6591917236d5f535abc98e57f767cd6ea566fc9794dd4256aec6838d9eed1e82a62f6ac3f455f2b5883c0f0b04b0f2040f5134d7d1a02b9c621c4d12a2bc4a7b851991ec639b919ec23c3025077a3347fa9bb5eac96844b060ee4764f92fc7d8fca1d6c8c2880fc7b5fd 0x1424e256640555ca5725e25dbbf40262d0a4891a0aeefeca339750baf431cef2a9d4b5a9a6a93dc8e15cabae1cfa2b7859ff778e642a3fe49a16b7e152830d882a6e9107c61d9760769f5a4d1ebf47a7ab36d62a6d4ad81135833b1449f27489e08e06a3187cacecf5564deeca4a4bb1e867d333d85c919f17e98f51e4f764c6242c8931127cfe9a4f7ce1e76c65e6b6931dd6cce04902d1f747ed4bbe48e67cd30860aba09871255abcc577cce3abb6990ff42118556f5898aaeb8bde208cf7bdd4fd165735608d7b77e7f7032fa63a4bda9e247b5a7d1e13eded59fced3f74cdf6d8f16737a9b1088f3ec6c4643b4c670ef230af44b48b37a1e5e99c134bbf212ad14ff23e4409d6fb50b59c4ef617c899e23662a350a81d5d9185a4dcb07080b00b96e059540ad8830d74ca2f66c1a16146981d482884836c90f14fefee7c236e7ba69575eb4c60eb28cacf686f7df8ea0fd7c70439adb5b0d9a0a0c9e658cba83d866639124462d9221bd2ebb2870448c4b1dd91afce49636074ae38aa50260c3b1847bf5bf374c3ea2990a860300ce7e34897417bbfc11d826c6f51d1c5c88df418405eb9347746db967 (by decide +kernel)))))))
    (@joinOK 284 292 301
      (@joinOK 284 288 292
        (@joinOK 284 286 288
          (@joinOK 284 285 286
            (@joinOK 284 284 285
              (singleOK 284 (check_ok 284 193 61 0x192119418415176e54f1642eee8b34a956e420c4b9b1caab15d3e3e2a173bfa30a897d2aa828212846120d86ce614487954593356ae18b809f8a6a9bc2dfd995d939e3dde6e85a439118ff7bc614d334520a247ac6c55b8bccf64e917bf5977167c473ffaf12efd268da5adbc1482b25a91e82e279f9c29394e25a581031ce24326d9b1c74e099e049d2ae96b0daada9609b61cbeb29ead401cbb083612ae2e447daf6fb1840f26305607074f208114678f7f2e2904f430f8e521e3b0d3d3130c11d08faff49e8f0ac1fb17062b9dd2ad5443879d00d9032acc7c25c7edf4334a732267c5309d1e392f83f463aeab850b219329cc1a2854c60e90f11757fd9e1ffca9f3652adcc9745edac184706 0xab9484755382c6b9a67204328c29c2de9d7e40f0f6d086ba7d2ef416fe0d7a81b24083c53eb37b478d6c4903c429691d546ba34fe33a2ef4a657bdbebdfd8d0f4158aaa4d86bba152656360fdbe144fcb21a748072c4740ff620f52aa924fb940fba98b187bba456c4056070780ecc415bc5a47ce081fb3dfd92c8ed33b3b40c8601b5ef3b161320db8d512f21881eabf8cbcf6bbb4c984764fb9ef0dad40f54c3bdd83f3941fbafc50bc4414e92067e567b8cd9384e3e567de703a2ce7b5f92f8c4a5005a37b3632364931f52cab08533b4d263e67b78c06c6a8ee619148f24e92ef108f9bd902676987288d9b9421e85122677722aa4558a091dd0801c102ed71e50fb0d3aac74c47b3ee001e (by decide +kernel)))
              (singleOK 285 (check_ok 285 821 69 0xc187dfda5110c9c2c0f0ebdc5c768bc56cdd6d1adf2f7b34b9b3fc9ddcf8174918cdee5c86fa4e2e37d9d46faa96044997bd253f474ccd6298bac87c41a70e8b1864d83da277b9ea9d5a90ed247150a94ada536a635e9be51db6fb3e2ec983716404e6230f1f63d334ed0a5b159f7fb0dec44bfb7742313a63cd77723dd20ec0c492588a056689745e846be0725575cfafb1dbe52c10e4f0d36df9afe95bba20182275872e9b1b374e3e5b1fa5fc50f11ce91b6cbd979fd5a9ac4b9344a9de606ec210839afe3a40db7179ce9f79e7d83c498fc4cf4cd33f1b08185c364596c4193f15dec7ad418d6c6dfeb1570f3896a2372270ef01df4315eb78e94733f7796388bb2bede923af4cdc699b2002f69215ec2dae357684764d418d624f56405e0f69194f98ce18f97af6839251c586d697866dc0c4e01d542e9dff40ebac35ff80998e40274f73b026e3d241bada81788eb3ee1da4cd4e8830 0x53b5b7c5821ee72a7f8b1ec169d57c4d77d7844dc6d45c2f43f016e9cf7810a96d80544aea8fc0427581ace24e355c870c5660e20c77e063fbae4cee471f50739b2f2412ee4ee33d1994b76f6ba36cf96051438503f2e38a5a8e86c4ce6b0aa5ca14e40ec15ffea5005fce2b804504a4c46fbb6444e65da3baba23b3938ef0b9eda34729f64e17e08c5554dc8e21172cad044de928a5719e52ea6f47f80636fbe1beaafca886d97a1465ae8ce394557deaf9ed2a2bea059fc5aacf0947f7c58d883490e13345a4ae209a8c0dd7503350143b4826abc3ee1f7536cabef31b2459d78660088d90bee0c0c2d675c6d8f4b38ca55789f20f77b9ddebe14281198632440b18ff74a526518f3df6b931e77952702eaabf6a3245d7a0e3f7ec848ffdfd8783e8f368741827bad2967fd39c05c6dc814dde1b1ea9899ca038a29c3a6c5c591fd7f9050b65229a7672fa63c9ff58b2721b850589920927 (by decide +kernel))))
            (singleOK 286 (check_ok 286 1553 73 0x168c595bf07d3cd347538d28643468e78ef01c5d553983a07ad6b15c079db2b891486da6be6e0ce1260c892d9f34df2c6ad117e5151adc684b07a28cadddf25db888b45e00ac0e625a861a67e98719eca2fc31e6a1991126347d53fc50293d495a38d049b2cf97253fa526d77dd097d0b5c43acbdd15214ceea55363d9eea0506249e6b3db174789155db355718c15d8917fcb59f9a4de5ff15f877becac2f020998311aa87e81ee91adcb6ce2e51c0303fef8160b19bb741e0105162036303261516f63f82a9c6033d935a3db3647af71b517a1949289fef468612639488dc3b1881038e64000d9f937e456b9037d66a3bd2bac4fe2aa51bd5bb2c275a6fc958c6af9b23b131dad2787430fb99be480a3cd74cf702993c22079414b702f05f7ef8ba9e35144791f7142bf6dcafc2753306f0ca1fd8907a58cc76f4fd4cd3d3afdfdd563031d243b6c31afe567096ad414f2ef89ea28f54039a82001080264f8dc4e758c7c051a0b5edf846d0709fcbdf26c3aa1ac9f7324ec62cc7 0x5e3aa579a5a4b33e0dc49a3666922b3524e249dbdce54544ad1fa4ae66b88133987e36607507672f7bd2a559f94d3a9f035e676379b7801e253699da0ea8ff46ea1e4e5bb31b73e39b748088f7ad57a2bf541840064d4ceb549a0e3c49dcbc9c6985613303cc6ac4bff7456ff8215cf0bc209ad13b04d6bc64a729b03da55cb05f06ee8ceef1a9c5fad8a5d1ccbdd9ebd7a4b2b32024f6913fc145f958e4ca5c196f4b6a66518600cb82eefcf777a840dafadfd3facfcd767a25ab63266538482ccac6721ac57a59bb067520157463bee5973f01a6a46120be7cddc566a521b5cae931a46c9504174f76d873cf8400e34d077a70df4f297bd5677dbf0bf87ccecd3b7d8afe482814d5f26e221a802da12f120d0b1d08e0207a451c87ffbedfbd5064901338c94761d0f05c3c2d319665900a4adf7233f57f1c182c94b731d7d5aabee97011ea058d3ae34873c78f578eedd2fc938b1f97f939fbbef4be9a43488f9bc9152661ad8a33d7ec97fc8701d3453ee4c2698542bee131c4 (by decide +kernel))))
          (@joinOK 287 287 288
            (singleOK 287 (check_ok 287 2311 75 0x916e979e483db7bad4fe54b34ea9752ad7c727fce94287069442c27bc5d526201bf4c12b9a05e19555075fb1a1f9fe32d1d908e7520b51b8a968d409f5935112e9101616f22a0d782be7e11d89191e118ded979d9ed520a56bce2b0e1b2ea3be778bd2f46f76b4fbd69293c72acb776eadf61fb58bed4da8e663029c38d8535209b979837287995a70d9928b9bca96b5fab7c58c55b83d3a7cb25a919026dabba99a6764b3a30d945455372ccd07a15756c1d050dd79139269f39544cbc48a19ca7449b8dd526eb8ca0151d4ef90a7dc765206340d5b768fdb6d3fd7dbf8cb7963b7f7a8a314d1f69807f6654ef46503562328447911a7a009390a9472db3e23dd028b2a01eb87c17f2b4e3a049bbf18c328ae79bfceed2fdd0cc19bdaa3e62318db4ccfe45f165feab08eb22892eb0ad648e0ad5e724e3a35e2b045c86d4f3699acb8a4f00f77a6bbdf32a300d277f4a8b89415e8a7dcb09a7488b0db322a53a28eca523adda88157721003569ce3c3ede9c7799b4bf33e927c260f11eceadb2a83a3ab484c66d17c12eeada25f35c85c 0x768d458c9af3f3efeeda6873238e33d2154e32fcffb7bc07b3910bf55d69fae4ceed4b3e7bb9e463dd3c814274b5ee9875af70f211914f9a78c924d47934ce463aaa35920fd8f61a5fb6351302a993702e8568efed727ace380bd633c793fb85cf220586497a3dc364371436be89b2c0e2f911e71dbb1f1c770023700734ace9b298a6ae9ef6303b7cf9082fe4b1ca79135d7cbe3ae40633c38f376ced1c1a056d3882f30102c1c3935879a9179c9fff54156dc1ee35dd9e938ec1f1db87d5e8a55425eee91934a9e0c4c9bf202110ab7b5f536290a10e35585716b6123322ad34994ed6122714ee45e2544458c8a7b902a4b9d2b6097bd6a6a2aba5ec4e9fd89752dcae5732c7bc5e1d4700508b5c1b9d2e6246b5153500d4765eeb0b9d2a228ba72aaff50cd5ac5e1df30e0d44d633694c5fe27d4ba687d6b6ddbc6d92543045904a017d2f58063dd8a8f40233df4d87e5eccb5cacc20522a85a196f856cf80bf51cf770c4cbf83c9c10f690ae6ae6f52c0e9fa0517ce84efe6a7216274cb2b173b0f015912a26c389f93beb5df413d3 (by decide +kernel)))
            (singleOK 288 (check_ok 288 5099 80 0xec9097cbe72e44d5b831f85c05a462c144a1afaeb33599c5c821c9e40a8653513305af9584c9f448468ae779e652f8c733dedc76522edbdc7b48b25785637ab45746aece48329d0f2ba3880dc47513d56db0fd37ca87fe5bfa84e674339e8d565ba38cc39c3062775c07cfc6617e81a97165d5095272e9656981b9e99d1eb5b4ec50bd304b8e44189fecf58b9beebb93eb7343b9c6a575a4f4eaffe94fb1effd8f656dd01947f00c52581d4ee29da38746aa3ba6f6a64c55f1b4f7810c36a99c4174f30aa5c4062c66cac1fad1ef03854d59abe1a13ecca374ee1f6f659739f46543cb3865598e36f4bc588a6315ee26e521cf93bce9d0084c783761c7d56aeef1a2167a65b650f698ea0e20716c88ae3d2d959c8d658dcf8991c5e56f75b97b62e549aadb739bd106d2ae5977a461b01269f1c8852e09aed1dbc86556356cac8bb655cf0f692c68b5aa404bdc6219127f867e81adab548715e3d137346f485a9a8ee373c0e53fa6ba5d7ab6f22006a7b1342972a0566e13ea5d31460c207d8f4e7843ed19516585a3b1494626c55a4f0a600456f3fabc300af414ed348873170ad28174c28a27458bdb68b8772b7292ab384146bad962f8cb728ed 0x7f65800fbd40a9f4f49183ed52cd12f926f4e61673804c360b929ba9dfda174d545ebb3db88540d161d3cd6493864d6ff01ad3b390aeeec4c81557fdf180a73ee33f8301849077e11721d002ce09ceb72e123ba02f5d677966ca4fdb9c8d46bb315a18704141ef92933dffc82f43f27f898ecadf5f1e6f0d104a1d565152a6874d2d098d39114abe131e84f75005f3c07c4265fc551b43a510a29480ded255ae54aa5594428f4dd71ec5449de6253c8ea2a115130addb5aaf93d81c71a0a78469cd58c2f0770c9ff133c7ee86651549eb6b95c45a310e89decff946b63eaeced02b71737708b2b98cd2434e568e69284c13b7ae86fa5b5fa1cdf558f16539cf57af945358dacd0c9cea60e609ffb74adf83d1b05947fa9abfedc456b7ea811804210f012d1edd5089d7e283d7cacce2d07eb0d1bcc67a2cda05ed1d0e3824a5b2e06755e34387f279611b3f8e331d6b934525c09e297f4eb2ed1dc6432e3d9b04d9d92f928443d3732bc4befdb5ca8b656227ccc9fac2bfc6d9c4beea4a21dddc461a43302ec7d1c0008fa2666639fd7b771742053fee08d40dba17b1bbd28558662b743ec567fc3d4ff1c89530c3af725982fa411b001080583061 (by decide +kernel)))))
        (@joinOK 289 290 292
          (@joinOK 289 289 290
            (singleOK 289 (check_ok 289 409 65 0xfc471066ea383aada7926fb89d1412d9861beebec00ed2c86a58042534eda38b0139ece5a001900be463a5bd245be0020c55ed2251791fecfaa12f703262d2ab9c2e4aeba0dead769af627f8fa4a48855bf197c26d78ef3da60727bf640109dcbccd2a61528f8acf6edb7b0f98ffd9a73ecf6be9bbbce6b51b615faa022da2a2b9efc15c8b8e2d4a26c880cc7a2ef840640ee0779978e5b6a4206392cd6b34f89b38f29fc9e8c9bf4f23e1f731ecb929622e3e8c695d7158b4c2732531ba8c4d0ec3bee446bfc45de5fa5e679adbfcc56d5258cfa390100bf176700398ec81da1d67495600bfbdce13aadbe064bdf0a3d2647d8fb52ed99d8c65979a618c43ec9cc8fb032c9d6039058675152a1059ad768067c736e497ed100c27c351e09ea8bba681d1218586c8a047d6b496aa3a759ecf3056e9f13e74ab2 0x3716f940eeb4857124c386e4cd6106e999a74a4855783ec379dc714aedb606218687b1bba4a3120f09e54ad79447bf8ed4bf910607be9361e2ac6bdd3303c0c5eb244876d78582ad3654d36f25ef5d1be81fb3079fd4457b330fc6bfb54e208ef9d2da0671074c7cdac2d10858671542e2c1241028254a7fc2e964a14d49fadb65f1f4f4d770841cdd1bd66e41c86da6ac888a2cb3140db322258648150ebe5c43bb94034d0af4d254d4ab7eba0111dc3925ecfcf77bc96c2ba5bcee24d478f83987baba83a2243a8678390885e6185b7eb0a811843945b4d5155c112881f1868a7c3564eac53bb40794bffb33e72779a7d67f3b7b34d245a4a8eb403710586e92be1a9453757aac76c713841eaf42824c03e9e5cd750324189194baba9859b1967099dc1101f3bb62c406e1980ee4e943b4f712c79a9ca336e (by decide +kernel)))
            (singleOK 290 (check_ok 290 2297 75 0x68baaf6ab87730d3d3b777ae30f4156841708fca91572b65e3ef513a580dd6148a4068f6786f6bf699a25b0151c48d7b0618fd51f4239bf5bb35b476078362b7173392d0f1ec464b7297477f5aa8ec3816b8a8e82c38a36f1ae56491db3318a6b885364182f5fa83ced9b8403eec21146495dc6f65d4d5a9547bea69a76610909ec352909bcec9348e6db20c31fd1651a9ff93ce20599e14423d712bba389fb6036000500c43c7b3a6a97d24ac63b7babbaa6e37ad279612ca5a3595ae86c998923812edbd270f956bda0a874071184690cb5d1b625a428f537af4f8603946d1e0f812eb80418af11d35486bf3b8bc965418c0ba30418c2d23779a6220523a62b97f5e8679bb78f11d1dce483b1de18bc02c78950e838bd9e4ad473c1c4b3f831620cea045afd594407462bd5dd6a8eb030c06055604582e6dba2116bd61f4f1607e3f25eabe509426b494597d1949a4a88422a7cb0cc91389c51fdebc7d0778c081d3d94ea566e7ab9f1f3a74f194de2b96710976992c31e5b9f96862872660c5b2c5dcba0ee803e8182627e1c0c4dacb150f6b7a 0x2b10a8816e4efbdcf7387fea94f7a4d387a8d00fe3706a6d6deffb7199b6c8292aa1b2437d508d18d3f7097b91de7d5081c6fd1e727700ee76f4038e5fc25f83d28ac36734f6b8f1659fb64aa2e9a0b3ec125740669b52beccc5218187920ce3a0447125d06fedacef5d0cc095ffe741027c8304526bd63f5dc25e4671fb617d37a3f6050885f7015f0837f14c2348ca51e20eb6e12564d7a17b4711c7d0b7d4f0fcda371bc21503f07e75c268404241a82c95848690e21b0e5199398b69b6b06e8bcb9db6d304b0fa32e4a7d47eff35e913e0d0fd115c5301266965d54ec9564d7d53fcfcdd731fc05bfc65eed75e8f79267940c9296c39e537344821843f98aa5eece0d7e844ccc71c5d70ef881bcac9df9a7c7feb821daa48a4ca6196cf5230e94eabf3b24439961fedb87f575ffc90fd4e06a1e7b285f804b651a82112e8cec02dd6c061e3909d8ba04ea36a12487b6b1365d985546005980513db2c79012090b35c8865cb27a8f485f5121be14b113eac96f75ec33e0173af092e0e0ee504731dd79f1c909c171a65b33b07f10d369e04f85e (by decide +kernel))))
          (@joinOK 291 291 292
            (singleOK 291 (check_ok 291 1699 74 0xbd0536e40e779e2a580f038f200847cd53bb6c29e5b3c944b171720519768620d64fd965a338c7a99b33379cfa72aa8f1f7b41b6c66e7612e1c090f61c211a6a785c7e427faf52d966311812d4e201ea23f98a110d8425e40cd96cf9491d3c30bffb5419f78d6c867d331d41b56ba3286770942e0639035211aa7eb6daa54f3c65dbe722960b5a2eb5a71a23e89ad15fcb54ce3c61f3b23b01f3aabf44e3923141f3d346aab6b10637deaaae340c478287e70438dba57eb2890bc092b4145a953d8a1f206ea895869cfb765f17bed4add4e82d3bafaa4b4e4340ac445bf3125ce73fad1c388f289db7329fa08427b048e8cc1b95ae3680508cc56c6bed807947f308234b94aebccfe6cf4bcd92f9ba99150e296571afa2edcf0b47fe78c061d9ab601499ec194f5cf436b64944cd223dd27bdbcabd10ed0cc974bd62ff8a44d03155bb244c6f5f1518a8ef42250fd4093062fdfd2c8085f7a2007a92a7f14832d675f90f9519229bd9e784d0717abe1992b84ad5a7f39e7f46bf2972d7327e29b8cca13738c54 0x27653bb9e142de9dc9f6a4b0ec2186d31dc528c2a7b34be1b85afa0259840d3bbd012fe938c7a32df90012af352b74d3080feca2c73ff25f729a00caa2d3a13e6f69b3a290e36984b0d9ed1c149454cb34514f7781597d72bdcea8bb27d93881064789a19a6f9776c99b24981fa72d884c85b291ed2141447ab1a204c5a9e723aa2fcf74c4c973d19310b3ddf847a0895af1dfdf510930033d6dcf8232e12754625c0dadf92d892d5994e2502456278974d213fef428092f7f84457fb13fb664c93efffb7ca8b8e540e9f03c6b7cce994f2252ac77bb9a04b1a44a4db70e28a6593df9588e9e32c3d9f04af131650cb1c61313959bf92f6b9aa23402a1b40858a9a86aea00340ee863c568aebbfa4da2f284550b01ac3fc13d5aa1b705cba9f3068c7af80162afa547ea83dfbc5a92f10de61ab9b9fd5be8d6e5f1429276eba5f07dbd7c8625621e2b9ad7067ac8c599ac6a1bb1b329500543a1fa6f90e6ee1a46af3f301f7350c32db545a43a58544e8b76840da88027feef325dcb42bffedd18e595d79cee6 (by decide +kernel)))
            (singleOK 292 (check_ok 292 103 57 0x250c3a15bb7a0cab3558365e47f72294730f6b1e5e48ec65eeb87280fbd241994c6e6ec6317b6691611f1f778f273769f300f24a3eb27571dc1340304504e9f7d3c49bf3a78630a38e48e282369b8587a63d2cb57b347ea1822ae24c9d8bd3a4308f91d18f9da95bdc3972e54d106a43db0d7f45409dacf527700afccf3b8fd0cdf5cbe6608f280ff88239e964546570271f28b1a0e73e6a1ae3d379c01328abd8a882aa0bdc1444d3a0724c2649721c3cf9bb53bae286d8df9583858341bdaf343148de27edeea50d17cce32529e9d664c8100fe47498c6f2055f669cc80518718b421f386ed9c8bf37bc7f5382c3e213ee09ea2 0x46d44ee84b2073866a447c39f3fd0279dba8b102cb935c063f640593adda3d6cd6c4e39bee9c063eda79e39534291966f834d4ae5d740b9c28cd496da8699d330dc2740205d2c191a980647050ef0f8a3ed184e8ae25eab23a71a0af8ec93324c98189dc055cced3309ed798f27544d766f00b7d9211cded6e899d82ee66d73e226355de39fd4ce16e28fdb66f977453ac5da61bd15ec1217483daa341bf9c94f079f88e699adb2786f48e5368b4cec97e68142daa2aef606982929b6c312ee7ebe5038f4cd36f201f431dba228542fcbcafab348df0647731c0bb7cb45ff91b0b20fb797a1e001d875c4430ea71c9435a0513b3 (by decide +kernel))))))
      (@joinOK 293 297 301
        (@joinOK 293 295 297
          (@joinOK 293 294 295
            (@joinOK 293 293 294
              (singleOK 293 (check_ok 293 2 35 0x3522ce2c7f45a760e5a9aec1eb719d83d8c1f52bf5c6760f3b078cf3d719d83c935beb9323 0x147aeb7fd61c3d3fc2e1f2ae11181b8c42f6c20ec3d4a82e601290a462a56168d9eb4b946e (by decide +kernel)))
              (singleOK 294 (check_ok 294 2437 76 0x105ae36a5104eafd34a8516d9b173fc2804f20cb57e95aeb5cb882960c5dcaf0a39928da4fd706032ebad23454ef10163730ce3ffffd514632ad0aed356e17bd151d378fc956440029b40a3bf38afe25d23e686962005cd7fe2374c30b6861aeeeb0deb158686bebf664b96f3830512e36a65993ecbc3683984ad9f56890e98e6924cdac65b04d9f5c4bc85483e7666a8f8339561d3dc4242e035b2591bb77f147db4f89f2952f1d55b1f538dd1889eb18c2641a69a67e879d8e4a6263b8a7cc88b9a72806355de3727cc4407dae21ca0b9a64c789c6e60a4946d982ea7d7a6c65328d83d491c6d3286f05bd742990493780de9a7d23f72e0591e82376793160f980395aafcdc04ea85a2a921aa228305e9ccb04327e01fcbad4ccb3e6ec5e034e92b01347bbd38f5b1fe3007e320a3ad829e6f23d12813906bec2b91c53161c30f87a52326125133db09c52c21b925a5ad54e4198593021c1128cbdd7e10fcda3664d24a73f36e53af5c9b9792159709559433d13d3fa40852611480f1ae28d1d3cf759b738ae7a2eec793fd2fb91847451d9d61013a3af9a6dd13f6abd 0x2490437c9df70b6191c0bcbc5dfa2b25f8f26ddf06a5451838c52e4b80f1c229aab774b0dfc252128dc9cd7b7fe45d82aa482773cbdf5614b78b593b7184c468f2ca90eb04ba012c3798126a05879880c345b4dafa4a42efe95709597236b188bbacf74338d99833fdb3a4c629c9fe25f3f43403a90cc0965e46d71939952b606241b4c447a7c8b1f193a448ae8d13bc61249236f41c7736314c51b89e7ada5e13860a155d894596e996d34171ccc91acdc808717d7696f19da109b984d00508a4bc2ec80c304ed5bfc5a72fbd75ba4295fe672770906c3549543f530858ce6b29768cf4ed0865bbcc265d289bb7a1450648d070088f4d4f90feec5e72e2004852ec3fe05efc23265a1e53c5f022a3c5a971fa7ffdad12f1d93cb2bc0ced2dcb6ee03e7621b627678302c806a41e5f8c491ec235bb005d836be85870f445333dd8a8de1c855b6b2be3569836b3dea015ab8586c6d87a14419d75db7917b36e5e321916d6cac9dbaa1485dbe4de1f8e59b878bb0c5289eec1aa1a6f49dbc3ab2f975932cf99963446a9b589320400c47e5e1aeb45618001b9bec83471604 (by decide +kernel))))
            (singleOK 295 (check_ok 295 1429 73 0x14a0113af16a60185840827854f81acffe63d3f2607eef83a7db7dc99b2a9a712a204f4ded0f5d2c366b91819338346323fe2f157102ab6d83ecb69adf2f55ab6bb002223577b229e4270b93c6f94fa32b6dbdd37577ee59774096b716779fde966979059b9c0c778557de126f5d755083deae35a9fd3db89a149188c5e12ad096df6a105cc5cea2b01d668fbb75db85288fbe7a396ffd6b02406d00566b4f2f9a3004fdf1cb4e090b343949856c10e701ffe6685abede115c1ecb10f7d0c4dbeb5ae72afbaf3c7ac0e06ccac14cd534a4a3b94f9a746fbe295c3f9c3ba9986470755dcc31c4d165e9bf22f9372686568e3bf102d1623a61cbba9f3b0a65def74d20ef1ebedee38fd340296396928457f345b053392ce3e71d03cb2d6dbc579c6bb0352f79e2d91344721797d9d9c72cbe24461726d50257f8680d8ca4df8484aad693ce837945ec110258533db97a4ff6089b197b21f49aff4c61393d12554a443db0c17d0639772c804567a82ad9366f12f8c749b680205e7390494232341a9828e7 0x63264b75679d4de2d168a6afc36e9669f183eecfa278b27ee4a82f9888a557d9a86956ecc9c6227ee1041da3c12e34d0694ec7828b247de0109ab7cf0ae8b90161ed17ca0a70a42a67646fed5a0a32f00bff15a62ac4049bab598fefea670e1cac9a450f6270e19494e7d02730581c2b9bbe14a06fc4b567e15a11cf1feca9b01a907a4e6d566e4f73e3aeff645c01ce49d63a36e3253d8262a7bedc4cf2ff7fd2f05bbfa3c4de6e80619570f703989a66235d490947be5e411eb8a7cc6a6c4e25756f804078a94892901df9915a355206c85f00190aa30bcef3b81b396e2655d65af664f9b97b74224ab0698db33f45827b7349440331a3ff04b33e6fc2b6fec258d9fa1739261fdf36f9e78947d310940fbde09bc779ac5331545196c31957f57b5f5dc75b42a87215ca58ab70f7fd90abee82811a9a178bdf0e7b8927541fddb1193124e0b9b3c9f28a6986bf6d5dcd4405974e94757d71f7202a1a79eff82e05e70b4eb66c844102c084e35ccb96344d0c54c17fa3d4d65b3960c9776b93207e7 (by decide +kernel))))
          (@joinOK 296 296 297
            (singleOK 296 (check_ok 296 1499 73 0xb2c6a622d3d3ebf73b8324aa489928595974747104abd2850053bf98be32afd1455c3e71b366abbcbb141b890095a6ade458915cabfc4143887fb219ccf876d1cfae410b8c90ddf32505643de6eff81c1c1cf22c002af237286cb5c972cf04d44d5f0426642a33520b690b983a360e0f64227b0fa35ad60030b91458083181bfa4117342b598397ebc78fafddef2287894b1df7b95be810f19f1315fb4a1fa16e5d55f74505dd0d48548c71c47f43cd92ce7a0347fd638ea20911dd098750ad3b616e5f181850a83036b416a3c7869daecd039429fab1ca832839cc739bd08863e30237949914e18767ce688235545a13030a7d8bae0dd40b8df037572cc03747d897385b41ef83274fddf777f525dfe602931210d5b037cc3866a012c8d2707045c22cdd0c40acf3b537f04aa988a3ae500bb68949b9b724e3f1162b050008e342e468b1fe6750eb79a00beb4ad5b5899460f484952de7b86818fa97f66d4a3c9169f3c8887451470219db4160ec3df0f403458d4e40e1599799785cf31951d35b8ace04e8fd 0x2691f985c55eb962a0fd54e6bafdbd75806a2c56a7d8c6743c702e47807496a162c03e8fc50fa85692b7a8fdc4e1b9aa5299e3fc2b145cdac6e2f4b40e330eea4927163cdde8d701def80f725a21c1d4a881e60497eb70e7020f24b435da46a7d03ba1d120e5d551aa2f31aad21d85a90aa797ddb842b42a012942ab88c9465f5709bf963028fbb6cbdacebad5dbde7a137c288d9d752d74a800b1266aba3c30c962da4d5c88523225343e6fef3a9754e42aa7e0b9e53a301d6da594da60991c283cb04ae9cfe8911a2d68f8d067241df57638002358224840ad2a564d9448a19cf044a3cf44f2104b5daa4e6c57a3ca54554a638b97fe155faf239ed2af7d9e6eafc60d56795557aa66a505c3221421b3c7e3442794594834614c4549e81e08d4aaf9019e197a04260c5fc933030339a9c2b1cda87a0cd5506dbee4bac5c73f6bba14bf347b1d62051f72e8be58ab927dc9f2059b61696b4e0da108e96225dbedea314b26e20a8300459f5dace3546f664c50c1f1cdddac5d7d04e0adba5e555de7a3b65f4ad (by decide +kernel)))
            (singleOK 297 (check_ok 297 2083 75 0x869e9409e9e3048156f4aacd5f5c7fda64ce7248b25cb16b0000a5ebe2ed66f56bb0f2a0ca2d99373ebb68da9dc8487b7864b91bda39ad98e29cf3a14f5790113ca756948e9b67ad6c29e147954da526b491aeb138b5c6c95ce94adf7df5958c453841fa422fa36bf1aa44b20fb0cbeaaed8bf6719acfd9996f2b125231ee35b1eed54bf58b96c84a1f65ad2c2b6b74e281df60b8de7c1e573632410a061918589330288da34e2340199ba62c5366692682c3099805a0de5d71cbf7b4ccfa1eef5654a48c5b3e23555f06fc27626d2b4ce034c65a6e59a27ee8302081c86d7bbc43696c00146be96543137aca6f910a6d6361497e877294bedbf766354f55b25a7351a90257148b356762fb873adea29f203a2637a01b0d50e81b00528f68fe5c1b659430ca0ffb98ba8a00b5cbca8c9ee60be7cacd8a426638081b7cd42d10f9a1a59d6f93e57d96d0a73efb013d1f4f60849f944b7212ce49cacc23b5600836ca3c93b8d4aae2beeb480fe14a05111ac56ea0b6dcd2b56b171f84ae30ba9cffd98148471d2c9ea1227f3aeb1aefcafffc6d9638857e863aa5 0x2ee2334e08d20c9b24f8c8a2d63103f6cb9a39dd40e30bff79ea0b763baf412601ece8600bbd16ea159bcad346f467cbdc01722e118d0810c1c16d3e091c1950c8bedce1790bd4f1a95febba5e9ef966a721a92ca4e39852bd23ea04c01673f8ce8c8dc9e3cc7f8591107b4c2e0a1da755ccf2a79347fe9936b8d21b1f7eedd799e1bb1629aa23e7c4d7bbf1c297b855d9386ae153eff54b7ad6a44b996c505497db3f45633335412ec69addee100d670c909a2c56f8ae157139c361093e92e5b835f3bfce076ef10db1073efbb3c0ff632a9d5d936fb2275a6e57637e7dd62ed0cebbb0cb23928944eb0c57d44ede8c64e4e8f0191df29c2ea78ca376af55c7ed2536b4984a892a975ce81bd03fa42f7be8e530fdd9789e597e04369dab53d4ecf19243aed358ba213168b0c09e8e9bdece5ca2677f04e35a4855bbd46c51573d8b93a9faf1f36e6fb999ceb6dafdb4ab7d997f36b3dd6474d52e99acd6cf2c7e8eea18b5505ac51296762ce95283d3ca7fb872b3a19831a8ea61dc5995dcbc22385f01cece844d4fa6364aaeba78065c8eb7dad75f99c5465 (by decide +kernel)))))
        (@joinOK 298 299 301
          (@joinOK 298 298 299
            (singleOK 298 (check_ok 298 461 66 0x2858107fb54a9a2a0768c2ae41d706cfffdde1f462ec806cd4ceb257b39a23b148d70fb93aac40496203481a1e15020cf0f1434a06bedec0a41176e07ccac7a6e589062ba463c5263a709424d0f61e04b26ba445afd7832128f0db01cc810d7eb7a771c1652ba859e266a2e324ac5bdea60938f64f544e961ff0f0a8b443063df846785b17b2d65e9f30182ac1b044993a170b2572e8cfb3b6dcf8da15e295ca3ad8fde58585fe329f522b85546b7a5f137d629ba3ea0d36847faec97c88cc565257f12e7446e88d711f5cc07f9ea4a4966f533cab712079a6bf4df3589041f0316da9390aab22815364bc2026248749aaf2342c668bdd0250600f0fdd4bf9e7fe88d3298e5676dbcfe197d83bc1f7d9fc0610ad85ae7f650c5a6d5dbcafb17f5bfdf6789676e44b61c405ee2f2d44638e87e1628a77b5a44912fa03b9ea23cc039265fd28b7add4ce49 0x1a394ef7055c46e4f41c9e443faf958d0bb4e40d2ef30af964b138e8d8fb70b82a676e8a8bc30d1d19eaa0d63e011bdc0d4d257f4c43785250b54afb7cd1784b59352af93ab153adb6dfdcfb6c83b0aa9deaab44b4358b42787c1366513383c134256e3d1f35f43ca5ae6ee8d4208382a7b6220b837bb3c10552cec8cdfd283583264079651b670f7e7ecc7403217b8404495fed5d6ed7a5dc1542b14e4e8c8366b5854572c1cfe868f4eec80e1bf9742817ebe3845c10462c77abadd73ee14739dce53e480b4ca7c1c670e28cf2333989a917709e790255bd107938ac4ef85ad12ac019c3ef164cb3616a4b9f40fa9e61a3e0cc155ee55e15acce654612cf26a21ab5e8201c5e575592aa47faa4d94dc706fc54c98929883cb1a8d5446d09049c3ea3cd4858b2413a809622491aad0e35e83c6531351e0ab9a331d28eb336197803e67a424a62c79124 (by decide +kernel)))
            (singleOK 299 (check_ok 299 2 35 0xb1db076ddc6db6dbb6db6db60000dbb9c28ad6285cf3cf3c0db625e79e79e79f2cf436c6256 0x246da32bb9842261506e84344e03fae571bacd0bfc51deddfa5d09c45483a1e826eb7324c6a (by decide +kernel))))
          (@joinOK 300 300 301
            (singleOK 300 (check_ok 300 1723 74 0x42929148919af8d258482c64dfec05c15fa57d49cb655eabe4ef25503095605f4e5c26a25694edd4dede7bfe84632f944985b888459b56a4ce2af347572cd2d9a44781a088148a0cb2441324420afbcadd69c60f4b4b9e5317e55eb165bae3d9848673d14103262430ed14ab7fc7d21f9ab9e3b93d284fca1f6831d8bb1d65d8bea18df3ac076c9250a0569c799b57998dc8f9909fe03df3735dffa67afcddb40d84248126961e1fe4fffd869fda36653dbc9a926ea9c3780b8ee7d22b657cc1c0b476d3d6d7aa6c505f66b3e19cda5aeb4575e8c2025d741c62961345345f74ee07ac445a0e53b6a9fb139048d4ec2aa6ddbf1a2ffe612e74a8ad4507521ab247e0303e5213c4ce67be693a9711ba70fac73e4ecef55c434598648c838d1e4df99e0755f9329ceeddb0d66cfccca8f41364d391a05fd4bb5660bb934c1055409674a3e1e497c7887e1ab15947549c9e24d9c69539a812137eb00977761d205e80a82ac7209c33fcb3d5f85f2620b875eb330008f112d54ef536596ac4e799d233109179f1b021f5fc10c297af781a7624b6deb 0x1ba2d79a6cae7203119b602a93d13a20b879758662481a45dd180e34cf72a4ba5765226a8f38c850697223e58930689fc84fd8240a07c75c4eb19f4e60ac486b326bb3ba2978595a53bd47faa4c576f8a56b1907c4e9b3ddaadf6afdf194a2779d43f6e337458a4cb965a405abdbac91be04b976893d61e2c1d92cb51e9467d191575d1a1deb91ecea305e25351075a3731b27dc26ee25c9590fcad5fd962c6ca60e672105cb32b9641b02fe2634c849f8a7a9b20fecd7118783f4a97b356b641683f580da53d46e6eee4ccc02384f2c2259d07618a86171ce6d9a1264f2ad7632bd5167877fed0630a42f17d8e5b718642598aada609b9a7d1f071cd4d4fc38c97d34bd5e24ae91d019e2d12bde05141c55205ce9019ed1818a0e2b3e18e11bfb508c4fc7ef93f71db5c2fb84efddce3ae570a167f57dc2097cac3e3827a222d8a64f6631cc053ac3ed6b12685d0a875bc2c6074c1b1f21b8e52d5e145a4fdf1a1a635ac0fbab16fe98b11f9c766e1e738e363bde2f1e4955caad485b05fe1086fe4b87a4e92ebef7fb479a9af4c4a6c9fcd59 (by decide +kernel)))
            (singleOK 301 (check_ok 301 503 67 0x409e550597fa029460da609fe7abb146083c4007fd41f5d2751fed02932e0b2327b0262c2a6680f0f4c7c4c9f27c38c32d9dd9d926561df7006789db8b13ba5bf72d81a6c7fa5db7a6015c92e70d40494e1801a73d400cf1dbd1804a0d280c2874ff0db8cf620fee98884466ddec974304a483b3e236250115663f8036ccd0c6b05162a873d70eed80950d8227f67a57d7f5ce235dfeff83a59111d4e4eadabc56329ffe0f105e5dfd1c0f2cec2d7b7d9530550318073609d8989819b719fedd89958bb5af994858b78adb56f7ca6b6ed49ed8b8b86b3aeeb2e351d2e0de6730cdf25f65b28ba267d68f8990a761cff9371b3d0d7bb805d451725715b8253bf89bfa1260f4f06a0fbff0f3421a17b319ca46ec28709a29808e5ead09f7ffa398a5e9f264bbcd7955629a3f17462b7309ed09097d03d2c0cbe39dcbfa4f3f7d354cc4f8456fd7ebed8357cd2b7517377ccb51 0x20047fe95f877cf61fe0bd2131273777ed7ab7f142c93d25a5a7c3e43e738f05488d98cc7344809a9bf2d055d871c7200dca6452d94eefdebd60f22d243d234b01e0845a85214d553cab7236693dfeaeef4f45b667bc1b480e771d641cba6b85805ff370c8930efbf2a2829719408bd930aab6d206bf1e8cd9962f190bcd044128e7c81204b4ac5fa4c15011a04df4b388a5d7a4c856ee7210d3d1a3e56a5be4f1b7d572e48a9efd3efcd2d1fb2dca59fcef9b478416badfc19089842456650da76fde60a06059e9a8fa8707402dc0c956c09d6feccc64c1742d369fe63b93cf7c0cef0acd4d1820c3851101a6a6bf1f5913119b1a567a5d31e1bec6c07d3f9d33fa03d040fd989b2affebcab25ae918327b4720b0f37373ede3a2ff1d94412e5985948bc5a28867a7353db3c41507a7cc396cbd04efc6c4be694d5b6bfbf49463bc2ff281bfb1bcfeea4a40ab2c95866f0e (by decide +kernel))))))))

private theorem range1to301 : SpanOK 1 301 :=
  (@joinOK 1 151 301 (@joinOK 1 76 151 (@joinOK 1 38 76 blk1to38 blk39to76) (@joinOK 77 114 151 blk77to114 blk115to151)) (@joinOK 152 226 301 (@joinOK 152 189 226 blk152to189 blk190to226) (@joinOK 227 264 301 blk227to264 blk265to301)))

end BellCheck

/- The following determinant and sign lemmas are adapted from @masmt555,
https://github.com/lefttosolve2/open-math-agents/pull/112415 ,
reductions/mo-515444.R1.lean. -/
open Matrix Polynomial Finset
namespace OMA.PascalTouchard

theorem binomial_rows (F : ℕ → ℚ[X]) (h0 : F 0 = 1)
    (hstep : ∀ n, F (n+1) = (X-1) * F n - X * derivative (F n)) :
    ∀ n, ∑ j ∈ range (n+2), ((n+1).choose j : ℚ[X]) * F j = X * F n := by
  intro n
  induction n with
  | zero => simp [sum_range_succ, hstep, h0]
  | succ n ih =>
    rw [Finset.sum_choose_succ_mul (fun i _ => F i) (n+1)]
    have hlin : ∑ j ∈ range (n+2), ((n+1).choose j : ℚ[X]) * F (j+1) =
        (X-1) * (∑ j ∈ range (n+2), ((n+1).choose j : ℚ[X]) * F j) -
        X * derivative (∑ j ∈ range (n+2), ((n+1).choose j : ℚ[X]) * F j) := by
      rw [derivative_sum, mul_sum, mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl
      intro j _
      rw [hstep, derivative_natCast_mul]
      ring
    rw [hlin, ih, hstep n, derivative_mul, derivative_X]
    ring

private lemma truncated_row (F : ℕ → ℚ[X])
    (hrow : ∀ i, ∑ j ∈ range (i+2), ((i+1).choose j : ℚ[X]) * F j = X*F i)
    (n : ℕ) (i : Fin (n+1)) :
    X*F i.val - ∑ j : Fin (n+1), ((i.val+1).choose j.val : ℚ[X]) * F j.val =
      if i = Fin.last n then F (n+1) else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => ((i.val+1).choose j : ℚ[X]) * F j)]
  by_cases hi : i = Fin.last n
  · subst i
    simp only [Fin.val_last, if_true]
    rw [← hrow, sum_range_succ _ (n+1)]
    simp
  · rw [if_neg hi, sub_eq_zero, ← hrow]
    apply sum_subset (range_mono ?_)
    · intro j _ hj
      simp only [mem_range, not_lt] at hj
      simp [Nat.choose_eq_zero_of_lt (show i.val+1<j by omega)]
    · have hne : i.val ≠ n := fun h => hi (Fin.ext h)
      have := i.isLt
      omega

theorem charpoly_from_rows (F : ℕ → ℚ[X]) (h0 : F 0 = 1)
    (hrow : ∀ i, ∑ j ∈ range (i+2), ((i+1).choose j : ℚ[X]) * F j = X*F i)
    (n : ℕ) : (OMA.S_mo_515444.shiftedPascal n).charpoly = F n := by
  cases n with
  | zero => simp [Matrix.charpoly, h0]
  | succ n =>
    let A := (OMA.S_mo_515444.shiftedPascal (n+1)).charmatrix
    let v (i : Fin (n+1)) := if i = Fin.last n then F (n+1) else 0
    have hcol (i : Fin (n+1)) : ∑ j : Fin (n+1), F j.val • A i j = v i := by
      have hentry (j : Fin (n+1)) : A i j =
          (if i=j then X else 0) - ((i.val+1).choose j.val : ℚ[X]) := by
        rw [show A i j = _ from Matrix.charmatrix_apply _ i j, Matrix.diagonal_apply]
        simp [OMA.S_mo_515444.shiftedPascal]
      simp_rw [hentry, smul_eq_mul, mul_sub, mul_ite, mul_zero]
      rw [sum_sub_distrib]
      simp only [sum_ite_eq, mem_univ, if_true]
      simpa only [mul_comm] using truncated_row F hrow n i
    have hdet : (A.updateCol 0 v).det = A.det := by
      have h := Matrix.det_updateCol_sum A 0 (fun j => F j.val)
      simpa only [hcol, Fin.val_zero, h0, one_smul] using h
    let B := (A.updateCol 0 v).submatrix (Fin.last n).succAbove Fin.succ
    have hentry (i j : Fin n) (hij : i.val < j.val+1) :
        B i j = -C (((i.val+1).choose (j.val+1)) : ℚ) := by
      have hne : i.castSucc ≠ j.succ := fun h => (ne_of_lt hij) (congrArg Fin.val h)
      change (A.updateCol 0 v) ((Fin.last n).succAbove i) j.succ = _
      rw [Fin.succAbove_last_apply, Matrix.updateCol_ne (Fin.succ_ne_zero j)]
      exact Matrix.charmatrix_apply_ne _ _ _ hne
    have hB : B.IsLowerTriangular := by
      intro i j hij
      have hij' : i.val < j.val := hij
      rw [hentry i j (by omega), Nat.choose_eq_zero_of_lt (by omega)]
      simp
    have hdiag (i : Fin n) : B i i = -1 := by rw [hentry i i (by omega)]; simp
    have hminor : B.det = (-1)^n := by
      rw [Matrix.det_of_isLowerTriangular B hB]
      simp [hdiag]
    change A.det = F (n+1)
    rw [← hdet, det_succ_column_zero, sum_eq_single (Fin.last n)]
    · change (-1:ℚ[X]) ^ n * (A.updateCol 0 v) (Fin.last n) 0 * B.det = F (n+1)
      rw [Matrix.updateCol_self, hminor]
      simp only [v, if_true]
      calc
        _ = ((-1 : ℚ[X])^2)^n * F (n+1) := by rw [pow_two, mul_pow]; ring
        _ = _ := by simp
    · intro i _ hi
      simp [Matrix.updateCol_self, v, hi]
    · simp

theorem charpoly_recurrence (F : ℕ → ℚ[X]) (h0 : F 0 = 1)
    (hstep : ∀ n, F (n+1) = (X-1)*F n - X*derivative (F n)) (n : ℕ) :
    (OMA.S_mo_515444.shiftedPascal n).charpoly = F n :=
  charpoly_from_rows F h0 (binomial_rows F h0 hstep) n

end OMA.PascalTouchard

namespace OMA.ShiftedPascal
open Polynomial

/-- Coefficients of the signed Touchard recurrence in terms of Stirling numbers. -/
theorem coeff_signed_touchard (F : ℕ → Polynomial ℚ) (h0 : F 0 = 1)
    (hstep : ∀ n, F (n+1) = (X-1)*F n-X*(F n).derivative) (n k : ℕ) :
    (F n).coeff k = (-1:ℚ)^(n+k) * Nat.stirlingSecond (n+1) (k+1) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [h0,Nat.stirlingSecond_self]
    | succ k =>
      have hz : Nat.stirlingSecond 1 (k+1+1) = 0 :=
        Nat.stirlingSecond_eq_zero_of_lt (by omega)
      simp [h0,hz,coeff_one]
  | succ n ih =>
    rw [hstep,sub_mul,one_mul]
    cases k with
    | zero =>
      simp [ih,pow_succ,Nat.stirlingSecond_one_right]
    | succ k =>
      simp only [coeff_sub,coeff_X_mul,coeff_derivative,ih]
      rw [Nat.stirlingSecond_succ_succ (n+1) (k+1)]
      push_cast
      have es : n+1+(k+1)=(n+k+1)+1 := by omega
      rw [es,show n+(k+1)=n+k+1 by omega, pow_succ, pow_succ]
      ring

end OMA.ShiftedPascal

open Finset Polynomial Matrix
namespace OMA.PascalTouchard

theorem signed_representation (n : ℕ)
    (hcoeff : ∀ k, (OMA.S_mo_515444.shiftedPascal n).charpoly.coeff k =
      (-1 : ℚ)^(n+k) * Nat.stirlingSecond (n+1) (k+1)) :
    (OMA.S_mo_515444.shiftedPascal n).charpoly =
      (-1 : ℚ[X])^n *
      (∑ k ∈ range (n+1), C (Nat.stirlingSecond (n+1) (k+1) : ℚ) * X^k).comp (-X) := by
  let P := (OMA.S_mo_515444.shiftedPascal n).charpoly
  change P = _
  rw [Polynomial.sum_comp, mul_sum]
  calc
    P = ∑ k ∈ range (n+1), C (P.coeff k) * X^k := by
      apply as_sum_range_C_mul_X_pow'
      simp [P]
    _ = _ := by
      apply sum_congr rfl
      intro k _
      rw [show P.coeff k = _ from hcoeff k]
      simp only [pow_add, map_mul, map_pow, map_neg, map_one, mul_comp, C_comp,
        pow_comp, X_comp]
      rw [show (-X : ℚ[X]) = (-1)*X by ring, mul_pow]
      ring

theorem irreducible_sign_iff (n : ℕ) (U : ℚ[X]) :
    Irreducible ((-1 : ℚ[X])^n * U.comp (-X)) ↔ Irreducible U := by
  rw [irreducible_isUnit_mul (isUnit_one.neg.pow n)]
  exact MulEquiv.irreducible_iff (Polynomial.algEquivAevalNegX (R := ℚ)).toMulEquiv

end OMA.PascalTouchard

open Finset Polynomial Matrix
namespace OMA.PascalTouchard

theorem actual_coeff (n k : ℕ) : (OMA.S_mo_515444.shiftedPascal n).charpoly.coeff k =
    (-1 : ℚ)^(n+k) * Nat.stirlingSecond (n+1) (k+1) := by
  let F : ℕ → ℚ[X] := Nat.rec 1 (fun _ P => (X-1)*P-X*derivative P)
  have h0 : F 0 = 1 := rfl
  have hstep : ∀ i, F (i+1) = (X-1)*F i-X*derivative (F i) := fun _ => rfl
  rw [charpoly_recurrence F h0 hstep n]
  exact OMA.ShiftedPascal.coeff_signed_touchard F h0 hstep n k

theorem actual_signed_touchard (n : ℕ) : (OMA.S_mo_515444.shiftedPascal n).charpoly =
    (-1 : ℚ[X])^n *
    (∑ k ∈ range (n+1), C (Nat.stirlingSecond (n+1) (k+1) : ℚ) * X^k).comp (-X) :=
  signed_representation n (actual_coeff n)

theorem actual_irreducible_iff (n : ℕ) : Irreducible (OMA.S_mo_515444.shiftedPascal n).charpoly ↔
    Irreducible (∑ k ∈ range (n+1), C (Nat.stirlingSecond (n+1) (k+1) : ℚ) * X^k) := by
  rw [actual_signed_touchard, irreducible_sign_iff]


end OMA.PascalTouchard

theorem OMA.solution : OMA.R_mo_515444_R2_H2_R1.H1 := by
  intro n hn hl _
  apply (OMA.PascalTouchard.actual_irreducible_iff n).mpr
  exact BellCheck.range1to301 n hn hl
