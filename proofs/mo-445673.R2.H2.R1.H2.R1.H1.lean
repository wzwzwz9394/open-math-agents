import OMAReductions.R_mo_445673_R2_H2_R1_H2_R1

-- Credit: @mjkang-estrella
/-!
# The nonsingular symmetric Pascal matrices for odd n, 5 ≤ n ≤ 303

Question 1 of Mare, https://mathoverflow.net/questions/445673 (checks to 50).
Thanks to Sudharsan Rajendiran for the statement, @masmt555 for the modular
approach and computational evidence (see R1), @bigdegenenergy for R2,
kr (2025eee2573) for the parity split, and @walterreade for the intervals.

We give rational null vectors at n = 7, 15. In each other case, let
U be the matrix of size N = n+1. We certify irreducibility by finding a
prime p and a degree-N polynomial F irreducible modulo p such that F(U)
annihilates the first coordinate vector modulo p. By Cayley–Hamilton and
Bézout, F must divide the characteristic polynomial. Their degrees agree,
so the monic integral characteristic polynomial is irreducible over ℚ.

For the irreducibility calculation we reuse our verified arithmetic for
https://lefttosolve.com/p/mo-515444.R2.H2.R1.H1 and the trinomial cases
of https://lefttosolve.com/p/mo-383495 . The data include −F, the quotient
J of X^(2N) by F, and the inverse W of the following product modulo F:

  W ∏_{i=1}^{⌊N/2⌋} (X^(p^i) − X) ≡ 1 mod F.

An irreducible factor of degree i ≤ N/2 would make its corresponding term
zero in the field obtained by adjoining a root. All polynomial products
use evaluation at powers of two with bounds that prevent carries. We also
pack the columns of U. In the truncated power series ring, Pascal rows
advance by multiplication by 1+X, and columns by X/(1−X). Horner evaluation
of −F at U on one vector avoids computing a symbolic determinant.

Python and FLINT were used to generate the data. Lean checks the arithmetic,
the matrix action, the primeness and the polynomial identities.
-/


open Polynomial Finset
namespace SymmetricPascalOdd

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

end SymmetricPascalOdd

open Polynomial
namespace SymmetricPascalOdd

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

end SymmetricPascalOdd


open Polynomial
namespace SymmetricPascalOdd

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

end SymmetricPascalOdd


open Polynomial
namespace SymmetricPascalOdd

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

end SymmetricPascalOdd

open Polynomial
namespace SymmetricPascalOdd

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

end SymmetricPascalOdd

open Polynomial
namespace SymmetricPascalOdd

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

end SymmetricPascalOdd


namespace SymmetricPascalOdd
open Polynomial

def ones (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => 1 + b * ones b j

def cols (n p d : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | m+1, r, c =>
    let b := radix d
    (r+c) :: cols n p d m (tidy d n p ((r*(1+b))%(b^n)))
      (tidy d n p ((b*c*ones b n)%(b^n)))

def columns (n p d : ℕ) := cols n p d n 1 (ones (radix d) n)

def dot (b : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | c::cs, x => Nat.add (Nat.mul c (Nat.mod x b)) (dot b cs (Nat.div x b))

def pluge (n p d : ℕ) (u : List ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | j+1, z => tidy d n p (dot (radix d) u (pluge n p d u j (z/p)) + z%p)

def checkVec (n p d z : ℕ) : Bool :=
  let t := pluge n p d (columns n p d) (n+1) z
  allNat (fun i => dig (radix d) t i % p == 0) n

end SymmetricPascalOdd

namespace SymmetricPascalOdd
open Polynomial Finset

/-- Matrix in dimension n. We generate each column as the sum of
the corresponding row and column of the lower Pascal triangle. -/
def pascal (R : Type*) [CommSemiring R] (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  fun i j => (Nat.choose i.val j.val : R) + (Nat.choose j.val i.val : R)

noncomputable def line : ℕ → ℕ[X]
  | 0 => 0
  | n+1 => 1 + X * line n

theorem line_eval (n b : ℕ) : (line n).eval b = ones b n := by
  induction n <;> simp_all [line,ones]

theorem line_coeff (n i : ℕ) : (line n).coeff i = if i < n then 1 else 0 := by
  induction n generalizing i with
  | zero => simp [line]
  | succ n ih =>
    cases i with
    | zero => simp [line]
    | succ i => simp [line,ih,coeff_one]

theorem line_small (n : ℕ) : Small n 1 (line n) := by
  constructor
  · intro i hi; simp [line_coeff,not_lt.mpr hi]
  · intro i; rw [line_coeff];split <;> omega

set_option maxHeartbeats 1500000 in
theorem line_id (n : ℕ) : line n + X^n = 1 + X * line n := by
  induction n with
  | zero => simp [line]
  | succ n ih =>
    calc
      _ = 1 + X*(line n + X^n) := by rw [line,pow_succ']; ring
      _ = _ := by rw [ih,line]

variable {p d n j m : ℕ} {r c : ℕ[X]}

theorem one_small (hn : 1 < n) : Small n 1 1 := by
  constructor
  · intro i hi; simp [coeff_one,show i ≠ 0 by omega]
  · intro i;rw [coeff_one];split <;>omega

theorem var_small : Small 2 1 X := by
  constructor
  · intro i hi; simp [coeff_X,show 1 ≠ i by omega]
  · intro i;rw [coeff_X];split <;>omega

set_option maxHeartbeats 1500000 in
theorem col_step (h : ∀ i < n, (c.coeff i : ZMod p) = (i.choose j : ZMod p)) :
    ∀ i < n, ((X*c*line n).coeff i : ZMod p) = (i.choose (j+1) : ZMod p) := by
  have he : X*c*line n + (X*c)*X^n = X*c + X*(X*c*line n) := by
    rw [←mul_add, line_id]
    ring
  intro i hi
  have recu (k : ℕ) (hk : k<n) :
      (X*c*line n).coeff k = (X*c).coeff k + (X*(X*c*line n)).coeff k := by
    have hq := congrArg (fun f : ℕ[X] => f.coeff k) he
    rw [coeff_add,coeff_mul_X_pow',if_neg (by omega),add_zero,coeff_add] at hq
    exact hq
  induction i with
  | zero => rw [recu 0 hi,coeff_X_mul_zero,coeff_X_mul_zero,Nat.choose_zero_succ,add_zero]
  | succ i ih =>
    rw [recu _ hi,coeff_X_mul,coeff_X_mul,Nat.cast_add,h i (by omega),Nat.choose_succ_succ,
      Nat.cast_add,ih (by omega)]

set_option maxHeartbeats 1500000 in
theorem row_step (h : ∀ i < n, (r.coeff i : ZMod p) = (j.choose i : ZMod p)) :
    ∀ i < n, ((r*(1+X)).coeff i : ZMod p) = ((j+1).choose i : ZMod p) := by
  rintro (_|i) hi
  · simp only [mul_add,mul_one,coeff_add,coeff_mul_X_zero,add_zero,h 0 hi,Nat.choose_zero_right]
  · rw [mul_add,mul_one,coeff_add,coeff_mul_X,Nat.cast_add,h _ hi,h i (by omega),
      Nat.choose_succ_succ,Nat.cast_add,add_comm]

/-- The j-th through (j+m-1)-st columns have the intended entries and
the packed digits are bounded by 4p. -/
inductive Columns (n p d : ℕ) : ℕ → ℕ → List ℕ → Prop
  | nil (j : ℕ) : Columns n p d j 0 []
  | cons {j m : ℕ} {w : ℕ[X]} {l : List ℕ} (hw : Small n (4*p) w)
    (hc : ∀ i < n, (w.coeff i : ZMod p) = (i.choose j : ZMod p) + (j.choose i : ZMod p))
    (ht : Columns n p d (j+1) m l) :
    Columns n p d j (m+1) (w.eval (radix d) :: l)

structure Fit (n p d : ℕ) : Prop where
  hn : 1 < n
  hp : 0 < p
  hb : 2*p < radix d
  h1 : (n+2)*(2*p)*2 < half d
  h2 : (2+n-1+n)*((2+n)*1*(2*p))*1 < half d
  h3 : n*(4*p)*(2*p)+p < half d

theorem fit_rad {h : ℕ} (hh : h < half d) : h < radix d := hh.trans_le (half_le d)

set_option maxHeartbeats 1500000 in
theorem cols_ok (H : Fit n p d)
    (hr : Small n (2*p) r) (hc : Small n (2*p) c)
    (er : ∀ i < n, (r.coeff i : ZMod p) = (j.choose i : ZMod p))
    (ec : ∀ i < n, (c.coeff i : ZMod p) = (i.choose j : ZMod p)) :
    Columns n p d j m (cols n p d m (r.eval (radix d)) (c.eval (radix d))) := by
  induction m generalizing j c r with
  | zero => exact .nil j
  | succ m ih =>
    have hone : Small 2 1 1 := one_small (by decide)
    have sr : Small (n+2-1) ((n+2)*(2*p)*2) (r*(1+X)) := hr.mul (hone.add var_small)
    have sc := (var_small.mul hc).mul (line_small n)
    obtain ⟨r',hr',er',ur⟩ := tidy_ok H.hp H.h1 (sr.low' n)
    obtain ⟨c',hc',ec',uc⟩ := tidy_ok H.hp H.h2 (sc.low' n)
    rw [cols]
    have erq : r.eval (radix d)*(1+radix d) = (r*(1+X)).eval (radix d) := by simp
    have ecq : radix d*c.eval (radix d)*ones (radix d) n = (X*c*line n).eval (radix d) := by
      simp [line_eval]
    rw [←eval_add,erq,ecq,(sr.pack_split (fit_rad H.h1) n).2,(sc.pack_split (fit_rad H.h2) n).2,
      er',ec']
    refine Columns.cons ((hr.add hc).mono (by omega) (by omega)) ?_ (ih hr' hc' ?_ ?_)
    · intro i hi
      rw [coeff_add,Nat.cast_add,er _ hi,ec _ hi,add_comm]
    · intro i hi
      have hh := congrArg (fun f : (ZMod p)[X] => f.coeff i) ur
      simpa [coeff_low,hi,row_step er i hi] using hh
    · intro i hi
      have hh := congrArg (fun f : (ZMod p)[X] => f.coeff i) uc
      simpa [coeff_low,hi,col_step ec i hi] using hh

set_option maxHeartbeats 1500000 in
theorem columns_ok (H : Fit n p d) : Columns n p d 0 n (columns n p d) := by
  have hp := H.hp
  rw [columns,←line_eval,show (1 : ℕ) = (1 : ℕ[X]).eval (radix d) by simp]
  refine cols_ok H ((one_small H.hn).mono le_rfl (by omega))
    ((line_small n).mono le_rfl (by omega)) ?_ ?_
  · rintro (_|i) hi <;> simp [coeff_one]
  · intro i hi
    simp [line_coeff,hi]

end SymmetricPascalOdd

namespace SymmetricPascalOdd
open Polynomial Matrix Finset

variable {n p d j m : ℕ} {u : List ℕ} {v : ℕ[X]}

set_option maxHeartbeats 1500000 in
theorem dot_ok (H : Fit n p d) (hu : Columns n p d j m u) (hv : Small m (2*p) v) :
    ∃ f : ℕ[X], Small n (m*(4*p)*(2*p)) f ∧
      dot (radix d) u (v.eval (radix d)) = f.eval (radix d) ∧
      ∀ i < n, (f.coeff i : ZMod p) =
      ∑ k ∈ range m, ((i.choose (j+k) : ZMod p) + ((j+k).choose i : ZMod p)) * (v.coeff k : ZMod p) := by
  induction hu generalizing v with
  | nil j =>
    exact ⟨0, ⟨by simp,by simp⟩,by simp [dot],by simp⟩
  | @cons j m w l hw hc ht ih =>
    obtain ⟨f,hf,ef,cf⟩ := ih hv.tail
    have hb := H.hb
    have hd : Small n ((4*p)*(2*p)) (w*C (v.coeff 0)) := by
      constructor
      · intro i hi; rw [coeff_mul_C,hw.zero _ hi,zero_mul]
      · intro i; rw [coeff_mul_C]; exact Nat.mul_le_mul (hw.bd _) (hv.bd _)
    refine ⟨w*C (v.coeff 0)+f, (hd.add hf).mono (by omega) ?_, ?_, ?_⟩
    · apply le_of_eq;ring
    · rw [dot]
      have he : v.eval (radix d) % radix d = v.coeff 0 := by
        simpa [dig] using hv.dig_eq hb 0
      have hr : v.eval (radix d) / radix d = (divX v).eval (radix d) := by
        simpa [top] using (hv.pack_split hb 1).1
      change w.eval (radix d)*(v.eval (radix d)%radix d) +
        dot (radix d) l (v.eval (radix d)/radix d) = _
      rw [he,hr,ef,eval_add,eval_mul,eval_C]
    · intro i hi
      rw [coeff_add,coeff_mul_C,Nat.cast_add,Nat.cast_mul,hc i hi,cf i hi,sum_range_succ']
      simp only [coeff_divX,Nat.add_zero,add_comm (j+1)]
      rw [add_comm]
      congr 1
      apply sum_congr rfl
      intro k _
      rw [show k+(j+1) = j+(k+1) by omega]

noncomputable def colV (n p : ℕ) (w : ℕ[X]) : Fin n → ZMod p :=
  fun i => (w.coeff i.val : ZMod p)

def start (n p : ℕ) : Fin n → ZMod p := fun i => if i.val = 0 then 1 else 0

set_option maxHeartbeats 1500000 in
theorem dot_whole (H : Fit n p d) (hv : Small n (2*p) v) :
    ∃ f : ℕ[X], Small n (n*(4*p)*(2*p)) f ∧
      dot (radix d) (columns n p d) (v.eval (radix d)) = f.eval (radix d) ∧
      colV n p f = pascal (ZMod p) n *ᵥ colV n p v := by
  obtain ⟨f,hf,ef,cf⟩ := dot_ok H (columns_ok H) hv
  refine ⟨f,hf,ef,?_⟩
  ext i
  change (f.coeff i.val : ZMod p) = ∑ j : Fin n,
    ((i.val.choose j.val : ZMod p) + (j.val.choose i.val : ZMod p)) * (v.coeff j.val : ZMod p)
  rw [cf _ i.isLt]
  simpa only [Nat.zero_add] using
    (Fin.sum_univ_eq_sum_range (fun k => ((i.val.choose k : ZMod p) +
      (k.choose i.val : ZMod p)) * (v.coeff k : ZMod p)) n).symm

end SymmetricPascalOdd

namespace SymmetricPascalOdd
open Polynomial Matrix

variable {n p d : ℕ} {v w : ℕ[X]}

theorem const_small (hn : 0 < n) {k : ℕ} (hk : k ≤ p) : Small n p (C k) := by
  constructor
  · intro i hi;rw [coeff_C,if_neg (by omega)]
  · intro i;rw [coeff_C];split <;> omega

theorem vec_add_const {k : ℕ} (h : red p v = red p (w + C k)) :
    colV n p v = colV n p w + (k : ZMod p) • start n p := by
  funext i
  have hu := congrArg (fun f : (ZMod p)[X] => f.coeff i.val) h
  rw [red_coeff,red_coeff,coeff_add,coeff_C,Nat.cast_add] at hu
  simp only [colV,start,Pi.add_apply,Pi.smul_apply,smul_eq_mul,hu]
  split <;> simp_all

set_option maxHeartbeats 1500000 in
theorem pluge_ok (H : Fit n p d) (m b z : ℕ) :
    ∃ f v : ℕ[X], Small m p f ∧ Small n (2*p) v ∧
      unpack p b m z = f.eval b ∧ pluge n p d (columns n p d) m z = v.eval (radix d) ∧
      (aeval (pascal (ZMod p) n) (red p f)) *ᵥ start n p = colV n p v := by
  induction m generalizing z with
  | zero =>
    refine ⟨0,0,⟨by simp,by simp⟩,⟨by simp,by simp⟩,by simp [unpack],by simp [pluge],?_⟩
    ext; simp [red,colV]
  | succ m ih =>
    obtain ⟨f,v,hf,hv,ef,ev,hu⟩ := ih (z/p)
    obtain ⟨t,ht,et,ct⟩ := dot_whole H hv
    have hk := (Nat.mod_lt z H.hp).le
    have hb := H.hn
    have hs := ht.add (const_small (n:=n) (by omega) hk)
    rw [max_self] at hs
    obtain ⟨w,hw,ew,rw'⟩ := tidy_ok H.hp H.h3 hs
    refine ⟨X*f+C (z%p),w,⟨?_,?_⟩,hw,?_,?_,?_⟩
    · rintro (_|i) hi
      · omega
      · simp [hf.zero i (by omega)]
    · rintro (_|i)
      · simpa using hk
      · simpa using hf.bd i
    · simp [unpack,ef,add_comm]
    · rw [pluge,ev,et,←ew,eval_add,eval_C]
    · have he : red p (X*f+C (z%p)) = X * red p f + C ((z%p : ℕ) : ZMod p) := by
        simp only [red,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X]
        rfl
      rw [he,map_add,map_mul,aeval_X,aeval_C,Algebra.algebraMap_eq_smul_one, Matrix.add_mulVec,
        ←Matrix.mulVec_mulVec,hu,Matrix.smul_mulVec,Matrix.one_mulVec,←ct,vec_add_const rw']

set_option maxHeartbeats 1500000 in
theorem vec_test_ok (H : Fit n p d) (b z : ℕ) (h : checkVec n p d z = true) :
    ∃ f : ℕ[X], Small (n+1) p f ∧ unpack p b (n+1) z = f.eval b ∧
      (aeval (pascal (ZMod p) n) (red p f)) *ᵥ start n p = 0 := by
  obtain ⟨f,v,hf,hv,ef,ev,hu⟩ := pluge_ok H (n+1) b z
  refine ⟨f,hf,ef,hu.trans ?_⟩
  funext i
  simp only [checkVec] at h
  have ht := allNat_ok h i.val i.isLt
  change (dig (radix d) (pluge n p d (columns n p d) (n+1) z) i.val % p == 0) = true at ht
  rw [beq_iff_eq,ev,hv.dig_eq H.hb] at ht
  exact (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero ht)

end SymmetricPascalOdd


namespace SymmetricPascalOdd
open Polynomial Matrix

/- We only need to test a polynomial on one nonzero vector. -/
set_option maxHeartbeats 1500000 in
theorem hit_charpoly {K : Type} [Field K] {n : ℕ} (M : Matrix (Fin n) (Fin n) K)
    {v : Fin n → K} (hv : v ≠ 0) {F : K[X]} (hF : Irreducible F)
    (hd : F.natDegree = n) (hz : (aeval M F) *ᵥ v = 0) :
    Irreducible M.charpoly := by
  have hdiv : F ∣ M.charpoly := by
    by_contra hh
    obtain ⟨a,b,he⟩ := hF.coprime_iff_not_dvd.mpr hh
    have hb := congrArg (aeval M) he
    rw [map_add,map_mul,map_mul,map_one,aeval_self_charpoly,mul_zero,add_zero] at hb
    apply hv
    calc
      v = 1 *ᵥ v := (Matrix.one_mulVec v).symm
      _ = 0 := by rw [←hb,←mulVec_mulVec,hz,mulVec_zero]
  exact (associated_of_dvd_of_natDegree_le hdiv M.charpoly_monic.ne_zero
    (by simp [hd])).irreducible hF

def cert (n p d a j : ℕ) : Spec :=
  ⟨n,p,d,unpack p (radix d) (n+1) a,unpack p (radix d) (n+1) j⟩

def testPascal (n p d a j w q : ℕ) : Prop :=
  verify (cert n p d a j) w ∧
  dig (radix d) (cert n p d a j).a n % p ≠ 0 ∧
  2*p < radix q ∧ (n+2)*(2*p)*2 < half q ∧
  (2+n-1+n)*((2+n)*1*(2*p))*1 < half q ∧ n*(4*p)*(2*p)+p < half q ∧
  checkVec n p q a = true

instance (n p d a j w q : ℕ) : Decidable (testPascal n p d a j w q) := by
  unfold testPascal
  infer_instance

theorem pascal_map {R : Type} [CommRing R] (n : ℕ) (h : ℤ →+* R) :
    (pascal ℤ n).charpoly.map h = (pascal R n).charpoly := by
  rw [←Matrix.charpoly_map]
  congr 1
  ext i j
  simp [pascal]

set_option maxHeartbeats 1500000 in
theorem pascal_ok (n p d a j w q : ℕ) (h : testPascal n p d a j w q) :
    Irreducible (pascal ℚ n).charpoly := by
  obtain ⟨hv,hl,hb,h1,h2,h3,ht⟩ := h
  have hp : Fact p.Prime := ⟨hv.2.1⟩
  have hn : 1 < n := hv.1
  have H : Fit n p q := ⟨hn,hp.out.pos,hb,h1,h2,h3⟩
  obtain ⟨f,hf,ef,eh⟩ := vec_test_ok H (radix d) a ht
  have ha : (cert n p d a j).a = f.eval (radix d) := ef
  have hr : 2*p < radix d := hv.2.2.2.2.2.1
  have hd : (-red p f).natDegree = n := by
    rw [natDegree_neg]
    apply natDegree_eq_of_le_of_coeff_ne_zero (Nat.le_of_lt_succ (hf.deg (by omega) p))
    rw [red_coeff]
    rw [ha,hf.dig_eq (by omega)] at hl
    intro he
    exact hl (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ p).mp he))
  have hi : Irreducible (-red p f) :=
    verify_ok (c:=cert n p d a j) (z:=j) hv hf ha rfl _ (neg_neg _).symm hd
  have he : start n p ≠ 0 := by
    intro eq
    have hh := congrFun eq ⟨0,by omega⟩
    simp [start] at hh
  have hi' := hit_charpoly (pascal (ZMod p) n) he hi hd
    (by rw [map_neg,Matrix.neg_mulVec,eh,neg_zero])
  have hm := (pascal ℤ n).charpoly_monic
  have hz : Irreducible (pascal ℤ n).charpoly := by
    apply Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod p)) _ hm
    rwa [pascal_map]
  have hq := hm.irreducible_iff_irreducible_map_fraction_map (K:=ℚ) |>.mp hz
  rwa [pascal_map] at hq

end SymmetricPascalOdd

namespace SymmetricPascalOdd
open Polynomial Matrix

def Required (n : ℕ) : Prop :=
  let f := (pascal ℚ (n+1)).charpoly
  f.coeff 0 ≠ 0 → ∀ g : ℚ[X], g ∣ f → 1 ≤ g.natDegree → 2 * g.natDegree ≤ n + 1 → False

set_option maxHeartbeats 1500000 in
theorem apply_cert (n p d a j w q : ℕ) (h : testPascal (n+1) p d a j w q) :
    Required n := by
  unfold Required
  intro f _ g hg hpos hsmall
  have hi : Irreducible f := pascal_ok _ _ _ _ _ _ _ h
  have hd : f.natDegree = n+1 := by simp [f]
  obtain ⟨k,hk⟩ := hg
  have hu := hi.isUnit_or_isUnit hk
  have hne : g*k ≠ 0 := hk ▸ hi.ne_zero
  rw [hk,natDegree_mul (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne)] at hd
  rcases hu with hu|hu <;> have := natDegree_eq_zero_of_isUnit hu <;> omega

theorem with_null (n : ℕ) (v : Fin (n+1) → ℚ) (a : Fin (n+1))
    (hv : v a ≠ 0) (hc : ∀ i, ((pascal ℚ (n+1)) *ᵥ v) i = 0) : Required n := by
  unfold Required
  intro f h
  have hx := det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors
    (M:=pascal ℚ (n+1)) (v:=v) (funext hc) (i:=a) (mem_nonZeroDivisors_of_ne_zero hv)
  rw [det_eq_sign_charpoly_coeff] at hx
  exact False.elim (h ((mul_eq_zero.mp hx).resolve_left (by simp)))


set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem null7 : Required 7 := by
  apply with_null 7 ![0,1,-1,-1,3,-3,1,0] 1 (by decide +kernel)
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem null15 : Required 15 := by
  apply with_null 15 ![0,5,-5,0,5,-26,63,-99,117,-111,86,-53,24,-7,1,0] 1 (by decide +kernel)
  intro i
  fin_cases i <;> decide +kernel

private def SpanOK (l h : ℕ) : Prop :=
  ∀ j : ℕ, l ≤ j → j ≤ h → Required (2*j+1)

private theorem singleOK (l : ℕ) (h : Required (2*l+1)) : SpanOK l l := by
  intro j h1 h2
  exact (le_antisymm h1 h2) ▸ h

private theorem joinOK {l m h : ℕ} (h1 : SpanOK l m) (h2 : SpanOK (m+1) h) : SpanOK l h := by
  intro j hl hh
  by_cases hj : j ≤ m
  · exact h1 _ hl hj
  · exact h2 _ (by omega) hh


set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem blk2to20 : SpanOK 2 20 :=
  (@joinOK 2 11 20
    (@joinOK 2 6 11
      (@joinOK 2 4 6
        (@joinOK 2 3 4
          (@joinOK 2 2 3
            (singleOK 2 (apply_cert 5 19 31 0x343f8a26 0x4a9992a 0xd2bfda 18 (by decide +kernel)))
            (singleOK 3 null7))
          (singleOK 4 (apply_cert 9 23 34 0x35f20ae4bd466 0x46e1b3b4b3b8 0x151b896d2302 20 (by decide +kernel))))
        (@joinOK 5 5 6
          (singleOK 5 (apply_cert 11 71 41 0xf46ed37c1b2713af7c1c 0x4abe826439179a0d6d7 0x3197b7fa5a29fb62680 24 (by decide +kernel)))
          (singleOK 6 (apply_cert 13 43 39 0x29b7e325aae309cfbebf1 0x1a18df1341c493387923 0xb43e98402ca3fd22cdb 23 (by decide +kernel)))))
      (@joinOK 7 9 11
        (@joinOK 7 8 9
          (@joinOK 7 7 8
            (singleOK 7 null15)
            (singleOK 8 (apply_cert 17 139 47 0x9872bbd5af3e63744f4dc7447a155eb808 0x16435d21bca244ccbc8a4bb6d6f924098 0x9e5da2160539bb53aee3a44ad916799a 27 (by decide +kernel))))
          (singleOK 9 (apply_cert 19 71 44 0x2329e37cf4684c7a12958dc291f41e3b4 0xc7f7b8661d9bc1eef44207b697bd70c 0x6b140ebbffe162746a8367d9aa093ea 25 (by decide +kernel))))
        (@joinOK 10 10 11
          (singleOK 10 (apply_cert 21 79 45 0x1f8940262e0d160b008f297c504ac082c32d0 0xa128237e56de052136f6fd84fce71c0f61d 0x208ac69e497faa337b3510124fb15ad3bd5 26 (by decide +kernel)))
          (singleOK 11 (apply_cert 23 197 50 0x5d6d14d0ec69f86aa6f83d42c5b55672f8de040826cbda92 0x982169e6e24b39322dab6ea8ca69ca0d161f5d8919f5c2 0x31c665585a7e0cb1039f97808e4fbdc19011ebe451ce37 29 (by decide +kernel))))))
    (@joinOK 12 16 20
      (@joinOK 12 14 16
        (@joinOK 12 13 14
          (@joinOK 12 12 13
            (singleOK 12 (apply_cert 25 149 49 0x785c9cdbe22d3e0dcff9fbb8f21a3c67a819d692be370a88a 0x118695498d1527ae016688336a785c6286ebcf03bf0ecc0c 0x9266ff005f8f2ed3b89d5bb6afe603ade43c220e3285f7f 28 (by decide +kernel)))
            (singleOK 13 (apply_cert 27 317 54 0x1ea7dd99a01c7ba5b1388292a04fe6a4649b8194ad8e26efa9a39450f4ebb 0x1d392046ee2df4169c40c7d4b425caaa676cee4bee5f05debce02f01f97 0x8dbebc4c3b982ebc4cbc516ffc75a151305054f4dcbb7327296cbe75c9 31 (by decide +kernel))))
          (singleOK 14 (apply_cert 29 197 51 0x1368353acb7b02ee19f38852db54979ade2bee37201b527fb491b3d7a7e9 0x211214a4b81d881cc2017d5672cb1bbb1ab2e82d89333e45d054bbb6f0 0xa678f74d7361d9a80e87d1ec0037fb21511e943161c7215a4fbbc44fa 30 (by decide +kernel))))
        (@joinOK 15 15 16
          (singleOK 15 (apply_cert 31 61 45 0xcecb4d8227c8ada16077e6a5c41ba810f40b00a974f4ef100 0x39e8bfd4fbbc0d2a2d3cf730c6ae3e70d9d042a4ace08f2f 0x368ee00e9f8077ba7ca5defb0453721923885fe1e843266b 26 (by decide +kernel)))
          (singleOK 16 (apply_cert 33 173 51 0x1277c7a1ae106fdbc76ccdc6f1f31b2cb73a9193eec5769a6dd72da0671575c218 0x2641bb448030bb8c7e57fd0fd610c4ebbe4dd68d84400fc9d08a4d6ecc00634e 0x1167422c1aa7687240bbd41283cc5d276eae0d719ee6596f369911570e83ec6d 30 (by decide +kernel)))))
      (@joinOK 17 18 20
        (@joinOK 17 17 18
          (singleOK 17 (apply_cert 35 67 46 0x157d277465cc0fc9c0e069dfeb5d309d20a4df88f8e5ca863b773702a 0x59c361c27a817b006b2dab01454e110778fd1a7f5206d7e18303daa 0x115ca75bb22964692eb001c62c561f50d2d4fed1f3a4fe1f45869f8 27 (by decide +kernel)))
          (singleOK 18 (apply_cert 37 151 51 0x4e6aa39e23607f554932f12145a69348682f45231b53a63deccbc3daddd7491675c4c33 0xc89cb9280572fb9f7676189fa6fa0440b1aa034bfa1c9ea5ece3cef3d0ce8d180969b 0x837d237f193d8876ecf32cfcf9aa81134220ee867eca1fca6578efcf7899e849f528c 29 (by decide +kernel))))
        (@joinOK 19 19 20
          (singleOK 19 (apply_cert 39 73 47 0x3661859e6c5e6a179156586f65079ae477a79a7b2186a83eea9a22283de7bd60 0xd4a84535f9dab92e2abeaad7f4c2d324fbde85927cc07a830ca16e5cce95bc 0x82240d8c66b7263083bb0300ae2dec02cbf26156ab3abc7fdb47033b05e244 28 (by decide +kernel)))
          (singleOK 20 (apply_cert 41 67 47 0x1c5d395d465c5b23ea19b8ea141d8f5917fd47e4db2189987b6912523ef0e096d5 0x89dd3855f3670983f0b950748f3fe1aa23c645f3d294e1cb621493b3df68ec41 0x9190aae2e35fb2ed07f0ceb75dfca3a82f1934d9c8c7588810723bb3ced481e 27 (by decide +kernel)))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem blk21to39 : SpanOK 21 39 :=
  (@joinOK 21 30 39
    (@joinOK 21 25 30
      (@joinOK 21 23 25
        (@joinOK 21 22 23
          (@joinOK 21 21 22
            (singleOK 21 (apply_cert 43 193 53 0x3270e4b684a695573728bbc7d357ef92559c589570cd915aa3e3f6a3b947357bc2f57b8ef8c7c16ec1edb1 0x62006b7348d5e981f54f840345bdd11f81daa3d50b6a09235493bd5b5ea55f7f1681ac89906da72e45ad 0x15b8c3b3bb47d49b97aa35e22fcdb6fe00c8d4c5851f2017d3e80afa8757f9fa2188ac6f55994379e327 31 (by decide +kernel)))
            (singleOK 22 (apply_cert 45 347 56 0x1897c1c054a385cd652e264934fd999b2b02029a031b2d1413e7bb62cc0df071a64b1f1f7fd9176281e08025991d9a859c60 0x170c1f649233b3e0777a294c597539194d0031a2fc59a5d1991b0f54a63a587c58cb47ab064c09f2e7ef1a075039fd3377 0x7f7d95771267a30fd0bcea76e0ef4b22882cb3fe1e31bfcee08be08494ef89d161131aeb939527375ae567a0751fab024 32 (by decide +kernel))))
          (singleOK 23 (apply_cert 47 41 44 0x5a5af8319f1d798b47b1e81ce2d9c49d864b6fc5656d566ffbee7535d382d7a7c8 0x30b1fe2087308b2133c5e4683994f907aba6c2401cdfb2bb97a9821cfe3d60654 0x2239841c082d1a99bcbefa4813401e1f5c2cb50a04faa0f51e78038039cdee8ff 26 (by decide +kernel))))
        (@joinOK 24 24 25
          (singleOK 24 (apply_cert 49 563 60 0x3f5039466ac81c03fcb75a13055a832378bfb591b8f6aa474bec54decc14463b28571c2b685c870468394cb570dfbbde863b509743af15b983b55 0x21ff51fa8729ed1a24058521dc72a9bae4b08e65afd60ae2f9169ee7789d54fa101ade3d5e99b3c425e57a22a01ac240b6ec3ed28ca7d29dde2 0x18e5244c83f1c3fb7d116834ad34d7b05f5c3a44596398be08d713652f6b7265710108bc057732c58081d84ea88b81bef3b9fca0af7eda2525 34 (by decide +kernel)))
          (singleOK 25 (apply_cert 51 191 53 0x3083869439fd1c987159e0fb1aacdf73ecb1ee6b5553805725246ed96be0ddd6bed7b8d0a7d31b28d2946fd8d9adcf9d9acc2 0x64e0326639fccd27cc2c37d9b644b52b8042d0c8cbb56b8bb26dc9aaf2c7ecb112d2e44573f4b4f237d0d7eefc22aa61a6d 0x3eb2d16d9fd4e3e1a3ca664c1c4e5bbf5ed76448e4388bfb9d7f375e85649edd42bab0418a1a2b5625add31e3ee011a2276 31 (by decide +kernel)))))
      (@joinOK 26 28 30
        (@joinOK 26 27 28
          (@joinOK 26 26 27
            (singleOK 26 (apply_cert 53 83 49 0x6205f16b2b492ccfe472e939b6e19462e8e0a646cda39165004c0a4d602dbcd7b81e3e3ac26d4a03be8d66ef 0x19010fdf443bdc09ce2c5b7e50b1029bc17a91395a02db607f060a4922841053880f56464e16fe3b0409d00 0x92cadc0c86aa078d64efaa620f1c00fe2ebca84185c19cf9e95b92b7f8fc8961f37d79a9d3f8e0143c02be 29 (by decide +kernel)))
            (singleOK 27 (apply_cert 55 1553 66 0x12fd5744deed8833d917e292cb02240ada8d73c02454c6652abed7cf1ace6423ea33fdc298c6bebf5ba31ce13ecd2087571134521fd949854499f4aa48cb73533fd2b85008c614ccac42ab21 0x35bf638cbbb187abef25f259cbbe4b8e402b69e644411de84fb0c181ae29bc3cc690355d834d85e971c3bf3acf443930072af32c4b1517ee872b6cb9688364a7da44ab36c54389f5e2b66 0x13c79b981af95777fc6cfa9db06f321715214420a7c51f0302d3513164b84d9310e822d31ac9d5ccfc1422fb26563349f1179c670230cc4c9cc1c556f749608c5494829bd7728749b4bbc 37 (by decide +kernel))))
          (singleOK 28 (apply_cert 57 1381 65 0xafc0a770fd1925f7c0c4e739040768cc21e566634d59f8a20d18d0685b7dc526d244b0380daef0748f7c259380cb8237715bff144535e1bcca3048f52c906234ebf93323d465bfe02b4f1d97d9 0x2358f96cfad9c91614eecd87328615d60d5b182f39b79aa1fa7bccc48f99a4edb964001eca14159b71141430d5e7fed26cef6260a4465df6bfa2582d2be746ee960b6b5103313029dd5b9fcf 0x12c48367d026d872b1dd5a780435506513b35da51e095780d5eb8c69876c14b15a26438421431a7b53af6b3922c7927db6496c31292518b9a31934d5324bd957296a891216950bc048d91893 37 (by decide +kernel))))
        (@joinOK 29 29 30
          (singleOK 29 (apply_cert 59 113 51 0x10363fe2b9ae751f21f988ed5aa5b84357564cd8f53a03b4fe1ae41c671f160061d1e8fb504f34f6d44094182977b06f0c772fb61 0x27682a52e5f00ef6f0dbbc0410fe286d72fd8419697879f6d7f32bf7211ff69bd0eb4300736e0874d0b75f37b871fdc0ee15a42 0x12ea86692eb404ab4504158fee1e524c2dd62e5925a36e7db646d2716df57585366506d0b4c140f574428814b6757d61bf7f6ac 30 (by decide +kernel)))
          (singleOK 30 (apply_cert 61 709 62 0x1803605bd76b6d22efe95c0c9660756bc62697662021bb131f2f6aee5247e68d17ffa279b7fdeb5f63656a47e0fe6efd9fa5ff196279dd020d9e0630da91c71d6cfe3aab11fe0cb54aa6be 0xa35a2dd3117dd3f1995df108e4aded7af95512280de45f0470143874984431e8ca746e780486ed75b7496c5a555771f9b5cd699e786c33368ded5375dd028f7acb37398e239e315a213 0x85c7ab80fdb488601b1f2fcd4c2108e4b910de6de91a7a09acecf6bf629575f2cec99229205c556fd5e515aef07211c820ab08e545e96688e57e3a57f613d2bbe7dc82b3df988cb528 35 (by decide +kernel))))))
    (@joinOK 31 35 39
      (@joinOK 31 33 35
        (@joinOK 31 32 33
          (@joinOK 31 31 32
            (singleOK 31 (apply_cert 63 443 59 0xaba4c710db55524c2a96d20f80e8293dfdb1700c121f1b8f642444d038f6c63baac80c58b2607a588f2c1565eba43da5477d702c932c7a567be9e4b879999937d5b0220c2b41170 0x802102cea1c215192dc9b0b29742dffe790174b30350441ab6941270bbe9d7318773fa55fb2e82bc3c66213e061738a38681c873c5a25f1b1cbc54f585c2d7ec5624f01a43187 0x673a9713814003fb93477953e4b16794a778ff12991e2fbb534032909a948ebb7676010d765ca43fbe4f567b9f6b89fa9d4847e409c478acc3912084bfb95fb23bae8df18ca3 34 (by decide +kernel)))
            (singleOK 32 (apply_cert 65 499 60 0x16d0a0a1d7cac1a082214d4a2c74f36663e2d227cd5f8b7353f4ed08304032801e3a0858707e6c1b07a63f43d12763b5b96ca59ef7fa1594bd7afefbcee503c117c974e0d8d2544fdd9ed7c 0xed579d9e54a75a4e8db731fe864815cf0d017cdebb31cd6ce7d306730eb4519eca31667eada36da356f3320acb49cf484c6dd9292c66100e8a809956452f10f5bd5be368d04135150d0a 0x427259596b44605a58de3673522f02d7fa63cb53513bd3a2b2be960ed6a0dfa6c82abdf7fbb2fc78311addc59543fab4376052f16dddb78b2d11f7d11db17ddc95517775b613fd86d11a 35 (by decide +kernel))))
          (singleOK 33 (apply_cert 67 71 49 0x14206a788f0d39532e113d45dd37ee4c2cc172c9e3e8d18dc50deeb5e47d31ccd77bc25b1fe773d74eef76e07051df9ac9012690533 0x8b5bbd4244c08603e5292b1fadbed9b8ff8d6d6fa8d09047fd5b4bba7ac178a5b3b64e1f0311cd069cff2eae905f076f750b5c94b 0x1850b1de0a89f77e18d09f25e977967b14fa26f5d10b1fad4907efaef6b3c24c7797cb023b48e9f152ce9e5efbe4066b8ef5c825f 29 (by decide +kernel))))
        (@joinOK 34 34 35
          (singleOK 34 (apply_cert 69 179 54 0xa30dc8f28f5c4f49f3cd5eda4cf720487d03d180bfb560cb99c87433bf68b3932d73f707fd7a33de2d1e61358199ec9bedba2aa121e0eabfce72c69fd38fabc3c2618 0x1a0a0cf815f2921849b6a191c9b7eda24dc9eb1795848774e97789a678c455784da0925fc5dbf97e5f61791d1e0f96b498e9567fa8c00491860b2ea1d137848e117c 0x10b20e0973a3d86a85ff08a7e056409b180fd495d611f3842236dca4c42c77787602d6fbefdcfa6e8fd0b5a73c11abd1319b7130f197fcb90c2a83e43a364b0239f 32 (by decide +kernel)))
          (singleOK 35 (apply_cert 71 67 49 0x6fe89764f341e6d83f354e823bb8028ad6440e1b14242e8bdd7c9656b3f0c414c60b198b61c6e575b5a3ec639857242ad991e5eea0446f9 0x1f6e475b0790570912a49ab80c8820e353aea44216c563938a96bde187ba5b38b92731a14666d10393d57211033fa1a1ea8472004f7553 0x127d7a9ceea24db5ba5e182652514a3d21a07aa28b34dc94d48a75539746c4bf003314b4ac9f0b373f6d09ec61548871c46e7002a4b976 29 (by decide +kernel)))))
      (@joinOK 36 37 39
        (@joinOK 36 36 37
          (singleOK 36 (apply_cert 73 1307 66 0x15253ecccf890835f132fe7aacc83f94d7f95569c261d96cfba7d8bb1cd0c0083a4c424cf35bc6a7b774c6d64e488d4f28bbbfe997ba8026c0df4a9c2c6f3ee997295bed9d4fb8acb40cbee4c16150e49aa08a05cb37d6eee954870dd2b5a4531b3 0x49d3870c90be25a0d8d573bcbafed0cba0e308a865db5709e5a581f1532c4ea3925e74b7694de5ff2bf64a41f594395c5002c7ab59e12d32c76acd9ac11c124c1763962c1d20ef125d1dbc57271dc2187be7311c5593fa1011cfd0143d6f8c81 0x3b506f8f3e246b70cb4e83f15b28e6a564da7e7018df59520f0241d30d6bdd8a913a311e5ca47e33ed5cfcb1d815b798a6fe3dd8f14e54e5684f5b026a5446f1630686b2cc3441909d186076e9609681c60542bf477902d9a30a87fbf7611dab 38 (by decide +kernel)))
          (singleOK 37 (apply_cert 75 127 53 0x45887479ae65a2be20624f91ec143f08606e6c02ad7a3896a4a2385160d4e91f2ab8fd84b223771ad56a479c7e9c2dc9ba3cc2be35e45bff506b255a4cdd450e0df1bf7 0xa97230e3134d18b56ae46b9485125fe1aeff25201f4e68c439529abd0a951fcf596f5a01c630432c8b5a78f940c676241c871d97af109129fc9a8a428ccd5140b35ab 0x25caf03db49b8459b0cbc285f4a7b636219401682ca1ff60d45f432ec62608eaabfddec39c77da83400001eed4aabcd0722b42c5a170b96988c6e4cb10e84b156a161 31 (by decide +kernel))))
        (@joinOK 38 38 39
          (singleOK 38 (apply_cert 77 317 58 0x147c1de0439dd0e50ee5ee817b642c38525cbd6d2f4ecb990df529cf0949e94722297d2ea92ada1243edf97a37af57deebdd17c0b81ba5711834713a4a3681dbc08a7fdbb05f51a0f85632c281219545ef005 0x18c31dd1d3c75bd8cf6bb1154c37003ca9f4ab19592230266fd6961c0f6fe8adb661ca205cd694a2e3eff43005ff81135b4f6aa473ca04b61530908a5b08426f83ab378a3d2519d4b117c86745420142077 0x186f40d47f70ffa6c870fd32762f153f3dc71488ca32ca2bd1dc765a8d9b4497def62103d103d4d541c85e84a8cbfd30e82278a7af0d52fbf6076b55a92c56d57d35e9c0f99afeaaa54a5f6e1b7b95ae42 34 (by decide +kernel)))
          (singleOK 39 (apply_cert 79 773 63 0x233b646d2aa565ebcb3c8f4dd484b5839f73381f96306dad09496ec0cbb77906860cd6a8586876b8eb5d78eac5758787f1957f8c0faaaaeaa86ebab006b405436e8141dc29a54c7542bc7e28a1e4c53e7955fe96b0772c04f00a8d7ab4b9a05e2e8 0xe196c315f010faa67767ca039c81294c84f3017aade1c761e114aa14a0ce509a604f9cbc8f4a9577b7537d20f5d2d8737eaff3dda615333bcf8b9a39d98ef90b237ef05aee3c0d45f6d5fd781dde50c94286ba080697924d4987ea3c738ed3f6 0x234b40c64dbe0928abc98f15a4f02dda1d67769bcab7515ce978e5f55cfa5267f56e0885c3a38037bc28f4044b4df7abbb60ad4e6d4a1e3562bb819151ce0be0c638135bf27a344f74eda29d4abbeaaddc5958b93e57dc7e2f5baab515099de 36 (by decide +kernel)))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem blk40to58 : SpanOK 40 58 :=
  (@joinOK 40 49 58
    (@joinOK 40 44 49
      (@joinOK 40 42 44
        (@joinOK 40 41 42
          (@joinOK 40 40 41
            (singleOK 40 (apply_cert 81 613 62 0x1789ee03f8a8216fadc61bbcaa978309dac79c13d557b1b26cb9d3a66f4ea9bf21f8f7bf32edc9dc92a5b01098e7281846fc1ab53769adf714f986e9b5451c1da557aae9f1ed08943973df94ee35345c830378f2c667e208fa9051ba2817b9c0f 0xc7b6491a67ca54e40b1d299b45fb176b335d14b54605f443bcc28f360e3b1f92291094a9275607a14f92119ece28a4dc21aa1c5e8d69f5e62c22c97a8b692b7d8a8b3c4afa54417a4f50965c895f635ac026edc4053e372cd739e23c5d49bd 0x734a87c6757d558c84b77c46797afbdaf82bece1f788315d4461ac1d59274036b96fbb3cb0a6254b0d0b11cf76caaca19e38ab617b1701a5b94eef51e6acc128f71bf3d42577409faff30c22057545291c85b682b9af2e6b981fd59f8ecbb7 36 (by decide +kernel)))
            (singleOK 41 (apply_cert 83 353 59 0xa898d9661ca64531d022b7a3534da82e11fb420029343d368ca50208a6dd422183845b1ee6abd6e9b9536cc01cc1e9bfb7da2c9d092f103384f1341261652ce1be5bd7131f7afa05654482f3967ed93c6837ee758897f81a55e6 0xb4ee57ef7e9570f6988d6824539c30d405a92e6043f390fe300f44a1f8f7d134ea70d080b68ec811dd3d494eb86df44628b56243fcfa39cb9900046fd52a976e88ab284721b1a590a709d82aefa53a1b951b8a0d681b4b36c9 0xfbe2e647defa5594d6e85b1ebb572c784b3628f292d84367bf937646fee4dd4e63fff91b8e31824c4831ab4c0bb1e0e245c8c97a6bfbc03b01273a4d6e42ea68607a32c4961b88496a151fb97394acc53c0eedf76d277d0b3 34 (by decide +kernel))))
          (singleOK 42 (apply_cert 85 47 48 0x970a0b7b266209614d22ce74856d89e2f85ab766e80444fbdf8f2b0eb8c3b52a2495834445fe71e8248c5656d9de0d632134a308695adf92c9009143f 0x567e7d3c29f587af6c7d9e535669a185287343fd6aae3ded6e27dea27d60897e8b98e9904c2ccb6f90bd63d794cd7d55cedfe00c6701f9fbdc789c62 0xf37f5c19d2638c59eaeb63499f160d1db58c7142e27641ec5b074c576d2fcad76ed51c1ded4ccadf83f4922f4ff6235ae5464dd0ca34465eff947c8 28 (by decide +kernel))))
        (@joinOK 43 43 44
          (singleOK 43 (apply_cert 87 347 59 0x848d9972773b48425dab6c85c009c9d2cc4c08a31a82e26675da26e6cf2cd757863909492aeeda8724973325d08581bb0aec9c0597dd0b6287c2bd34604913c08deaa948ab62de8fa5314f50dd2b27dc8d27f67aaf1f8bd4ad714f6716ea 0x93bac27350012aa37c16ee4ba68a8218b520e47a212f2956a47908964fe0c84bb6b5adacd01f4daf7b8de6dd2d755de4b2e5dc316358801951357c6c9006164f330c8e0cca47fce3acf526106e2ce35dddc7c629eb986209d889f7dcce 0x1545130b8550333458a83278f218c45b934e82e6e6712b19fed222c58303f6924a121c4f2bccbbb6a398ab90b19f1e50e7ebcbb857368d8face3c490df236dafd12e1d231dbe2c1a34c74f815f89d8cb35f38e70524b29c7b6ae05f660 34 (by decide +kernel)))
          (singleOK 44 (apply_cert 89 661 63 0x172496ef2017a0db88fbb07e72f209b029ce25c7c9d7cb74f9cd1f70631096093921ff7e1dbd421d1dafaada52c1cfc47168768f7f5ab88ded6d34d33b19c652800b9ae86ad2a76fe05ef42a055b71b33ee33a272624b4eb003636acb21a83c3b37dc9e79aad028918f26d 0xb6b50c306c2ab5ceb59e210122ace35e3ec19b6e1afb210bb529dea8ea76d58c6ba69db061b1136354f57fdde0af45697ca41e762ef50f204b700fd1e90dd1f577dcb74f1069f091ba29c15365f7afefbf63534bed86f115963a1a58b8638af4724d85e13bf50436a41 0x7da805332ade9dec0f746accafd26044915fe32d9dcde4e689046a336a80725537314d63101ebe006951bac571a213cb2c88d06856f2769d3197c296d8e13ce95ca0d982d174c94479bad0630500831c11669d7fba37515b430e38195528cada79a7b05b6c41bc924fe 36 (by decide +kernel)))))
      (@joinOK 45 47 49
        (@joinOK 45 46 47
          (@joinOK 45 45 46
            (singleOK 45 (apply_cert 91 211 57 0x42c7c3ccb22ebe7447c1e1a87bbadfa95df27ec829c4730f497be763710f77cd324c3d9ab2596373ed60f82c9f34587957d59a3abeae5692482313bc6e7332f491f263ee2b127c7fcec614c87de645c060224fea6d02c4fb1f2e 0x97f78b8dff03fc5a6e4c52036960189d473e1b6db28a2c042e3ed415bda35ec4f7a1b1fba5d6e009c4c557c148a0930890ae99183ec201fc80eed10e93eb712b89327afdddfccd4182ecbbeee316bb172014e0a5949ef42bcb 0x134c21de8733f21f66f65d1c0de2811a6ba8a688cb85aded993821d84d41c2a838ca04f09784e468ff0b39509926b52c706445fe9e7381be231d974c176619785250497423c0aedc7ae9f2fc56c761d22dd4550f07dc2e7b60 33 (by decide +kernel)))
            (singleOK 46 (apply_cert 93 1667 69 0x1b9fe2ecdfc736036ef9c45b2c0e82c374a65740f1d9d71400b8408d6df1f43653b9a887954b26a23edc2262e8fac720c5e90ddca2582fcc0696040ae4963a98ea3a910b88f4a263208a53eccbb9f7574bbb567d3dc50a912328ee5eb92eba2bbed7c9f4dbd1fef57b44858395877987f64e1ff583ef032edb0386f5663d405 0x4b93b5ac7faacaae074f89e12b4a86d4195f283263345b8813761e0fe354bc603db92afab5ea9e513417df6dc6078bc9dc7c8b682f8c93e632f78a9831938f3ade04d4075790cdfdc361dfb69f0e1ca3c481d0347567bd9e8feb9fbd6803d53d07383be9f4ab40c3b69071f419c943b51d621613afdd574ab46571c65ea4 0x15132832f7ff72b67ce1efa508e3cabefe3eb6bd6ee308a10f83c54bb8f169f7d1edd542e4e06f161d0f075f05efe5e9c87451737b1d04fc7e846e3d13f4f5a069cb2eb06a4ae9368ee99979aee038ba54462950670aecf282a3ef16cc1946da5e75a3d900a35d7c1e662747e3470a13927078fb4f4298475731a7e3f6eb 39 (by decide +kernel))))
          (singleOK 47 (apply_cert 95 881 65 0x1ee676441a98a46df4bec1b7ee6633b0bc0088b11fcaf1f681028f3bfa19971d5141e6b199fcdf14a940314d79d77d4abbdc5c809e55efe17a07dfc719cd752ebf8d266689b86e4df6fab3827af97f7a9450caf762c5ee7349126e527e28dca1e0896f4c9c6aa2403546764f3c33f6652cbe2040275207 0xaf35a9f5262fcd89248779dcf199f422a4db1f97d39158258316adf161115758ce685179219aa0a4e70ca528b6084837568961d3e19eba8cda13714e8d6ce4c9fa4a8c1d0f1d34c53e925fa72273b1528ac3b53545652062aebf8c82730e431d2afb47f37b8f30ed81ad330d9b59b039372914d60b7 0x29fedb42ba7f817a01a6f8e00e730a140ab71b607b14a83f8fc3f61524cb165a605b5a6f52bde86a97db1872ecdfd5b7ce30ffa0e1701ce0f84748795ecfa48a3d678633e21b994b8ca30f87d0dcb290e6dc36ddea3912238aab1aba5a96eef8139e68ad71155ec6ebe019ff13d537f0ba2c4f41780 37 (by decide +kernel))))
        (@joinOK 48 48 49
          (singleOK 48 (apply_cert 97 127 54 0xeab192c0a95277b6917d8a4b8a78f69af44addd4de71e6be0daf2d2b9b182d3b17c6c197e710b51aac2bc0c6a0974c3178c40eff71067b18e94031a5562b7b88daa08104b1b0e8c41aa442efda5253d3a83f414848bf9 0x2dcd64ea67e73f1a6de5232e6e3951609e839221a7e74dcf2165d72de147f16d3c3af1afa2f6f7e25d31927df4379dfcb13a4fba89d31c761574d96f5558ebae1b8dfeea34f96041ae04cc442e812251e97600e3d167 0xced60c9b298e36cf3b53616d52ef8f6884c5eba9ffe933545d912e16c01981e3a4f5564035a4373fd47956d78cb10b9c6029436ead1ec84c9339ed2ab86c1880f1f18a8e1a47ea81e7f2558bdcb509ba27e78dac14a 32 (by decide +kernel)))
          (singleOK 49 (apply_cert 99 1021 66 0x2f8c918fdba8f75b907cb720d9253c0256d2ea0ed034234f0bc8c381896a54a759ff3e02df4214d9c6bc1108e5357b2ab797a99098907f14765557e0a41a524e63ed0e0d5d8e994c568c89e4323f726cc00265a610455d9c445fe8b8ddc605926cd4e0d09e162c60e60dbedc3d3efa40422a2158e9e4f7164095c5609d2ab 0xe4652c67b93d77249cd407100f670dc6dbc62f068428b6ee5edba9b0b1154904327cc3edf6aa78b42ac5d43b477f406d523f1de680073cf631347d33c2d74c759c69643a91c471bc8163383e6f435e5fdab462e74623c77432aa646afabddf9d1dc7d43b0125d3b07699a2938ce63116596e15c3a289fcd1e94f7a527b 0xa59a43139c20c03d68b012ab0386559739af52ca1ca83cf72d779a376eb3b7a0a7aef2aca31eb3e112ba4e002d08fd944354ae5f5e2cd0303b1a712797f7b41389fa2096d2c5660ffe8db32411536752e7c98147235bc617b2cf233acf153933f968b5378762b2b3563869ad8ae664b15e8f82572e5523ad4d91e36748 38 (by decide +kernel))))))
    (@joinOK 50 54 58
      (@joinOK 50 52 54
        (@joinOK 50 51 52
          (@joinOK 50 50 51
            (singleOK 50 (apply_cert 101 479 62 0x22406e7bb0d8fc0cc1fbf29f75b7af9fe57133ca146b58eb5c960614affb903de63b31ee7a7534951ce3e9bfdbffc859086a4043bbe127be5ac5688f06a9787a712607aa59bd37159832c6f9360d98ab807677299329839cbe4d08cad702e7d52480e135b8b1bc2da7e20ee606705d036d752b 0x1a25ddcc41977c060b8b9a54fb7da884a955f2fe2c6a448811c4e27c437985fa07d7a5f783310b39ff7f11909ce5e7caf4b1e75373053ad6ce7bb9f1fa0ce0f039773ce46aa4ef9d0c9ca8bc4274ba14130a7dd480a0b1b8d1ae7255e4180941b3c54820b069431ca6b2819ef986afc01fe0 0x3670b935851e8ee2e8c999d619493101574af8028ec80a07a033418c80c6590279c9e906ec1f4ba45c74224a453131df1c8815b76cc14e0c50fad40ce286d1b6dcb58614b98989cb82fce28806dd9ffc1144ce3c966189c7ea538feec3be579b85d08d9fafa9fbb2721e6b1acca40986602 36 (by decide +kernel)))
            (singleOK 51 (apply_cert 103 193 57 0x24c94a6fd2abad75e86dccf7f5e4b5f9b64e16a522f109d02584ea2df9434ea8783837fc1442a99c456f42296702bc55f0ad58f951e7bbbb53d2edc5e034c846391cc48f0742ca81f59e186c259d2aca23f13420a1c215f9279fde2e9316f8f352947529 0x34ff70fb75b1a892a4da812dbb99c4b8a659111291f255ab1bcc64e2f6c5a2647ad0e5fd346fdba199616902e14adae1e47eed8448381ad39f0ecbfc940eefa4231a58745f6aa8a845da1f7a47c130dab376dd7f771949f85616aa32d9672034ec0782 0xa4bd4898d3334c7451071f15b45e1c6d6adab3eb16238ac2429fdb68eb82280d989524bdc3e7ec3fa4658c5f2c99b58e4f0d56d02020407d0fea0e31537c6da61cd21ca0954b0a646227d18bb528fd98e65cc8a0543b768d039e1fce30b5064942164 33 (by decide +kernel))))
          (singleOK 52 (apply_cert 105 353 60 0x3059e1839525ae4a4269449b610657e10c24c0881c48dd140265539d6010d4b1da1e74f2ae1e0f801a78ff70958672cb3f2e41808ca41d77fa209b2c230614aaea0c677fd419ab664e9eac17aa659ce127642e4b44011fa34cfd38c084b33b71702df59fe4e3ef13b4f40d5cabdd5706374 0x383cd4e1f63e10284177da87c643bb09bafbc21cc3f1976cbe3992e014d6879f9d1a685d994bedc75b5c08c1af4c933848d70972aeb466c9ee7965beac2a308bfe359ac5f3a624b1b33d94df6f0aaba877624355210b20c74a0146e81cd90104415b35179e94decf6f0452aeda306abd2 0xb0815c18f504949a73a01c193bc3104ae5209d4f5519631c28d37ec451dfe5de932b5e43b64fea217cd67e934bddd1bba535b60e03806888bc6fd5fce0592445a1903627b7b3b66b402a2f94db288ddc6efd7b87d13a37e176361b9935bd72693e886178eea16e8da65364a7e194db26 35 (by decide +kernel))))
        (@joinOK 53 53 54
          (singleOK 53 (apply_cert 107 379 61 0x33ebd8b1a7dbfff27c2d8797107269d27c0527b6b5886fbaa41f3d3fdadf0fa2a3722e5386d031fb4242136195db978ba81b193db6ac485cc62cbe2434d9a1f87a913e056ead7c201e672ba6d0adf8e0c04c9b6b90e967c07de6ed53a8cb7b082d26c6ff643cfcbc7bdfd766b1eefb83cd56354182 0x3725a7f55a692107f35b9d64b783f9906ace9d963e563bfbd0f677001ec772440c5e0f7bb8e4fcf0c3e1e1167df3a4a8f2033c6b7a5de45cec71a4eab300a03a7f9fee8aeb14f346f61ca7fea815f34c040a2b5f3d386f0b72d12515d21fbb25e3c9fe1205391600f3988fe5809d68f99f0587c2 0x1274b10b108d5109e6467f922e0b03daed190f607453a7492142733c63690a4d87eb549224013d2bf653ad917c7121514de6838204f11cc5177c3b8a0664fd6e9965b377d121ef8ef8d29ba85a98438e3ce57a94e6d9d2ea90caa0c4fd9d16108ab37aa6b5f7dd9959d835f12ad3d7cf0f5866d9 35 (by decide +kernel)))
          (singleOK 54 (apply_cert 109 83 52 0xc530b42ecc89e705fe55df5b53b0bad00896e73d1b401e71560f65a033fd14393eeb1a7f487f1dc00d46bd768fb99b11e5c4bc67235dd8ae6a4558fc9db2986c79419d02073bccf6672a164e34186c29aeab7d3df59153200 0x3f667173e5cabed58a74e27fe3e3810de73683dcb6d2e7e8f8928739b1b7344372f13b4ed2201802514d46672f665cd62714f8f3fdafd8b60342ce8d0039d59c5b6b60d76a7e8fa1fa870a1a9c216caae6a09ff972b89d1e 0x18164493508a8758e51deaabdc2594b23e29fb867bb3a257dde9c990652e914a9b948afe6d0bd26f2ba748a6b7c463fc48af483727b4cf1d1dd90f8cef78db19a3f75c4a18a4fb7f85001b3a3d4e063f8c4463c012053fd 31 (by decide +kernel)))))
      (@joinOK 55 56 58
        (@joinOK 55 55 56
          (singleOK 55 (apply_cert 111 691 64 0x3ab8c7ce1207755123d4965ea5a8134efd27c5b51107bf600ff9a1bed638966f80191236ba2e1b182015607462207f6a330292fcd38532be8df7b6a6a1d504f7127647c27e6a2081eb48866ec6358829a9ca1d6dc587b5bab21fa2297a0b961c78c4a5415c028557a1fda5c39b5cf168c1e65803ed6e91e553cf3a17245669c16df1623209e 0x1cd61595ae40b2dd01fae89b7bb8a474b6bea9c528e810250969789ffc599c599f25cc7d7651df40d8ee3c4bf6d2483e49c22223fdaa2e97b1e0fc344e85c62bd5c39974b1be554518dfbb4b9906572d1a6f15bcf0ba632b41dd776824a6e81f33e6495261aa5421bc1c81343f69f9cc07ff852139870eb458197a9ca97f24254618395a0 0x1517b6296b835ddee97968b03f0b9a4f8ab6f854b9e6c7bc50c41652bc313260f6cd19d09239b58d93e8791be138629e301af47acf1a1ff4514a2216ee64b79df595b0ef85c25d8ef7f476e8ee3a5e6739ead9fbbca5dadba313a630d3ddccb28dd8f9c760cdf840925bbf9d755a398bff0a3bdea293103169b26d253f708786362b9b53b 37 (by decide +kernel)))
          (singleOK 56 (apply_cert 113 599 63 0x20ce7b8a0e3c8af99e558ae02204b07df363fe56d9e134c17266bf7d1223c79852acd688d66d56c5a9b4dd2ac432e7bc2d316137b72c59ecb7e92d518562bdbb865a06a619afddcf3f91d9ba449c3188e46a0bd6c46e906875ac8d8796073c59eb267b8df11185b9b78495e732230c42c28943fc8dc41f4db4510cb4c78ff00553be9feb44 0x136452cc0d4856f90e5445107f741e3f2a6eafc0389c8214898bcaa4e753429d7a8886e361e1a3325c9102f5742c63a5f76da74a9beed627935f785a73b74ccfaef0a6f4305958e157c23df9c32d5962027ef21a83328a45fe23d580e183e01309c0013264fcd1e311d31ada28be8f5317820ee095b8ff30013e93991193f36d4a55d41d 0x6cb5957b7323782ade9914e606bccc13d8529ff45f0f8913fae395cfe7cf0d79bb55189d3565d495f8237fa058fdb6521d742d9235fa15075701dcd099c48508fb665784392dbf74eb7140735b6f9f148f00c5ee42c8b8a2c65500f96e227c5327c18e496ef835edd4072163dfe16fce5d3f03a52e74f0324f309d2f5b8ec159033542f 37 (by decide +kernel))))
        (@joinOK 57 57 58
          (singleOK 57 (apply_cert 115 1487 69 0x1f4855c88b5b21474f07c07454490d6a16581c02b1936aa7350665714de65513200c133827c920cd20cae57ed35a16e213923c0aa8eb6e364ec010728b85581ec57e7edd92f2b4d888b377d600531022af2b1e04f44291d466660216bc36683f944e32ba00c28c258d056653ebb116e6a061fc7d2c3d550f167e2fa7c968f93be21e8bc42167399f62775b8372d735b967cc28fd9978f7ca4e094 0x63ae1d4b748aba9c237a8802e87d123c2db5c38facc696e482fc4e69308b4123367b94dfe27b87d7bcb479cfd98ef6b75db19166e0bedc80ff1fe9d87ee2ddcd99f47104ac78e17170d4ccc23e69eb8c8176a1ec77f32a72e815b38ed30bb0da08881243c49d0fd9465742b67c3aa0baa4ee81efd0544da0d8b3d5d8f0c5b9e1eb99d6eeaaa1b9163f95feb64814fe94adbd4d86d7e07850f5 0x2708382a1809b3c1b0f247af4787f8c7b36c84765b0b253620fcc38facd7680d022c57c9256c0816c9df33db528c9eddeb77fb380a5ed8359d98f253183ca5374fc38bee4bd7ccdb36346f36340f99f47d9569756587169463054a251d90ead1a2e555f435bf9c34f4b987ceb55e21282259ac5b6a9ff1eddb313be773c98bb73a1dce0d83052723310fba3dbb42d3005d00ee0e9e84331aaf 39 (by decide +kernel)))
          (singleOK 58 (apply_cert 117 1361 68 0x72c9dd194b878bf9bb7fd97124fc5139ebe43effa209cd335532599ab5b4680f26ecc58b642b8b9e983814793974c8100b0d9ed9ea6f3a6eb3c3e08b6a3ad52635f578f4e864479503cf9061b6aa192442ca63182ee727708a5938b964635c2089722959805a44c0dac08b39e50c648b5469675f5c9e15d6f762e5bf9e948f03e0724b4e9535bb117500ee97097590b87639116ed61ac116df36a7 0x195b36a79e8d621bf61fec96c51fa928eae24732f869959aed604bfbe31ee07949e60f29a855cd4a0595b5934fb98b693fe2c2a0db19871838913aa487d43ba748bfdf3394c76e2267ad95810e72f33d0f8d7eba018a8680a81ae918e0540f8d0e9163f1ea0dc41941b14d6d1be8840bebe47945473b5251f252b10d78c14f3a22ffbfdea9e84c90308a8e08489061729bad734d692da8f03903 0x130d185ed9c0583ec6ca8956b6e3b9030be4847c5bdb65b61ef177598f53e9ef3bbd2c48828e1061e33fe858a550852e017a72eea01fa20bc74352007284d266a91d7241c2e6c0ad93aa5cb0985b0f2f7b7af6f9ed1268d64f707abeeab4505cb1115a7bb14800dca25fb06cd501127bc72579f974f151ffffb4e052fed14e1eb124fb79adc46f846a8f300cbb407ea4bb654805d9dea0a7fb2d 39 (by decide +kernel)))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem blk59to76 : SpanOK 59 76 :=
  (@joinOK 59 67 76
    (@joinOK 59 63 67
      (@joinOK 59 61 63
        (@joinOK 59 60 61
          (@joinOK 59 59 60
            (singleOK 59 (apply_cert 119 2213 71 0x1708dfeaa8fd304e4c43b46294ec0ff18af5f3fa812e7f6c45447c3fa1400c2b0008e8b1f87b1b78c236681a7166f6602b5b4877a2bec4a3026af737ed4ed3bca137af52ead3452e5516738e354ff8d4fc104661adc9fe61fceb9b077199dec4520a11b78de6a11121d7e0a977836b56091214ab13e520934072f09650f47b27898c0829781d3251a828b05fffd6feaa11f0a0bbdedb5cc612a427c3b9eacbee350bc37344b205134 0x2f491d568b4e8172438e4ed6776264e77b5cfa98bff7a9762f9ceb1875086ce26b9fb8af0b3cae2bb4d2026b4d8bc91ca620f1d47dc4125b81e396d792893553cbe4143a670aea2ac3f448517d1779e0021cb2ecfe3b616ceabc1b45150a8f3690fa0bcd06f58101953b5e9129f0c386eb7de01c82b19bcf11a0faa27489df62c9436976092014c8738a91868324de39d7816c7ee31c71d24fbc124ccdac1bdeedbca598455da9 0x35289d21a0921c9574b1a5fc3900fefff6b8fb017e41070828674101191fe6646c5565c7cb274121af59e34121a6ea6e681bff648e419f38cc6c0e1ffacfe0f6fae313d5a015c7b5346e97951f36de75dee1c49f0312ea842f1b479bbe9ceff9b895084fc880958bcee734e9ea43358d408b633785a38a0b2767ed8d3cabf6ee7c5ee320ed5f56b0de864cff5928918f23058ee37a58362a47d3bb0d1291b2eedc8027c170653 41 (by decide +kernel)))
            (singleOK 60 (apply_cert 121 887 66 0x16d11cf2ffd3505c3b16a121dfaf1ff41f1623ae185f6e784ad6e6597f16485911df2643ff62c471a3d04f46042bc12e9a16dfc06c3bcaddebf34fb33d18d9f553503cab6ddf83ac910b8e9e3d6aeeade319db56f9927d298bfddaa9c2fb1ec9646d2981991a381f6a08df74008e04b94b29945c72a78c464230b361b04b1f531ed5d61470b18ea1874ddcfc5d1a6e5e712d523df4cbc3 0x8688930d517060a9e4d3a260142f08d60d261477d9661ced04494b06d95f39ec841145a40c7b29836066064d3c820e032b56733c08ace8fec1f54fd26116d506f112f8720b4056b078df61eb14d2a773daba89dcb66fb73d6b175bc8f2b6ae07baa57c8c5d8b0dbd588be829f8ab626d3a3b97a165f0e606d7dc3856cef2629d66f46b3088f967df3ef7518c4e2b7e2e0bf76629533 0x201b1735844109f1b8c0909aa7dd61e12bd05c2ab895e143ec5906cb0f40c55c9478a9762d5cd2514276885ade5b9f0ad7d43c8df7b1fa24dd6e4c4727940e93a90f8239863d743f09b9a71fce585a98138d4b3afd71f135606f247d7a1dea5f37f5ec3c26fd6cebabe651b82280bc5892e287c4dfa3ba0079c635c04b0e676e97aab573d77249bae29b3d50daecb81c4109c6b5741 38 (by decide +kernel))))
          (singleOK 61 (apply_cert 123 2003 71 0x7f5ac7242c0ee329dfe1ee613e3537cb5d569d612f064fe175d8d4235187ff4648da0ae38662a10b483065fa40ba519065af90f3499e8bdadd65af91e2dc0d251eecbf2445fccfff374c6488ef480c8a06d4529626f9349af19bc91fd69daee76dee32623f39ced60b47cc803700f15721a58c43763bbbf9398a7682d0460190c9edc107e3a51fe3fc62c44e13eb2affddd3deda3bb59ae185c059dc8543da3e81d2da717ec7147d4562b6f 0x124dd69b44bb2d953fc7d3230a838ba9aaa1072a04a05f8b5b3e6a3e9fb4ecb585955ef31e47eaa9ce28f7c994657032b44636f99832e9695df87cd30b0d24d192bda81274cff06edbc289d1742ea87404d92a058f4c01a48a52b382a7265eeb2840b570369a79041d02738a746bc1c9cbfe0d102c514783fdaa19e41f6f7950a0b99eae5b1d74192d456cb7fbfdc069c316843f59b06929709f7eb479af49b8ab9657af82df96c236732 0xa132b2317c0a0afe659f35aad65bc9da4ee728413bf291bcc97f6ec410a20605ff5df7d680c56828b24fa0101817bef46373a313b1aee9d59167e68305cd03b933cdb1a3891fba9f6b9ac4c3c1e4791117158d58f6b0ec2699dab85a90903afc1f83d82d891f58e8acc29bc7005152a7e0f09af1d0a2854e6f1c1a5eadbd64edb3b86cf2b6381c0017227030e666b34b9bd16dc8e3ca79894d3e8eb5ab38896d139043e4ec5d82ff4172 40 (by decide +kernel))))
        (@joinOK 62 62 63
          (singleOK 62 (apply_cert 125 3313 74 0x22f681b414ecbffc938f1687c137cfcd3c19e051d968d5dfa7614efb944ed10d0daecd0467130a790da74710f1bba35ff533ee74088ee3009b3e603fc52ff2ece6875779caeab8a1a81b1d0440cbb5423a66baa2b76ef1a43a4f22462c097c8692f55a6c4355cfcae6b3b3058e15b252b5af1b4967a520866ce273465ed19d4303c46f603fe3de4f13b06a1cb4675df1bec96f9cf5801770dd217fd41aea2a0b77bdc735c33db5b9e2aa409fd057a52aed0a78e02fca26988307 0x2e88a8bd8d679921d51ec1f2ea75218e1a1bc68128453868cd4d9e4abaf6d62e7f449132fd611d7d4de0019d86e4d4fa4c00d42b122d40d56914b86285cb097b94dc84ac3e6dd0d09b92dd86f9fe098d7a7adc8ae0b284ca387cdb11249897e955a23abe05e7d44793003ad54ee203ae46c86644c10ab05809625994baa785424c983f903308d9f2c7590a99cb6eab780d257869d3d7509f9c1eefb8a7882590f2c4024fa71877174b5f165b9f67ac0907cc50e579ee31938 0x1e948b3da3d43550df772ff9f5eb0690638eb8c71b906b8ad8d2047a3850f2958cae43ece6e4bce02f8f899e51453d46307b1abd89a234848f1c9cbf4c1f7669d9e942ca5633ea6b40d5368a00ff3651d40f56c51a9a561768ef2e9312a770a35db4ef1e32e5044ae1720e77f869804b879bf9723dabf569bc645a56e014c04130dc7868c6a80e017c5adf8d470de0649e3e3c16d707ac54b3abd39f1df6afadbd8804dcf835519aef41b717e28489d849ff84a919c6330be 42 (by decide +kernel)))
          (singleOK 63 (apply_cert 127 449 62 0x17a08051c8594a3f37802e6486e8ecf078f4ab1f78ee7f5100384dc0de1006f6776db6c6b2f14eba81af881da92aa170a97a73cd5944ca6dfb0a8859e24d0d77e9aae29737d8ee3a32e80c8004c9f8a2a535522d50e70fa8aa4d9e33a32e550bc6163acbaa77a1f39515d62ec375ca5b190c9bc82316f12c64846ff0917cdeb259d116fff9351588bf67081193ef7 0x152ed24f307c8135bb1521d646a81694010ca9301ad2031ff57d7c873348ca215077b6b798ec417188d7e50130d139a45198759907bec0a45ccf00d270f81cd7833a6328a10a3cb81989c49555a4c0be6c9c7093aef71701b559d3993650820e4a7eca907a6648d321880ca8eb5d4ea2b7e8e95f20a1e7100f012af473aee51284646e3a5dbeec007bfac637e09 0xd37e972d77da2f88791f9d21e25376b9312cb5602176340a79161b115d80f47c2d7827e67dd6ef75d9a5f0d645fdb645eb8574d80d2c533beb8c52417d0754a5f90f01a762a80471a0be92474ea337ee5caff9b07e437b5695ae0771da5883b7dbdbd6100c84b427ebe1dcdf02437507f0b4ac42abeb46b28633273eff88834806253a2ab9cdd78f042e4bd431 36 (by decide +kernel)))))
      (@joinOK 64 65 67
        (@joinOK 64 64 65
          (singleOK 64 (apply_cert 129 233 59 0x49aa512e2104ee6d4d3fe6d260fcd5bb8647ff2910185b6a7e9b37e05a15db1cedfc5ab4e1113d09af4904c6ab757dc9744c62226d604a460c6584bb0e2eeea122640f88c6266cf03d73e49d3f2c75c4edccc5e0c27a6e4175050675c8013769da468d9961d11820cd2ba931a05b96ec9b6c6b2f4c35e3fe1719cc671cab0e2dbb 0x5ae0047132456e6212319cd1420addb99d80f9fe2e7e9d18402824228b5a4344e211cbbff11fd8700565f8a16411396b2aa808c67fe83a54bcf304f5d2a29bfd1b0b02a7ea19e92e16460864039e8269f1543557d4f4ee066a9c878ae6bf35e8c996b2e614deb5f2ba4e30df29d251c282ed1e32dd9d4939b0f3050ff5f7ff01 0x2755d9060774833572a590e4fc399e699366f18252bdcba2065f81b1b5fdb406ab1fb749803b369b0dfdf0f73c8f18d35aaf9c51ed8adb94db69d9ef7ff44df56e9ff822d0f7b951b0117976035ef2ecf078fc359e4786ecf9f1faaadf472c95172e0fe7ea7b7e48668099528ebc568862deddf79416a2f5aab7e583a644036b 34 (by decide +kernel)))
          (singleOK 65 (apply_cert 131 31 47 0x7653b6172c3d77e4626df63eed1f19035c0109267fc1f5a6ac7e2e54931eac7e52117858957ed5d96457b8202e64207a17a356420b9627827f1576c21bd8e5518026f421c22a736605182d3c98b0fba5a3cce 0x5e186a66eb3f4fb70f67300185fbfe7d7f8af2d080a61559ecdaec501e8f8c2d9f37010a197de7388855b319a33bed34ae9714e0c35af68de170a9a233252286d7d4ef796f4c1b6fa572615760f11b37903e 0x28830af17394ae13e360535a0835195127cc297392776272b4826a22f075d1aa3faf1948530865a6192610a13b685bd70e25ae52537f8fb01c9d5fad533ef559889136c5f87b2363e0aef8df923ca3b5b3b0 28 (by decide +kernel))))
        (@joinOK 66 66 67
          (singleOK 66 (apply_cert 133 1009 67 0x8b925949cd0e9e662f9904d078dafd57c38fa0a3c21aebafa422f0f652589f82d94fa091df2695d99bb111d57f1bd4d4593083b3073b1e2186ca8f59e64fc3b1def9339afef51eabc03f722d1d94447bc2127cfcd17de93af7a0d36bdce24000db9e278cce66e2c0d515e97baddddfd7ea9292b759ceacc582006c8a7b359fc6dff8c9601a36f047972e248c785fbfa4e06faa226fd5e6636ec5fa21e061fd74cf7fa708c72eb3c1d 0x2ce07dfeacebe3a8f875976d98792886947661ad6691ffe96d01534a7381a5ec3a2cfc92ed247fe36f788f3bc473df9a05ab9c1f406e027fb3091ef4c835c76fa848b6e7049e7c2c90ed3fc9da9a672fe1b45d04dffee1c312ddd393d8474aaa09da3233d67d6d2810d1c2a1b202f4e7989e94862dcf52aecce8da6360a181bdc2f79a3cf432029dcada28328bd8236680b91cd252c9bab0f9bc6bd40306678e25453c5608741ed 0x1373ef1cdf3e5f72e8c20b41a9b417f182426103d7bafe563582ad036dadec3c510ef34fdb3734c6abaef5982502be705df6a3cf5da6f0cc2ed78c57d0dcc829904758bdd544101e2a7b3b3af49fca71df22cd6f6112521a740dc49d64eb23991c8f56288fd035401214faf6b974f0c17c42a7ff1ee082b65790d46f80ae091e40ca2ec93893d4a31bc5bb5b90f5ec13ab3853b3fc09d038063c4385f9b9c0a6eaed55422744dad 39 (by decide +kernel)))
          (singleOK 67 (apply_cert 135 2477 72 0x1812737ed507b3075c5231ca5465077e7b01effecd37c172f15412a76ec7b0e50a484f4f4bbe060b7e5ed8d04160daca93a48705493c3afb27447a59c36ab8bb2f2c0a7f8e01e4472f1d8138e8359fdf756e14d807dc05c60ae82969f0717f826648ba88dafbb30bf10af91f039fe5ae810be61c0ef8789cc3514ec817f04c17cf45bc846612bc8dc3c4eb032b7297f1c83f304c94de78e8aeacf33696042467162c549042ec5acc0f8fb923e1512d39bd4582668de24245ff07a2d67f921157af7 0x2c33c71b7f4974a21a86fd05d32e466dd819b9a26ab898f97ed0bd4582abb18819ae20c0df10e327381bf4a8cded569486fe4c3d637d24aaec263ce0c32ad6bf4b2a6b4b7f186b816117b2a94574c1e56908aa64323071f112a7f42271b068f1b2f3f7af92b52df82966f13a82735fd4e08a53dd2771c48d859e8c160d021acfdcc7e1e1e4052bf563dc0b3dc7e34fd3356284c8f81d18c0515f856b72d8436b67354c2bd113b2fe40e6d768d1c591b7548d478aae18fc6edbbb320a9195e800 0x1246f2ea853ba8fa81d38caa7e1e79732bc790bc05389e6ff5394a2fce079c54bbc4edf91ac9932d4400d8e2e7b7963d80eaaf2ea939911dac93d2ff1aeaaa421af10815484ba6883d15e8591dd26aa7026668635dd96c568c295995a22787bee55bae317bc5fdfb7158ccf6e6fd290bfc0e64a59b3751bddd9b4e30142296afcd5dfab74279e16736db7ac203b924e154839b303e5510688508880ea69be8f8624b7f8ef1e3823b3e69701fa1a7afe2511b2d8c92daa93b8f13a286259857af 41 (by decide +kernel))))))
    (@joinOK 68 72 76
      (@joinOK 68 70 72
        (@joinOK 68 69 70
          (@joinOK 68 68 69
            (singleOK 68 (apply_cert 137 331 61 0xb829700b52e903551db311e94d711a5537a49d37bd5192fbdef7a9325073348bb065dc16db14e772793345df78428a0cf4a90c13f84706ad99e0d9471bfeb18f5841af2aa95bffbff9eabdc564b47448978504383796d49ebdaf38254a9637be0b30fff2a94faed803bf3e3c1550283740bc155e389357467040126620693870e5a0be6e120454db9d9435265c7ef97f20e 0x105911d8fee7e0f4dd772069abef30307c24eede9d8c4efb694f6a24f6aa24e39b994badbbe8425373fd9e8077e8a5eec580a4a2cd0c4cb6a9c688061a585ae18d850aa99541e3b1262d69666e033aec97e6a965940f040bd2d6764df00c558347978bd6df5e40a53e7f0303eb2b8fd907b992145e423854ec341772694eb7fc49cb22fd2e5e8d61a144b643d4bd44f11f 0x6cad9049882e5927eff8f2606fcf2b5e1f3cfe20f392e9eff0914023c229a9560e05e4d7fe84f8bdbf2e0f008dc5c1e48427e6be1cacdbebea2324c2bb8e40df9fec7134e66845e10b8f44fe406edb69dcce754ba87c2d31e2e2e22b27fd9221b66701ea672fe7c8e9904cd8d1b5a2813785a2e6c0c6821b41ea284621f2f21ac48063295e7b5b06c2365a80004e23934 35 (by decide +kernel)))
            (singleOK 69 (apply_cert 139 1151 68 0x37047f68ea77a99eda34fe8d91ad8a37121fb5ee6c1cdb06fa7496bf1bf20b08872e8e243240e397e3d2b46b9970dc4ab409b236bf9fea494b8525aaa49b07831da19d0b5de45a8b78af57716f18739f585bfb64c2f19e83a94e430503789a73a149ad52827636b31ac6dde5955bd9539b286a6d25a41a5a5ff7bb8434f504616bbd3e26b590d4fb31c593928e86512355fc9592ad5ad482e8fddd16a0c2873e511ab123bc20ca20a52cbd59b479e8176172f18 0xf3b2ef355c61b344a9de9b5a8b2139f1d624d63a2b161d6e93b8dec1ff662d773c291efd388f6519f3708d6762c0fdd65f3c11dfb8ab298678efdcbf8acb64fd027554b484f50f82ef77e8988c4d0dbcb985415de8099fd2ba200926c17d1939c6be04b7ccfb1db69b91f00ed9c6f9104a4508324234d0e98dab363a046ee64771d115459cc5e0dcd55c1281b11b510c83cf4c1e0145f962bd090f1ea4d1e970c89e2c6356943d13a8f4ed3911ab9651e5da 0x1c29bdf01f6a223bac2bb0d745bc11d5d709c23f156bc5343689179835a16ac303e5203091d466a012e18b7ff1d48a9ee110a76ada5485598d905e9b048aab6528dcd10a14655d31ba8c266d4869de65c855fa4b07e99b30dae4cacd84b0c7227c9fdba29c69ab7bd2841a6d3299e9b5ae83a6b31b7e82edd0b7894b1baf0a00222270e8c58e0673b729d74f4ab4f8105f20982077886379580aaba30a6aa37bbb6d5dfda3e223c1e6fb184d010cef070402 39 (by decide +kernel))))
          (singleOK 70 (apply_cert 141 1381 69 0xd06ab227eb9f644d89c1dfec864ad2aca3a175bd053cab61c5fdb19e36d556d3d81762d476b1cc9ae4cbc0930588c7f1f6f0150bb2a01b9cb26433b771f4d4e83a4db46a0fe75510efb75d0213194ce064677e1c351ee359ee01fde73dae63b5c8a6e263b7c8cfe67b42d8faa793aea962184af8f39ba150fb58e83a55cee50cd4d3f66300867b1317dc868740e1000f0fcbb6edc96c55f117f93a3a756889a6e407243f32fb88e7de4ed8b2b6835258041231498ff65b26b2bbb 0x2ea1165c70342ea2985d976509f49ee5695af461b04c694caf2dd5ce5bd79a97185e3a6b9a6ee24e80161bf028b642fea842fb7bf4b15d15201817a0aad37fa340b9aa5e434138a6b3363585a5232bb8959a2cef9483ce0f8994d3bc8f86a6da50af5cbdecd3fe667c03b77a919c22938eef31c4418fe69e59e42a383b54614ea753f339d1008326ab01fdb41f39f1e88de6065165990bf50feb41c5eb1e938bbc5c52de01f5f2327de36c36513dede5d459122fd291bc4515f 0x1ef551cbde9dad542823b932ad420cb573cd2a9ce185adf9c58696fa1b0dcb7be8dc769302425c4c2203c2a68cecd1d06a267ac18c84a9934fc931f59e27bd89b9d5c790f49157a4d6c26d93490a9c08c91f7fb7f2d47d596f400494f0c9eaec0c66beade720ea05a0415e2a649a0ea63fef590443a15749d6d616149cb01945d88297fba12932e7107592adfb2a10496c795cc269bb135ba72ded03cdbfd5ff4790e0cd7e9f029344b66cfb1d06bc31293db9d21b19f4f80e8 40 (by decide +kernel))))
        (@joinOK 71 71 72
          (singleOK 71 (apply_cert 143 4289 76 0x3191f231709f4885eb3015c6e2a979214c023b86ffa31e080ace0fb8bb074f16afc8f8c77b8a21c0c39e9d69f4962237664749ff9084b99286b4aa5dfcb8257adbaf9ae901b15c2083f5450564564b35545ac7365eb9e34eafbf8e608de6a9043aacfb7111247ce8d6b08278109ddcce236a77d6e0b137582333f1b2830a06cb581416be733a2bf5d4ef928375b16655462b28d3acc77ff67f2d81dfcdbed2dad6c6cbdb550f68d5ad73d6decefd5ac88f3f1cd0d9714c02a180e85c9622ef7fc3a42d044455a604be32d0fa51f39462431902c177e185fd54ef79 0x328a0300e1fd7287eedc7666124a232d9a6f431fd45215ce8d83ffba6a37c96c94f5da91a0910b7474a30b8a72a698ad089260bdc762ecfed25ae891504966fe575457688e9c132b6888a5303fa8b9d274f3d8d000670ead995ed060a918e091866e025b2a13ef651480ab87c72c0199f0182c745c93c668ddb22243064d756b1d718bdc5422a2826d88def6fd04150869f6fbcd3f23198696691600b3e37149f14ad32794d8d781fc9ea2bed55a706b8f54465d55f66ccedf2977d98cbb9b68c68857f9a92db181b2cb0406ce5c99888c4408f4a289397a552 0x2638f4f64e0556d6b4046b880ad3862f2273f2a36853dc4380858f5b27c32fc81e0f8151dc5ca3f16892a75dda341f50607d48903e11c4cca7d3cca1007e41342fccc7a30a5258d51eb93ff6defe2d2a395bc53937757291ff23799dfab91242082b1f39dce35e49e5e2e4a98303da5d0d297df4c23ade8c3b4fb6844538545387c7e0a57f3ae73b532ada0b090d320358e2d982e5710c9476a4cc81e44ee95a527921097b5c08f5f78e25d3ca40cd45bdd7365660e2605c5c09b698b20b813fcdc3f268a274ceb6a97010dc702763fbf7b802678b101b585bd 43 (by decide +kernel)))
          (singleOK 72 (apply_cert 145 1093 68 0xe34cc592cdf7ba98fefeaca65edc8636e993e54034ce29f2bbe78dafc74d2c69b05349facc9db2622ab5e6cf0c38d246181a049d5c5e7f5d5917a88290a68098529cc6da27f59866cea55e73dfd74fd9ecf10fb395b1f3f2b833bfaba1114f17d3ab3315d5ce5d2ffb91d259a7af4254312ea775c31861e1e18d7c9f85a7a9d896815f0f2cde45038bae07b30c7a62a2c06cbf1e791428b1657fb3921a221284492e02298e5ef095853ac3b20be9c22df8d50681feb3ae4cd65 0x438c09e2c2964536aebf79e805fd8bcecb4ea8dfb27c486e8f13538b8754fabdaf1c86c2a87ea6090085c900e2a65e68e9db6257da2bee3a680aab5c30b822b9d73f60f580a89fe8bbaefa292b6a1c1907fb491366c6188b75d72d916e44e5ec9972b249545280932c209ca28d4f64908027aa0056cab67cbd712de7aa540178654928f5c8ce0aa913f850c7d57ecc66c9ae2b61fe1ac492770e8e6888fdea89527dc96f8975b975e29f5e863d912785b9131d3003cb046f1 0x1abaf4a37e0be51e1105131c04ea17934c2078ad4bdcd8bb3da3c44f91da484f1c80805f9ee2d8967a69c813d3f141a4eee93c727b2a4edeeb53a8065c68153750e081ea84df561393a211f6233a34956ff28fdab3678d06adeff2e0f1872663d4eb3baacc06d4424fe40dff83ed974bcbb7abee48b5ebc2b9daaec530f18d53e5f6071450a2a504189ee6497edd8798f68574bc44134870fe316fd3ff931c27294f16eed978f7741f2669f83d405aa11c80643220822435c 39 (by decide +kernel)))))
      (@joinOK 73 74 76
        (@joinOK 73 73 74
          (singleOK 73 (apply_cert 147 991 68 0x7c472024f92adcbc3aafefde18a06128d8b3aabe06f9829a42b158e396f9a281edc0289110c816c1c1f7132936422ee8aba8ab829f5a19d436c46c1722fde907c495617669ef104ccd454582c07bdf6c01edd455be4b400326eb674939b9643da09cf09077e9f064a6bef816b76446d6165a025cda8d4e174510551ec42a2694c94133207e78610fe568df918fe875ed5232d37f785748a6d8e93ed890594e76e78af5a582cf0a828c1d0d84d359a93187c82ec08aad80acf89 0x29c0559aa07f96783586a43a61f009929fbad36c0d2a62d5e1dcbed63e15353c2c6bd65d7452ba8fdf4fc7a113b92f225b67e7a13117d95ff7dc51adbbe8f0e51783a52faa9829468ebe506030af4a0598e197780d75ee4d08e740e88bc4a41ff3d5d48597b1699d73d92519eff857ba646ed6b5d0785aff97ae09dcc8da4222719715a69cf8c89f28aa10c3d76410b03119fe2ea20db7d2033d0dbff2af185c036b2fa2f16342768f82ffe199c682f2538dd632519c49d8a 0x125fab7313390545366cd4d77a0871fa4dc00b752fa61bdb8b5d804aa9a7be31984ebc1aad93c87d6253c1131a866b767c7b9d870b1657e087a60a10ceab3e7b2a4e03412bed631fab05b28785b80973f714b467ec644fb2ff8c40f8243cfa31a89560feb743f4cf23a86ef02170d323c61e985e961fec10dd6e2b18d09d4b641489bf3677cec5f6aba275d47a25abe8d61b84b29d55b12ca92f927ac16004466b76528a1c5d8e23bc0012b46547003a0d6cc037eb080f6ef 39 (by decide +kernel)))
          (singleOK 74 (apply_cert 149 1327 69 0x5866f2cb772625be600d43c299cfe179c7d5d03493d6b10ad657b26808c7243fe0bb27585c34740230c78f6be5aea03ac50c4d0a435507a29f643501ad5c2ad69a620d3091c4088947f7afc04949fa41a212533089f56b13318dd23ee87d24b35e0da8b0a8eb304df76e92042ed29890e31084d795760a05e92656efa14a8308638f5cf45dc3af1abdfa70d291c5798babc55df02287cee597d15a846a51504595bd299bdd162dd859d7a38b004b4461ce1b9158f1c95aaa790f88259f0f0ca0714d83fa 0x14ef2b607a2feccf0cdc4d49673d5b9878ce011a2aaddba8b8e0adb6e0e325b65cec13e9ada37039791fbc054182ec51345644bd26cda0ec7ae2c79835010620d7224aa3e6ab46f89522a5efb05c9ead2f8afa87f59dc00a136e1137df91561562e037084320deed12f5076b7cf2d1d9caa4cf9a6c96ece852d8e5ca996887e10f47d39c3c28a050feb93f8886ee1084441f620ad0ec4fb5e619bd03fa9dff4cf3d75afa7410c4a40191bb5cdc095101376153c5d7b8698c7114620aea8ae9ba7de72d 0xdfcb465fa760e17cbd5f423fb10c7e77c559121c3fc3a420eff1fc24784d9ed37d3fc711d05f967b512bb5e9f24ea8a1a5166a4f5ba5dee2b1f6e4a53ebca59ba8f5671cea1668d22fc5ed54b3fe26288fa7848242cb5d9c9b2e7636424fd7490e566bf75de8f7e414309c7f2b4304a5508af38c757f56dca89a61a32e41481f33c4f7700639ae1644bd6e73dfbd3e8e47f1cf1f3d6c910fa9bad89a7e213cca31a9c9efc68c18d8980ee37ba4a0de318a25735da16ddb98f657bc94edb5d579ccb19 40 (by decide +kernel))))
        (@joinOK 75 75 76
          (singleOK 75 (apply_cert 151 619 65 0x7690ca79ada745cedca170d880325f252932eb1b5c601b2c3d128aace9dacd44c921cca1c49fd6395817258da8e085ede287f15ee41457af25ab526885ee2ac1631d3b1d734142ca577faa6ad1208b1689e1c6f49eee026c20d2c138f3fff9d6a141065a8fdb8443cf4637f900e41c56487864425afb7d6e9811480a870e92b43cde6f962afbc11ae6cd62deb6152e50e4b46c32434377c6be039b1f07b1b77ebab56aa53b26183ed837f77176e5972d875 0x493b0da92f5d74b8cd68714ab2a113893292f577515de9dfc7a1ee2adba6539e0ef9ca8124373cd08fc784f12777549ddd3e5e078342ad73e469eae02e061d977a92543370fce3d40303a95cc869fcf967a691f99de677bffd6da4748e61cebf1227aa155f373b90fb2c9f59553d311f81352314ab907ae7f42cc9b5b478ee3b2c79ccad8454159743137d536267abe49171c69246622df0d18363b04c7319a105f60b050d3ad748e549a21919b69d191 0xcbe91067bc656c22451f70efd51c76ca4594fe29148cc979c27dedd363fa9dde72f3ebd32f299d797d067799deb42961f963d7b658f53971358f8b7c88813ba8b6b595c95339e1003b005dc82a7438ed4c81bb35bb18f066a1191d59c9fdbd61615d652750f08fe5d869a1d5eb005a47cb94b5a8c21f9c50490af224cbd5395dab306a9740860e55b5021888931c685047ee01746ad6bd147fd0ee9f366f878ec815ffa2ff9983c69fae5f88e28d068f 38 (by decide +kernel)))
          (singleOK 76 (apply_cert 153 23 46 0x229e1af5325c0183f59e23867ef99a114a0c7dabdeac593f1bb7dbb06c09ff4e9e9f33f096762158441061d4f67cc1e83fd98fbaff46984cb6c2945d853e1a723305f8338db5a6c5e17d0258c0a7ad0000ebca1fcb024233 0x230487154fe7263631935a54e3f6b0511d78927f94e31a65014688d21c2f9c196638694b144a281149b7090c46cebd75578a1accbfda7f89266fc0b321342b807a3f54ebf6c94c1fa854506099a883d5377a1094b2f0925 0x3dc76bf98668bca971bbf6a144afd32831df3efd8944ff47651e4b78cd83d065b8c1350a7db8893ef27acc76f78553961460c59bcfaea922108dd3046b80fb0e9513342a741f9c8cbba4f0e2a62d23b737f189d8ad6ecc 28 (by decide +kernel)))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem blk77to95 : SpanOK 77 95 :=
  (@joinOK 77 86 95
    (@joinOK 77 81 86
      (@joinOK 77 79 81
        (@joinOK 77 78 79
          (@joinOK 77 77 78
            (singleOK 77 (apply_cert 155 2243 72 0xc204039bcb6a85c66bda14f0fb51504ab75c3719bdd7448139b2f9ff04ef3ce8f8735b3b525185f761e87a151d6a2b467238a5c691b10cc2730e90f7f3137efd47e0170ccab77c40e404e646c24cfa69b73c9923070f5cc322d1098f2f2ea76e745e4dbe7f5a9d80ca292699ba6e22cf40186c6cd4e83109363e3e77cdf7d99aee3cf4f1bfbc3586848b690fc7ab64034d6334a9389fe01dc903589ac69a2b82ff9334c2f1bb48c03a190c465ececf8fb99d931e6e332e265ef7463455d1600e76709b45bbfd25d6a184ad3bdfd82cac2c1dd6c9ac15634ac519c 0x193bd49b790fa6d9ee5da2fa5acba67fa84c8a4405dff71d9be4330a4ddc5fde5719efdfdf612a35b41d9f4a8f302ddfebee03aa8f4d4c0cd3bd3171aad564a21182bbe2bcd36dc688fc92c1069439a2742b613db51a21e50a3ff703ffa7417dcdfbd5511923a592b18c190cc55c70aca200aeccbca53ab8fed91f6d245c28ded989ec53989a7047de51d9b963c45ebe18b899dc1776a2d8b0c165744d313eb60df10f30597475080fdea35e6e44689ef1929690cff38ec65b136d6c6a7df272c04413649a7123da7e808519301aa198302f997cb7210e43495 0xc04de6359b9775ad33578657edc4c2759e9b2e1ffed46cff49c9f0c1b2f6be729f6dbb5efd1f12d1572b1c3a1dc1c1991208c16ff337c53f3381c99564c55821adb03640efce17ecd74257edb43db6cd9bc9920cceb7650a65752167a2480f1343ecb07dc95dc72768322420aa7ae839f0cda11b047eaab0d62ca93e921cd06c30e2b50c49edfcd980103336e1b8bfd913d5f1bf1d919174314e77a63e3c3609f62e720c5510489f2c782316d530c12aa41fd96239cd3295bdd15d911ac1e2007264fdfee08ee40cb51fa77fd324901664767e3db9b43227bb 41 (by decide +kernel)))
            (singleOK 78 (apply_cert 157 349 62 0x87d91cce2f26f67c4579c51d14b32bf887408bd8a2c01825f1fdc67eef5b14b3c48181ddebae59552752dadd4bfca46b3a170a49dfac6d239decf99a05e10142225917297321acf923cd77ebf602fde76555da64b3776c16f434096397a41f1fd904aded71eba22c877f82f5adec59d612b549848ee94d0543f2e504e2728ad5833bd5ca80cfd71124c0f9ad822481e3926008638c49fef082e6ab304e567aa92b93658549fdaa1e 0xbe29ddc35d115dfd3535384b2a8304b0eb0f9885f8366e6b2d5f89095400ff8cd08ea6bda12fdf3f47e900f2c86a6ffe1eb9ff8ef23cfcc1eb595cf35bfbaac496f5ca15424d01dbf6b0e78e055c8458b51c3acf02b68b86c72e87a4e004c177ecfcdded859ef3c0906894a58dbee56a4242f4295d86dcaa162d922e361cdbe31610d7956106ce7c02dfc7e753ec8804c1f4b6664a99d123c720ff9c568b61811aa26bc9150e24 0x57131cd58004cf0e20e0f5690228d190168c8f8f3b09d1c7752383df0ca75d8dc7939e2bd12c8340a05c5d1788343520b886ff4a2c248eb99dbf3ada7a18f2cf48f5bde5e90cd45df821d91e47f8c22617db05efbaee180af5be60bbe08717c5e370f1056413dc02a5ab30cbb1f0380580bfcef12cb34027fc2a6f7b4839d723a8922c34e5c2410c830a023803448bb3a41ff2a35eeed697b27fefed9b9535604800c51d964bcf 36 (by decide +kernel))))
          (singleOK 79 (apply_cert 159 281 61 0x31ce0e0197f4cbd5a6330cd45974d6cba94c94c65b68a1cd1ea1bee6f04d31caaec3013690ee961200db525b07d07e86438fefaac3dca790bddde51089b6feee1445bfe49b7a914b55e1386b0437e19b7ee940681fbfba8c444675b1935e9688de534ba1d42d6e280606cebe55569387ef59201f548080a19ff2c6fe8dc7f7c13c78c947ab1f437474bc0fdd87942c9e7b89c1bce04914f8a6132567f83064d10c5e3a5c 0x33f4978040ab8cdc851a24e7b28d4b055e304677b5fde782280ed3dd23452bab6577cdc2bb1f6a6e54327e8805bb69e77f68c607f5206d75a778b763558fb13b0b6604dc47d0b07539a0940abc13c9aff2fe28943c0371d4cbcb3b847bc9afa5e602c0124507ea6247874633f3e353f8fa8e44529a550428fe448abc1343981a4a5f3e88bed572d28779a7bfc04e1bad2b6db814a74c635de80f186b9578d116df1c5d 0xaa52e96699caeabafecd1aaf2d665e6d729f19d1ba042afd724129fbe5596ed202321b806462a537583460dddc6284f8816318bfeddcb5042d1ce95e5baf6371c456e4ed6465582d5ed0a3edfefdfd5942ac742963d00fd08df47be027ff7dee84079c6c8a6f8e301fb6de214ccf48bfd3fd165a7475782e217a108d4048a8597f59506be90ec651af3a609b90e135fcea7392a7cff6ca871d04bf3bc32563449638e 35 (by decide +kernel))))
        (@joinOK 80 80 81
          (singleOK 80 (apply_cert 161 1319 70 0x2e40ca07060fcb2287b4872ddc3d560243f3d987eafaf6be405125eb3c3edb56ee99bec772b118dcb2397ffd0fc9b751ccce8d1dfb27bb56161d4392c405f608bbadc1ef5f57b6f5af7c2da657a6f18b17ff505635f0664203a78b05355082ea24b2f1ee2e9e305472a9352630d0b3329e1ce6a5f1f89a00005de6af8e7fc7638ca731ebacf71743ceca9ffdc59bbcb59ba5aaa328a75bbe842a658e59e7e5a9724fbc134333ff4973d57329f80763c009bb6733dc57a48599d53e17ab02d3f1e3909b8f4032dd714dbc87542f47c7195ef267e 0xb30ae14777d4a38dcbee085b4b84507798e6d10060e87fa895ef1fbf8ffbb19314cc3df19b998b04a1027e6490ac1ec979d20f6e7e42dd6e097cca248f66d4a8b4843b6d8029292fc3853733398c46b34a1f4f7124166cf8c86589b312f2f1d2af777b01b25b190a3ba3a3a495f08c12f105139afca628f4cdaf0b2b2d0e5929e4b8447eac476c83559361437139465e9e6fc8aec9dc27d348fe1faa5948a8684d362e5406bfb8f686f14554099b8b82726b966e54f127e9cb1a38fe52a759952b7aa2fad28a5ce2fc0a1d4e60eb8407a521 0x4cda3bcf68e4d18dff50bb8c7b8718d43032a42181238bb1e82132e84b5e4d0df5294238cb4644e4339d1145615d6b439e43b69e92e855bc11fc43f1f6ecd752243406ea57741e53a162b1aac736fd8bda9559c9a57b917d8b79bc45734a40748e73fa84e2d25d996e05a6507cfac0bf75935e5c7d01af85ac0dbaec90bf71eae87bddad97d68ec45d7cada28a98ab7502b4fa8e26f95531fbf622f1811b7bbe80ac1fdf283936c21c07e309e68c2dc6bf145e14996e056ef0ad68e0058cd6f0d26fbd9ce9f64c9fe082b66e6e8daa5e13a5 40 (by decide +kernel)))
          (singleOK 81 (apply_cert 163 1447 70 0x13d38c685c205aa5ed2c9a4d43331a51ac6f263538cf2a4399f216571d5a0d8bf6aaa6149f3b965105404b19e8a990634bfe62873aefcc512cde1e69265ca00bf74c277c4c170a525213b70e0dc988712122346a023c899e789360a0597eac172c21d55c4c2f79ceba4f4bafe85f87639e50c2dfbe46919d233ffc311d1e0e80fb303366b8527c43af72ad92572fff996a81367195c5cb25bb1cecb295f8301effb35b9903512d99d9ae1e3037df66489943545b47812e36cd99dfcc52241679b1d9f20bacf7aaebdc84ce218f59095c072149a33dabe6083f 0x44e7472070b4ad1ebb53e86fb6cd8e5605381d1ba8c41173941d0ca19b5a2610882c140a1a3521e5dfc74c486c7bc6310ce709567e15a764ecc6bfc9f72878fa7c4d32c8376b89c99d51191c854f08bef5ea55e6f31d1b92a834729a57941e8f2263b25bcf93e93f81542431c3b933d676e8f98df61a8576e9dc3eaf1a61c7a402a75e2af121a8ffa39390ad94850a67954bbe1ad6ff639f5d4d46ab2fb96e1576eccb9155aa4f7708efb00f3e9d9bcfb01dcfddb7c8374d1fb58e1be1f0aa444da23fb574b197e919e2a66a515ae54c52b0e482b7ea287 0x37364c153ecd109852355113a9aa65cb95c85233b440e3267a1de7ea484025fce50f9219d96d82ad4f1dbc46116ae5a9964524baf8846ee65dd44e85cac6ae9310801426ae9f98235ded4660f5e632d16e5799e943924e16d18fd1ca93a3ef64c40e6a776f3a7e83318b4dca65d320b034ca403a2f50f4e8b5ba763eae3e0f0d698be7c4f7a504f60810fae4aeb5846984b22a101e6826bdda58ee3caea262bb281a3a58195884829456fbdb8549ffe709b8d44d9b54dfab8b72f441823350ef050e494449775d98c7cc7b3f55280150872e5a5c4ea58ed 40 (by decide +kernel)))))
      (@joinOK 82 84 86
        (@joinOK 82 83 84
          (@joinOK 82 82 83
            (singleOK 82 (apply_cert 165 761 66 0x595d374badc942c733b85b406c76f3d8c649242fef03684f738661d7f4deb2c6ff87f48a11cee3310d745f79e0bfe159cec00805524c87e11f5e36f4c7438d37406cdeb7febcdb03676bea0390192c1688b23f1a2812294efc227c46b20ae62475bd068138683300472952caf78794eb7dc11fd065f90e49c1809e4d3083151e136b8a6705d112d6048e3d7569542637e410312deae75c7d5433316adc0d9953bfbf45b1b8276480bcaf8fe611a4dcc6550c29d3bd4f30b57d2acf51bc9391aeba701c308ae32146 0x2b3a1bfb96b4f537253b4221b1bbf9fa2ee31bf45985738dea60de405f0d98a92395aaeb747c529467796bbfd5c753fdcf80170a283a075f13f922fb0ebb4d8322fb2909031cf5b0c01cb70fc8baf7c9d4794780de510ad4eea67f1ee73a47ca215b2ae23274ddba5f3b7b18ab90750fe2350deca211e8f49ff0d1a09774573e90ade52db82230e6316175955599630a808112697f5a0fa173d94183dc510cd81cbb7cf65df2f50ee7e8b2a844614b25a465cfa7f48f24017a463933a42542943bf14b746f04cf 0x15136fae3306e48e69b96daef978900fa6cc2e06e8a3aae7c6d104497980afeb8db714160449c481cc45b4326c9473a3fc5db0a05bde6fb8d572b115826f4b936939f0d1238bb0c9f24c6a16aff6e5681c64962d3c5bb061f439ccdf683d86772e57b073f0d467c14737f74fc940e7d2b15b07fcab2d0a417df1edcdfac1e9c63f29e761eeddf3cad5d3cbf58601e56bbcc5a163cce54963239e5c0d2ae1db2a5f539d52e2ba3bf42d0c6693fa922345260215f0cc12a24668e86cc40d6fb2b8d8ec67c1a6a360 38 (by decide +kernel)))
            (singleOK 83 (apply_cert 167 349 62 0xbc4dd468c0c91c047921f791474801496e0a005b540e4ece884afa6bd5560d77e92e290754de5a71e949f5730fbf81e04027a98b260451fbd965f2a957390ddd70cc310d732ca50376fe18b6dd7e64c96c1a896242e1e53772ab902f038371f60ef9585dd199c76339dd4bcb8d5068979b6a316ef475de482aaec8a14ef4779b457c2cbf8d20c6850cb619abf0ade4c3ca54201b2c96074cf0f3c0ca8609df5fe1a6ec3c057607bc3994534e8658b0a172f3b 0x10f39051e3d8b6d08b015c8622d96ee187965e1e6150ac925a27bbe71efbd1891cd09df309f77438384ac0513c072b215362bcbd6834c04ef13eb34037127787699c69de492ff3e31f98997c97c3a8cf38f4caf936d7e466908de704c60233bfddabe10fe00c63d58b3d9ebfd7e67d0c3647fb3c0af759a7bedfb8503fa5e6831241bdf45f5311e9f484b1fb4e25cbeaffc92a6a036de44c7855ceedcbe9e402cd76cd5a77b906345529dd003497956001a9 0x7d84fdd31a4849d429f98ba3af4b27fc1f1cface4c5d9e47c40427dbe8001bba803509eeff3ef73dda68badb5148744fa73915009bb6728ce5b9ec5264ee3ced6c66b344652a033db100c0f7fcb3f5b3d89f104ea7c6c2be07c5d0a0ae18e907761007acec62c32ad594b0f4b014f098553e18d32e09bb3236311263cf50359af21f5892299ba4c25cf50b41dbbd2dac571fdd710f2a14805b2a992a62c76b28bead3ad5169d8e3247b243bd98722c38a1c 36 (by decide +kernel))))
          (singleOK 84 (apply_cert 169 373 62 0x1d00a62eb1dd49feca753ee574123c1194b02f880a6a38da73c9f6f9b1d77b622e9220802e083c55651658b96ba2187ee772f21b21df060280660040a1135fd990f0f1982f262d02188021718877653ef8790a90d804a309852e97dd61078a2e49d7ee44b14cf5e4ee43f97ca6a7f85215bd66ee6bf90beba265056d19efa2a2cfa8f41aae4f9e631ca2c5403c89973dcf67b7e1bc9a80c794203f65306b9a7269ad4ad8277eb1ed9e0058fdf7ddf69fe3b8665889ae8e 0x26187da98de29778e9f7d8fe0165a3bf1f4aa6847cb41cceafef756b3aaeed2b1ebbfd06ef34d63165c5c113a15303be8151e3b3bcc38be922b6243701cd6923619d1e0f08389f83cdbe2ce5180c6337e3b2b9c2c272d5ec6c7d3e9119ab2de7f6c2f6c2f83b174fdbcdcf034bc38d856808c83cfc023ebc76e965723cf77deefdddfdbcc60e5dfda8162759df521184033fd3642934833fb54c94b9f709b43cf1bd1520883f67b11974a12cf23a32887792ec282138 0xd7bab3caf23e1f10c74f57d8eab7dfd856f85c26f746fb84562206daf1430884670054368b027130f4783eb51f92f3eaae326ae7f30862ba1fa300f37f8898aaed22f179c0394e219fad35a144b745af26773e05b240373c7cb17fae16d7963d155ce32f0734415714fc71bca06ee85fcc95ed897e1c3051df60ea0149155832ddae93dfc2aefb60f2609ebc618f90347bb22c9fa858166bebadbd07f13aad2f97c5423231e48185f898322fc508e3f403b2915ca72 36 (by decide +kernel))))
        (@joinOK 85 85 86
          (singleOK 85 (apply_cert 171 3271 75 0xe8f36296b3f7b66871a109f3c748450e9f046d947886a4bc3a54bce7adfe992b98db1fc2b1bba89ccdfc619abe2a8e7cc090cc75fe4445be7d3a7f6af30ebfbe2e90a30592fcf540a12e4eb227bada6b0dcede8c1ccd92e20de7ca3756d69670c67c29b42397f3515a2c6f65d99a5ae43aeeef255ac083affab7349f54793d7b58229a1d1097c3918e286085dc4cc974a84d78f88261686ff8e65cf0a5334e3bb09ca3a4a1b6a0c105c79ec36db433b2ff33032493d52b18ecdb3417dc8920ba058b6395b88718282bd0b67309ede7fbea612e8c113159891daa3dc65d411a02e72a36a153856f8754b65bf438f16f4b9f1553a0ed8dd6d87fb657844 0x1428d176ee9f4944cea055ce8980cb2508d99f7c7d5ee994b8b83dce99253f40409287a93f6bb59c5eed9ac83e50c5fd6bdd6e5c46881b09b487de41b609a214d468e2a691e1fe428f20a097c9c66538cda49e81f541255cbf36e8e34a7392142f869a07688ad2b56be7138e2215c619d4c7afbdd94b9fc487d3021c1e3fb6fe5deae8ac1cf78a80816b37acde99360b1619a5035c36533b27c9b3992dbd6ad116c7c46f8671c22a69d245b901cabeabcbb146366ef47db7594c7e32e73e736a3e744bb3f74f9e7cdd4c7fc5ee37fe776025a9e49ca96ef8d47a42bff54c46db3cb167b8ff88e2613eab5b5085ab9398e2d596e02b2d2e3d24ec03e 0x7b98a59dc42cc726836916086c310ffa50be2a0f5adee8bb51b60623350156183f7ba1051ff08ab8fa7c449f4aceff5f3e22fca143e23c258c461d699e4b47e0f002ac51ba46dc9b1285d3b0be5abd28a46400a2c422eaa726b2376b46fa12f22bc8af4dec548004a18097d0d05c6c78aa994d8abf1f008527e0e626e4476f36c76480cd686fd2db5bba1a1e6430d83382518c2a027d438b9f55a3e7fad8ee586c12acff756f454fd4f6465d31a57838d8b88baa2810716a346c1d9e3e22853d27ce8ecd8fbeafa522c53fd671ee53f211d7f39a8d5318451a50509748551d2a31fb23bcd8b9ca225674caea5b6230b1fcb1ca610105b35d903b56 43 (by decide +kernel)))
          (singleOK 86 (apply_cert 173 2521 74 0x2c0cdb336d16410f6eb17faecbda4cb09b6db0fd813abcdf4f565d264e450a8922e478ea61e4c7c77f457ec4b566eb3272b761b37bf9da1f4d3ecbbc8da9379be31c72d7361a361ab3670627db450cf123159d6fef4b84b9a0014f9e42f3b41f6a8b1038a535ff4e4954563f27e88732c8e73797439dc2d0226d9d3a65898f6e9edabfbe1676927cab162ce1879960f12d1d69c4fdc3f7814fc57637fe00959e3c939533e48de38be5f8b7795a39bafc231f34206fdb9bf17322724afd3c5268b1654e2a984c059223422042d5359ea61e6f2986e566646e67d7933da6bc9b02bde849d653d3295d9e78dc2f5738723d7a4b4cf70c33079 0x51801cc41c2dfa43986dff8d5158b74de43581392baa06696f3726d7850be71996fd72b057588ba21fd3ee4f8a0c6ccf2169d1a90d27e2ae31523bf676fcd815c21b14217bb7bbc933a5d8034e1d33d016548c04c3ad60af1a0bada16a4b202b7dcea3a40aa6c442cc6a5a08ff56b4aaec52fc212fd08dc974b79f7d33ca986f0b86d59b6e0beac23cbab3f282aac6e1dd1c4d5c92c4f697279f70a95d737d15297fda7870585cff08d96375862ba2aade1012f853149105d9a79c7f4be6df7cae115820ef7ef5109143b63ac21ea2bd006f391a510ea852fc52e83c450fe252e4ca0afb2d6b63596e4fc04e1048d051ab252e5b541b 0x3ffb40a5128c82137cc386cbb70c4fab2a62f11ba1f2b8000314a20235bb8dfa8c56b6878c239292f7b84d05c2a9310f61c8fbf0f3eca54d48eec0201439e93eaa4bcaed2f217120c0699865ccdd5de6e802f99bd7ae9e81f11d97c14bd01245c81448c2c6e831a3c0486a1f351169f49aa4ef0e5a7356881a6c2659b182b498f8d79dd6378903b4aadedbefb5906faf9fee05a72059b47f286d2b6b6e6f88c9371f1e286d8de360f9408a9590bcdc7cee8feac4904978ef3af0a2cd5d266665e078b153945870973fb10f0cfa27b3fe3949aed964e29a4ea943f1123b805e41cfb5a609751282bdaaac5fe9f6e43ef6dab263214645 42 (by decide +kernel))))))
    (@joinOK 87 91 95
      (@joinOK 87 89 91
        (@joinOK 87 88 89
          (@joinOK 87 87 88
            (singleOK 87 (apply_cert 175 3499 76 0xda9f67514100836669061b76e208066614cb25d3e5dc8c130cd5d364baab562126c2fd39eaaf9413572bd41ac918efe6c41069d06dce9d60684448453a3e3af3b5091d11cab3c78cbdf109201991edc474e12d57309b4ba249d22972fb4f5641025d9a4380868ccf70f4ec5d890fae3ab4bdf119cf2f74e910fd730559e673eeed165b7b0b3a52cf5e963d00dabf0c9585dcddb3f65d44f253bba572176c0be6ff66ba4f57da29ead2c59fe6d2e14be6e8d8ac132bda3b2255d34d408281e66600ff0aa7cd3a9c1fb21490ca0ab77caf4319452d65686ec55974da6f0444131bc7e663d4d6cece69aacf411f9679c1f9280541cbdf6979bb1e1c11f51fc333edf70d78eb8 0x119be18590ce3968a7b492f78da798fb3718085cf40287bd8f3a8f920b8d39443d307cafcc20709008d81c0e2055b1be8acae4f1004e6cc866c08884e4aed9c80b844df520551ad7a46a59c116df0dcd9fd6fcd176ec8c5f3b215c0106d39087fa822853174da201465130e390a391d616c5385356dd357c7a583db983466328de00e8efbdda47f22ac4a3c15902995f90d07be770fd33d4b5ea26509a265a37124a069ca4c76681f5a5e828bb4943294c25a803f3dde238e9f12c0d6791d0cc57397534b36598c224b6f3477aad891f62140d55aaa2c6da88ad0eef08b9d4e7174036f5208f28553e13b376642be79741db6251af4a4cea4bb2a01c2008f0192c68f3b 0xcd452c1364a47087ce7778cdac981c47617c6fd514f72352ecb41c8dba771820c539642398b1861608a1e3f1be5ce9c6d09f7df0e1f93d44dba5c10b21b8e041b97f15946dfaec136f9df766b663bb40f5c99c97fc314dacb8ebb5f3f2f27ab8e90eaaca2fd170fc5cf72323b41fe808c8c287e93e8043b7bd839e1f83a1d9a3a3d9feceb45e1725e79ec3d153588ba5a52630c1812dc986aabe96e911dcb85e86eb26e530087c142e8988db55b9840df45be5d46e0ad788bfb6c14a93b974d6011f1526a6eaf2fb6c0f8cef4ff0f727d87da2005c446ec9227127ccac758ad674ceabc0a12a45fb8e126af09bcb3628c335cc5dec275285421bff9b52a80807b81dbf 43 (by decide +kernel)))
            (singleOK 88 (apply_cert 177 491 64 0x122cc6ea6eaa6c4a5e688248a22113ea1d966476598d6a6bbda1d309d66bac4360381e17f980a750b69635b7ece87f2b77777cdd35f72b2c8c418b2fba9a572c248ecd254f84fccbe34b3904c78c77aa212ac2b27d80399b84a264d508fc30ff5485b7c8d5f0ea16485fb1b109802816edd0977a0402c49d510334cdf2484eb482d43833c4251cc03f8ba32688b6434d07d7430f1a1d940bcf7aadf4cefc2119f667e8813151bfc25d425ee5dc48e54b69d6b6c3dff9c4fbc5e367a11f61e4941916913a3294add77 0x105fe2a0e31083ca51437beeebd9c223812ba3502241de2be363b3d6856899bb5982184c6e36147474fd52d97e1d8087757909d11acf5d8096793e2581ee0f5b3d3d475947b501f0de5f0ef4d91be3e2e572f10b436c5486f405b0669a39e348d616c7ca258823e455c3f750550a8e5fd6d01cc99c93886220ce8a2fdf740110cdae2b4c558c91780261b4300b0aa9f8071b64ee3a696ee902e9a020bb41cc14f0e6eb2c174ab37379c87be033187138655858e425955a08340d9e67b7b600a981f39594dc8b768 0x39667e7616f782b9e2dc859e25eab5965b863abb83ac99300ac06b68627945927724e97713f7fa6144e72fe113271cd64202b73cc12b76509fbc09a9769bf415211a76e03926f26e6e98100d496586ea1d49238816610601e76b50a94d003c8b72f9312d4f7a0ca137f40ced69e729e728533c3b100acab71af4123d79f6744ea535695f53267780fa895647d9f7a92eced3aef83ed09b9f2947c3586acc5820b0aedf12ef6631ac6f3d337e36fd31c1fd1348d9a9f0bda09dd1a8d0af5a2c0d0acca7ecd74c31 37 (by decide +kernel))))
          (singleOK 89 (apply_cert 179 4297 77 0x16c63b6148f7bacbf99d315d543fab69b93b9e6e719c22cef3397a0996e3ffa6706278e3656fe24881c752b3fbeb5802fd54dde9b4dc422ec4601098a90d4accbf859d846fefda947f82ef6a421a8239b4380bb89eaa7ed6605b0e14df2b5ef204f1b941e9152f341502516f15db083ae8b66583f60a72fb457d1c1ce48e5dcb272350090e7d5d52379624fd04a75cef7b3b9db285c9b3d93b96c9180a8425affd13f5daa0bc47660ea56410f707ad2fdba14ce4737bebb81285a4d17306b70798002c6b18304f2eac7ae6154a08d4eecb11b4eb0730eb371db13808659a57b115c45f59554f25e497fe7faa4c24df0e249cd002b2c3a1e8dd6f6fa79a4262e19c0ca4ea639bba7f2fd9a3733bbf0bf5b24 0x17892cc7da70483ac8e86a952e78e48f612b378476d4fca4d260ad3cfda9b0292416d90e885afd8ee6f333dff62f6912eab44de3c53e5dad3e4819363b2ce1d71ff0bd6924707ab55ce3564bca0de80f74d3a943324f95983c9587e8b199a835ef6dc4b2001a3f2cbdb0cf2df34b700d4158e357ed95bbba5ecb8a914a97146ef50bd44461094149740dc72f19aafb8aee316ad3ce4d7798f4ec50ffefbbf2b0b5d2e2f341adf4c6d7cfd7039742ad35cfd6bcf434c2b129f5609bd8b2a67b0d8ff3330cd74d03bf00d68d02b352702190c583d4d2af826c96b286d7a3670d5e664f5fdf99bc228d386cadd5173bf319bdd5c32af301433d93de974a1f8472e46def381837157027c9956387421499b0 0x4841b92a6299420688956478f2db44876a04013a562becc5c7b0c8ab26d808e9b4d2206ee4a2e44ec6da0df464acddaa2a3b840da05d15eda58243f8365cffa924dba35182a4d6bccdac5ce2c07851b31e2a77bf3fd48cfbd811774eecf63d6342e01b6917d95f2ceb9f2d1f7e059547eb197035ff1613ccca341fdc8620e7e7de2192b13d17aaec888212584e10a2f7e44ea24ae7f7ed1740128289ac262c16bbd024c5a842bf5c77f3ad2355016df1307ecf5f95a410b2a8567fe2ea320e208aed05420cf15f0a553d44e6d1df5cbe18de54450c0dfede7a190b36e4c15e8f1519fae898c98f2204bb4863e77f46f89891dac48cb8bddc28a02ca375c21cb2f4ba1775a3d82dbc0d176fae821a392 44 (by decide +kernel))))
        (@joinOK 90 90 91
          (singleOK 90 (apply_cert 181 1489 71 0x1cb1c63dc51c58b85c12342a3a5f115c18f987b1c1134fd335bb26fe8f09398b6fc555325e406f400fd169fe9c12f2e0e050df350f39eab83bff8270751e52e5d943a54fb01d4f0c6c0d305dab818ba8266fd0b5c2fc7a688e1d89c2d2e9ce519a78a854bbe215a7090b988e424fe3b9d2c551e3adbe1cd70092197a72fdcd4fde483e03073bbe09ed2f54416561cd3eaf6755655864662a529a69abe67abe3b1100245ae5c7f931550f02bad2c8117420cd97edbb6288005dd3fcce844655fe62fb8e33859827851901ad57cbdfae67d3283b012428db5a0957435fc93fed3ed4899fa3a85e3b9ea0908724d965a5fc337 0x624837da75ab32b6e3f5d5ffbab6f707d66f00757bfbcecd918fe064facea28744ea19d9dac01375905233fef6abe8b47fbb82d44f273367af4749bbc0e65aaf6a61c6066f81294007b9778c5912693907eeaa98d8721a561cc31c9336501b9fcf7946616987f3a21035635c15f645a2e1037b14512cb0393bd8fa11dbfe4603fd349ba5a9412647109bac81882abe55285f391c720b36d8ed744f59bae01a5654ac3174a8b49c6b34180dcd32631aa6fe077ac1aceb506941dd608291ae5424172136fe37d16370aa22cf68d4d31547a81377a72676eb0f2af81a391f54ae8fcfe89195f85984c8a54119ea68e545f4 0x366a9c004eacb5d2d108d195572d5fdcb1bfd244de199261e6a0c2c23b779273a43fe1c47cf1ba5bf1d1dc9653c2d3a0a3b5f2e069f7dae27db97af277edf335889a36af8944b07762b94948c1c2b56fa3e32d5fb606f567f52c921c10b974b17ad7ca4bd876b8c9e3debf0d67bb7ebb0eaa00447286c9aed1816206bafe888d1b24e52e411f20e409a2458ca8443c5ae3fc706290e298e374457d18b61d38dbb9b2617a2a425579bceaada94c11789d08f55a8af1f1af3b39c275bf082e5355218638e87fe051f1728ba663d2ede21896eda91c8bb3c2fa580331ea468ebb6add300dc1960028978905271891f0a70b 41 (by decide +kernel)))
          (singleOK 91 (apply_cert 183 977 68 0x2bfb22efeb77f50b53952d0f58a83ddcd4db4d7a34ce90dcde6bdfbcd46f0b4286390d007979891f975220ea472a4d171c34fc1786b81eba4dbb5134cadcfca7047b144d7ae4ea0f545b2ef17e4968e8d6eefcea074e82f69da09c4add2caf549c344f5f52ed0d583f8884567822aeed30926a6df8eab11b2d77045e14a868ce38caba228e0e48b6720531091ad65811c4d631fc4fb9f46c0b8b29182d26236da7c65f71a0e659055be3d5e2ac001e658d405decf36a29d6cbca3ca01c230a8f7fb58e837cd29a1393202b27178240b26342c7ccf2303855a4a7ffaf237b7eb163230f10ba40 0xfe2426398f2c4e803d22001b808ce532cf0d299e418731ca8a0c30f238e780be4bfe1c6829a01fcc348fb6f2b05c2619acfa9acd728353c9d4ab8aa2b1198db722d014e42e0963d6a31216f6a7bcc9554820b3e9d61abc29ab493703b75cc0f4e91ccde7617c011f9265b61e876298a5c21998f3f3537d5a5d1bd7e61b76d852c91977320d4e27c9bb8d6b8c022be1554a0d0f3402543a101c4528c907009439306d788845953e0bc66ea7a43fb20920cf70fc4a559cbae344ce439639bcfa1901c47c9bcdad35a8bd560968fbcf4f0bfe6005353e0c5d198c1454a0a7aec40fd8a21534e 0xf26bec6844bdf399a74ee5b35c2cfaf7869b9bfc70229f4e0a98bcea300a0808f7c6b2be9c8d4c18e4a55d138244165fab34b43e81e08962ed459651cd5fdc9a19a8301819396a84770f075369c1fdb5ac2dfc096bb5a1642fce96c24b62218112b62173217f9e74675dc6e2882945252c2d2b8fa2a20c2cf7482ab2d3d49d6b2f43af40b9b35fa6a1d1be0f05def53fb4f490e4ba085413a4be2ae23fe7ed4bb541d363cc6e869a9feb4bd3db67cb07e8397cd6af96de104d5517c180527a0924944f3b412db6de384681938b91fba0df4fbebc6def32e4995f7e7b2bd34caadcbdd147 39 (by decide +kernel)))))
      (@joinOK 92 93 95
        (@joinOK 92 92 93
          (singleOK 92 (apply_cert 185 2341 73 0x21ac333a156ad5cfa804acb9a0521de5be7a43313e6841476fac2ff7f8430d2664d3b562e616d2ad31b05fc06ed56a81d0c32a52b0438054fc2b8e1940c25c8d3d361466fdbb0c1271b65ff29d27ae1c09d4c81dfc9ca051921379c56c9bc71c1550255df6ee786d5ee09703d402c78d03e76e2f0c136d6335fe9baa805b7c76fec821c7a5ada5f409a2056a50883c081b3d58d969f0709a9643f0a3b1c7bca738aa1711e839135cc219fb0b46a187b5184f165fca5a8ac503e99ba480929939a836cfb45f9cc91d4867d34ed9191635b722e9e19e65adb5e9b9e1f7c13b09a4c4bf0155119e3d5df5198e870ad96a3f0507693a63c785b482b625b09d395f777f8f6d6f7785 0x4450eeb8798f5f7a3d6162e3b4c3229ebe0642ea1d8420b0a2e2c4778ae4a1a110adbc466493ffe2ad0da351c29597ad0449f39e09ac012d882d32e5b6b90b326ba061782980a790ee69df208921bae24d9d85584a74826112356ff5e0c73f25e2d16860450056e779808c36d7a8db36fa29ea80b8c03acff736d495b58bdf64fbb659d224d763d1a6a3e58122f35c341deba0c10ae1763b10f3568e844503e01d9b1a1ee755f685040e9e150d400e780b9a20d4c6195c317166b68d7ce0da4aaae75386c4b3f6e4a7e65e4768aa8c49ae8a5b0ba70d5a6adcc4cdaff59c612b5f12467484025307e6f58cac6cc6c6956d1293b391b43d6471cb568524d97709386e77302 0x391b31de067c725a6e438af7397dd200a6f5af9526aff2e13f0643f8ef521b2d17ab8666c6bc8072bbdecc5b31ef0ca4cf286d3a827b420e0a6e0c18ad5bd8d5d5fd67e7741e4c98c02f51cb33701d40cd3b8b12bd104b51e87f1a984f9c6c3810737ecbef538336ce9a99ed05af18980bd34ce52dfb57f417dcd1cff6e6af0b1522b7e61fc9eac31d27e3e1da2854fc56389d3f86acf38863e5a51fd718e12d1e63971a49f487a06f283415be45d52e45542cbe527051a7c4b8ef2c0edfe418e6f53e7bf97ca72ed74e3054c6ff87f445195827996a49fd76f3c5eecce7e2983b5e8df0a6f0a66690129d99c23ab8aefd9d265105e74239774c229913272f3ec08fc632e 42 (by decide +kernel)))
          (singleOK 93 (apply_cert 187 661 66 0x6433f6cc195b6175ed82f484ac15b6518e338e303a1b430fc85a8e97d05961e85a73e51ef17862b3ded6bb768ebe4dc198ae66c1cbee83e049825d996b262e7a110aaff569eda2070cafbb87d3e9bea8f93095f667752516fd9c0ee89fb9bd0ef12c2217494581d44e89a32b6a4930c2cebe29b762497a804762cc079370d25d54d5e507c3ca76e4bc174d1c3b6635458b22d5962e43d1e37982eb27e67359b43d82d564fa25f40a0c9dbe087aeadd7b1d5b0dead3ed10a705c08926cd3ccc71883e320f33bec9e907a94cb09e2eed450458015fa83d4dc8767b1670185 0x3cf2b16a33296340c846181e58d61918fa5875f976028690494f8d450a837d4683f5a0b611d5becc02d896a6e216705cded3507ad6318f23a6bf9ea78f8912bf379796d1c6ff0da0ac93fcfe620866bfedf3394e17ee607b6afca069345c37912fcdedfad20d4df4de7c63c88a620766d47edeceb626b6147e64f51ad8e0aa6a477c4199f93e6535f2620c71fe1c2dff63fb48433c94a7ad32dd980ed3cb3946baeed6a9183f58aeae6957e154c6e2c65a450b505f34392cb5620dcbddb1a970ea403f316c77241c927aaa0c2c1255483a5a160987a559976d07c92ac 0x1bbdcc42eeb44a71edcfc9a9473cf6502f7519530e546b24fac67c8ef4188bd75c818f4e1d27a710f8616004675483baea035a0cb49d903851d783354c8eed32639140b8016bfda6cdfb0ca9e2291ff0a004576a5f618f39fb119244424492eed069a270ffdc31a5957edfdf55b5b573715d2f2d166c66e9fb3adbbec59d3395539d4cd182faaf794c73139a69ce1aa66a9d24922d7b349e139ffe2761d297db84dd1d52a334b07eb116157d7cb8babe0f0099d3622e34f601605eb3ad9a6e2e014134ff3d901265884acd2174774021dea2c9ab6fcff515de065b8e0 38 (by decide +kernel))))
        (@joinOK 94 94 95
          (singleOK 94 (apply_cert 189 1483 71 0x1093c27229b82c0602a416acd811c7eff7730895d9d91eab617d75fc879ec031e99674a835d1d41a0cebd0c11a364e2d25e12faf6ecb12c18b54900bf0c94adf2e1b8c916cfd3dc8df37bab36d8799df89eeb4ac73383ad6081664441dcee102bd9837f345082018d32c485f0688d51ee59e4abf59e2fa9bda92ee20d7f322f87af69118e00f9f9d822dc8dfbc28414aef7ea2a3d51cdd1bf715ff082474bdee040e10ccb7f28372168615b96e77b84110c606842aec07dbddf291d3ec2683aee68b99f30293ad6eb347b4c3d92c44e9e4266c2d631c3c5996b1801a4d4b4e550522ecb9cad2de833c90fe850a0d109033f5f0fc15401774951d5826 0x3993757c51c4d435a19ce87132cff5cb722f965eb2bca98c574f699f8b55912c4f50506823524697d6d9a05d22b5817136db4bbe8f39165f0ae4335df2472d01eecf8b0d0038403578c09a1f7ad6f2695e622534b3063b52c8161cbd611e38f5df30d380e5357e7f3731820490ad09b4f5a63ab6872bb789daa9063fdc8bf893f9196c6c8eab6f4b2e25a1940c46871847c386a4dd7bc2cd267521a1d20bf227f4c8007c94e9cf15bd1525e07bc55fd18913f728e5ab309ad9521b6d004182787ac1bd3ea6057b5c3326808373c37e68650afd1c9bc888c90ec2f4bbeb12429be4d63094fd2ab801f32f1da756a130414e9e266d4b75866c715de 0x167aaa39455db18906653b9305e20d1ee19699da70386dbed499d43dd2f114982a861b3ed7305d97b0f91085b7eff67a42daa4232a722cb4197b7380f266c599d7ba886314ba99aea1a72ac347ab354ebb913debfce3dea9f229a2cb233d9059199309dfe6e10f5c26f8b9a5e6dca4a758c5b2bfb2a31ed7a1bc17e324ad65bd336569aded8d13c280be1deb9a528352f3fad0c52b4e519a36c0967592273da986c448821eb450c2c775860e0455c649b1fc5651005de99b75bf05655ecbdf39195d278f368f59eecdc051e85ea0dd733e87d70ba3163d12263ac2cd607d8ad17be6f37ef7c039ad034ebe10c83d0ce98421f0dd6056bc0ef5b87 41 (by decide +kernel)))
          (singleOK 95 (apply_cert 191 593 66 0x3b72fa2f707eb282a4cf7cbc3819e3706fd7bac1de1d0f447b4c9bf3cd845a3578425813e5c783212187cc74b97e6f0fdb55835ea3547d56ee46f054b9faa0c8e1545227a896b20a442cdc6820c5a13070a0e7cdb636f94ba0915150e1144cd1cdd40dc0df9af7e817d9a9d6871be1f859a8dbeebd593b013809af009e9da36a3cb4913b334441a1e7a4f96faa48402e96958db087b69aed294e617a9563d43c1535695d1c8385b0d1aeca363eb27476f077866ed08ba6dc8016c91543e4068cebc382ffc79648f6fe092cb0ddb7dcb569c38b39fb1fcf486ab8b66067ba3 0x2a58178729a7bb7a56ad3eb4495aead81cf4bcb5f6afeb8051b41cac00da882632444c3e89294ade3416fb255d20135c1d1bc7ca99928ad8703bb5defa340d2b1a0ebe7c29472f9e3a602ec88d9fd03126b9c4d543e65b06fafc2d94f07d529d86f8c3f1866957515a3b4af801bae6a045888b3042117ca1cedb727a51982277d80905b192ea57b7cc4d0bb81da1100ec82015389681598dd9952b988f7ebd1f8180cc591d0f34d309847e8e8936b46b2c42cf59f561c8eaa5367f3f8cd3bf995d84a569ecb3c5750b974de84bbae8f6aaccf1ab64264141936a2df34c5 0x2ce011d0dd705589e12f799b5d6c5d4bac6ad4f6f92bb9de6f632eae9e497587af05f8fbbea9d4776739acfad4bf3b0189f83d8effc563ef40bdf5057afb3d11b24a67bfd6bd3c3ebc26d75d5f680070343440a163c282ed41970110bf4eabb6badcdb889c6ddef231d4c591bed65a9c28e84786c4951ba130c737bb208bcee8227d5c00d65dfdf8826e6c34940bf8b08e92c5f4224aff87213982fa5700a907720cf9c553d5656f806da549e9e067d5562fdb7932820a3b7c2b07ffa0714c01dab31bc27dc71057882ecd6b9baeb964a4125b6ee497c12655f759e215 38 (by decide +kernel)))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem blk96to114 : SpanOK 96 114 :=
  (@joinOK 96 105 114
    (@joinOK 96 100 105
      (@joinOK 96 98 100
        (@joinOK 96 97 98
          (@joinOK 96 96 97
            (singleOK 96 (apply_cert 193 37 50 0xe282c87357a50ac86f852db394b7cafe97a4d35b630acba52bf0d7155a6cd2c534c235641e2ec78a9a59048524b59f3ed03fcbaa94c1c7f46e7e713cb1ae4dbc3e93269a91647db83d5e312e2fe31d9f0d8cbbce30dc6543cf47f8127e85bf1498d87ac34f636370f5ab9a3ed40ad0e263dd57704a0d7dd1c2d87f85c0ddc5 0x961c033437fbc66551ddd535042674fc2982158ebe6650708012e9b20d45ae6401b6f934f806ee01756b4875f997a295c622927bad8879b126edb37d3e461faf0423950389443936294ae090d0d0e8657818eb27eef4becc53e1cfb6a8ca59493777eacef035391af7cbdcb049e7799dee07334da1f5fac719d7789dfdb41 0x453d3936d6cc681d0088152d7874226991bd089b4fad29da713e0da7581df4ecf10fbf47b6125af84a89376815aa051d16eeb269b3f164c43f72eeb721f0417dbdd8d89634d323f41f7af453d847a69f1033c816294f8eba7797f816634379f2e354215635063006f827c02554b4e5200239b4ea33739e9eec99d9cb4971c 30 (by decide +kernel)))
            (singleOK 97 (apply_cert 195 19 46 0x1c2a6e9e40ec7720ee4028d3c38bd676e22a80879db1ff116580702bd54015fa2cc1f8277f061edd0280e01e9d6a0fc251826a6d87014d30403f384817e421f00df3352aa15db8c796ee40374497d710423b6043838a80e1482d0d2898837f8afe3ae6342df6012bda 0x2799aaecb61c4e00b02ea4d30ff79dab763a3c228b0697122a19e5f7e7a7a1454d021b414678edcd708dddec751a57b950bc814e20991e4e9c24ac8753e51018b417c73c750ebda7fee4f7c4a5ae863f829db4b540ae401804370b5ecf919ccca78fedf0e1e9782ef 0x323b8f3c5f311b57d4d005417a4711014057e54a6c11dfd923539912d376d9af4946a32c8ccea09fcbc6773304a37a73ddafdc913fbf4e38fd12f68ac3d7402e5eb30076b4d6065328b7960175bb3a5ade4f2c3a42402aadde792c248cddc01eab3c680e26e6dc6f 28 (by decide +kernel))))
          (singleOK 98 (apply_cert 197 6907 80 0x40a75991f36f2f458dc8f070cecfac9a0e355237884c6f08713b639ebfd97797816c7de5a41594f251b5d01c6329265f842d23482b75bb1dec4451d3a9a67f883634b6ac36d6d29fa73b4c60378708e3730a1940960c3871b18d1b7553f217501fcf9c5fb37a99aa95f49333c575317dfec17a424379bbe1c5b36836592330c34dc69d1f599a0167f3636e2d3b48d76b19b9e41c72db5f1fc34c42d7ee12f9b74ea6429937191a758695d601470ea88dd71930f6e406a2cb0aa123391e8790a29f756896f48b262ddcc758a12625de4e94091e46af0102b1183bec1067f6fc45bba509bdb9f949d70af6ec7595db60baf7a75064bd27684b72a696db5d207873fc08a08eed6bf64913247e14a1c1d6f9b9f5111ab3bdb103f7a73efb2ddf1a2cdbf3931772a1a45c3cdc079e3cda287111d1e0941ca02d3d1c8c424b9a7 0x288c148e198e85e93f2e94c9e1c2943dd7b59902838e24fc93cf394308bee066843fcc7fc15702a893385f9aa9175ed256f78b4fa4c4c6373110734aac1f11626f09f5fb5e8403beb84c3a404a1f83eb1ce7830d12b62198152779a666a4c57a91ea006eaf0dadd4588483800009d62604529e8eee497dbe13bdb74f14b014760c4dcc5c92ae47ca3093618d6ae4bff24dbf13c68b456cebcdf8a0e9e764312151da6504ea0308d32624b25ca283923745b685b3704979e8b66f0571eef72ee123d3e28a73982c86e2bc303604d9a03e3af1327419b3ec4fbbfcc4c09df433af1845e00a6decc9145db8b0c5a435e3c097a270f7d91cbe4278caae80b2d8edeb312fd26a05582ced9647e4c608d3b6df46c5499f17782ea993c0501422443f010dc273f62990ad75a442e4399ec9c2f7fe5fc48d96f4fd398fc7baad 0x231cc019f0f354b288bb60fdf923b2768487aa4a41bd528a36993b18aac65a6358118d37182e05bfb2c91d95ebfe940a80bbd009aca367788072d0c447e0b6687170b4f755359419c00f442ee4d2724c381212d1b562d1651611733b7614df9887d62bbc37ff6721bd6ed53cd76320df089b73f3f7d4376acf771d20c1b98abb0e346242db184fd956230a5122548c9612fcbca5d28b22c9e808ea687ee67475ae4999a95e6fc9b1e85025ff34c2a32b297aae26dbb23c52ff43966c7445edd013386e2db13d1524be44fb3ed46b3863f35908e8c16efb056911c49fcea5218556a4a01869fb7337230811e2c2f9e63efccf680a306f7d6daca3437e46dc0b8d759b8496ed168a48cdd39bfb9735a45ca47c9f6506e6eb22a30f0013e2562e6b11a14653b9e9615fad28b8d53e8aa4d747105f24476c80e5d8126f6c 45 (by decide +kernel))))
        (@joinOK 99 99 100
          (singleOK 99 (apply_cert 199 233 60 0x19fc77776b6e7959b21cec417c14ac770a491b4e996f812ff674df12062994b7876384c1923f5d1c2bd36bab15b9cc10cd8f2a2e366f43638461a72000ee602e9d66bc8dbcc4d6d7cfb33384a42202627d6e3c83ea26d0ea5d923093adb6c02457ce8a00cb412ffebb0248d18d69afa32f6d09c64489a843745879338304ce0e596d4dceb1e7042441fadffcb7dbbab3af44d0e292b15b47faf65dd7a22ac9dc58ec7340fb559c13ba4ebf6ce373e7d11150eebae5dada20ade5d80eef21c3cd6dbc2ee6394a 0x3119627bcd0d6fe61bc871a8801d5966a8cb701ffba9b6f82e5b063b78b15e8708325f43c1fcd2c14af9e5ae0b3a790ae36292694e6d3f73f6a87bf012ced31384fb94bb91dcb40e2a69290f78c0109be04eac4a10739568775bd3032a985218d0f8070d93092a28c7583c4bf8a771d2416f9189a4377c95ef8e066d90ee85a864594dd160f2c5fb3ff013c0a40b5f57a0618ceb8aa94bdd65db83cf1ee408c9b5bc2e5a52b291fffdfc8bf1dafa9a9e6dc3861339532871c243a34df0796cf35fc76c6d11 0x1662a88323ce29369564c1994d6dbb105dd7d477eaf7ddc4e721d326f3649e5d92499e2adfcce6408fe83ebe28e3d2527c59c59907e97be56b77acf2efd1f7b853d059c9321c267783a5c8673c3551c4d70ce1b6e71a129ac9280fc8a7b9b4f9d9e377c54f1d1bc2714c86003ad5c032be948db1a1cfee9c0a177c7cbb3d4065cacba5155fb7d5c708f94a8d7d65db769ecbf5d5ff2dea9b9c044999a26b6ca21daf2923cc028dc85b6c76a6fac462acb82bf58ee76dd433d2831bfebd8fd3dda25a0250fa 36 (by decide +kernel)))
          (singleOK 100 (apply_cert 201 1667 72 0x1a48d165c192f6076b1797523d754819ca5d067ca46cdb4f8e989e15bb71b31c5a37217d0d106d4caa3d790f89f19153975b18653e8e855c90e8ce741864b0a9e87b0d72c09304245b16fc7745cfcfd4deb2aad4579a5ea010c4d2d8079a622476f6299f1c36bfa8674644cd46c86af89256dc7376b7054276e318f90f3b2a4103fbea7099b7c543a7737d0f250fd4e978f8e97f0525808c2cb3ab9870c35f5c2ac50198478c36c1a9cd2010a6683992f1a666abe901e25893c649748025838b79adb2879dbf6400b1135e7bc63e5e11b0168f230d2ff7e648033f13ed536166139d838fb626830162c7d1b8090577ceafb4f9fa98356ddd2478e434fb357fe853ec5af5157fa9dc8cb64a9b7d24d83f 0x5049ce3eb2c22a3f675feec1a09860ab422dedf721f58ea92cd07ac18d1b3cdcf5cd4b334b7b70b01e21f3a0ffcbca432c93b726fa5ac370bc533a981948d62e6dc1c900e5a7168af31b13ca2256abcf461aceb66aaf832a50ee0ed2c39bd77b3c8b0b53b8b1d1c1ab84635718bf55455f38dbacfe68d07793bf84fee7ec181527ba5dbd6bc3c183a60ec2baa5e07c8b08e61a32908f68d90659ec02cd70c3f86d5256762c984b7818b1f3396dda5763c0976c308f656a1a597c14d6cfb33885b97f9d899bca12ea0dfbe97e978ebb36cdef87dac8a5fb0521540a2a2b18728023538a0ddc52bd6832f2b2e7f776c3b7378ee218ace1e3cc79f1dde68d7967f1986441eab5c3fa69c5ad276ce376e 0x34c43b6c1063abef5630f05b92978f89da4dca41a1964ccca9ba63e474a67250937a5a0b75d3e8636f9322636325872c3b245d33d19081d44056081a920d957f2df3b9ddb6395522550e4c84ef567540b2bb6ac511a9026a2e9e4a3e6ffad54aaf6c9b7817783de5abcbc24e9e54940f1354e3fa1fc0b5392027029f3eecba050a2c14dca3f50148794320de3ea32c93617b7aa9ca1d23088f25b9fa4fc6b5c45604fdde0f6ef57b8c822173bdf5663c753bf59487922dcdfc74b13c7422d896da360cf846085d6b07a3b8637b31d06ae9367da0bf85d7cfe498c059f0ea88a26f6fcebe27eaf369353d28c8c36d599f390e19ad6e3737b13b11997d562ee31db78d931cf071e54267ad1c70784a3 41 (by decide +kernel)))))
      (@joinOK 101 103 105
        (@joinOK 101 102 103
          (@joinOK 101 101 102
            (singleOK 101 (apply_cert 203 719 67 0x2ac0d88f401e55a277bb38a394c47b90746a56ab533afd1c19dbfe19e28d6862ddfe8d4b9aa94df2c97d4a6f8a5d1a4460f104a74c81e2ae18ba79865468d029ec41df7f144a0544b1762339997acdf1999b85f6fcd00ad1a0c30700a80f7bfc8309e6016423aaddd0a828e70f4b9dbd95aa93719364fc676452ec365df393ae99b1083b759c8a0b2faca8ecee2d14d02d8660382bff306bf3f08763e14cd037df983839e25d2c3ebe7dc6e8b4e514f32b6b356605e8b6e15eba5cb1d5ede8daccad2dfcbfeea3782882935a56ae6c005f642c0a6e614897fd5f81dedfa2c97ba560e8f8969eb3293bfab1f16e273018684c227 0x17e359a4c6e0896bcaa6c874946ebfda53d8ca80d3ce9c00850f8cf4b459e96a12f2b15bdfece67a8f3b6658ebcbab1a07e15bf083f026ef6c69549a5c760b6efa93f6a28d25f37b6d90731c57caf6df1d33c5c694cc1b35fec6a149d186ab8319413086598b3120d501db9346099c2d648dcb5349bc4098e2fc62d31b3c84f0e6f9262e2ea600ffe92c6611bf28904ade2a089a63930264f44849c8ac4aae6377650423ea637bb48f4e774f7762891ed2a4f71699bf4e6e1452a2ce1e958471f261c20e40efd74c1511bec94c468469e873967607b67973f50d8d642c10c7737d39e7e5e7ff79810a2fc5aed86c22b7fa2fe 0x31672a6a142d68dedf06fc6ef3d95f28c5d3e812403cd4a934e6c2952c62b4d47295f728d5d40e33d9e3218f167a35b8443273704fa98137e555eced35c89b406a34abc597c5d4a240064e3dca7a0a3d53f45520798243848763128968a91a1139bfeef8b0aacfc95ab0a33b13dc06c8c732b8693998c2eedeeecd039bb8145346156c7d46cfcca30164b04b7f8e417b4af0f4347cdebc3046508841c00589b1da03ab12a0714027c1d4fc2753098ae49513afb20588d887a62cd9ac8fe45e9f764608961eec58d3a73d349435f93a05b91c025276ae16e9b35dc16c5c77e928a9a98f2e4d181183db14d62636845e3a27e9 39 (by decide +kernel)))
            (singleOK 102 (apply_cert 205 157 58 0x3f40a890caba481332c76a594a723f2d569627c1e48bd52499bbc4074806861434c6109ca0b6c732e32676a47e73d7248a70d159e5d12a6cd0afff8192bee4e58904ee43ceb8cfff1c09424cfcd8150b0457d41f101fae5956460aab722c44dc7c9281a94506c0dc4ec4b4f7718e2cceb81eb66286a973309f8de350a642db4ea8dedc1c5303beea30cc9c81b61feea36cc05774149cf8dc1fa2c1c51d20d68ef0570cc54d7de633e0214887714b5f99258a4b258a5296c9c904330438 0xa8325b5e94f291ab508af2c84a2a7078a84d36c4de9fffed06c6004160a8399a07ec32ddf93984854d4710fe4f49108f4b5811dc4bae6d2cbedf67859fcb2f75fe6abab390334c3cd38d2f7e38213db7e51525528bf083dddec5830fa32a105836558ca8210933a4d9f143b3055ea359f71f313faf516652482767ac2ad7f65737154b0285953606870043eb8e91a86eed5394cc1c5db1d0fdbf99128960670d6e65da7720903c00a7326d58f06d890f2a1f96a60e531585f19aea83 0x310bcaf47b51036f3575f9922928387e4a04ed2978d8002442427a44a7de8362d0089a803ea4056ae5900610859e271cad040961e4b3ae0dec3b178237d15fb076d8f07fce1fe6ceb58ea3f0fdb604adecd29f9d047b6666d4464eb1422de67112f7efd8261f0478e61425969643f425a24cb89d56729f79578fe97efefe54e78cfdbbea2102c90383c903d780a68005cd94ad588cb694b6784ddbaa2f398a065d602ccb940ef91d926a06b442de5144d4c2632e224f3d8dcceb7077 34 (by decide +kernel))))
          (singleOK 103 (apply_cert 207 1319 71 0x5090a25c8262a952d2de3a5977c52d08dd22ca74c2067c9974d9f27d5bec561d06fe7f4fe09a2b5f7cdae76bf67f8591698cdee97c421e14328a2c71a3a08541c8bcc0eb8644e4e2e1c5327b4972ae1c1ab9beb058dac4711e93b18f0d43957c94eed81774cf632f396d9f2fea00a7a1eb9181526c038542a10450edf4f511bbf8d50d9aac0fa1ac719b441f54d3484395e96a75e25ee9b61c95fe7b194ed16b1d2406c475d0e00701e82922edab91406319b621b805e145ee3df615310b2d97e34b6d43bbd055605e0ada075dbd90bf40081b363d22d3ce7f3a830615aa461c7cf38cf839d663a314fd5954c0253d12649cf74f20b6c0612f94c8f9fdab389d547f05c15c259ed1aaadc98a376596 0x14965cb50d4c4dc8fe5a9afc8d7eb531d276ad824379e740fedac9fab9524d4617bdee39e4c976b0efc330d77919f7d4454f162727fe3431eac8798c161dfb36b66da64263c325fa7b8b8dd4f99fcaad9bdf5a57712587777f8702ec9474e4c6c5a2129f52549ac5fe54f8a7a6c165894749e95f4eef86d5334d4651e42f507146875e5f5eff76ad3478c4e00dc1a0202909870f63c8f4c66d70a5330fca1cdcce8528f225af35607d2bb311dc57ad629212ec622b517aea557d85990213be7ed8a259f76e2bc31d1333803d11ce3a209a9ca77b1a4619cb89c832f25d685d816dcc8beb1f3877e7872667f77687409fb4da33a5dd45a070777ef6ac037476c1c778988451a83c9c636665a7f774 0xcfecae3117f6fd940ab893ae5f16d9c976cea7ac875b60a42277ea8c843711ffa74ef57c4f064a9c4182c8a28fb5a072469d73e395ef0e495e51a2c9b69adb6b1b71654c77369fba25f3e297313e95ef88e9fa2fde189a0f3e8998940da40d16ee7b9e5c1372efa34357fc8c2b5bfe7e2d4d124d0b91dd804d13dc01baa361f62974a0188575cd4fbe8207b0b3483a3e973d94ae90a8522ce7b31503319e3e39e0363c86f630d8d76d436e72791ec9df89ee08f5824d5347f2eee72862157ab46251323fd411a476934138aa4fcf8c29326234a03b8266bfb63dc523b631e1aef8707eae8cb6777c0914bc9b97f5afff1a73eb641614a0d3d39b7f297c4aefe14c65311af598cc86329f9d1a4e1 41 (by decide +kernel))))
        (@joinOK 104 104 105
          (singleOK 104 (apply_cert 209 79 54 0x43e5a60972b31a28eab5e03050f56e304c4c583d15031e5feac57faeb43366b1a504aaa5fd491c1ad38b8161b76b3b2536c2cf01596d03ad305df1ebf717bfeca8acc9b7570ba606a70d52fd89ab6588cb2a3c3115c2673c5cfaf65d20ba30135a3a60a343decb88f7700d1d71e759a8060c5538e97c4146973fbd82267f2bd36112b760088ccbb285985d7a37ed87df3efd3986c744f359ece09bfcf339280973977490e87bb 0x124d210afd489d71049431a701cd7cf1eebf78027d600b168562b43773a58c6290c77bf87ddb8e46355736e6402de141d94878470791ff3871f270e4276b68bab9ea266374783a0d8f4100a28a456e2ea3e5ac7e6c8063129563fe6a28cb2477fece4089c98d48939147a9b5535f465d0c0b15de25c9bb7e4a22fed8ae11d1d5f086b81a6d05d8f83925d190736b8ce189f0e527812a8520902ad692feb41f7a97149b2af7c0 0x2fcef2981aca609bf0bb2984e1b56b7746d9b91d686477b388311fb8c87bbb338e2fee6188a055a35651b48a712fd9449720f5780d52fff74d318d7479635981dc045ab5312dbaf00f32407081862f9aebdb53445b83f78fbbffcf994ca5ee150bf8239f4a5367b0df4b0b82b6eacf95c161b2ec4cbc2155df44d6d757cb1836c445abba8bc8c9f1d0ac2a7e9e98cf0b27eaaa3015c74fbf54d71e169b4e4ca2c864810495e 33 (by decide +kernel)))
          (singleOK 105 (apply_cert 211 149 58 0x33519f4fe103faa3dbe4b799cf5ecf4ed70fbdd63db380749319e9d48c0be4fe0a698745731ba119a739405b240065bbfe1965bed9a98b36b049c34d657606f0534419ae128abe85179432ae22432c8fb7d3928f619ab40788909633e312f5e0c3b1dce2eddd28abe8e0315eb983da540f8c754f3eacd9f7a2b18dd3f756c1768500e7a0d9c9ec8b1b32998cc3b737b0e1f2ac297d33768fb32c8930a3eb2ce2438fefb5e3abe890640cb10113b60b6e1be3dc4ef725061acbe31f67e5337d72d 0xa3621fca028c7d5483829acf682ccd3ea6a5e84102d76c75a14a6c692a577911d4f295f46a4e2c163a16a0adcd26661ac35f0e605a8052675293a971f0c40ab7d57234902781fc92c2d88f8d0aa743bd36f0f9a48b15344a8e6080abfb133982101695a0552b9dade1a091d4cc4ac99f24054f0867b38dffc28a532d55ab074e3cbd08db3f5f0f926171071d5f973c9c5d262f111125b7aa6f25d4015a0bd99834a0c612900d270c12bab81c2fc5d85495ac1d28283a9bfdabb93eea51cd8ff 0x1f8ebee45c72f6c8c994349b08b92477397cece58390516faa8c4aad23c079c6102c33c2ce6212f4070c3daec58859bab8cc7723f9274542eee0ac63e7604b6f6583885adb5a1a92636e56f95fc738ae6a990adeacc1755994380fd0957531675c0ebf5498442a9a8b332cfcc44ef641dacb9402667021fc301f122d6a88f333adb6c38331055dd8ad702720ba90e79329cb4007470d2d6a82d58f8c9fb9caeb50fc2cb4704d4fece8c6dfdb21cb25472a6f04d14967ccc4f72029b77a33753 34 (by decide +kernel))))))
    (@joinOK 106 110 114
      (@joinOK 106 108 110
        (@joinOK 106 107 108
          (@joinOK 106 106 107
            (singleOK 106 (apply_cert 213 229 61 0x2b0d5e3f50dad412d9418d3ed91d174f4a53368173e66681fd93a57365d514bd3e880c4d1de7b9a6a5b12cfc38434a6161857524f04120b8f71ddeb83e4fa22b37f19b4bf4e480cc4769e25d4cee8ff7082993ac7e7a05e8a4dd5140b04f696c14a1b1089019de509d8d945e3c52d066b72daad37fc6c7bd0f9b74ef317a64738d8d922a11dd52dfd23dc6acd3fe86c30bc6947ed25016b6c4ac4a585b6579454eeb91444a16f45016f284c73a8fc575b83a996234dc8bf34a4dcbab60d14cb7a5861968470aff84aaec24111852d3e2b2bf92 0x5a3130996f0b3de5e9b50e04ea19f8443155d0d0c51c196bccb7aad2f8e75087216120d6ceda34987b15b75d51e3dbf234225ab6247aa9aff6b9bf54b0b9c6f348a844e50fd3d089b51980489bb88073229f1114dddb86bde25dea9da221e806e39d115693c042078bc4f93f4f74a7c866ecb512d5aec442f5fd304a8896a8a734fc85a8c0b1b949e00d17d769657623aa349f5097ace1c1d19d11e95a4e9f5d7ebb73f7870a526153594824ad1334b8ecf1118943d81bd38ed46855d048381d65250f543b254e2310f304cc4d45c54278bd 0x2e3de4d3e5881621fb5bc34239fc278b16d024f5a25dd05832b5e21a619ed0cb033f80cec8adc5f593bd3c860b99065c19f250383222a65ad4a84b4ff2b0cdc88f2d4267b038ec7f21d81fd39036498b10745ff47627b81ec85ad1595f313925ece3798ff8d72caa8f4ce74b75aa4d315113a5c66f72ee047e5cddd8fa8179ac5f8e86d5196aec06312a47282f027c5681b9407c67305b7ad360427be0071bde66d8013721d2ca9499af9c8b721a6b4725e20fbf7eaedef7a44170b5568bcabd026db36cc1272c48bc4550d6e7f7cf02b710 36 (by decide +kernel)))
            (singleOK 107 (apply_cert 215 547 66 0x34017e44558d3882cde9113af5712d76db8846c537ff067f389a30fcefa9759806ac9a83ddac751120e0b1ecc54efc1df8697ce09bb4e1db5d02a70e32fce8427ab8ce397ee05aeaec7d45102602e52a71948a3f0fc0606b5e9359ca2df89d7638562bf14bd87c665714b238a378d8c2d40b1994170845d27490f4cbc9908129f6254f96de55de14dd979489d52f33ade0b3ef279327d0c1f4119a5e7505abc95e777b7c77d6cfdd5fa88ea9f8f8f99ffc8a9c91a6f8ecda17cca2f48b8dc4cbf6fccebe17d25a0d9f5984a604dffd869c13654e89e931431a5578ada47962a70a0113978f5924ddb5efb55735f594ad16758e17d4ce83 0x2b9b227855428401d051d6fba4bbc18a212f699b90fbed17f07b69f5ce57be708b8696880e835e856c0c11b00136b011df9747b13ea7036cfd2aa037d79889627ff93764107e74b2ee9b4bd07d166307d2ec30163f149b9fca454f8c0eb7278dc86cd4c7bf4644165eea958734820e2465ede8e4838dd3cdbb7e4c4b77650dfbee4f13e3197dacea50c424440f87f47a69a8e5e763b6d7a11e09e57831dd5dc631fed14f00e8a01ad49715625dd8c30e5389ca618d4a1d1abbe44d94bad98cd1c442a9aa5c1c42bff49d4f3476a1f462a257ec2067f5a3db6c3fb944536eaadfe11c5d4f6d6ed78b5981e840474855561486748e7bf7 0xb248470e114f8259dc9e10d7fd95ae3c8a3863a1c859e6e0806a4657effef8efae76f293ef3aaa697d82ba75b7d4af1d2501d0ba12917d55576073f671f900ff1d730336ab1a2d842c2cf36dfc05718c1e5a2fd3197aa73207f0ffe460b6dda62cf7f2c5221188e6e7c9b42f894ab7796c99a5cc9206a1320fdb37d2a28dc701c64c21064a5dd2342cc3ce3d768dfaf6f8dd4f8d8160a83f0d96628e07abfb982d6b1c1ab317df252a9e78be393ba3ee3b95e8a1cc204fb88f2eb27ac5058a657c06114ad9639a8e9fb4008464ca23fe95a44b400e74510e9d54d52c0d95c1cd77f1b3c67fb7cb293e7f2414e3f9d51450662ebec8c 38 (by decide +kernel))))
          (singleOK 108 (apply_cert 217 2473 74 0x17e12f367cb6c262591c4b7b85aad172c6cd7535f4d408914a56946c9ade635faa2d5e11ffe9fcbd402e6c117a7dd408ab71d0de3f9c70f4979b79747fbe1c92fbd821bf503c5aeda0694a615a6e751382b9edf7da8bf043313b07597ca0b77238e371c03576c3c386b5e6157ebcbd70f86b4ae3c0c71a80b6a4a1f3d7d105e0d622e1e0a436c4c339e330f2439eb058c0fad42f49dac4479a8018a93c0abaf1301ce0dff82d232d0557ec1e4249d0626e18c697cf179ee8c29bb8b827c3e1d162e10a54dc2ad2410661ba1cb65dfea3679ee940a404ad0bfcf569867e607534d11fe47a57ff682c4abca9c9dded509c499db826d6e0b54b25e898fea3b86a47d6387612ad6d9e70d361c17e473460971958fd0ae3a216e5c0e8b24e3bafffec99f6e5e2ed69fec18310bebc19c6261291d5ce37f3 0x2e8c3079e13479d4327feb272a6e9ac28d6bef67ad769da3762c6e2f573d420864cf3e69e0bb0a462bd40b10a6589eea379dbf08193bd06618b11f0f0c0bd360f93987d8d69e64f56ec0d8bacf3be3209d3e7d5d2d600336ad93c994d696a1a2c9b7976d8337ce25d6367540186dee13a5a6cd2b72b22d8c95e7fbf151651f27a93c4e182d7e14540e2d2493562c199c68da9a16f8130bd45afde6c636455e5c567fb98a03b0a5f134e40fae43e9b28e95947c7f372e8da59c0ca6de50afa65e5104b245c9e0570eef5e9e5d4ad17a570b7bb6d01c3356f109f793440e3d93fd4a6067247545725e5edf22797db736685944017ef85d15054cb3bd71b3b3c82f1f54388ce56ef0341a63451abb0d0d5bd8d0302df88128ddddadbf03a746e3a7803422a496b0a6393d21ca09080b4a1f06e057d 0x1d272e2625033859f0cf7e63bba1dca6a0fe1e6388a4f31aa82b32414d19bf52e175b480290618085c4099c15f316aa5f353b976917a29915349be987bbba5aaca0129acf6a429825dbb64390fd1502e9ee2cb3538dc86ce8beb9867f021860aba579244799ef626607cdf866476da107658959a5cd601d931783243396ad2c6a79f0b28bc5f936eee66f80f539b8835678c93ff0157a5a1b8fc1f8809b6f7499e83bbeac273ccf74f3011001ada65bb97aa5e7646562418f6fceabe2e1b1c91f78699344ed5f4007a24dc8c02e1bf2a681e3d42412170eda9160cc0ee1ebc6be23d1669724f0224dcf597e71803098a0512c8e6b31117873769c69f3e21a2018034ba52d7a7aeb04aa113fe0b36679b05089fbdbd3a8bdd450511224d94e5ae0f837aa53e327075314e51d2800fb59d42e89a6 43 (by decide +kernel))))
        (@joinOK 109 109 110
          (singleOK 109 (apply_cert 219 1901 73 0x985d3623351a61cb0f61c16824b245e6391b2455954fbd28781425b5eac1cdf9b653cb5d75d4e1ba0b263fe1ef2668057f940c6531a3686dfafadd47c2aed4989bda1cf2ab1872e9ff57332419dea9129c343f057e083006dfaac37b060b085591c891d44124862268bd9c2c09347e2cd6005bdc7a3d5d629d086168735fa62cb2ac61dde24d9d4aa183511c033e287a6b17934f478229d1a2ca9c511ae84892f6ee3dba3c81337d5ab8ddeb393d9f3e5d54e3b4e17a2a9d082d4c0b32ec302b5acdaab74a854e35ed01ba4e53ed353aed5da12e5dcb668a271afe4cfb624f82de6221b2a6744db3fbde15432233b40510b3b6c7dfd49fde3900d45bb378dff11db78d777eeceb4da38236b5b87e304b8423308ba5f379f602b225e08a8dec60c3ffc49006ad0655047b4de1c4 0x1947cd743c31a588aa1439b2eb28f352586c1938c0bc1ccaca1ffdf8f6c991f8e46eb9abca11746c4d7320728d6c4c5aad8ce28957ed400c301c731795eb5307efe48fac54690d8b6a9109b6628e4e291b8fc7da02d2a8620c6106b44b8c2aa300c036a82e274d42b614a451424f48fbdf1ea67a22d97293bc5448a4dee4e48bce67e1ad3cde47114fec22947b2e80379c7c9c12e32c1909c691f24d25077400e20fcf8a303194c7c5ae602d071102df82e911ca8b8e400cdc486dc185d5342b93a90a205944b839a7b78ea31ed422ce974da3002c474efdd3981c7b71567e6fb8d74311d5630b2ef95a5b8f828ac7bbd2725f131fb5b6b13e061732090d55ff6dcc6fd61f4ff8492d8ff60b33b9b7dfe6c6d9934514d74dad5dec9939783ee74e3b672dcd9b48c103432fcf 0x74c739f94f6685c1c4807e7ab38e114630c44ae434f7d9d4351dfb3a0eaf1fd7b1d9c264b4ca662a1e9639364c7d702198ac61ff901d0d910eca09790acf209b872bfe769264577f05b378db4bef7f5efdc4a0571bd68d6fa1610091c3d17011c202e16a36e05c3895649590b896719d85b0232a2fc190087353130d5285daaa39bb043cbee3a6a1f456235757024d035d3c2917fc53aa0717eeab9ef984d25771b7618538a926f8def8b9cfd8791664e3bca136ca0d04093a95b785dbf1f0627aae76b9fc0d139ee19a6666dae6f0e7f7c2c4d1d34862205101db7cb46cf019453ac969b9b3e54ebb0c2c1408abe30b1a1b1df94db032e8b0f3698660e4562fd28040c81e811ad29b12343e159ae02b117278d645ac8c265745ce29bc658660c38eaef9af031d163c9926e 42 (by decide +kernel)))
          (singleOK 110 (apply_cert 221 2549 75 0xa9616b836242062abcca5efe664a97e2dd486b6f7743f84a4d443187c9e3ae921b7302b792027ada1884495b57dfdebf047fc79016dd881383f5cf734dbee429b565e880942244429cce046a1746eaedc9797fd3cc7583dbcb6c3078b33f555449c6d79e502bc62f649056eb8a4e5d7fb7ad28958c547da62bf9bb9fee7d5e05702865a91dcd50110ae5d6f62ec13e3787cfd47f773316e82fcc7a6beff4a5bd347749a593ab9b66fc414db6796e7915c888eb99b4cd392f6b362e82cebfb56bfa1c1d1943370d748d1562be768972d99815a2c89baad57e48c7fb3be77f9e1e83b4f9dd24ae79a4958be2e0bf7c5d77848456bd2a873920a03984509e09f4f3436628d4c929e1a23240431d477730b26925a4109bcc5afc0ab597ef86c60273db0934b272c68bd485842f3578fddaa43df4fa448cbfe16bdabc90e 0x13fc8a553ec8ac1772d94bc4b3c5069a5da086cd3ddc724901b81feca55d1159b3debf1ab2cdade15d17938930dd8d1d0d751c1983c1a9abe016f44ed7e97abf875d8ebbfbe30e7aabe57727501ce91493ee814d22968743176d6e3378ba331d84cd6da49ce0987276ea7607328a37249feda23c96726eebce24f36ee0dfa41f0320cc66033f4bc52b31b90813908729dfec9bc6e12092d7f76fb53faaaac0ed06084daeed43c54f56d4c0c90088c0ea9cce5680327e0bd79641f263ae2e33d585ffcf53b4d3088e29b173e51a97ee08bc4486f3088a675493e69b33ac9567769fb6fa700b3b5789c29f87156074a5bcb7e6066a16a64cc088741a733283463f4f4fc58ea0603f03f2df46bd104f917527d3ab1b3527f3ce2885447233b16c4c99a9a96d429afa7dfc399b09f8439b1b70b7043a63c53c5325866 0x112edd678a44126bfb976653ee3f8341413c83399f3837374013b2993d58bc8b76a6fc50589763950b3c22c47976445b21df7cdb77ebade5e68794c9806c966300993ff11e68f772aa85050c248ae8a8f96d523a181be89b39ac256b2246f856b51c854655d1cb4facd10c9057082f5bcca4da3fc81c04f6572e245f50d4c874b559d7cb75953e576dd30f87d116a3192e1df2f7561e75b319b422a38ad95780f00d3756915ac7a3ac1b50a6b76f60b7cf02cdb9e4d74f2ed2d5c56b087ec3116b7a69e9364c44f8eea93ce6499aaae0d1e0bcfaad9c8311f1ac7b4ffbe4fecb717e518fc4ef65617d119be30f13d93c5b27a59ed52bd10a563cde80232c9afedc4203e5fc9213492c97401a4879809fc8b2a362b83b6428ffa872d08837087264db19580dc57a29472c74f5d77f1ffe0e8003a63cd2f6b3598 43 (by decide +kernel)))))
      (@joinOK 111 112 114
        (@joinOK 111 111 112
          (singleOK 111 (apply_cert 223 991 69 0xa4f613e066daf26cf7be0c59404905946cbaa5a6bf3b48ec89e32c6d1d539d7e7986b4a56460a554f72ca51b6d65f4fd804a32a47c9c531a925676e27ef3f1fb84e72f23c6434842453e2a81d41bdee0da4265fe06485e691dd39f6bb3bc4401c5f2aa58e92287d78c18f353c45f633eee9e1007d787dd9b7a4161ae8b285cce05349764e2772bfcbb46440c1eba6cf94a2a324c0a85dd4bb9391add42cdbf42fffffff37b2e731c03e7506e418dc7c35058eff3fc426fadc95f01f89d8b02c9dbacba16c6398252cc9d2b15947eb28f8a1c71e1e761d6a786a190d8338f71cd045872f4c517deb928c8d4d93d4f667f6d521cac266c0029e05e324d0c25f544d2bd35c341ab642ade849008b23216e22851a2168a82bfab 0x3df37cac9814e270ed42719fd255130e7bd2694ce3ec4da048544829b3c63ad46abebd87a6b16b0aa9a92255f2be95340187ac00b1285b687fa8f31a7272728a9414b550fc0f6b27f9279d409f24c33f95f7d54bdb5348238f6a6f67a5c0047500d2bad7e6f228738efe3fb6b98a8efe92d72ff3f3d5ad97c90ce851afe72b33b2648206ebe2872b991e41e460ae5b8cc934238d641657881334b8b4ffe57e85f6602945e552396fd5631b40b4bba8d25b5cf5c12e4431937a0a1a531024b97e1af1b3d596681d58207339a9058f89ec9e52954806de31a03b2e2a57907a23ad9b5b30fa9aab7c09c94f6d5b9f299d6b733f3f783a07192d195e2adbccd3e1db62553bdbe14866333cdb87a875bf011c6fd0b90e0049c5 0x236bb8c2102bba9f2410435f77f5787b610ebcd129c60718fd5c2977cfdc222b0779137475328b73c135feb35958c591e8d1ea9556b0b471c178a383b7aac17323331a14322330f33d7b5e783869af64850ba38dc0282822f1725c506a83900e445938673bef9f9ba8f687fdfbbba3c363b9cae69349e8686c3e110b5f2f5949d81e7950053255c891c077ab3242def63399bd85d53ec6f607e8c8dfbec7c751d01eb37f14ed9771b4d554ced81efc8c86825f3131a4552616cd552743c39dc7ff8148b2d1d95cecb27ffa8e84be1a1c098d894cc1536125fcfef7f84c842de559c7073f2098571c48bb9fc9541406e28070cf8b7a40eb359cc412691d7c3580b0c5a1aaf5370a95c128d896728d96fa64d082e9c56cba 40 (by decide +kernel)))
          (singleOK 112 (apply_cert 225 167 59 0x112114dcec0e1ca29c5de767115bf0f5ef2a7ba34e06ca2ea72306b348aff074b08874947b004652200106daa63b1c135ece710aacc81089dea62c9747a79cfcc355daa8d402651c3dfce9d76815e3e5df63fd58af9dde44224fe9d218d7a6b132fe7955bda7015fd8cfc8eb683f3224624adb11b74ae832f32d7aa4d900c523639821a6de96a00211c5630276dd14ee2a26f08b646d1e256af7c7ce91a91222dc8afd67eff77676bfc68e046aaba7c4cb550d6a9d0d6485f7f71a04968c7ebddeaba84e9231c9f0d2f6325fc4260e186d9e 0x2cf19e74ea37873bc24ab4a4b94b443b44194f3555e0aa0142b8d6c3c1752041693f56347f83ac1457ff0b1db45ce363fa1fbdb524bbac07d01f8901b2fb9b1048524e859e648967d3ce24c20dd6d482668d988444fa87a2f68de93e99e51aba2345ce43589f937d4dc0de17fccc70a8e3d67669f301ae184fed0a77218322020e20a2c43f5a9b030b3ed1d90264d041403dcf0b1c38c9dd2b788f42b4fdd2978b3c71f54dda5876c20da6cc7aa34e26ed48e63b4cd11ca9ce9a3f7a4db64661ea1245ef61e57cb9f98c7612380121ef5a 0x166413456a36b1b145a9336b6c6dee2d8796e7e4ac08a2bb23973ce2f6e469ae9523ee4d86d38aaa50a4c8d5278116e33ef4216213153c493381e8609131810e463c32e0f8b97cac422f2354e4a77ef8c67288dbe917cecd36b4a412a0103320889a28fbd0f30494776bf7e8bd58fffafaa24500d4a49d7a96e1279c5be54bcb01e49b35bbd3dcb9817cd6131cdcc520d1d8afd8fb523af8f7b57dde82bfc5c4c517900e9afa3de61daf358e8ff70e63c1500d0e7d9ef84dd479a5303fab5d0a6c744d930d2a06889b09b6b79ac774ed78 35 (by decide +kernel))))
        (@joinOK 113 113 114
          (singleOK 113 (apply_cert 227 1061 70 0x34eea284465acea7ecc95336f038a4262fe28aa5a1ece3e093c261f5f9ec7807a7dd69c1f5fc0a65652f44b32611a5586ac95bad0508dea88e66d6ff0f383e53e17249780f86a9d9d2d741112d8e4251605437097427bfac72a80be1d62b85739e0f1857fddd18c3286a1a4513e482e6e8189b812f69702c4ec6ca87b0da01f574d34188474605ad8573df98190406335beda214e75ca04b15e173360df987a48ccb016e005803c9f3e552e4df273f288deaa5984e469dc9a307edd3f6ff3def8807eb5a85a5e1c88523fe93fde25dd2928481d731a91ab16be92ac7d1e560f4cab9e6d12d6f4909fcf030d3685a69a385201ccfedfa1f0870c308e4b59991040887e335e6d9a5fe24e3f593191549ef41926f16b2816c55ce57015e8c8de583 0x12475af56559014acef3c0e8855f58d9f7ba56cea6808cd245e77c96789259953368d51a1bceedc3864676863d8c0b8ef845ca06db4106d66b712ff9780e0c8b3d16eab994eb42b6292e79d442eb9a1092b2b9ddcd6eabdd7f52b5002695a8e4a288e40ff91f97fc9d3bc9dd6d4efbf7bf61df82c2cfcf7a78a54041c7a5da3cef45d60b5eef74c5164619bd33d09da2d69bcabac9d0df56373f25f571a271f46915c9c39feeb59803e3289ae59061a24f0aebeb9c1072bf54ce721b134636517ac8ab6d8f9dce8d1cfb2ffbc9456c6b458d38836ec48d2ccd032f95a677fd2dbeed9ba6c64b1f02fc131decde3939df9880562c2078ff110fe498972aa9c45f51244d86c7b053845dcfefe75c34490cd64536f2f67b7967e55959e2fec48e 0xb1692c68c876c2bfad3bb1050ae01fa550e055fd3b4cfebdc002738e82d4cc516fec19f1a012239ca8cadf2ea6b7c6e32302911257c9ee1da203ceae3bad17a96353ba42d48660c09ec70ca32402f252b7913e416f1e7325e2bcf83e3f18b7f9110c112ee73884b7c7272d754534c369c471725aa465acfa9d085d06f448659f204465587f0c3659bb40a2cb98cd1a2a3fbca444600bc68e95aa5e6460e80385f8ba44bc72be34e7452c52e0829d5a87471a239bff1cb9ef588efd7335c466f8cafe7e93a73eeeb239be13c01204f0faf647744ace4696442d675da46e8feb1d507aa668d26d77da3ba31f07a75a3b8357995509dff383ef67417cd56ee17aa9f6762917ae97451efa3f86166c2a6eb04163345462f6f7aaf88018b364911 40 (by decide +kernel)))
          (singleOK 114 (apply_cert 229 2087 74 0x9c134fbb32d08283ab2c14c73414acf961fe687dda7d433adf373b2ca1624d37407b55785776da8cabf6dd613e56a73e8f59bcdbecb4763bddca00c95ca0b9154829d1f71242153dd3cc876823bcbfbee390137e475c6df9188c2e10735d0ba9c9d533df4a74618a183d514c9ab76f7ffa7fa4d551fd97f147d0ae259e89fe7fd64d2cb107a433a0f9a8292e2e1f684165c8683a3afeb64f0def07aa32eebf8eba4a0eae1d8fa38bc0aa1c04e253b4d72b7fa6424c5bc7128acdbc753875bb4f522be40b057d2acfda1c96b0d615bdce42c104abb572518b641d8edf2be38ea8e6672e1f7040a1c56b36405f2b103cb7af7f48e692b35fb3f4577a4803d234f6f83a4c532be2f86b89788c14a43bddbb552c38caddb01dd97f0278431ede6e363635fc0e7f67413bad473cb025b3b05422ed75657a73ddcac136493575898 0x175fb2c7e6a4184f800812b73c55db5c34663dcde2f58b74e846f01b3d3c75db83e494110b65d3451f8d6e1795d05c3d626803859a4daf11489cdbb59cb7840c731209a87dcf52f40bf47eef18c8bb5543e015e438fe3564f81cd4db9410bad926b3f14d8dbb30079dfae66c0980a8a1b6269f737b6423e04dcde1d9acc8098c617e86148c08647ac6f9f6afd2be02299d9fe63219c14bfc36d4d98f163acf8115d3fa7bba930a4785b6c5622034bd0743bcc2b0c8ae85d0b669ef36ca5cf253875c7744ab9adf85aa76b6dfdb066a7dd41265654b6c7926f2913645e82f2af3d1ef6a5988078de848a8d5b6c73f1f493e4058631de6a7323557dd4277d25da005f2b24b7c43d8d4ebe52c1f598bfe7b8a4cc8c03ab0d9b2e550691e3d36891138dfdedeb3ff946f97f51db9e0c88647f8821a4190ec013e1078f041dfd 0x91a43be307499423722686c9cc03dc2c4c7d43c0ccee32d21c1f9c270ee7943d0158459a4c5e8a63ad6d4c07fd6b2e534cd0e35b55fab0ee7e1d7f06e8fec2a78bd7e19a443c109b6c0cfada113af37825dce95fd9358f773a2d6ed2b158c09617484199ed5876fc006b1d2b6a4b0a40b59a6388d5554ace5628633358fa004c9e834c974f008529badac5105887120b169758c81d5883aa2fd68e00418b87e3eea125f12e782e8ce567b986caa560f5e92d139d7d6f96adda31600988d7de488e15ff198de83e6fdaca2bdd29c11dc7d5b22d57201a9adb589ed1001c1192758e83647b22e43592495136c8f872d70c9b508f7dee74a73700c952f6c5e9d51dd35f8b5328703e213657b22988932eb31e69e9ecdc264c7fc9bca386cd4c46191c5c950d4ad8f6ce17e4904022b7bc0a7be0004c838d2d09edaa5ef1ab 42 (by decide +kernel)))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem blk115to133 : SpanOK 115 133 :=
  (@joinOK 115 124 133
    (@joinOK 115 119 124
      (@joinOK 115 117 119
        (@joinOK 115 116 117
          (@joinOK 115 115 116
            (singleOK 115 (apply_cert 231 431 65 0x89d2ccd86b57bba06d6bfe4c66042ef46d06a8d2e0229b49f04fd7274db14786ee07dcb3f6c4add72000b842cff37e9a5158e9c41f37a1cb38dac77c4058569f4fe2d647a81de4604c63aed8bd8dc933f68bd5d39760fbe823e43306b9ceb49e2c684923bbca5b46f8c96283501f76d94eb3adfb5e0291825a5dc7b0a2a3cefd04d4d347d324e6b65d5ea7ab7b42a56847afb248e448ba09d5e361c5bcac3448fd01e95a5465f96b57ce3bba38c9513d0e5eeed5f8329a1745679fd56c628395e80d2a8bb0b3a6ab994172da5df950d9518f55488c4537ac20c441ead28194f940cc5729275427d76edae428ce61af5d8e23904eecee275f7702b8e233d0fd 0x58606ffd6cb78aee6bf289706e2d3d3ebf46f14e1156637e26efa56ca7b4f8f0d38081cd4decda3956d6058f492537bbff6fb278fd93eb1ab07e6da7b798c12c524fb0b631386e73350d8ed639be345916882f36073390006fa244b353d6a8a55b0222231b4872ee5198de9d1bedd68fbbdc0dd7f57fb8323b092c1ef6480395c6afd1d7144fba8679742f0aabcf24165cf7180d619532df9a17fb69f7f86426f5686b5b9bf0645f8045a6df08c198e7f589edd01c4e4aa862d7762d073c78a3eab66a26bdc39f38fa6d2e5b6d554cfb0a872fac3ceb7bc914319ea7cc59c46f7e70630892187e2cf183f39a363cff6f23dd74cac0cf122d950835510aa4 0x2b9975e94510722a3a51bcd9cf4a6e1d9f14544983ccdf56a23d1d20aae3c66c8676e1e77cd172a58a7be224ccad0d08b190903d89e849212e25124b57d32b29d5008ddf115babd3ff20e28ce45b616ec7d1cd2bf32420ce486b900b1509dc7e339448aa9f7a763df9a6a04c2d81f09ac44594edbfd4296ccaea300ed146e7c50f58bc4cc886e4121474b2ffe813847f7dbd65e8d4a13ff38943b4142de691ee22c8aa6a215407b47dd94739601145a704974ef92cf23b1fdefdb6089c9bc6e1b9ef895a63585745828040e760efd46d31c98fc031fb098917fd1dccbf9169129fd74f7e2b31d1c32a8e5d8ffd28c8ad27f8a5322a5d86e1576f63fec888 38 (by decide +kernel)))
            (singleOK 116 (apply_cert 233 157 59 0x4b5bf9a9abb8eb20bee0c582cd6dde15577a792275f3270d38805a053d233dfeb45f6dd5a73f6ec49c6ee4684503f5899fa6b4ca0ea3ede1f2d96cb16f84dfd19c1a3776fafc4d4450ae6162fcc0b307f67120f36d262bc9e5ba47b55394737387caefd681ebe881c810d9fddace223d255a5ecfe4cc6f3776d837dbee9ee7ea4329753edd9b15b1df0d646c94db00d608cd128d227d0b7c904fe59cf31d240a75b990384b07ed298cb2569911c611b8cc1794a24e2cc18d5c8ed69040a563fac8223979ddd60d875998553bcd4de1683d4f6bff7fab2 0xf3a6c897bde1bf4373f0d985694777c1871b072d2a0ab698fb5516ccfbf29cec095c17885fb16e7c8f6e8a09221ebfe77bd2b922f7909c0d637f54bd04e144f49b266e0571bae92d677ceff53d57501d3943971921ab7e51f28be31ab80fe794a71d92c41e3cfb9a2e14bdf62e295c7369c2f9256a32f3323e772615bbfb354cdc70e1e2fe3e00c67dffd4b40816ad516337e67b454702147200f253caba10418c4da0fc08101fee1928edb4fd1445dd34dc346a7604c357e5e218a9b7580ae627266e872104a5831af1298f31cb24ccf436bd2cab4 0x46c05c2b2ab6625f67e08cc6f648ae95fdb156cc18918ea72517a12109f51a8ef88f7ed243176534c902d00b51f64c0050389db3ac89dd4bae68af7ab258259c8b49d8cffbe4ed25375b236acf0c12d26890c897594cf045712549110d72eecf5d1a85f88f016b8b78eb1d78b97f38d33d9e0425624539f5d13d7c1164535fe244b2ca40c348b37a5ae44f0872ac2a65021d84c7df3d5eb57c0607df29e78e0b9e16210bfe7c43cc526a4a5144fc635985e73098c20f2eee6e835906c5c8c0120bde899549dbe3d9c7dfb8ec903ed1bd4323a30a01f 35 (by decide +kernel))))
          (singleOK 117 (apply_cert 235 1733 73 0x3b88cf0d5782d239230d81d7ae53b85f6ef0e9c68497742f699e98d3091f74f7fe5d167bd379ec2e68d2d6b390a2f3ff87dddd5e0c2b6601f5230a8b230373e5c8e28fc7259758b37f88020a36f8bd0970e7f926fbe7c81e25ba6cda472f701b035b7698ab3e79dc4e508d97bbe7e7afdb62bfba656eaec07933b6bd778f316b8697d31ce9a9388d9c8d07ce60d810a28770b4922e6a9868ee557a31b5b1d3b11d4b3ec49fb32567dfc8ed7eb77c7961c40d0511b2e4e19a20c75201e0aff627f34691b4bbd91b2b9f0861aef6de8603118b98be67dfb6382c0224fef4014c4176a8adf1689ba290143554f3a064e88632e90d5e04cd0e44680259b0f18792b97937866c4f8b3fcee2f84a255e8ff07b5a47f90cc1654bc296ddb70d831decba96ee18b87c32568cb7f17f47c26b40cbcee08a4725bf2ee253092d59223eb5 0xb32df541747579f3e28f3d8dfbf0c0d3feb4dba15d310c7d78ab91545055d03b03a1e83c4efc4e4317bd4421e0dc94196a5032482c0aa8ba6bbe1ca672eee5bd22173b431f5e8caeb730a574869c5a2ebb0a79ae99f854eb0475b8cfc54e097b8e9c31c17c406f5a29ceb1bc7cad57101d1f4d72c1412f42d4120669024bbdd2e376e84be3f7b252208d6ec7154f9e43a246a4bd45e734c59b33d3535aa09d5d0dd9844c3fea4c9f2108349ec0d5114876f2399994c7b457e2124063b10e50980d1ecc7a192e039c135903979df8e850a7cde37aef14d5f6044edceb0982aa7e2d44a32ca6eef1e925e137ed1e4ebcda67559f6d598a9700dd72734cbdfbcfd5d4c29bfcf09f65ac18a4e31030818ff3f56d1cb26e96d69b110e4b3ab1a718ef5ce33557869ef8ac62ec1cd90487bafff4172ea879e7c27509a29a58ff6 0x224be4836cb226fdb9fb2f3bcd7dfcaf2751418b18cae916cb7e6841a96aab42177ce04427d8065174d099a7d6cdad34feec7379bf5429c4ebc5a6f12ec6e9e37bef075c895cd48eb82724b779112c4d093e480c52e3d22fd78c83be4add83a1c33162205a38b3f4f22a4985e41698e2af57526b4c362ee91ef7ffe03fec0e76d18bc54e0fd55bd1b8124338cb7530daa506aaf0af8355b8ad973142784ff834fe5c64a4aab5d821f3a01865c04baeedb176bc88dfc6f168b1a57e245559566170cfcb21491a51f37489be8d854248ed52c85f9a31f8c5df82e0a70e16fe6e6d17cb813cbdefab4f83e9f5239466e8010882e6e7264c242869401ee2d0833f118622d12308d853cf1fd9e84f80ac117007e6801cf42effc1587c14ab6569a4f4ccccd536667cdbc7104b00996e24baab96f5b309592a709cf3918301c3a 42 (by decide +kernel))))
        (@joinOK 118 118 119
          (singleOK 118 (apply_cert 237 1327 71 0xa5e108990b31e26733317a172e2901bd07da9de32696fc976164fc37b980e92d946edb4f3277d7241f575cf07fbebff8d42db5b43d2caa0c001f353e12917a6c2bcc72f0affb8b6629d8f7b94fe3828138bedfd8d0c8c5db2298f1e68eb116621b73b33bb770af1dcfe5acd2367c01667050801076b3974a937b6e7233b45d6630c7674af55025a0ad0d00ee136b8c41bf3c96dd0f73b612f2f52d74649db451c524ab495cbb4d23c8dc64e1ffd1b5f8fdde8582653c2298bd293de102366c8bcd6844e78bd038d4f23a6f64f026767c93901fa7da0e52a1ae3aa17e7d1f518b6a6a8d3c5bf31cd8c9032ab929a4ea4d0e3d10d4eca305b7cf5b3be3f8feba27c35307ae123af1e4a8347698721b6233c7687920cc3f2ddd4720ee918d98113b1d45634fde3f92ff41031ae01eecf38c9aa425ef05c1 0x2b826e6b54e61ad53f585b738378921336bef03c73fe4e0ac343704ccc8f0832bc219e30b89d7dc1222ec23df118f30683abcedf5f49c3ae4a383220ef1c376df68e2ab6a76b6266893ae817bd3a43a05a54bae37171c757613efd4fb60fc2f07c6ac4e9d87baf02c0bc56f3393c93654daca29eb77a5b7379e469a21999da3c67dd21c95e01828107c9d9b4d56ac8390eeb0cb1934247aed586cdae6e138b425982e4263544d7e83cd5b0ca6046b5177d3fdd8aded8babbdcd95fbc12c1714bdaea1289f798ec819b30f9549126001dc8eb768834aefba34ab8eaa88de3155e14d3246dc6a8b40dfafac064fca3dda79742da1eb50700b8f18ee0268585ef7557bc965c3ed642c3d968072e337f1bec1e86b46bd67879f5b79c9490ede5d273891d77532c4d4ee7da58ea560dec6febde117d6a9f 0x18609b936b467755753c06947ad05d22fd30c8f600479778139b437cab0bbba07aa38b8934b814b8ae08f464fb17444c7e079321a83352e4860320358f3ed627227dacbbf77ad25e80bff0ed708bac1f43fe5e0ad7345746c1c5818e1d5741211060c530f989dfdefaa19cf649025fad8095acb3adee65a4d4aa272d3a50f24d34a8e220b8570955f3227d9c48285577d40c9026e4f7a80b2a5277f931752520d03053c2ecd09a728e897a107f4789987049dc897913b7c5ba3ca92ed6df62362387809057d2352af188591d3824ea0c9431a5a0a81f6de2f71866055358485d96d954c29a74a3e6ad14925999ca111e4367597e6568aabd0bd1f7aefb17dc7eb9ca980088daa84e47abcdb1986e9f2c46c2baaf151029f0900fa39b327d0036535f2a8557430a970ac1902729c81b7963d8ccd4fa 41 (by decide +kernel)))
          (singleOK 119 (apply_cert 239 587 67 0x1715545e3bc7c562119ce825c606165226d6528b33e787dc185a2eec7a36fec344efa2f30f247d5758a820f5d2ec8bb962c17929820b5d3035c82c7a8106ed9562e983ec67725b344d7896a1e454236cbd88480bcd848b623f7df292a19f35dd31461b8babd161a8a48add21867fc4deb91e6bce9ac9b089afbd34e9b02eae2fbdd00ce6353f7ffe4395418276d8b26038b2f0a2389d3e996fe8e4a9a3b32ca47c76a9171cc1361a4786fed66d7023c6e011b54b095fcf8e6a6e1bd5ff38bba94a28592f1d863fdadabadaa0132c499fddf990acce554c85b03317875842affe909d5e907d373bbc93b4f11ac1633949fe9f6d692b8c4a0c608f5f7744758570150deb6e9a400d0bb029085e2019ee1abaf54b747b6 0x124fc388a2e488a09b10ae6e3393327086eea3019bab51c63faf37c5f45dec581605d0885dcd7bf2ff376b63c37c75bde3ede68733e5dc98c377d40fe57874e80b7022c44d61655b93507470f91aa4a7605b7dadefaad59e879474be9b7346df9543020ecda5ec68e279886e4c8405f19837825be7d02013f4751375ceeb61e91b2bb9ebb913e5c6ed3220ca6637149fad6a8e143188a83785c214f292dd5dfa06d00f633aa6f63f3380ac4928478a5e37022b2beb55258d825879ee02d8d189e44b9bcbdde6b7a9b30fceb211b3a9f19be2126293c4c3da85eb29462ac01260e6df0ee31b8ea9d3b7ab38ba4a007137212147abdecd55a9f77e16458e1c7680eefc7e9babe48679accb7c424e316d40b457a04a1 0x5dfc3861df7491040903373dfd4105b80f216c437f3ab8b7d5e39de2bff22668135129bb3df122ceb90f6e93166e61197f574992347e3911d13a22b4b0e548a9bcdc0b4af61b2159e5d306dfea1b3d6b763b2957043eb40b8a2f98072ed11f6b05479c9c9d55450ffe21310c1698b4182d9d19b11508441388b2b47d77658c4e70ad2ee5a62bf832dee5b6092bca325e947ac3ff54f64a4ce85b22c866752fabd965f94527183a4501ce4bf78f77a22d068b4ac6a2e9fe31bc42c045c02af3d2c8e47bb6feab11e20c8fc601aa19f9497ea3953c6ff1c12c76922bc14a38d4e2fc245d9d6594984bf836122b18e13e742140b5bd6e8e219ceab033cff898bcd9d245ceffea9f7e56c1aecf884aea10b2219d8121 39 (by decide +kernel)))))
      (@joinOK 120 122 124
        (@joinOK 120 121 122
          (@joinOK 120 120 121
            (singleOK 120 (apply_cert 241 37 51 0x3a22509dc42910688cb5143f45e95536a14ccd9fef5fb6abca91be44300832a8e15ee4be858cac7c25b62867e519ccb728cee412e9cbba1cb0e2a46a633b4daf26b771e6290830ab00490608cd5e8d7144b794a751c0e9ab3000c6cdaf87cc6b6543e0bfce0a1d4d4157c959f7e57d05cf13df6f7d211a71ed47f9cd2ae854a37858a58607be8d93a5ea09febf7487f64a22096114812a4c094e1c405cf60 0x1c4e133f5a43b5860237352e1c424391de3e052aca02c2c8a8f9bf116b8f291e9a0ee3bec2a4e2dce540d6e86a15ef5608cf5d9b5f14f1ec89baf592cf4f69c087d598ebf7f14bd7098e1f12e28d19c421a408f5728548467d0ea8abfd3f0a2067f3a2dcde496a85990a164403bb01bf0e0313f6adcd9541afd08b6280829809994d67aec2afaca02fedbf942901528ea894d122a4cea86756de24bd186e 0x81f152b2d9cdf30fb3903467e6e91df397323bf8dacbec892426b9711752c79b46adf49471d616ef9d898fac04ae12a15997045f7413e220b931772921174002d6fc1403f579d37c694e41b8d351d3d99f637881c47b41e5fbe38b83f1a7b817c519e933277930b4258c679142458affbe3e8f5340528dbab84afe6cbd34ccb8ca960ece2d14de52392cd8821f7da8f2c362d7556d339f76656fcce4a5c 31 (by decide +kernel)))
            (singleOK 121 (apply_cert 243 19 47 0x1a640d1110fbeee4c14f19371b653155a5cdd6a0fdd953eea8411de6eeee11956d7e3affe8cd44e34bbb78d0656c6a1b0a3a1ffeafe352668b1e38d8cde515c41024f92ea35a3a8ae6fe7f5249bd34e56ec1f63077d8442ec70c93537148f2d7a1e96a1c515f6a188a85794b78ab518f5bca8e776f23d9d508482e25ffdbd2e679d6e 0x26fe50d959de4545ce431658d0051b29767958cfa08e704ba51a7f36442c7bef138c922e5594b4ae7da5b3835dbb06011c7f85163b56a8c7d10d19b4c7f26066b0faa3d8d0ff09c5c4c122ac3b8c4ee2e0624a97cfdc6ff56e5c57ed8a91e6cd07a1066e0482f493db0fa0b7331254577fd6bb33330d8499be712250d4b0b51f3528 0x9f1f3d6b24e85b490f9746933048b01a23a852e06a9c95f7869327efc79f86dec9aa1b3d0e852e48993024ba2fefe4a87daeeefb3d8de1c6afde6f207783b77e7d140199d23351d235035b77d9a4e791738f409b9fc685dee8ac60d67894c250cc3cdc8041eaee0560cf3549bc59230c511a2a70e1f45f14eee0aaaf05c3f60f0db 29 (by decide +kernel))))
          (singleOK 122 (apply_cert 245 277 62 0x11113d857327ce8b2beb4fc879c818e4012d6971de348494bb3c67bcd05d68a2b4e0dcc085788c8902339520d9c29024c391e79ac2b6046dae518346512e5b78cd3980aba665511c402e6888348496ef5da9086eeacf0a61fe014f457224a0ef8a4c85dfc149a4ad9451f9672109631c4e94c77a4dedb7bcd37ef07179a3ca8915e5057bb375cce446afcc8b6543811c6edcd8e5a5640e64ff125ca50c19e1aadbb134d96001d69280b680d3e814937bce4c7c15ff0cde1727b31c13e8d9db60b137aaabe50f178dedcdde53e86a3f253ae33522e35d49df44db7d71fc1c9a112149829ea5bc706792d0f50e52048ad8f4dbbf1b660f979d8a36a3 0x1c160c21ec961194624886a22b86e9797c2811c58ff354f306e8e421f60ed25a470055f4aaa7aa5ba5cf4164d2c7c560f86d069b99aafc5491ae2e1a313f68f6ac6e71ff1a77abddc34de9a486d90d149a827757197ee37975b07d680d26caf541d38115c1d44a571185efbde9b27f44c37645973b30dddae75f0bcd5cc4751731df0de12be2d72bf016528778f5c8cc9034972dc8ac8989c46dd32814913fd7e9f53e9e0b65eaa737368551c0c8c4355e74429d41552f9bb0cfa98bc709e303a9b7a9b600d17861c2c6ea568b0a05b1dd5c999bb48310c7ad6b8299d1ea9aa5c22ade0fecb11d212b6b099cb286d02d4d3837205f6e09e1af29 0xc1333b889cf210647ff4c4bdd8a24555d374e7b57cc058db8354d0db9eaafb37adb3e48d1f30c736762ccb57cb70ecca5ca668643bc4b2eb7037f3ffe39ca4f097c861794de386ef48df8437dcba3109e94b0907a239931009f6fa2ed0eeccfc309a1d11cbb05d0cbe2691f573a2adc096502336b19cbf22d7b71408cbcccb718af25955c13fddd2bbebe21c161209d727f943b8ee54dad61c645bfba7f916caaef53b30283e6a77088ff69d9ba67f23c5ce5694577941cdcbf62776dea0dd65d8202e053856cf6f324a604da2767ea03eca939a7c123658d515e51e01deaba5aac8ba34c7a0a1833e3b0ec6bcf8cb9929166d657ed85431507 37 (by decide +kernel))))
        (@joinOK 123 123 124
          (singleOK 123 (apply_cert 247 263 62 0x33a1eae7f24cf54812d9f7d0bf200d43568168445ae359ef933552a24e96ad4a3ab73ae108e8bcdc383f416c46ad0db260736ee04b8c072b94d9c6c2a2d9f25526abec97405faf9109543eee45d34fa0d74dd4456cd7bc8e98d3a560ffa748cb9a917aefca00290c9709518f72791d6ff86be616e6f1c3fe3809185b15942bcd0dfc1732828fce9ee3e46a2bf4aee74f3eddf4e6c24f1f0a63fa3628e520d25e588e9e794843985feb46fc0fa25efe26e37e395c2e18286a96a03d6ce0d8f3ca3651efeac6aee03a00ff43bfdef75ccecfbd7d55e0bb7fefdaecd87a0a31cf905596595a8f616ce08eb0f93394dec2773e2a83df8ea37a5d8896f 0x5ef2ef29a573283aaaddcc5b86984971b8a2163b95d24c3e3fe4d453cd96a0593da142c7e5ed21f59ddb95e9c9122a89623761386247383b7c0d06a1d63155d1ac5cb41b0887d1d6ec6dad96ee6ea888a2b188e61b8b6e912e608b5f5ee4346f7329dfe9401947b755cc790f6ab0f6c959c4e65769e16bd309084c2fb1d0651527eba68fb53bcda2796e47c7563f057e49d0ca65f366adf9074ff2aa18d53199ba90a82c8f12b6e629abb6553b014f2b03cee246d88eb70b2619910688ef45c0f9d890cb572fb4bf761fe234ab826e700320317aded3650a9e51f39e528f6a6a66236c83698c62007543f8286dbb9a34591353eedb02f32a3e4 0x285e8ee26266ee09f506043972bf014ea38390e0b506122b93b88cfbbf08fd1a37b1749d87c1a4dc9af3635425d49274d8cb5fbb7c7d1d7655375742761ef17c8e70082af2a4536c22eb4b44552add204676601103c3ca6fe6ade77b9be13c897fc340ce1e0e0cd11eaac15d034e767be754c0e392d2e7f7dc3f524118b51760feaf917f4c500e96293e3bfc2b6fa7b59848ffd4e2e0fa93d7e0dcd13cb0c22a75c41024e4ca8d88b351032151248d66c85be30afa50d9d0fb74ef24a243a04c3762f88903ee176cc4078d4ca82a313deccc77aa550299c9b509c6dd7615a608a2d8ee348ec84591f3e84eb0d65dce146c8be8362d60c85011d 36 (by decide +kernel)))
          (singleOK 124 (apply_cert 249 1787 73 0xc6999cb62e46156bc16c154d41d45ddb5ff9e61f7d4fc9b65ca978358b829efd0d15fcb191eb4f92f461f13543efb28a6f176519cf63e9053e867757e65852130e12147b89c23434c83f410b2ff46e84ded4decfd8c1c526486f84b8fd3e42efcebb3f6af4dc06c5f099545c7906fbbbbdf59758c45906cb1ec9ca3078f4532fa056a1700cd6cf78df99a1b4538ccbf7ef2ae9d2ebc3932597506657983669b48ce52385d00b9e19d722345a1a849571893666274bead525ae6c0e9010b92530757e44aafdfaca79538ae372418c8f141390fabf15cf337a6e38b0a510d9802a375ee81e4ecbe125703478279214af885e145b5609ba2574cd467b2b960ee32a6aaae1bf2a25d3049bc4a58dbad6f5072e89af0f8030f5ab1a06fe26424f05a4e9976470231c4a2f31d55e946fc6bcb0fec57bf68ab7d47a5bf032de1082d7e379eed0e1aff776b43d098e8b8c1dd74a676652 0x2471073cff0abfa32d9659e40018c7a5dd4dc4e3b0902aa326b335d5017a1a9961cfd364828bbbbd7449bfb50dda29d572b7b82aea76f04e798fdb135d136d45716d7afd83b28df82169759c2a91788bba59667e65238344edccc6898e5b56cd128919fbde8bd2c0db091e6faf1a9626cff53d8fdf8a1407b9df38f6f3bda2f7f24ca609ff7af1b049ac54a173f55350befc9d6dd2d21a59b1cafc2763f65f97e60db5eff5719e67f282d4a8bf75accbf9e06b04ece472102d2237e203aa7051d8f60ee9bda36644ece5aa079b3569a399bee152b6c93f5a1ae1d2d853a7030f6777d0bd37693adbae1e0b4772d4b3ea2eae9c1d2662b4bc40b4f4c7f0d00c6e28fd9683f521e4a5031493ca8344eafdebc893488de3c33e85f13899f7bbc5256392ea441eaf6112784b45bbdf30214d38a32fda051377c1e4f8bcac00f24f7be3dba32a4c9d426708277cfb23a00693e505 0x1a16476a6d417b693053ec9900c1d280ba56215f89efd8a69b14ba59c02911ad7e74c5fa58b049e8d0c7e30d9e3b9b6f0f540f7d8e2e9c09f710f731cc6f93ff98aa97bf6ecd952ede23f250e0eb0ab7f21c7d364d9d57d931044283ed3a9ddaf7787793b7bdff9b98e16544d9fc97798fefeacb0a9e8043d6f198c74662a25a1357d11690e21e328be904620e2d6adc60f1785a9e43afee5d3230766e4762c4fdfb90d192a002da2e93b2b3288acd4dbe44e288267535cfbabd2189dafaf61d9e7cdba7bbe1a39e650acfb9782fe46135acf0d9df731f20c3cd94d9847148bb70cfea7d0eb904d9e058efdbd51e386b4917ce4a2001b341d5e51894b40155a0d43ee6e2efa76f7ba5e75f7fdb42193130678369566a7e3a10556b9684a2a6deb1c90561d94b49af0730a21cf9c8b8177079579797ff02cdc7545d18ef67b8eb66b4dbfd7a8c04027a4e73cb11e755e34d33 42 (by decide +kernel))))))
    (@joinOK 125 129 133
      (@joinOK 125 127 129
        (@joinOK 125 126 127
          (@joinOK 125 125 126
            (singleOK 125 (apply_cert 251 1933 74 0x3bf4768eefb37d3652c1230257d2f729d0b11cf125e5cbddd0e1184773f3a5d222955776289556182582884e1e85db8615c92788f5cf0dd2d24f2670d76affd6c1ee559de90c2fe15ec923c5f4a1e2c269c18e77540d508c1a4e4f697423629479b20840be475a1c15488b2855b40051eae33dd59e7ed35a6364e766d5c8ca5d1fbdbfdce14e7a5735bb8e34e438d3d7c47be4a791507453e177164ef7875045ef3f98d2e4c018a2f1e82549aa13c27ad67b7d9176f98b6cf0545846d98da85854f023426f3bd23d682b63f9aaafd87715c43494b83873bc9eb283037596dd9c8c5a79280950d27cd948ab6874547050e9b756490b08e46814b2419d91089f39fd047116382f5644c2ea87cacc8e69888f6049515407043ffbbc358c658b3e631c830d9d104da121341771eaf22a328b958cccee6651c29439a727290c5b1a578aa67e5226530c6cfc2f001d13d49dd03734dfb4f7f83bcf154 0xa046da89ac465a148a495cee330bb806d5b21c07230c922db1ec57876bbc0f3d247144716a62d5c0ab60c54119b9c22409ca15b971fbec5c7df6e1eaa3f2f778d151f37372b2974475631d2e889095f1b6af53bd3887ec78ea1a856ab9fcc62c8f76ce2a179c636ca46c1b28cd8b3bd6cd2e0f85415541efb955466efd220ca27deb7217e343293f4a1b4066bf11cbdb5da5f888b2945d7476e7895de32f8579e3ab8757532904d29410ee4287ee3e8060b96a874bc7788f80f5d9397a1cfbf2294436f8f1aabef2c5531e5682d1ca70cbfc9562cea3b5212ef880f0f25bf27abc432e1c14f40f9a96ae1568dd23fde41470a2f9fcca31adc18d40d52ca018313ddee558264df65e23c1b843871a1b59a31dd24d5796cdc582981b71f78797bb1da3daf9e265c48825559fa13b492c5cf7e55c765a03cc87b961395293acc322aa25c49b8470648ee83b444515e893cf969aee4a0182b9a2 0x541aa5a7fadcb7469b07590ab13a00ca9a91129542a081b021998153fc7061795c6163da75ccedd824f657cbf827789cee74401e52666e50a5ee56dbf5b011d04cdf094be70dff3c0dafce146707eb48cd727e85c2321ec1a0a1e314a6cd946a5145be204c2c1628fe4259b4038514e23f6be135423bf0f0c28983edbbfd7fa7ed063e093b41ed8031e9e1e9fd31d013595a3f3670870581c3a4cab633efcdff2fd6b3a252978abae99629bed6d6fff3fa0c2bc1c147db14fd950abb346005486a244afb72a46717fc89742041290b1060d487fdf3b5779dc78188ddadc9228cf71c0bae886e54ff56303eb40e7d2abaa2a3433def92dc51a53f1789f04dae07bac137981523a913d111277d24c185a12714656953d587f979fc70028a2928d51abfbe6c13168f943961c19452e430a2316a98810ddbf9305369fa446c3a02177d3bff48cc093e43035c3bd4eccfc4d2c422037ff9941c93 42 (by decide +kernel)))
            (singleOK 126 (apply_cert 253 1693 73 0x7d2cbbd223cec6183aba7f7b3860b8061fbdc711793ff97219f0b710ab404d0e7dbe21205dd1c29772f6136ba7d289df8e48570722134dc0c3b9e156df85b83c8fbc3f5ce9389168900f0db6a7b4b689029577bfdf47f8dc84d955b28c889631de8c34abcd6b7be21a9b99076fd76c0c8250e48321750a949673e1be2f458ff8913af644129946f6eb1216bf948a5401240216a9def7fd4d70b376e00e82990f5e07fa929e7ffbf6e6bd7cea499571c6365ec2bfd4d9f0716bbcd1f061a0b820b9d3107a8c63c78931ec71adc6066fb29a8d32cd40f1585df00dbc79da4e45722f2268c164428c945155cfb0d4513e4e65103332741c5438b7625319900f04ba00988837960cd4e723aa975da30b96bab01d9cda496b63b8e484dea7165566eea0008b7130a84373c7218da0063a7f25a574ad4f7b60fe55094ef25691f09e4642761f50c6e44156403bf727dba87dddf616e3d6b931 0x189f2155ea5439b627d307f2804273d75388205288b4f75bb2530ad8d7ddf1f001e02259ed47997783bc85ef087a8a27a15b7ab89fcf65f20edcee36454b3ae8ea67502a537d4a76d3ed0d990075631099d6668d68bbd0e1d106a8c44ad0b3260effd08d76c324d0ea2a1f813eec6f64a0a7119893a03e5079e392a67b3622e4d34ba50e9871b483754f128ad6972f41ec5d2d86f3c075be517a6321271f5715b0f8676a5d13315ab85312b1b3e2a60082ae10992a2c966be96c9e022676fc3ae0fcab0daf470608bb3985aa636df6a74824fd1df63f8608b11fd919771501416c12e227944747b0715cf505162c9a694c17d1b489b22deb752e797747d4f1ec9b67260c4e8d9c899addd359aa6802b4a27f3ca66abf3d856ae1f03711e633cc2c34b9b5811ab4320a3760c50fe78b9dff472e8dc8ce5da087fc5fdf09933ca038e33537ae1f6648c4096a51de0ef3d0992a9369ab 0x4272405f84e3c2bbf79e7884afc33a0478f7af68dfaa4d5ef3a5c80024fd5d1eb25d64ae977a172efb6734906d9861ab964ebc645d92868c9189214c8054c0a64cbba9656b93b4fc0f23d7025153c9671c16ef3ff16452903cf7c0e93b62e607bebdf0e6331f5bf43f70f5c118bd7b1d753d4a6a9f960dfc404eec043099bee91c3267721275eeff303573bccc370b19ba2de637b91619e04251bbc787209aa3d9c82ddb09025b2a23e53b2ba0839055e34eacd54a1514e25d20e2b5cee0f7bd62535d49e77733ca2489de24357afd06e6d8bdb56f37e14f7455a9fcc7f036cb6eec7315c04d666ef58e4a6fd4a50a5b04283523d883305ce565963de72b674ab1bd576014d7efa4692426ce353acd26ad010df47cb1966587eadd96f4d7a7531fd1f86585862c75d5ce73fe5d28ad00e13e5efc28f495b47b9e2847ed2e477416cba1bf474acb6c3f1fa2321e14d79c2175cb08d 42 (by decide +kernel))))
          (singleOK 127 (apply_cert 255 4289 78 0x219dbccdb29777248e7f2efaf4e95b73274fece3504d3a1923cea41b84d20326c287a758f01a17e5a055a90691ca9131e9fb7ad6c4667d9edf9c4588a4b8e2f4ccc8af58ae1f32ae4f7660a3fdc039762d3e7af118f48e86c332229c0dae7992bd84f8b65842c6f484c1025621f073b4afddb05ffe8a5778a9690f72029ba73a0b5000de3cd364831cd96ff55540b53b751e792f25fc603ea19083f7ff415149ea28682dbc9a14a530c7c62672050622ae9922f7423b53743eb3757d4cc9de315e40dcef84f912ca5fa4d26da3216662f51dd54809404a39c4b1b7f0818d9a3c33a3e2141a260c1631be54bac1e32a237fdf0012b6fd1ce1930bd446fa619cef089e8be76ed44f0dcfe62b872a2a141df0d0891a521e00824fd134485ebedf0fb34542c7068402fb828cc5c7e3e055f6973b1cf8daffa35085735d1c8fad962f1940e95fbbbc54dd5a9d5e7ce6e38eea446d764d3d3d90bd1195ac7de893009a561550ae529a3332765d983fc4f5c3b75d5a3da2c78669fe72aa891c0cc6a0f57316854f 0x23f1d1cff512350591c6e6267fc24f1019216ff1762f6ccc7d7c66e1cf8778587a36850c488ba7eb16a8dad2130c8e3fca5d5a1a5ad91604615c39cf0c813d3bf7b6a9ae355c419b3fdcfe69cbc565dc158a392fee29cff82bc680e5e0deb69616c5d5b6f52bc87d2e343686b569ed0af1f47c550f692db340aa249e78109f1fc9be204def7b107143a92417c86e0c569676a4f55aa508f98759f5edc8f050851d29274d502395c3fc8f83bf1fb15867f40556f5bc4431243b59857e6dc52708759eed863ae81613e17e7e1b8fe38c0aa0834e64c2f453b1eff63f3f9ca4ba292b81bb620904b5f81744ded114fc633ca564a183372ccdedf8358446b02bda4cd8b714738517fad6beb08d58e80e71e2203e131ca65b58974ac510eccd218e3ab0526ad9af57915c2bd3de0eb0291a49d70822c4fabd224c437ea77cbcf4e8e9fbeb4a8a6993f33f7a47c33dfa8dda9408991137daa18a465b02fadc49ceef262d7caa25eb918cf069ab235a2919bf7fd452594176c358590c962d97158ae080bbcb8 0x6678146aee8fd8a776ea55154936d2565c511741f1af7c18a9ffa73150cca99544ab6f64d48da931664e2df57284b97e81ff355eec257674b4b5c1328e848b13963256532841166e31b6a3667bd8f53ffde7b84efccbd323b188078fe9b6579c86e665e6dcbb67849ba3fbff3fe453486db613570b216058c51d44a28ed34e67b0cf6c19c7c96dd87a7d8a94bf5d729e0c31ce25e152c9a8fe80938e1f706d1afdba3df5e8bbbf7dacde62ec9626347bab09b890fae39c266fcd547218aae14238cb6d566cf7cd04f8c245603ee8f01b1b322853f80a91ff19c25b4a19e8923da37dcc465a76b2a96a43888c32f4ca38fdebe177972322723d48f4dd29c52341b54ad19eb7b5ccb86f4043125d3b4d3489e323300b886618c107318113224a5209f854d5627d7da4e4c28afbff908761c08c18967bb257702ade4d5976b786a7b97b18da6224b590b609f1395231b558fba64491685bee63536e5a112625dcdee429ceaafec3b5cf4e184bebdbece0eb9dd2d47b275cf3f96a84d5b3392a449289d6 45 (by decide +kernel))))
        (@joinOK 128 128 129
          (singleOK 128 (apply_cert 257 3181 77 0x2e4ea7c21cc52bebaed206a5978973999b280b351a289515c28a871506a040c6fdf42fb623c1625edb1f7ab012cbf8ae7853c108986c3b059a08121a7769cf5933a8f7dfd5db60795786cf0d0bcc44bb5bd62524a1e18b2bc15e3d49cadf5817b95baf47ee409d4455a0f39408fb2ecc4877e7bd1f8e675f29ddb999bda7fae221b0766c8897d011c62df1b28218ce4e645d8c68a8442aa6601130b403ecdfaad730e80c432d3a8f3d6d35c0aafa13afa4fc19dd07ed81f0f5fa2c6d446840141b654ee4f8dddf3e577756aa27fafe87170d311d90a6dc9b023223b4477a0400e13771510dfc2cdaaa3f1244903517aa5532915824515d87ae2b2325547a059043b4a149d262d9c60124f5a398eb3e94d50ac756a07d760fdf554c236a86895fdbf00a916683745ee6fea3a5f3e7a453a0a4f256fd66055eb31b8fe52ba73c40e8a8dc555018dcbdd4669348c3ea8717d052755eeb183f85b0791d5cbe6dac1e37f435759974248205bc11752c8b66e0e55d2b67c2244c0ea6 0x45522e0e71cb003264c6b21fd7b5654bd5c7466bf86d11ed140fae995ff6b97e969add920292032e8a09071a73b760ba58c2fe3dee5e50bc8958486c33d1cb4593b7b55c2ea38f4050308656d95d0dc35f5085d7a28b1d81ce4d85b19d836752d0506164f1914a668a58109c121fbff71f44fc9795d35dcbe05ed21abd7b066a36e1213ff2b6a8c20e1a2f25f4309816ae3a11cd50299ca57a5621f31ca63e645bf69aa034815a51ef073eb502cf0f435a1c0a2099b9b2837249b0f8fc1ebff676eb46365d9050af136756a1001b3e27ddd4f37e175a69e4f5826625b7a790c0183d0f41f22672a3957fd3c830a75a4d85b4607b2e24c2e31547cb56415ce08adea56934bb03e249f27d33cdc3ae5db6a6409038301166d3d27bb4b2f6cf154c43d25a80182da0a3598e0de25d12bf9d2e347b4d548afe8511181b2e34d8baca7c6e93f74ca9aada9c534cd94b2c01097281bbad8846b6241da40a98fa6ded66bb0db52430dc241de4d6910ec90b0090de7a21c8be97a3a 0x1e3c657d2c6a310960ae652c55bf705f303b7d0023713ccca9d59a39a8d099466a51ed652d197c6431157bf9f99bddbe02ed0000ca5c0c3a6d8cabbe8056b94ac8beea768649cb742bc95c10d2889e6ca1fa6f7e35f35a23287419a2635971d2160e027e816dcd3cc4f5fd06437d371d55b2df064143bf1f835208dd3b16a687e8de22bd66e1831e14cc892d585343a61c376603d7f842e2e51780cff028d691e591efd2c602a71217e31fce1b3ca7204d4dc06a7a8902ceca8c5535ba0a40b67c8a3ad5f885dcd44bc7727c8942e5963776633650bdc73f8965e0b4568bddd765a1f88e9ff2053789e02876bd0bc50f5fba133aaf356a523039b82fea951b76ceec337c25f5fdd60de05d29a9e34b244fd5bdc8b651cdbfa2c1c3ab557d1423fa0917d1d4fdf15969e4f2a77abfa9f225d60db986829b6a3b230c67a1c9570986d10a993e79752b38b47deea9c489f0769138ed58b42d5ec41ecfc54266a2686a31a5ef63d0a74600775507703e8c55b70fe96cb469bd5 44 (by decide +kernel)))
          (singleOK 129 (apply_cert 259 457 65 0x49d84190eefed70dcf0148c045a5de6051bdde5f44268a8ce0994d15d6343d52dcf8b0c34973bbcdcb7d7c4e992d174f1e900561de0baba90bd60d0ccc398c2f0cbbee9427ecfce6e1a105e52fb371668b15f0257c1ccd37734dd64e7243791d3096e7aa77b6aa6d4172db8bd4dd743ad5c7c39fd8df29f0f083a66fe91a9311e7f3c57ce03010f682336ef46fbe4ea35bf5eb8f1a200076d72c63b17672ee7ee0b5a447e2382e0e0e266af5f678067153059385c775472a64550550e4f2353fde351d56e330fafe6fee2146586ebefbed28c9cb231f74ce99311da535ec0830973d5f9e13bbc8874179357babdea7ddb9a80b77f143178e6d571145cef5a87882ff2234690eeaea7692a78af5b5d8b65fc04a1fda0e297ec76ccf376bf089c9d 0x2f31e4205262362ec21fd563e4ad6bb6b22e3f7f0a9e47d997c48a36af4c3c5628ecea730872586bdc1478f6dbec7efe100eb555b25c36526407051fd2cbf8dad356a2ee34af99ecd5049640f6c6cd64660f23f5d7361522ae3800d94f14fc09a854a6a53766b933a28bbf47068058081fc83956507e1ea7d599c4c93522447ee10e319a1ca4f61d994695778e1c7e53e565d7a684cf09d56a75520152c76d5c52bdb2d990a3a2d215c4ecc269a76d1e83b2808985bbfa6c010beb2b13aff7e38c5dee1bd02dbaf9c7aa0de22a3e896b68e385186b051163f034e30cd5fde4f1bc9198a5fa108b03647458896cbefff6da15e2cb069fdb4c085d5515baf57b1ec583edc7a530a53ce848a7a41f16aa94d112cc23199c18824b7bada24abb5fe 0x15a336641e1eb1ea45260ca498ecae4e800af619c53630bcfa0906a8076322fc56998e8bf3c01950d20039df01e529c0ca031d7462b60eb21df1e4f5de0adbe629236bb6e63cb43fe61dc06b98e6bee78eb2833c686703a27560d5968078da187b608cd2792f331099fc223167bd1152996691b84b5f7a6fc86f7641cd6f85bea07755e25cc44b7f2a295a597b9c2723c8fcf9462856478ded334482d7f7e3ae487c6b3e582829c47d91d130761eb1ca86d1484d907990213a038c8d920ca731aab0d408a87413ebb244624f1771a1b14e1cca24aa923495d4f0c9039a25fd664ad444461061bd31eb05dd146c3e60884adc1ec076daeae091002d5b54e202b49573922e199ce3a841180d4264019abd0863873394246c90d1e7676b9dcf98f 38 (by decide +kernel)))))
      (@joinOK 130 131 133
        (@joinOK 130 130 131
          (singleOK 130 (apply_cert 261 1823 74 0x1cab5458424f768339553d1c5066297fc6ece32b53794e80b60729e2c58f75faff1e82d97da0dd8ef4000a16ccbb5b6011289badfa8778cef81ed5580adc7255d4693b8143f2f587cd99a61b109124b80003bb190f70bf548ab68d6bc80ecb59fe29c8b23ea6e1ecb45d085da3bedd7f78bbba50f474288b77b91c46853abf7aefe269a312eb150ae5511965adec58a84b6a1a8e14631987f39879c722215ba6c77aeae9c8ffc29482a63a0838efdeeb99332a8704db80024f4fc19db0042eee958d5c7fcc1a6d4f728ea5bc242b8a3813c3c767e792326a431e0a51af71813ef844f21c0e84bb3f67f0e78cbd7f8348549f477bb63b00837d8424140a97da0fc08f77dd8a752d562716ee5e1766d4527c8f256acba08b17992952de67fa36f58e59f475f6fee29354c513bedb7d8c45f10af996fb1df0b54ceb37175d66b854396bc6148d782f8fbdeb6d5d8855d4223542f10cd8e9571e15974949ef56d18bab0ceb176 0x52fd7264155cad99b6ecfde1b3d2701d3412b7071041ec26fc3ea4df645126e660a2d60949595fef387e2fe60498465ee601e6d8643a943d175018a7b991f610169f3115ea03e8de44d36bd58f25c3a11a0bdc825ed51eefbe678f642eb689cea9b9ebbade0b15db3af09ad6b3f4052d76d7a67267736d2f6096a3bb1d715d0fb1aa73ccebfc9d079fefbb4d761a7ea20f0e2f1d771e8f28439d6cf602dfc13d67763b232a6f22455d859e43165b64e216c4ca56d0f0ddada88d6e0f22e15772396c6f3dc5b554dbba71d51b02ff7b5a20bcffe9801f066a3a71fa35d70557b6b4908b4e800ab13182cc943e6f6f5bb6c38da746ef027ae1dfcb3588ce3c6bf401338f5462c0e8b4a8527f4d6d9fe4a585aa713537bfd885e77f10ea27c9623424e82ccfa18f72af6b023c7e7598c08b949bbd5b79c04a31bb4680dd0999f4589b0aba2c0c2f7dd5534988277b3940af50ee1094a9053033d553793dd69a34dc9bc312 0x3ee64393ed8559fbe062df337ec239f2d30b43d9a12cafb4a962a6857dd161c40379b259670f991b1cd35fa038fffee7950efa92db4c7e8692f852afd5829aabf6c3c63ac23c9b7a73fdcba8965de314600a37f78b204f33017265e5d6573673ed8e004c65df4e6ace1bf98abf797f21f0673ab7e13f11ab6652b74ed9d48a0ce5a88c86d0f3bd8b400e80d8e214f2f3ea60b2bf08d0530b60d03f73e3bcb237a7bb88dd25819a59f23bc573c51b576419a5e15b289e12a283687240b7a92935f5014c944c8e319ca0a6152ede424f044728d8e849b31acf95923df51f55cf32f9ab4203f30f7ad1ff24041e4ba4b86c1ef26b1c3636b5ca612e9be230a5b75116f6c1b175e7897ff7f0d9ddbb6b1b83b99448b617652d06914833cc78b133365a23bec9bf8dacbaa4b50b4e82eed13bf3c03ba65356b9cb81517aa05b93b2572d1a202f468ee4da2bb648c7fadeaf687d1d7caff26908c277b93f8c9f780d42c05d4 42 (by decide +kernel)))
          (singleOK 131 (apply_cert 263 367 64 0x3408f146d5f8716112072ea48f004761b33337dcc32a75eb2d28c1ef51728ab152a2f137ce2f2699544ba969610b880e31be5bc96f9a20c9da8cd25fbb535f086a363173952fc282898a66c82078c8f51c1b56059426cc997b23819b291bb09222021910154833419fd2a7cc9375eccca07da554004d86f0a5fbad60c58c5fa0bdab6398be6a53c90f7d8f591383eaa93b4ba7f23179fd0218b4acdabf074e9b98447dcfc94955d3d492840493c127d332b66cbf64e29abe33683abba60bed27e8e39abe7b23cba44211d233b8676c9e7d1e57e6caf36c827a5e4a5768c0e07fdc2e42bf08cbde21b21c86a79acf2e36cfa3715ce91ba8ec4a92f4a05db5223ac7f6c5393497f7a4ebf3e2677f3ac9f49ba49f740664758e01293 0x345a54254e08c06443ad6170b48dd4f60a209dba797698e8336b9db34fabfa8e64992ff6bfc05e9d887faa571f4417555ec58af856548f903a732c2976c722cdd3aa46d65b4668e742093bd8a2e3fbc85a68631de3c47d9c23da83b5db5ce1f022bd1bbfc6190f3408bbfc9751996facc993b582bd4c76d7b982957e413d8703d99fa8ebb4ab58b87194bb4a8ee8ac2a4c8b39243037b857f5779b7c31147f35b5cf579e1711ce5c6f4b0c40cc4ba90fd4f9b6f49a376b3906f9bc8d77bffb93c7827fc2d927e41c8bbe8030c4f2aeba48677f72fc68b0486828e39ae6324b8bb5ed6afac6fa42316bb53a69c6416b9404ea997a615258bd2ae9a3c515e7f8ce4dffe65304ab1cfa6ad15d1ff7c6045d1caf864f66107d2ea10 0x1d8c6c31a5387d8d40fdafd568fa40738a93bf8fcc40cfe651f845b7dfd88ab97c06a64be830efb8a2323b26efd99a04083807d2fd15b5662cc62334b8779a1629763f2bb1cb248e4bcde70ca1cb4e4b31a12fa1552388a6e398d288ad98e5d2320a51d6df7646b9c4d5093480bc65aaba13d1ac6e9f0468735f76156bf640d6ce5a03a4d006eb853211e81c51e60c3a722ecd161052ac6a7c556c3535e4e5430a2aeab1668a8948f47e4b8a9fe994d21cf6fc79cc42cefa9793d366605d365fa45fe49d9077862a8d7aae28a63f85b60161cc8b70bc13756db0f18c4abe923774b68e49ca4c2fbe5ef40e593c031622246c06cb3c146918903d50573d517a4f7c0206068dd79e332ade2d03bbf3e6734224115644b543d841d 38 (by decide +kernel))))
        (@joinOK 132 132 133
          (singleOK 132 (apply_cert 265 1951 74 0x4f48858ae087be034bfabd86e71e1f7592d44791f4655df11e7465aea121470be62734c18481d5d6bb68470b847c32a73757311d6c4980f1b777ebf2f7165637a1bbb0c13e1c2c3448c44a9e292538145c2b5c1a889300889521df1e342c67975fa3a4464db48c0530f712566075948aea55cab56468d6825e51792f59c4186485f2905a6eefb4f595ee46bb27cfbe9fec1b81d8b2b77f3b09b2b6d1c4da34608878d91a869863562a10bf19585a2619f046d21825f8bb43d4f2f50a0b16f9b6f4ebc59ba94f1a0c6d964a8339932fe5af401e43f5face23f8284c4f3206ecf318197886f414aee84ffd50d2b2f3ddbd4b4f7778ff94bdfe92dac4176561bc1120b93c20d6798dba948e39a7474e877253f0084b60874b7ae862eb3e168f3e6494f9369d05a3c06b324f4144c78cc434567358ac93ff375814dc9ee02c0e145d6438216de2ee3dd225ae8a3755d4b0f0185d323510d0a6d20f573683fc9266cdac3656a623601f82126de0be7f 0xd3f19d453528e7ca35b7df2063b530de0efe27d40ae3a825d41e87b67fb185a64ccbceefc4df039bb15e01bc1d73496a58a97b6b0fec92f4cc496e04582e1eb88686f5e0a8f3fec8f6a5f08834105f149963fe8e7f0749dafa630a6b4d65791c4acf001d380067e0f87cd3c6fc6b5883ef837da62019ba378e24b7bbf2f8f1c49e5c4ebf05c5def0675215c26d15af807df4a8f467fbf1d33e791034a81d31258594732f65eee73643543a68ff9ee8df4ecfc49ab6a56708543b172c0a74cb71b44d0fb7a85443c42bd36a9d66f1a9f841c4fb9617a72d8726746d3d0d04f53c0e68e7a38eb013dbb5b3772bdd7fcff620d7b575ae487d509b9d9eb654a45174e28c1e95862d5aab0522208dd271af99711d4167e2284526ee98b692b147bcf9ce7a46b8222ff6d860c7be38a61271b4dd7b3abb2761802d4fe40d41128d17518830114aca0d61ba1cbd314d0962b3a8a00ac2a19506024670439fb48249cba4437116eac5ff8ab52977d87 0x8e73bb6433ceeb5f3a7a71822b6602df8d7c437887dedb6da7fba2e3188f92a862bb6e88e687e3c4f522cf84f958121a239be0f77e50d109f533edbc289117672b7136028b9e11d7af01edf08e9f7bd3ce97f9f5e467d18698eff8a0e43f8b1d16d8cac5ca2403bce755201fd45711bb78d02171eed84dc274660e6fd7db77be7b25d8e05684cc8c2e34fd1d5539a249e43c33b7de1d91f527d6c805a8fbd7298c4ab633fe04f8906a14d3cf4078ae4007d0f70f7f66327b385651b38f1efd1a29f36cbc0b59d77b1d0c8b42163f70d0a0a5ae3ff8813745b81ec65e0c1e3b4c3595015c598247412090d2dcdef9ac8881301c7d0de9945c6ea9535a59d808b8dfddd9a93dbc501bdb083a614ec34244c8cbdf890a63fde6974c9d7cc9785fa09f8bafc848573a7b0d726b80a49a66f6e6c40b6a7b6899f3237a117c63e4a2258c94a59a5af943de32584d62b2edce7f352ed19ecac5e251182cb40378a38a9b3ebb52e5e0fd22fc20c5e6a 42 (by decide +kernel)))
          (singleOK 133 (apply_cert 267 229 62 0x1ac10700e78b68c23205c3c4e9ecc814d9b347b1531c88ebeedf9bb43d4ae0f846b11581e8beb8f62461fa9a7ddbe8a705452e58f1196c70f34ec7623b720967aefeee7e049f754f227083fa15c57466bb52415f280687efe69005edc848a41a2a5a0881c1106ffaff18eea1b13dfa4fa4682dd71710956de7aa798d0a5f43424dfdc9fb7ca75c70997e5dfbc33d26f9433f49285919b26579d80e4ba1a1bcf2f85da378cdb491b4ea6b68b29bbc31b9faa7bf4ad5cfda9108510e9c932b4d13a86ac7692b9b5c9836dd3ad4754830131bbcf50347f5b2b58260e3720a38ccca202effa7bf4d2a40b12420bf1bd0254162b1c3fbaa62497175beb4c02417a88fcb7d8f326a247ee4 0x284530a6251433d10d0596175688a84166e07abed9cac2dbe1f4329da5a8a9f9b8d240958d954cff7d792f1c761bdf0323647aba6df9cffe85167f46f26d34cbf7f625d48b8401aafa55bcac6b2eb1e272ba98c96f799f117a221b5bb4b7b1064053b20a673a216d1a0b81cee1ecc34488e2d50e0cbcfce3992d21a782712ec4c66e520f583a05355221700db79eb6b8c9297dce5aa9b92007837279a9c0120ef83eb5904be5260360b158a5078f023199f686c7811ae9844e1afe987c580cd3a3f6822e4d60eaff29f551b73b0299781485940f7e8c549558ab5aa87713f357f1076ddcbe62850ee95c520b3569e1aafde165813ad5a4662cb4c283d97bafbdd28c74dc9ed94f 0x9d541c7646e9085c6f1d4bc7e6d6326f13132bf0f512e19c9f50c1a4314e8b17b8c9ba47d4ed467a2944cbfbfca76022fc72b274ed9e88099654457a9f869a47d0c74bf6bb331706bfbd1815634379a0259364b4b8ec8a9148430d49a1d38feb03d0891c30c90cf3c682ddb58cc79130008348a20e610a25eadc1f201b2a1ba33bc72519b97979977f65820b3de5d4b66bb8ff524fbdb04128a80a1f632da3589e21742e878bb1ecce49c25e405ccc564834d7403a2c16a8ed6ac6ba2b41e6aa093749cb5b549b04711fbf11e67dc5bf1bb6e90967075cdc3f934fba3b3aa8151aebeb49152fd6612611c033a94bddc11208a154af51f68bca9fe325930e9c82e0f0c0a29abb9 36 (by decide +kernel)))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem blk134to151 : SpanOK 134 151 :=
  (@joinOK 134 142 151
    (@joinOK 134 138 142
      (@joinOK 134 136 138
        (@joinOK 134 135 136
          (@joinOK 134 134 135
            (singleOK 134 (apply_cert 269 4967 79 0xa6ab2a4aa648f3de7f3d49f204736684266920e4366e6de58d22740ffc9d5498e823d57fa6eaf3c5e0ca61718de91b35d03846acb87d9fa3fd40a581f47b3e5c420f389dcb7cd1c2b755c81fe3ea00583f7b3c445390bd336de55e48d37c26535adae96fe820e289b76223213758047fe3091bbfa10cbc3df68f05687dbd5c5e935097c796e8598a2e58fd0f183ac96ae482d2c917f212aae1b386ac9209084780609b4fa1681808f82dbbeda499f660a01b6d0edc077dbe5d9c9a9037149c2605c058fb9cc2353ae22ca515e5dd4aa8ca96ebd3423c73e1d7659f3fb51b6ce66d16541862e4034765f70e6086f99b585d2b5d6ae8bde9c79a0c49a976de3c9906d62f8885cfb343f33305b9efd39bae638ac90138b44e2bb98781a51f39473d1593844a61cb8c471ed02d6fb4373fdf7929045aa10b60726597ea925bfb02ec50bbf36b89cb813eb66d6070c868a2c2d2e4cd7f4f8e0bad4112c882244cfe1bd77110ecbeab3d63b95631b6d394913270c3c52c1ed4419676c7dc9cd4732eca42ee08808d96b3ae4d187637105741030d409e6960337b065ff9f88ba6c34212 0x986a1ec08695c7f5c14b16398b74db54dab8c94c46c8a1cab4061f8db0d7d81905c78bd805d8e551277ad77fb0c35373be2c01046e7d35b15d122e4e0d48148d1f15c202b522d17b3879e2da54eb1e92452a1be5460107c1fbed9f9b47afd6f0003c750b5dd8a1b526b2f0a3b220f4946603dd0eb9684ecb061c9835a690c5785ebfa979b3cf3bf6716e894f8f01ea3ac82f83696bdf0e8c4fe7036c7d8461b7c0ac13b866936730c0d217ba56df1db589b9e1f6b8fc7a36f25c411d633c92e0ed55d317365197f6695fe19855e138de6172076c9cfa0dc82bdfc0b5ebca765c4bd9ed889f3dd5e1c0e80aaec18bf0a604b45d09b0fe0f134aaf84abc1950a05458a381a6144fb7a2e3d021cb394dcccd046235922b0b304be01752e4bcaf6918edde783bfade415b2516946e811d26c87572fe9e9c1c84d6a33d2f854d1d690bded1f6b2188ebebaee94f2e13c6f6b19bd8854c4b2993de587bd642b48339d381aa5a2e04eddfe355c4755707c01f84fa2bdf2b0b182e10dcb7c27c0114921e2c287ccab74b8130a8eb1cd9aa33c2337c03428e8546820e9649934080317 0x6147e2f6d07568a99d9d5cfd5aa62abed2b53126b49d51739823e1faf7f0bb80e7447673bbd13688df4a804d53d2932bcd978e9ac2adf5fc7c3c8ca7216740473cee428df0fa3ec11b193a4ecf2ebae568ee7a57b2c0e64bb99454db3e3008dff9060ecc098efcccf94ac96731e6d2fa8df9b33ae91d52193b8acc9c2763e61f3c440a49c43a18f9690397d967993bffcf80029b96152dd6e398e8a2112cca72a15385d19a0f4b8fa1e873fd84ea0dd91bae838e15adc7fdbb25aac5228f36adeb10a9bb9135589585796d3a595e4bd1e9d1e013dfd5303b41683908350c4452f47265d3c2a2f525d8e1e95c4576e1929701bd7cb44cdef1b6938c296b9b3c39c3080c15fdc0d9d61fa27f1e04a1f9a5c5f6d583c94d87a254408b4a72c6745595e65cdf803e25f701b02576c99be8a89382dba66cd30cac70a37fe0611b2e07cdc41231d9605da8a41c6b009f55b8ff8afa377e5296c08d2bc7d1fc1fc2a448250ef6844393f7d8b35d2d321b912fc1a7557cab84ae5227e2f7c305346f9ef219d1dd20be43e7704f8d2d258940ae903fb19f75a9db6708ae42b46375675 45 (by decide +kernel)))
            (singleOK 135 (apply_cert 271 3037 77 0x48923c3758ea1dfa4f7012b6433741cf810070ff2d094adf18b91a7fff0be90b04c3fbdc8a8cba704bae02dca46563d0055154cad8e136896dcfc4404ac71d803a01b6c135957a24e63e730ac5b8b301d5f704107b43127ed1b857d5786454a6daa057cd6cd97100b488c600aeaacbeb8ce119ea4a7952a9a04db8aef9b38d20b2a22b411a82259d33b6cecfa356845008c56b74757b72d630a8bca8e847c319d5189d013ca5d995705b1ca6412e56d3c2d5ebb1a611287db8ad67f6b205c20fca01bbc79ca9427cfd7d1d47019fb521f3fcd2c30535c261d786e1baf4c969cbe9228d97f015e7a863e669389bd8a0d61789540a62431ced7eb8f051ca23f63b5c930e1c375774e87fdf2f5347c3e5979530928e0b73f0f990e2b3079bdb0adb9b52658a95854a74ae0d32231f9bf793eb75b515f2f27a9b9ee04a3d1596507531134c388dfb0dd0c5937f7b50604619d54bb423d73b1b47b67ce8cf5815409411008f9e1cf5a16c69210cf46c8e70fa7ea1b389268a4699a59fa6be957b97628ec5e5e1dc420a6120b117 0x7371ddd8836081106f544e7a07349d2f892f0fd9bf4fd263e7329a7d95567a5b8ac8adcd32f6a0e807a38fc0dc26f119658c16851e35c83b5a47666b5105fdf005a55ca2e8b867087b55ad5af7afb46e066d59fb8197912b4fcf81cd66743290db46f21acb99f4d0285718c7c562712e63a986ed06801790021a4f48b0ccd62068bfead5148bece5a807f967259561045aa01758615728baa1cb3ba102e650cc7dbc6e577a19c72924d3409fa4857c39b297217bbdc32ce7e11b5066252ed8a0e8da6e1b163abf433699754af0bc328f4b6db8b8167bfcc6f3ae07414f1c95b820ce034d69840eba15b5caf0968b8af8ce4ed0b8e6e25eb8ab21b96b4786361bb11c60c81e827faf7fdd47e927326342c72ffd612d0afc4c0d68641baca0aae658a5fdfb9be166bcce4c97dee2768e98554dc57ed37df9e79e1bed1f802f9208c739c270424a5d108037f621f923a0720e2e4995a395eb38d562e0f4a532e09a052c2e0a7b82eb1f7acfc04e0b28be3f4a336a288e5083eaf7e58b5020647eef14443a1482b0168a4ba 0x7ad8704711286297c785b9ba2f06c23fc83908fc3c6e2871930f1c4faf0ae0724e160d5a035c736a0a26ab1ec2e5573f26f8da532b81f3770ce03fe581353d9b2accb7b27281298ad38d1998a0b663c7cafc7c527ebbcecdf0c8937ca91d8157de8765ef1c13911264e9884d23a566f223a8d0b0241473ebbb67f1d02d40c5c696bc714514189dfd6ad6d09df2b9b407bdeab4ff34511b9c3e70733edcd27d7596e7e2cb612f1964b0ee67e6995efce4a6927a35514ee9b187f95a5d02c2bf97cc68b0ead0da479e287c6a971f08464b4f1cd5f02fc03bc48f7d9d849af515688007b75433ca202cc8899065e73fedfa702a9baac0e7ad3647f06dcbe17a12eadfb52a77779ea29839add243f3997fefec996df837dff0622008d92030a18ef47d702e6f8b688587e3732b62548d29104253cba2b08eb04b16432678325399edefc01627980691c8eca8c8590153334941bd48d3c4d39210dba6d4068a7837563f4bdcd0e32260d425c86f0d122eccdb2f529640a2d7082edcb474dd59e3c8e6593c6007b056db206e 44 (by decide +kernel))))
          (singleOK 136 (apply_cert 273 701 68 0xc8b615d6175105a23fbbf5d2099a05c1983e6fad932f199dbbc6abdda2a33c1c51e4cfae0412131597b5be2f36bc387e09196bf3bb9b8338975018791c67f0af569a6a927d9ab645da74b60408ec1f0dbc7701ced417cd1b29e01505e34a36a59426032ff2b0a8851db8d00cad7a2146a9be958fc664bbba4b3c25cd6ee5917ee9b71afbdfdbf9fac196df01ac1773ba0c6e2debc6bbfb2ad8ce82acc203112fc1aec9b693c253d90eacb226bf4768a4eff44694130b8e97c4654fbd1341d23540756f36cba09623d70ad54923683a1ce0913f5718444244a053c58cd345b8ae4d8ad96d48d9d364977ddd442fc8f307a51b1d08573794a3dc963b105d9367848982ebb8abdf2fcfd427943a764fdceca7569a19d66fd1b4df4b0daaab6543c7fa122fc666855f5e76677ecfe8b872a18b21009a9705db303495e3a7505daa22d7469b1497 0x82ac39c4c7073aaec39c5615ac59af6c3b74da31f32876db0491023652d0660f575907351a10dfabb0c436663e9386e2536977b0f6b00f0e8d0bfcbde296d3c53b0b790038c85e0b40ee0b6f9dda969df9f87595fd98050390acfda8cc66c32f23761fdd9c7a22ae62d9c868e75bba3f11ad2bcad527bb441528e5621099c33a6c0ff5a33850ef8201c1695a603cf5fedae2c666481949bb78bee790db684abce2c3060113f700bfe6d8ea42d6564a311542cc7b5887a9a50ad50f772e4ea377ddcf24f4be5cde949d49f87052e76794ba7c596cac90ef8a227c2063172a26426d7b6f1520428a127d3cc9a2453c8443fcddcaacba680b6dce9c6a6807b0b07f6e75a69b6d8a612b112ac205ffacd369b29a666f754c641801c4627600e395fe6e0c58d3778d52f2aaf3dc7dbbc8fa52f682d59039598286f7549e4bb924476ba71975ca 0x15310ef6a96ec67b31fa9ea058e15fc071318356c27944911df22fbd9ccd667a60fccba47130db085bf495c0b62fdd2f5b093c8eef13d2e7c822aa55ce6b264ddb9926dbaa76f4a7af0b1a676bfb24caa86a4a41bdba0d392068cdb6da2d1c4ac52082f733b483e85594297e63a5f7bcf37a2e6a13e7b7aba550635bbf1442d6d0b34e6f09000d7e69100b0d2fed0a1826679349fee3209f4a6a37af7175dd172aea8168f3afec7cf395aca774ab1fd1be4db2f7fcb31825d178a61a0007dd6ce0ce70c08657b169bab98d062b3a9a4175a4ab56a5277a45899b72a43ac651a0383c6b531de54d1d47cabe60e3a814ae422e62c3957ddd3f75cddc8a894a8f2b80c74f9e4fed6799afb6d8c1c500eb2c8307dc1371222fe9418da97a5cee4b36d02b25153e10f8890722346984df7a2740e91e40134a7119c45116d3a5ff98e8e4b25ecc 40 (by decide +kernel))))
        (@joinOK 137 137 138
          (singleOK 137 (apply_cert 275 2857 76 0x106f25a8969426e585e373c9fee1c6065909b7d2d404223d8f74c3278750f626ac367305cea260e9d1b5a4d564256cdb0241672846d7fe814bc7e745499f49b5885288aa8c17360f07393f41389787b1fc7e6108c8dcfcde24fe3a22f52d038d82526aa502ac5a7bc7ae3e5c8fce995a21e5a0ff11c46741d0ea4c6b6f2ce0a448ed1daaca1382db994de74409f10470b8b58d5402fc2797d5b7ecfebe1d560acdfb252d2b3bc7672abe428b5aad5cba96683230b83667e6d8a1714fb97ef835d3072f74e582a6271f11527278ed8c46e7ab30900b1ac1fde9db6b72cda45dc2f7a4808d8faaad79c121b619cb4fa5c259cd18491f6649412a2beb1659d9b33ce124afb58bff4aebb0e3044f6a5954a370348f5bc9b394b92fbf9b70cc4bec7a5c7e8fe1241317e2bc28cb906e10cfd0fcc70f5cf358859225bd43890d4211cbae17ace8216539b190b84b95c4c2cc7be623c92a5440446a1d8cd271d6fc18fdd5a205cb0fccebdd387875456908cf368469976d5a2f0ea8ab8afeb71e873af316525d4ef895a0ea65a7aedb1136 0x1c1fa694bdb92524de6f159dc96f49e06d1e80f709a185c502ed01196cd77a34824e95b73791f737e23b7053432e184dfc297f1dfa2b71bfa56a4d6ecc38e2cc2dca840395cf0f09ac9cbec3688916a4c6984f9db679207fc4f0df4b70ad25470b04c7a514d3cc3ed7cbf5c8ae8d07ec8de3ffd043ef841d00b2176134e462980aeb3d04d315c4cbcfa985c809d65ecb35fc3c66b0075dcbc2c6f423c922b252b194eb7bd0752791396c53ddbd92eb72da61410f573a6706abf9f74ba1d319bcc4ad1084ab1e7ed302f1caabdb6dd46198c74374040947875e2387cbe0cd99367740b5da0875b1f1bf4aacacdbd7d109f47e5a5974965e9b2b5d35a3cf391861c88f789893b27640b07626f2a6733819cd1f432c033564cdadf075cb570632d7c4ef45744a55b810e33da54cec87191882b949e3b2f2ffbce52d58a3d4234a10d7770320e94ff3eedb48bd4d752952b808c24d991ae55021cec8a92853b765e53acb2c136d33cb3c2c362b024f3cef5497af4567f2899b11bc7c7af17368ca68eed6b367728a1eff1f73a61c4 0x64254bc5eb93ef94354a28e3b6bd698a3ed136b56363beacfc119f7e1afce73aa389ab554f3d97ca3d293248e50b6216843dc5039bf7400bcac315601c1193ed8c961dd02b13ecbb4ab21018a9ef950f5003658b41579f97bb3466997c4a918f3161d07b7a4a13f8fd12f2540c9ad4dd7ea7ead3276cff74c0a6307ea65f0b495179237bf885cb9c11e11dc152fe4d5876f972b8b817a42ccab2f94108ee6b2098791548257e9392830b2e9005b2a0b9f4905e66cc9098d42a1e5ea977b602622ad198e95438ef44d85e99abd14cfaf9b84c9c8924f274077cb25265fcbb80d4df57c1680127da130563d78981cad3fc87ce2377af026ee6dacc055352705efef9df4832fac3b078004fad6540eda6d4a5f34bf372f1c97751772054c07c116dc2b259da731dae724a64f08b96ff77341c80fec62048b0d1b024a8931b346a813c7d5c473e47a777e302e429ef361d4156df69f38acdc8c5e714b7f2dbc130da560bd850c92cccb7d3316704a40ca2634d56f2b3c3e017e4caa8d0535840873e61dbc1a34c14a63049b6aa98 44 (by decide +kernel)))
          (singleOK 138 (apply_cert 277 8923 83 0x2a58ffd840a6f26c9513b776489176afb2512a3e48cb5477fe0c5f0dca0a7434b629944b177f0722dcba99975e20950423d09d14a26d9088f8271163c21dcd957b3e368fd07db9d24528d53a9fd9a73151e3e2cae45d656b8603fe915afdde25a93fb51d9b25d6c7d7af6e17ae62c82b5324a4741f3a8e555928ecc810f7ec6a3e527de1aa5e98fcf3bca5f815a6515af11e065f57dc907dd7bce0291360451e3daaff4add97049fa001da8cfa1b17d33d82c3e7356c40728185c7e58516ebfa86be530223d8b1e855093f3f12dcc71b6336c0b001c950e88299a9aa93d9242584a0ac04ab9099790cdea09b785273ec189269194bcae2a1e32ec2613f445d569965e8edccb79893cdc1df1b41e94f197c69a0f62f10e045fcad1e774895c2075435dceeddc413f846d570f462ecd617958418dc18c4a049cbc034346cbdd35856fa349f8237d0a979ea429c4ed986ca62dc358d42e0675031410c3945492af1c7cff87a8d09f95a51c3099ad9d36421007a5ade5e322fa6e4dcc449d086725b287c0eca59825e3cb479f652ae29dd06742ae88073c9165386c031f99ecb45d5d32217ff9adce66a6345df31e10a2460f95ac2f3ba190e7071c38e56d72170348b9544c2b24673ebf5ae 0x14a775dceb1e2314bb1a54867619fe7055b76282e44298cbb971d933633f81f77ea7c58bfbf99b852b33b68b0c4230c616b8ae758e5aba43eac4edc36d74abf7b6bad770fc6d2dcad7841dfa146fee768a62d1e38adfe37fdce3de224097d5cd250042f663c80bb1cb2d1d23c5173e62d0cb24ec9dbec2d777222a884503364637d7c5dff34e3d41720f20090e66f27d43f021de8c83fc92a5d9949603b23f1ccc07da1ca950d47cac7c72a589eca94db2355caaec015a2be32ee92294d0232e79bcc954c73a46891105ce4f7aebcd6c84fd8cfea2acbe783ebd4ed70d0341f4d6cf4f091fecc798abffa8169fa44eb5736078353bd1eb91e37c5b5be55349c59b9bf6444441bb5f0157b86b0135abfa638303e6229ec1b9e1f9701ece96eb96ec3a9358995353fb49552ad7cba24515769cfbb8ee05ef61822e79ba6cb5fc8a1690e29e13a7fe525caff2352685f418d899d7282c204548769ac8be62f1aaf8001606a6e5460f74905f9d32568a7c4aea9fa48dd5c768906d6d86f7e845e44e24b03a14b80d29180875a2947736ca2d4b7321d42ce04a995bd3873637af1a974fb121bada489be26593ed881ec8b6a7a97defa6843813b0c3345c90d22f2e7d839f4a0e84a6024a1 0xf9fef72773330df9945697f12d5fbc6a3a87dfb4c5cfd932cc0d171ba4fe7bf09441c93dac8f28e28fd6f3411b6c2e047129c4c0793bff7cb550bbf7bc8213855fadc32f298121a41c32496f9a03ad455a1538537999433c7f342d3b32fccf62c149a3b9251c5241b644bfcb46353f8f6b4e76e10b30ad53202dafece0b9872ca87d09671830f865e8fc7261fd49450eb114955b37fe7a1d2d02e8a8042b4cf97e4f9c60d7d05fc5e8d5c589418bd9c52cf38a2386852b4f7b02efdc88ed4133cbe51ec04813fc2f35c0a7944e2ceb1d5eafd42eda6123424839a26cf9347badcaf824350759481b82cc0a5d3810a184277c4a561cafdf4259d3741fb1ea44f745a72a89bb296c85f40678f8f59e900252c470215f399faa2a3ae47bcaeb0e7cf24dec9c959d746a4d1117667d293c657368e36bbc77025cee073f95e462b49c5e0903b9778547b78f3937e0c4dabced19e29e8ccfe48004d634131acc9d9adceee157e2b4bff965674c2087c3fd151d60e5dffd761e27bc06055038675d7be75834c66e872624204f5644c6b9428e9d45dcc58e63c5c29c53334f76417c4e0592a5c218c253960fb9f23dcdae7bd0d48b6ee634fec6375ec0640625480ef7815018e307c647b883 47 (by decide +kernel)))))
      (@joinOK 139 140 142
        (@joinOK 139 139 140
          (singleOK 139 (apply_cert 279 4423 79 0x8cc50577a60f38c283990db211720824818c2b24ed224eb9df5e2b033f204c507a3aa925c8804c0bc637c34d6f892884dbf86d548c2b7b49e929189f14efb2c75cb56331fe91c236665db2df213e8b711a5576cab514dab470423d80f54ebbeaa4b7d8e7951d48a47983f00086a6cf6f9d362094a02a30f2fd298b30ab7f88744497b59a4eacf28f95d9e4a3a61939d475e9b0268d6e7971b728855f0b42202d1f7dd0aaaab8df1ff397aa98b597bce7abe8006c7d14f5eb83e3ac021a4e1408bd18f60c475bee2ca83069d1715d1c4a2e61b144184a0e523b7f02eb06bf2d861c39e96f473232ecedd9417e7cb9884b293c7dd764e2b9379dbfba25e7641bed678e1d1ffda0d6aceffa1ccefd21858dbcc5cf25ea080ef6e16aa7e1678c220195165040b31319da1a81b2a543769a97a9c9b0589d395b3261fb767018b918a249722e07318505f58af1b4b54eb33336654ed4d88c833e1161505c1ca74117318e7dd8084dd115800bcda35cbb31018fe1936969d729591c6165bb52cc3900081a0d326c3d4e185e1ffc586a01690b6158a4f2eead1d24fc521db898c444c4603c7b3b33eb2a290fe25 0x92ec78c3675b36d81dd972f11e412368157d803ef17bf303b026ddad8422a6016a72c669aa3cf66e274cbfa4fb745e495200b4d922db32138879aff3859101e27cd8f0eefc44e34a93e7195b9dcfb0c48d24e7f30f52a0053070a58e54bcf9d7a8a727851d6f418499543741d5a03434b38b9a4637a397b9c784147c6c949fd58eaa78667e5eab6670861a550267ce1f107d20cfdbe970e2b82652e4443b2a2738b2d1ed34d65ff22f892959747ad873113fd0f438e6eaeca3ad5dcae3a37636a14185de9a5b0ea13d28603eb25722daebb10f38a7a197bec004f4c346a3a448eef3e382bfdba214fe4d5729040a72e2d8a68a4d144da9ab3749d96baf58e695b1f3edd9ad1e6bec582ee36c93c6c0577636af0c2a48d578dfa91bc8e5d26347c0aaadd658ca0945c6d48dfd4972e5821559fb92cd73286e63f09d8608b6199084c39700f9d111ef5c3aba580f9c6de606dbf52080cc87dd11cdfb67fd13a0bc235235a000e20e53a02a3971dc42c6ede8d2241026737cd48f486fd490537c26252da4bc03056ab89a7415305e9e5905ca37b94c94c227a4a519d8413256568b4f0d8505db870b99 0x6cb15518ba8548d1f75d62117d4614374735445728a4ec2f8aa4c6bc1387fb052b5be3e70c423280cfc43d380a637af6c25fb96b3713bb20a2730acfaae2d3e17cc056ad7dd047a95ed419583761dece80b5937fa2d96354cd4017c85d49729c7c1d45112869bba969f397ee2d245b35f5d0f9bae13f09c9facf9f5d792d777ccfdb55f4cda128f913f20f5a89b320c76e032c1fe6465d7223ae894ecd966b22e94a21ce31eeaa431ab79524aba286fa230f8cbf593782652dcda2a54ea227edfc1806575153e2fc151ba1370fcb197bb0957a9258986d95bbe92553fbd10a7a05f0c7d0890c5ad2d3bf15f992dbd83ffb64911b19463a0b10863d53c757600bdec61394b22d6067b0a0f16b4348d4a87e95167eac455eed5a2dd99f777d68b9e3847cc38fd74318ea297be854f5461caf9fc9cfe0ba814111d655ce155378294796bcd77fbf4df9f27d65f79337e9bb58ce0bb75644c8d45e6c15c7b9db851e357620100d354f8d03b1c7fccd2ef1074243a189539fd9e51dbe475d3b5c8a91ca7d12544bd95892620e4343a80445ec7619a8ac28e89bfa970e395130a26b84a9dc8131e5eebe8e 45 (by decide +kernel)))
          (singleOK 140 (apply_cert 281 251 62 0xf5ffac030d3059ad268edb7516efbf22973d33e3c45d755c6d7d4748165075f692e75be93202c47db5140fc82501645f341d1077b4bd4aedf475fe00889b3ea3f0c590a7491beb4eeb1fd97652527105c7da52affa8e6e7d9b7ffb6a809b26806626f8f57bed1b6e6e7feb0a09220b6000584b781442ec95a129fbcffa7c12f1f8b1c60c605425d09340e3e2705ec89e2c35db550b58870fc8d4611be110ad58745f28300ff6fbd7d9d691099a05ee5f1d0cc63d6b0f21c7e353fd0af11a4eb69374a05a78c875f4bc13c8629de3e7794bb71ebe26ee16e8efd53f142921bf12c080ad6aa92cbbb82e7fae2adba01a6bdb92cfa66d036d2c1ad183eb96d9c8277a98afd1a696083b0b0758686b5729a577f43fe5b459bccaec14 0x139d07371c2937657578657699ea7bd31685a6eacfc257b359831d36b2ff2791f72c81995d2e9ff55ee87d1e42fd34fe98db024a92cd409cdad17990c91c94c4e095bd798ee6f262a8fec3afda4ec43aeaf7555c54dc47f67fd0597e22063cbb1a87937fcf9bf36c15419ea8e5154ddd54647bb9a3ede8e1b840e54dd42e3e7f908bf186cd70fc368216da47c9221f37b99df2c6f2f6197de5c7592ae800d1069de7af53c48495af2534860529019e78c003c93d53f26f6212153a18d7b6c0cd5938d1a5faa79b20b91b100d9890018e91e02138849a3663216cf35fd050c029e21460b7ab4bd5063abdb48af2b91411d297fae268150fcbc38578ca7be7fbabca65530f91dc9a501240c7b41810d7a6a34cfc8a052b2bbf134 0x680c509c202b56d348209323b555acf3577b69bfdaaf0f77745dd34811b3b439f8df3a90615cf808c4f86844255693d1497626257d44c7b9f4741bcb69fa0735d4191f3efd2f3b094cded2efb7617fcbd578800dce979108b936769b9898ee15cfd1084e827b861419c1665999d52a1919bc434b637a453905dbdbe6333183b4cb49ee66d61a849441f1f9411e8482258de3bdefa476cb855f284ec6eb16f805938a17d65b024341a895cb1e3c2227c8e54101ea59ddc0d48e1338b1e5d37e1e2254b6d7ea028345e118357ac0f16841b122b7b9a4fd9eab5acae2cd18386e4ed749904695451cb200d7167dbe91beda239194cc2863c071c9edc86ab09f693817fd4fff08d681e2c1a4353d1d04dcff02e3ce083ea4e273f 37 (by decide +kernel))))
        (@joinOK 141 141 142
          (singleOK 141 (apply_cert 283 2141 75 0x264c422ebfa1156bed585d42d3c428101bfec1ec5137cedbc4803fdadbea60a6a4561208749c10363ab18c4423ad6abb9a4d4a71c0ace11d710d647c21e55074bfb167c09f6f1fb88311cb84cf014d48caf7320d4fe1bcfc449532d6be679f3be0878597d64a61f7e47bc2865a17b7851e3b19f2d012cadc39b8d523ae84ba69c401832fbba662d9fd7481b8a988d73706b30df60d33d56d1459d745106afb17a2439a0db2591ef571e15d55b7d8641174fa3ae5f2bc1edc9aefcb7d97e2f853645fd87c85de18821cac12c0e6d4a3744585a1e9a3944e6c64dd7b31177e5ddbc13361dcebbc7807c5a2475c2610b9f59f5e7703f4529267919e35f61c26b5ab2a973dd1a2d4be5877fae74ed40ab5835597499b36a3ec29db02c7e72606d605955f3b9b237e25161d469960475dea7f350c01b9d6b72c7589d2591fd6796b67d048120e7aea376a39bcb9a7ceec14f3a4299e2f40539773d3072a31c18f2e928d4614d0cf97768b4b607482615db4578750478eb8835b30627b4a09a1ec7c444683039121df7d5624fbb 0x5cc4bbd4553c9130daf61d4d04ef2c71fd6ec94bf1063c09c1a0727441a419c8a7e33460c3269cfdb83824f0b191d2e2f0a8ad1c4b47227e3f85be7258f3d4d018ede332ed61bea654e3da8f63b7144da33e3dfc4c863e3092b876c61e3eea5072af47283e0cce638d44f0512a8eaf721eb762857a42eb0eff4df6afa5d1b58215e4ee2d79d045d91378f5c07b4db55308b1913c9c4fe1376913bac9aec028b55899e6437e036551692e93374b37062e8c62b3f27f11e31c4107f0c4758a1245815b66ef24c326758ce3f7992bcdef13669947d71d902a7084dcaeb0fb6244ab7c425152f5c4bc121686cb382b86416631639d3e8ef950b00c0d80dc35b7b8110888a0211cdd3d87afa2c6f19b0b7d73eae0122aea9b0bd3768d564d52858e555da4c2a842003574ef67c693d610460f281d0bb2e376baad4694db25a3aca7a66c5ad6c7e0a51245d47ef01d3713d5d55bc1154939c51e3ecdc8b5d493df892b212cb215703e38cefa9ae1b8c55da2f523857557614a98dfa33ea66ed3f71ba3ca435e6426611bd074 0x45649a16b5f21b64fc9e50f57900564ee69c72e302a6a7fb64ca7059149a1be7d8dc0a8b50df70e4b47ed9a66a43eb5ba71f4e26ff4274ac4b25517cebdcd68855eaeb66e9373df9529f5a204774de57254bc2e810b0a7c8202699e56e04cac1c36a17b25e6edb21c65051e0c61d7ebbf6beab696f6a8397e6b367d14a66cee062a89832c6e2f9effb41b54d11ec0df9161a17541ec33b00ee319632f1f491a30c6bcb2e40656d0c0af7754e80af388ec0062d9de7e9d28447b43c4119fc2cb8c947421d74f8fc98e32fe31cfdd758e4bc279540d7177b1328d5693264b564557fb958d26ec6bf2a1d4e02924b25a27fef84c1f76164f53725b2c34593a6abe95850a0148d806303a264707061562cd7ee8ef4d824bd93d0da690db628d53c8bb7b7259bcb858c96c638b440cae4d0514e4aef68c96b9167135648ea84f2919e7046fd4df108c11901273c54ff7282f732b0ac715d5c25afb3438fc6217d86cd079072f4b728e19db32fd91655750361930aa0c08cbe7ab3ddbb32f8ae22260fecac9626df62ec3679 43 (by decide +kernel)))
          (singleOK 142 (apply_cert 285 2027 75 0x1a92c4c180ecaffa77049d024808ca26903f73ad1d43f5e6322bd3ceaae7d74acc533aaf36debb589ec25bdd5063fccffc86cb7f36cc160246f6d4cd024d48c70fd15570bebecdd62f39e95e0a357dee980159e6320fe86c7866f0f9b3a55bed1815e8fad52ebdbf6e8acbac31020285264bd3788838ff7a28f4c913f02afe4b411419b993a156eb7247a32c8f9d7e81c2646000103824e7baedb689c71f811f8f1b4fe74353befb42550989b93d0bfcc061a348875667289a8eb44df03527e83faae6371e562292624d00ea1a757caed701e611627dec8846693d39d2adf762778b19cfb1817e93b8522c77a466b1a973fa65e06df5f6310216b916b9cf82ed657057999e7595908ef758b83e64f41a5b980218cef17587723699b1c5481306cf639122c4cb75bcfd96f4e0e4912925ccbf2fbfae816dcddd13ef780911d5a4bae36cf5276aeddcc002425a46a56e7edcd7899faf9e06a4a98dadf29cd16e8cc4119c1c6c8a0cad582fd85de738e15b09f800fe112e0d7772a0aef5befa15bfe2dbce460285421d24b30 0x44e47cf91a7d85522a474400b498eb96c58905f9ec479b8de34ff93280c6dd53887085b78a7ad1b144d655dd85d5cc94090eae36b7192b11f27862577e7c9f58d676e41a566dbc5087639caec60c2220c13aa8502b5c40d41c465e5195764fe816ed06bfdd352134dd1344b4b24d6ac95ce14b9e77017996a94e55435ba9e5065b07be60cbff7a875807661065456e437c1186781f3762f579dee61b7f6cc2c9fc4b458c3f4db656465fa7a64a8fdea244dfdcf7426aada64b13028c1a19e65c8968cf0c8883f796c635af3caa2056336fd51db06205dd3d739bb795b24b6e01b1585430f442a983e3a85837a57e793c6a9db8b13ef979acbcfccf94e13c4298bc84d8c33acd56ee7475f24c43117ef3fdd3ac3a3d2b63ca525b2de7515b3f3afe54763fac69dae68006d18a647e655d652458e2ba7ada393953971a96d0e44cf0fa5583078fd51e495a502566a4ed37e5bc408a4b645b607be1cc4b3d7d536f8da2e6642f8777edf91b078004c5546d5ca20e1e7d05d86374b2e13af0a2bab43ec3df86626616b8b9 0x7f32bcf43a48131251806c9ce3c18b19d6497041def4a8a25f66a88d3cb5310e11dad88f5847508e18e39eff1e70ac814748688ad4b0c488f4cd76f48e73da95c5b0acfc0dae81de4bb0915e728963b012999001292adb5994329c48275f0f5f5df7cbfccd70a2388bb7abbee19fad78fe4f26b6465f2b03012949525c4e15fb9e021ef8e499bf26b5f61b06c7982afa5a5975347b9bf811feae125ec649abefd69c4078ed88a181629012e3a62ffc479f24db6a29a0eb739f9120edd2519e436b605929b3e23c7f735d786465720ae04aa85580bebe014b226041a9d8fdb3abe87845b9ef18eccaa239bc2838d688eff19bbc5608fec8d33cf261a1829d43946a84570335ac3a2d84d82b37b3b23af3bee6c5c57b6fdb14fef689d10fda56849cca682ee87a38b5115af5401fef96a6482c187c5d82ff276a8372b00a0b12fc32d37535df34049b0f674e2136045a8d7bde7b2fd63c496c654ce52759c230138d5e57cfa96de8aefcb3f1d7d2194ddfaa08f0d35c9e25722874fb5ad2a2177ec9c67ce17d9d24b27 43 (by decide +kernel))))))
    (@joinOK 143 147 151
      (@joinOK 143 145 147
        (@joinOK 143 144 145
          (@joinOK 143 143 144
            (singleOK 143 (apply_cert 287 419 65 0x2ad739e34150a7b3ca19b397fd1ac61120ca0c4f27644254dd413f2ffbf37dafa8f92a4f1b82923ffde122c03f77fd8f2b5e009617c12e98f5fc20b38f77f05517c593dfe86eb89223e26327c68004bda73e3d990cecb33e7eb55009581a0e42ec20d948b9f5b19a4ce546f959de950099972d4e573e3d384f1f3c058c0730cd636777179c0999f66ed7d15619ef4723ecc5617d96f4f44e639274b58a577152c515de06fd993a17342322c8bb5e9e6f7c9b7a164e002a6d2a28a412362f1f0855c36adbc035fa77afe73bdd41d9b01bdefeb789b74b8b13ab64849af03f8ac1cd741dc54b494c70f0cd99869022b30c8da64857f5775c07474e466c6b59d6610a461692c0d7636dbdb3863ac4faddef2361046f2703600244c5fd9e193f89116f2dfc1de219c663999cc5b839ba937a76bdc0e0e459c04e3b608f 0x2412d8c6886edd2949a5c39740d4a9a9aecacce055e9db22a5840ecb05b7945e33e495abfc5cfc5c5f91db549ee75a929583baccf286d7b1271e30d59763d68d52aa61bc5038d06d2de36839d63713e33e58973cea251f5cb84432fb46ca4fea9e940a86c889ddc96bd31ca1bdab225838e9942f623a173cf9e4dfffc22baccc26e85523137b30e6edba405763528649f138e6e96aa946542197e347bf4485233b8c8cd469ab8afbaa9f7d47d15ebc4aa3dc893caefefb2905f1c71c94654f120437a569854ef146c91866896a5ddab20625457d2343373aeae380bcefc9302a5fb01cd81b87d4fea399d91d25ebb633d0b342c658f35672697aef08a193e3d4407dcc17f3b7f7d04236e73e198ba2590b92775b6d01b6b347c039fe286d86e4a7e69c48a8bd04e474f93083e2beb9f8a5bc178d506bb093c781 0xb0ea1abe99a191ce3195b26e5feb98da00b937c894ce40ae214113b3819cd0cbfe8ab509995a4d30dc3198dd604026b7eb85278155ec7a3dd19e2613aa2b5d9a6e838e2fffea79888148e8df2a3d21e9069f3277675a2bd45d39ee7c616cfefae84a93b03ca62a88f7a1bc36b4cb581b9a4034767233bb1778e03028e9a39be8612c53efeba1a18181e9dc2e65e987893c069ac2d9be72129d1398749312bc8f6c4f20f1befc15c5b4a0c2ea15d66ed52ae62f3e16e4a198547fb576d2ad7fc84c5ee56e290e4e7fd83ac92dc31da22ae34d01f166e9c8151d398a7cb6be16fb2bbab35f9ad85b8147a36820a471347befb9d8727aaaa2f15279d7b2e0425acc109958d17c720543c1d1e6cc3d498f7cf8970dfb69bc683d0d44ac8cb7e154baef442cde44499efedafecc970689ec692ad45aa8204121d512f 38 (by decide +kernel)))
            (singleOK 144 (apply_cert 289 521 67 0x4f83e465914a16ce86270c29da75efc73b490586fb5413a8afe8855d9d6ee7e296760a76ce3b14eaff3b9219d7ed697cf1aced02869822028783599eb8416c9d732749b8431b384635a27d43213c13ad2086f6ba5ae53ca3a2e3dd98b69805b93597a707b94c927beee738f2f58eb56c8a6fd1fdc545a394c67265df211f5293335aaace91d779b10826bb51198fd029c46a7d99ade992e6796596ec4ca283654e5f3cdae0af11b51816436f10365ab4a16a72a352020819a4ace1f95527445ed458cbdbcb7010284b0b9a933b70e017b535a49c584627fbcc6fd8929dce6700521d3aa53ccccf0468a85b0bb029467554366e8013d21cc0249936572fbc0154e602fb6d957792084c184932a83fba11c9726d61f09443558a2e35663032d8bc22d0e1de1dfd7e4483fba5b003e9ce556e2d8a7af8ff60d077ff4e738d57380c02a75651f951ddb91 0x2b995f8662442c40f5a4a4f39840b5960fc77d98256d29f696e275a80497f7e5375dc2b9078613820a45f3d835c4981b84ed1b6d698a3942f3214ddbe10f9c5ee995e10fd5c1176814869c2dff3974ed5de8c551978831b776ef691b4422059e38144a42505ff018f9888b03ac14a45064fe24ef70fa85ca719aeb9349dd971533fb37d4134e8dfdc63e07d42a192ac875835ae4d235c67e357a5befeb0c8faffa89da677a828fd0cd35a0c8cd055a3127564901c5b441233f07e9a693faadd7cf0d494e8d0ca41120668d81a6163dce112471428879dccb6e6c1934aeac80b47fed57cb415fd65490ca902432639f35860692d839ceee1c85cb35ea3e05a3daefb3e1f6cc28d1f12308b2fae6f2bbf215198cc762a7719e7be8fcd47c87dadec4edd6e294b7cc5201e7b7dae98dcf81ad7bf668f10ee5284081afa71da7c225c1d50890ff34faa 0x1624cea680ad8b4aa2d8712e6641a226d8928161261977681819b750fc7372ba98f99a1eeeaedc7d8dcf31284d9e37fefd13347a5636fccc8c1acffa8ba25a4a5e6357304c570f7e94a4a32a87455553214a6a016a5a0185bddec9a303a71c7d9da9b750856bbe3ab4938e501dadf1cc9625d253b324733ab7407ed4407981996e82402c44407b4cff174f3ef6836ee7664c6c2862123a60d4831375ac681e976b21f3b28757913737553efead793a21e64cec9cbbcf6e091ce109823b82fcd3dde4331d7cb223ce0b5560384e818e29a2a9c376dc11458dd54cef7c83de120f4268d11edbbb2dee41534794b2f334623a7284d3c61b289240d22c6db7e8fb34a320b604848e1dba5f018a9a746e4bde3920efebfb6f28801feda8da7953006ca34c0c39a59b3956cf0d42375b588ec73c5922b25a59d42fc55c9cfcb48beb8d3f7afd00abb22a0 39 (by decide +kernel))))
          (singleOK 145 (apply_cert 291 577 67 0xb764858371bca111a1e93a36261cef1b22c76b65edb97a5ed1e415b8d2d6619668716522f7123cd517d16a9cbaecda42a689e408c3058d8110128e94c43f34e716b368333490c4bf04cf08fd8f4db2a9335f8a17be793c0aec139a8722e1a83015013385f84a52ff92cf80b3fe67adfec558b2264ce35b90c9ace4de8cc0d71968dc63582f2601e0d31f6fca0939b878301c522dc328b2a75904c4ab235b7c9be7adb5e33f301692255d9efe01ed482c2fcd4ec2480239690f03af986df6530416d6ff2821237645b86bd8167d66ecccf14dba2c4268b87e73ef4b722d972be48b78bf9fc2221720b2c26dbbbfe5ac97e44db8e03a86d95a0598ca8f15a8b61ca52cafc152e319f0349dbb02c77f94341d0ce7b7d93f52faadcca91ad246e3fee160ffc2708e263d3724c4aa1a4d4551fa55c73e07d773cc51c78fbd52aa06810ed09e771e385e274d19c2297954a026 0x52808082bec4d650ea9b7f2cda771197e10ab5c57f5321b34f86942ba7e8feb3d9255006c066d369f345a2656180924b4eb4e32c5d6c3c329d7d2088ae2ddc4ebdcd2dafcd871842c55ebd8432dd262eebe4a5e2cb22ab9dc38644089bf1583032b327d5d6da39763c22833370a2fac1cb93e1e4932492205a81bb1495d3533c0483509b8487843a988034c882917f8c966876d907dc3dbc68fa8dd47a57496da36da775cb5fc8a67747343ae48cc797fd5a89c08ae6d3a1b9a457fb3580fc66fbe7078539c5be8df67f4760a2976eb53764dc8a6a10c4e35412ac2c4c1e49dc34f1b7dfd334725385b04bc67e815d079b430699a8491c1cb0ddff98b43b905d97277a82bc9e015a2f9d305afd4bbe88ad9364e3257ad4a0b9016a4ca629d8ec295e23ce24252cd56b3d9e6b6b373f50ed22262b12f769d8ff5a2efad5c167c90e602716102a0567896b5a0c387ae2 0x262f04914b1cda8d8a932cf4030b420b7858e02d18236e44ad5fb8195626835321e7a2ca17d4836b45c12237d34eb77c3809fef90d4b5d6446dfdef05405636ecc53721cdfe751d485bbbbc96550b4c11f7dc0c81a3d53a0b643042a2f7613d78e9197775be942a1aefa8aea510de190c2f5f4af27d2f53b39a7afb98847643b1cfcce86d5abf15ba26285bac8c1038e38a50501e8b7de551c95bd615a603cce078e072aa91490a13a60658b189b656e02ff9e9aa9ff20960f411ebab9514b3d14d8d366c3c6f979f92be0d1c07a1606bf5f3b7597ae2c294ee939966053ed7207c2657e08a2af47ed8bb58f91f1c3cab7c801c0b60feca0f2ab7ccfa16907e34a65f3a3d0400591254d9b0721c005dd4060fecb75a4bbdce9a17b5f9a790002b4dd54d575828c9d76c116761dd405ada9e530a824600d7b35dae9feae0b933ff8f5590b71fa1fa89d9a4b2ff000d6 39 (by decide +kernel))))
        (@joinOK 146 146 147
          (singleOK 146 (apply_cert 293 1709 74 0xfd7ca670df4ea9c5a6abdaf7871c47d1c805ec9b1d589faed9178332b9fd282c066114af8503a1ffa45177d3873838515787b6770b522947394e52b0c018ed2fe232a4910b3598573ced58e3db257b2ca0db1c4db197c864388add079e21a4e2d4620a4ebcf374d3fba1c0b03020ae38cdfb5c3ae7b7d21416d146eb36438ff9e5ffa8b7e051f1fdf32ea18f126c7a0e1ed54a56f203e9bd0c50f9976763e2925d29beeeb728c6da40f76d16984c3f624f0b51819d2d9961ad5dd8901af6d9393b6e41333f4019863aef3e2f83ca9de6ae7b41d905175220faf91bae8cda3bb6da5a0e0ffb882aa029e569f76fa476c5bb3984b54d6a7744d675690eede44b1811c589a447bd85dde904e1ce3d54a7e5f0a793c93203583afbc3e28a64fb5ac4685e46a4d9ded04c6f77c4efe497890f93ce141fa1be9a41bed64b9e536e85d0e46e31f2ce1200787d45c5523d938d598e50bad3a6268bdabb762c5e62457cfa7e1f6ea5c1f2f70639085bdf31647a9432a5a3dcbbd2a31e9ec77ba47bc0675eb67da8a55daf53b47ae3c369 0x331235b7a763e26a96b2961d9133f3b946a57a99ff20a6f6108ee2ca01af59e787c817fde840fad1ae1cdbeac50715f1df295f7c9cd33ee234bd6dfb040394fe56103c34d6f45e279dac9c7216973289bef8eaa7c0d05e09f2ad5163454436f4dec5c41fc08482b309e526f8ce86e5b93734b305cb18c937e034f7ae54a4f2109870c794b52803f24bcbd1f2495c81e14e9b0fff9f703c87a53b327a931f1e6d56b97099473d7943135fb4332ed0d69404c31bee92a27cc54e094e0fd5ce4692c91cc0d0c697111b88c2ef287b00ef82d945865ed77698dfe36ce8cc5d7d6a0dd712d27aa250e8eeda5e33f31d240066e22b5ef1ca6a5e154f25aabd092b4323ed09855a145ab573ac4f40873f24dd6ac7b3e95ebb71d2c66ec64c2fe073ff763368dc518ed33079d8433a0ffd1fb79593fc2d8729e6047cb0082c573d2c90a00a8c2921614423301711e673fcd441a0e8c1c567462eff0a67810c8dd926f89735b2d2768fef1eab66890abc66707b5c7868adca151b30acb4893d40bae0df956e90654fb57e866d234bb3 0x1a0b4f22884f1bb02c806836464cb4429ffa1e79ceffc8a59154364ef6fa97f00db518465c167f4d67dfb50392bf6abc9ef70cc634d0ea364d3faacff230454dd46dc76286ffb4b2ea8dcd2b0058217769d47b5d4c3d39f51f66b2d96b6e2cc8e70bb32bd52d4c12395586bc22e59ca99a0e85709bede0eee682f42a457f2ddd9adcd250f70eda30e593d591081e89fd7cf5ec588b73f23d9b8364a14871e58055f93e53b429327aad39dfa9ad8822ed54632070c21c7dff7b7a76aee06ad082e996bdd736c5685c066e6783bde271c1c119ccfa67692c1bdf1af9ab91ad01180de0a8e7012d00c5510c1828f45d40ae560c8c993b4729cdd3004152e479b3caa924040124190629c57f8293ef955976a509042827f956cefbf0cf7680237ddbebcf4f29969bcd1c1c9ff770728639e3c98c1309bc532d7fbc373d4c665afcd65b6dfd44be428fe99bfb9694d9329671a5fb03a14d576eb6199f444ff66f0c7389cdf98647393269155c5d4f2f5744dca47f149a5d1bacaa2ba59b085bf733b57dc006eb8dc06a36cd08e5 42 (by decide +kernel)))
          (singleOK 147 (apply_cert 295 1583 73 0x191151f51a3a3d3072725a439d66750cda6f3f1c05f6a384cd1562990ce877bef6d7a85f54936ebbab9bb66bcf442cd141b18fa2a242086c8ad18a0ebc96dd8eeda13c155baf00384345e2ec8f6c5e3244545288d21c41331d4cfe844904db99e86bb6828d51abf5fb4edef4c67da9922938de1affe15aa276de1d4a11a2dbaab0d044cd0f0cf3492435facaf6e2c80017be192389ae358511e9fbc6d5dc00c0a8b042721103997809087639b88ae593c838b8595519d517a3d0247a5e8a7b05ab8b1bff4f0c248acd71edda980b8aa3ab524b5ec562c91f20c68896de28ebc7d357d414f7fdc459a415ba46c296cf236862e895d64086e809b38ae192f829669385b2b02ebd735662d14f96b7eb1000b24db9a8507e6eb51335adcef0dc323c96d67e5c9f655602d83c13f268b0b460db77e3e931d74687b84394986ad04bcc8bc340ebf5672649660fa298fbb5d41ded20aabdd0a761a0a4497ab68aea851c993bed4d622307bc6fd9d243293ff369721c6d9f62f8aba5411b9aba2acd2d8bebfc428bd9315ce28e90f7 0x5929cc9ae6f8e97de3d96f2e12d7889ff34086a09d330c443c84bbba9f85a6a041878dbfb19fbb7c9033479cc6f8642ff4bbc6d9a6f75096a8c04fc1076afe58909d0d02d25752279110d8b0ff53695b0d1c04fa728874c0e6f7545ed7f3a96a2153154b38a7a2d0300f73b3e7dc99a82ab8b68e820e893ce54784e13122844687020f7afb918e8a07ccd6b3c08f916fe90c081754afcbc435a4617f2d4e2c40910ab785609930913ec5de46b401a6dcc975d8948a7c63e220ce40e70e6a3a15526920b893a86940d0142f65782fecbbcd51ea9d2e1e6ed889c495a5306007565dc2aafa8f843f7f91b3dc7b1d82bf208c2cd3751e796a12498f708e7479da96ad2b393204dd83fa2f235f75fe7e725b488c5970a8539b29a6039557ef0460a5cf774f47b1308f31cd8a1ae3255f61d1768c39f6ca915191354880c49bc4b181ad37893eb0d42fa3a78a2d122d649e2747c0f232697e176f5653e8612bf216adb315edfbb64aaf3dc48742f1c03238421be65e74d8c9100679b3313715a2a25eacec2938b05c5086560 0x269f3694342b7ea77193885f0b768bf3e3cfd27618f0d448983d7067063a3e49ac75fcf7b9cbc468572f274bba27877a7e207925ec83bb82b062c7045d12fef3906dbc97c971adb70b3627b81490b4169a76ac0a4abdaf23014dfcad10d943d771d91f7b21557aded6162482a9c3bfc8ac63abecfa397689061f6675d9b565d4d2daac21d19aada7af3b0f1f2e98217d72d876092edeebe97c11060185ecf9d98f4af06bb5116c4aef0854282699a08cfdd6c0d36ea1f0ca7b2ead41daa95bec50438ea691e14bebb286839981211cd9de9cc89c7ebb6075349e4f3e2518f41333dfd9b250e9d622d271324626bbf085f31401111c0dc5ffc43cfff191af004944293fc91f40b60924cc38ebc170da4279d7a901e3da770466a32af5755d5cd53c19488f84a1a6ccf2abd955231de32ef624cd1826cd55d712d69dbc070535af5bc96052c0f699f3c8c3dbeac3b627eb1a5658cbd9a6affd1fb9070e1bf39308fc233463eadebe135bfe32236fef95706db688450fad96fef6d6b7a16c4b3171abc7dfcb743d05efdfb 42 (by decide +kernel)))))
      (@joinOK 148 149 151
        (@joinOK 148 148 149
          (singleOK 148 (apply_cert 297 229 62 0xf2187312b3a7aa3c00ffe39f0bda2adbe7a89a6d09e1c0740dd383142bac75e04969e17f865bd9299a9fad8fed8d49adb45dd0d7f3cb2a931921011eb3b629bcf708ce3bebfcd659e8e43b74dc919864f4ba16d888addd977373d0a174dedf6edb128d5c1604aa590a2c59b15158fa81b82956560c0a7633b7d747b0f92c3113b487e30f401ef115d29f4f522523537dde59b2f34be7700cb5cf273e01639b6bf43c86e2756f9d0f6a3b7d15d331eaf08f3f7a7d13af7cfc5624fec8626dde81074cfe60a6ecbba67eb020537c813a60b4cc199e88805cd7d9a20c9ddb05da4184391df28f1a67b5f0b76b3cc0eb38b3a79af460a6e65398c03c1332049096255170a167988d01290d24deebfdf63161e4c3d3ec36fc9671e44b6a8b9cc5d3374d146700be 0x1b2e8f8d789d4e4de2dbac349654ea0597a10e33191a26df8f39f095100eb599a1ece3bdd614cd571ab80f834bc01b95f22542788f187cea6fb37a0da7f685fd2d896138eb8a60606b6727bb2d5a2fd29a462db4885833116f14a1969aec9cbed2d37ec2a85e11169cf56bdf0947cef439efd1c75fb49169fb9214951d009fdad23e84bf9e0a25eb3673055e8522bc6fa9ff58fd3b30a8461bea5fdb39c8901cedd7c44d9b07093cc2946499b68e3c291cdf665720fb4a0e6cb1ce7de379de74b477c743132b4173cc210aab883d8f691459a87e6c8faf7905291dcf2eac3b6c4a50c6e2324c73b6cffa3c09f094948bfe93202b51427fd08eccc4e73ea04b74d6164b874fe3be2ea67b36eaebaa5d202adc04b839d3b7e0dbbe6a30d55ba927c0b99250a 0x297a5731d84a4c118438ecfbd59483862cb30cf470c2ac06a16d2fa49ead3c30bddc72d3f27a7b6c3507ffdaf708f20931d688ad83158ee4c4f284beeafc4b58efa5e6d7740c5ab7cca29552bb8c71670eed2afa8bc2c791a22049c8cabfe0217519a4a580dde7fb94edf0489936d577620a06c469a0581d3afa06e3f22df0e793eb8f83634bde47c9c360ebb0feca3cebc51ea75083156f7746b5400e32377fe0f4781246b3369eb47a45064997db65270134cbc825b3a2e7fac4a2e2dfae4c6d00efd54f9ac1f5809de1c23e5960f295e0b3901f036c8be1aa1c0932be22420d4b43e105be675af77d1f31cf940a17d4a2ebc4987260c32e72fb2d4ad8ce458a704d860432aef1773c250f04079845b4ea06155df1e150206713061351bbcc6858e7eb 37 (by decide +kernel)))
          (singleOK 149 (apply_cert 299 53 54 0x10fb396f4b9ece8cff9191fac5d899e758c0694a51c36584bee248f9b9953c2904b2b3defa6ed3179f23ef26af276f7f2a4fda6be052c4c85ca99093dbda1b62ea847f57e083d50fde56fe7ba72151877202bf968d14530a18c4760011e9160b9fe1e5840ff32918ec2718b0c7e0c9e3734a3cf9166d34fae5161d5e93587500b4173bc4560837105f19d36e025dfad29adddb0d2a85fb7b90c7f0024e547717eb1c0b9ca22aaa5505fd96e6f1d6b8839f203ab3f07eb97abc16a485cae6d6341fea36dcc8e79d8fb5339408f44f5045fbf0e05992734078 0x6e20382834c8429664441db30cc1f7aeb32d66499536d2ccf021321ded3e6abcd137315f9032d43c82210143bb9067098bcca6e9bc66d0fb2db8e21d2a9a23bf830f14f346c2031c3709b898155b281af78b1a204b1f9f8acf4225d4a610be8f6c518a43c853e9c8d10d20d0d8acfb3fb0dc53abcb1ef318800d9d17a1dff0dedcab3003d1ce92d4a40d66a5b8e12e8ffd1d7f776a6a2b6f304fcd033a127610d228d8c5efbee9d752e1d849da6f84f2da4dc4b376794c707832276d89ce5e8ea1bb703be95120aee2d4e8dc67b68b4381e5750d1b7041 0x38e44a1d64e60def3c9b49c8511ac30454b039f1667bf1938850527c7e0928750c0ff9fa15114efde7c2ad34b0b8c50c541fe15f7f1b61125b50d76ee2c8f790883c9b9ca4f91dccdd3d371a9ce9b6efb6ae52c28d2855333e74c21d0445bc8faf926ca30506d0fcffe6812353eb3783c1aaeda5f13984c32189aa59edbd026c8990aa05549273069edf2a5c51b3e7fda347265cd7df4ccfa274495d95a3e3716ce0a7c1a62f16d5dbc71a7602a973028021c783db9867dbbc67b774bb8e2b5c8d9489db9e630c5588bcad1b63464d8ca7c000c7f2d5be 32 (by decide +kernel))))
        (@joinOK 150 150 151
          (singleOK 150 (apply_cert 301 1861 74 0x8d6997ac069e1184864788995d7d9d54a5dd7403d1da3fc5a5e3b009435b41ee278d2521fe1e8ff05efcce2f53bda24e5d7e9f4bf492c5a350074809d457dc1399d49b1dbb227fd816917110aec620a823fa038691b91c27e95a93b9e3e2ea0d2fd6ec2b08c462fe4205d06ebe10f110bcd0896c95ef150da651170ca1a1a41d66c2a9a2e55e0ffc6f4a095c07139c2a7395651eb5317bae16c7ce4a1e3d5d232691e6a73948a6bbb13e16533ea61d3d6d6fe0a53dd185765ac2df66cf2fc04d2584cc3e65ea028fc75d123f3e227f452f76ae161c98262e79f349b161e92c8418ef8965597fd657dca53d02735a14948a3cd3ad795428bd38830eb8896ecd90eb90671a39ce51d4db64f74a69375dedca26297c52a69bc9fd0e80341bbe129975a868717be004b4f4c4888b946a5638b9262135e50ed56e0fbf322fb5dfdcf3009ea072605d72b81e1502569cd3a436042c2da0400febc4315997f1be06cd33d938ca5063e98433ef9816aaf25fdad949e3bfba5683ef862192697285a791f8e1e171f16b42b7123f1c629e4105f5b5ea00189bae92fd4f1386f32 0x19c80e5b70a0d19d352f73defd4227adedbd229ea3fb1dfe28239ce05b60b98aa78c74d65e66bffe4b605b02e5b5f6b0351c834f2a71bf1de9247b2bdf51c972674115b1d5ae122ce20d99dcfe1018389b8e0c0cbe95d2f383f22848fc550ca7c9aef9408a05f7cac1871a3a6245384de6c730d31832650c0c986f551d7db6d3fd0868375584c7068cc42316cf0c960ce9c52c40521b38be7c670b2e0b5078fe4f0e2f3eb3731bb6e657d909b1d5f8f007cdeb136c088d26b3f72d3807e28b26f81b2068b783ca46fb20c5d94bc7ede96c0544e69104b8db2e71a0cdb094d7d0649955d43dc5d1072a6411daeea9f8eaad1b966cd9dcd3a352ba954744b5feea5160ae0c266db9962a9403b8168276b36639e180a806afec12fd1b1a9e4051ec544e8328601f7ad2dcc22ae8c9f210dba70c92e90780db19df5f8e1e5a6aec76267b8e1455f53d6cabde01d2552c55a9a00ec5c13aab955b16c55007b9406712d30a06acbbff29a199d53f003e5c4168a04dc3fbd1b3df9ade63f75d6498b0d0779ccd55eec2db6901075dd6a37d1f4ca4552a0fea9390e6d0f75 0x30c6369d7e44b92ec25b3cbf77bb8548ad26c3d112fd0c53988d5730a6e464cfde8a4ff16dcb4544bd8e069e5bf997ab8fcc3c2a9a3a53a3764c9737d82b82a44eec570df431050bb08e69c6b6d8e9a3cdd94b5250c1c394001433347587fac3ca29f880e6a332c643d5b6180132ae901e5b5a443604883fa3a09c32191de7d6b47fbe52e4ed830c7234901bbcd4a1effcf279e359806f346068102b920c6e6b338aaa64071f3ff225c20e05c0cb9624f8abb5aa3344cf89179b5e2958175193c70c48e8dc0e2eabfe043c6d5c02dda9192791c7fc67b9682f9a69ad03cfb55330c269950437b71e13e326dbe1a588d83d92c3d0eb5c87503d87693153c76e60ce463f88db66c226870861a5428c2c30953ff04dc94a983416f80e543f104d61716399282d6d8e4d252e87d87d1ec926a536d0b06191847656288f2dc825477b5618147199a6ccbb3852f2e5f54d462777660791ae33c9e85e85956e188fffbab0760bd2b7b93034fac52419d4ceaa3fb7e7b3a0d4ab459aa58d7b931478a13f53ce86d49331b1d36c64e2a790dad2da144b4db138bc27a4bd68 43 (by decide +kernel)))
          (singleOK 151 (apply_cert 303 13 46 0x188311d2c8e9ff8af2147588a8ed0d1d83a4f5609b334bb473745b9951e062f6e41cccccf966f85e6a67789a3bc820ff6207c0ca21b1da84a7b84e890cdcc50e1eb46d6db90c81d862d7271054bfc98347b64b48bfc6739bc3540eadfa8d7ad863ebc3ddf4554a99f747a005809e2b08d80dd51af6527a4d8986947916502a7ff5d2cd99ec646d847eb451c32c5 0x372ab0475bb42377e11ad33ed3406206e14e780923b82a4ba960fce2efb5d42bf71c3c01d2ac45bc7087139bf90892d3e97a0b8834c1815ce212fc60eb757d2972233ba392870f9ff541d7800aafbb2ee9e96f5b9f20add1b40dee396e530f2f24288d0de82c32dbf2870647494d347894d9f889e1815c67bbcc55c8380403edd6c96d51c166e4afc1553b8ada 0xcbc3dc8bc5c489bfc37cc87778364e1fd27073848ae9ec7e33f80ffb745f8183eacdec1878dc8c2f4eb3c0cab23b63f4a5bd04c59767a48b99f78c45076c61c039eca5aa005c1c5530be150f3e01254ff628762b8a409ec4b6a83e963a36cea925effd3de5b6291bd366c8b7299c2e2f00c6b4918611280ac316a956cb8cec9ab7f3ed5bc60f66c10b7c607ee 28 (by decide +kernel)))))))

private theorem range2to151 : SpanOK 2 151 :=
  (@joinOK 2 76 151 (@joinOK 2 39 76 (@joinOK 2 20 39 blk2to20 blk21to39) (@joinOK 40 58 76 blk40to58 blk59to76)) (@joinOK 77 114 151 (@joinOK 77 95 114 blk77to95 blk96to114) (@joinOK 115 133 151 blk115to133 blk134to151)))

end SymmetricPascalOdd

theorem OMA.solution : OMA.R_mo_445673_R2_H2_R1_H2_R1.H1 := by
  intro n hl hh he
  obtain ⟨j,hj⟩ := he
  rw [show n = 2*j+1 by omega]
  exact SymmetricPascalOdd.range2to151 j (by omega) (by omega)
