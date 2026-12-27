import OMAReductions.R_mo_445673_R2_H2_R1_H1_R1

-- Credit: @mjkang-estrella
/-!
# The nonsingular symmetric Pascal matrices for even n, 4 ≤ n ≤ 304

Question 1 of Mare, https://mathoverflow.net/questions/445673 (checks to 50).
Thanks to Sudharsan Rajendiran for the statement, @masmt555 for the modular
approach and computational evidence (see R1), @bigdegenenergy for R2,
kr (2025eee2573) for the parity split, and @walterreade for the intervals.

We give rational null vectors at n = 6, 14. In each other case, let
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
namespace SymmetricPascalEven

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

end SymmetricPascalEven

open Polynomial
namespace SymmetricPascalEven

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

end SymmetricPascalEven


open Polynomial
namespace SymmetricPascalEven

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

end SymmetricPascalEven


open Polynomial
namespace SymmetricPascalEven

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

end SymmetricPascalEven

open Polynomial
namespace SymmetricPascalEven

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

end SymmetricPascalEven

open Polynomial
namespace SymmetricPascalEven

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

end SymmetricPascalEven


namespace SymmetricPascalEven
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

end SymmetricPascalEven

namespace SymmetricPascalEven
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

end SymmetricPascalEven

namespace SymmetricPascalEven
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

end SymmetricPascalEven

namespace SymmetricPascalEven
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

end SymmetricPascalEven


namespace SymmetricPascalEven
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

end SymmetricPascalEven

namespace SymmetricPascalEven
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
private theorem null6 : Required 6 := by
  apply with_null 6 ![0,1,-1,-1,3,-3,1] 1 (by decide +kernel)
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem null14 : Required 14 := by
  apply with_null 14 ![0,5,-5,0,5,-26,63,-99,117,-111,86,-53,24,-7,1] 1 (by decide +kernel)
  intro i
  fin_cases i <;> decide +kernel

private def SpanOK (l h : ℕ) : Prop :=
  ∀ j : ℕ, l ≤ j → j ≤ h → Required (2*j+0)

private theorem singleOK (l : ℕ) (h : Required (2*l+0)) : SpanOK l l := by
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
            (singleOK 2 (apply_cert 4 3 19 0x245 0x176 0x1c 12 (by decide +kernel)))
            (singleOK 3 null6))
          (singleOK 4 (apply_cert 8 17 32 0x1bcf447657d 0x1d40d56632 0x54eca2bbe 19 (by decide +kernel))))
        (@joinOK 5 5 6
          (singleOK 5 (apply_cert 10 5 26 0xd1e970f 0x44cceb7 0x7972ae 16 (by decide +kernel)))
          (singleOK 6 (apply_cert 12 5 26 0x136efcb0f 0x5eb13fdb 0x1b286312 17 (by decide +kernel)))))
      (@joinOK 7 9 11
        (@joinOK 7 8 9
          (@joinOK 7 7 8
            (singleOK 7 null14)
            (singleOK 8 (apply_cert 16 41 40 0x158e4b0c25f577eb295feb7e3 0xf83b2b657d065eb26b738e0 0x42a8d0fb986c4f44e007edb 23 (by decide +kernel))))
          (singleOK 9 (apply_cert 18 173 49 0x19bdea0b80134b570fbd1135a36c3555d1a408 0x2ec0c6030058d6e77e5b905be8b3b21c2750 0xb932aa43edae7169cc71fa43b8690e80bd9 28 (by decide +kernel))))
        (@joinOK 10 10 11
          (singleOK 10 (apply_cert 20 17 36 0x3afdc45c5f143c2d21c6fd8 0x55aeb4831acf489280cf6c 0x19e310d1c6e8da57ac8c49 21 (by decide +kernel)))
          (singleOK 11 (apply_cert 22 13 34 0x1b2def32a3ef8b9fcdf7ebe 0x36569a8b677e8fde0d9c21 0x1041a50fee95fdd0cd0152 21 (by decide +kernel))))))
    (@joinOK 12 16 20
      (@joinOK 12 14 16
        (@joinOK 12 13 14
          (@joinOK 12 12 13
            (singleOK 12 (apply_cert 24 11 34 0x3b3ae7ef9159c9c41b09baf 0x8f43d050841a7ed80c1636 0xa3962082c4530fce92eef 21 (by decide +kernel)))
            (singleOK 13 (apply_cert 26 131 48 0x1e789b5612511c31e099af2db881d1f77f987eb95c88de775b 0x54aaed008ee473f774779607719ca3f4f9c00de1ffdd2e9f 0x1b4a77e927a3d52fcbc93811246539edb87b31a2cb21678 28 (by decide +kernel))))
          (singleOK 14 (apply_cert 28 547 57 0x1d081b23a9f8dbf8910d0b19799cde7b70e6ff0447578c5b3fe5cc91243446fa07136 0xf0dca1e1609b3c599bb1b600e54a905ae291f8d89bab02202f5487a5309e970f60 0x9c36e7c7c20ef62152951a84f00ca5f03de1faa9350f92c6cdd838254750e18da1 32 (by decide +kernel))))
        (@joinOK 15 15 16
          (singleOK 15 (apply_cert 30 229 52 0x735b039378c46cc04ba15450ceca1a6bac55ea3d1488833e2454912ce646510 0xa4c141fb214d8d49ad287199204c709dca7f2c329038eea99ce0e7bb6557b 0x4b5367950b95cc13bcb8c3eac902c1c96af78ddcf4a7cae6ed3e77178f753 30 (by decide +kernel)))
          (singleOK 16 (apply_cert 32 137 50 0x2828a7cddc607c3c9470138371b292946e47c6b715c1c93b7d4fc67670ece 0x6fa7c7d725b162fa96ff7f8ae591d7a5ccb0a620542393a42ba2fbfdf26 0x3e45654c5db236c0901baa3e635cc9a2ffce5ff68d8a01d3b99e2f97e4d 29 (by decide +kernel)))))
      (@joinOK 17 18 20
        (@joinOK 17 17 18
          (singleOK 17 (apply_cert 34 67 46 0x521260303afc94c34035affb6872110e1f42a631ac4209025dbf5f1 0x14cca8c516863fbb25fb487d726fb098fefb444658601c18bad435 0x6198ccf376cf62327b47ae7f6365de565393ef51dbef398cdcec0 27 (by decide +kernel)))
          (singleOK 18 (apply_cert 36 281 54 0x2266ef29ddb88073770509b00e018b6d8c52e95eeb5fbf55a17400c4ea3196e3ca4102d2b7c009 0x27b585dafdb3b0b119fc4bf55b0f9689c50b39c406f0f4c64790f2670e1b11d522062c3f9154 0x1642a77d1ec88ea1dbf37e4de37f301b36cba41ab84b8cce9f550f6b7c7a7f1514a602247436 31 (by decide +kernel))))
        (@joinOK 19 19 20
          (singleOK 19 (apply_cert 38 109 49 0x69b0006af69251b7e5d60246900885ed93c7459c7a38fd09eb6cb32930636e661f81 0x1ab9c9f30bce2c16a831218da4e44b69a0dc30bf22a52a23437c49789a31ed98e0f 0xee584784f139ede466a00f803a61047180b167ba4ca599783f0383e7a5a24b0ed3 29 (by decide +kernel)))
          (singleOK 20 (apply_cert 40 307 55 0x8067742ee1fce966dc86e4b69ac8f9a70fbf809b3c9403ebc883019503e3ec2b02e2a5218002f65d84586e4 0x883e7e2a1244076bff96d49be7f6522e438bab885abe92513bc637b73e6e47bbefe804eb7a50dd7c40b77 0x24ed7e398648f8875ac3a023667406009ffacceedc1710d50e728e6428f59f5cf2542ab449c78ba6290e5 32 (by decide +kernel)))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem blk21to39 : SpanOK 21 39 :=
  (@joinOK 21 30 39
    (@joinOK 21 25 30
      (@joinOK 21 23 25
        (@joinOK 21 22 23
          (@joinOK 21 21 22
            (singleOK 21 (apply_cert 42 17 39 0xda1722b9a2802473e590ae076cd9773d705f5ba49b20d 0xeca70aeeca3a76ebce5047e0fb6fa748b3f47a818d00 0xcf8d9782cf3a99170d9d0765a243c4109e2a09a0e31d 24 (by decide +kernel)))
            (singleOK 22 (apply_cert 44 71 47 0x7542bd07b9f5640043a978b60f98378818e1b4cd438d82f79804ffcb38d87c98843591b 0x22181abcb67ef30f355b8d0b34e01229095e95e2a5af70f9a19487d1645648dcbd9f2e 0x1307c628bf1944bdc283e7715bcc1a2119794144a1876ca15056bed178cd233ed4c9ff 28 (by decide +kernel))))
          (singleOK 23 (apply_cert 46 257 55 0x133ec96dde67f1c8d9dafb08d8e497b15fff8f8b65f448451841cdea7ed9046bc2866814cca1623a3828223a2d63fc080 0x1a42cbb953b71a8d0832ce847dbdfe176dca425535738b76781426a702f956c71b4575b5b61ae4b792f1f8b7ffb7f2f 0x11d1760310a5370500a9168567763782d8fe0be1f9388316d2246fb6f7c5539f432b290f2fb6d24465ff0806f84c3f0 32 (by decide +kernel))))
        (@joinOK 24 24 25
          (singleOK 24 (apply_cert 48 191 53 0x74ca5e9c6af6c062469b64b2acb4ff4691bb3b9e60efb300afdb8e048d97a6af68d32947188a1de981203239c817214 0xee1ad37df6e4cd24349ab4e246e91fbf9d921edc283fcfac82058cf7309545bc0efedd9809557851e72c372368c2e 0x5ae7233f9c396b8b694574421112289fe2b1f8a0768caa67cabbe9308080b477461f674815e2a62758ae9fde6588f 31 (by decide +kernel)))
          (singleOK 25 (apply_cert 50 29 43 0x181b1690eca815827b97a26ac70285cc290034c0f32537a15c615f581fea5d60 0x148869524ed400ce4f85c21edb1e937f0dc7954f16a0f4ecd6daa7e4eac4dff 0xb250c3c478331fa4895a4b72d13f87f2d995adfe1c2673d3d24b061ebb77d6 26 (by decide +kernel)))))
      (@joinOK 26 28 30
        (@joinOK 26 27 28
          (@joinOK 26 26 27
            (singleOK 26 (apply_cert 52 613 60 0x104541d8ea8b2822cd042ebd12e7a0b6c97a30b57253f94209748a17339cb40782f4b2b344236577ba3bb4e721884d199c44e48f6a96c71c746455fffbb061 0x7fd113d8fb399888af3b62a30d55465fa77f682d1ef5a3e4d3c48dacf9828a1b8f94e3e32f366aadbf519017c8af1ecb68cfa369b4907a777c6cce44750 0x4e2379b2c3764cb5e68cff1adb5dd2d531b58609d7a223e74db583008b450132bc90c32dd682ca69952ad514951140a042995a40ceea4480366d3a2472 34 (by decide +kernel)))
            (singleOK 27 (apply_cert 54 101 50 0x1cc7028e0f52aeb45f6e201cd5036151448f35202083d0f4510859584d379eb6234b15b5635ace6cc2977c75af4df3 0x507b5c4cf1af68d34347c832375144eada3fcfe61a6a496c82e200106d709beb7987ef6b34601f3900f7e42a3386 0x120863de47c9eec1104983f0afb144e7145c012a29494e4c223f857760bdd6e93cd2caceb16e2d69ca0b0bc73f0f 29 (by decide +kernel))))
          (singleOK 28 (apply_cert 56 127 52 0x2893793195b17426d2519af6cd8ff8a7ecdfd655db2b210c316dd4495799126cc7672347aff750a7972c47e90c36bf065e54df 0x9b9c52be3ff7b1e41cdc6fe37c23abd13d662083363aac110260851423cf264baeedbf7277590f1f9e2a233e3dbb7e5e6a92 0x3ceda8a219eec08b9206a77aac751cfc053dfa0e5d22e909865927a3a61431f32813b9dccdb3da586a2f6b83f4ef415ce48c 30 (by decide +kernel))))
        (@joinOK 29 29 30
          (singleOK 29 (apply_cert 58 11 38 0xba1c009de3f15762e09118775a6acf318eca25bf5a84b9c156fb 0x1ee3abe20b32ced8871d7133c4050e19ca603d98211e46f1f488 0xd713244b314611d0e17f3b68722c8d20b9abf0cf0625a85e693 23 (by decide +kernel)))
          (singleOK 30 (apply_cert 60 29 43 0x23a2f255013725b1ef0383307d6f64cd4102a460b311884ddaaf081cb177d1bb2579bf5117bd 0x18b9ae094fd1a00372626c49b095ee3424239f90e1222e68649815de733e0ec584b594e98ad 0xc32d1e1955bcc2f10692678340dee84cfa54afa5c751436643b02f3e6a9182863177bbe467 26 (by decide +kernel))))))
    (@joinOK 31 35 39
      (@joinOK 31 33 35
        (@joinOK 31 32 33
          (@joinOK 31 31 32
            (singleOK 31 (apply_cert 62 113 51 0x1651726d5bcec8c306f27b62b276e8b4c5e2ae300038a654bde45b6594b7fb1344f4058011d891f1c420bdf30d233858cf662b8cadd77d 0x392f5c69dafe1e07c58c39b0e0102ae7fc450da86bb9a8eb98f179a785adbaee939e98ccbee489638a11a25133807dafbe979e90f6b9 0x23e647b926c6fe3cbd4b9628bd01e4723804f9a142aa896d355ca0c537acf12411e118f27fdc803f2059f29d9d8f93eff860fed27883 30 (by decide +kernel)))
            (singleOK 32 (apply_cert 64 1327 66 0x19a1e2749aebee27b39f83bc50a76aff24bf8d0b19e676f58bb6443f2b8e0877e28ba1ba64dae405ea0aee5fdc193c8d3550da1b923f4d79d7f4149a8ab87077c50595aff002a9506387fcf020f7ddbf042b1069216f 0x56ee855b67306a0ecb43e5c3d947fca16f19611b2fe49c3514eb63658a455a572cf2313e346ec359d580e6a61e84d38d2f5f434971c2923f80f04eef460c5fcaac20e2c187572b024f356327bef68cefd3655f7fe 0x2e83fc483ed48944401e675d89ca29a80e012460fadf5fdf43809a31f348d830806d4cef3f440973f3257bae4fadcc3cd62a0de3b1cdb34dc4fa86871135bbbca7f557debd706099c376e662e4e4b7874cb3e4fce 37 (by decide +kernel))))
          (singleOK 33 (apply_cert 66 547 61 0x5992e8723b6ebb09f4251c4258058ef71497b93491fac067594460fe2889a8d039a239da85c534fb7f2615f81d67c78497cdbeb01d136b40c28e796b39f3d73eab0f8c3aca4c779a68d33f55976 0x344421d23b23a2de1ab9a1e130c64fb0e704203b44bf51f1e32764f624c6ab68dce4cfb7fe4d979fbe72d558febce3b0c03472d801c45e48b56f2bffffccc912a28497a56e34087e154c03b48 0x276ede824f6fcc26b034c9daa3989dd4c436811a607b5a4b7c93bcc8404e6becd010e5fe9f05f364fbd92d1be3a8fe0735bd891aee52f183568a9c10c8a85bbb615735fa75766aa1dd8ad2d0f 35 (by decide +kernel))))
        (@joinOK 34 34 35
          (singleOK 34 (apply_cert 68 7 36 0x1617688c0321baaac966f122bfd144bc2602541e190d2aed4d 0x603ae70a8a09504c335f43555236b1a3ae488b423979d2714 0x251b4708cf2441b84368aeebdfd26aa1c58948a5f3af2762f 22 (by decide +kernel)))
          (singleOK 35 (apply_cert 70 137 53 0x84593db27929de6455c172b693abfdc5b882833d0bf28728e98339204bb506e168e2445fead2dff0576fc12eb0f4945a86fb434a8fb8be6f6e753d2f44c28932 0x102536e7299a8e76eb413a51ae2727a8a6581d51784dce16cf12baf0e4b1b549e783a98d2647d163d69f921ed734d77284ba59ad272e016684dd6567bccf807 0xf058176c9c5135cbadb8fa6d8ea7641ce2a0eec684aecdc0751b0d4aff35ff35c4b155d6b8b5a97fd0d80bc2a2a3598d5ba4ee444f974a52b7be0646136a7e 31 (by decide +kernel)))))
      (@joinOK 36 37 39
        (@joinOK 36 36 37
          (singleOK 36 (apply_cert 72 53 48 0xe83cd6c954d20e814532c0144a762da778ad04593e1d09e712f6a0b5c05c061e28986be8297cf9f092778d7b4314be3d7d96abc967 0x7bf03a233d7214833ef2e6ba5d0339429cf8133ae4c937b961f88920107f9ee5a42647faa1f4495a44f02124ec0a3055ef155d0c1 0x1c701354c0792a83c3c7e7b4bef79e0c0cb9d1dab550436d34dbec3e7365c7c1ef53f9e5d19542e1fff23ccc30816b8f07d9bd3c 28 (by decide +kernel)))
          (singleOK 37 (apply_cert 74 487 60 0x5b14b3787e04772cb60cc29d340e0e39134465e1e58609ebc2ee3b7e99cc58de571b5a5313bab047192f977d35505fb7c20431457996b93e2eb201e6433d170ddce80eb6a1afd8395d76020a05d9b08e464ea6ced3 0x3ec5ac0b2591fb7e5ff2b2b1d77b601f9b26d23f598be0c962a0768dce5bfe96a65a6f69fc50cda0e9f136fdc52d2eea684a334aa1b791db6048f1bc113f6e1fab4c27b98f777a3cb448632ca4e8b0e710a766ee 0x1daa83af7a71fd2be4a6d6dc7675f8363369a1ecb5f167291a645e695483221fd126721cf4c7f79bfdb9acf58f045d24afc5cc7075e48954d09b972b59e6b75db5a976e02bff721b868737452a73a4aae14f844 35 (by decide +kernel))))
        (@joinOK 38 38 39
          (singleOK 38 (apply_cert 76 859 64 0x12b91635e1ef894e782111c2454c6f0864d9c8437d64a20224d8f4bea55aa6941aba205438814e0bc2cef19bda187010329bbe269752d366e75931e64fd531eafecb10be44bf2e943e2baf74228bc9a2abf2c5459f58b3f1b609bd672d09665 0x696a3e1b9933e77b56e091e3bb3ac23f1a0a64c8b54576810e7cdc9bcbc6eb4d3f50227306d57ffd3bcef047e099f66c29b824909df727cccc3d1d860c843284dc859cfc85b0d01de4bf7ae5590345d44693e4dc37538e30f09305902bb8 0x47f32cf5dc2b213ebedb451f1f6483462dd2b51b7d65a0030fa28689092d0be93bb06807a96eb45391573a94c489867e1428ebb21227dd59bbb2babac3346e94a48d71b21898848a0602a7ab5d845ff32f823c47a8df65ed15b354acae07 37 (by decide +kernel)))
          (singleOK 39 (apply_cert 78 89 51 0x427e5bd9677aa4c9e1cdf59ec9a071378a3b58d3e7f0cee1d65f0f03e63b6f583a4ffdfd4bd9fd9624769eb42196003dd85972a42eab75d9f1c8ea36872a1cf878 0x154a825b4db607eca0bbea6c566c6b327cda0ab692d7f0db877e8182bacc545b43d31f54ea948cd6e6b712256e3fad902cabd41dbfcb0af9bb3e121fe907b9604 0xab1f4caf0ba1c487b0d8e76b4a94bcd2d6af4f31736f25d486f8186978650637176b627b118746b53eccbabee60c83961838abc948bc2bf5b75edb00a9986860 30 (by decide +kernel)))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem blk40to58 : SpanOK 40 58 :=
  (@joinOK 40 49 58
    (@joinOK 40 44 49
      (@joinOK 40 42 44
        (@joinOK 40 41 42
          (@joinOK 40 40 41
            (singleOK 40 (apply_cert 80 311 58 0x81e00509c0b80ca7807f1329040f1143ec3bb9660cc2f2ba022dd214c7e601fe3282ea9e849cfc6c9c2611833a37cd77e60550283ab7ddf5e0e859d990b3a1117bd577f95f85bc5d119cf4d7478eb9ebc9662bed58 0xa30551b9e130c3e6bb9ece4e14276986a2466609fa8774782218eacfb490b6e03e60451a4765b8c3b7b1b072d003e4f4a3ed7a9878937e6249fddce9bcdb494588071d0fabea935eabf8864dafc3c225e5bed82c 0x258187021dbc350bc33f38ce431168aaaf72cdbb2c03b1a08ba38a6b13ed76c6c8b47a130ab1cec6bbc3d80e241153f54267c840d22e0e9baf124affbd9944fbd6da469cbab9621ae0a63d1ae65a933967c95063 34 (by decide +kernel)))
            (singleOK 41 (apply_cert 82 1471 67 0xee310a88ad33ebb7d05088888a54b0d1dc930ee20f56bab3cc74ebb4c9e6f67fd483cca49f3979bbc85b2a68b5372be96c7b25c2519fdfaf6795fa4673216ecce400bf7f7f5b3f27e3c964a19a2344521e3c14c7efc91b0c5a442feb178ea00028e4da7374009a372fe2cbecb31e6 0x2e294a0e0ab3f8e40052030048de3ba9266dd5392f1c5d35401d20f2bd0e140a3155c7c794bcba22025a60f0d80e6579882dd63e5d53c6b5ebe5a400aea0fb57b9381577dc756c0efb0dc6a8c30f7c4f09be55a4c2fdbed2ce35fa30377a840bb0e5907784dd6cc904293891c4d 0x8f529c48c3bd8fa5258fbcd8713503356282befcc7fd1b75f9cbfa0d16b1ef145af004436766f1e4627d228f9921ac1ec5b047b7c06e444061feeb2f55ce065b82bbb20bf0b25e891746d775c7a165fadbb9d3c38239ad9c98f0616cf8331f4ba8453d9b5a3c631f15ff46d89d 38 (by decide +kernel))))
          (singleOK 42 (apply_cert 84 97 52 0xc0886cc7656f48c15f5bbdab59192a7f681b98aa13047b07e0c1a670bd22d83ec318a774dc224d354f6c204c58fe7dddec875ae45ef7dca515ab71cd3ff2b37ee635cac52811f2 0x381419b2688ad13731664630010068e4c255fc8ed56529e80e03a6cec20bd55a25a54764aff84a9abcf220f8088a5dfe858a3e2797e4cdad1be2b76a1273a3a30cb6e83f062a1 0x156ef6d1b0990b6798d02c091988d2000e1e159a9008709b14374d6c148a7d3de4a60c3a8d73689560f7fa2cf78a663c4f4a4d4d3aedaba8b87042091b98718306e90a5d6c44c 31 (by decide +kernel))))
        (@joinOK 43 43 44
          (singleOK 43 (apply_cert 86 751 64 0x18d1cf8ecc15b7447cb18d95aa4b55e3e9c5dc1fcb247f1818986a14fe4d5243734345ce8dffbb05b62e4a66513058069f98e9ea3638c162c3e1cf63d3d51a8be9ad7e13034842cfc5e5032dda58d82982d27e8ea224d358991490d146e0579cb742f3c319a39b3af5c 0xa6f4b5e90a894299986f730f4e6c9b50c5d47b1bd53a3f1e7948b21b3fac6a8a7adb2e98722f49475d71c04146abe5a270b0f4200c7b61a96a8f20784312f31382683bfbc9b61e0c848094765508b2e60d7f861a78dd99a114159567d6109499d001169556973860 0x832dc6e195adb09ea094508a563ff2374deb71f519bfa35ede7b78ea9443e11a50c95a094367809afea51078e663870411a091015514702cc5efd9f0a87e35c81afd20d5bc4d1f90dbbd559ce9e344179f3fcedb947256d104e6fd29afc84ad8d0c9a1b1d24063d9 36 (by decide +kernel)))
          (singleOK 44 (apply_cert 88 211 56 0x7740cd10b9d1ace18f99ef4bddd74b97f2fffc68c3d9e71cf0ca5d55f19bc184e7518f605344d2ee994f2549ce23962a7fbde0a8e7b14ab425b376dd0d6957051aca1ec7d322126b469af3207101ad175664a6113043bd 0x10b994d41b4cdb65f6b937a8ae122d6d4f04b15c63e27f8bf3a7ab0e0ed7a008095f91f45ad31872722d35f88936f4f39e5079d019b87a1caf02dfa1d0baed1910a20325698b9ffd61c314ef46d56290ef1cb47522afd 0x3bce8c65c83a81f2a16b19b075f606609be9ca18d50d10df44f4969a0442b2542463966092eb51e53f9c39c6071af8468d0ead94903688ba15989db1014a45936aaef465cdc694eaed37732217d5625c492e6aa2f7ee 33 (by decide +kernel)))))
      (@joinOK 45 47 49
        (@joinOK 45 46 47
          (@joinOK 45 45 46
            (singleOK 45 (apply_cert 90 601 63 0x269a9c8c6022ae2dedd599d457d24b5f63ae5970291375c62f7227d6c3eaa55d3e6ba76e5673ab7981fcdb64bbf1532fe0ed512858a2bc7dfec7280c21b32c13a107a2e71481ee0f1472da310db06bbe331fdfe69a5a23c7b125cc387cb79a4b69c540d142758b45d39bd 0x1577e7f7e8b00f090ea3feaf1d0435047dd5972eaf242f43d9f0b3116f509bdbb37914209627554fbbc60b765e400729c72875c8ba6c3b5b46f5758cb3c43638418fcbfdf61c0dfbc25003bfa66cb04fa8a74bf1faba25ffaae769df18c47140f56dcced5db5c700d52 0xe820a4acd1b6b3ec0583a876bd7340191c7f5087113421cbe6b4fee916ba16c29dcfff5cf3870f7a0f2fac1ac5b5025362355d5349bb359ed3c30bf21384f22503c6d752572ff55e2612286fd94abf259ee2eb392d302c5d48b69d1a5408a8edc8b2ce3c1b2b5295d8 36 (by decide +kernel)))
            (singleOK 46 (apply_cert 92 283 58 0x305f9838424fbbbec9d17b8eebc34578f2eccb0069818ccbac514e9b96993f0b4a2e88256a85652e90b831ddb5b87d75bc1fe7294d81ab81ab260fdb3c786ffb9e2d736026718b59e9e8d1b7e601f9360a920a8bb776f0d9a71f8366de564e79 0x48a08103130fe20d56d0cac2adc4f5285bbb17bc20294a0aaf6fea1c8fddae8e2805f44c289a194385e2412e7f6ae3ae5c32414f35ec8cd9127df8f8e787322a699f85131b7c7338794b7789fc3dfe736e6d5eb56d7e4c70807c8acef8e7f3 0xfc857efdef548ce6c6a8941fd31a5424df8d4d6c05a5eeff2d3f79d5096ef652d6a689c754eab69a2d7d5fc433955bd6e4b97de2e91d7f554bb581245c5befb6ea62f770c00f94a7143ff28039f2be397a078221de0bf70e504a6a1587da0 34 (by decide +kernel))))
          (singleOK 47 (apply_cert 94 101 52 0x91ad7650aecc78014ffcb930491a1fe773bc73bab634514146a0538ab3ff9ca49762aa0a25082187bcfea42ef7446145821321e7fa0e590e9f5feec322b6b05ed67c973c6d3128f4f96a07846f197670 0x2b9cc4427877a01fc051ca37dacaabf27e1f55b597b54276d6ad124a1198236e347368121e7702af81834e1c65067efb1121ba4024a111e565941ac422b5d1d9f4b694e09dac4e9ee5dc91f2c5a73f7 0xd2f1c670f722a43b2b7178bc35cc93010f7cb70bebd2fe7e0c7594da5c95675fea6e4036a84f7edd988e714166960f37ed0485eacbc0eb96da70ce50ca0ec5dfc7d49faa8e6d45a2785134fd4cad1 31 (by decide +kernel))))
        (@joinOK 48 48 49
          (singleOK 48 (apply_cert 96 197 56 0x7c95ce465a972c79129434b7c11f73d6414372ad7f033ae22fe78b908d9e871cb7b64240d1a1dfdcdbfd3dfcf51ab9da749bdfbdbb941e0ced6feb7a56c69405d09ab2aebf9cdd0473540baeca2ff31e4211a4ab7bc9f783d13c3aa889f 0x141de1cd02d65ef8fe17dd7580416ce0160bd7b801226ae99bd74d234db296b3f79a2a711c112437595bddb72792ce9b2e7dff069599d3ebd62df044e7dd10276f0111c47ca89eafb0df4dd9f3dbaa6d2b8d506edd4deccdcaaead5180 0x58029e223bfe0b5db4354fe92cd61af103acbcfe6abc38dc6506ce9e592100550015a3ef25491c951820595365435e771ec98b718742d3473ff3c837e45b82ee4735097195da50db91b8b098d73554043a8de1a79f28b46a3c57428eb 33 (by decide +kernel)))
          (singleOK 49 (apply_cert 98 683 64 0x2f97d21baec89831a086202356f3ae39b7738e2b6afb047696c6c8d72021390895426b485d88a06fa196710675adc28d9f2da01991bde922659d4b3e99a2b8db5a671f7cf031b7f48c5a028cf9c8e0a85dd42c8423d3c8a758c557199f8f18347199cb9bda75f19001325429e663492615cb911c294a 0x170af0159b2cb2c9a99360be0514b3fdd3b68670bea63f0d30e047be9a6ce3a2ef4c4121869c0c0e97fcd23bb9756ea0a64a796f8b3f6e18c16c8f9fb8f8835f0a5e7a51d8f8559e7fbbc4e68c0bee8621a4ad199a956c84c85f8e234dbd2ee25b1b1e6e1e2e69b22d8c595ca7bc29b443ef573491 0x105605eb745bb57c0e59dd89f3e290b3c7fb446139641bcb3fab6f594ac5383698aad6e11a997d12e57b94212f6750c484fceda175eb89ef198956efaf2f75ae9ab61e771335993b60666fdf16226e453e5ab3de5ad101d12b90e3dce7704dcb74acc0c968279e79d215338ce359002787d73fdf70 37 (by decide +kernel))))))
    (@joinOK 50 54 58
      (@joinOK 50 52 54
        (@joinOK 50 51 52
          (@joinOK 50 50 51
            (singleOK 50 (apply_cert 100 211 57 0xbba421ac53a1e7c81ae80c3dc04e17f6e43da507eb26d54ffc093843dab1a5c55810327df470949391045344e8f03fb0837896a2a62589879f2519a3a967fb68d0875e75db1e5750f43912e629e13034e51a5deb53978f733252bea8a76b21014fae0 0x1be5713c99cfcce4bb869a7c05a2f77637a109ab7caf18c2c8e8ca97c49de02d9c51e231636f745ac825f7a13fe37718732a4dec6343566937c8e0e40b3c8ac142b4ad5df23f7f54ecfe6a7bb53d2fc790fd4c855089963c126072fcae8c8476dbef 0xe210be504d66a4098838a043312e9dc3062451374122f135d3de76c2684cc92271ae5b7e2bdf5bd32bdbb08bd1833107bd047a5f3f063ab5ea235a8ca8135cdc48e168c18075de29fc43e11a625e33c2f441c31f3308e57468d2776c4030abc6d98 33 (by decide +kernel)))
            (singleOK 51 (apply_cert 102 73 51 0xd58c7ebab3573bdaa724bf66c79519b08b971a19e704dbe3f976bc5bf82660ff505e61d41e4d2524db3c63dab7c6ad0339f81233dd182342fb2a81f09a2dfb8166ed844d66db6b60a0c74cbca4e4bb928 0x557bdaef1459288e0a63e9406afaf7a79896258c4970231a137f5be7531e3956ab993ff28d710a48dc7c928d9ff1c491ac62c30b3cf0e0f9720489598b8b7210760d443ad061370de8722ac9c4a35779 0x10f0140f97b250213c0c226a8d4e3e3a5e3c57d862b4877be90c9bf21cb4350c297d5a5fe8a3b5aa2d836a96617c36c1322e348554a8131b1d5e1122e7f01fa1ac7cc1c114e42a676c9b5062505fd535 30 (by decide +kernel))))
          (singleOK 52 (apply_cert 104 743 64 0x7b1b26639d3686d39004646bf7383212e305a8795726302cadd765b193592f6160687984fb3481800273100ed4b7e4406f13f0709f638c6bc14aaa7fa38b16d4fad12e8f6f0c86018e65a5d56d7b0f8c9184d7b72cc35bd0942ddec6e13821081b3a86d7689fbd0e756be999ec1eaf297ec2fdcb071aed2a8d0de49a27403 0x367ffac2e0b56e6d5382114617c96f571dd1339dce14963103598c4b2b1194ca8b299e7af785178d96b7fb78bd5c11bdc0299ce44f16b26bdbbf787a8c84a97dd79dcd11643668d40efce22edac79b1505bf3318928931cc13a38fbc94da90f7cb341c4f7ef05a18e6a90cc7f1d203d52708cca5100a377cf368f53cd4e 0xdd93d844d4e6f6d34a12c37ff6f328ba50c5092549c360e48db9aca56885054c59ec1ad2b0f773fa706c2915a0aa379c5a5227777fc19e45957e6c81491ea152286633c7828b6fa2fc028b8fa5beabd92d9a5f4ccae0b33b76f1e659eac4dac543dfe005a493d135880df09c2067ab167fad0c56d7214a472571b8997 37 (by decide +kernel))))
        (@joinOK 53 53 54
          (singleOK 53 (apply_cert 106 499 62 0xfe6de0a41c8796dd6dad7b6a851eebb1a256721eabc90e79c7df3149ea845cd168d6053e925354f99db327a79b2986fa6971f5861cc469b39f2e4c32af65454a20a171660fcd30ba68ae8997a6d4a3daeafa04a51af776bd6d2f669bc142cd6bec7b3ead8379fbd069e32a185eee48cb1291c330bddb3a702e 0xbad90e5284b240da3f3d9b66806274ca6b4416a87f615b3a8cf984980fddda0bf075d5b0470a3e9b5c054bb4f582ff2a32e305310309917df2f3095282894c675d0be4d4550386c6e25333755d0eb85bce74f5310a5d92e985df6ed46f2bfd28db40d912ea64fdfa1c97ac54e892fba4687730b0779c2c7a 0x5c3cbead9d87420e88aec5ee9dcb6f941e553906b143a67eb5385c1275e8ecf0069e1c97ccf9c6ad209c46e331b19e81b977e7e2e7f13488337ec3e990fb56787a8f6c7adcda158371649fb5e418e11f91b6fd0ebd58309efef1881366a34b788711844ae22070dacb74140b25e85a68eec3ca80bf6faf5 36 (by decide +kernel)))
          (singleOK 54 (apply_cert 108 1657 69 0x14cd2b3b92200ee63806fa1bcf7e1bb02b4e0a2ecc8a91353f69c55afbd58a881169ed80bf1c8c617fc73b4e6fea7bec6c2c456fcced77581577d4c4518ff5b9fefeccf935d84495a7c3a79cbe24130995cdbe4d76b3c945dfcd98c6195d2acab1c3676de9b9619e72abea8b91d2b84ed72485d7b02fbdebb9a9e2ab43638c5f6bfd3bcb7e386773359f1df7e24a7d850416acc 0x3a38e9a828c12e5b98b3bbf1c8cdd591def079926015561678c0e8915ca94f1ea449b999408f93c0d01cc43f7499749722a157679a63eeb7ebc4bb163b755929194102469c9b1afcee19d5dc5c1a514eafe5d2301d61a57d46b68d2b929bdbe486936e35694df9c7c0298df2d8dff80607980fc5cf70111b68894afa42d560268e023e84127cfe5d653f01f57ed1df756382 0x288e362277ce47196c1fecaeb2090c6f4a40954d91b8e4ae48fcf3d9c099b13122da9663ae4ad89c2dbea34469033fc68513d92abda5993799d7035e7e9591e80498f0da0b880b428c6ebddeef69dbb5070052527218b986cf1a3fe1442904d3666676ed2603cfb45e8b919c050b20f49f5a8606c79e2546e28cb25396683963197322fc3cd6fb1dd1b63c56c84627683c9d 39 (by decide +kernel)))))
      (@joinOK 55 56 58
        (@joinOK 55 55 56
          (singleOK 55 (apply_cert 110 521 63 0x70853f01e22ae7bb5c3e31d823c315efcfff5f4c67f2e147c7a025054f3126b8334c86a48b0fec29846ca2ae9966c834f19f1658414f8c40bfcab6ce530afb185a50eed1451dcba29fda26f53abc5527606e79402434ccfea7bf8e2756501e5b22f09c9a250afcba560e64e0eec997d6ff3e594197137e57fcf400f37380d 0x4ef38bbad7cb8118979782f758d90df37567c5163c2230d4a96e9f8f920ef9314964a2f1cce04ba8f446a2a6350183beaa85de225bd0108a059616a20eded79166d6ad4eebbb06e5bde0cb58b341214402cbb2d63e2de56bb609346c9e6c6dc6fa1e1fa87cd9733c2f8f8516f35ba0986e19b02560b61472b6a63d18500 0x26c8a92a35049b6c68d161e1cac47892bfd5c48a1b4744654c8f2a7dd62387a20d0f00ca0790bdd87f922701c23a919afe14d99c38cef3051f76c564121104ae916b9e35cab1b4180f8d964a885b1731f485bf3607c83da9d247b0e7e74c309f3a40096a3003f3a5049848ab3554680018a2079b7d918f8a5101a87b995 36 (by decide +kernel)))
          (singleOK 56 (apply_cert 112 151 55 0x2415fe31990d5a6ef1cefb51789e1f87046bd829be2d0642370e4b3a802ee31aec95be7e65fba465600a162ca23cd9201f11a80df0c83be96ea9cea6030523759d17229ddfd15b4934b1067a5dfd7a3505331583fa5d2256fcc8898e18bc64a195e41825b5a029e 0x5c3adc2b1adafea798fd8e3f3a7e25f60f26579b958eb7829441d4961888fb600fdfaad5a2d618518fb2b7ad9d9db51803227bd85ed7c8c12f3de588c313b9c873d7ab45e51f3ce695c85f2e89b8fd81e0c79c1ceab35e60ac3eba8ea47dd16c5ef783c07c173 0x34dde5b1effd813cc8233ba80b0d8823466f724d2fd7187f5363b316582fa578117a7456d7655be4bbbf979479f6583d818022075de14da0d07fa54f058df973cab860c719cd4b89f399aacb4323c5dd6a6d704ef730cf111522e94738df54ad3352ecd4c891b 33 (by decide +kernel))))
        (@joinOK 57 57 58
          (singleOK 57 (apply_cert 114 463 62 0x8f53c4525e5ea1a6389a787dbe0cbf4450bcc8ceb8b2b178ff2a929a632f7bc8f30294859320951828fbbffa4bc9293e1b40eb5c3d2bfc463fb3928f7cc236728f6ab0304432e37b0f5414704114f0efb38ada3c40cfa24659f8eab71561141c6acd66b0672c8a276857fb54d051bb389fa869b18738449bc949be97b137ce47b 0x76bfced0f7b16b29a486480a8f4c99cb58f79a7d7596c0c2e016bc5f44cc2a5aabe2847c1157597cf61122fd2a8d97ed62bfaf624aa0bd1803da5b00cc99bcfb00516f3f2d1ff16fe169f838e08bb124004418b1dd3b029394e34dcff3c370faa9cf479282be03e30be5f8f358c798124eb3488b110fefe962d1b7b82d43a9f 0xb5b8e9e20797a004ab2dfb2657923e7e379387203a4bf12304a0eca1e00b80a4de1a6bfa6a8f44994a1a03f5fb1db6cbc3ec5e7b62590684ff55f3952163e38ab24696cfdc92e2b8a63433a319dddc551d36522ffae0e6f23517b06f598d6bb9292fcef1a05d9b8389daa393d8dbfb9f80e536091c4fee3ab46944666e520e 36 (by decide +kernel)))
          (singleOK 58 (apply_cert 116 1831 70 0x7a2439611377df3d5c8efdb443da64248e27ce81a6f777232c7e368ee2cdb5fd65a2d75dfe014c6b45864827a54e34bff65bece93f83dc3a66376b6f59cdd55d48ff727d7a8bee2d29b846d026e9b6d29d22eded78f162ea2adb0f6da32cf5909339f979fcbe496a2a5dbc6ad964ff48fd3d3ea54bb51e2093652d53e69f80a5151dc0181968e1ed6579756e248b0d3adb1609f955aefc9d93b954a40e3b33d7 0x1345352dc852d6471c87ad13e6bffc65354415f0f05e45ce2534352d3c516e2ad2119b1ceeb95db6cd28bcfe3e40f8d178be21128acde0515c9ca66b930b1b3bff1e3429021e1118409bfa92a50b30a54259e2fb997901ae501faed3e25d5d04de869683ebca46a0e3dbbce15bf588f8548e348043ccfa21c5068722243b8718d74322b07ea307f0eade13f14a1ee941415345269e55bca5db5c87e11e0451 0x5f1850661109a79981dfa18fd7829af3174925f8472ed1a82b994b8e544618fdf1a8c33dfb9e9c7d3ca86f3f21cf0d33248c93ad15109971579b629e44232fe769c2900a402d4d37745807a290cb622d5bfcf0b6e4c51daa080e3279211ce811fc56fe9023d24a8a6b7cfc04b7e525027703f25346eae9abeede61862cf9bc47107110defd4d45cac443338beb4ac3e78b8503ad61b6c3673768264dad005 40 (by decide +kernel)))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem blk59to77 : SpanOK 59 77 :=
  (@joinOK 59 68 77
    (@joinOK 59 63 68
      (@joinOK 59 61 63
        (@joinOK 59 60 61
          (@joinOK 59 59 60
            (singleOK 59 (apply_cert 118 233 58 0xcf671a45d4281cb3cce9ac9a770e2801b19460dc3871bd7bddcd6d8db87468a9d698e4ecdc0915d94349d20b3173249a2db179731f8424d132f2035c75ca6616640309e80990474febee8fc2fabd1018bbbf726c2fd7c12894c478d4e0c0edd4426ca6989ad6fc2c4e0f859a2d2dabc4f3945ee8cd39 0xe9ce7d3987bd2a032d08d439a92872672a7bc4d2d8caad5a0fc5e5dfb2d67a0f1cf7cb248bdba71baf4179504ddc7d1f556c3609a2653f668f1cd6715a5b59e3c0fb27fcc2c0cb6ade038739bf7cbca1b467b821ba6a42c1764577e713dc7ac976402070faf3a7cf552bfd78cbea6d5dfed5ba1c45 0xc56a776920d02b1a7e251fc6a5096d672f62e4e6673d3f316935104b18c80d6c16d79c5b27ec3d5c26c5dc513eed94621ac77280f2b8ce6042bcea6f4dae2021cde173f4a3e13a4e9c3c9341fe8e1e593fc76e49bfae73ae19c37a16fea1625a3edb5dd1e2f2f158df9ac4c67ec3bc962aae63fb6d 34 (by decide +kernel)))
            (singleOK 60 (apply_cert 120 907 66 0x63ff0701582c1ede22475293c2994a96cbf1af2dada6376406fd88bbca6cf30d897b8257d582dac34d053f70f862ee3dd3597db6c061ed9e1242581fc1392f70adca36e2d6e79fa82396b4a6fb78099898fcfe176b7e56d2bd2ae406596c242d616f1eb0208c123f2aafc733fd561a98ac4b6ef6663e1bfb41c156b332d2a42a5bbe57db1c7593cab5b5355637b77f4be78cf89495a6 0x23cce9662864321a4d7708f176444792773e6486c8c55bfd20fe34ec4dfdddfabb920db012dc99bb4ba42297a6e2630bdfcaf5041bedf3e8056624e86520c6871d556b5d59a3c174c31519160c5c5775f5f4204b0bc701ebe51b2a50bd804ae8de201d866c74f080bb03902547750e3bbef4550751a8543a44f859ff022524cc6469ea7b73a4df7add29cdfed5c72669f35d1e9f10 0x1817e6172c22c8ca360b3d20f37fb56745fa5d3b1a610605b374199f8ee192bace250716668896471aafdf16792c64b6d2f00b5917464cb8b50d21f3bb1607f7dba76faa465beed2d835dd428368bc283d49c9eb624804729a868fae423db8c8e2768d9723b2f130cde92d5c49348bbd019a40681902d923a4667ff79142bf6b5cdf807a67011e425c34ab4447ae80b47be1eac109 38 (by decide +kernel))))
          (singleOK 61 (apply_cert 122 757 65 0x3df59c923bab3b50558c71c8142f5ba2cfee62dfc409ab3e9142f7ed27b16ef7b66ad16ebf1476fcedcc9e73eec7e70d13fada3a9d0b3abd64de3d3adea753f177192f4b1b7b7911e2d1017d3f44a7c33736ef4d4525613b84ccff4e23339d704cb8c6dfb98c0bbb7e65c4ce60d99db1bfd1884ad5058fc59b5b0db13ae85011701840c0c4c84f5308c2a3446716d4d31a5ba40c1 0x1bced27847f7e79bb4e4cd436925567ec8228754522d5b87290a0e31263eca9fb23c168287b27878f21874c37ea88bd909d76e7a7b069c19d407c67a70fbd37eb1e7f0557845d979609f335e2bf359ea6fec30a0c1fc73be684277b02a580126ac94f46baa9263616d7f5333445f8a13830456c02e4cd3ea9dfdd17a8d1cefb1f2d518cf58f231917f7622a862736ab03f48fbb 0xe2c662a608dcb5b3f4dd7df40de911e3d7f6e43900e88e961e57cf37e92776d9c30240baf01a0bc8c379c3700cb8408d7a4de59cecce831e3701284fb09e2a1fcf1101a398dd2fc8d94ffe8f0013cd47f290b4b127fc139b45bfde717eff4042889b11637f14ee9c10b46b5b3588162dbed5607c545c7905a0aec2c1a37d2a433d0adfb2f87963eda6c0a1e983d6b03ecc9f71 38 (by decide +kernel))))
        (@joinOK 62 62 63
          (singleOK 62 (apply_cert 124 3719 74 0x5749cdad22a205f4a6720216a0f3913e3158c36f8ce48c35d4d3ca820e7327894a7dd87b090b4307e9aeb75cf6007e7e09bebbd62fc233decf225b17569cc722eda05b87aef1ae83944bf0ab8a132df29c1bac13ff1dfe5271393e0e1326ee05b75a746fc2aa6e77cd9a5349a38f817b1246fdcc99adc7a496e573d43775a7f23d22c4d07b8f0df20bcffc5f7f0ca1e810e167509c996b6cdb548e48fda1ffea97ee1136c131e98c5f651cff6b6f27b11fedbe4e06f780cf0c61da 0x66a3d9973af45a3ebe343b8dd05cd52adf92718843c3bbfad5188018eaff670b3f55db43d3b15ec1469e21c9e848b0d54aa6f40d02ed029a4bf374ee1dc1ed6d1ac368f9b8b83cfa457e06c888188b3f760379cc88e7a58bdfbef3c4f3bb11941636b820cfc16ea20e8ab68dbf3d2afecaecc3848d530ea9f81fbceaccc0bb88ecfbd53e2c0dfa8fd1f29042a9674de18a8ad36bba5a6eccf4e427c84207a755c113dd1961ae4b30508a782156609b56a615920c136d6ea9564 0x2d7ba3624bfa5430dddd4d80f409718b6170bda56de351284488bec1141a5ee2aa1bbfe5f87532732e57434ec975419bc5bd6c15567cf1fc2369c7990ff791f462c19496c3a11ca44b1129b4aec3fa7b491a4ec6a1439d696ba963be0ca71726eb6dea262ab67b60693a2565853d91849c379e1543ef67f26de15b9065a0dba7c2002ddb25fea194da1a0b86e1190b668f15e93d71620ac60630dd89dde3cdf36645e4a9b96efb7f2ce62c09fdcb9e65c30be3ab74993a542a4 42 (by decide +kernel)))
          (singleOK 63 (apply_cert 126 211 58 0x13a23ef1fc39e155706550c9160fd3d12d22168d269b36fbf974ea2d589de5a51234bdb7084f4f4b7f9682aa657017305bad85c42754f9aa62a42e42a77944a32b62f7f090c26950d7cfe71a175d661b7019c489af9fa6058b79c64796a3d9253ac44cb84be07ee36b9d959d15dfc0582d61a417c29fb91e2ce6f65d 0x1cd6e99e740e8d973ff0aa003d29236a42cf5a9901c412d7c1fb231c1a45eb6c81540ad370ebe321f861d53bd5eb6d72ac920539b9d2c7c77c1bddc0685b2303ff73891a4e9fbe11eebf6129e1ac514b0ac69669d4cc33e4af33bd98b2a4faa02bc6bd64442f50e2924c01591525e3496858f89a55920a0a4d61c9 0xae8b2cded5fc6a6d19d904b24617719c9b83e1d0a26ff1d1071cf3da6c3de6fc4f47c43bbaa92e0a6d10cba9efa610fad3283e382b4ca8bc3c76b7cb41f2d206b82d5349e6fd0c91cee1efca056570f334144eedeca678870c2ec60c6bed36c7d2ff3abf39ca1d0fdf95db4ee2ace08c8a0c010d3f804a90c012a 34 (by decide +kernel)))))
      (@joinOK 64 66 68
        (@joinOK 64 65 66
          (@joinOK 64 64 65
            (singleOK 64 (apply_cert 128 991 67 0x39e447e08fcaaecd1a7a1e2202ffebdebe6b8a7f07405164167d7a53303fccce46902a9421ed36d4946ece7a8d6a3b0fc3c728ef1eacb5a8c85cdd572ccbbb7e76e3b08b4374592d180e8a62013b2d4cdf7560d36b9631427c9179bf72a01e073693788c713501f43fa724a197709fc54749ee5d69492db389cce7c86c6512ef25cb59254c88bbcade8951121068714b876b84eb4fcd27c4be365c15cf74227be520 0x12ddfba2e8c9ae485f8deba0df3d1c8be9bc6f94382f128b0b818d6cd89195640e2764ac2b93b740c00921607fa00d2b367e58fef28aa924ccc59cf64327a6b88d28330fa99601a8aa7c14e78c00accedb7bf5816ff488b696f1f30c1f37574131709bd96e4050d8d3809a202b738d2cdfc8561e7d89fcdcc112962bbe2be28bee7ec8d60a54fe8b638739f0eb224180590d252a6e110448ac0d5354f830222a7d 0xdd6c362a41f7449616b1231a140a894df79fede88f9b277a6f512f0359a634aeeafe2c0f22fa2efa2613bfc7dc223cc8c57e849ebf7c9602b065921bc4b15058fc472381baa5fd6007b97b3620bedc89146d141fccbc24fbfc136ad39b4b2be1351b4e18c9e90face1e91fedfe79e1dbeb878f29835d9be97b30e034f548398f3571e88a46621e2ea33a07c04b0c214448035f7ed932932dd5f771450e107411f 38 (by decide +kernel)))
            (singleOK 65 (apply_cert 130 173 57 0x294425cf52ef384695034f8d20080a270c08d77479aa087b4dba0cbcbdf923d19a0f1927c32a2f895dae72f15178007de0a79b935f9802fcf1cf0e04e5d659dc33f452e10abe8e31b938deb2fa332251e3d2a1e63096546354145a13e7fa0fc37063e523d87ba69f35fee16b111eba7e1297829af909dad7983563 0x5cca5897f0ee539a5297c90e13826dc2bbddb629831862eaf55e9a3999f22dce2e3f19fbdf92d96ed8a8aea6be4c8ee70a29c21e9db7dc26ad382088135079aa0521fe60c151daec8cb229fefbc92c780d69ff42f79139f044eda6f8083a293a8cf62089085dcebf30d3f108d0c7f7d1d8c73f8a8f04e242d657 0x1e6c98eea1862f3ecd72654bd423f6233ec78f01f0af87c8bb997d6baede52c70fe9b0d55d881f15b014fc49d3b07c83a76d7454bb587b478f8853dc98ad1837fe3e1790eb3d291258141ae666919aec371dc5165f055efcb0941f401ae2d85936574795e088d7294f36ef631654a6affb73566684918b8298a9 33 (by decide +kernel))))
          (singleOK 66 (apply_cert 132 1693 70 0x24b772dd66ba470ecb8729b5da695fbb46078ca01d5602500980ec1e018efdd2aeb2d2e99df006b294d6025039e830950728beaf65d44195e253db974f1f9685c0fb98968be3b2aa9777975ffe2ba1e0dd296226384801f6f927b61ea7ed12090115d1d6c2abff3816096afaad7e6d2160d06269accc58abb0ee5c0afa1d934b2a07dc2fd8b3f5eca43ffdbfeaba511f7c66b5754c36de42557120cd8bd6b9777de3f7a885a4dfa270b76cbec6e929700d5a5259 0x66dc5f160ace045ff8316de3004a199d5cc3d564741a007fb02cb91859c23e3b96e8c5dd23a0c2a5162e4ab02debc9e4a63f0923607ab15711e851e44df6d79194b55de4da258bdbc6bf7e3fe00042a56ae968ffd7221d0a1049502715e7e367cc6873f5b2340a37a887ad15de43e32e5dcc1a57a160672dda93795e2c9a1f5910cb22c3bbe9bc64a7b7faca70f8dc29b23fc2323212f6666a5090b814e9031a702da9380ce7f651aaefb2219ad648c353b9f 0x3b229273b6452d6b48f30241552ee75ea5119a5e7d1aae5a652b3ab382bc3ab4657e8fdadf5aa72f69cab4b9cbb4f0242735e9ec5d4984168f37b07f46d95d3ccf4953c76d0a8fb4cebe8df31dd867ae2d0f533e31fea1758f6d892709556c064cbc833f0fd37f10b9e103a4252648cf434a34ba2abf827c861f67913ef08f63d87a75f8dc82ec3d9bd88ef7ca48ce9d6f22b76632f97e3831993fa19ff95a70a71ddbcef90ec056ea7ef752707b36e937c2b 40 (by decide +kernel))))
        (@joinOK 67 67 68
          (singleOK 67 (apply_cert 134 107 54 0x1c80f424b215f4db5b916aeaeadbd5623016a6b61e2cb9cff90794b0e536d23eb6a6a11abad6aca3afe3d9f01dd03ab13403f1a3efb47f0ff18b072172ab763fb00b26f8fa26fddfe3ebe44bc72c521b857ffe05ff66e5786f86be2810d645093ab3dca87e5512f8c9f1034ee331ee21148ced 0x6897ec55482f99a223f0ac125fb97662da94de19e3870a5bd821dace447f613cca053abb6334e3d861a6144cfe20ff9795309ca81cdfe2abee47438fcb56b3ed8df2b4232863d23c8e812b8a76b5bb3fe501e413872ddd7d9aa4402c78e094a3a77f89aa25b7e752d32a24c5803c11ec27fc 0x38b5e3dd46f079969f8b0a60207f090c610dc19a5e7d7c6aecc874ed4af2bae8309b4a0bf780f9d2fa3e52ad1ad04bee03648eae9bb40e94e7e95f23d54b7640d26a0ecf076c5634170c5ff3f427e2c4e41af2157eb75149fbb5f05bea1701d31b8dfc4d63a8efb9fa6e84b191d20142d230 32 (by decide +kernel)))
          (singleOK 68 (apply_cert 136 4549 76 0x1d85d2ef4e23427bf0fb6fe5b33a70aeacdca3810fb72991eb6d2a48cd49c6bcc09ba20a5c1ced1eb1d4e8623376fd34d8860a6a045d92a82a0ac74c08c8f1c85fc058451063b766beaaa0598a9a6ddefa76ce8a779505d471aaf423c92a58b7e145241a71441db8bcd5eaee60e6f1d03a52f8884833b76891961dea478153de27778f82e7952f7fa75aaf47a9cd62f9d2a66b9bffb58335f032d236e87dacef2b69a58fbf1f1f11c2381aa55512bcf7e98eb4c28a2caac5e4de26a578e3a52f6cef048b1749c313510209d181df51a8bf12 0x1c31992aac54ce8b7846b926f49bf6daaf4d27754fcaaa5131e13c43fcfd5697bee9dfda63d009577aee574df9fff0e58f5a226b1f1cded312d33ff0ebd31a02d8925f8dcf8fa5e7979d3bf696ec6bdc6cbdc0f3b4d18caa58c01fdc9a6c33d8acc77c04affeddb25f0513a2d6aa3f7bc9efb7f0056410e0c80cfc70e5f4c3555dfcc1559b649463f5261658d742aabd2aa7764e323136c0b2bf19ee4dba05a9642455dc1aa839e8ff8540de1b9fb61110a34761ea009c83083bbe49bd0906f8f952c4867788e2c689c74577d917ef167 0xe3e34030379fcc897ac1bee16e6a6838fd36d03373ef5809b31e7c1c02970b9d4150f132cef5fb372bb30c57a3ca40e3092d9c26c26c4e45cedefef469c1e8425e40bb59aee76d9d5984e5dca332e5bc21dc95f47f22a73ce4e9d6d5a912f5f4837449d1164f7e168c0a1af328f92b704efd4238f7c5841dc71d0160dd75248724f14e1d8edacb5414109d3e4c4d1aad2738d84e4bbf6a3656a0b2c138a4724895ef0cf4bf8d4abfcb6abd4840ceca7ffdfe9ecf2915ab0d56a66bc7d179079169637bfd6d9cc2ea5adfd5b8b0434dd9 43 (by decide +kernel))))))
    (@joinOK 69 73 77
      (@joinOK 69 71 73
        (@joinOK 69 70 71
          (@joinOK 69 69 70
            (singleOK 69 (apply_cert 138 1151 68 0xc3c9a4416efa4b1d309a873f2a843330979a51f00b50de82fd84ce24d306d99d467dbb20d2ffa6a389774944e0827be591a7dc3c133bacc78dfc5d8589aa4acb8cee5814f86c943d3aa9ef5d234080916c13c528742e2a7cf58cce0fe00b02a7d79491a527234346a265894a615b4a7cc754349c0115c943f04de1d88e9841ce3bcaeb13a95565811c982696e528707aa0483d51739ee42ed8dfa1c20e9c9150863c849bad1bf994d3db8780025aa9961763 0x361f6a53d97f01a5e713851b046f303489f1ccd1a2cb91b9b6934a335880ce6d9102ac01c40deffa700bef1e73fd51007996e0261191a92f906988efdb55e2c0909abbf382f4384e81469856676ab1fe490e1297e456dcf4b3505bfbd9d9494354bbb82541dfc884489f93de958e40b6494200655ba051c3aaa89386cafb5541de428c4a82de32472aaf4e53c7e1a98d375725c3d62adfce6438a0f4d91855edc1666fa3d4e0cd4df32e8f0f06bc86fcec 0x1be544a6f67033ccf95f31bf17ec7410b4aa2107bb8d92dc507b898d133b41a306d51039a0fc78f0a5a185e0cc4b1ace15ccc21575f726c8cdf2fb9736b62cb228b4d60394024f96e5554281a0ea79bc4265a3210cdc8dd0fa22f936b9b7814b2586bcdbc57d45971276eeafcbbab45db5d33210be7296d1b0a5d12098937c8bc245832a6daac6dbbbd3c2cecb870d7161e8006562cea740cdc56d2d7c4e026b9950fa71ac846d24bec9a826fca2fb19d1 39 (by decide +kernel)))
            (singleOK 70 (apply_cert 140 3557 75 0x88b2cf63234fe6da6d2f0322cf2df7f66bb1d8c2c11c0b08c30dc4540997dbe84972206309f3bc68b5f2481dd454bd11fac9df4deadb6c8cfcddfa73aa446c1bcf0381972d073578d802b6e02a5930082d27bdd9979be84034a8807a3891f8b1ae22b684152c27f5ea8d61e67a60c4a0ef917c5616fd47962b4997269e59d28b39c8bb559f9a823d8528288258c0baa4608a3c45f283b3adcd18c92505951ede3f71707b4c7bffa3bf6d76e3a11b0dc3c6749e4a0c9bb17093d234dbbd7bf6da4def12b78ae5db8843ecd599ee99c469a75 0xa9f98e24374cb9811314fb3f6f3dbf4e97a90552e094796c06e380da7ca16b7ffbad1acefa15026b465876a2dda988c74877c1874c5a6ed73f6bb1fd60faa077ae02731f88541e8d40ff9e4714aa39e0a43924cb8194f5c60284f7669776697fcf01b296e8f08ad58903bba189e7edd4595e7180022322e5be47c15dcf3e59c20f50dcdd3886353cbb4b79ffb1c959fd3e3f1826de91319bbfae57f6f8237ccd9a9a130842da168cdfd52802387b847bf4d099a0f29d4f5d4c1793de8fdb4c5bab12522f0240a7cf34cd03940c3d7971 0x5247c9fc9ddba5b305e80dc13b41b267f71d2b7f831719d22f3ecef8eed5a735c5bf2b751180d5a2bffba81e03bc6b5333b6fc5143385ffbbc494d0a9ecb703cc0cd2be0c3135d45d0c4ee73e98549176d43d7d28c65054a0de265957a9b9a5b5a0309a6e5f71cf07543ec3ab81e8017958c6412d5e5e31e4aeb8189e423155cee9533ee3d3170e2a767b45f15e8b2afbdef950d5c761ed677902241ac5a95129f34077c33f521a4400353af9a516ed52d3e0356e44363cbefbd2bb8f49a1358b2dd77ccda74b771bac283c6ec153a0f 42 (by decide +kernel))))
          (singleOK 71 (apply_cert 142 2477 73 0xb6454d8f2851eb9971670107632e72a577b90c4dffd8a566f45df68b0e939572edf671be2749ff8bcd6c00c8e66dcec5e35a9549621bd74d27b1f2fba8af20c7f20217166f5a930e2304798ff6ced5aa473726f781cf5bbf0f0017ab545c550dd579f67bd782d89c59cbbbe199bb96c6785b650479ca07203fdf0daef1f99d6498faf47cb2e23f8985c2175842d13d81b997be5952d968b2708e685fb4b71ac372f89729a4c8b1ee3db77404e595b2364aa3a1ac47d55fe5ee6b034f34f3e30624853051c1f3b2058e0e2a 0x1506cadeaa7a32a4a2b0a2828257e055cb2b7e5d900b0d21e17c89f35c4e39e2efdbfb2e482bc38a6deffce7c77d816cc017bdb7fea9ddf7006b9092f2ef8f2cad88a413f826731421cd890130a2d1214ecd766559c4327abca8fbf4c2edec506ca5d0ee08874e9debd3d9760cec4f9290923da652b953dda711b71ed56378f594cdff8961a5e72220fc787776d5a6d210999971ef9e6c1a6a3489116fbf1a8e9ce34726cc712a99712c0206ff50fcdd77caa9ccd3db97e3405fbbd17a91347fe9547ce97d6d24ddfe11 0xb71b7ef081bafe71b5a5d07e50f59d3c021e915e01ed88d7eaefea54145478f0d4dba29b1b4eab03726d8cd7b49ec50ec17cfc24d517cdc49b42380408aa42ade2f6fdc300ce8064c933ef5740b2f521466c7a5f5119507b2061027ecc9b55c1300a1388c15147c9a40062c1a279538de7ad60d3cf241b9cb0709ef313bab18ed89cd8eab9ff22de04c4c9d769122c24c99deaacb70364874fad89ef2d60594f2b59bafff89db3535858836f7929d7a27fc8e6348c498dcdf249f5668f81e82b731b4e0fb48b0b2b271 41 (by decide +kernel))))
        (@joinOK 72 72 73
          (singleOK 72 (apply_cert 144 709 66 0x5ec792a7c9ee0244426550c70220c2d14fa25ee7881008d0151bd208faa600a219dd164986ab21b7a9676c741134f2f9e240d484e698f39ce943283789ac6226b365750dd97ebc6e7eb04bbe1bbf3fe74ccfa577ae033be7b51d260f7bf25d15841ea0770d4311261c909e23007ac707a367b0755f3baaab0d8c1cd2c851c91e447918f8f5d29a91e5434d778feca101de8a714b388a99ff9390e1b0813f69942062170f00a209bee745fe3d46 0x3046ef01feaa45babd212863f253b810c574de08be265356cda8d732516422cdb1a67ecdd685428ab6168ca57b1fff4b03a07c990d68ebb5775ac4cf7126876140e9b26ea625e86c5aa87e4967d9179cbf7464fda89278d2f9d0b096554976e98d119d5277548288f48c1c855671227796b7c446f37a8ca0524b94a9bd429191a8572712b3ea84d02f4d2e01d3357a207ed37d952a7ec874c27ad9b59a6f294460326cf6e6fc08c0f8329e83 0x1486a2aa25546a00850c6292c2b429879f4ec6a25dd12dafdcad266937253ee6ae1f5a7aa3caeb3c2f040633e5588ac95249e9d187f8c7990c5736857cbb096511ae2bd29cb4fc77f68ec3f7a1047a56cf510e413a351b72ee2caf1a7df4df8dcdf4c4235f06133ed5db46a9fd285b5b680b52eecc021495d9424dc8546fbe5fec19ffd65b0c131323b8e1c441d9b896f742259870580576259370622e6e55083df13ebe65ad05f57fe0a961 38 (by decide +kernel)))
          (singleOK 73 (apply_cert 146 59 51 0x631f7a39eb948dc803b463d2e2fa2c88d631dcaef9329fedc5c25d4ee1fc1174c074d836d64c8228f5ce7343e0a74449c1f97bc73abea08449c55cef5c493e3e6f2ee89c40bfa1f5a19e573b9f0b659fbc1f6aa88baf01172ce6a9e3ed695fc5751b4e5099f5ccf6c9692e6dfd 0x35beaa7d3ce83c08d0d93c1172ebab28cc821a603c3ede867599335aa5d0759abef9a3b086dfb01b69479869c8654726e81fbea086b88f1274f81d6bc3210ff712d064836f659c0872eb28ce568df4f371d4eaeca73b39516907da181b3cc59d0667234bd544d362324b368b0 0x1616808ed045f213aedf430f7aae0e9edde00e3b90f77a2f0141cf6a0cd41aec39c9948624f76415c3f4c2707760491b001cc66af4bc96d6237649d9ce89dbecc534d4b2c04d5a6b354e8c00840351add4b026c198ba1e3923a70aa13ea8f5ecd72c8f99ec234748b33779542 31 (by decide +kernel)))))
      (@joinOK 74 75 77
        (@joinOK 74 74 75
          (singleOK 74 (apply_cert 148 2531 73 0xe27bedf5f94236a890fb5b819f8ecc00be47bd791c28b28265e29ea29fd7324029d38661bbaeb7d7377c13c16841423397ade6486fed5dcfeccb219a8549fb76c5282d0a1f9650bf2d6d8b86560811ff5f7cf6cd4974f2a981ec62c71abba718eae23dc4ac038af3c93ee0c22d651d586c9fa73b126febfa53dbfdc8488d33da638b51cd3a08610ed4955732cfdb6bd70c8a2d7f9997093fba3fb60a0fb253a1cb3e842cc16150458a7a5b4555fae8b5b1b05c1529d14d883d065043b73f340046f0fd951925ef3052c568b2bd61b65dff96c595 0x199eb3ad70e0d767726668031ff6a9447c64a7be1451faa041a43d11a3b8cb04c031187c579fb5049e9cc3c71c9d35e5e8a6e62b78cf7751ebcf661fc87c0e2609026e0e944bf70213e580c58a47536c3a8b691cee7bc00555d24e26842795173e881328c8fec15d60944b4465335043a903db402acbb85d6a0da3814bc6b66cda1039d51ddce00a46d273a7c500193ca262eccdaa5836f65d30da5d5e4703c050415f1ac047dde5927d4a88406ae85a9594674467ea646929986faff0ad5e193ca09b4e5bbff99290207c535f8f17f9701189 0x711437ad9e1ec1978354cd719a1a13879001a5d97e421c32d21935fb3128df5e1b30dd4aa9ff2f0c977240a7a44fb5a4982ef4220ab3f17488926a877c4c3458fb98c0c22860e9c10df53be5650232f67ba32c37f2b00b0441257c26e0bdc5e0362715812c504391aba8bb9efbb287fa63b41754794b6b4d67bc20ad27f28f1d3538bfdce43cef514657b5613cad2c5389f07894ed36e69cb7edd6191d715ae03a2a2c3024440e60afafa8a1a515f0c88eb43344d651ef3db6e2866b999765d490f6556937a2167d11fff71b64f19162bab28 42 (by decide +kernel)))
          (singleOK 75 (apply_cert 150 1663 71 0x50b06c1358ca3ed94642db3dbd1a6209be5de3d531dc4d5900184184d5814ab6d6e3656c9ece7c3380b405fb171ba777f8ae87633f8aa9c8f30525402d3a1c8db9d46aad14ea08b2b786a821f176ab9670342ecb7ccd242cf697071ccd4e327a01c66f2790b82bbcbe6ea146f1a4d6b67dc3d914c2b92c0a81a13dc46d6565e36cd9ba4e5237979e1a1a89eee025c6b6a4c88bff221e9f27fbed557e4703a006abd006666ef9329866ae61c268eebc1ac64349fe31c770d7cb37e7c0a386579477c5b967e22d3298fe33ad2 0xeb0d89bbed09dc9f9d745a7938e7ddd3fa79e0f33aa117b93e042e7e224613f8fcb986d4f93e39c836559afb0c5aef5d50fc1d0cd76d53cbfa999fccf5cdc76f01e17e130082281dfee5b402276a3813a14fdcc5c1559cab296ea8a6d358bbe84aaa9b2f52a8b7efc18d3e2244a4f430050cd7f805c0e60e637bb8f85e5f8d262578da863a4f211f398913405e7172452d62a0549ba09848243570547b3b1ae5574af36dcc887a41bd996ca104fa81ec1c7cdb74603c829cd05c51e5f63d31d6fc15de253e942e1debc3 0x65187beb705f82d904ef41f4c51ff9740df84db1a4f063969d2ce22e766e92e593fcaa2aefdf4b7395ab6414df93bcffc1dd9a88bab970dfe5516bd223b10bb46af81b6643740ef0072b4af6ed82799bb0c9f8db020e07fcfc87371e59593756756a7f85005f3bdaf79840112c2f271006687af5ae06b66b0e76d23cf174476ea855260fc72e8b0cff30e0ec729bffc9a28c460aa3f82cb1cec4cf4216f0607ec14a208e951d35fc5ae7b3289fe2b5f2c51521a9da86345adc6370e404df734518913d920f68b4291755 40 (by decide +kernel))))
        (@joinOK 76 76 77
          (singleOK 76 (apply_cert 152 73 53 0x2532384663ce7c0de291e67d0bef09b8cbc4b939c0d0b9db25fab023f603359e0c411c420877dd15568c442d278b76f1e43a45829623b4008229c17e47621a9fc7c938f885e0792f385a50ba2d6d29af255c24214baccf8fc45b14214af26f5f4322e29b939b096ee343fe9dea278744f0eab126ef087e3 0x9daec30797fadf054239cac097b88b10f7945d1d7bee2f198763ed61124f13035573278e26ecc05c1caf5d254208514a6c09004da955366e0a65f787b95214e58e8ee972c39fd009373018465a3814d36d6bd17d58616103cf43d66700407c3b82bcc5644af0fddb070a1674c1a770d0cf6ca574cb55e 0x20fc31286c47ab29ff108920fde4dd275f1c7359174b5220393e137b1311f6e3fa04d06fb81168fb060840678a1220a42e1798a191442992fd807d99fdaac547266c7b94c0a9d12b327d07e34ca81d83888fed1a085c2a549a8c80143f240c939cde7f50be2d60527006a30cd3bfbe3139a557897e135 31 (by decide +kernel)))
          (singleOK 77 (apply_cert 154 967 68 0x8a0c6889e1f76c2b5cf9cb7464b512b7dedf9969798a90a3b41ae12cfa7df342eb15577ec79621c60a989dea10297c66d1209a245f6038de598ff3624f781bb7df582a0f0fd0177713d59c57282b3cdef1fa08fc28e34f9f22a073d7cb71a58d4c942393563725f7810d0b11239519763c558bc6a2acbf9c89bcf5bc96db38a217f67f88ad4519e81be7dd38ff4adbcb7a25ca0f68363b38c50788f2ecd341a444e1e46032327802c436efac58cb95f296f666d4542f8d242fd70d540c0869ab49d 0x3053e951141e7c75754f45e41f23ea3a0b8164309b83ef1d44d0fb117ff4190b51b45e2c9af28575a6c1950b0dc62a9997803fd2e2f3e2622c372eaba58d2495d5d2cb099fc195d9fc3fb5c33dd1631bbc858a157c2f591c46b278ea0a773f5a0a516fc59a2597997f660c25f565a852d001f2be727965b7ae38f6b65a65d5ec1667aefceb5e3a30a141e6d347f0278e5eebdce1aa41d11d0b2245748ca4129f6e567800654ea8df829926aaff58563acbfa0c4283b30585167e64bb86b61b895 0x19ea0228ca4681adad7f2bfb9b3faf318e15d694e0454375a512087e341dfa5861ad1184ce0ab5028676c2596c9219cc9fdbe4069cb56ebbba3b5cdb50e3c6303f57c53fa3baf9798c571dc82b0ee4dbeb378af6be104e2d9ed58880de790dbbc917ef94147bea3f1b9a23a2ee8a5a57a0bb28cee0132bbbd7dfcdf6532ae23b5df7ce9ac3ddabfd5ee5907d1abaee6ed610e7bd476bcc25295c9198d84837959cc7c6afba6ca23d1d01dda81b4a1ae793c430ac5c8d0232b1fc5a3989dd8b43a 39 (by decide +kernel)))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem blk78to96 : SpanOK 78 96 :=
  (@joinOK 78 87 96
    (@joinOK 78 82 87
      (@joinOK 78 80 82
        (@joinOK 78 79 80
          (@joinOK 78 78 79
            (singleOK 78 (apply_cert 156 3797 76 0x698689676916090e3cf62b8da09a4872b0effb9c25801e9f0fbcdac21ebe790f6e4001c79ccec4b1911b82dc5f621a86619eee80d7f964a77e04845f83fcbf625d3e5ff7b2d2e14beea55b2352658830a0653c2be02b1aee455098b688c0a313dfc95522de914c9ee90ef6052d752170c20bfd14544720e8f94fc9f35821abaafb43568b15b444cb23cfffee27585bb637fb901b5c60ad08bd93daa74ef75ed22ff5a17d1684ac5597ab443ed5bc7036b952200639fcb4ecd4f2f14caf366cdb0722307e08fe39e49c174b65d53247c71e74f7ec6f440998dd96afd825b7574c734058e9f35e59eaaedb6b 0x7b4dce6f1811b2ab857603120d6a250ac4d7908b6faf0759f6f463917ec39cff4790f9564657b62fc15a60211e11632a0a25334f990e858e2d60e54622d28e18d84bc34795edef434801459955a78292b8633b33da5638760faa93592f6e00b5f60b23bd17ac29f277414e96ab46a35467c18b976bcc7a4efd298f8a71c2c7f4ada4a1f30eb657acee369ccff9df59284fc7f79ef32e2ac196d4b6992771fa3e349aff0f643787c6a22d5c1f36f93b1c63cc847fb49308811306e0612838c0af99d667a74b96a64579bbd026b63c8c728e549975875a947deaa102ed09b6a71c20010e110ca586d9a18 0x3ce0bf728ce2769603091668f21f6eef870098dc8b90a69540b2be796e773ecf60ef5628d881976846696b49e461b33e45ece78c82460244b8e52bc964c7ac4a5aebd7bed1ce5f9b2535baeb9f3971cc3e9ba9d9992d6e3964d68e3192cd04f4fb75d3495ef5a4471f3c28947f9aa64088dcdb3a712ca28f076a3fc3d62fae1eb12f34cd3c3f7e5d6ba963dfe3a39159f6f420a4704ba6bf0e38d8a2244018463e875faf1d825b73b17b43bdee9b1d40494582feef91230a89e9298978b8ece680280e6ccb67cc4597c8b127e4fea22f3e2d051604d29e517609c178e443911ae2ce8906526be5c86a0 43 (by decide +kernel)))
            (singleOK 79 (apply_cert 158 5101 77 0x646de6bb4ac450befbd400571da95c9fecbf555073a75caae81bedb438f8ab5775bc8cc66a9306cb22954ca59c28b372fa5f728d09572e43cad9511534df19ee54b70ef573c96382ffeaa7876a2c17d9f33b861e83fcbd71e5465d8ee1ef8ece83aeecb845dcf73110ef9f73cedbfea8ab2176dfe649146f233e42b8742c70cd0f9286c388a31f2b05e268c2796420a6faaee2b87f6b60bb087b249ca0f5f255122a461a0087f0452cd22ead4c544a97533caf79abdc878452624e50c61378ee37f190739ff9736e486aca3a53557e920c1bcfb0130add9034617c77c86bca58c2bfaac8e614a19c5180b0e084be3733451d57c034c12 0x55b35929967c77fb84936e63a3d72c3f18b9d72328e7f05756ee82401ad74ec7f8e9f49859e41b9853527cf5d8b9345c3dbac360812c26d3068b14ad86f0c4a96eead647028495699d4dbfedb414506ee632217402a75d138782740608a22983acea90f6de7d9915eb83b91f5643329247aa64d4260f23bff679619b44cce2a11ad9849d8181766c031b834bc7cc4855106c49bb843d9f69c8dc078501c74507e065217ab6a1cdfadcb50fbe74e616b258f6deb7cadf658d7b157d0197c2608f17c8fc1beb2a91b74a05f3769347cf5468204a154f4c190fb97c554186b9b03e876a691c9363e713daf95b39565414067a1363c161 0x31fc683d014dad8fecee2462d1baf6a6d6623ad46e57c76b7157176811ffafd3ad494c780b106244f98678b7e0df78102378f2ebfc1208f709b96fb731b0022c7f0325590bfffa92c2919465f220b44fad59c97d174dc68b85a635be4a8791400b44273f3db0d71deca12448b390844469d2f6d23624a600d1fd1152ad526a3ea3d1fd8a8bf7b7e15ffc07489d4c045f3f4601e31e4a25f8e9df4a49d00e3b18dbd9e711d7d82d1387ae9d0535c5d710686bdc106bd0e9d82ad495ddc236b0245da3afaebf103a64b2468154d0ad04fb8e82852efe839310d536fc5d86e750d20c8836dcaf841ccca777f7242d68248976dc9f6402 44 (by decide +kernel))))
          (singleOK 80 (apply_cert 160 3527 75 0x20fef79e0d6205abf3cd7481fe6a1d3c9dbdefdbff359d688e7901c293839a82c5e892166949f3e6e6098d6a2b5bcb87809464ddad10fe3b7de139aacfbe9d3f2e7dbb301f5842d9c433d05087ec773e1a7992c0b89b4b0e58adb6e867bf2b6930fe9b0b525ba078f0a98a75dae7e05dad6c56ec3fba1240229177d4f14e4f4cfe4c6f0d95dc9eee0189771fe76df00086bbd418b0262af92b3b875cd7112acda5acfdf2449128fd02e99fe432e6c3019f5c325a90107a8caac0f08789cc3d84ee3261e7e9bebd85e16baf73720e79951fc3561ed6b8ded9d69838a5393b71ffce95b42ab4db382be7054f9457eb45 0x29d4c7eed67e48cf214c11088e25247a41ddfc0a3d53b6d2c75b774b73bd873ad9ac54ef486a3f764ed0cf9c4227ee7543965a29f94a254bf4984a8cafc8c7553bf54a97edc3370e1861e9dfd10e689815f9c9b9b58b29bdb3b94312756afc4017130267e14a6cd6f3a135893d5da527f8d195769e604b9a50bea08bd7e9ed077b1210e9278a97664fb33e74747392542fc34a307b02c547c1dd3d2d7f055d206354b9b1e5f022d6ab8e30392d63dae4a80f8a3e669b7ae619533d5293549347283c8e4427ac872f081de4afb57e9818afb640cdc0dd04d2f8e01f02cc216d6c4af46c5ff84d7aa30b2520c43c0 0xe11edb1e3c7e3f7e5755bdf5999a3548c94bf34f12a71cc6cfd3ca4af68aaaeaad518591da43bc015e7c2d748522571a82e78f90165911cfcc2c7a7e86393c88fa720620647522c662f6053d12484f6f42cf6caff63a7c7a7b4e5d76cab52cc9cdf438d6bcd97c270c2bbd1d7340f02dca333671393abdebabf9a4037bd1fcb0d9325c1c38e5fa567e6c7504d7f9d07cb831798a701f93a0523c85a0b649c40801fdc37ed3cbb7d551ca39e408e6db1e732fee15e9da379e9f8c54d77c1c37f93cb7b96573dd6bc5187c613350f36d02960665b9a680374bed7e9a84eb06dfc9157733733374ad762a10204603 43 (by decide +kernel))))
        (@joinOK 81 81 82
          (singleOK 81 (apply_cert 162 1471 70 0x341405f4df0c1685d86786a4edc8e0052b957ef9509dbf4482281b8cc5ac1aabd0f8f3044ccfa23ad5c1ae55046c7a1c55e832b40dc158e429fabb14f20acf4965e43150f04b7cbdf80d36877fa6658569235cdc63545ef344dd101a261f916e23c956d0c7326c92f44c23e11bf25ff74c0ba77b7e1eebb9f7157d6ca9aefdddd858972ddf2f8efcc706ea06ced2dfee7106a2f365270b9e026c3e1208055f8f80dd5061627f44a6f88f1723771501b153f94d1b7f07edc07c2e9904893054155a0e62b353ba7dd91bf524f2ec702736eda9d3f878fee33f 0xb141de4e1b79aebb38673e865fa03b494ed0625f3d7173aa912c5e1936ebe3eb74986a4f755f6ee36a2437988a247664f378a0d3c27ae7b106da9a48a33a8c0d4601e0702b1d87b8a9662a91be9f4dd98c40aec7bb74f01e6cc57110f74454b2abc04d5c1c5b9777ebd0ad681d91d2bad91d1e0e9e39bc886aa9439343953d81201b39fa3c5daa9e75795e5be0d4783e8b6bba456fb4ca786ffbfeabf477503ba542af670a2369f6a12fc3850108c50b12cdbd3b25f99bcd75798eab3f0a3a04fe5a6b616f7dd043006aa7e35446efc9277ea38645f43 0x4c820c9bbbf03c01e9fcad1afd2a69044fb7172343939bab1c8e7cfb9020f59a608b74beaeff2731419c62d8ae056809ada2130956a97eb70d7d1b2f4fd71b7dd9fb02fc9786dd531fc338f3a345e1747d854b086362c45354c57781c3b3a5f59d90ed4529193bf5e469bd303a6dca080ea2db00a90b8d21d7551c7536ea96f553c726e585523fca2a15f45bcb903117cecd636c11a7a3fb8c2c0e77d4c060e2a432a042c28361501c8309d3fd0dbf7fd1e60a57245c6aad058d50c02542d7876fa7372b70f3a43b9ff77556efc1bbc209de942fa8f07 40 (by decide +kernel)))
          (singleOK 82 (apply_cert 164 1597 71 0x563851f239d787be4c6e985593ca87c6027b837f0798ef1baecbe6e548434dbeac3e439545bc23ebdc72c67fcf4b3864fb1fe75a6a1f94c41528a5876a3b1011ad3434e704130899278e264a08ed8a3541cf8417685a1a2d98557bc11de8d8d606ac7a6b9eb4a0794ff45d0ff769ce7b5a44d66ca6e066ba1e573bbc608ad599defcaff63f931c3b91328d6e91236e9fe96857a903ac0f4e037e37f7d06a69216dd6bbbbaa959274f1d8986c1efa587e38de92ae6130319b0a9f0e5bf7f53ec0462b2bd0512fd0f3f6bfa7004635c321a7cf21b4c323c28c89f6d0c443 0x10b15b0458a3b90ebc2886311a416244b5916903152cf20ea75fc3bcc2ee9b7cf2f15df281e68cc32987696c01c3e3a487c3af951a892c045441eacc4860c5145d1e5ff99934c66e07e1334360ed2cec32984335a0b7a3a41aecc11fa2c15dc9c298b527121f666ae9212194463727d7d171a9cd7accb043e652ea3cce3561c293f755709e49b659b13ab50b85a6b4a3a4a1f74c5518de102eb6d3e52ce6488f95ed1fb26ba601a9a4996ba515117cdfacd5bbefb220275346118283c2155aea4fafd76e25c141d4d1e913e4765cced7044a3f94c6e6a2137ecae1a1 0xa0987cc2c09499b7f73726af91ac6100a69987fe9d4046e31f044a58e2ebb5117e4775ca09537c68fc491e14c7d2a79ebfdfce0684470601d09672a185cd63c1f4f3c427cb83ef719ba4d7f27cd18b00045399a1539073f31942d6534314008d616bee0a8c72c192417e0bfcfdd3afabaf17114ee7da29cfa024c77352922f36375afdd9db18120a5413f29a7e3a822671e0e30a0b05a6e8f0499f192eca40e77d1a5e49d3c307d415c43843ed36d733ce3e52e134d0140509a92ba5aa67bbdfce8ffe6f5a25c8a79aa790793e44fac80db3cd37697b46add98432f 41 (by decide +kernel)))))
      (@joinOK 83 85 87
        (@joinOK 83 84 85
          (@joinOK 83 83 84
            (singleOK 83 (apply_cert 166 653 66 0x7c37362bac072c2ebe8e648a63ec1bd6510a0a0c161f8c1e4a0c91f8788c8093fd1d0fe4a575f21fb03c71301bd96e64767e1a825f9decd9c8da53cf45e3dcd9fc3051cb7b1521751f71c24d08c04b59f83c100d5f955654dd5955851e17b7e9d5368ab18a094e54137b8f80dc3e303a6100efcc824707e43922557c395fa70e838abae2a5e6641ec34277bd5bbfeabafcae938679d9e764cafcea926f1203f7f6b5974c99a09e7d2d61332a0621052a2b5a262d7cf20cccd0564854145d2ddc5f4a9476e 0x49a9112e24cf9e19f2af54de0b4dd4932408d34431bb43331a76426ba300856df52b3fe57da8018b35c91c4d9292d1a479fd0e2d2696b75bd9e9089cef16ee99375cd202ec72ca60ff5fce6395040eaa1ef0f5ca17ba7f588e9dcd91c0d099dfec60ce77a2d0687f122d116f6ded07a0ed9366a59c6d7dfa68706ccebb3918943b436522dde0ac004e08bec974e1323cb0c354a9ac70bf40c80b2d3411f7e1e334e94a776e26593744c4fbdf6bddea7ad07aeec44bd24ace60968473f8da3c701e4a842 0x163d087af07a77c482fcbc36e3dd7e8aebf0781cd3e2dbe4603d5de75ef0b92d9294a158d6f0d0dfb57bf8cd673da33f02e79fcd935814b8ca3aad883ad29625e1731513cc4be4c6ecfa5220b30501d955f5fece91d3ecc3fd0c49da6e8207b3c667c5100ac07ec30c4d893748a373d0972f3a7910156857b6b1e1c61d989aea02a4d319ce96b5fe08c72aa98b4099d729ac65532d14365beeb44a242571c047538c8962df86b1f1bd27db89f340f5a8f579714bcec8f9061f5e3c907d588ad36b2e844 38 (by decide +kernel)))
            (singleOK 84 (apply_cert 168 353 62 0x6f59e5bdd96afbba3db60d1152caf6ec443c44aa76494d81e868bb33c09e768265235eb2e3ab6c83da2a0f4edf043e2fb323135b20c8d394f7c90735a5d51c31f5511c00a0fceca15c15f0895e65a74bf5f951dc1977c127688f6ff476c4b4801f51262b0ca4861dacf9adfa6d8bb03c32d36714e419723a00bfc79d2c9dcb65037d119bdf471f57e2b80a113f6ed6dd6d64358e5000141357ac2da0076ad9abf4fc3ad64593fe4054294568f0fba7bb0d8ddadd 0x9e4cb938bc8f61e14564aa1f97f822afecbc57bb4a425793072a7b14740901df463f290b3583cd25acc262a8238920cddac812d2b2aff4fdd1d286a63521b1194712fda5c5fb62d1f3905815a9a93236f2e1635d63c0b9a70288a0cee9ab9c221308558ac9b243ac205a101452007b17c37561d20efb08b8ae6a53a5cdf066c17e06c9c573fd23b492a5b3724dc41c145eb6f74f1d16f940af21b73663b62f4a2cc7dd7db68f5d46c2aca076a2fc657ad298b1 0x36a48bc778e5d7c5985576d2e5ff4f54c606ae103c73b20d45163fb56946cf3836ef8a0b3b7077d08646d3462b859427e2afec58a99127b392b419865b53bb15723854d85092752e6f92edbdd814a6f4c6310896abc42cfed0d71f32674f5370282edcae9201584b118196dd42705e0260b5ce7ea2d04a3ff93a02874f9c95c8a281bceaeb271cded3ac6d902f77b0497859b3e09d18ed864a9af79fbe85f55cbb9fdf7ab6a167669c6fa945a6653d385f0751 36 (by decide +kernel))))
          (singleOK 85 (apply_cert 170 97 55 0x90d0dc1e94649f833da28cc71703af5fdae6e56b88dfdb225ff5ca8831e15589116b2baea4551cbd15f0b0fdc849434d4b15a748813abb3287e4b517c1e530fdb3794b5d7490276781fef672f8b116a4cf3b611cf012b4b28e4839ed67b8a02e4e5534a4c9942aa6fba6f52ce359dd6823474a5b7b6bbeb55eb400b9324392698d1e110234199770a196cea0e567 0x24cbf76e4e0099271d890cc49888dc237735e4263fa3086aaaf3f4b20064b3f20f52d2dd04ca57ad46de2e5c345fcab50e434266248ddc3e679367f6f6581bc7e0dbaac8d45965a9cdff5c25a56f209f5c62ff08fa3877f8617df777563a24062ce3a4c6eeb1cd6268bb235ef03dfec51b1ca68eb291f0e7f526fa829ca4602778c1b1ca0db614cb48c216ef74e 0x4014ed05edbe703817d74d408f75b09b9e9782f1d61dce0765bf6955bd14bc0f3c4d4cefc605a36bd6fc40ba058d52558f198979c1e4d868eb681755ffdd51fdfb82aac5812532686abff9ecaebf780d0ceb3a26ddf9dc30d685af20cda08458b9af8e213538f0255fb31a93f37c645720be6b61db640433f5725b0cbaa967d3c6acd4f233aef110ff1f71a21a 33 (by decide +kernel))))
        (@joinOK 86 86 87
          (singleOK 86 (apply_cert 172 8443 81 0x2fb22c11369f95f37639ec0430e1a3971b1fdc9353724bf7a0487583654ad77d5b0f6b76c511bc22d6725e79266f2a07b221095fa1ded841b8d5f9fe75b2ae0caed2ab73c40b051780b74ab3de1cae2cc010819f6bb0bcf1a94c51c88e64a176b19bf3d0990c537ca7aa90670710a5a2981aaaeb88e828350802471bd7f9254dec43a085f971c21b0c74c40c7af45d3df5011f6efcc14a8901da913de37f6d2db83b94e05835a172e428d079366771ce2ea839a3177bc24aaad39d7aa43f68e363bc56f2d4072fdc9ac1710dd0139d48e662b05fd2afe6d9ae1c8c252237354d030633cb37b97cff392895efa1ae70a0cb32c73bc5f0f139d08eba8c8bea0473ce440a88ae7f2fea297e515444708a9790effe3f1a38178986b7e730 0x1817a88395a705eaa2547ee68e173d44aa8dad665b1c87086a1a712b8f609fcfb29bd40021b45538b4a189d5e44411bd67f76edf39d89b0f6c52f83608d5533017c28cef9a3b2a84cd8e526a391b8901cbaaf2dfebb8ce1254e332da891f4018d8ecfec9a2004bf6b22f70f14035c70f77ede4035794cad03ca34513dd19475e337ccdd36555ed55b48c5461a63465af6b4cefa6c5bc162bc09d756d95ef7c7f5e25bd6ee9a7f8860741df74968b3dde627175f8cc20ed4edbe6ef359a8b34004bfed2179523882ba402f275bef24de13f72e0b001a252315b5c474cd926f7a920e2c1de4485d1212b734348b2e901cfb96393d4706c615791beb75da8bf303c2976b66d620e55bff014bac51aefe30c4c3e73ba1afe3b1b4adc7 0xf49f1749f4a3421f89ff4dedd85c4eece97b5858570698249d808e2f0d4716a6d5753441bd831069908bebeb5fa70c049ceae849e0d9c96bff4370e2f1dd52b8e65f28b3de1c6259c7578f30a6fa4946f96049aeca80816dfacdb9c7c56dbc2ff52fd5b58ae4dda5ea847438f21316f5aa49d8e373ab553330930a243765b26a77004a27031e64147cb91311e4cb902c292e727e6363487cd137620f7aa27b785fb9b87ac84492231983f313846330136b88a5511f9132a168697b136eecea9a20c2d0c80fc2fae1d9ac5356ae419bd33efba6d6b8c81617645a95335cb7df407dc3babc07bb92df9bdac2998304ed22f174cf2c42606536d27c3b933ceec6dfc114a199dd219ff4d379f9cf12bc0d6eb30801e946e32e13cf48 45 (by decide +kernel)))
          (singleOK 87 (apply_cert 174 557 65 0x29e6d9393c64425e0d51d0589af0891b91ed060eecb18695241dd528a2f8221607eaa42dc81898ca10247e8b9630881e6a92ccf5d9bea2121f70d386f68871e8d9d0c672443fd624885e6b589a97fdf7e9949551adbc7e6e6d76740b251615e8f341b64c15b4b9d72b0538035a5b61aa62d2e6daa352755898a897563b3172ef63be47260b12945be384bf051b635b13006258bfb757d997cfca4c7bb81abd085ef3ec841c8c5f3bcc92f981ee8b79d698cd1a786c79270d5a18a3b7585aeba0e1bebef6fa9cdbe596 0x1f6583857a51f99d8c9d550ad9a1a8a155ad7e43e20be2ca96b299ff2851fb5533264457364e6628ff689a871c76ef469dac48423c48e12accc0e1686eb479516426e15b9a53d511e590cec66783abf8b2d1ad57502153f8fde11c21a7e7fffc7e966878d83fa0c008c38b610de39934edabb0a73fadf2c905965d158a6395587be7ffdaaff7ded5c08bf2605d70a67868a91aab1dfb440bdf545d0cf5770952b1c0c81e7a8ace0780a9b561c5329e218c1341f4a767e86fdcb1fe95c8bf6f179d985404522efcde 0x85467e73d8fbfdc27cfe9d9348c20676cf7b7f7b18de034afd4a55f8b085e29485c23af57f9e72ae634c9c5c382533db1185af5ae163ec39ceb7b8270030c92b5573ef95fdb0e310f04b81be97f65a2b1d69e45511fb40099729c13ad21c2c47dea9e2cd80f0a7343d0cc4d95e0a561a7c403d15e2bee08a1e020cbc850b66e17025d85e46e88016fceccde2d56e6d1f67d3a0655a3b1bce4ff4530a995c4431f4e0701a8f3650a9a02c4a33b7f19c93968f93124ca3443376b8b164851c6b4feedecf33698b10b 38 (by decide +kernel))))))
    (@joinOK 88 92 96
      (@joinOK 88 90 92
        (@joinOK 88 89 90
          (@joinOK 88 88 89
            (singleOK 88 (apply_cert 176 1019 68 0x6b0c087ec139c55bef5bbd71c2ccdf971c95e15a200727195f70bb6b4adf116077afd086a8867eaf6590f955633acf8d61b8fa246ea819d1574303912a4c746396158516560baf6dd975302e376ee3129becc27813eca0c6b232345b45061fa82329cc0e46468a55b1703552d2d12137fec357cfbc51b2717459f4a45390e1952d6552b03adc92f03dc45eb55aeba5eafe0ec65490604a30f562caf544e0f3173e09120c737d7e3a9a0060dcc24c91c2dfa2f158400b38bcb4ae02587d6a44072e38c175c7bfb0f4577edd57ab8af2d8806a55df8af92148e65ab65c9ef42 0x24471d87ca8e801e3c7117f41f9470eb8f40f8b188080148606f6ae13403766b69b0db946ea70041aeee352ebf95cd38280b73af70b42f26a9126567886b43f80a9bd1886a460cd27000216d7b5236012c10fd39b2e8f32eb781b8f4b607483567d68fec16a9e5cc51c1681ce9cd5c1257d15018c92aedb3a38ce69c98358691e8ee37a3af2ad4d177c9c8951ac1df8a231e4d56e7adf88d51b2bbe1cdadc508245495b05aca23f1f47204a3b89d20dea9913fa14b717dd674d71b46da15939653f671715d2e7c3c85e71bca87ddfd15d75aada1c21bf07d208d041d440 0x181961cd1b982424a0399179857c89a68dd80fca6f4b8c4d172721a0939c7c89cf7e0b470edba42d70e27d36c88ba6b4ba76d8c5f3532e05b3d9b111fa11d1646c5dd32f55008554e702389e2e115cd558237950934ad95f3fef5c98abe49abd87cc36542611ca2b132125cf8924e7bc76c5a794c283c042b2deeba678921563f7d51f16ee24959fa888f14be84aa3df67a7bdb27329d696ad7d252196d57f30604a5c24b3eaea9f17ec36228e210ce00e77bdd14bf7ae452652139f3c3f3fad6ce43ce21905fc214d0274bb6608876a4e2cab75f27ed4c7d6b6f2bf20d 39 (by decide +kernel)))
            (singleOK 89 (apply_cert 178 101 55 0x58be9761cb84725c380358c35abffbea4075888bcca81e7ac07a5d32bdf564f753531ebb7dc1e139e6ebcf29ccf1acc2acd813b9ce44ba24fd457bfdcd6b877cd2a1fa3be8f4ec5629054b30a0ba2f91fabe34f2b5fd35ba7c3304e2b15bfb6e882adbdfa07f4f14bb03a1a57a7ab02abba39fa131d88cb6ce27e68b7b08ef2c61d3dad3eea11ee134490d0e20b23c6fab510b432869 0x15d7d9924f092fb3cf1f018db1c96ea4a30d67f1fa57170d426a001c32301bf03751b88c6a8bf4400501819ee419e20754ed4da0022b37e103fb41ccd654ac02cc1c4721f64a442467bebff22f42e748fc35ea89ddfd29ef47dc7a46267d5038c2cec3f36d5a146583cd6911cf9f0708839f43e8669b23dc8d32a4f3ebb3341e222da76c4a0dd7fcb357d02b27d99fffe8043d19f88 0x1f6d613c3d96f7a68842a3716fe771c654cec626d642f57704a7595a85735715c31836e529666af54e0df2eaba9a036078dd91b515a93ceaa18528e1048d579809607306220e864942c4c8207bf1760321769fb070c48215808c0465e275235327f18d78aca08750c7b9fca3f0c634ba368c178ca9cad867cf52551ea49c1be9041f88f7c033abd9e887b9519ab03212ac4bcf6ba7 33 (by decide +kernel))))
          (singleOK 90 (apply_cert 180 1237 70 0x311add2cc8f2ceb3799c8c90fc95cab46955393958a4bf1d5d7ce775045e1c3a81f74cd66ed1e6046c1291cfd640b93f3fe7cfcfe6adb8d85b26851452604a6edfff219d833c71b237949c5df6d3672e4bdcbff1cbf86baae80dc1d50a5962ac5445b31ea38f58eba17e45e414c32aa124688ce96c6808ebd99382015f6ebb0fd975d3e5f6de9b3a468e741d1ca43c716de8d3819146926a9b1b3fb2d6c2ea8d78c49b4d9cf4d651d2bf6cac4e194cff1a8eb015d4b01a0da8e063d3a1411f73f195448225cff0b7be399acb71e0df9713550e214912a1874108d8e7833dd6206c186868917a8e3ab14a 0xd25e2ddddb4ec293246b50898e66541943a02b4094b3b8c5331ecfab3a58b7b4811e48cb01b751ea11fe2710adcd24335f6a759d8df823830b749374e5a4dfaa101068a21fd417b7af4d7fdae339389eaca4e0a6324f068b44d6f529c9c73d143fe16cdb1902769b6588b9a797eaa032c9f1709f99d99a15fc34ece07fab39b3cb014c759b19ad8e2848c01b0b80c385cec41c2572838d3cf8aacdf24866851ad780186707503513dd5854bcd8adcadead8b0eb4d6ed36b642e5bc7d348cf37be20fadfc46a06865c844ea1aa95529b8b5317df7681d694809d5e73d0d3f8c9aa88c22fe53267ef1f 0x3028bd87869863d6698e822a23d850484ad3007d9e02677a4f6bb72b69c4bc7ca11ea3dfafe838d88cd963a4025e025e05510d680624190c7ebbe23fcfed2208972724ff518038b7a8d64738e0d5241946df52f4b40509b1c366404a229a5eaaee29e9d377a93a589f7117256aabd93534aefc5a0e62b684529a92514ecf82f8582872ff491139e25c82108ebf5b5adfb1d99e34726d9fc205d768c3f03e2ddda0ddcbd6c11a7aef7afde53add714e7efd8eb97226de731ccf394fe2c8bc87083064016c3ce8372527760513fe749ecf3edf2a6447ac5bd45ed3c4d9d20552e290bee3ba2639c5190 40 (by decide +kernel))))
        (@joinOK 91 91 92
          (singleOK 91 (apply_cert 182 1511 71 0x9b03afea7450bde204a511d7c3b6c3687ff4a37479bd8e7f7a9d5769027d224f593d007d2ac740a3fe4fd00455e4e06b0cf303ff3f89c52e3ca919575604e6eac987ead51f2d5ca16d56c505fbfcc3dc227a2f75faa479bb40efae31034652bf27b9c07985013053239ae26cd0adcefc1eee67db3aab1ef1e066cce1f5b5e6d67cbc613178fa4608c84a16aace0f54a81d708f5b5909a95dd5b50381b496d8d74e231a50633ee969470675617185ccd0464725726bf653490c82e0241f8d3364ecf600e87d09182639fa3ecc416d55fc93ad9ff2cf24648d25ca4f547f1dd2a40afe64099cd3a41b362eebb689056ea0a10e44 0x20a459137ca655be489616bacfdc2a31005787d1e492f6b9510cca2359f7ed2c5f47959e68c106a2e05b454625456fe61e33033870becbf9cf7764c0858c6bd40a0e355973ac0a3ca99236897e7569aa3bf7a7a691fdd677d6d13c43f4d0b9f571bf6f7ba6cc777d052e8b6e129ae90715fd4f225f88e43086dd735781df7618d16b79d72df613e1b325c7af9b2d857570fd14625eb5fdae7ac06729897e313464ad93035b100bfe05e022faed7b3afdb8dc0c1f0d33aad8f01039c68263059b780f73b11f8099e3e29591a66321e30abd3cc2d2e48cc6fb4e7d2f231a96b90439a1b74fe67ad8a70f05bfeb2d496aa48dac 0x1b1734197f53b5009a01913418c068b3e5c5e86c9b03d68421444f0cf7e164060f604e9451106605a3436c28a646e222a7b7ab29e414fa812c340e46cd7d1d57421a8d223114d9b20c762ba5717ed2ebb07dc25147c533a7f72d0cbad084dd3b732d40f3dce6251a08f5911d7558cc2458499eb83f0f4fd2c0991b816a81f6b4c55cfcb2fc14c9d6b3b0afb864b0e0f62637973119fae305c8fa21b7802320158404867d0adf16067e1c2a3d40e464900a83c341e522a901b95a77d7d0444106eae0cdc0633964393d12cd6b5d25547152d6251c2ff1ebe2bfa1ae6bf9db1ef3bf9ad670c5ec25e59d4579e0a67d96f2d63 41 (by decide +kernel)))
          (singleOK 92 (apply_cert 184 29 48 0xbe806716408cd777e2934342b8bbe3d58135a0a504be9635e5122dbb209bc58de0cb96475c7f04c8c52efb9e3e3e965855f405fcf96c1d55a4d508a8525d37cdd756255d4ba06473e7c4bf265c6b3dd37b39e885163fa8909d029d8d3641e3bac8df3ffe1d28c0f08cbe16138ac7adc37d 0xbbbf056c969749a8480192982084deb075bb9956c0b47adeea46ba10680df45aea8be4fb9e1d49dabfc7e83c662e6b70b1c85e7e0e6f23bbc6cb0abc9fc642a19a454e5374c37b51f4c6d7d0685a5b0ce8f28ddcb4de4343ca5b00b9e723736ae8111face16fac22f664a942b7f1a3327 0x3fbddbb2776d667600a429298670d303373e62ce696f474f124e42fe07bd834032c9ab788dc557d22c3d7e557083ee3c24f8267f7ef3f52c46065c7cff9f137f42faeb5d7df69937efc03892e94ba9e7e7a84ce1ba55ce8f5e0f1312da8bfe9f39327abbe59c79fc226cb9406966e4285 29 (by decide +kernel)))))
      (@joinOK 93 94 96
        (@joinOK 93 93 94
          (singleOK 93 (apply_cert 186 359 63 0xd164f1452f7f0f81141cf2bd7e8affcf95e0b26f32a8bf7016850d96dbe60b0d166db7f35f7475c5072713ee9811dcaf6c14f9f7ab27be9cecb77982da02b3481b01e71e6fbaad2c193359a0a641dfb19bed32e07202016bb1d9c12d0c12e9a603f92a7b1dcd9d2062ce394d140e3f13cdea501681e47f334772c66aac4c6ac6689f24ecf43c64b5e20620ea4253baa5e0c1fd13310d88c3b1b6da45421a31df86028128d90bb4f29e32dd227b4bfa2989f182a7602796f1d559cad1a782f4c46ae4bf859de35d1 0x9c1c3ddc39189dba3a8b947c439092ee2e71c75ab66f365c08bb5fefa3bddb136302828562d75b61f07c0977ae69de2a7788b242d1795b6417783db82e7f36965e7e965cc8d5aa15eeb5983ff5b516e28f79dcd8a5daebdf382812c3459e8fd2fdb2e4119946f14701791347167e667289454cf1e84d8f5088ca839228aec681ce07a8d5c55f2fbfae4d460b6b9b30b3deb9047688b84ff78cfad3a6ac5ba072f6a5be62c04c72fba4a2a6c2b1bb36597ecbd0cad271c19e37d5bfb90dfbc96be72feea6d8e0f 0x6ed356bc8346d19ef31edf61c7ef4404e51edb23e1104a37f5ba4d7dd355b4f5baa4d59c719049dfc47bc2bac025551b747b460dff21d9a43694a9892c8e0ae9f5249ede799ba8b510263010c7b392f7619b519eb36279b9dc408d63492a0ccd7a09e01f5625b9d6ff3836d25cc4fa8a1426bdbd98dc80b5d85dad63d36a601f8d65d7398de20ac767beda90d84373b455393849b29fe0bd99ab2a791f6f567554eb1f781795eecc517cb24c79136dff5d31270536e915c62de518073291aec65160b3c06618d 37 (by decide +kernel)))
          (singleOK 94 (apply_cert 188 251 61 0x605d697abfffd2825f928f1fd2453baa7dcc38be6374e51b5420dcbaa7567a539832c574d5865fc7d5f3e35394b0196e55608df16d8710da3e9609a97fb538d8d0888fdd7b09eae280e14726f9d16f671219bae4fb048958c926b04fb9a62fb49090c880cd34f81f05e6597ccbad964cb5faadfa53e30e25ff2f1430000400642856d0f142c140c60a40744f191f18621c82a44528f3b67314f4c92e27fd7e460a8f8a17ea2bf8e0fbe78f4c1aa3c2d015282d2e3d7f3ebbb5b748cc9fa 0x9474a591ea260a6a5b746e729dd23afd0c9c0fa4737eee94336dee027c4ee2f84e2ef71d2dfac6095dd3fa3798a43c99a47478cac34b83579f78bd9de1df26c7093560267357e3b1a8ac7a0d2cf6f087877fdb21b6fc0e3889b66d220deb2270566df7fad32dbce44618a7df26695141b00e3db4c223119291bf61348080bac4b424aaa072f9da63a95c5b5d917036984a82ba88327dbc5ac9dfb9ae54dee5c58388538a9eeb7e69fd480e5c013e1d6cd4ad8551358926bf583f7f726 0xef8e8a12fb0195d5c0fb4e2e20c203823f80af2960e5f4726c53918c82ed8227ec4bf36f24be4ffcc7b7cefba26e62c98b5b0b25ce448ff0f705a5e5264c8a854c973f004d6ddc4e94e2a3bee7bf80793c84d802d76d12fb838505290b5e1852dd353d3948cec5ab4ec8ac566e6995ea5ee0ef0bc4812532b96a8affca1eca4e41993eeee08eb4c1bff774d9cc988d4e01657009179c9d18cb5ca39f5f56585d269c8d259126cd74c03e2781a7427a089073b1fa2ca2a6a3afd353dd 36 (by decide +kernel))))
        (@joinOK 95 95 96
          (singleOK 95 (apply_cert 190 491 65 0x15175008d0e934b0625c0f3093893e01dc0dd1c3358de92603d0da73848696d4709d8b75bd372d6fe6834ac86401d181b5db17c252770a0fc6c7e7f36db2b2f40924493440e144d5ddba126464c0f060800d1e623cab61b0970836f0a5ec8c9bac69a533e576b6491c31526e8c0902f047c9ef44a61181fdd6cbfb3a9ccded65841de1e9bf76e4f82d961a6cd4e1870e128cedf870cd7e6c7ca15abcebefefe1f860a60a9833954bcaa66f33a47a174ac2ef7529f04f7d473c962d106e147f90052f42d5a4ca80837b568bfdebdac678185b0996cc2235 0x1393dce841f7d935bfe0dc354fc43a087ca758e68e9415ec6d637a214921b55b5761fb0101d4c4620468cb957b6e713e651386c5203b99c6fa074681d9664cfa94a4159245c0edf9ee25c8f28b715cd2990d39c071885618b39a550b656f7712d17ce5d1cd434ec0911227d51ae0799dfab79533687a22199584fd6f675f5cc54e7ce1fae5c9059992528463347d9e462126b3c23a00151a45ba3020a954bea9085e456eea0281159adbf94579e64497aed1698f38ee0ed8ab8183d3a2248582c95db2df28ca0eb7a249516afbf1202a12321ad4f772 0x8e5142f9102f4596ec1cc4600a037847374984d92f59387895cb9b2865c9dd32afea71a1450a199fd21142913e640b127f5dbe665197b1f8fffde4c958e07804ea731caed7aaf3d0c27f0d55c9ac89c386556bc787e4c5ba0d2070027814109cb3c259fb1d8790759dfc780deab9f3653f829a451a5a38ab085e7d839ebc6cf83b21c8b6f874c8bf05af52f3a74d556f8d91448c1a53ca106f20f095a63e6009414911a80d6d4f305456b1329ab293d20de1664616542a2503f7aaa04727a8b2dcec536f55a51807e2b814497be17d1e2db7068d990 38 (by decide +kernel)))
          (singleOK 96 (apply_cert 192 811 68 0x6a1abd7f05ff7ea1811aaf7a8fe00c89774f3d94fdcad14e53f1dd5ef76852a9cecbc8e3e6dad1387d34fe5c4f06fc56283b45659a1d6c36aade2bf36914ca016b0fa80cb65c024cc5bcecc3d1e71443479f3966775a61f11e21e29646d8a7140568eb33e5a790fe7ff434f9a552d7edde903916e42f4f5c142afaffcc3c8dbf9468f384f436e3b85f920eee2da0fed924e26720210326696de8dbc9ea6c2ffa9175a69401b8cda348146f9acdcde06da04d2e1e0907422fb1ce3b2568c319cba9c8c3e508e8b3e4b0b759fd49aff09dc1b521d754b5b2e48405435d319dd02cc47a7922d836fc3ba65b2 0x317c962033e90f36fa98a155cd1da5d1a76bf6a20c233c2774f4ff8dffceb7c5e1771e5dbb66622afc49f42bebe3fbaf6538b956f55d6fb8ce3ea6fa7fded62311a0f73337ec7e85cbad71125f92d92fc6020446b45e1400e3c39bffd19033202fc329820d220317c6409481c6642640bc546d4067753c9dd74fc912ecc3ae6820c8471f5f60bedb2c285544438d8c068f3bba5ff7b69cd069cb5559a031daacebf6ec77850a881199a37dd6cda62964a9376fc0a61275665291919cad90b1147b095b75ac49154febb53ac81ce508e66b3b5debba9177b196c6c68634fb97daa5d11eebfe5f9935652 0x1fd1e9f6aa5a09e6afbca1bb91023ebe40f40c1632ad6818a01d294ff6a57275d3c0b15562e81ef50a0004a326f14db45ec4b39058bd58b1f02ed381978d78f54b1eeaf477288b4e9fc269c900f56ba517c78c264a9b9018dca375751003e2c2a54943aa9f068c3ef3c9684a70f2d6c455d68f1a008c0d38488981dcb6241f44264b649a6b51eba2530e9d7b994de20b23f4df37688ffdf4b874c74c1bcff6f0930509825be77d9e3f4ae5eaec4b4879bb22a983dc4166a789139a0d7f98e3a8c98d51a486b217c97ef9ba0c788e9dc0dabddabd22b6cde41a944f731e3aeaabc98be8d9b4d3d5da2a6 39 (by decide +kernel)))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem blk97to115 : SpanOK 97 115 :=
  (@joinOK 97 106 115
    (@joinOK 97 101 106
      (@joinOK 97 99 101
        (@joinOK 97 98 99
          (@joinOK 97 97 98
            (singleOK 97 (apply_cert 194 439 64 0x16abb3c1bd7f698d797c414d36625cb4e1c8c8ab4927f61f1d4d4c95c9d0f4e105cfb04bc1eaf667809131340365a0499a868fb44f21c0a2c669a2321c31b9d9cc1b172929001c9e69015abd04daee6b05d05dbab0033ca5ab006d6f00552834eb654495266deb835ad0503f51bdded17ccb80b102039874bd0bffce4f19f99ace1064f25330f42ffd9c3d737387cfbedbc374efb8699d7c3cc02fb23dbe78a2731b22800bd207907f48bdadf45cb917b699475a6c6c383488efad59c4379fa97b765f0868854405eb061cc211fd70ffb33187fa325cb51 0x18fbfd2067a4725ea89f52c8e07dfb76a5ffa8c82b5628cd1e0f679a1e784c40b908e0d3d7df24a43dade7c646d6b01d662fb5b77609044deed77b5c843d6543b871c0abc20dd009aebecaad86fc216e3f6afdafca6f8cbbfcdfb4eef85a53320fc5abf2192f01a91353b25284ba0df16335b11d89bb0405ca6bab06aa35e8c44c05e6bb327c8532d4ee3a2efb507294f24c4758a1f431e5c165c017fc68d096a8031a97fb029147850a24477207d4786ca87aec72d00fad4dfd849bfb967f24e9deefbfdb063979c2715703ae4a305e23bfd1e531cc8 0xbffd9acb50976b643c7d2cb68f57762c9c68eca94a10e68e5bd036f6f3d58261c6e811831e1c45f2246a4ea310951ed9502084b048ad53b71cc885ac73cad58a4ddabb620b79576d304bf90e74befaaa55a89873d63c227f83da15a30aa3e74d3d206553836ebed409a75d82bffc5fe16be2ada0011f5e192684b57788147331d1c16b64fad4adf74c438cfb7a1c2f45eb0329238e57cbf049292d86d8f06e6fd4c3c4ce439c1b2a606042b26e6ca016a97ea967aedbb2b753242b83a537215a5b7a03236a264196018ae809882d97907d4e8aefb56c 37 (by decide +kernel)))
            (singleOK 98 (apply_cert 196 263 61 0xd0669b1d24fa23e379d3cc8a56e7a1ad896acc8a402398a0f732378b339ce127d7791ca3a52c73867db45ae0134cc4de5b2608f0f55a9c966a9d224ffc2b7d7765e51460a5fd53f2877f6d7958472d8664b47a3bb1222e8e5e4acef08b1a1541c64d2faf0291f7c25ee388d2559791039d567cecc821980c4ca8ceca4b18576b81df215bc4adff67c242c3ea4fdcce38b5036030d487efb90ed90ff5728348a2c8195a944d4262d63eb26ef86df2d91f0842c5ba77456562a3eb351c9a58abe20a8a531d373e06 0x13125fe31ad378a80d28bbed6b47e6a68b01483817606cb74c14b16f2509eb1584fec7d5118cbe420a3800860e1ee036e5f153868d561b089ef4a496e271827a61786c7ca72eeb3c7a95d3d2d1b112b7fd08ed4d06c0fee4dcaa5c0dcdda8013a94ad57c988bb95c9d32a6c410400a32b1266bf698d3d43585cd799b4205270738d658b5ee7a6b18cea14e457a25c228b302ecf8c8aadb093922cc5f8e134a4d75dd7be70e4f4dacbccb31857e6cc39d95d96c19b4bca9f1c3bc2c44b442d4c5aa4367812a6b6 0x6539282e8366cdd7a1100c5bb9a2489139d3cf6b32d6672fda2b525c2cee3f284361d09f249451572ef416ad6285b9d9d776f08cd4fc65655572a43bd91fe1d13c814b2ec2f0742cd6a33f2cf0937c4d6ae2eb26d64025bd7e260bd9e734ee0dc8b68cee6958757103d77c21e8b6f3e411a608d4f77c3baf1d56a72c0d180d95b9a15c97596ec3f22e6eb0ff75546ec2c8d38bdc1365679ba65fde8f31c8e916cc4c4cc4a9893699d66c1657f998fa0e01cf3508538b3f814509f612ddb562a613047376f3f3 36 (by decide +kernel))))
          (singleOK 99 (apply_cert 198 293 62 0x7b7ca55c3d60abf2aa5e4fe666f066e40b25af410caee11c342bcbbaee093919c784b87cb96ea807c7f2579e6977846fdc9693e5791916614d04fb5e280dfadf28e7bf1319ef1ea5a800650ad0e4e4c790ad21a965f181919fd34489d2798faa70ba2080d982ce678a799cdfb9d7496f4eb335682d839371806b9fe7378383923a711d69323c0a7b3abeaaa35b3dc23494c2d2a4114513c7ac9c076a3e822d1a6415633d6bcbba73692eb48ee9440933df2d795eb5578dc0f4809bc4543dc83592a7b988c823058a90ad2f777e 0x933ec85ae6e296d372681bfb86cfa397ca989b0b7ff177d185fe511eb78a59f88d98013be48382839e4f36e81b3e875291905b39591b244c691d9139450d7c49ea81872bb8590bb58b49661b6deee9503eb27ceb542bc0934b100428d4c7473bbcf3792ab739cd00b4479905d6aab911dfbee653ef40a6ea3d51e7cf814186ff10859608728f5837b230c26bb4e9863274ca9667e4e89f3c4ca8bdce454f131d19443430069eda7f60d958679612a7ba268afea4c4a8a3cacadfb8372d1459f330541fc5ac13599e1d8df0f4 0x1a3c52caf9227dd2ce63b93da57f26ce31718a88b682d1b102450eabec8cfda17f7095e3995bd63e502a0d867f2a97d5f58e31b1d4d7e384b153aea30367bd2161c93698fc924a6b88382367c1d5acc7a08213c0ac8f49b701fc4c9467d3b5db2be577cf794e32b424052d743d00add00d0fea28f6beb9eb5a3e52fcaf2f820cbbf8a8ffccf906f8133863565452e52cc16dcb97689f1c032b707e581e10dc06497ede3c9839adf2a072e22b051c1107651bcb7005d4af22adf84fdced73880d410871cd505125a963152cb7 36 (by decide +kernel))))
        (@joinOK 100 100 101
          (singleOK 100 (apply_cert 200 787 68 0x9bcba10c4f6064cfc6446e2176092ffc7ef169ae753ffddb1cbc5b61866a6f334235a8131cf0cb1e0679c6a22bd125e672601fb1c469edd0ffd0946d1e8ab5010574a310e8b1a94b80a9c4dcd39cf97d8b6ac2360c0cacb04e7a2ccc5a82172a68dc6717761f127e5b184d7346d806a7dc74835bcc02a9816dcae5a0b8b0d52d02e1e9b77e740283ec3c843ce26760af8eb8a2d12cb912a36469815cc0cdd6faf262923759bdac221b104cacd1e76ba82ce00b4c75d5fe3240c438533a64e103283124ee551937731fb0a777d115b1875d0341519d4b875ec86a03038fd7fe9790ee7cbe46097b9a9d8bcb18164ebf8dbcd1bf 0x4cac0bd52d3d85bf581ea14a39fbbf78d2be966a674346fd20ac58f4877d7f27f849d3fbb2a2a2a745228be9cee4aaec6a27f2a97b05881fe36a4283002d37c69f674c524e7714b6f53961e654e83421bb9e981ba1f4e6a1f1cd881e4fc6e50b15599487e8b3e6831225e4668f33fade7378222ac7897e3db5d2aab7c4a7bc206191e4dbcbff4fc6e03d3c31a5f309e71ef96c36d74f251e8f7ff33bc6815548b8c0f82c05f9d5410896aeee42877da0028e8ad2620caaacf60a7f0ddc3453bcc74e21fc2d6974e3fcba85905691affa4eba1d47c2fa1ab402e9973de00eb64f8212cad09a09df8ea7b85f15c28914f6afd3 0x2b20c3b0a268da499cdf55d314d4c93972dc1da57650ad506f9583e7f427321c6f83de686d46ae94f5482cef42b8101e51d1aa1b7836e9a557e4a60fe58a56192e23c062482de6b3075043cd35a77156ac934b406c59e90adf3e066c80b8e6e692f2674f73ec525cae651ba702804a9c7583700337f7b876698eb3b1636116d332117ab9907c0a9b23e930280f252bf3586bbeaec306ecbfb279aee781b0599ea8dec197254411b6ad979034cad271a78e7ded88cebe84cf121a05a28268e8c222fe7928fbedfd90d9763d00c88631d2b9b0207e25bb8fd99948d8035255482e40f7c72bd63e1b5233081b347ef8cc3aa6f4 39 (by decide +kernel)))
          (singleOK 101 (apply_cert 202 389 63 0x8cacfc3d72d596da3d874f50732d9735b5fe9450f0d8d69f86b77765cdcf162384cf4fb55fd3dba7cbe2dd670d9323451f848cc9e48a03925db4f1e0a222475eda4500b9ea52ade47a44b7658f9c055c9f9086c5b6138e6e3e18baa71475ff05a96555fce4dfc572522ce55ce581367887d5f53004f15308690251831c5a8c04d654f2255dfcdb570a9daef2812945c0925c69c77897f46dafd83a215f7168ce0fc4787e11f1e78d9cceff8f37e2450799a6595f4bb1df82aaa36bbd3c2118a3bba5a78046a69e963a7db26c83bc5b80a6a7874e585927dcccccf58 0x60f49de62f8b8e159cf6e2d241e2aa850522bc2c0dfba91fa113c2763374435d7eeb73300005f98550465018e4fae58e7d5647eaf85c8145d53d01c3ab7fc9f61f4062eb335ed2b138a422f595ae04e33db1f6e8f1893de1bd17da313cf50b02f69d3f16403ff90f1b5fc955f5c57679cf63bb4cc912db9c72659173880559154c42d9953fe0f149ed0e0d6ae77906e12c3fb283acd1b6f87033a7f2c608994f3b0168db911de561b35f6ac4a46a6c2daaa9316c35f170e767bd33122757999072e722cff05b921d4e18a0681f1e4cce52f874b12b4ed113bcbce 0x3a5b1413459ee9d11db1d08bd59a3a4f097e26dca66759e82217bb1ef724df21398ee8d533b5ecccf6b71eb2828bb6170b8db6f8e11784fd3d3020cae1a2dae062027cb8c942f61bd518c8e968345ff4e6d00f1cdbfaffdfb6d9cf59ede3e6fe6f7eea01158c143025044594a3648acad6b3d90960ab24e2079b43239a4d14b39ac99a2d855c4290713ede4db5f23deaf2ba8a07daee6f953747a583e66c45cd61872453372b2cb688ebb88edf4df8efbd7ed40cf13a73e593004005f6d3013fccc055370d7ee6ffb8148d92b718ace0b7b25a13dd2c4c7cae3fd 37 (by decide +kernel)))))
      (@joinOK 102 104 106
        (@joinOK 102 103 104
          (@joinOK 102 102 103
            (singleOK 102 (apply_cert 204 1039 69 0x13fcce604f7e41b06d7f835ca8a3668467baeb79ab164d8934ccc67a0244dc344c7a50f2d70182be7addbbca8eb5be28831bbf68b90b44d362ddb3b58563656388478b5d3f6cbb1ab1e90753c63d19cbab2932c8260bb0f7d2845320d0ba722788ee48f303e3f72bf986764350f6167a9a17e0e017de16c1b0b4e2384ca8619290a31daa9dddb302ab6b437327ed6e8a93f010230c2582d724364a04dbed4df35df42ee749c459dd733d6f0723e429a9eba475cb15da850c8e52802e4317a49cada5bee26b3b5971a9d8e70a66dd2177cbdff002ec30335f443728e7ef31964cba4ea69bca52e7aa7048c583a2cbe947b7f731f2d15e85c0d6fc4d283eaf1558cb92c 0x6e02f8f50a7b39206298bb686d031ed3545b9e8091b1625a0cc719992c0e111c3f6b55075882bd11f67bc3d17280aa7fd229856d3cdffa2610d1186cb9c640b071b622c295a90d6dbf4dc07d16c8dd4b82455927eca12dccc025efc9c11698c4aa6a53d3c831d48a48acd4f10f2877aeb6d9ffed710101e9dc63f0cae401ca88ea7617b9d4720913e5be6f41bd7329c3a48743d44ae92769734f25e56be335d4cf4fbe6455ca89377c1857735187721633179690e9ee8109cc4dc4df74e19a4061803e56ec72714cc1ec20be4c0105f4ab99b0e7264a5cd94749455306daf63c9307b8b4d97ade087086a1a18d36427f670997ce768fbe585392ad3e23a12f4474 0x4a580b79d1714422fe51965e6b0dd14d317b5f9ff6120a38e584f81f15385eb13be99620e0cc6f1129743b405997cc081b5a6a34a82de2239f2c6489394c9215f8245a4ec0188f1deeb0296cc375e457bbc98f98f74b1554a862261e89ddd79d747d1c0b0eb578257433ca6790d65be1c1af475d70c0192912b61e4c68d94dee6b32ad1de907a4e98bb47435abb065ed75997e0996b097b41483b14b91aa5489c654b7fa5cbbe8e54ff6696806707d7d11c2873522b364578b6f497fd99c31d470d5076e4f59ac112d6a40586c635fb2bc70b893b2abe18cdd62a66b084d7db66d583e45a48cbe6e3d42db9e32300114f3112187a74159f491411d5738df821695 40 (by decide +kernel)))
            (singleOK 103 (apply_cert 206 2143 73 0x30b49c1fa17a58e1ce29d27c88c22130a719e2d8acbf1c7207596c0eb0963cd781d6b556846c6b89d8fe1884c60a0ca0128165fdf78f7d9eee3fe0bb05a1725a418a1245bde812dabb24dcefc269cea28c48ee771704acb1347744b68f8be0af83d0a19578057a67bf95934b5e4047f8f639425d9279283422db1555c428a1e99010d968dd55ccd85b2ddd4b6e10e1e8dbc34eed3d242e4d012460c46a124c21ca243e2dbc113df527d306555e04faa56a35a6fd8291f3e43180a88e23670a1a0008ce9464592d46564b02fe04022fd2eddc06f82f35efb76abedaf41a867047b70e15f1ad396b46eb07c61050c7187698702aacf5438f665cec9398d96abad2c46de00c4a6ab205ea703b488b95fde1517365976d37a1fbc7450bd039b097d9 0x6f27204df7be91594a6dd1cf92d3638b6407febcd2df86cb96c21c3edd6d35ae3e8441a3ef2d71df4d98b0451a9c67a0a0b3e45d40a0127b38cdac71cb3d84fa4699b4ebb2984580876425dc9058b45ddff5461c03648f8b7a522b09d941d2ffcd072b04436a9820c771dca0556c12bb43cd292ccb9d9e451e9c5ba0296ebfe90d4922a484220fef14138d9b834393f2574e608808589dee0ed8358806d627b0c98ea3f25d98016fa8b938e9d43797c69e8244563e8468c7a146a67e98c61692a41e08d0c896ae6de70debf48f867c9f8c0bf596e7633ae6a312a58a5b9d254686f52a85cdbe5c8d7b08d28de4badcf087fa5e4c8b128dace711adc39d33bf2af91e11e475acf821d2bfebc581ec0d68cae34f24fc77c4427b266d243ca80 0x57c109c96076eb844bf872414d4cbaac3cf970a50353b95fe24f47650cfbbf7df9fdeb3be9248bd3ce5a76b8a0e4541addba03cc80800a66ee7ab0784ed1a0db925a1ddd67b4bf14ce90d3833955f2e1e7477fc07a88cd35b5bde1e4222d4419ad52978ed0cd4fbffd84bf0e6bf28082e2eea7e3772e4d077f7d8a3a41ae937a12338ca125dde11479960a2a7e9a25e7523cad8c082e7562bfba758b22725130e3427fc7aaecd69087aa65d5519d853a65f31374abb0152e6aad52cbcbccf8f700410c371306f21fb6279274e26deb3bccfb9c8a357afd16360780e6207d8adb517ea2e56b2f5b9b5d17d5bfeaa51cf21b7c9d86732a5a04311557bf204a178d4d916f49f3583e8bea2a4d9d3ce0dc1c7c32f076ca5da11ef6999ebb13361 42 (by decide +kernel))))
          (singleOK 104 (apply_cert 208 5347 79 0x1add91e1d1c0dfa608814e4a9c5bad45691ae591aec6c77e3e8812935fce14079994fef11a5df2155116f04959c68321db43d51b8bd44e84c302107f37e34983f8156dd07cf7d0cf132512b7e233cbf809c7b8e36462668db90331033329f7e41bebe3979aa243963e18a8ff8a72d4fb2c127e457d6c508a17fa55f6595678c4a6e0b54475fb087b5cfbe461167d4c6e7cb453c03ec788dce6cf72a8a76680021c8bc06c300903289accdf3a050568de0a1f03b61252309a2e1fa0112c87c6b0b34b3ff392d6a797e8451193e02a99159e88bc148bfcd696b70871cc08b5397976416506561990b8029406baaca4dda451a58582f129c151cc09f17cbd5fe1c87ee9cd58b5545f63382a11e53560ad5ada018e4740a58b80c01a03ea40ea729cda6e9424bf09f36401caaafdf0186d2cf9b16a3607b34a4795adae02ba22e6492ed85eb5fed 0x163167f5b0a13ecd44a697c7ad6a90bc27d8d480e7e055e96b437150c76e647d41b42b169b208a02420ad878699def9bf68f0e84f0eea50c6eaa7c4c9ba614ff458a024cbabed26c99cdc2abaf5ce702b4db21ec741de60dee40d494178853a21c34dd8b5ae5567a55b864f68eee51b9c7362d779ee04a9b3b923a840885cf986488fda81d37d2c26f439da2f99af3dd8d2068c0bebe0c725aaab585b19b6bf6e4fad76d2abf4a785aca0c539dcfea545e0e53c053037780cfe72a56dbb47543bc226a643b42bc259392ac50e1f37cea8df95499b39316266a86b53b981634e8fea068adfb1ac0b6e9000d8466f4dd40b2aa16a915278c5f9fe29ac3be5600bad9aa91f9dca3934d69d868ac6ada940e6a9cfb6d7eabae0bd8e17d74534068e03a520272bb10714698eb12c640fd1f18c55f4600a864de740edafe95b3750394d784bfbb 0x1287290279e2886f33e2e0b98a9d22418f826acc6aa6b40b6cb6daad5b0c50f0cba3f16aa38157115d3c8458f9673f48f471a92f15bc5ac9b2f918fb2193b5eda2e685f92da2040cf1e252059af2c29d41dfefff5b4b65737d8bfd36a9666f9603345af30bb27e35159363414c145eea01eb9c4e3337ec4436c0e355837749ff912a3eec51b4ca365d0e2b3051d71da9436eff18e037ff63a25d21e17c678cf2d252fddacafa74117d91300915796a34f2189d84c7e36843ae958e363354b92eba3e8a17931ca65033d587469c5eaf43f26b99677496eb4e1cd1d62252bb1d7252d5a32789b04c8bcc47a5eb0fe786de1b1c4167d399c772595cad148b7a72a55dd99a4fabf99406d0fa148e1de41c0fdc99adfb1ff4ac832500df28d34c6f1604552ab6b52b6b83eddcd6677eba0f799b2d0dbddf9d70e4e300ef38998deba18ff2af55 45 (by decide +kernel))))
        (@joinOK 105 105 106
          (singleOK 105 (apply_cert 210 359 63 0xab1c097592417be588e585bf7976a03110ec1ba7554773ff25e0a9c0c537e44221d878f07e19a26df40c6b86bbabf6057f4b73605f5d4aec2cb857bfb4fb1b0bfc74f072c0ed29ab639974e4d330fe52cbaf2a818d9002cc788d1f3c88cc6e48825a5e31bdba7931050046d074dbd3ca261e6c50c2419b74681fff9086dd78fc84964308cd615dc21cbfe0409ac76a98917adb51b45a89cfae58e6f2a1cc04a6c103a61ab4915e1868571842dcfb83916802f652be9538bd2e4db7a2b326283ed642f929752c10a3cd91545664014f4dc7797a2454bdcb72c65a47d14ccefcc8be 0x8ff7d9a790a235cd713feeed88dd720f355c081261dcde8a4b5bdece1a4e16b9f7778189db4ece88b391a2049ce949a957834a2f9e7eb5feadb744ba4f1ea00b95b39df148987fac1fca73dd7e3e956c2621cee5f3e0b012cbac49fbc38e1ffc22e1ca8c2d65dcb856ed331dfa5403fb072822353edc824a552b52907e500ee76ce35b219a1a95ae7787d3b700e0528c317c4423d2f8b3570303d5ea9a9651e205c8c30b8beee0de45469d3091b21da8e7ada5e18cd7583f4b456dd52c08b4e41a82934c983fbc5914751a831eca6c52be5d96d8be15286235cb86ecabb85e2d 0x334cfcd7d825ff0bc75e7152a9d008d2d7682f55a354796e26af9b5c9d99d0c106fe78d075d5774dd6c4cf8a834818c4f0f6564ee2b6d3c1991e913561b576fb3d5d1f167261a9b469c5fb90477a1c7d3c5cdd53e2c869c2bdbaf2f26000f7d37c258a7d522617f17348642c6416066c123e9500d25519de36f8e4c9fd25d78f23f20a8d38100a91737c73317b88dcee43b48b2fcfee4fb61ba4d3d3975f499f5fbccdc8adfd2d5ef27fa0bb24f00485e001c0d8b58d5bf7dbf10f5d47a36424b6e6b07aa689745608b417f71b6dad12e3fdaf6b9753c08389169b15af668b15 37 (by decide +kernel)))
          (singleOK 106 (apply_cert 212 1039 69 0x16742c0c1a9c907f13f410e7f5185b85b5fa73cf3b467c5f1a3cb361e45051f4e279e009bc28778b48742606cfab12fff7d6aeea287dedfdfd57fe4af21a856862d543c6cfc617be4ca1bbb1d7582ccdc31367edd6ee39e62c2810ffd46fffed1dea312ed00ba5151424ebca3ccb8c0b188c77cd6650d916ac77bcd86967dc7e59dd51d5c227eadefb57c5d63591fc5d770990b0705cdea37767577e1b7e7074405b908d2dbc6998ceec6b0d8b9d03474c48e3231cd532c75632449e343f1e1730ca652b407ab3da711c0d24e9234210d21c11ead5db3db33aaccd87f65955c67e1e48294bd346d413700c335c21a8a852713365277cb0d4de135b973272456640f42f383753044796917e7dc 0x7cf1910658dc67b8d1ad15792790ceea2e53014bb98f198038e6bac3fd54f13a0041657fa700d74e424ff7225536da38db181cf4f6326fd54941808a300aabba88debb603326116375f225f86564a83fc59ad1b3d168ec34780ddc6cb1773717979411e5d7a74caf7e2da334ddb133479b76d5177206268bb17a86e886885ab557d040fb21b93dcbe739dd265e6161c5f6e4fb2f55bddbeed41338e136b8dd45976647f6a5cfb80e7b13a92d594bd7cfde937ff242f233e1e709286f5185462a76cd049b549543ac906a053cc0bd3849b3844be4419b8b0d76250ef7faf412a7218cab549d60ac161e980a14233bb59076baa8bee411559939777f6dbe57f0167ee3a529c4615679622b4b 0xa9c42d4fdea88afc3d33a36c7c986ed70482b1b275a988fc3dab222e25ee615987d6606c46f83b66190e36a12e1b6160da82d284680d103c986badfd28fa9f461d9935f56cd1dca4596579f19aa1ddb6b8ab28380ef58851b0d0eced1fe17ab021b7c749d2bf346c1f1d6d727ac9da0665f308e9bf6041fb3f4ede48981bee07663ddfad5b88e89a2d87f52a4cb4fa7a007e1e3a50d2621f3f3eaac53142ef0ab603e74df18c762a3e442be9eeaaf4070e1e97a922cb3dc9ac8b6d739c0c7789a6c541bc3654b5540181b05f6c7f66fbbc9f9f2b66dcdabeb1646ef1b88bf322bef7032ee71a78fa442fd4d5d76cfe2cf6267442b844544fe2552c27207e630d5274f03c8a3ba955337bf 40 (by decide +kernel))))))
    (@joinOK 107 111 115
      (@joinOK 107 109 111
        (@joinOK 107 108 109
          (@joinOK 107 107 108
            (singleOK 107 (apply_cert 214 4447 78 0x31360a96f7b599c769c343c425e682d5d9566fd201cc7840d82bcad1b5f108af8fe31bfdfb58427c04162786796b9b94dca6678c9ce7acc7d62a599af8317fb9f4ced6a420d250c39c2e80002ead99db45f42fa6e5a21d5edd3c4d5f6f9934ab6e106174b23f94e4a70c4221fced370c719e815bd75467633316420ee509027ac734541af561d7e0262912fc08a73d3745dfa51b72e7e8024cad75111893bf6db1fa36d9934a2db5d323593d38060c4b4a8efc7af0ec4211d91bcabe5d7f441be481faf6f2d9d96a9fff501e58e8abf077541e8b8ed56f2242402c8b603692eaa19fd6d8c71f491ce5c9732ca1276b34b1f080aa4af22d88939253661a6299730d8544a063161bdf3075c7b13c176c67c1a7beee70f2b216f7332d4788067f837018ad4c271f1931d1c0646997befff5a1a7731e327f3178f1532ed67b79802eb0850ae2e16d226 0x31ba4263755df71cadbf3ae70c6c3c0a4ad54818003cf1ca32009195b7e0e0a4b60699de4e76034e78d0b84b07fae68517e51de4547fb6c88addc5ed488d0b9634b30ba172ca32e855e8bb5d4a2dc190a03cfdc996636bf4699a824b8e501bd4ae6c72719aaa0819955dfcaa45f6fd054954075a50dc67b132fe96014c839e26de03e0a17ea58a7706df925b8954adbe88a3e55f99af44f4399f3a43b2ac901cafa47eacf74f8267ecd9be817f5b32dea23f4b1eaf384090bdc90f8497189c960be47e8dc2503db74c6f2ff3a9ea8c3e595030b67e0cd2503d37853d75473100364dbd52ca2a56e31394b8fdc26ed754d9c0fc3b6e539266ac53b405afa5e345ffdf2ff44d76a9728091cebb0a561ab08d3f902c4a5ec81b31f2f2f86b60420e298f5900a4207b2622000b0abd803b6d69570dbf7a4e148f251e9aa85935040413b80b317969 0x1f0172da4b8bdd0dc707932c3f034bf20735a68deba0f9fac4321a137ab9046fef45be4b6c598e5bf16fed375935c8f28b9088c14079e99ca954a7e553b48d1dc23f966a88aa4f21dcc9bc4751dd8399f7843336d24625e4f6342c88ea3a96799c4a47bf9001d26c90624c1a647c6fce818f91165b71989e6de63478813226030e9e8d47d95a3cadebf2e12eebf36e7fabf80c6381ee2e863ca0163d6ab41c8cf02e66a0e994eef1adf39b418b7e983f5e7dc0360712cb274071524dafa521c09ae7d1c53c2bcb9b345d58c90b2360b0525d3ebf9c8eb11ed5bed5081cfc9b1f845a67706acdcf9ff57a043b2e73dcba706ffd39258c40679b24299788323406bb776d0272c9dc856f5fd6b0bc6270847026e710b1dfe277a3abfb01bf003c4aa9dba309ed94d300e76aca18816c29b1f592062fb7d27248a313132a376e04a6f44fabf632fa 44 (by decide +kernel)))
            (singleOK 108 (apply_cert 216 577 66 0xc07b5884d69359291794faebd0266d1e4d12868afb9113ac454c61e6039cd830eca7138c01ba0b158594e46b454a4362de909a9ea985a75bca225db2318040b5eef6a25c5021501034697c144c93300a85ff73c0f1d0aefe567efa1e13c822f7a0807e05eb94bddde73d269b251ce535bf2cf56c8beac2d680475bd4b79c1bce5a8cc800e835aea43c8ba2c4a5efb95034ba4b6f89caaee6292df6878f60a7fbdf42ecd31c0458c0d2a7ecfd6d2684198b1e17b183c157cb4ae9f4c63f8692f7a9279809a93fa44a38c457b243b15f027a5fd5db0ceea0aa035045ec4cebfddd0082dcbceffe7dbcfc348806ad3f3be5413c851d27d2b9b5d18d 0x95ce8fc75d6df3895bde893bb0b9e6ad9aa00aa0560fe55caaa885b56e3fb18e526b4049b540fe6d7c9589f6213be7925f2444ef3cd1b58fe0624236db9390769a1f0ce79f8c62f06bc52917e2a4ac9e1127d1cfd321b5ce173e2667293e847e47a5f3f2bd13cbd86b4b8c09218a38f5557bcaecaedb6c08c033e8f8932342e9c05e763095d3acee771a021a1a36e8328bc1c023f3c1eb4ab844361ac5015976a965adc723281a1e4b1d684de788f576b48bb9d19cfe280ba52449ec6e39e63e9aa7372e3bff877fde2e914b0565cca5a783ecb1ce8baf446e9ebcb810bb33f6b180ac994ac22d92c354bf50e22ff71887606eb829beda182c 0x202ab1f2e1c3b1a3ee29d16f7a9c0b76c2fab84e5f6662b04feb8f2c7a8d6f8164bb859144eb9ead94dd2694e23ce25e60527a1b010389026c78e8775f56b4c8853f495128a4daa690680a43e501f27e005ddc54ba9c92c94ce369fd9683b5545dd2e47ef9e8bc8d3914b33466ede560bd252ae9e28cd25a4c5316662ca0cf86264ef89ab98c55c2addda2deabb0e9f0fe9621beb9f5591a0c317bb01d10c54b1366f0ae0355b287e64a2b74ce453714ec502acd7ecb945468be8e5b52a91924c8ef93ca4428c6999366ebcc3aa848cd3d9324a75351a8fe7f0e8bf98f1b2e1a572c0af5cf2c424d5c14471508ef06507d4e366d7699690b64 38 (by decide +kernel))))
          (singleOK 109 (apply_cert 218 317 63 0xe3d2c23e533a1e31b50808d4da6893630bd9a94c34cf88f39f69338f55cb53acb9fb684853626f8b9ef2b7b58c1766baae1b59103f21c2cf740d15bb36ab03a0f4bc1ca2c324ff029d3201ea2f3175a7b1036542db7098a2db8aaef641ae28e12cf82a685560845ceb30ed6b8ce7f8ef7d6ad5f007d4f64cd96d7d7e0ab1cf9a862d81dd20b382e947d5b093a40eb3f1087e90937d7641c5d8026cf0fa092d787cf00a7d3958aad103819e03d5bcb4ba2c3e8912c3aee293d055b2166126bfd82ae97bbd8d4e12a28d9a11ad11d71622ac81aef8d2001b6e62e36a6eb92699a701d5fa0ca 0xfedf3ce0f633a61ddaeceebbf4c77d152ca8d5b163812df0128a00d8d83f74b61abc807ab8fb07dc59e179bbc97b1de0bf1ec2146c84b54280a93cf2cc7b8ef1fbc2595b52ecd3b1ed7aaf809ba018240a9d94b1da748e456095cb1b35c7aeb0c32e58755648ace58d5f799677d6b9cf2411b885b41e3384ae6864f6ae4f135b1ec3326a4c2346c57a156714bfc84298c084ecbeb09f5759bb9945ec074ba3c5450827cec69855d10bfd17b33121d6ba5c6469c13cde9a394197a0797ce816ab8c4af124ddc39dd3c570985df6f753cd32d3e8dd53a3fa686cc338fde9a47faca2c5585 0xb2f190492c953f3489bd3e882f8ca5c2e36e1822714725d48418cc531818229987ad2e201d37263926af13c2a779a9e3ab2569c8b06ccd9936a14484adb26562008371c5c56a792be3cb33306dcfba10db5c4ea62b3242f76b4a3d956e860ac85c3d084730483006f89076c53120a1a2d349f27e103d1fa9e10b3c73d8fa33a6bc37e3ff7a06ea976dede09ddb5a9c9ad42cc2853a2a3e435ae8e26f2227541468227607fa0b75bb50dfe05266df10ea149e23c48286023373766c4d5264cf694494168471adab64d45ceb7c24e676f6655c596cc64d737c198b90dbcead8ef46065703 37 (by decide +kernel))))
        (@joinOK 110 110 111
          (singleOK 110 (apply_cert 220 499 65 0x3649f4065308a248cebbdb2d83f0ac31811dc4610921aa9b05b7fd5d9264e360dcc6750f14ddd0ac4f46ad778fe49ba2b49eee2529d768a1179edfea3380fd2819a54440371497ce3815861ee38a266a0db90ff360e0f25e430ae4f383fee9c70ffe061e52f34799aa013010a6cc8339805dc6ddd9d662a5e9c05e7be9ed491acd95ca44e5e60d2fb05a039488a413be8a4194840f104106a64224563f9bc76da3d8e827a5681a62c6afe2725e0f0ecdf4a4d50d1c1965d4c699912b3c6ff8cb60133960891d26dfa26ca37f4b0ce9f60885db8b06077924dbe74153b5b188da1b53e4cbdecba2b6cbde6590dfd14f6cfbbb6da23506c81bc0 0x3494ab893f6aa51436f091fd2854c6a1a13e47cbfd4f626c2f5e7bcd72e922f63c86f0087bd069d12b2b920ce4afb57e75f24217489b709264a9671f00e39bc4da136a6acd736f612c9a3a6a2073016f5f4c39b173163fec633aa04a5ce08a0ceb37572fb1f61794c210ad42f4f155e9b6a4e767511c8557c5474fa9f5cf9f2b0298125157ea13419b0b9a391848c498e82afc873252ead3c7836754a1ae4cf210478a8eda4e21d3b556ef76fe129db093ff356f5b5834f8972950faf160b74152e575757633442bde205d188bc514177a7f6264812629d279d6a604b4561633f1d1f036748101aeeb215f47e40dfa7bf4c18c38b3e78295 0x1b64e8f2a81e8fdcf2f0af9f84310600dfbf43bd648e729b670a6fbd2adfb7f0d35c26b5d5bd0e094d5d00f2a324f03f01562a2abbebe47d6182a98e1ce64aeb368e2b19a452d8ecf010484b557a051bf724293210a757de71bc5261058d044ba44c6e83597d9865bd91d4ad60881e7fe3929e866192b075b2e00258c55224142befb527f0ea4be09d914ca42e2b3c48f8cc6ea52f101bb194a33fd69cd69d0921386deb80fa3f6d42473f49d8ae657e819ebdd0894542224c37f4332e0d30117ae4eacb697e7172129ac6d91aa8cd57b26872b5ce967bff823c955259c63963a8c7fa6edb8fe1bf744eb75b556457e6141e5714bed9c2d 38 (by decide +kernel)))
          (singleOK 111 (apply_cert 222 1399 71 0x1ca261df9e00e709c4b806d6fd2efe56a43fd57870407c5206e01564702c0821d96d245ff9f675eb442bb1907f8a1af5a87b90199346df2edc37f44c451fd57c2d9540f1fb414a85058fc6068e1a3ca561ba147c2361039aa4ee94c1a8909c37931df71cb8b341edc1088485277ed0270669ba5fdfb47181b0263ade1a0585ab3eb74435a08f3353ab66e3bbc1e71f4d7e2c83bf037f64e0bc75293ae855c493ca1bc65b847db24c42ea7fecddff818783325570b1c3c557a4e2223618c4361a3cadd5be85e4c231ab080b20088c34eb96b9c3bb404fb30d1552c849709665658b485d408752f40c78c18b0fe67ae92e7ee995d16b670db31615c5aa8c0cdc422a39ee2f0de8ab6118dab3ab3d5a7e1d4785411cdc69aec783e7ee359f94705dbaf9610e60 0x6ea0da34a628cb5e5209de7253543db38148e1f5c7848c6901d34dbdffdd197f000abf7443f4a152659f8b45a10ef4a3ca5649cf919a4adb43dd714dbe261b22e535ffe946c4c8366a837b1b10cd873a44d8a05ed7153b0c283e94f8b1a3408c65bca3a65701eb54e30fdd23b48a99ec6ac41770f216caa28f6c791c4753fb9bfcb9d5015190564040ff148358af4dd039a8a29250bcd3afa165c463d97d1d4111884a83c7422a69ecbd16ae36e0e04be5259e449eb8c7a9835f2a6ccd8966c3ea057b4cf731ab1e5da85342cfb2d6f317979295db9f3c3b029fa70a8887494529804cb4b9e4a458bd552409f9e2648b7bf76f95b4b85418a96911b37b6238fb613bfefb5a87e84a1183d3beabec9beb63659fad173e6fe84182d70f57b7f6c24c17353 0x37f549b0836ad04f5e4d340fb7222f1eb8a5d8462ddbab0dae4b31e43ab556e88155f1be314043ecf4b69d3510069fd06d06034621014effc36b877e5c05fbc76170cea989eafc22d668d2f5c72dfd78404cd4fb41709ec7d47a91916842e4803d4355e86ce79feb9bc434003856e46ec54e30d8c21f24f78f73020228c216854e24aab434886bd270f6b0abb843e114ce6277e7a3ddb8be24c120fb4136e80f993ce5c0f55255f5230d97f08e3c8590b59a821587e3377093d2f104c4862be78fecddc02e0cfd9e66628bed183b6626b8a9cbd719eb856c423e1a674362e329deda6b4d9b2334ad27cbba8f85044e2ae9eb1bc983be9c41b119917372959d549c8f7c450df36b08d80dba837379dd24ab43eb3f545e95ba09f288e9b9d46acd15b6790 41 (by decide +kernel)))))
      (@joinOK 112 113 115
        (@joinOK 112 112 113
          (singleOK 112 (apply_cert 224 43 51 0x4fc6515756a39a982176a457af35f02c37fb6c9843b92b21312d99eb55c869151e67e623e12f56b44d2ac7994552e0801be70f3851b9c58df83316d189c1e4a10c9bd1d35920afd31d5348aa1591330d7579c6327d64cec760ff459f8555f100f6b1851075a1b40247e2ebd91d077e8a86add578341d16ea500cb89b13e70af2d502ced93d12bda939a64e08faedfa2c2cd77e4ebb592841006 0x2c50db8cd80eb9b835a4ce6a797a08554f997a6431b70f0b9204b2c76ac371d8737bcb672f145a37f533a3be84dfb1066a8b09f92f3d2cac6bd5a80eab0a02e7d33d124979df8bf909b843c4adce6fd91ad2f7f7816a796ed7176e8cf441ef4c2dc4845fc6b217ac1aabcfc67544806505c08a8f4ea96851f7c5c80c3d391c271733f6a3bae0194e54c70da1725424c8569526d965c39a62db 0x1643d088b20af123772196751e8d64586c456a5ba81b4d3ec87d4ff0e0c8f4636447ef4fab5256ede8877cefe9a93c12c861fb7a8099941469bf96096962b20318d55df3ed519f635cbaf007c2aca76f1c13b81fc6beaa8dca68db4473efeb7d5faae21f96196633cb4dc7e5c5a909eaba888769be7714cadacfe2225b6e65b03d9b18031f22682e88635ce13161b41452e980b69bbf79f030 31 (by decide +kernel)))
          (singleOK 113 (apply_cert 226 1049 70 0xf472aa7006120526ca822baf59040ee573dca9e6d6984e55a395a72212eca6fba79f21905333d3dc6dc5600df5a8e98f78414bc0e2e6f46f06de741b0cea13a26a551ec9b837b58cf42c2661e6496a6fb55c44f655560862ab92bb30d16a470bab232f3fee4bf10dc658fc0253535ece33779ae8f8a35d1df9cddfc74b1b2bdf7570b1a36df478488dc8cfc9dac9442a79e134338e3efa87862146a431fd2ecdcf8d039f0bc79ad39081423aeca8da390a45ebde51f25d0311b8c86315fbc6d7804d68a444e1d79b388b0aaceeb9ecd280547d48fcb85b2386c53cf3cfa2e1fd82cc19a7d1ee32081cb48b53d5857f8c5cf10d7796cc2b35b4562840261199a5bc6588bbf05f58aef94c3036b9481e2dd30e66ca5fa6e99899fa774dd9fd 0x558d75dcd2339f9fc4406c76a2401af6c097143c4f9bcdf5185cac35879e9b082feb1ef89d5e81cb56a5251b8da082beb4898d9ced9dfe4339a86762ce2bb586d2113c76787efbef85ccfb0136157345331e370056c2cdacb5b50e8798870907af0c589eecef2fbd3ebed3deeece8432c0492c574115c004574a9435dd17b815a97db0751c6bdece02031cdf3f07037a0954c8f0a072315e9ecd3c732c146ac8db9cea17f21bf248175a2d0eb8c5b4b54eca7f3d83f203e5b7f0afc46ecd95537d965cd6e23344ebb5ab32bf07a56605dd6efa71bee939b1af7746649d0a94eac8862906de80d248b43390b75a0fbe70b08c0118a90f82ce25097f479e2415f6485f170f0afe5e1780df6421de1f79a2e8895e87cba84e3dc565a845a6 0x40bdaaf2669fd90d8de860d3633643a963bd81939774cf9c42ea6f0f0d9a8c5bc46aa24bf70f6f25e97cb3fe9777db831e9e14c4a68fcc82649b95c9abe0094f3c34b9be64b151c00694814c535c54c50a65ebc0448b93799f8e7256d4859c678584274496469734f5f420b88238b22a9a06cea40111af545f9985ffcf0b8d10cb531c0ff457e59672df7ce4a6900fac9a9b4dcc2f5a361ab5668fa7a8e1073e37aac0f2215a8b502618d76a404674af6b24743fa8d05cd1e6330dac8f6df1f69bd68e400cc5c3518f7baba55f148fa7a899113f6d8dcc487801da2ab9103df19b57f40e3c2d76aef1b2d6fdd9c7626c7ecc3c3c39aa660c12087bca07e6c085d05701659a0f06f42a838113d30bf7fac874b58f07a17c0e9b75a462a 40 (by decide +kernel))))
        (@joinOK 114 114 115
          (singleOK 114 (apply_cert 228 131 58 0x335491297c5b5e98d330e3ee95bdff8bfa824683d4b4778d756b5306cd0d9516d7acef17b1a11cdd1047a4bc53068f74e0d8de30e012ecb47cb9415a1572dff353c3c0c9b6db630dd1b0b36a6ca543b537a4cd9a17e0d9a4e2b79b2d705be9da088d55a221668db440ec706f9b90ac0f17152cfc966582f1c5a5a0a5fdf171a09f19d880b51f3e7ee4a86f02098730094c78b6be0021339b802718b5b9c31c8375f295a4a8bb4bea8a843fb32ef8a6ad2daaafabadeef5bb96628653404b106aef0fc9490e3a53d0494aa 0x96ef6aed2a034099be3b4a3209ecc4f974a64a4414bae3d62585a9d7d383ee192455cda461f29141e24a2a347b73a1dd28ba59484b8379d5273d71d704b2a4e028d2b469d1273ae2c3f40c89d2d95b08e78a152a787874b85561fe14bf3353403bd9bc9a6f4279cbf051cc36cc00ce2e40cc764149cacbed67b1f1986cd1ed44396e5d3ab1dc66375717393364530521544bb08ca920fd6904e3a413e1199f01e0e58a4b4f2bbf28a9c1eb2383ed176afbd0f9cdedf58b8713ed7f6339965d76985fb94d293ece84315 0x493c8ef59c889b4115c2276f6ef9a5652607c0c9fecc536fc48914f75914a10a683fd70317b2c041ec431a560a5a96ec751ba24b6699489fb317799e67a7f4a7169f1b9ec677cb2bb02520be86cd9a00b10b9b04757af6c5824220e6ebb2e51ab9780650c0118f0e19c75ad80a2e51316de149a9021a125c941ca1c5f97ffaca8782efe0862f757c5c2a208e8cfb493acdab2d7deea3bdba7b69af0ae1550dbfb5d115ac647c859a5e3b6934b0cba709d2571feed11b3450f099eab580881fd42f6e576501d256aff46 34 (by decide +kernel)))
          (singleOK 115 (apply_cert 230 1997 73 0xbc922e38e3a514619d2ae0a4bbf01de64db4b44e73a1c069d33e783aa0796fa37be063a42512a9cb2d559ccbd4e189631d64b86fb62176d5c7302ed7d87f3d0f1dd7313b9dd94226d9d2714423862dffb460f88bd674853f1b342b9375a6eb069753ace1b4d9860183404f086fa68f54836367a8a4acc75a25c118f944424ea06f682b2353f16c46219e9522f3d4a7ecf4c05e914e8b74dce07d24079ae5e18ab9724512ee883fb08a5fff0a4adbdc375a5436bc3f535d5e2430b9877b6becaea6b4a2c07af17d60aada04b4a16cb6a83005aeba5455f157f19d5b29ba72a7bf408b47d8ecb25e8e635f9c3ff614ee026f474c818c6ef719f034ece3d4bf306a6ea202e30f192ced03cb66dcc0b5f587db3c5f0fe015e67d490b760a1719e200e0eb51c6eee572e73afabede71842e7590d33daf29f4393adae9edb47f4f 0x1dc93f4d93b7ef1d1149d9c4ca70b36bd881533963b154ba4eb2232136418012e4d56f5a78708470e9cc0b5d69579662e726e4413944cf911302b0320c3b9e41f09078d5e96c8925d42b03270203098279a82483c5e353fe51077e309c0f8c9da20df62a40210c36b4cbb30d5345f0d3a5cb9c588fc9be66450da9e22408084940e8e930a15ef48eb5c68b4752e1d5a874578612929ed3641220be53ef93d509532725af760a0412968f96021d92791ff2fe7226f6f3bddd17364fd3012996e78b9d6a277105130cf60393b3eab6e9c43a584082694fb7488d49c5660ef22fb1f40dbf337aa51c2953a38bd0b2e6fe1d13fa0bbaf476af66736f76b6ad6453f7ea40bdad3674d01fab7a4b4644b92c12f3b39170ac2cbec8bcbc5f9728d792f67fd5ff0cbddee56bce58ac0f38c48e96f552a0a79d938355942f431079 0x15e65a2058cec2d27a9f0410c1346eb2d374e8fcb378cf9cfffaaa9d3711537458d306bb45a8074d7904e6248c82a67503056bc8ac2d874092d343e7458c8bc510abfcac7b610f864568aea9e5921c552f4aa48e5aed27ddd135895a0e53bcd791a8dacd921c72486b139f576177647621a128f4c7bb8ec14495ff661128495c13f0346dc722788c4ffeb9521a01bf1f07a52fd8d1285d2efbf3513c11558c509a9a147a14822880ff4b6ecc865014026d8fbc17dd7be5c13192ef6702677ce5a337ab0ac9706bd1a9318851f6af452c37f5e3e54074b7767150af457fd01e8ebf2e2c90b133ceb3b2afb3a0b684472f3ed333cf15cf913eabba2e26249d2cb4a1bfcc81fc5e9f34eba4776a3c7c7547c9228022435202597929be3000693fe444e1b6a08a43f47d331e8199f5bbaaccaead53d29b067d97e3f0fc5ced 42 (by decide +kernel)))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem blk116to134 : SpanOK 116 134 :=
  (@joinOK 116 125 134
    (@joinOK 116 120 125
      (@joinOK 116 118 120
        (@joinOK 116 117 118
          (@joinOK 116 116 117
            (singleOK 116 (apply_cert 232 5233 79 0x680366ea1a5dbb8cb8973d0ed64a268dfa8738aceb569934c40d2724f4c986fe6f6f1628be8436dec220e7f4906cd9b4269f4eae8ae86e686be369e976472a9582a08fbc472ec53365b9d5b434c7dfb6dc26520c8af72b074fa22851f23660f880ae07c220b16521a9fb713c7c942fff503298720ce0829942e3c01c20c6ccbf715ff7ae17a5a40a217c4b7ce95f7fb302789d1b952392b907bf68cc0ff8c5dadca14ef563860ff034bbe57735a47f383de4f3256e49d1cadce1d24fe5ac5c1feafa9b22fe1de9c9a335415e5d158799173df90b81e1316fc17cf760b2abd5e745f3f70ede5139de126c52063a07605caeddab8abc73dfaae946d3e17df9a2a490141d22de01a98b16ebcbeda0b43aef509297664e196ba92ccecfb255bafc1acf34acfe54ede0cecb5c06d235bc0fe7cc4f9c41ec602859359447f54583a2d291a1b403f213f894f891e66478de3aec6ed3a3d8ac1635e1e11b0c113bf273cc12a53f427b9a2731d34 0x58b0ae3d77657b55a6710c3252aa16a492ca7b1caa2f2924bc80f5b7da2ca53cd9532bf4daa5256390c1c104406d4ec2b79652e30e0a69ffa82d49d6a873fe192c343b8b29eaf36ed180bc1f8c7f3b67b515dd32715b4a143d841a0a8886e2d638a2f38be031b4cfe361ac0b6e56f41e94c94c4dc4fdf4681f1e44ea3e3fe5b62fa276092272377ae2f1e8d1ade7c45129971301a47a19801819b964589e4191ebc65f70a831fcdaa01a45dc269813b029ced39f1eadfa7f7e1beadfe099659e146ee92e38130da14129d6d47cbcf96bd4fa093f5806d04eb3d0743007a20c68af8b7106d8390c64b32939724497561ac928be95f8c8672798b6d05d56fadd4137adfd2e345399e4660447ab7a57421e725228ae2f14b3d65082f96fb145dc7a5c7f9ba16259a0f19357c314b90406668360f1ebfb6106ba6e1a586d4ffbe2514878a7eb6c99659ee055e52c5ff80ca9710bbf28ca5cd3e971923249f34a3911132cca7c11385ca8 0x2566c056c80232c70de2c07a03203e3c63058baccb1a8f6cb90a6261f1bca6c97240cf4d2d331ad4c4e5c41df5e7db0eddd054b7da010c6039304a73bc584fa087e0bbdcd54e4e3131077e7a47a6485e275d03a7cf780fd645114f147f02293edabd240f8eb0738e464f72b6bc6cbec93491ba7ece20bdedfa3205158d62e791f3b7f33a9ca6d5aa597f670743adf53e16acac2f98910eaf077ff3be1213879407da8d39937e7a0e282d09092a5d708a6e275bc8bc2e464907490302137eba20bb2b26b87106ee6503673d79bcdbfe0fd8517d6e9a60ef4d0b45b34ebc5f4a458de5715aa389b933a0db7152fabf1a348cde5c2d31aa963a3c1727bc23bde95e04c5e5aea492f071d527d305f6f5062a0972b19b3c820bb7a5a445eaca1f7487b48621c4b3fa818fc7170e5c0b1b7beb950d70d744fdb8dabca499a8faf59503c82b8099c2e2dc6b32bb91bc938fa23e926b6a5230279416ca2c25699aa96e8cc439f18b1c6d7099 45 (by decide +kernel)))
            (singleOK 117 (apply_cert 234 179 60 0x48615be1fec93532a1c2217d94bc2862f94c6f49883cc4bd82f90ff0016da1ec7596769afe6b4c61a9b021966e7c555577163ffb8ceb9e5385f5bae51d604d0dd2b1c536b2637e7bc7a72f15f803bd33b7cf1b26ef75d2533a9798b610baf59190955354b081d1ca3ca422fbb8368104da4566ea5ecf3b8df2c727bd9aa354370ab9de861a19e52686110eb40c129411a5ac7f38df4cc7f7bfb493dff9fa9d4a9a77ef61e98eeea2fcac401e89447b8b2cb8866bf5de167dcb7069160644c7108ce72ce0138d982cd6473169c39abf71ea77de01aa900e9bc1909c5e78 0xa8f5b26b77fae7181d9b2c0af8008ebf2afbb0846264a0bbe67d6756516d4444a22ec6b65eadb3db1f535a6ee23ef323ce60e76ae432364354428c5a984841d928770a73a0be8df1350fcf83b26b8fff8cdd2825926c7a81371220eab02e1e8908bed9f68cd1506e9ff14d92c18e8f9ed315552b3921ca064890913ce0f2b66e93369d19adfbe7668dd8a889d1796ffb7e0f7d407bc34a9d5b63e863f3f41dc9d139269e4239a68fcfbc6528add4867e24007151a16e80f3bfbb5b2e99929b03094f6c70fc6fff8bd0b8a27f7ebb118aeb8d540bfb3387d6c18a3757 0x4cd473ab5dfbcadbc9a954c1be99bde8eac1cc760273fd19f5a4520ff7b13587a6d5b2ac10a17c2fbaa6f1c3c41311af0235af209bff8f2000826c7eb67fea4b408a2f9b0cde6bc194f2b7faf6712c11fd35b195bd70cba399c08d6ce6dc1d8c1bec40a1060d6671ebd077941d0f7b9bc31322a6da582e50651de4baab91c37b254cad83471693610124c8e217f16c0bd05e926649a3ccdcf9196e1e58e3b3caf1f5cb33ecfb2133a02186949821ce58045bf3b73bda7c5492ae2a33690d31ea87af541e2c0bef12fcd11e9de7eb4b72ca9d05223bfd3fe4ea1968ad 35 (by decide +kernel))))
          (singleOK 118 (apply_cert 236 271 62 0xbb6be41e7ad66cb9e7283133cc0b48c3fb8ac66aa390cebcd460c6f0972d932c8cc42d8184169aaa72170bb3b3ad2469c6e80ce064b58a8d2186c49d4ef1d2212c5c616b64f6c1315a686cd815a1141572f99c1f957a2844f8d70d23fac7681deee223f478ef8ea5cb70939960a1039e3a5049904cbd161a62445c392ebf9d843461c2999905a339a12ed800e048befc2cb31d1d9845152ebe4e9736ca7af65f157458dc1061a1ea8dc9ff7d0cb0b509812217b3d669953c3ff4a921b8294ebd863d1ec26d1b93c87374596074fd53f91277b6a2e792f970ab4d1158eb0dffb01ae38e1c63eab7b291d353b99b732c90b 0x13639c13cd5a335c9e24c4672856bc53aa698d415ea01fb66ff37ad2c60dc2c2510f4a219f2a3644e307ef0f1db0c2d6d9f038761a668bef804f9e5b53df9997f9eb4f32fb28ad7af276418a4fe9e68dcbaed0155e46cb30b5a7835a29cf28579019d8a9f74c33efe41a4ca6a2bff0b201a8c328b99b6f73f0ed4e7c634286462dd52a54f62cf1e2a31ceb3a15e63a55ffe0dec2bdfab5b481668c388948cd85e9fec474a5df7a0d0132fc55a2602445b08526ed66d27c170c4942444ad52526aae92975fb2968670a6252dbe88eb2cbf63798b242e858ba62f362d5e36b055a46cef654cc3032f75cd3c803fee62ac6 0x1229a6d5c68727c514ff8a60d35b6343599f737b4d266b6dc1455d3e71e61f308aaf1c10493375d44c13900f0b3cb5d0e4db3352d16ea305f8828776bcfb12a4e2db113ada75409b3318df626c7d8d3dec407fbc026f33f846d79041132e5c6c9aa76e17a13e0b228f5e5b0eff54e451eaabbf20b9851535a9d47d7226598b9812ba7ef4da176b50daaedf1a46750b672e4651536df8fa7c00ab9b3da615c6d2621e799d95be049786af44fac1a2fe47dbabf98eaa73752b36bbd5ef8ab0c4d84dd592b8cef3e5ff16f791a8a0e9a40eb8de512fdc7dfd132834d3c0c48d43fa35b752a91f1fa5b7b65158d94b231c8 36 (by decide +kernel))))
        (@joinOK 119 119 120
          (singleOK 119 (apply_cert 238 557 66 0x23f1aaedb35b9dfb79a232b38ebee2208baffea056193fa22ef44713470cd8447b1da3d0523267c21ecfa09ea47014498b3f27ed041fcf149f4de0d09a518a048dc4e5fcb7d37d7ef0cc315daa1218773bfd5b767c4e3c8fc972e4623ae79c7887c02ba4f1878d85248dcea11559bf9185f07f0d2bb2e04f060d4421355a40fb87394c0230d1bab9a55bd0f6e487187a05523af36c009bc58251ea028162a29a831205d038b788b80f69c519bb687a9966c9d10d031868680ffcbb2201ca9d4179bf542bbb530150715d3a771356d29f66fb6c18cd47deb06e2f2164adbcca388d84a1b080814c70cd3de418a9e0b52092b17f6cc0e1a7c3a9f73f36e5299951d77968731a682edfc278b0b986d1685e25ae 0x1ebab150a48574c9a171fb424a629086aeb1b6ae82779a92e1fae79ee67cc48ce697b956abce1377e0efa68f1679c9b3afcbaf867158bda0f7701d47f815dd2d6c544fc49cdd91d91641d47fba3431cc42135208f71cf210bd4c51094724021470d24bcd8e75ad3e249f335443fd2ceb6dc9233ce21e135b3a1fc01694c4581e4e3d35cc263813646260eccc99286d0d535a435b062816472492b16328574159406f14d69527fbc5ac6d8d9f8867a282f6a843e603de7354ca94139bd55ccbfe79d56bfdd04132e4c83548efce7fbf15fef38412adb38cd6a3db5e49b03df144f81f68f23f72723d607a47c3f9b64e7fba89f84441bb42f76232dea26427403ae7fff2de1605e4dc645301e6391ecc4850 0x5a2016849350e79038b03341f9f62778a0c5ac48add72cd246b924f12d58e2221edebe2a4d8723aff02c353a0c9da200258333467cfaf89ee72ca052b22ce919ad47303e45167ef307cca8a77ef1c50369f6558655c567e00230214b33d75206982aceada8c45b3e9554061a815040da9cc4b113d86d26aed6743999b7b03c71627ee46c62baab1a50b017e7096dde1c6d23439285fb0672406913d0d02177747b3ac0e38236b6b33067d2ba8b9b9f31a90199205d347fedac9129f0599cc72ffb6f3f85bcfbc0e4851a66fff113a5f1342e1d25ef21f53467e810a6561c1ccc0a39f7246e8710beeb2412d82d78fe78143ba243f4e9846793493c39a9836255e235359a8fd0a3c38864e1e49ad74a305 39 (by decide +kernel)))
          (singleOK 120 (apply_cert 240 37 51 0x191a4d99a2ef6f8f348299b3c493c983305a18d53262cb667ecc20965d637fb1dee8c67c43d679054b6337f6f7260db2d6885b2d166826be027c7ae49e3d1e15e8b1b19b12b03ef0de263c1e2bf77ad5b8989cdc1eccdc218f9a21b239d7d4c32c91bcd8b564e730ed5e325df1c7c137d9fff67f99aa4b8c3533effb5691f7981e2e1049374e4b3fae550399c2fe67c4a4ebfca60a195d4fd5d038f79b07 0xb980ff539c5a4e2615a27eece1373959c661084bd0d53694096aa4706052a5d10d88f3a72bb141409b7ce9b7b55594657c844db30927974d157d1e345260e0dbcd9452159a397243274d54e8709dceac4bbb6c45cb9d1465674ca52ff6d046f634264ab66f30fa488dd917468bb47e3e4441cb8894f6b9e6fae2326ec9a7596a2f9521b41c52b9d6fd4799ba55d8213961fb917c7ed5c418c0bcca2dd4 0x76109a9cdd2be03e24ee500e3c37c8adde98d4820c6ab3a94c0ce24e212789cacc15c0851dbe1289d3a02cd11cf73dbf78d12030e35ca00407cd50aa70f6fe790cf275b048052510bb3e9ff5f03827aa6731b7c6f2c2bac89c3c9136f5a0479c12f3a5d4d1687ee4d751dd5045dfc44f8e76f6da02675f406acafea761f241e1e1834b731a2719139d63929d92230007a19a4c11154640560c6575007a 31 (by decide +kernel)))))
      (@joinOK 121 123 125
        (@joinOK 121 122 123
          (@joinOK 121 121 122
            (singleOK 121 (apply_cert 242 9337 83 0x4267dc38ac2198530916b27a0c9cfe0ab8867e93e25395f49fa81f0e602a3de6c6c3eee1507a27e3b6365b3c50d6885f7d2eef41b08f7e13ed8e39a3c87c5624df7e5cb4504b7dab2b70a5f1268306fdbc80871ee940bed0dce163910acd562ad80a3ddf9a6d65ce657a4ef12801347c5abbdda14f0bd6a49baf63cf7680d4eb08fe1725dadbe7e26f3b3cc4a4d699459e78a280a64dc1b1478c81bef6068213201243e890f68f92863cff82fc70ccf65d4d5337f4d5150f6bd055bd125789c8c5904e49b05eb4da42e1d775fe75a824eb2197e8fa6cc1a59c6083dae69e11364895ddde327ed5343fc4239b33a441db355babb0822a2c9131a667530f97b739af2a13dba9128a51be7877d44d61fe92ff1a2a105dd65635d8cf88fa1a08558c1b6f19b5c57575617e5fe269b35605d01073a1af8d8f8c35c22b5812dffc42ce1189a15ecf1eca8ea7413eee2ae9c66e651cc5adfb5a3382d73e94b8c7075fb4d445de24fa516d52a3a33ee8c5f43f15349374d6758f25a0066966651349cad0c03daa3c2b666288b50173407fc1933a5b32f 0x1ea69e613dc2d7a1df4d2c03c9ce97deba43d7244a0c399070feec4ff7bd03a89c52305500650cae96cbe915d82be8a6afc1c2e185d105b0ff791dccd570b0c63c83255bf8063c797e9d714380aa12e69acf26faf25257860b72f47b3ff6093561529855f72b961565097200999eb912ef32a229acb2ad8e2730f24390d3b0f8ae38c9f5aa645d70c6320f9ad5cf55625b5a12051ab0156942fb1ee28ac698592ac020552b656c686dd81255c556f0d2222e3b34fe721698f562f5473df25aafc84a4f158bad90566ccd61591df9f7e888764fb9df6ed244efabbcde8e33dfb703223f3e5d9ab5099e9f38a1d1e26264bff6dfdace718adad7511d09296fe08ec238c53a20df2261a3acc43f4debdc8db213cb753140c5156cb55fbaa544e0bd6125d7540190dff38d4eb1bf8b77aeac0727b10980605c40e5bf56e6bafd4156eca33156e4aef41a8d65f13cc8fa8c7393149dfeb8eb13b485df444c8f2803ca337f4214fd10d35412b19bff5c1a60c2afa1397822d9cbcd2e090b79437af9e0aa1a4c5e40bfcc134869caa594fee99082 0x3ed56d04682b5ff1fbdb138aba1bebff433e71e3664913d80c1cdf1f3739d06f840c216e717d5e90588d97c6f761f5760fb37a1fa4751f532d16fabd0cee7739d2d571122a5e09a4ca0dc51df5ccd72131c72809a28e4e6c1838a042fafb6382c2553c0e71a1ad4714489e5b9e71cf30505f0b3a65b1a0ed4e9fddef557ce7ca007d08e742963424f13cb080c21ca7f3d7021f4730ed163882402d09f31020b45a106fb86603f2df7d3307ea663d8ccf7fc4ce8923d2e07440a62e51e92a27c76f0984910cb81b435f10bea836b1ad0d70848d7d5d49c73659d51a3682a970d23bc47f709b77cf3faa72116f390190a7748b338cdab57e5f328b927411869f7ed28bde81f153143b538624eb07ae3503f52d21afa82e2627f20db92fab6923166720207de5ef77f341d914135f0b9f384842ae5514eea4ba6a8b656ca87c2628d987dae289c03d8da5ef8833fe5a8e66f26f29cb12a1de34dffd349f5312b9bef3695514791f9648e690972d0d15cae27f1ef97229f9f4f4c5327966af721a5b5d1e5aa6249c2f83b08d602a730776db9 47 (by decide +kernel)))
            (singleOK 122 (apply_cert 244 2161 74 0x215e2faa4f7a70711f0fefe5db8655f6e329ae089824c0ab0d0ecb03843532c83c06c68b79b9ac2cf67a537b0dfb2c2a2b9e54e569363fdca0b53223da933cbc4d704f4ffa9ae81a0ec414da77b75fa47ad8031441611e9b7c2fd7192d2a3b39e910751699491744102fd6b3de0f5cad2d2a49c7f6447dd39a2bdb7c0955741c4129bff27813bb3fe7cee37292977e3cf0b66425d95102f1c6bb261a1a3a9e3ebfd71d1710d22ca60780b9573aa5a2ebc3687f58d2df2965ecda10285a2a190b8a933681ffaa0745ca0047f937181d7ada4c2cb19d59d17c0402fa51f238637556eb13a1e4f816bbbb41fbb56979892f82caa8f906816637d49f76a00fdcf0524407234a26b5e5cff8a947ad5bd0721709f76cc7b69b38be9558177ef86abccff1e922e0f668196141330714268fb959f04986518b3a53c1a3f7e27bf73f13c4c1e3c2edb6d6baa6068f51f5fda5619c20eb0698e8 0x4da21d3f7dc80fe4c6f80cf7dda81c32f7b566cabb424dc11c9c60b11f50665adf603e31d43b8e7bc3d973095fe95445006a7f69d98a9a11328566a5209f9f12b66de87f8751af7dff04f2a208617c4afa04e470b141ac5ee725c9ab3ed9ab343b338833dfb3ef63232364023feb37cc52394d130d8da9b01685f5c7f12e976f58435e3b33db1be6f3f8908ff8b48352897c0c92fab4af9803d1355a4e4b042076246e59b68fcee9d7fd0875952c0ec92ccf67e03835fbcdfc7338e8eab3de354d3dc41d07dfcfb261c1a667c081646bfe5a1e07fd715cd353cc9682323b9209e53f02a2eee24a00de7eb2dbfce501a55c09d6a2f2b78fe99291ee97709707bd5ae01a27c5c5367247a2886a5067ba61cff7a6fcb9202c8f86cac1f7387208abead6ac397196fc67c08f0011b8e6340801f94cc56aa66648de19ca4822b18bc3aff873b1ed729d6f6ae427f9335f62061be1bd6 0x256df86afe1ea26d6a2935cbe9cd8cd1ec41b9bd4b2d9785dab47936f59761286568c27206b8c0aee4a189f78cc7112d624a9fbe0ace6d0dcb1e4caa4984ee7771bf7928e12a1c5f6b17dcbba328ade1fd2d1903aeeb101098cd30dd426aa8f0fa9b795250da2b3113624d95204f2b23f17399c2ed5e101815796ba907e7048eb477089c4645bca7602b5284239935d5037288356ed9dc02455f182e16eabe9ce91e152c974503604142082869573c1ffb8b8d8f12e824966e0e4d409eb2b4d1b946fe52cc0843a53e229f3acc6bea137956960617af0ff05fd424304f1f8e8e8b6db3815f9c2ea15ce36ea5631f03d5cddd1286eb2d9bf003bb757c82f62dd64ad32699f05e0a71541a3900199f7ecb87053362d3fc2837466450634beae6d6e53fedd8a8d39da693ef6848871d10e850d77a8e25e66f57ec3f5f6de4b33374b35559c9eef15d311ae66ffe023e4e30b56b61b 43 (by decide +kernel))))
          (singleOK 123 (apply_cert 246 1291 71 0x775a3e8c76cb81720154552d6f8ba4f88f683c893aab70fcf045eee1a84a42ca4c698edc0d599a6f47c3ed47774f57a10fed81132084318cac62197c05fa37c617e27a5e6b73e8827ac0bbf2718e9fe660865a2fd5395e5b07683cc328666110d6f57ef1e39f8b6b2153104ec9c8f0a3301f79e962e6b3249f57a7568a3414f64c34c6abb9aead8075aa76cf3819a37ce17123049ba666742d45fa9bf50256745fcfe9eb745eb05d16e96c25b55560625c3f08ed1abee1c4158d472e58b0f3535d88b5a954e617b6b48eb9f5fc5aa4bd0c64cc03c32ba156412c62e7ed58954766d6d0c5ca27401f929c151271b8f4952f50cc7ca1784e383001d6eea1cea871b2deecd82618a2d1eb0d61ef0d4cdd9a6c6328fc0162710c09f28de830959e0b7978f26edb56cc31fd5ef835279ba8bfe6e3913166d7d1247efd794162c12635d 0x20bfe937f5f055dd968814ec365541338214d4e6170b7002884c019b156e4d027984806ac3a360cb77475a3a69ac946eb6c463bfb5e65be5a999a15b74001f0102c8fa01f112affd0ae081697eaa2e9e955b59ba44eaf39ede414ad56f7892a79a6adfe4c631f74a689ee874cea7320af758acb2bf4ed7d53c22c60edef707381f6c381b7e0725a47660b5da4f08bc5bf8d5b1a60c1a1a8922203a9d9f4a499e6da5c0acbaee6e0a60b9b175e7efc463c9f1abc0a74b971469503f499aecd41c9e566c79e5a500b6d46287bcaf0eb995dbe0ada3c41feeb4bf53553d4c945a2d5a4c098a777270102b3e45be92f81ea0b84a7417255b5fd2b5f315c14040cb6dd7ad69036086a628d355d91b1d7088345d18f159b1b2a477d0ae5eb77c8519005ffc426dac4becc4bacedc4d165de028ab4360dff66551084d0a2bc14a60e82 0x504cf78513ec845ba82998e552ac2a176b12328175f999479aefadf38ff5d4d2788a76898532d81366de3c1dc7fc511bc4c3dc7ca0eec4858d788e3ef7a260ae34e78986d505cd7206a7631ff84f418c9e44c1ae4ec0241fc565fb4ff8ca70909301bf8a48e357e28849ea1970a11f19a01f5cd39b25d44dce6c4aa71a3ee45750c60bee9a174ea76fe0b6a2959843bef4f6d181634529579c467a4d5fa10d86bb1e8149c99393dd2395710c3f5c2da8b73fc0ca605509d077f7619942fa218cdf715327076f84cf0463891aa50aa6151d4ac6c82ff484090a919ccd6f85c6e3dd421e7355ac55ba958cfcbdf5d618ba2214f4b5e37c5f0741b1a62744297e65ac4964213f9543482a5166fad3d3eebb5ab24103bee5fda7e1813a04cd80c9e0255d7d507825ff065fbece1d8d6cceba8db62c0ad61f3270b441fc8d6aae21 41 (by decide +kernel))))
        (@joinOK 124 124 125
          (singleOK 124 (apply_cert 248 3217 77 0x1d566949b1fdb44254914ca8fb16d357a93baf3b867f4867dbb1234f25222a309ad7aaedcc64d77b41344d4806bad032e88345726640a6d63c6b33d58dd7ffee51c0582d1e0df40b21ec8acb97666e5e10ce2e1f181907e97984f33ef0d2ea84a81e6aa4da698d8b296027fb8084528e82176e4767b0389d04a62488da5433e1428600589c5a583ad14bdafd120dee56ba9897cd3ed50e6e5ffc6f0c026ef50cc1ee5793285ddd8824d4dba0fd3b5b0f70ea15652d7a90aae9785df2a6f410255a6411b12017dee7b5e02556ae840ed729cfaee8e247b03344bc785cfdcb162c69301b6b192a04e26ba69ea1cc14436306e9b8611458bd0832412ccd21036871e93ed6a0bdf134b59277371d5e2f9daa4b66984577cf1d7f07b106c1898998fa70b2674ec15c4798dca3ee2fd37ef88778f69d4b2da2414826200b29a1971519a7d02f6c3470e4e0927a26ee5879c6d88345cbef65c7a61b80c30f3e000840c551b57ccdd622ba499957d9271 0x2b289bd7b8b5a56eddb88ee2fb114006937ea83081bc91f7780e83a3a37d324871b481652eff195c9b46d33d71c8bbde07073bbe26628138f837d3da510948a8bb7dde35bde4eabda8537a5dcffcd2c23ec043a5b8f0da7875dc6880647ebaba8078aa5ec75b5cf1881a161c435c159e65b9cd86b1b906a661b0923812c7a702365be6f451d4e8e0231e2003c92a8aa3d9ae00cbfcdbcb431b153afce57da03ea4d8f3ba2535ce591cfc6ecaa530fd4c6548470ff9f279a50b45e8e8d449110dd3a7013a4c26e3d6e7ce9bfc3d4bebe31bfc70c39109a9d733df1f7d090d8583d3b65670e4720b30d3553b1d98bc25ba3297f31627a40490fb11394aba464c580ad61c02412155f9f9bb2473838c6fa9a34514305929076aa53e007e3be1c98c6f6f5283d31e06defdaa905762f2a7425b049940d4b909eb0a776b251e29213e76fd7f88b6fd60138bc195cea9c6b7dae7023ebee7c0218f2cae7c1874922941130b1fb4f955eba911ecd1 0x156c40883bada25f14fb66a93235a35a9d3fddd1a62f7ed3ef8f01f23a3c99f0b1eae231bf310fd8e141d2449e13c3bb396f7046098972842aa8d49033e314ecba42654431a1bb2913735c3e08414b418a6352f56d7ab12f981b52d9b2d0f785aa6049785a658833ed5959899f067a905c53aa3bd1165ee35521a603b59e05676b01fe035a2ae19a20b0a677b0315e3c6dafc5a52a42c7b2529d6f18f49ad66d038cca753173fa14b72724a2db4dacca7414d6d22d3fcd3f329021ad894a9e9d3e96f68625c5e16083a273bcdc3bc4b02e704da810a65d87619db6c2d9db5813aaa616b030fa60bbcc0de15ebb95cdf5485df32cf1f6d85376e8b969bd678f38cef47c428a7bcf36c0b055f4a14122042d0ad896799014e5df5db3b2ed855eaf75760db690c4555d6a46713e9d36859de571ca2825aad43914c3addb766900d43ed8935f90f8961fad017b231672a997061a9871122c3bb5dea5bac39ebf59af86120d06502737a99acf6f 44 (by decide +kernel)))
          (singleOK 125 (apply_cert 250 137 58 0x1a008406adfe188a89a84efef584965516f1de6acea12cf7c6208afffec4b58ced584b0b35b4c244f3ff6249eabc0f7c10dc582fd63090bdf7b7be276df945396abbdc18880f29e648bda817d8dc18c50000cba16b71d656338ef0231650d26701db8e40d4310fb66a791966754d7d8bd26d4c5308e0b98398213523ff67de2e7f95bf333f2efb69ee97071bca7cd14fb1905d8f3612d1c2e9333ad05c071b63c5396fa099ffbfa9df48c0ed4f2ddd1f573ef2f80fc6a326fcf7566a805e657006760377f0248a4804b919de9ca664b1573b4b8f020b0ff083311594842a7568 0x5140113c4546036d30aabfe7d9d8301a1d62399b8761134071283ca2173f1ec76d8e6717e515b583e6f00c0e7a0c7314e3478d543f5960cb978d4d3eae1a30d6bfd2e599019d7ab3f4443463977acbb734efd1bfb7996236595b066e5458d5e694022ecb50594d609722aaf0c522345d2d0a68217650f38b4860bb680741edb2d3b32ca0ddd8811216d5bed8aa5ae01988e482a5deaff41092a346208a6f69c8450f85866f3f9694831e6be50377069ea1e438c0580a51fa8d5f2e26840aa82f7973b3ff0d9bfc2944ffc67d77dd3008e33c94ab381420aa59042439f3c110 0xc306cd47d56bc2590d61aa06b16e9b9af889cfbefd126c742badc93675abd05406a1c5589633b05bc0d9ca472a5a0d99194be3c51ca2f9197c5884837255cd05125842ce321ed1e0a59d4fa54e78250b2e0f68577a45e32aad9c7a83904c50be0266e853b8721acc8d8bb21bf99d12cde3ccb7e518178c6958eca173c27af5b96fdeb24edefc3b9a2afada38ea957535ef8017d093b2fdc347efcd90c8d50030ba8703691f32396a2149420f0d5e01c8ef1e497be38d06570c5288c76bc13ab79149e5aa8d7f121ac1e5926cbe15dfb1abb5e83fe9698b1f40b744ac5a5ca 35 (by decide +kernel))))))
    (@joinOK 126 130 134
      (@joinOK 126 128 130
        (@joinOK 126 127 128
          (@joinOK 126 126 127
            (singleOK 126 (apply_cert 252 1657 73 0x149fe9dae28a24b122799c5723cf4c7f05d624b847bca7f991e93f267b468b44b6b448ac8ea700a8cb598fe537aa188e5335edf6fb269face1c70ff901fe6150f983cfaad6959566e2b22e8d7c1a29bf878f8e9936f0e46f9f173f6640eb793e96c28f54c054797da347167e0cb73b72807c8ea5f568cbbebe72d338d439e7d075599e862e2cf59b2f825e78a1685bb8c36559b232fbb75d1f10f7ce0d60244d5cabec92a4767df07f9a2de6b270325a496c1ee228c0b1467160b6d02a2f6d72e9a53225ea1d02a683961b3dc0fb6db646b9928b379862894c5d1091a72c0c356ce8590929a536529fdf7175d2d7f2ca6a772f37739113697a09439034e239cb49b1cb61c64d80563c730bbd599615a478077a2e87d8adb36f217543cd2296cbe748538c336f18c869d6ff4c94e9f6fabb4dc1957980c0c34c1c62d6128dc7de8fcea4fb6a2377b8e84e2bc0c5233dcebec4d761 0x429a88c8f7ff2867aa62fbc5c50c62137c41726d7bd50baee7cf9b015ae33007eaa587affbbc8b3cb3efc02fa463ee41f18f9fbfa5378e99c67ebc4d49c43d73d339a5613dae5809d2a4a9fb6395b1faa072660420c89e40080d3a4cdf9c8b460951f3f47d02c57b71074b211e1d68b5ca34bb83cdd69ea7e05b8b197c693f0b7273dd5d40f1afa0f1601123a910f00c2da58d5ba163f3d60d4666a44723be23a6e12451712645e192e5b0aa24a5675b56cece824991d5e30920455693857c20d98d6f621bcc5c9fff13dba3040a2340d4afeaeb3e3954f9f4afd706dd0638657d791d372f446bec03699c6e7a15b88ed29be087457e85b5af0f4fefa28287f04b6a68eae68e400b6216bbec8e5d2a550f9de7818991280de659c7cd1014e3b7a76fe2a9c783462fe8915e4b7021ef8402e4ccbae168f8ccf164f916785696eb70e78fc29b77bd6503aae8ed954ea61af8060 0xe0be7716bcaac6119d4a2c0276fd6e1d54ac18619ef4b586c26f176295b21acaec62e01c6a7976b6305ab5a5802dfc146e5eb7f453585d2823d8d03c3aeea9655c7d2e5e4dce9f780976d521acb6f5adea2675317ff2fd1113fb974088ee4db95c732a8f3c7eadd353eb0b8cdec228d8aa53ca7ab2d616e20a9174a8245b5cb44ee88b6ea12b46f32bdf3cc809e0027a64ac7411fce9e92195bf37d519acf54c79fdb14a918ed457ac1add254fefbb3db0cbcc022f7d2bcca7f8e997b1ee87b2b7c8bb137ea5c7387fc57f93708bc5b8d3696f65655ed712a59bb382240c768279518ce5afc97a6052515da8f0023138aeb35a978130b95f1c92ec3664776515763e28c15e86eb29b1dcaa2fef145db4a60ccb04b24c7b5ddbdd13bab3808b76ecd987f3910bbbf9cfc3a17a6ead80cff5864ae8b29c024f9c59e9181b2f9657239008fa5c458e0b4a5aa43ffcbabba48f2b 42 (by decide +kernel)))
            (singleOK 127 (apply_cert 254 89 56 0x3714b18594fff184150647a90a9b95d2cccb532f323c7f95bdb438b13beab761e42bfcca456def546f50ca93487f281f4a84d8e16f66d11e9884b5eee655c7b27a662b8d102dceaa65e440fa5ef2348801598d7e4802be58ad3c0a1cd6aac7f434018c4390b3afe76ebf8829339dd6ca10195211e5b2bf12ebaa88a5d205db48015bed22d7278fe38fee5eea799f926cd3d382d7c6f3bc78ae00a930d624fb56ca0b2594a2d5a182b9f3805488cc8eccfb56a01c685376d450a027b4b0f20cb9408afd91ab856b7b6b7c4fb007259a4 0x112f647fb8e51dae27d03d526aabc22098952ef029a6b0b08da228b879e95f2f7ebcbf43e107c7b11d88d493b5fd2125259889a3fe6f4843bdaaa49b64ce1f62ce127d40a99709d9287e03d78868bc0c9c44a4cfb30f61a833c01fdca3aa62f5182013c7ee7996f35f68a1d252f0d718b6b6e6a2a1ebd06e2d7dc096bc2dbd69c03c53fec63ea3f214d8af14d2fb743b640230ae0772820900114ba67136160aad88bad711ca99d8701eb6d1eed903ffc8beca01c427d09aaa054fee240bbbe21fb77a78bb2b4db71c709e19a1627b 0x56463e00ef3532c3b83351143e25871e5488fc1ee6a30334928a35a4ec4ec1e30170e6950eaca770b3203797e3f72a0a4ff34717e50bd726f0d54bc6a7d46938ab7270d8017f96124312d80334192f4dd46a05b53b9abf68ad721c426f545ce60d2288d7c2dff6f768c471613d9c92c204b0538a551f79330656e2bd5ac31a2690a02bd5bec8af7839a3222971165b77a7773bc02acdb233f67302df338225067ba2549cfac1a68524f08a703f4a76e5239440e72e0a84fa6573ca6b37aa6a5d49d5c2ced7e9d4078dc892ae538c0 33 (by decide +kernel))))
          (singleOK 128 (apply_cert 256 1871 74 0x1475765f1d5d930e04c32a5b69ed7811db2bb838c3d4e44a461b76260bff29877c3b720dcbdf96d8921bbf6d030edf0548b10dbd6f136361a97a5d0d8d900d06ea8f6ef89d643b2c73a16174e24868c97c35d7e6caecc49231772b91eeee948eabcc47115671360194f40508471a8cbe0ff22e144ced8dc28f6d788783c59515ee1d5ef2719400971fdfe1c28fa9d34d3fda8c87b0fa50033acca95cd79399600bdb67be7429d3d4fdfafb9a3312fb38acb1dd2cfbad65bbbacd27c26585a968cf98a7a66c6fad56cf2309d5b83b0c23646b44e2a9603f2c65fe4fce8249ea673029289ddacc1d142c1120afb96f145893b2d58c3b1f7f650d8495032c3cac49e2f115fadd1745b50ae542d6d419febd4eac2ab65ed95fb88c574bd67a94737a6d03ccd09dfea64a30c59c85bb390f2a6cafbd350302deb39bfe101bdadad48a8f0da22879862ac6bf09d4bec23900b2aaccd906ca0b8b0da4c6112916411f 0x391fb0cda7e505091b79ed24ce62324e83c86b919b7fc229abd74b09609b49e3c75d343ccdcddf62b0c5932772ff8d83fc48b4a1cc7361a43601910a3279731bc230de0c14508fa2d623d9717bb23947c9fbfb4ca0bace1114b56e68379248d8ee0fe3e585a53d47d69d8982435a4986af76dedd0346a5125daf81d24d82b8f2e30890e4f806e834f75a3d37e27cfeff12f67c7b6b868f1852575697799188d21bff81645278cf8c22f6fc58a2bb8749cf4d9d5cc225bcfe7a12abde563ae1e52fbd37c941a57dd14483e1f1630f97a0ccd884933b73e4d3f340f98e2ab5399d68a1e62a40bc9ee437a2c8f33c7d0f5244d5ac59637af46ddb291a80ed4c335ce34bf6e42436c6654b59b614d1203342c35088c639ee6c8d5107ef36733e3eb04e4de211da9883c339ee1c385ac41393638d2f33d305e0bbf46d381d45e9f2b2dd2bb7ea33efa555c2bc20f79eb3689837192c2576d25ed113dfa382e63 0x2259531d224b90f39740afd8f7b1cec93a863cf9501b36b6f3a2785dc1d28c90174b13940e6bee68ae91d22cf57be7dd8a4a0fd48945490b8c3ceb6fde4d1195e72f049125e99b7563e281c953a72901761952f033349eadd1d7f35218eeaca87f8c6d7c654bbb32f1945b030b42e4baecc72c6f550f81705e9da1b4401f75b64d9f202942b007869d81cd47f30d40a6775a69c2c3373c3b7dee84c60d8679d0b704c1fce2a42b046301a99e0731932379f309fac0aea63b24a6e333168089f44eee089d69cb5d08b7cec05a38f5bb55461967c04e926f577b0c6f1e7b41c18cffd2cb2fc9e29a0d9d04ac42067e833e81d8c9af937a492e52ce87561e43f6715869d03ce846dc9f07da6e0f72564d8a389c9a7a5ed99423fd9a894a4a1faa2fac50d3714d2bfcdc5d9c7702258266ff3c39af7bdca19c029eb238e58b0fafb415c6827a352287ed6ed25161cb19c8dd068d374c25952cda1f41db3371e 42 (by decide +kernel))))
        (@joinOK 129 129 130
          (singleOK 129 (apply_cert 258 457 65 0x295d9ad4e4ac72fa6785bd04101b4c41c43ab5734d68abec8abb63987969999a3140bf8c87d679f4b0fd2aeaf948139b5582af31c742955a7b7ac29b5d3046d2b92abe81a82d556d0d06e6f954477200cf16386a69b50059de82f69a5b5bac8667feddf93721ea82189bc15342a34758751ce2b328c39d19572ec28463cc4e83f25be9dec7edce6d101943568db998c9da872103f9b764ec30aac4a4b69d349df8313232fa7b64d4535d43be8d6138db214bab735f9da05826c19a43fdc8528f7970ef835fda5835002d989f161c5f2565f0bf3073437316ebe9cef571dfbc5a7fc0445687cfc0415a325ba729f0682207994aeebb24cf19d12e2a3c1f0b7f5b1cf2f22d8efc9429c928756abb0557170f51f0aa6c3316cc3a08f0c9c7de5fc 0x1a526667a8738daa954216b49ab91fd635a1af6d0289ae369f251742cc5ab54a86be4b89683cfecf7d5c8020b07176600c4e8bdf398a0b21b05c663d967cb81464156e3438931c52362074a12fa90d9b09159368a1a0194723eae6b4f90c40f3a7a41d15cb6049c1d42ea5141676524f6a2188f63891926629b3cdf380471bea7ce4993ddc144bc8bcb839b6da654061715f6fc922958390c5536f3f5973b0b479ed467e5ff9f78037367f12ab9fa5c571c98681c075eeb0480adc6091522659f3ede6f254af6a11eee19591d43db13292d483f131bf43d6ae6021e7f96ea5914a22480f74834088cfee0e2b06e767d9b03f7dd8bff4e9ddf4b02f2560711ecf8a5501b7dd0c2fd024e7f40ef74f6792655b290ca769c845f56a946fca4a4 0xd106659a1c4066130e71616eaf175456c790d4511fdf7906c45b8767955c4b4b77be6ef43d1f09416de5caef0773aabe92fe1203a5c4cf096a462e7aa27af5e38c996b087ca56605c1b31ce01a364c77ef69e680781d778282ff7a87ac1dac525eaab01f6747147ef1570333e7ae651c10e892bdee71f31bd3a109ea518a83b09b48f95722379c89411a2c4418f4527646b8517a078b0d7976060338a2a5408f91a25f0b972c2828f14bb9378f109d9adea58daf915a0a8685f0b93f698b9211b856d148de9663b90d4017f526f3a174f84258e4c41ca71bc51c7c132d5f89239b7dc964b1efa5ddd544326b7dfdc6e0c87d34f55916bbf5a9c772f1950e1eb09de200a8983642df49de02b75fd14d17d01e1618c31f20830d4297a4cf14 38 (by decide +kernel)))
          (singleOK 130 (apply_cert 260 1187 71 0xe3f5420ca7328c997306e6da90fa0e78b4319579b75061fd6ee1cb847d7cc66405bf8a604ac26eebc2eaa712f460561b11a2610b581bf94a05055ce8ed49d0ee251987adb44a7e4490e81bd0f3c5bdd4e308a598f9b431fd3ba2ea9b90789b9b34ceb9ff0ea8368b22ac4d602091c5d2b7c6700a4baa7c4929ed3ba50427d10635175dc7e8fed58b52e8e2c2796bf4c9b4c5abdaec7bf8e9deb8f3b4c8ae22e4ea2b57daad8f145fb3fa5b316ea26df4e2565a1c8c7be3e03ed5b3f174f053578db2e11d1ba07aa50b1cdc233ae43b6c33528e56015cb2bd2ef805b4dd3be513ef3bb02c3e968cc2bff34c2632f65f9c2eed0cb255b2e52add7aea620c8d99013049d4a117d9279236efcc3f576bbe0cb25a9d236dfe535296beef7dc903ad89e411e05d9f6e0bd889b85f954a8c81865a6d3201d7a30aadbf88421f1fb6cb64d74104ba031c869477154176e2113 0x46d74a3fc5086f11a2b8d303c46542149e3f3f253e9df4112e6c90cc1a241738af604c1ac2187384a30f9027d8e2281fd935e1f8b71ebc9807e52782732eed0fd567835991430f0e295e48fdb056060923410caf609269f69e1959c2117ad00430ef3b07f5b497932f67251e6cb9a533e92cd4201651ad08dc994406f543485531823bb31f541fa287e42761ee026b9d7a7cb914f74649153ac88aa2553e5536f964aa177ed240e7ec74df7fd4794b46dbf1c4240d7b0592c08c7a30e3bde0057d86d3de398242925917fdecdeb2cfa06098969a631e08d294dd2bb8b06ecd9294dc65f16e54b52359ca5b9a7760c761108095ef98315fbba0c7f76bd5b5d5bb1964f1faaa05419e1055100a47dc28a919c6f5663fd314db05a1c93467bc911219eb178769195532ac2be1f53a7735bae343521e9f450523e419e6f14aa5fbc7eecf82f0abb8d5b057fcbbe9293 0x23502f0fe1eeb7024942dba5b4a5731068e019d571ace4b16b334c9d2e04b8652111faa79cca0b1adc6450ac9d5e5887f9c986371b2f486a27ffa56eb3e1e4f62ec0b1e43b638e7f9082f187bd53685d504da8f1f715c3f1d0c4738e06b7fb59c261c97297fe6127b129e80b5f3b4e906858f0dc1e36d843a760be3d6dc2af273fb7177094441a503be649d91836f06bd6ee12b505cbb93e41a88cb96e8d6460ff1a00ae0a92c4db6791607e49bfc09aeba0616af60918a3f0e83b4933367b646f4d4b66475eb3b026e6fad685fdf28e2fe6eba4dfe69b730c460f4b89f6ee57c4e35ad0e6428e5efd14250ce28342170a7629eb947e83dca4b8dfe947208cbc8c16a059dca4296904c9f495699ea4d00c79adc3725a96b08e982b9bb3030e9cde52aa510e5c37b41a972db41c9bbe913da6955c7942ddf4643912e1f0ec60fcec0f137333c17be2d8b2e421c57 41 (by decide +kernel)))))
      (@joinOK 131 132 134
        (@joinOK 131 131 132
          (singleOK 131 (apply_cert 262 397 65 0x89f9fb70d5a32c2ea9683e8ed867ccd772221b862623e79e57b116391562017d29a82aab29bd4167170126eb9cd7e4cfca51e3cf0688e360c657459ecf032d77d2cbda07f7586978901bdf3437925c6c4e6fbc691490e91c1cfe4493bde411d584a093e6c588b41c7aae9721340d8676440ffecf3567e89d647ea22440e71802a726dc8d490b79bedcb1a90dcfcc96d40976bc6c93d7f9e676f3e5f11e6744ec78ef88a62493d5bd598922cd2119fe077fd8a8120853e2a001dc9f50c365051e3c6080706034794f83962e3d332e3d80086e6f3ea31aa3b29e9b39c339b1a2f707685a0e865abb7ba9e947d550711c8605dcf32cd086bc215429d45fb5e4fafc51e71b95217fc50dbace76aa4bce3856450379e68e0f18710663fde09d 0x761c89ff7acaf0284e31026578e29e564522c653ef1f8d383d44572702b2f7d6a5d3a2f5685f3ad57c0024380f2ceab340c4a7028f35c5f87427453766185c89c9bf91be4f16e45c4c193bca191b83809da03118a28332f70ce783f68a1f97488f4867b5d6f254538288b6e5aecc2fe94abf05c579bb165486ae4e0f4bbca9cf7f133acdf39939ef04f309884679abe806c66fc4efe256bdb2e7014c416390890b411d1cffb3d7ebcc38095657eeca1272e6058d8c3b7c92d0f79956cda3fe16cd1196f1c12799d3ff988da988d29bd6af5852b11932ee204e21a388ddecfdcbd582ab644c723e4fefa587e727b0b3020f9f9ab2d111fa6480b00e583408c0a84e9841a58db4f24178d7ac3c7e20d5d4d1ac3df0e8e9e355d7e11b0c 0x19edd7e12081fe88a8743b69137c551cc27fa6eff8fb8d54f82b935fe8acfe33710a48c3a042b67a74a0a397f9949e67ee5883b90cf15052df1aae9af4c7c1626bc9ca6891742dfeecbb6e86c0fad788b4d888b9e4d882d45abdc92f8288dc6f41458c6686a5dfa28bad960fb69a9b97ae10babc167a90d71decf5a6b7fc29ae2250c069b842ab92981879398d3cb0c8c830f2ab174fa66b4336042fdd36afda2ab2f7ed4ffe3733dd837837f63a6d41816a85e8903c149be841029107721f92343e97e220f393ecedb696952dd2e9891ff2ed5d4d2bde27990cfdaab123befcdda86921153bb3db958a16ca766fa6d0afd46757f4f14792d83fe1809ab289a25eece2559ee1b0bf924148f11663eac9ecd3ebaab1b9fc2b5d8bad27 38 (by decide +kernel)))
          (singleOK 132 (apply_cert 264 947 70 0x40002612ada790010c595a835e9e5ed8f9cd3e5a65cc95d465d4f306087e81afe48e1710e8e1fa525c0267d4ba9b88d6367a31aec391131102c4f3fc258b2511db6c53851f7de60d8ddd8c0043d205bbe1c89a4b29793eab3ce7e1ced3fb187349a98818e3b6a9afa9f9deac5652095012b863669828eb31bdd84d3329364b4a154490b85586d2979fb2d88a62153bb23f17a34c13d98d427fba03435878b75e0e77eaf86f2aa7bc0e39158aa4231b230afca11eac54f002a9179815d929f8ec69dc34c5cc4a7c3586cfd9ec6374dc8137e6e2b141990099468d970d9447ca80f3cd7adea26738d2570f7d7a5669509c1cafcbc58e5e599c1a90efa8017809e76bfdd7fd512fe67df6e6e0065b506423ae6e09f8eabb5dc84152c8ad91655b61fd82dd61c2db456ef0e2941330b750eefe029abc6ec1332d42e010ff8eff597e08dc011da0e7176f1d 0x1b030d8a133777515cde997bb5dd53fa5f33a6bdab2d99a89b244201ba60d1a844d59a97d94f8bd27d2e296a21a1e90fc716c68a63a168c48cfae4fa6ab73fdf9622f630a09d695e7487bf1afde0663675f419a0f2d4302ffaa51ec5f38f074a5f26d2cd5efcef28f0e20fce5e0c97a77ffb3aa4338cd47cab5bef5fb9cfc956994c39bc9b68b2f176190d7ea736c7220f2dfa12472aa0ff81bf40423728caf3acf19368850e9aa161b7f5a0ca836d8d77b05e52c23e630fb8fa0f3d3051e0da41cbb5b040ba54182c11ee8e3b0fd95750ae2bb95911f37b33461026f7e49126d734ed7b58f403a660f89ad124ee7c325c34e409c185f835fc95c9c9d9ed427be1975d6acdf38ff42a2e502a84b74f873beac6224560ed607b30c296e943b496f0562e873a5250c4e137e4d555ae2a54ccf4dcde457b7a7d1c9e5cba69878e04c7fa295cccead360 0x155356027024d4be4932dbc271b292ee91580108cc5cac4d0fd55ff3ae614fcc6a1f2a62fef838ebd121ff68b5a8e87ec22e53b610d310b5369be12d068ea4cb02cd792442eeb00ef051344fb18bebf08d9de44088fa9ae4c92a74ff169cb1c6a24f1e50289de37a632c430e11f67feb482e2d77a868c37c8fb8094683de17a500ab020ef41a065f502226f42b589f3f9f1d3b2bff3867f7229d5d73023ff20a83d5876557e983507909ebc10351a27e51d419ff510a253f33594800db27e88825d15b4d1bae0adf3d46250ddb30647619b21be7d69749842c5e192d953be5fde346a1377d2c3d3ba3e7d4a6d1f5bad9c681ed35ceda09b26093c1dad6bf865e4523260a7335a3798d43e478c787d66448911daa8462b88ad5b38b2a29d8bda5c1f90d2631af6aec515af9b367e3c9820dcf698b30ac0895770a6fa49b142968dfa0d316805c75b 40 (by decide +kernel))))
        (@joinOK 133 133 134
          (singleOK 133 (apply_cert 266 1307 72 0x5166cfd3209251f68364dc25cc8e3e53cffcea99e459f9e90f5f24226b0b69835b19282abed057cca5e9edcceb46c9ead70f95690b3b5059d9f4e18838b67a196ef38d6ed00c8e8b98f2a01c3c1a4d0bcd177c59fbb3d0fa0f03f30e12bd2a8af8ad8a8613781303d9276a4e1b5a2d3bb298030d883b99ad49a6ef1d6f5ff03579ae46307b51ac761be610eba723d17e8db5f421a05fed24288919c65b532300f415d056d912b901cd47e38c891be39cb2d925c20c105139314841eaf87ae682ccf357fff4d2bd8f4b62b0e373bf771f734d481859a7c1edd09df934917d8925b7ec71864cd0cf67fb575126a7811352eeea93729ce8d971e0bcff2cfa5488505395a9ef5e4d43075feaeea7460f7060b3b5bc012f384b214ba47473624754a5dd62c2affcb9919495b03ba42815a9a957cb8b4f6fd69eed98078a99744d9b4906f327d54f40a21a7ce56f0b37814f37e78259ff780e82c3a387db 0x16797405442a86076f88cdd2acb21201a7e2500d460421019065e290a557e0e84d2cf6c3ac431decdbbeaaec4d149dd9504c72b423b6096619e092353f70f6f5acda021efd0cb6047177a0f57c1f6ef7c561aaa3dd361e1d6967d7f2d03cc69d2a62d182357cd57370a250600f99d1cc59c3035b799920d4e8703eca25b2a2cba4ecdb5567a15f1f3e49b8ee50f31e30ce5bd93df9900800a0579da81ebdb06e52daa8fb23d78b22be4f30eeacdbc37292413b92a225fd130893e168a480b291f599b64b25cd30aa5df73c40ae98f7dcf939bb3cff4324178f4106eefd0ad82a0c57a1f70c4fa559f3bb5dd704eeb9a5b82913fcbebb1dfa75c5a54523ba866c8efacfc72f3a7555d9d8dec321e074e0ede7ee212d4fc85a2b8bbbbc2831178dd222b7e56f666a031bc2c997b392f56318c67bfa8b7a2fd1519ef6a8aae3e96f9ae33536391b6d38a83ffbf59d62c4de07bf0c64d8142f51327d 0x11eef3f3d38917289d046fa540cc5a2b5bf08f6ffb6987e2de525e26f0940e76cba2300890d4101ab2aa4dc750aadb94411a3c53ea513f816270c9d524ee02fc81284605033aee6bfdf3e752270fc8041e0259479f52e6416ef3403f6223b890a9ef0145b0ce9e77d4fc127565f4152cc4e67f304422cc4943acbc9d8b2136a11e959b33997fc411460e7fc38f4b0d7bd73df3f340d2c090d979f9a3ef66f79ab60bce646ff4f1cb20f99921c311065e735aed03b6d124561377a90aecbce6219f1018d202405454b3ea3e640195125d6a013c3c63639dcbfa4a5ee1835f941d383440de39dcf645099a5cc6845d33d5665cdfb0db7ff0e841bc84ff3a100dbd6d12738846973f85483aa9c0d45d439e7fd15a197c2cbcfbf951e05c70c970b4a50ef5390629eb264d45bddf5336554a48a2236355254fb4c5891b9384ff093c53cdef764cfffcb4a38fc772c87347e24f137bab9d37c5f9b0 41 (by decide +kernel)))
          (singleOK 134 (apply_cert 268 8011 82 0x274f56e7f3b04cf9497bf33afda0b000e0b515d0e67155586c0895f9f37f7d35a3aee7dccafefe5be918f91451272cb0ecc35d348c4296155e01a643f7ba50420aa18e7a000a51d65e7e5b878fd06ade817b4d0eff9919aa9bef88bfbdd4746422de1213dc933ce95b98c8516cbe1265cad1142be513b8dab63ee8f5974fc7b5051e751f8b768d4f5c6f54794269b11509c79cee6419a2b274ae29d867c86d0ce52a56b6b7e54436886abc0e89fda994e82d4dd00150fa9f9a5de73b0df9295cd4f93c6a998b9e22bba079f40d29304183de62f6afc59e70970c41624e9a1b12ce2955cb1c4504285a7e488e77e30e1607e6bd130144e7747788cd726982bbe3246179d251c8c6257f4eb30e76be908169dc154952ca0bdb4c5f3f48640eb66edda0d8950eebb3c52fc99e65635863caa4d2c362fc4ff57c7c1243541093db8da099d10427df727a5ce507de5296992dd33b76b688b675cf12626030b3e5e58fff6c3b077b8a320871f7e8855e022d07ce6ae77e723c34abc76f9979e13418a34d6dc6319c65d4eb3e23739779fae389a78699e5ab8f20041d10b8feb268a57815e677c9323f34c213fae5d308451b6506e77d06fe31 0x15741a0683941858230b0a67e8b6bd1a265ddf83d1ed836a4e1250e80a55b5738c032334eae7bd17aa10091d3e448076168a911172c8b964172a3cf8f48c21765ec6b15b7514c118c6470e3bbd237129fa30048e9f01aa34e6e732f90c3d180a2638d277a7fb533a0589ce38785f9c28e9021de432cf2f20ff746802e6a865f9fd05055afff11f0958e68cf0c0222e0c50c5ad283111cd0ea1416d3976194c7c0bdf69fc91fefa03c1145a00e568de28a9e20bc6bd4f29fc3485f51ccecdb4d49c6c0affbea01735d25d6540b1ebc7034e8c59f0c4f13c9d545438ecfb0bafa28249e7c7181c1613b2dc5659ae020ab051688d046175bb08efe7f32c5df1487a84797e1fb419bef61aae378021632ccf9689ef74250223aba9875f250ab39f02eec742837373191ae5dfda34b5147d0fbc9ba3480cfab153ebb927c6483800cee7ce0a252a79e71e88d145b0346dae21a04ad344f6895ebaaa483a91d29394024ba77f662fd69d392641855a2d34f2b1765a78741a0d37e538f95fbeff07f47f4db19f37de98e467fb2dedd3232104b52070e0de77b4be31c4751236bfd5e7aea9c994eefb6a4e6ba33d6a16b1fac5493a17738b3 0x1176e3fb015633994d2c4270012bf558b249088ef74eb8f666cb1c75416c7c00993194411e6335ce1f393259e0c0ad984cf7a446596faf2cbd7528ed14046212b433a9f40db9dd27ec53e00149427637c674ee380f3a9019cd3731b30ae150a0898b955f84cd8adfa32dae140d22b04d8c614fe1dfd315547d9a335312b3a37369235f8bab7480ed5596d24646d27828eb62f9f74098363b11680baceed9dbf7c61b6d41d492eb107bd887eef7bb48a01ad14fcd8acd6114be1f1f9cb5cd795476c0708a947e0c54ab732bce410c81cef6af132afa21be5459f7bf2f28fabab136785e6373fcd86b1b8126e16f864308b2f78833e89da25fe341793c3e3fcb4c7f944ddbd6d471c7922fdf95f2cfc76d227b651bbebd319f2b8a81c6429e28f7250abc51fc7970239fa65319bc7a61ae7d1c946ff070361195c571ae411603c26bc18fef1a36930b55953e3f580edd4411adad6319b02c9bd0d5963dc2aaa5f3cd327af68ed0889bc47788cf5675eb3483680355788bae063e3f9b3a234883b3f3968caaff0ae201ad481878aaf447dbd0ba2fbc0b0b5fc579e9baf322d9997fb8c89d23c3080b574ab8f0f74ef91e5a40dab88e0 47 (by decide +kernel)))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem blk135to152 : SpanOK 135 152 :=
  (@joinOK 135 143 152
    (@joinOK 135 139 143
      (@joinOK 135 137 139
        (@joinOK 135 136 137
          (@joinOK 135 135 136
            (singleOK 135 (apply_cert 270 5749 80 0x20c199eca242e4182aab694575dc294470eb6fabfa5d9125257ce9fb5b6248ec6790a80827fdca28e89bb572d41a18dbc4e6b4990312de01df71952167a49a6c52b28747e3b31ff66cc1f4ca369afde312ff185b59baf16b19c8e6c8f1257e65536c1e88733d07e4f5652c8dca01ad84f06598c59220fbfe5461beb2645380e18f6934cbc40ff51480614f45c069279075e76e0093ae0bd5056621636b355f7d9e8764d82496fa7b26156d80b9dd917b1449c32e0bee77d9aa46402f4d74ab533baefdc34a4e30d96122485dde0c8e8277a36a297395d90ca1433e1f5d4666d0d1df818d4ee61abec31a4f24e294242e8552257bfc1823e0e1be3185caa0716a1a52ae1c7bd36896638c930e81c806f2870c541da41d835bdf3598c04b7d6ab00c74c0246b77bde113156eeabb7d7046c85cb983a0a40cc0629dfc5433f599f835a06e8e1155daae5cb0ee1f2235e1bd983ce4ee7e116e0037a62f6f27dd1760e89c3b519ba47ed006a002ec7d64ceec5fb8de82167d10e3c335d39f034645d7946cb65323f0020c145a006720e1197409297ba5bbc6584a632ee4a98ed937bc9290bf1c969db6b1f7 0x198ba05c3394bbe0d77d5402cad57b18d5145745c0b3ae3dd32d31c0f0a02fcd2987fdfac9ecc43042407e06ed43599777e5fd23b51476fadbb78e931a05dc088c82d272a15211b89499b1682ca4e68a74dabd5bc37d3ea8fe46bac3e737624bfc025166228b4177831c749c2a987feade1f9cc6c5310658519ecd8a47795f0221388b36b5cd77746bdb621725ee1a4cd3475ae17243b1e5dd3f4a4d03a04dc989fca35eb7d2e14ed3007ec6c74b71be7b2408b7a603cdbbca6111b6842cd0476e1d33e6a07160aea8e160f59aeb4dd47246c37a20b3f41e6884784d930a7dac6f7c7dba0f6369f662266773827578702107fbc0fb64efbac72bc6fcbd2e47ab28335fad6af3045ac8509ca3651817e8e7b85e2a3b86bb0527fc39f27322ca663170846ea1f426b729b13464aba24393f8646fbbf3f13e56462287dbc80302abcaccd3671c8e7de33599aa90e2beb08d5bc669b8934b789da196e603af8994e7bce2762d27dc7da88dbca7f2548f8b188aa9cfa20c85f566322efeeb3f4887c3f55b05541fb65698ca4979dcc80fb560a2022080d8e7b1281da45938686618c7f47601aed6e2247 0xd6ff4b9e89a82507ba48f8289ce6ba29e7d5d8961e0c14033608ff4dad6df01aee08e21195776265b1d218b67fea6de48bc4d1db89e92b449a39619526c5b6b152e0480f07682b9e91adf1ce8d98d64b4ea453029a362f6e88599f9c489a2edc271dcf174ce46767c3c1aff716436f5caef82f4c15c17bc0e7f822bf6275c7a3078672a68d8c9dff96f78c546a950ec96aa7df48ef0d631154be4cf13e8c06952a7a693e800992277fd64331ca55b08ccb7899e1cbaca26b18031aaa71404bfbb56fb99956ec7dc0285934a0fe5dc2e01904011fd69c05a2867e4b601cc5b38cecf5fa23919ec53c7401e6ad1cbb4b7cdf41782d08b1dfb31a396447452e8cb486d9c79b4803e1b24c1ba1d6892326d1b1f329fe5eca508b867c557884d814394ab057c667611757a7ccc3fd6d2bd841613ff71bd08d2164623812540e1e91b920e9aadee384919de7d3cbe73818a6b513fe5e8dda3539751dd51038470913c2390bd0c247887f28173df0c8c879aa38ae06a7f1c3bb58d2decaddac78aad4e2d17f14b377add6985f880013bbe28b723efb9e485de38496c9a21a3cd4dcf832a567c3effb1ca4 46 (by decide +kernel)))
            (singleOK 136 (apply_cert 272 569 67 0xd3b5da3a011047e665499dac4e0f7e2d772ea26e0998e170398c8d4aebec7593a44aaf41352e7db85d1fb580bb721c704c02a15ae9b0280330e5fcb1b7d23999ff99e124500fdb048cd6934c2f7e6edd5478c3f5ed80e4a4a7f18c2e2835a3db8ad8bd1b8e930f471f87eaa81db902f15c7a14c6dc649721f9f794c5c6cc55225273e67cbdd3c6d657b8a42a82c2b299dc1d3fe0f7734aeea5a1f4b3deff7b900e55edc59dea804bbf100b6f78351d0c87e6a112bfdfeef182c8c0a560480c43aae14bc1331d2d1a715a2fd8ed981a7fd22944483c1ebef7e648e0a42febcf76a4b9fadefb72eafa32e5b04a628a6f35209de54095662bacbb2367ba718635739539df3597d6393bf7ee832063aea046520c74078fe70d0f9fa618cbcb70a5e0b61e11ba5a8970ecd1049ca749ee55bbcd15b43900d1386eaca 0xbacb6dafebc9865defe31ab4344724855456aab8e8febeefe4ce32fc9453fcd6f1f756e23cf45e2c7469065164e2d36a8f22cfc01c188fe9494213bb87f21498035ba49d66dd787463f546ad60b61ce1000a2ca411fc2d50276d1183fcc168371f3147ac64a372aa21b66b408f07929c58b1cf9f91e25748730055066172b1b8a9bc9bc02ac624e23de55045750cdfb11c79761a86ba261e6774bc397ebb222be316962c9811afc7be7ca233f25a4bdfc097e4025e2bd697ced41b6044607f222bd7c5872ed512202881b8e278176d665195f5a5834f80a173d36109a590b6728ed1d429849593649440265425d80310a38abfc6bb253f3347a7fee88a52db100aa2973cd347116541a4b7c2e7aec64855974d71d3915125a370394872a052a56d69481edb4928c80d8bb5cd8a46f85826753e2e19a081753 0x42615941e12ee460089bee72f9174d69aebcb7b5efed6db5e154f83e18d44ec186770464e7e633a593bacd4978f83866a7e553449fca1cfb5a2add789c7bcbf96fc32c34149861a4ec5c60487aa423c2c4e48ced1b5c571486281e3cddc7a2ac9cba37966e3f9c5708538553dc1c6a25dd48111a9f9f70cc0c4571cdde9e6c296440db666895386c51f45f5d3bb46e5d132bc50c9f29b2b77757fe4e28a96815b2f8a11d3a8d61a613db18a03f8852ca66bb86f3ad4478f118a6507c3baac924f06569c9d55d74b658829340889f3f8d6f07a173b7563906076ffe22c235733615d132929dab07d3976eda195824778eb62910bc6771924073730b92d0c910eae46b627b13492a5d48b23c4cb45c2f266878b323e49bb18457f098dd0610ea62f31ee116f91e576ff0ef0a2460e00662841fcd910dc853c90 39 (by decide +kernel))))
          (singleOK 137 (apply_cert 274 1123 71 0x1ad8634270ef956d4b86b6257a19b763b7b55db309bcb17c6f2423178e37cbb58b051bb353b06c7242fb52cb8dce74949c337380235f2342ea386412335a549bf61e637112521089a01db8008fce5da0f3865d39b42150a3dd80cbc1f2f1193f0cb5daa3cd92d315c61da7d486b692db703496a7707055d2af89170c57359d04652012ac6d793de280c426c84005380ea33402f033fc78fefdf8298f342f30f8ed9dfcd0fe20c6af3edfefa947ce43cdd184c36ea52073393a8f5fd02c43d0695aee60eb96786c92f8ae2307760e2a1b7014ecf52d929f5b625444fae5ed6be2ca72adfa419eb7837695807e88ecfbd38ba845fc4f224eddf6fc122c0ece6da29306741838b19f34a0a21e01733dca1b9c444d34d410046151e2bb451b3a9c4f84223d4af364254c806be4381c0d66e0bdcd8beb2346487e1d864f1910fd897ccee0b3fe2b4f3080ee84c2e4e801116dbe2918c0c8b16305aa15125e252e 0x91efd92acb10e1586b8942094aae5890a172570990aad292e859a53a9fd375526448bc40a151eb5109549d88cbc5afc39e8f7dc5193c1dd6514753fbe4c9695eadc5706c9ea0d32b96ca97f9f9b1c71fc2cd67606030439d9c46b0d37255dd22995e415cf84e4e8058b602c4110c6e501b2a9bea2692a1f1a19c2f9822ca82754e06f3bf0b2173481e304ca6f4014d6169af960f53bf2b3a3668037fa2a83ce24e795d845bc243c5c23921924ef358127456d63558e170e227aaa61867dd8582866878a67435e4b7214241e7822508e9322988678b5923de1ad49017c9d4f029367c6fbe7b218272a5ca5128ab930d481932bb897c021eb4dc67862e8aee08bdbd7baa4cca0af61dfeb21757a15b09dad2bf73cbd866cb319fce0376e1c2b92f59313aebebef92aabd36692537e20e8a3c531e53428fc4b1a598e2c56063521991a9b35fca3f8d82e0384aa97359614681812d32f2b61a18abd9e7e9c 0x3658cf6505f235767243e2292ae467f7dc6132b80a415559cb6ef4a1067ab3ea8011d6e71bd951c97c3a8e48391656ba347e15a476136ed56bdca9b443d9b26927a4003aeeb4c8cc59bf6f99f7ae5c6d00c9e038605b5f6a884f84cbf812e2cef6bd2c7adcd8b2de67444f56ed9669594898713959c6b0363e775b8da2139cccc58a3899cd4556f0da65b09520f69a222fcf10c8b300bb8fd38dbd139be80ef7be0da4464d9c7188d009c1bb601b2b4e2517a2e9e375a8a4cd7b0cf4495898eb7ea429c43903337c227742514588dea9fe3181430cd0082a6e749bf3c4ec6f7319bae5ee89d5399e6f7a223165ce4c21d61e5458d6085dd9f65f273076782cda96803cefc73ae7447403953504861811c4809c124e66837d909aceb9f9a1d687f10525baf17db7361d4feb3b687977b3f9e3fbff87cf43de4d7d144c5cb0b6878059a851729b9bc263bafb4cd475482a4440cfd67e0fb32cce60adae6 41 (by decide +kernel))))
        (@joinOK 138 138 139
          (singleOK 138 (apply_cert 276 4241 79 0x3de9d9e76930c2de2ee914680d3d60fabc8f1d55b4f65d28ef2eb9e0f4741c0a692fed8ad4a26e43dfdbfe4c5da9ba8b637c107667e76e8cb2d0e629c46a703cdd5b80012a41bc0ff69cd03386f62de58853c286e57dffcd49c9a92833d53ce8b0304a59dd9b9ef8aff4a8bfff57d11db0726aa95046221a83944d726f06f64f4205bf02e4d98020bd350ac0591c5ba0af03534ea5c97cd269261f95a38a9d5f65220d4d151717406f337a4d84ad5a3c4083e9140952899ba81ef40a0dbc7a5e10b8ff05bf0bac6fe177f1fca7545988f04ed134647f4a01a837f81a47468127e9b1939297a9cb48c287b222fafbea225aa6f9388cfb83779e490caa6eaaf503f1e4504273023ba2a451ae017cfe684716ae7bda89ce24d5b91ab63d875e0f62af4dfc60d4049663728186a2ded836b76010dfc452607893b1f162279fddc0c9ad93f8c4e602b417511eb1e8659c17e9b843dfc2ca27e8a02923a2daba7df63c32d9a350eb2ee23cd05d5c777d64abaf8fa5d795ec98540008e2189705dc2c135d1aa78e7817a8d1d779c42e26e71b0a95301f36b310ad374cae0d9328fa4bc506df96 0x439f4ef73ae0802fa5202758d480cccada854643c079fecafa6a0aec9a797c51e5b4cbf2a0ca3475859d946dd9390256e20a2bbc88c08c3b407e96b98ef87aa94c8aefd216e1b2c0b4eda1822fb24e4ad65d0d71a4154f68ff663cf9aa32b086b7e1cbc1058ba4b2a73c0c6b24fcd6a752aec37940eea3fe094cd7e2e462d8fb22bc896cad886017107b6b40819eb9d16e17c8630ef8b887205dec9cc8875157bb9fe95aba41a63a066384f6475a171e2ac8ed398bc4041ab5990b7d6d0f8e97a10d5593dd0ac28738629a1711404e9cb5d5bfb586999f8522e24e589452bba3c92d569b4fe4be2480774253b4d031fc17b1b30cfea466dbb68e720ce03fec2f6fd4451cd7466f62cc7585a29c689dd0044f297f13f21bc13b4de8f3d976e91cf4b32736d2eb0aaa8548cdb254f7f153f249864d60f8499ce9680dde69ece69feeb03745d1fd8da6dc6ce3902cacbf5197f9ff350a250af3b2400d800305dbaa0bebb88b851015b8ecef3a12b480da8ec29a936e8a15c2002f67f251bd725bd62234b21a77276104a52258a3e6145c09ec788d90c2ffc3474bd3e5d32e85669e510 0x33d4b77c4b240c734afd4eaa2a3bc7df599a97be68a371b20056e66204f206054905d69b1049533fc5bfd08564609d969732779c5fdfa838c421d0144fcddac664f05cbcbad7dc4f279586fae962a529793310668e25e3d5c05dc77834de0671ccf7f8a1a9287b8da3039f8be40976e851367d81cb295862564faff92821a143453642b86c86c8e687618e3753395f58e51044ae962f9ea79060e81cd27df2c0b0c5317ee1beec5018b6abc5deaf68bf876a8de0bcb3be9554516d8fdd3ae7a4e69dd43cdc1769c7dbec30f9b3ddd817f63988a436482dae6f1dcc32466245fd6d5281cc10a250eaa7df30b4999a276e24057149650d241b57e1edfb4e5b4a661d1b2e81d4aadac1014f2231e5b3b08a56a97031efc68a83ec5cc6341a44fcaa812e01993189e5291388cb4ae3301ea12c40a49e2bfeed898a4eef6d600afbbb1107b61f172579009af1f6cb066f4c792fcd97509a780aa308cdd93b0e6221f70c3ffc6e5c4fce059ce57649933f6edd238bc9d3f0751f249b8c902d6d5d3e3cd199c14abea59027c8b50428eaf98321a720cfed54cc333e7ef694841c8dd0d1391 45 (by decide +kernel)))
          (singleOK 139 (apply_cert 278 2699 76 0xb4ca2e93e95524df597f86a17aff2e12818d3480bf315db5ceba8ad37695ff293a6110584bd2258dd1139470998a29b98bf4c566e799ebcb7af93ce69e5e6f77d11c38062e45806a4a2601b5d8337089087f5f6628fbf8a096d027a9887b26543ed2ef84bd1e31221cd1e9ed305aa423f18decd2842b211fae6ea69518b5167f057ec0a5b25864194bedb0e425f795d387c09b94c4f9f580726bb866ddd02932afcb772bb04597680a324202b5ce240a259e5659161b2b9a58e6008de57581bbdb8c61e9201091cd304a7d06afbcb923aaab312c09d2e6ea0b89ba5f34cd76ad0846775c95ee079a3bb9c3b48d9cb08162d56868166e89b48d5a4f0dc10b130965cfe56981e9f00cdc8e4f17f165fa97414ecf1e2f8c3807754b0869eb137e7f9d7fe4102c543583da5aea805148d977378fbc140af2c552daa009c07859800efa69835087ae0f247b16dec7c11ee698df3c71a1d7bd854aa5c1df9a333b54a0dd22eba4c4f215b422654d1f5fc2549aa282077be40047f1773a1d74d9849bac93a1a0b0a8cbb22e690e484b567097 0x14b308e7cc77ef33dd1830ad1fd07552e47f31d859056c6c241ef387b44252cf3ab0664199d1f083c405999b801d97092d953b789c132bda9c6d2f637f31b80dbeb77bfae4468cf1131cb9bc0ed4addd308d4ad8f4080206fc5814a260bc2a42d066e41ca498e8fd67bbaf4c7dbaede3cb4c8af6408c79374bb620c993223e2d5cc20b5ca53fe8cef6ed9e38e53b46491e409151062bcb9cdc506b1e7372b2d9886bcd0dd21172ad38490d9d873055d3ad307040b2517e2b796a2c45a6d33f687524d1395f0c6369769751c165c7303880f4353dd512da11f1d6416cee2104a45092c28e1c2707691b843086f19eb49782971e67b0d1498e2747c6816d9545dc93744279857663cfa8165b1b8af10a1768afa300756d4a897bfedbf25cd9b747da8dc5aac9064aa143f5f0019f738b8d969b788e913a56fe52ec43660513fb35c1b99acb805738227b3518711f2c4d5a74c95af204fd07f71b6126bfde304028d113700c280493dd06484097e70128187e06aa1c233f29327ad5ce20e1907876244e64dd37c23e71025d7778bcb9 0xace6fd9ccd49a14b927d144ff9004bb6af928674fbfd4e1f1eb585b029effaa44618dd25cc0ea132b2f0eebf182d8f5d95fe795e5f713884e0888c3b09961c0d086f7db35123c7ace5b81cb2858f435dddafd6a17da8c4f3ce7fc83e4439a0bac7d73804bd090e270f442f838b0e356cf07f2b9f5c989efa9163656f3547d55ad7a565e555d4f0835c7074298c1d0c673550babe1c86ab069541de44bcb6ecf93f0802b9188fc32bcf25bb7f1e1f0e9eb509c0aa4b0fb409e476de3cb539c25fe76f9e7c4d8ccbffc9f87ca7779100ceaf35328f82b00baacad9c1992b91c21944b0d1ac38c271818c5356a5610d5d5b5eb0e9479e61747a1f54d7406dcd3b820a9dcd671c7487981c43f856723e04c7697a49f3fc36d824d6fcae194be2d48525058026590583e8a92f2babfff1201e5330a0cfc784267b25156ae0d899ae344503ec8b1ea02b73521f362cb55f19d5aea2e69fe5d9fc41b50d008c45ea4a3aea7b1179504eb79e22054006df0dce63b717679fc3b0fd15e7e15344171cd15c4c2070cc8904da5323a3ae2858e 44 (by decide +kernel)))))
      (@joinOK 140 141 143
        (@joinOK 140 140 141
          (singleOK 140 (apply_cert 280 3967 78 0x7e482b4ad2e0b934899dc163d21fb99ced4406e99243a90336f1bd135c982ecbcc3762b92f0db41558fc3d0699a919831f2c9b04219253f875a61af3bfd3c9a3351d57740447119bfe41216350b9ba77724ab4c6d7e782ffaab266e9a8b3b4c2fec9ba88ec9b5fb2304b954e94ccf19171d98585f3af353c96a2eb56fbcca1f4918667650a7d8301838c248a45013c549a4ebda2683e07f8b531413c7e0a1a581c4cdc543bd38baed06c55bfd3ecd4b99fbfb28a15a2fe70bbdf8698e75783cb0c5b62e5e5209be801abea4ac9ec4575f83920288a3b2762956fa9fc583d4bafd14dbf015a49fa4a37bac86b77281eebab3bc2af2bf5d62642b2a8c46a908b54ad2fda46786d2eaa7e68cc49159fe8b3eb4b03303cecfd52e9cb9638de73ca228d8e077ab638d4498f5109eb177ad9264340c1b19645f9656b68648d813e13bb1a19d16d4cd8b881cea7cb71053b19cccc7dde65d3035808f7bccf63ed070b94b2d452473c87b6a8f60c8f81f558fd569bf94f211a225c902cea8fdb50074a60c7a6ad4a9dcb874cb732bedd8575aa5d08d2bbd83c137e944044246f02c11dc00602dbbaf5d 0x94ea1ec670689435589cbf4c4820a5fe371c5752e43927dae80fdda60d96e038ad333e6c8def01a68a90544f4ab65e6ea41f69c9c0d81581a1875bfc939796c3e94fd78126af87c861cfd7d1ca5c72be361493e8a8cdce603d8cefbc9d33a32f0388970e0181877675970277faefb3db817a70d093564ff1a32264038cef414e1b5d0d522a8a6cf02b82602e309e96d9368f88c5fbd04629f42a6694de8fb97f0990da86b0d1aae75cffd21e957c1dbce421fa127281f8b879a27b02642c82b64ffe56636bf389a80a8f0d021086887cf7c83a070f3e8338a6ba1702ed6b562acb2015ccbdc1e967996b2da61398cf875263b7abb7866278941353bfec312c42305f9cda00ed9b300014cd33ecf66b037566fedfc169424c2eaffb9bd2a7461cbaa62cf72973749cea701212fd0bce24ca1fba313ec42cbfe5affe23646ab4da1b1a4f593ff024651bb7bdd5ec82556442eb5a6146a7cc3007a9e3810b9b81a01dfcb5a0fc847d69f572e56251d6b775573ffde79eef1469bb1f8958010864440a091c3a7ecb86b0903dbfeb62fcd5668cfac695fb0354b8a24634d9889b89ce9648a307 0x4bbc1e23113c32528b8b25f1ffc9753798912d2b9646cf113bc45f01693d7b0baba404730a869335b265afb137d1b2ceb7f0343d87a944f85112d6de29b9f7600b837a05dc5036d20c08ceda05159badc823d389d154c681d1f3caf37563c621dcdae500e93e8cf28b5c4981aef13117ee82f2d644592a008a0385c72dcb0a8818040946dd673091c68e24c791ef1adb11439ef701527469343e0d4ce68fac1fa200792b0ab73cd339460c67ebd1cf16945f74717b99978392e97595bdd4c67625333eb4e9cf9d36f8b9c1b7924ef7a9d347a9138141b1592b70d96b588248d62025bcc9a1b79586cd632f740d40a7c1799ecb21c2999d53c037951dc5d0e96a4b44bf6426f5253cd2ea74957e78620687dca565260675366f0d65a05b7481a23e600d07f85a3204de6cbed2ffd56aa6247ec4aaa2460c9c1544516248827d0ea8373467d5237554312fcb69a56acf0289f4c1211f9ee0ca0567c4ecdf555e4592d550ab35fe6785b6b94f3f8f5e2417ce0a334c6380bf0d08219e42736c05a2032f6809d7e8a1333174e2710c6988c7dd3a68dc0898fafb3f60a98054f3b24942a886df 45 (by decide +kernel)))
          (singleOK 141 (apply_cert 282 61 54 0x13de4e54aee0be2e30374ce194e9dc9903b65484099f20cc955016cac34cf3699417d237f84d1479064e18beb8734ab8558d418eff072523a633378702fbc04fa24119abcd37539879ddce4479601408b43e5970d1643370044e2dc369023d91140b1280260a9a7d3d176ce948395cc93e05f6d1782c4d19c4da4852c99c3c269cf77b69ffc4a78fdbb4ccb0d3ed50399516e56f2361927469e7197f8be7aad7fbfaaf62b543ade394aa0a2d5d17d61504c0b9975e45b22d98c7c4b8bfb002dbf0e7a740a7b2ab9ad8c79a566487cf1c6c9e10 0x6c151d6b71e6a767c1e8f7abfe9cb94256c7ba80a9e8a84201fc99d2cb64c6a84bead89a8dbf87ac68eddec16965f243e88a84cb48994eed0de7be8765e157382c8c4806c20ffcee4d5ef7a69b024664ad20dfb474dbf8b59755ea47e8b47234ea56d5e917e5380e1aca2ecd19b5f9afa11399193a83084b04f1cc670a85070ddb8ad56bd7c367e8b798c13ccef4d65e38e61f5facbfd0ccb571b0fd7bb04e574580b1ed229af08e32cfc8231396e9f00e368c4cae44afd9ea4160f831731e4634081926d70209b4af92077b57785d26c88b 0x3420a641c5488bbe5a29a13f7ae43193fe85c73ee833916ba0069e30df697ca9c819adcce09f38695f6b254ca33c7fd772fba0bc009e39534161840ca1c428de449bf5c1cce027bcef17b2e8bc35219a2ea300884095a2ab43d947768dc56998be99686fde5445b52bfcf73727cbbfc048d45aff85c6d8e4bce13299fd5290a078987ac850fdd4a63eee391c0e7565a918a16ec957d613b584b7eaca23f0116f069467cc2bc60cb783fb2df42c8612584ff518f87a534a2be095784f5b60b1d3bd6c71bfe65cf8d9e10149b8d36e715a1ef4 33 (by decide +kernel))))
        (@joinOK 142 142 143
          (singleOK 142 (apply_cert 284 131 59 0xbba61a97324fa58fff0c69537d562d1d9978b8759d4133776520814b084fbdc603c34da9cb75618d2729f3e2f379ee93084776a7f8d7175553db7321986d23129438511c1383edc76062d2210cf5635f0924ee4ebb94ffc0936ec79e9ea62d1cdd62831d19cad4546e251dccd30a563b87ddccd7dce51b9d882f0ca7017c8c9aba47d0265e4fbf91a6c7d129d9180334250353c32bf71c6a399b0af1eec46b8fb43b66680b53231e2df970c0af803c599150960af5523074e3f3e9644f6d22039edbfaa77e365cf2f444fb14e78d37d698724935105494b95bb1dafed177c98bffce4a83f99a3b23121330c2b064a8319c2e89384f35957e0b305ec 0x1f213b4f8a1ba997fa9faa5a83cd71ff5aefe0ccfdb3f1d0d4cc1292c8ca0c03089d6492f27ef40de7eeb7c692ad31e037288964fe21ea59831c0915eb8846a46ddb49ecbf07c1f2178175697779d450f765f383803645c90e09519ecfc5e656288105c597ee616718d792085216152a85dd85f9947b2d6dc3d8d98991fc15113343dabec12ab1819bf6c3abc54ca0b798624e62450f2b1ec2219ab80b4dc518592e623f7c6533f41bae428e75dd46f60e037b15d5ab37c4195fdc19417ada1b34cfea83787f036b2b2e195aa4a02aa3ff221e9d7834e5d629a58dfe9ee16a323480cf46455d789ca216da37d2fc2fda90cb8d2f1c8751d7c566a0 0x5eab08d916f27255052ac0f79c82db39c58f5d4ea1007115bf77adb7ce66932c00b29ecd27c9b9ebacd34efbe4767d3d155bf4b7115f0b52d9e3810e5c1002acb73bcfd855934919ad6b410b0b61c34f9fdef77964fc005989d71609948c949190b785dcd1d269be63940131064f87981799983d6972f5f227a73b0904059972963618a82080ed70fc4c11775360e5c8fb011d29b910f38f09f5338d38c058ccae3edcc8d3da333cae26ad8aa51a81cec8c0fa4f85a198b52591dca7fd16ffce458dd070325434583f3900c69fbf5d32ff5409710c7dfc8b091831ecd529a64d92a45cc62fce2033c8b12fbbab090aaa4a3528d69cbd593f11ce4 35 (by decide +kernel)))
          (singleOK 143 (apply_cert 286 313 64 0xb8243816d0a7d86c4285b3c0cb13a5f2beadbebbbd815520da4d9a85d17edeaea74867cc1ebd3b9fb36306a3e76e988b20006018535252821135057cf40ce5287234e906289bddb1c6e7cb65d9a47c4a29521bac787b2a5b2895983275127d7a0524de506afeeabd7c999e7c668e276ae3988e207f8318337a4e72e1234a7e6023c0329df90763534a8b40de8d717722c7d734ed66d1318b23a43cef38ce482048f5979f88f297c1b00f05b6606fcd346f50d0d66a087102cf0b07d533636b28ac066b2bce94193bf5c2b4a02b9c9f3209b4b6d62f7eadd28c4bda2cc94252307a0b837d8016e2a67a312076e02bcf0934bd667d1beb1258e2757a397a392138082ca1ec4b05768963cd1faefb17ffc36977c0a2da0fa5e68427b7fd475f2175d8286fcc41cfdd19b836f 0x114746af0f73950d4efa7637f568d5bc467169bd78de584b29e901755ba18fb859a383010093c671769fd3188baeacc66f89d39100da7647ab31208951040d6862c9276d28b484af2ce02729d177fbb058910e3f137e721596ae85efc8e22d72411fc57e826a9df0ef943fdb3695b87e6d16b7abd4979c35c985d53af56479f75fff108a2c98d0aa8d5ef8877f9db3a97976886ce5db8be4f7f87b327a501701129db2c3da9b2d4f1f331e5592f0c2220d8371e7a5851d6736d86a83a3dae5aca306033cb0e7a7f345847e91eac1a0f731e42ddf17db70a328834aca27011f55da9abf57cf45cacddab04c91ca573a9b8531df77124fc7d6856a5429d673f86c6ebdb27dc611492053e3431a86230862571c9118d1afc38e9cc0b061544d47a4dade2ba4f3286dee6334 0x7f3f31e530ccb91258bad831acb6794e72204c61bd0c1f5793ae56814bc80cffc135bb38edb5ad7d0002ce4334cbf4327ecbff00702a104a0fd65c84c92b189b381a3fe3e196d4a01a3c96867851b84d5bcafc27552759b1aed470263e2e57c2db1036ea7bf7cdfeaa0577ef6358d76a5cdb74ea37cab05f649c931c0a034d38d6c5a3607803295ea912bfa3bb747e2cf3bf6109320215461073a0a7f107bdc8213a3080a90a16091710ccbdec864557023ed26afd970a3b07cf6c6492c724b97fa31a1fb5c81a4a0b2887190882f384356810b03b869182ddda495cc8c91c2cfb82c7fd8643938ae2a1509ec1034cdbebeb8022aefb9023fd33adb96bcdedc2607e628af4b880b9cd4a85d8c3eb196f0b1e080cb5ae16c93f75ef52464654613b303194206c9360bdb 37 (by decide +kernel))))))
    (@joinOK 144 148 152
      (@joinOK 144 146 148
        (@joinOK 144 145 146
          (@joinOK 144 144 145
            (singleOK 144 (apply_cert 288 4933 80 0x3769629899368d23de72fa4d44a03806589aeb596a33d5eb3c98db28d9e1d8832b8e4d638b2beb4e2cef1c63cede5fc46a1ba4506281205aae0999fac0065acfddeaba43989d389f0e4bfbc3df78ac298fca813f11b982738f5a15dff368277d469360f07f92947fdb3370826bf3b15ade94501b6020c0479a359119598dbd57f4bb6339b43e6d0cf0f2405286e1fefbd87be1b6bc1ac5fd22292e535163d0536952cc8d6986c691b344c7eb2e7ca61dfdb6a38e4bed683d17ce8412d3f864f3261f0f6561f7e00109acfb3e9505dc25599e84ce9b1e9f620d445f45867afb95d4c4f6d00102c9e536612303d15769c8df098e86e54dd55ddfb980acfe34c033c0980e42e380ad44f5319b681372241a3f6435786cc27d89ff1e2f8430d285eb8f955395c323b12c362b7229064e2aa606a35f362e4499dcbc6c5e93ecc1512d066c96d4b94d812fd22119e6d844ee5a7b48ca7934bb4ea04814aee5d7e1c729ae2c29ad31cc8d29d1dbb9a20c2a4f1add52defb2fd0c415639fdc9ba1ba6741a21e4133fa09a5ddc8124345a13fc267d6136e8d002abf5a0c8e6414171dc3eb463299ac494682e9ea0ee779897d4650b05dc616dbae18feb83167d3e2 0x3369bb9aa648e6f491463b2d5f7330bfdee2f92e38f0454610072bfeb63014b66a9b66f752d3f39d42bf9bda56ffaf38f06405eef89688eb956c20d5c1cc16bb2b20fc7b66a72a76d5b6079a265b5b1eb78e91f77cf8e1ce6f258a57653ceda91487621777b96486bfb818e75d4feb16a0c7fd842851541061ec35c0c8f02de95e77df200df5cf9d004ac18522563ce231d5d11c8f92b56d8b7bec6a60ad9bde0e989743e25f8cb7b12547b96dc0e42b96f33b2795d54107fd23e5e1206b35930cfe3fa991c1b0cce9c1ea58b74f017ea772a5927b4806496588f5de4c78093dd88537a2ce7b411c748670efdf18798237f37d8d74275ba2eaa47270413138ec421a13198e7d1f7a095e5a17c9a271fba41a468e554a8e91845e52efbdccfef0859378494af87465430e1cd512a55fd2366a6fc5b68e4efe3b2e65e250f0412acc88921fcb32c8ace0fed0adc032d81e0a4918eba30defc252d29c8b3fc386f00834393e53174a32665c201cfc64c31dc773d86f3454603d3ea0036eb6a68e5778f62e8f617aad5a587828c80a9f04f280b4155b0d338e6f9ad191f12858edff1859438a983f10536869bd5674d2e7d39c5063cb5d2f589ac450004 0xdb5c07023240e2042155909c6a817cfe83254ae7d63b39ddd7522a410cc81817afe77369f8d156b0c6329c12316a78993441c71f3aeb5120ede0125fae084e641f1d0f898fcb4d64e6b75327f046fe07d0e956d935a3225f1784556168df06b0d6285fd5b45a59235f775cce17568732385652e206a064357dcf8d3fec0f8f7212e632b54346685c31246db009abefd5c9acb273b7cc92e6aff02be4e21c8c02ab6f43661ad6dd3e9119ab11ddcdcbaff0de97a760228b340bd7a929b95b1b18f9159c734e379a6ea80e63726e3a26460ffd120eb49ffaf46ac6647693c1989a05266a7a6bed422aa8316528e60013634587a52979901e59271bef341f66b4cb899e1527a1f7239499598751df7466a53b16bd1f5f434fd5e42d73673f021133013af0fcbba0709fda4d7880931e112cf9f832b532ef5972a31960fb61158b32724b237af2020f5ef534d4e1e26b2c4583da431cba51f2d95a746373ee375c79bfafdf7c3b34b3bbb3754fb806bdac7f8c4f778040258cb3f4789d57fe3d7e25c2089df5ae24ca46dbfda23fafb5c0e8bac35df023b24ed52e679f10e2f8231bbaafe242e80ba0ab9d99a6fe0695b647425eed2472b00befca3536 45 (by decide +kernel)))
            (singleOK 145 (apply_cert 290 59 54 0x3507cd896b1076c661babc8e8ff74205ad8c9583f20455ecc61d5e991b449a0a14d5478c736ac5b4355c87680aff192b6ffe506af6bf435a3b6748a799e705ca6d79b1a54fb212e3d192e60cdb03bfd5452a1508d8d5ddba4c68683bca99364ee8ffd98b6d2e60bdf3755c69697f5a58b4754277a7fb7af396e7bfcd3af7ed4a823bccfbd114b522363e362b1e81085b5f6683e728e062a29fc0204a6734ba5be89b40b81f14285f1f72b1d6b1cb34bc5475f8b555b2a8831947a0f2b5e3b3affc62753b2ee3663d352772bfa58316c01a48669e1c1b83 0x1b108f3c4b598edeb0b7e1e23b97ea7aa1f58c28821a6da65b312a7a40270a433c56305dd410859fd055ccfbeb3f0a8d16327dc27c2a95ff02e8559288a650aeaef3f7ec08d9cbe05bd3aad5f9fc424cdb75dda57bf6f57131a1e01159d828757621ce56f5f0a9167f1c99a55310ee3a11f15729c52eecd45d86156efcfcf65d60dfd9302dd1bc10e1d19cae0aba6e2624df2aa7e5c57000732568b32043faa2c568384e398a3b884c2dbc217ebd8ab14b016e06655ef910cacadda15ed3cf18ffc9d08fbbc36367d557f2b05431e4b9e934fda95480e 0x2af1e1b9e57a342c856b70e237240b2591a0f10e219aa7788895296fd91df75a11952698a287b40850ba32095e7436c460bb4b5815588184e5175d643a6e9608ba133787cbe82aedddcca06693950aef3f8baf9ff9f904a498c4f7733e72dd62e6d70de4d1ca90af1e7ce5ad1edd4707dadb09de9080a31643bcb2ec9c8b062fb8b72eafb2aa9352c4b0ef91f32733919099df6fb52370915700f99f0b9f0ad7e3d7258a85f8a4f86a29c5c686e3b4c5e9cb6cbf9e56762525bd30c68434af69ccc71c891209968aadfbcb6cda58d230a37917a3b5a1 33 (by decide +kernel))))
          (singleOK 146 (apply_cert 292 547 67 0x41fe9edb8ed776eae4e2cfd9a3280d83ae279299beb9d2e7715b4802695a73e5dd739f8174a3170a25a5aa4dccd23e6d6889d1da22f666400f17e2536a295a1cbab07743ffb3482cd30c89907a12c9163946b35d3ee9a55ee9f97ebcfe0febfdefcbecd0a2263dba362583e9bb67e7ecc78618798d7af84a8a5be2d247964c15e1acac74c5e2be2d07b551a0aa361f20744427b2e79d7356324b878f91fbdf058dfa14ad4d3d083ba7f5f076e7d3d5afc6f2d05a26f47e3b7ffaaad8f78cff2ce5ee3abe8dd8533f186c6ac93d133c3414245f33bbe88c9565fafbd8a1c960349afd7c95bbc92a272d82793f69732bf782d6405b1416bf6d88aebaa79100a2f8a874bc10273b9e7bcb5d409a694bd460b391e066f1197cb2a668269c242f27d997e007545daf0424f7112dfb1cab6b82f14931dc459606cedb48624bfacf4d30694a6527f51f66e89385454068662 0x212b22ac4807985f14bcf41fb0fc136139424d18dd80b71ad9f0c4f824057390375a9f756be7215df0e120084a1c357fc6261b201b446619fea7b607adcfb88b94dceda098794f417a5c31fe29cee3a23146226b88069c99732e4f775531e3e89262274de707a686c246aed5fdf9587e1fcb2b8858a2cee8be7db2c05195470d2e19eba2876eb14e2b710f701fee7baa42594c88e36e20eca9603307bea223b3ee8f5d645b94c25c89e520a11f36e3f7877660138de769a1fcadc864f9debb97e86c622bd21611929a81f68577b5f66af36c734aa7b17b5f3d3b81ffcca353d8f810bbd4b4e542f6e3fa712f8dffdea6fe4e2bffaf7b63af7140ca5a97c7e6f58dcd6a9358a3b549ca9e8414887a4150710bf6371eb9a822d4b6ecc70a01fedcab2a8d0fbb2c1ef77f8d929eaa8f207470bba0365626ccbb15415c9b5a18d21d20d87c3bf42beda5df89975f644 0x1876d237db959852a533269d26415abde7c522c4c3f1261fba26b14564f764b2477755f7fb5afebfdf89468dff344f5d82a6603d0c1aa2fb9ad1130855b4d40a36051bcf9689e2b1dffb67585cdb3c1df24d78c83bc042861d2e363b0b444c39b7d20db722dfb505887202eedd529f3c0f5ddbbec48072a096d8d51a4e091c9377fe6fd89a1ec9a3e754697132211e83529b11df912bb0ce890ce811a07d7bdc820944aea4520db39df365e045a1b00a0b4dd5c844dc40546458bdc7aae6e851f384d29e1b0e5cc4c3b0b8371b5a700710198f9f57cfabd6b65e174911bfc6cf0bcfd778c95d5163705d7836e17b3347aa8c9712e54c51f52b34a1a4f36fc7d1a6603c8d0daed6eecd0a953428d787a313d2ace90b050a2e69793839b1104add0f7857b054e65bd744494ef000d69b5b0de42a4c1c112689a30a6da6abbf7612268725417e02f060b02310535c3 39 (by decide +kernel))))
        (@joinOK 147 147 148
          (singleOK 147 (apply_cert 294 521 67 0xad839910aed1ae44bf148a162fd6a124af6854a90b54f94b72a64b30a85abe1f3833871f10244d89e85b0a0b5e54a9ac86faae4c9549bb30b4b6cf769d2260d2a277f2c8be0784d26eb70e18a071a14f5caaba7ecc1af1bda7f7653d1b41d9c84fba7db68b031f4ab6dfc8e7cf9ae2e4e310d6d8e4052a3ce53ae90e2f5c4f662ccecf7e1e84718229ab47251de9f6efa84b77baf8727869a8b2aa1708ef794dd4047a15e458297e60d91f54e34ce63198dcb2c2ec11223b58dde1ca8babc75dc96492554774cf8f1d6ce4b504b9ddcc51ee1091d58e6d3dedac9839583bfff41765bcedf7951f9e34c1f8d1ddb108a5156ce7265f4afa7a968b64d65b3223785784fba6444ce2a8462ce6d5e89115a88b176d927b24c78317ad2ce6384fc555c6d487d95a11d028356c55560f5d0c98da821d246db89966458fd7934b08e4a34724631cbbe17f9c32d59143f42a 0x60d08045af5991eb3096396a1de208d4475e2ed29c61e493952a1dfde3c5d2f4849b6623e31b31d4eb778d1ceb2aec9fcda9ae1bd6543c6f63cb1de41df13ce7505d974a163f948cdf01f1e99059f984a88cc63dca487a411016c239736c04f6eb6ab7e1e5d0e1b22cab620f8eb21fffa8eaac38f4f011f2f3bc577fe931700fbe84270b0fd58f2b1f206962406bac857d5def795ee46959d1f9a84bd93f4adf00abc53073b187cae96004aa2cf1cc700ac9800dd83af473977ad2c35f3300b119e29449362503753f6e88cf650a0d02a603726e6c70efc3757aec3ece15340a509511c467fac922074e5a5aef6dbfac2ee3018589602c24b6427af8a3b0862508dcd0bd62b49ac0dcef77e96f7d64bc1438a560ad5c7b07dcf430462a20204fe715abec0f357e2b139748383dfdc5c29cb57a7eebe8c5043abbdd7fea27e6b77235ce5e0b355acbd783a87635 0x1169ddd0b86469b04be1b748b95968307f08d9353ec315797ff02dfdfabe42659f3f6754e0e65785a10febae7ffc3e39bc685a52005eb747fd1d6c76382e7d709dec18f2948841249b60ed5028163790a962995317154312faa745678abf6d73ee3d967409f2d75a28b6263bfd3620bd6dbc722e938cfc3704039105739847caa6ca0db464940136d21a9dddc0959a9f9b9c384b2786c2acc356f63346379111bddf72a24d9cb7df5b943d4fc515e6f24b4610a90e8173b6c3d4caef7d3673bf64b07850f35cc7b6deac493de344216a9154aee961bcf6de2ce8ad9b4a6ccf6be2d763ca9b7be01c2e623d4f91a70f49c1fda33cd502f2b5521cdc69a7363f6de0b248881797dc2870881c2dcbe9caa5f140f9a599a85b1733c996c3a128d1463c5fe074b2c9da58be8d3ac6e08d49fe0df6c5035d77436b13cec47e98f6b880ce351b30d2b0b7aebe7645bdd2 39 (by decide +kernel)))
          (singleOK 148 (apply_cert 296 3727 78 0xaa48f570f6bd423e60e9f8371d669a72b3d493b1a10e496b929896af9d62f54f7c24ed47fb9b9aa5c01020a7b07f80dddbad69d0da503288a0e53a97f70ca12e2b0629e807d28f03807ceff5b20cba90e929878f339e44010b9cd9860aaf8228697642da48f52036a620d013c392d4ea32ea7d8a51baf314014b0e5a3a823f24009f8925ca90578a21bfc2227caafe2ab3a96149b970f7309297ee7e30292a914b019218871195f29ee23f25bb9ccc2b363638a4f3d3bb42e21864f70041f9c03787da4a5d4709ea63a152b3bf77854040903d6f2989961811fb0754de45e348028a681ebbcc96388d2ff9156935be3afa87af50ace0b065f8c287368c1ac1298df7c18ecabdc0161770f08582bd5cf593da950440597d2fe4044598a71d14a0018a531dab1f53ac69cb4a7ed34b02ce35de3634c2105ac5f1dde5f671dcbfddbaef374ae3411edabe11abc1ef575a89222e0e0c2e744879795dd5c5afbd6c58e3d1fb2a37dbdda2b191123c0c217bfb13726d26e2130350e0db01e86af1d3925ddd4e717307be550b2fbbb6398d3fd8cebd1400ef7813640cc4e5f1cd06881d0acb9fba0b0c609409af6d71f3de6ca404a919f234db0a789ec8 0xd9117598c39c851ede24598d49fa8d591d56d4c0ea691dc1ee2d4ce7af4af6fcf73a3b09730dc0c5b71c1a10adba385ee3994b5fd369fd5dd091d4faa9141adbe89430b140f4fe9a431e73caf161f3f9030d33b5b528395789a870105f2b05fc4999014789644597ec9d67fd071c73a679bdb00fca0e032aa9108f286992c6af24a754d77c4b0b5e8fe28523feb39bb13392b2de1f031f9fb77c272e433f598ed7d1141ac0923efab14132b8477c6e68619a4c93287e6a163981c4b74e4b2e9316070afad1cdc1fa66d3239fef256d5d1d7e8373ed95fe59fece362229bcdf049d5fd37b4d936220467a2ed931d353afae87c6d99f7d1a70979a867b2d8793a25aa7911f5cf463ed16606d37c24d6a57435527fae07e14ecc81c63d31bfc657333e3243f44a85aed6b5a5469a04b1689e8360151c8c4f3efb15d6aca7779347cc2cf0c97214264a99390ca200a6d3f8d6bc73cd5093a438e982ab674dfd008ef565b6c2bbe3ca613f1f35b953dfd7b6a88949f462cdfe2329f569bfb7a1a916deaefe9cd8a53a73bc2be1c982aeeaad2a5e3bc7bb1fbe6273d8bde773930fa68c29c1b7747790153410c20872cedf9edd7b63139add4977f2 0x8749ad01474b97b907ccca4a9d7628c1f77e9e877b5628fa8387c7ca741204c2d6883ccdd8da3ff146349702ced21229c03c7b9627caac43f0775419fce751d3741aecef2eaeb8fbbda6d5fccdc988aea3e0111deeaf3ca8fcb6e685c427aa5bd60206762d1c9a6963c5b13ad1134e256fc02b619c9367edddde1560f41c3ecc2a0a47a832a5442a37bd702fc5d2cfb9e951539d0decb32f145f89fd322ccd5d3b1fd7915c3a726262d82b9403395104ee162fceb347ed99137c2180e658773879d9584ca7ef391a237a13ba1cb660b5a0d83f6646702a8b00a0ac1a266b48612bb9293f93b83882cca53d9432c2d4e5974bc49dc1d732611c2c0a751e3c3e4dde51d46b5547185f456a95a36c3b4f49cb7ed199496e443a247b9fde106c8d56973bce216a91d8db107c9b70c58d584c70a2bc0b06470cd79a135d9a51a725a43417ba93efe031ead82529dfefe46529cde1259acd40a08d7d201bfcdc6334777988513906c4260e1dbbacfafcbe4c757a3d87491391a04dba6afdc70d36815c2accb10cb3d9946850277c5e8a217c4bba234db6f9c7a2375461fdf20fc20387e5725798c86fea5ea29064ac85e5deb71fa20fb55d1621d3f 45 (by decide +kernel)))))
      (@joinOK 149 150 152
        (@joinOK 149 149 150
          (singleOK 149 (apply_cert 298 4021 79 0x1003a355238e15c7c8e84e1e0f8d9ad625bf136b82e49030b1e75adfea74594921cfb514c333d87b2c8e6582ce2142573688f7b343d4c58510b3e4e5d4d49974581f5af6a54c39498e0c20bd66245c5ac2761779054ef62215f4cc360318a8052a8964fbd78b6682de00b22983ac030fd592b3055b404160185cf5acb34d4bbd6bd25cd02c521566221b15bb4bdcda16a907dcd77a9692761c10d8407c4323ac809acb87bcf98a6e7c0a50c1b96682111776184014b9ae318bf7f19744d42067fc1b1a5d6a4f0eb729acc8c30c27870db569b6eb5a4a90856f495f13a271907cc5ff7865c225b44e2719f340c3cfaddbf2d721c9c76a6de805bbde3e596c6dcb6b478c3ed926a2de5610207867e7ad5e1bf0b6623bf8a485f41cb80755b1641fa899f56b2fbcc827256a50c3f8b591544483ad72372c19d9dab235084e96b5c383550ac0e6ab5bc4848e5a5aa02407608819a393569e7f132e35249eb45489d6fad9cda7f488233e7417555ad7e44778dc6ca9526fa6cbb9a699aa498a89f7acfacb4cfc515416fcf0fc3943c8410165c5df4f806b514320ae0f3005afe075ad386d81958c823127d6a8f8031605aec761dd733245ce8d354cc03ff77cca803e04e 0x12be92a9af798d2472b53dd2c954b206386f727bd3a7fc4fc8e2d93f0e5a2528bfa4191f201f04215422190a39f460121ccd541f4e4dc091e59db0aa0f1ecfd47294600b12d784a9aced3c838b3e256ed5ba4ddf02fed17bad79d2c06941c29709ab0bdb340f1596a2718af2b35c1e06c869ca27ed66f7c5d30baa4961061fb3226b334822089a0710759961919e09f39153aefafbe637c939169a91c3886f01e4dfb06ec49590676582d7080eae16c64a1007ce29cfd018a3295e27d4d910ecf82906341b4df7ad93f47e2a41b616d9399e652d368d593eed2c30e7fb9339282dc9495a05d8c00c1281c0a1f614d7bd5700d89c77ed88b2865171533dae3c1fde9fe06c017e413a79267dff9be2ba6dd9b0fd459ea08e866f01478f940ed9593ff371655878bfddefa767c6347dbb3a54575db5412e25aceff5b78f532f631d3916dd7d6cec75378b1bc56bdff76ba2d30a45f4a2a41ded9443d2bd35c7bc40c62a7755c53b78ac4c073baab3b441770c764740865f1d08c69192f8b6a36c98b5ea52ee81a71b558d05bfd4563651e6fcc9346154e8e85631fadd7dfaeaf6bb8c329f37969cd3445110f9e97ed1c164f5361eee95c2caba0b624be2b25d9ae2 0xd23b68caa7d6e4256b2b607a06d9c78d3a47c2eea373052255cd6df9c9b8d66fa596e0983ad1b80432ab34d078e607d23a1306d28e7b76f52279622fcdff0b0133b3d7c7df2c97d6a56484ee59cd04603d0fcf30c89a3bb6964bbb6cb93fcf1cee31691fa9700d274b0f2545e22c620e820d591711c747a3078db5d956787f9d86c817a670623abfbf8751cb2868f0e3ec97f629fb37d48ee40fb90092ebcd7b947ff443efd682709458ccd81c5d2cce4cb1ec4a32188ceb52969d60455be46f33b8e4cdc8e93c5fd9ab32acdb71837e0e50195f9b7c32ad1e12ae2e059c9d9160a533cefe56651a9682e1aaaa8bf89f16dbdb72596f3938b90988c24601a07b71c83f7d3cbcd21b8f710f0fc53f20cf6e0bcb07ef453532fadcd5b9b08e6c57f9608168f184e0d2f07f2d630bd8adc1dfba5f22d772a495515d4405d8b6289595e221b35c18a07137cf6ec29f2ae60c3bc89a8831f39a2590f8cb0dbdc0a829937f8db5fbe70584a131d4db082e1104c07daae9c6a3e09b26f4bb7dcd9728645122b22aa949128636d9d7b90e988d819dcd81f3e602b5c5be07290258032d7d40779f26cc7c9bc2df4b7e45c423eda8158707b88dba81305220ce2a3c45520 45 (by decide +kernel)))
          (singleOK 150 (apply_cert 300 5147 80 0xb6bc046800c02da451ff307ebca313ecdbad3e5c85ec2be15bcbbde880fae3ef90171a9c9f69f673d5f0ef0475090d608fd308d9d77f306ee694326b051023053ce2586b2f557b57a37e212b3a287d8acff1104123e040b8a912c2e148331f95bf2bd7dd063ce98f0df7fe741efb980f2c8726281cd3f3658408a6c5a3bd446040b33071b91d5622a85652213c5936a800596648e2936c3230172e42e3bfb6b2abf813fa8ed2cdb16eb42fed5da89224a39836224e80c415faf8a365cdbd1e2796827e5efe84070e1edc49ccba9e571f938fe537f2228fe566e120eabf962e5cc5a19171e08db3ff837887f4f4d3ca62ae9767829b4e83af3b0b8b107ff2d0f33d469f18c5cad8c1b09ce6f273e3200bfb01faca77c67284d58c5f32362606f608e3cc71634acd8f9ace8bca27aa5d80cae6727bb3cafc1778181c8e5006e180b9729f393e527349ac96849f9bc64bf968a3b5f812f9a7c8fc12550e75bc36bb14d0060f775f90f763ea3a63af81b11bcd5908a366e7947d595ab5c030624a2751cc5c010a799a9c0d7755193410bb84462a34d6aa3e4e8085b78ef6553da33dc340fd7f2322ca95b410d28c2bb43238ebe4575eb30301ec9668c6094ef7c2ca444a4b11bf7df84551f3b4c42d049d4be3b 0xa27979fccfe3efa84c5bb399b862b91d9a77443338f5537db6e365d36619e6bc6ea37f756799ca251292ea3a0036a26f42e6dd92e5b40d0f77ad9a53a4cba15078e2cc02324f9d45c4c0bfae1bbd7777b4420cfd13c303a815360033403a2bec89164090098fd437c1cca5225cdd6cab4869b9585c6b7047fa95aebb5beee82b93aff1a4a1324cccd78ac6e23705023ef5e434115a9e2314d91e405318c2b1c0677549a678d78430d7e883bfccd15b6df0fbe58d73cbe93510e0ff52fce5356182446ef8a1c7f501a912d1fbee150530f901d05d2ac68fe6fd74eef5fd7c04e7dbbbc85777a92334330d2aa002849363e30e56ff002faee87245595e1b8dfe917bde5eee6eeb54f079beb3761570523e8a86fdad9c65dfb530fbd75abd8703235f73b3ee392442775cb67c800f2a267ea335642bf452ba3f1e039dc1477083e71bfd14ea2c1398e5f948f23d3fdf27f684e2b3e9aedc607f6f160a1d3c781b4f3adeac37c34b980898863d85f4403a783ff9c39356d7f4285536eeaea7a137bf0ce687c8d215b3de987146893fc3edfa4c596039bc4975e75eff2e70d2a0f09c428932c235bb023d23e3d3956f7b476c9976bf84ce6ddb02c91f1d4e2cb5f58788b0930de04ab88e08948ff2f61c98c9 0x8040ecb4c0bc4a98d205d4107e7b7d8ba15246744841f4e0ce9f152769dbb5e8fe3b7e7b33d7dbab55965a961c3562e7500e435097ab9e21f3493af6c4c67cfab20aa7bb4dc941a32751baee41a32ee2b4e421c292ace653e820b963ba1fd44a8fdc2e86f3ba4c99251dc23c596fc2f1fd9124cd6c990eb17729bf676b6914e8a37eb0c8b842d286b2567dd92138ac6f0e81394b5e5e9e48152a3e1bb7aff5d4ab37ea73cf59628588b923b8be7a0d421758da7896c76cee1abb1404d3e2f217e575fdfb88f8a190b895e2e1eb3b43dbff2b676b6b63695237478a49dddd8f14aa98ec9f7121257d51a52a58efdd27fc564d2632e27f95dd619686a292aa08e3dc7c770510ee4650c00cf30f4ae62c3f278795103985f9591f8dc27d4d7ae100dd6b6f35b1185d3c60fd5f9de423299e570ec8e4ca839847bbf5d5cb3e79088b044d55da842b2a3c52b2a66b8bdb6124dcf52bd2ce454ea5e25acc538da3e0eaf313d6aad788df4101d812322fa7f338f9699d5d86decc236f510ff2978ac595104deb73392f1ffa5895c3282c9afe7810cab1d947685b8890000808a5db7426c63ee0267058bd9f37698c2ffc609ac40f7d5c311293d630d1b867349fb9227960c4557295edf0cca3580d5a1c2c4757 46 (by decide +kernel))))
        (@joinOK 151 151 152
          (singleOK 151 (apply_cert 302 1193 72 0x7f81711d8bf133fc1fdad02f1a02b2721c5ba5597f57b6f6b43bc299c99c5c8c4bbf15d052235df70f436185e00c03963de4de72cad0263edbf62eefef29e14f5b71fe329ce5e9d400974a31eaec12ea95fe5028810b81782a15ccf4e9cd6590ad94467e5995d6e7a4d78a6da380d5d1b1b18a6bd7ec03f0b4360d7be5e03d3e69767c4946cf555528e3eb9c05b78fa055b907bea8f47a8836a6e3572e47be49b99401550644deedda8f7c587ad3934aa800c5612c69f03d2205975b5709b39e7971e6599367323355d4637f03a67baee2c2109b9286391fa100ca8aa0cee8dd3b2e283589a0f785edd075ade2fc3afd2d7a404979a06852c0a48e56eb6315f686651f3afef6ab672e6285b19c7e2505852a795dde43d5a277fdcfd5e2936ce3558b6d0292aa0308e4114f67136a4a06671b18aebe44ba5eb2e64654d95954d43543b5ad79ea5f8693c1ad24e3777a96537aeb39abac7c65f6f038eea1f4a015fb2a27019253ff7454ea1ee6e6b1749caa0e52a0db942e6a604ee11996f9d65003a6c1b5f 0x2949a6698232b2718eb9eb68e80ad55f2469a97f1cdfa2e37296d5376bb39c17b8720424246862afa807b284ac9988b58feec1d590d97e516abf4e444d3d69edab51ad1591ec87b74cf8b055c3bc916df5da0103a6e22957450903598d752c330c3ce8bc98e04e288f6198a868ff3457cd0b4ece30f2396be57c9eb6b14b9a1edeef439cfa73ef3bedb0a6bf0c18c77630a9db50a4fdffc5940f949024860d73d6ac1c6fee593bc4849cea39241de2d646ce2fb9556fcaba23483ac71ef28ca556b2d24e52f67de6fd533325bcf48a5b083d03bba52b9531a7babbe5e6296829bffb429839d014660630c145d73995d406fc52d1fdc78aeb523d36c2110b015a697e9f0fba64bd3612c45a479884f04a85961372d71327ff3e8f7a323fa87a92f618cf3e73242b65e7faf8bb774c276d0c4ff3b54385291a2d90f950ae22a2f13136fc2254b2ef7abb8d471f75f6b074d9dc1da3c95df95195dc7c1ac84eb1277fa819ae5a27bcfaff837bd7367a33ee20e7776c15248030a1c5315cbe2f1ac5312d0f1 0xb6adf61d926360408da38b5755dcbe55018dfe24e4a3ea6260fa278735f3af2a8ed24abb0f7d8d6cf3bb25949e94a969f6da98e176469117874b20fe60b559ff64f815b8ee89f5cd3edc3ce846877ae1b7b2fe70695bf22ccf3d4ba7f2b811eb2dc93e9202ae89654efa61f9c16afae19fef92cc4b06faffe7be3b27eca2cbcc66667d49c4cb5139475485df81c15ac6829dffd6856cbd2cb75503224774f6e07c28e3af12ab969af3bc391614d4dea4f02565114e9183f166c24e978a1c738f58edb58410d7ac40cc90602071a559ccf61dc9a8edc8f438335f82fe099e284e8e06c9694119da03a2d8440174f5a1ca9d89fcc6eea4b5893cb66b382f7d02906beb93c6cedeb021a114d25b78d99e5d905055b76d2c8a7e6a5e83321d58801916eb464c0076d66ec233a98bc8161522de1996e41cc1ad7cefe9a53a09c515db6fb01fdf2425f87d5cb666f030e0c3130c9f2a3af75f10221bd1b4be156266200ffc0ee3a2658bffe09558f933d48a7abb750778d99bb42189542486443753a9588f3e 41 (by decide +kernel)))
          (singleOK 152 (apply_cert 304 1321 72 0x1587ded2cee38b6fbd7870b3bbc0ad09efd97ce1acc9112c1234ab1dcecfa74c65f54c210239f1601ee3b47e1483fe2cd68416c5136994b51334c145092475ee102cf8f3e7fa2174622c77c67ff070dc287bc0c4ce02d44ddfd5b9689d8bcfc5bc611ef0e292bb7d1bd5b7e6265db95f0958c188097f6c19b070d0c82ae767267c48707f920c98c53b83d08ab9491d21f56d2091f0ba03258d4d4bb2a06943452d641af2ae486abb38858f93f0d99baea72e627ac6e5eacc2fcca8d1e4c45c85e9b7d64193acb57f1b0082e09e7de0105496d7efb2ab8e46d6ca7913327c796d6d1a82b6ceaa4d7950298ab80c924ab602050fd550c7326e8fc41f1c657aa18fb39a7f601425d2373c43da5f71055dd80a127990562489322c1dab56c86f592e5ba82f42458d143f49fd191e7a9beb9f6414f3034d08f7307f71fc622515044dce3901004407379a3dbe866df0e7c8d09650c9e09bd4e29546dda7ca79421ef3c6017f9d552128b10c663903c73d7ef039c90a01578ae0b63c56947bb443b6f2ef914f05c61018cf619a131a77 0x61a14332a23e21a4fa60b63beeeb81fc2ff7236351e0be3990e1a7de927cdfaa92fb34d2b6745956883e0476bbadb747be76440f2ef9acebfdf9f6f366aeff9ed3262ba9937bbee983cde29ad6a77102e29b3ba643ee164029417c94673774a793f134923d604871fe2abe0b0d10eceffbae0de4932bce39925349291155843b4fe6f6d4496900dbff08628db33952346179025e1cbb7fba3d2808e264a9a169f5e9ff0034e2094ddcc73bd446f8874f543c8ea0612df66ffd21d32a19b40c47f7544aa3cff49c373ced6fb020f1314328426c1b7daf5fd8e39bf9345f34fb4a23adb8f2a9dbd86da50c819341ed3b3e35297a3b2bf35c4f96cad4fe6d899efd9c76b267dc1c6510729ef1e4e4b11cc409fb64619ca7c41ed47f06b13d46f887158816b76afe999636ba90b66f006b02d2fb2159e90423df8701d371ab506d631561363dc07afe6a4d8a06f5247e7b12810b41ea8365cef5d7c70bfd985e695e9d1e5be59d2557ee3bdb66b31faeb007a8363c6a6abf58565506ea8aa53690723f6a2b832389c07ea237e57 0x5569eb33cee13a7e1f1d40cc62669dec5e84c956907e054714667108837f5cd332810e730ab0f200c610f623f4936a0006bd99beaf0d8ce5a5e84ad56bc5e843d569868329f69eacee069bae92bcda7544fb90a4b926dc7f4604e96b535c6a65da8edac962ee8f8a124cbf91043da5d83ed1010f6f498de90c2338bce1c0fbcd14cf95534a3f592371449aca8b3a002a92de3026ad7fdc6922bd7cd835f3a7515a44b4c286a0a554d4e846a31cac36a5deb20109bdf125fe34ab0d64f2618ec1d988fecf6e056a399226d1fc19eee87df04b57c18c0a02bba281f09dc841f7a8ac9d1d014e45f50371381abdc5ca02789d7492367f65bc418553939a5d6b8fa788d5749c3239be16a13b1a2180c9e5e4fa385714d0ffbc85916a3d5ca14365879fd3e3e54acead110f36a76e43890606c7b26c9bc762ab57b724c08dd1964c87743fe2431eb6eca32eaa899d9b8e12a5199278a6396ed06d0f037d8b7d12733f44358b75cc1e39148847da9652498d9a6036e2a0e722f2c4644208c8ed2a88deac4d9c69fe6c7718cf79d 42 (by decide +kernel)))))))

private theorem range2to152 : SpanOK 2 152 :=
  (@joinOK 2 77 152 (@joinOK 2 39 77 (@joinOK 2 20 39 blk2to20 blk21to39) (@joinOK 40 58 77 blk40to58 blk59to77)) (@joinOK 78 115 152 (@joinOK 78 96 115 blk78to96 blk97to115) (@joinOK 116 134 152 blk116to134 blk135to152)))

end SymmetricPascalEven

theorem OMA.solution : OMA.R_mo_445673_R2_H2_R1_H1_R1.H1 := by
  intro n hl hh he
  obtain ⟨j,hj⟩ := he
  rw [show n = 2*j+0 by omega]
  exact SymmetricPascalEven.range2to152 j (by omega) (by omega)
