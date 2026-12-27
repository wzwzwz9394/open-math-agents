import OMAReductions.R_mo_383495_R2_H2_R1_H2_R1

-- Credit: @mjkang-estrella
/-!
# Odd degrees from 7 through 307 in Zhi-Wei Sun's trinomial question

The prime witnesses come from Zhi-Wei Sun, https://oeis.org/A223934/b223934.txt,
for his question https://mathoverflow.net/questions/383495 . We only need
a prime in the specified range. Minimality is neither used nor asserted.
Thanks to @jarrettbranch for the statement, @bigdegenenergy for R2,
kr for the parity reduction (commit 7c490ffda76) and the author of
https://lefttosolve.com/p/mo-383495.R2.H2.R1.H2.R1.H1 for splitting the finite range.

This and our companion parity proof use our kernel-checked polynomial
arithmetic for https://lefttosolve.com/p/mo-515444.R2.H2.R1.H1 . Here
F = X^n - X - 1 gives the explicit quotient J = X^n + X + 1 on dividing
X^(2n) by F. We check the primality, the strict prime bound and that

  W ∏_{i=1}^{⌊n/2⌋} (X^(p^i) - X) = 1 modulo F

for the supplied W (coefficients written as digits in base p). If F
were reducible, some irreducible factor would have degree i at most n/2.
Adjoining its root gives a field with p^i elements in which the product
would have to vanish. Python and FLINT helped generate W.

For arithmetic in the kernel we evaluate natural polynomials at b = 2^(2d)
and bound all digits so ordinary multiplication is the exact convolution.
Multiplication by J and a right shift give the quotient modulo p. Each
digit t is reduced to below 2p by subtracting p times ⌊t ⌊2^d / p⌋ / 2^d⌋
in parallel using a bit mask. All bounds and identities are proved below.
-/


open Polynomial Finset
namespace SunTriOdd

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

end SunTriOdd

open Polynomial
namespace SunTriOdd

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

end SunTriOdd


open Polynomial
namespace SunTriOdd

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

end SunTriOdd


open Polynomial
namespace SunTriOdd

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

end SunTriOdd

open Polynomial
namespace SunTriOdd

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

end SunTriOdd

open Polynomial
namespace SunTriOdd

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

end SunTriOdd

namespace SunTriOdd
open Polynomial

noncomputable def minusPoly (n p : ℕ) : ℕ[X] :=
  C (p-1) * X^n + X + 1

theorem minus_small {n p : ℕ} (hn : 1<n) (hp : 1<p) :
    Small (n+1) p (minusPoly n p) := by
  constructor
  · intro i hi
    simp [minusPoly,coeff_X_pow,coeff_X,coeff_one,show i ≠ n by omega,
      show i ≠ 0 by omega,show 1 ≠ i by omega]
  · intro i
    simp only [minusPoly,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_one]
    split_ifs <;> simp <;> omega

theorem minus_red (n p : ℕ) (hp : 1<p) :
    red p (minusPoly n p) = -(X ^ n - X - 1 : (ZMod p)[X]) := by
  simp [minusPoly,red,Nat.cast_sub hp.le]
  ring

def trinom (n p d : ℕ) : Spec :=
  ⟨n,p,d,(p-1)*(radix d)^n+radix d+1,unpack p (radix d) (n+1) (p^n+p+1)⟩

def testTri (n p d w : ℕ) : Prop :=
  verify (trinom n p d) w ∧ 2 * p < n * (n + 3)
instance (n p d w : ℕ) : Decidable (testTri n p d w) := by
  unfold testTri
  infer_instance

def PrimeWitness (n : ℕ) : Prop := ∃ p : ℕ, p.Prime ∧ 2 * p < n * (n + 3) ∧
    Irreducible (X ^ n - X - 1 : (ZMod p)[X])

theorem testTri_ok (n p d w : ℕ) (hv : testTri n p d w) : PrimeWitness n := by
  have hp : p.Prime := hv.1.2.1
  have hn : 1 < n := hv.1.1
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨p,hp,hv.2,verify_ok (z:=p^n+p+1) hv.1 (minus_small hn hp.one_lt) ?_ rfl _
    (minus_red n p hp.one_lt) ?_⟩
  · simp [trinom,minusPoly]
  · have ht : (X^n-X : (ZMod p)[X]).natDegree = n := by
      rw [natDegree_sub_eq_left_of_natDegree_lt (by simpa using hn),natDegree_X_pow]
    change (X^n-X-1 : (ZMod p)[X]).natDegree = n
    rw [natDegree_sub_eq_left_of_natDegree_lt (by simp [ht]; omega)]
    exact ht


private def SpanOK (l h : ℕ) : Prop := ∀ j : ℕ, l ≤ j → j ≤ h → PrimeWitness (2*j+1)

private theorem singleOK (l : ℕ) (h : PrimeWitness (2*l+1)) : SpanOK l l := by
  intro j h1 h2
  exact (le_antisymm h1 h2) ▸ h

private theorem joinOK {l m h : ℕ} (h1 : SpanOK l m) (h2 : SpanOK (m+1) h) : SpanOK l h := by
  intro j hl hh
  by_cases hjm : j ≤ m
  · exact h1 _ hl hjm
  · exact h2 _ (by omega) hh


set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem blk3to40 : SpanOK 3 40 :=
  (@joinOK 3 21 40
    (@joinOK 3 12 21
      (@joinOK 3 7 12
        (@joinOK 3 5 7
          (@joinOK 3 4 5
            (@joinOK 3 3 4
              (singleOK 3 (testTri_ok 7 2 19 0x51 (by decide +kernel)))
              (singleOK 4 (testTri_ok 9 2 20 0x19a (by decide +kernel))))
            (singleOK 5 (testTri_ok 11 7 28 0x15335454 (by decide +kernel))))
          (@joinOK 6 6 7
            (singleOK 6 (testTri_ok 13 3 24 0x160a85 (by decide +kernel)))
            (singleOK 7 (testTri_ok 15 2 22 0x6136 (by decide +kernel)))))
        (@joinOK 8 10 12
          (@joinOK 8 9 10
            (@joinOK 8 8 9
              (singleOK 8 (testTri_ok 17 3 25 0x3f4da60 (by decide +kernel)))
              (singleOK 9 (testTri_ok 19 19 36 0x12 (by decide +kernel))))
            (singleOK 10 (testTri_ok 21 5 29 0xcf208580d5bd (by decide +kernel))))
          (@joinOK 11 11 12
            (singleOK 11 (testTri_ok 23 23 38 0x1 (by decide +kernel)))
            (singleOK 12 (testTri_ok 25 17 36 0x26cd1b74f8b8820be5c9578260 (by decide +kernel))))))
      (@joinOK 13 17 21
        (@joinOK 13 15 17
          (@joinOK 13 14 15
            (@joinOK 13 13 14
              (singleOK 13 (testTri_ok 27 269 53 0x22c6efbed60eb9bc43d3128f5c324b575a507ec34c2912403affa44 (by decide +kernel)))
              (singleOK 14 (testTri_ok 29 29 40 0x11 (by decide +kernel))))
            (singleOK 15 (testTri_ok 31 31 41 0x1 (by decide +kernel))))
          (@joinOK 16 16 17
            (singleOK 16 (testTri_ok 33 197 52 0x38cf2d4c8f97af3b919e3e8d52874281e913fcb5263d8c55363ce59b5f2893e (by decide +kernel)))
            (singleOK 17 (testTri_ok 35 73 46 0xf356a134c74e03815e537d1c8792f29ee073c828ec6a139ca4eb0d (by decide +kernel)))))
        (@joinOK 18 19 21
          (@joinOK 18 18 19
            (singleOK 18 (testTri_ok 37 7 33 0xc28741efb7453ac8feca36e4c (by decide +kernel)))
            (singleOK 19 (testTri_ok 39 233 53 0x58051b103dda194af1f6c4117acf90c36cab2ce98e9d5985fb14f296d386649d91c1b6ccb229b (by decide +kernel))))
          (@joinOK 20 20 21
            (singleOK 20 (testTri_ok 41 3 28 0x2da759d72d95856b (by decide +kernel)))
            (singleOK 21 (testTri_ok 43 43 44 0x2a (by decide +kernel)))))))
    (@joinOK 22 31 40
      (@joinOK 22 26 31
        (@joinOK 22 24 26
          (@joinOK 22 23 24
            (@joinOK 22 22 23
              (singleOK 22 (testTri_ok 45 5 32 0x7fe58f08533c8ce3a63a379391 (by decide +kernel)))
              (singleOK 23 (testTri_ok 47 47 45 0x2e (by decide +kernel))))
            (singleOK 24 (testTri_ok 49 61 47 0x51b1ee4bb1445f2f15bf219378b3ac17b7ed5a6073100558cb061ffe3a8c8c8784b34f8e6 (by decide +kernel))))
          (@joinOK 25 25 26
            (singleOK 25 (testTri_ok 51 3 29 0xcec6e37d483a44c87fa (by decide +kernel)))
            (singleOK 26 (testTri_ok 53 13 38 0x99e1b83f45b5546fe8175d1ffac0ad84b4f55f6bc2cb25d1d (by decide +kernel)))))
        (@joinOK 27 29 31
          (@joinOK 27 28 29
            (@joinOK 27 27 28
              (singleOK 27 (testTri_ok 55 643 61 0x4e3928491b98c98f5982f26e6a355e65f989945726e3ba154e4cb29dbca6db934982682ef0083b4a9df8422dca79148d7630f1887722213d6d8d9c8addca673d (by decide +kernel)))
              (singleOK 28 (testTri_ok 57 5 33 0x106b2a9b191564990ef76d65dfa093f077 (by decide +kernel))))
            (singleOK 29 (testTri_ok 59 59 47 0x1 (by decide +kernel))))
          (@joinOK 30 30 31
            (singleOK 30 (testTri_ok 61 61 48 0x32 (by decide +kernel)))
            (singleOK 31 (testTri_ok 63 2 28 0x1f91d7a1f3066802 (by decide +kernel))))))
      (@joinOK 32 36 40
        (@joinOK 32 34 36
          (@joinOK 32 33 34
            (@joinOK 32 32 33
              (singleOK 32 (testTri_ok 65 383 58 0x30054b9ea04fd5bc21e8aed38678dcbc0582f6e67ef24bad39c25484433aaac6a125d2207530022a730ff812b9e4de02c8f4fe23eee8eec144641a4f8c9fde6225e4fa9fcd8 (by decide +kernel)))
              (singleOK 33 (testTri_ok 67 67 49 0x42 (by decide +kernel))))
            (singleOK 34 (testTri_ok 69 461 60 0x4af1005b708633531363fb52a3a3c29a20f66d97dc3c7952d69e358beb9237b7f9918aafb419d447bf578c00db48dd41095b2f3dd6e5c6735b3e7f66b94b46aece62bdc28b6cb85da03067c5b (by decide +kernel))))
          (@joinOK 35 35 36
            (singleOK 35 (testTri_ok 71 13 39 0x4957f6293b343493850c6b225f897292bde5f4abe814a511372bd68d954a9a156 (by decide +kernel)))
            (singleOK 36 (testTri_ok 73 3 31 0x53f364825e54804547d2dece25f85 (by decide +kernel)))))
        (@joinOK 37 38 40
          (@joinOK 37 37 38
            (singleOK 37 (testTri_ok 75 11 39 0x70acee47f05b26e711a73f72c80743ae57f894354498ef0c0aad8d3dd0b5c6163 (by decide +kernel)))
            (singleOK 38 (testTri_ok 77 13 40 0x1470b22692e24342ca57e1b32b050c5cda317958c7dc9a0df7581b67af6cacd7c3a8938b (by decide +kernel))))
          (@joinOK 39 39 40
            (singleOK 39 (testTri_ok 79 79 50 0x4e (by decide +kernel)))
            (singleOK 40 (testTri_ok 81 11 39 0xa505fdb34911e822dea524d4d267dccc2b6cabc1b8ad14226c3cca834f9502dca41f6 (by decide +kernel))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem blk41to78 : SpanOK 41 78 :=
  (@joinOK 41 59 78
    (@joinOK 41 50 59
      (@joinOK 41 45 50
        (@joinOK 41 43 45
          (@joinOK 41 42 43
            (@joinOK 41 41 42
              (singleOK 41 (testTri_ok 83 79 50 0x4ca44d4201bf979e32390dbbaa5e12a59bf7e1b74a6232cbeb231caf5ca2205981b49a4fa5aff74b3b69f9b8eadb4e3ffb93025094e14d98a7a09bd8d31a903210f (by decide +kernel)))
              (singleOK 42 (testTri_ok 85 317 59 0x15936698dd24535410f4c9df7b87b90b2aee638d7123dde4bbeb2c3458bb52e6ee66a2922f553b5be8cbd9226c9e525ca504ce690f0d821b758a9d08ae964340bab4a2f62ea17b1015fa4bd127237973f70e041ebd385e2e (by decide +kernel))))
            (singleOK 43 (testTri_ok 87 137 54 0x109c2b71277b8ee1a4bf770f03b1ec84340d7270e06dd940aeb55fa4e24aa02da55218a478e9c129a1b287e560da5efb6aa3e7bd39769ac99f2d6eea5bcaf78e7c4ab6abbb04ee8513a00af779 (by decide +kernel))))
          (@joinOK 44 44 45
            (singleOK 44 (testTri_ok 89 89 51 0x37 (by decide +kernel)))
            (singleOK 45 (testTri_ok 91 19 43 0x457256caed6d92f3f973c50f517bd73aaef1c03be3d33be3f8c53015f7fcbf0006580fb6d2b1e21ba6da5d2a96278ceaa (by decide +kernel)))))
        (@joinOK 46 48 50
          (@joinOK 46 47 48
            (@joinOK 46 46 47
              (singleOK 46 (testTri_ok 93 167 55 0x66da4879c752ae2df789c297b5040d793aa8cf30c254ea0ae1713b0cb4a96c187e70e4be97fbe07fa411a0b957e528e62456bcf6b6d5a49d8b2355bdfed1dce951bdb7f456a53640d99b97742980606486fef26d4061 (by decide +kernel)))
              (singleOK 47 (testTri_ok 95 277 58 0xe03c3dc18f4f3a8487aa1962c6eb05d4a2bca3580ee29707f28af5b05eb9cd3eaf6922de6f7c2dbbf2b74aa03e0766ffe46a4c369d667eaf686e2bdf1003f5398a99a0c6b03df39079f3bc4c65aec50b29c12a5f31d6a04d401c5b8b49fd0705 (by decide +kernel))))
            (singleOK 48 (testTri_ok 97 97 52 0x4b (by decide +kernel))))
          (@joinOK 49 49 50
            (singleOK 49 (testTri_ok 99 2521 71 0x29a506d836662c3e85e821698be8f98bea090d432c93943e521199227cbe3d58ededc434b31a1a32cadc569a39951e07ad8a9e4faf244392647e4ba11655d4f31b9a711fc57dc5d1cabdc3b8eb65626c9760fe7dae6035210056cecfc755c9710d6db0e8dbe14e00eed18265283c0da185c97f19247b49940d4dc60e759eb7ca84f9d13e80de86bb0424eb50 (by decide +kernel)))
            (singleOK 50 (testTri_ok 101 101 53 0xa (by decide +kernel))))))
      (@joinOK 51 55 59
        (@joinOK 51 53 55
          (@joinOK 51 52 53
            (@joinOK 51 51 52
              (singleOK 51 (testTri_ok 103 103 53 0x66 (by decide +kernel)))
              (singleOK 52 (testTri_ok 105 353 60 0xec7eca435539b9f53e751ab63076c9395d590f0211b974ef845751763513c6ef2386e709fb4737718d46064b7b4871e5169c6e20a0ef266d0721b898c567f0fa2add62f61b19dd3ca60d2a8efa1e8f93ce866aeb3d301be6ea10304dc6b38e51e0db86c38420ecdb5d8ae6342036bd (by decide +kernel))))
            (singleOK 53 (testTri_ok 107 13 41 0x662bd6c4be3345a8dbba2aa24ab0153d435d4ae7a0c06bfdb1fed1b39eb2fec4e3130a1d46d7967615ad8192525df45bd5f (by decide +kernel))))
          (@joinOK 54 54 55
            (singleOK 54 (testTri_ok 109 109 53 0x4c (by decide +kernel)))
            (singleOK 55 (testTri_ok 111 113 54 0x1c10086b18b9a755784a9b31fc6d9df1f3ca1ff15d162f30e9ddfd99f90c044d7345c05bace86a212c72895fb8b64c6518cf4d9e421a1367d93acfcd61364e44d103633770a8795340d27057184c8c05ad74e58e5936b0ba86c0e1f5c5ecb8 (by decide +kernel)))))
        (@joinOK 56 57 59
          (@joinOK 56 56 57
            (singleOK 56 (testTri_ok 113 113 54 0x62 (by decide +kernel)))
            (singleOK 57 (testTri_ok 115 149 55 0x2353ab7edd94ff3969f9f373460ac2a337c9d8464d128ca226f7e723aae8045d8d4fbbe90eebcb8e8cae697e7e5d2a0408eff4b52e8454e5d0a4da0a1b0d886fb3d14fe09cf2e0e5afdc93a19fb6502092f87266bcd19a508b7f19e2aacbe86f4aa9a902d5f77751 (by decide +kernel))))
          (@joinOK 58 58 59
            (singleOK 58 (testTri_ok 117 523 63 0x9c489b74c560aa4562f978eb7cdabe36c7e2c8e30928289ec07a458f7fd3e1ab04aa86940871964bff8675c94653279d2646c1177b2aaa06df2b3ed869c06860853e1b1ce2d358a21c167a5357ea36d923daa9c8f24f84240daf6697eacd3f0d17919d6d1a1bbff401d4d02b7b49482cc32ff13aa6b5f2850c06a094da4dcc78efefea8 (by decide +kernel)))
            (singleOK 59 (testTri_ok 119 467 62 0x18107525743664c2d93b152ad99d94843ce367ff77d7dc22d23696aa472f0321e36007420b3683b4cf9952b21918fe75eb2b58c32359d7dd03e82e5f07d7f3ac5c9deb89b5793e2be0ef161a89dfe7e6b77c39dfe5d93c68e378473226f7e46c613e9806a847924759aadd07b2db6d19c8199b793403a1b1c2b68a1e775bf9f8b9b8969c (by decide +kernel)))))))
    (@joinOK 60 69 78
      (@joinOK 60 64 69
        (@joinOK 60 62 64
          (@joinOK 60 61 62
            (@joinOK 60 60 61
              (singleOK 60 (testTri_ok 121 3 33 0x89e50a9f7845289f27fc3f3e4f95492c1aec8669410a2d18 (by decide +kernel)))
              (singleOK 61 (testTri_ok 123 149 56 0x79b5a8af1ca836f6b06916abf6312f28118dcc708ce4ef7ab831dcbb84e565f90ab17a7af2bd5a120e7dd9b8ca68f146af8eca41fdcaf58bdc51e13574da4ea9922a98583e1e335b0bd68b94ee274d519a9a97f9c764afab2db57c9d45d6883a68b7ee83482f440c514e0cf70bead4 (by decide +kernel))))
            (singleOK 62 (testTri_ok 125 197 57 0x71e918f4baade5080f6b4c44ef261c8d675ab567dc3cd38cc6d3e4ddd9b879ff09d4c2c1ce434b2d93ce642c860dd1c36452b8aca874f020de65f6fe2ea9c6f80a5b31140b9f41494403756953d8c28253d3e9abf869af0a69534f02899a474af06d7db52710a9474c2eb507741bc452bbfa817c9cff9c (by decide +kernel))))
          (@joinOK 63 63 64
            (singleOK 63 (testTri_ok 127 2 31 0x5b653ecc30796ca3b110adb744cc6d85 (by decide +kernel)))
            (singleOK 64 (testTri_ok 129 311 60 0x9616cdaf2ad263ce6b79fceae99d23c557abd2a2c204ecdc602efe19cbf2d7f08ff83f833b763c757030ccf630b1c78a7ffafa0cb004b0360ebfdccd0f8f100f65bd05880fb7478804e703f2a7731e813284e4d9341183b0d26cb1ce19311f2ddcef3770f6feac5e229f86f9bff425e1d3ebd6564caf10e9187d7131d4df9cd1774a3ba2d19 (by decide +kernel)))))
        (@joinOK 65 67 69
          (@joinOK 65 66 67
            (@joinOK 65 65 66
              (singleOK 65 (testTri_ok 131 7 38 0x7491eb60384679f981c2ccf346bf0834b9bc78463c8e1e23ffd3e1799afecbb572c5ca99f7c9f8d13680daf9e59d (by decide +kernel)))
              (singleOK 66 (testTri_ok 133 67 52 0x150aad856a80f4220b085e5a758c63c031875fdbdbad14a2c594c48fcd98bd7c31602342082788f758ae1526d7bd1e6e36d68c0d1622abdbbb45305f28ddaf77a1868af473139252b4f2e5a1fb1a7e0a83524d8c1c303988917b09a39d37c89c049d76b063 (by decide +kernel))))
            (singleOK 67 (testTri_ok 135 1637 70 0x28daff7ca131d1a457f53f907f852e5e8bd492473e7f8b13c55677cc88cb60faa2bf0f9aff0b28285ce2253b7b118fb7209d955f7b407ca2c3d7b5821b0ebeb4b81c1f1eec0c41e76aab4578cc7c1cf5e82ae0e3fa5be20169fa78085da37a341576ccbff137a4fe0e995acfae46062d39e92e059eee41c02784545fe719e26e79cb299e0d5c237093e618a9a72c5bade5ceb44c83d00119051758dffc822c5a1d648a1fd8c1ba91851c56fc677daf742843ee6da (by decide +kernel))))
          (@joinOK 68 68 69
            (singleOK 68 (testTri_ok 137 3 34 0x50b98cff5ea437dd8a425df5831d4662a64be1ace09d12ba40308 (by decide +kernel)))
            (singleOK 69 (testTri_ok 139 139 56 0x1 (by decide +kernel))))))
      (@joinOK 70 74 78
        (@joinOK 70 72 74
          (@joinOK 70 71 72
            (@joinOK 70 70 71
              (singleOK 70 (testTri_ok 141 397 62 0x1f2904d83548c96de9fd5abc716d2aa8ae5d8c33f16e7668874f855488aa3d763edd272a6a6d328c19319072871b29e3f4349e332e9d67c07f5ef0c83a81fafd0a003b4b9a127d40333b959eed6b0fb996e5272b53651771356ddb8a8da30b1f74514ea13ec5902df4744da7bdc371983e23102fe86297f52f9436510c5f1b7b68e1c79b7c778572ed3efbee43f5a4db0a0c95512c78b9456 (by decide +kernel)))
              (singleOK 71 (testTri_ok 143 199 58 0xb0966536cc49cd7e933cb73b6636957412a0cf91a902759b8c5794e87fbec57863211a7e89cfbf16df9a0dd633473b4c7506302e177d41847b15f4d1ca8eb637e840dd8f8d16dc3231c12efeb6d014eb6706af90a20a6f62a3dd9169ddb68da2925162c7dd19c5222c0bf6ccd24eaa9724a3ba83754b4a0d5f07f5002bbc5f4e4d63c174b0d47f767 (by decide +kernel))))
            (singleOK 72 (testTri_ok 145 607 65 0x2e41fc73ad174b7b3604599450abe8cf50b14904cb5c4bc9bbe368fd80584723cf11b3e7c35209c7fd2ebce14fbc2087b9b9a1c783d83f57f89a8dcac1d5684ecdb63c9fc29aa52b1607d57806f72aba961d9f55d90e4648b09fae59284586e0c34c3831070fe7d35c90813c8d0ea4a4e8a1b6f3bc47300e22681dc13499cbf65357a5784e85d78844b36524875b49cc6f24d17d661ddc4440da807c330c6473dfe1a7c5a7488e0 (by decide +kernel))))
          (@joinOK 73 73 74
            (singleOK 73 (testTri_ok 147 97 54 0xc207cad8eea9ee1ab542ea3774ed3d6b79d877dcb5c92af3b2b829ddba87f7f1c0351075a02236fa6f67651b563dd801737a6562a0da6080f728be51486c09465d62d33dc45261d3cca0a45d267fa080cfea7a654410adb65640601fd48ab6f4963a5aa1567ea4ea7a13d5d0e155e4d071727b8a5303cf8033 (by decide +kernel)))
            (singleOK 74 (testTri_ok 149 149 57 0x69 (by decide +kernel)))))
        (@joinOK 75 76 78
          (@joinOK 75 75 76
            (singleOK 75 (testTri_ok 151 151 57 0x1 (by decide +kernel)))
            (singleOK 76 (testTri_ok 153 2 32 0x17267c1af0cdaf4abf2d6d8052811c500e2590b (by decide +kernel))))
          (@joinOK 77 77 78
            (singleOK 77 (testTri_ok 155 83 53 0xbeabb63901204094e08b16768fcf6cc838a35ecad6338fb4bb5b30ad679bf54bd5bec61a973a6d05baaa010db6e0f7ca881a87dac00a88ee5128f1379d64d5333afebbaaf67413fd7709ee02b5c64f0eabec3b066e99dd9631ce71638dbff8f339fe1af02c1071127ff31fe934e2e7b129a0a0f5fb9ce293a189555 (by decide +kernel)))
            (singleOK 78 (testTri_ok 157 157 57 0x1c (by decide +kernel))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem blk79to116 : SpanOK 79 116 :=
  (@joinOK 79 97 116
    (@joinOK 79 88 97
      (@joinOK 79 83 88
        (@joinOK 79 81 83
          (@joinOK 79 80 81
            (@joinOK 79 79 80
              (singleOK 79 (testTri_ok 159 743 66 0xe2737e1446ee5e5a4fb2f226c75bd662b0e51d1a7b5fd2a1044765a757090783fb9a8e3f4dc9be7c4cd57d583f94261a9fa17aa70ea755a47426c7f202e6e14bd4e7075a6bb65ba40cbb72842454d31605137efd79812b8303c6e2fe919a80fd6b793f3e22c9f85c88bac88c084f72fdd3cbe4065eb5d47650feb6cece5fd9382d41196590cb2fcafd2445ae29b37eec5788cd21999bf868f4a49cb490aad7ca0380fa7c0448ad4cd1f74a6a133d2af653a80d9303079211a38a268f816 (by decide +kernel)))
              (singleOK 80 (testTri_ok 161 337 62 0x19b9acd3f48af0394e9a109e12edb2fbd6af0edea956b179f254ff607f5c8e09a1c65907c2c9c02f64e01ba05575b406642c4895647df1477b4e04fd9ea56c214db60b8f2d597bb02ea0ac45a114676fd7f81af065a4fae8e4f1ffc8004aa67533e0f05ad50f026eba65f29e479e08f5660ac3a6677a7947c813fa6f28dc6cbb748adf34397e9e4c0a5e7c88ed60ac453fb5f37f2f28c5e7b6814b1fbcb7cabf04f491900de02fb3ab (by decide +kernel))))
            (singleOK 81 (testTri_ok 163 163 58 0xa2 (by decide +kernel))))
          (@joinOK 82 82 83
            (singleOK 82 (testTri_ok 165 829 67 0xa431c9aefd0afd57a91d1bef69febeb87967dadc1df1b83854cee6cd498516c86cf6fc330be0777dddcbc14d3eb9fdbe558e6842cdaaf1fde928270d8c5def1f96dd5aeb574942d83c1b43c7cfa0588c6ea40befddf24732c1346818b7782e8723539a054716e47bb9cc60ff7e96a75f6e6d58c6eaddcaef6b5fbda5561d3fbffe5333eeee978f8c1a4e13518e944030c3903c66a2bb8612e98925b8e55982dcc45968f049dd0b7f9f8acd33029fa26a92ffac8d4733238bb09926dc82ccde75ab0a738d9d5ec29d (by decide +kernel)))
            (singleOK 83 (testTri_ok 167 167 58 0x1 (by decide +kernel)))))
        (@joinOK 84 86 88
          (@joinOK 84 85 86
            (@joinOK 84 84 85
              (singleOK 84 (testTri_ok 169 1013 68 0x30a21b25e456267b8d0715ed8f1282f24986c2e65d362f2fa15366d7a16d3bd6132f52ff6d4c8c31b209e34d7fe649c871b34ee1321af4a965fba346d9e974f67e6affeecaf1f8a27121f7e7c599b7c27593c49342ed8614e63b95d0ee5d3c5e0cca8b71d7b9d4f86b86c02dbd7d358c435d29e2067198a0204e70b42655a9d7263a22a16df22bf8823da79e5db3b00c476d7239864b291c6e2dfc172702ff2a4722010c9b02d21a849d8e5c297938c4f63e36277628b592be8d8866911075454fb57b72d283dc5f780e8ac809e1a82c230a10 (by decide +kernel)))
              (singleOK 85 (testTri_ok 171 2089 72 0x236a33521f9545b34f7519f3e98c6a91280be6b5a869da662b1802d061e0fba63342d5fb51c2fcdd24f9e946f77f11a365a73c70a79368d63d184fe77c655f1bb1bab24850bb1084515fd5f6cfeeb20e0cd6976e6083ac9e593226062e0e61cb1dd6c41dba91596c9ae6fe5fe7db5668e46046fbc55c7fa09c79846faeaa58833055f7e3485d45ad103f9f8c0f0b396e1dedae1218ae0f23967bb0ea546bc3ee5fc0da3b43dee718f5e1a366d3f92bd504cccdf01212cfee07843052ba55c067fa71cc57e9069123a107341c3d4884d86f53bd20e04eb73f791dd89f1ba524567b1a5c41c87b1ab28673cac9 (by decide +kernel))))
            (singleOK 86 (testTri_ok 173 173 58 0x5d (by decide +kernel))))
          (@joinOK 87 87 88
            (singleOK 87 (testTri_ok 175 137 57 0x2cf33d967fa073dc19328c3702a8c780f75680e5da51fd6be8525b2b9f47cc2afd94704237d8d738debf9df55333de330f0030c824732b5b4048630423880fc7a032eb4b33139d2749a24bc758efc8d1f6d69a82007615302809dc31002d7a004a9581ab05ed6c760d49490822b3066f7a0933bec6eebe848cecb3557bef6d8f4d0b0b362e6532aa68e8b0c9aa94f68039c3feb0d710ac31cf1adaa (by decide +kernel)))
            (singleOK 88 (testTri_ok 177 2647 74 0x7687a7b6d820d4e0053da0b2150045c06ab28c59e083b8d0143af58a7fd2d602da73a3756a1a15d46245c05ae563ee1184b97d22f3f0998e9d044d2a7b1b184ec897e3228c117ef345746a1c9c6ea040017307faf41756512841b677479da47c1b9f73dd32faa55aca74fb1777ecb3176bb52a41baa289a0dd31b180d3889e4d0ee02ae6193052fcbe615610735e40b6a06326941bdc4e5e299f3f7ade4005ec41e98626fcb2046f2858f352dcc39f8af951f786de011adbe63541a1173033c940220d2d70744010adc8e5bf504879f010e5e21099c3ed7b3471731c2e7dd518f2454bfa824a2e5176ca5e595aae3db61fa566e0ecd106987034a09 (by decide +kernel))))))
      (@joinOK 89 93 97
        (@joinOK 89 91 93
          (@joinOK 89 90 91
            (@joinOK 89 89 90
              (singleOK 89 (testTri_ok 179 179 58 0xb2 (by decide +kernel)))
              (singleOK 90 (testTri_ok 181 181 59 0x13 (by decide +kernel))))
            (singleOK 91 (testTri_ok 183 359 63 0x18f60428e9486534965af41fb5179f58f9275e056b428854bba4898f646aa377101604bf43c420fd7021ce347e5aa0e1db01bbddcc5b1749e2ca537c197e1d06bf788ae09ae223c307ce082fdebf191e25c355bf0ecd910faf16c6b972d2437151acd4d1f9d4ec13d60e85683bafd4c113981b4e544b6ee2b2a8d7c6b01cf99f59e44b0ee23e2a7bc991068702c8e1cdf1b38fbcaa1ce271f39b3add64efd23669e0b321e2fe5d904e25877277eefd1de43023e888e83f8c82a2218dcfbe599a6d8a0 (by decide +kernel))))
          (@joinOK 92 92 93
            (singleOK 92 (testTri_ok 185 167 58 0x250be904f98792348bfbda886191b3ef6f620aa4e6f596598de72a2fca1dd1957fb341e8b60b65a6edc4ee99dbfa031b50ce08d3d190a641e41bccc23e68bd174ecc38aeced9a7ffae29c7826585881146404efb55135829fef1ab065d35336bba446a39877c047783117905fa878453d9dcbe9072c0a287ec75732ea7f41c9ddc868a95c5c2c7c61c118d747a3d35a19919c21692191e541ec9b598dcc95d852d4f85097874b486c2a12a (by decide +kernel)))
            (singleOK 93 (testTri_ok 187 1831 72 0xf2b8a72bbd450ade5c444b0f4900187b9f969b5d8f8aa6dab6b39eb66498f5ce10c0159d56e3b3fb1e63219844a0443e8211da8bf8e2978fed55acdd36c5a84fa0b450a894be6479679dfed706c6d95c9b3585a21cca1c67aebd6f313758b0f38c8b1e5ec38e97c75333f6e9384a7f7bf8369cdbed656645cc23446cc95aa1538042c85669688bd348412d2b176b7418bbc55e759e4032416647d8fa1213e3961b0ee69273cdc917966b4e43039617ecd003802ded23ba286f234032202b77f19901cf4e91e1feda0110f811f7a780c729ac67c0a3d6b6c2493a38ed147ea2d6f74dfc3261a032d053a28b2af905a05af166926e9fef95c41cdbe1433 (by decide +kernel)))))
        (@joinOK 94 95 97
          (@joinOK 94 94 95
            (singleOK 94 (testTri_ok 189 2969 75 0xd74522b1a3f4458287d7ee2cb3779934915266b3afa9574e3e944cca6c1efe455e241309923648f5692726154c127700cf0efb4e58582b995fa0ecbb98eb2337d98071fbf2dce10e3e7b9618f9f1551e2f93d268f133de489d2f950a6b4543115916c8512964de622a6217e3a81b8daf44a674bf14da18bc915b5fbfc8c81c733642afe0f84df1e29f78b0b3cd4b0ad727c7c512af0ce394121cdc81befbc2a9a152074396c3eb3701249c1e7709a323d9fdae03ff74b5dcdfd5c0acda5787549de96f1ecddc0458f9c3495f58fd054f1238768d083b4f0b277c425e22d54d9940883df554b9c4023c17b7d02545c3424cbf5ea09b9947816b5524c17b0a97fdb3d9f2f46b2a5874f05b0cbdedff78530 (by decide +kernel)))
            (singleOK 95 (testTri_ok 191 191 59 0xbe (by decide +kernel))))
          (@joinOK 96 96 97
            (singleOK 96 (testTri_ok 193 193 59 0x70 (by decide +kernel)))
            (singleOK 97 (testTri_ok 195 197 59 0x3ab058325700d36ae51ce6d37663514707c7f81d21317711520ba4a0b34f524372afa13ab0d92f981b8e79e1195ba988a5c06d2ceac2a98a2961ece226c48f427e9f2c147e19f62d8f328addae2ab5d00a7ce1b4631720ca98dd8beb915329f38609662e7aeddc6b5dfb2a2f039373a8028d07c57984891a752e23f2d4cef07c812c4d4062a05a13f7a739d0080d085aa129b78394a68745c897c7815cd357ef835a572d0ab62bf24e913dade81772c7d7bba60786a279354b07 (by decide +kernel)))))))
    (@joinOK 98 107 116
      (@joinOK 98 102 107
        (@joinOK 98 100 102
          (@joinOK 98 99 100
            (@joinOK 98 98 99
              (singleOK 98 (testTri_ok 197 197 59 0xe (by decide +kernel)))
              (singleOK 99 (testTri_ok 199 71 54 0x6ea819c713b7a1401f143758758d71bb0e00acf86a723da494ebd2c9dba240c1dd2dd3458b8f7ed1f70a9bdcd7c7af2a53840a0b94443b7fe14eaba2ffa335ceaea743d4febf60a2c347f5872aacd7731f6293dac9268ad63832073c05f5a11c4cd9ba5c08ae739811fabc7088429ca188459816b4caa25e6e8e2bd9d9843839c352bd2ea3694d13533b03254fafdce7618015193da2224799 (by decide +kernel))))
            (singleOK 100 (testTri_ok 201 43 51 0x2bbdc3373c94511c16825786fa9727243eddeb6c85f696749b1cb38d4cddf5db58192c90577271784276945b7dad80b144aa60397de43629a44bedcaf73ab662fbe9f5843a0c1ede1d7585907f51fd03a202556cf681fdd2e879d7278ee7aa299751f9e66a9152f9b939cf1bf25eae0e2d8a3cfbe6a315438a72d2bc7547305fd78b3272550ef8930 (by decide +kernel))))
          (@joinOK 101 101 102
            (singleOK 101 (testTri_ok 203 1259 70 0xeef160fc9b824361d7cc78e2d884bccc4fe9d943a0fc1ab5af29f5b0c3ca9be2c996cbc21cd5776e80dc0c95dd37c5f8c1c7d3327c7de4c3eff3645f05319390aeaf0cb6dc323da0a72651895b1d8cb45ba6c90c399817b8db1646993101ee74458a320f9a12e0e2479a74cf19e946cbddbc457cf1c01d4181647e9911ed980cc00d9feeb31ebb12498242e3db1d290419430987e56bb89d50688bf9a2ac848bef828950d0539d08ebc4e2838f9df8653e5ea1571d2cc53b84d551ad50318d23b5039424a08559a969dcf4087fccd274a87acc9ff9fa341df460a16b86d8caa225b6be6655e087f2397685a306fa71149ce31ff2796ee1d3984b1e672b4fa9a8ac1ab13ad9 (by decide +kernel)))
            (singleOK 102 (testTri_ok 205 293 62 0x9834047547ece82150bf6cf41fd2430c4c2f336492ce036be40f9a4e5aeb5b5d247a5bde3db0d8673a3aeed285673892f522365a9eedade0ee3f4363bf0c748b7803cd12f433ca0680e7d26849e58d5983d1f46a0edcd9563ed29502673b22689e8ba668f67abbc500f133476c043f5a3365d9e517b790a057c6fb81e7476a53f6c91f0525701b2ca77178c80648f94a6767a2c3cdc65b8e6d83e5d5ca0d7adf955e8a1f0d3a5073ba7e4625c859f2c68b4aeb9e29480d28f491b1b03f999c74be4da34d79214adc355656c9c8f3e2a8e1ac (by decide +kernel)))))
        (@joinOK 103 105 107
          (@joinOK 103 104 105
            (@joinOK 103 103 104
              (singleOK 103 (testTri_ok 207 5443 79 0x54aea845f2b541bfa47d4b79c29d0f4dee7f92cb550fb734fda3131eb8b882fe2e12eeb5765ec10cc74fa7f4a3cfec0330f1b5b997ca79cb82cc93387daf5439c7b386c0181a07b1846c59b850d0b96b0e81656a4bbc44a6dca1157260262cb1f1acfcb2a8025787f1169e3dbcb1ef43c612f2dd77f7e9663996ce4a329f2a72c6377ab1841add7ee1b3a1bcfa973c97105440667aaf87299216734cca5a5f6c4ab3c3b128508d176450350d9ea03046573ea4b8c659b6a9ddd9e1b003aa60d1fa1cb32a44499eb694b1957600392fda5d01638d2d9a492b285d37817c52e5837fb5422bf8686e63621752ad28ea7f782bb68f3d0db7d9c36e64de8593046c851bf62df23b9bdd1faf76578ccaf15bad8fb77a3e167fdfbd72cedad98d0ecac76296234f591d74bfd66e5f1be6feaad1c2cebb96379817cd5afe0523db9ca540d8 (by decide +kernel)))
              (singleOK 104 (testTri_ok 209 811 68 0x735d86eb4f6c272f261668786e689632b734ee6b2f4a8e640947dd009190c0bacd0b615d7b0aa09b5bc90af63beaa54aeb6156b81992f914e746c42fb22f5d4ac8136c4e7d1b08b0d3cdacc427ef20fcf59df35ded1daa43cea46ec9ed8b34c4381d6d56033dbb57bdc2be6184e39f1488f67eae9c520922640ea2b2817039bf44e3b2e1443e6478bdc767005190932e35de1c8245f16d6df23f9b57cd7c2c7bcdaa6966a0d181de1531d9f91eb30882334f6a334833cef81f6c294e065db6bc72537c95eb75696395ada91ac6591ef96ca6dd0e6c30e19aac451dc165fab0d3562537383edd64bf0e5c8c54fd2fcb49a343ec09076ecc7be4fb95ebd (by decide +kernel))))
            (singleOK 105 (testTri_ok 211 149 58 0x7a0a735735e6c490136da1ef74c242638ab2397c8fa248df49e37e73e09b7800034c15113c164f7d095c79214ded4d0f4b7a93e98b03fc0505c2a8fe9b09b3c04174e35e3ef341845d33e40bde5c3e376a764980e73cf79940bc7b925199052da7568810c12839eef654cb31b74a603652771a8ce93a15982d482066bad4511ce4afd41466ede297d55f19364bde37045f478c64dee96e64bf27548a7c19b305f31d75c7521815417a2a0602e8371bdba346edf9492c914cf032e4db3f471 (by decide +kernel))))
          (@joinOK 106 106 107
            (singleOK 106 (testTri_ok 213 509 65 0x8dd92852fdefc7650e5dfd37ead911a970695454dce5e50a3a7d0eaac9855aa4a796d88538f4c3a8a52db1924e0b59ed158d0ff8aadb463b25ae1336ac90076cdd41f4a5c0f5b2d4a970b9c63d3b7255c2edfc6454c806f5ea69d66dd08e8ca46d0597f8048f1cd1672c96a323eb8d3f281fa5fbaa46bed2c65246c083643597bf9c80a1a52f470272386f4bdaca6c70dd7c63003cb824f8c77a9a4e6404aa983f94a03541c0c7c355e929530bec6a9293f7dc44d314f54e01479d590d665d2804b627e5409b02b448faf821bb9b6f29be0626e0306a430fd2ee35c6e55cd392ef2c1e5cccc478c56d1751e60dcf60e (by decide +kernel)))
            (singleOK 107 (testTri_ok 215 659 67 0x83230afef8d7d53eb0de86c7722e746a2fd73b67bcf2026e7ae0c2eeecbe8bf9835760377ab200f8203fb586dab3c454d38af1fd7166a0b9d50f93a0a38f1a126c325b6055e30d7c4ac8b61bc009578acc069603f173e079528f007fd848e5f987e8d5c50a321a155c5db5e56526d0dc1decfdcc0216fb727fae13fb674edda43bbd4917156afeddb56115a2ff8dba74eac6eaa7b4fac583f89cf25886a1fd2cc9b2430813a06bf5f5ee0518299c610c6da7fb89ab582f46035d29559706a4676422bfa0ef5f334abb9ed3a63f0e33e5eba4c919a5978389d866922cb63582d3478db97d8bb335acd7e8a10157b78490ccfbb3ad9d720dc12d26dbb (by decide +kernel))))))
      (@joinOK 108 112 116
        (@joinOK 108 110 112
          (@joinOK 108 109 110
            (@joinOK 108 108 109
              (singleOK 108 (testTri_ok 217 2087 73 0xa96fb3d4af95ca42cf01d1ca3e86e1a6cd86a754386608d519869c9bfe060dfce33cc07736f198ae39f3951a3e1985d5465bc475fe4aa78873231a3bab70553aafc4a691318ebc046d0fa36e36fb149136398ab5f551304ef938353c0089b382f9ecd33254bfcfd65e9305623e90d25980f816dc68a546900844c2daa38787fd4392cb838f17d124a8c7f3f1d1f0f58ba43f655f8965905f886c33e2497011c835d175723f0c9d3cc143dcdc85c0e61e8a1ede9740e95c875e48e7708472cbc7ecb9ed6968229ed8c26acc8bbbd602f468faf52144288838749aa55dd9eec0d2e339e656295b180d96a364d66eb01e29905d75f7b7ad6469abb354ffd2e26253b5eba8cbf63d63cc07bb09f64314d19defc870755b3172628ed3fbf1d7d0e405478b9f645eaa0676f33ee7 (by decide +kernel)))
              (singleOK 109 (testTri_ok 219 2371 74 0xfe1bb6983723f86c077ebdde86deb67a8c54f3b7b75364a27c1fc96cdb547b834a0e4aad1cd4ed8c0bc352382919ada56c6d8b825fbd1305cfe855767bca3cf7058a02817a5683c623917261a26c47acab5cac5e6779ed199ac5379c77679b79a6ee48f7b20495b8614015e66b4ce5bee1d3d35e72dc5fda413bc9b9d296104312981b452302b726166ba4cfcc7a3fa1e7741d65bd8d785c2ba6eb882bab4b1cb1663e0a866242966beca06a1bad8f70715ad592a850a989c81a3d6cd5d4a33f270cbe8518a553319fbd14456dd0818f1bf80e4e824bcd67cbe72cebdc05de8efafb09257c2a80e4f6b6c1426a2724e4a981c0b377a9e6cd87bd45e6621e13d4170b95230efbf798542317caad629fde6dde4a9bffcc852017f61b4c8f99c7970407f66f81c8246f50bb568e29c45208c2a3f (by decide +kernel))))
            (singleOK 110 (testTri_ok 221 947 69 0x19d4c3db81e5fd616caa02dce545da9c8452f818bf779ea5495cf7f05d1f8ce02d3ee89cdbcd58b484b11d5559a9ab3ef253f7ca7ed77f86d5502e88072b10da712002aecf6e4aa6bcdc248ec8d67a9b00c37ac005bd3019558630945e0a359d215a35da66274c4dd5a9208521d07e036c6a4b34d7909ae83eb27b048ce0043671034e10bd37013e0c435ad434f4a524bedd46a0c167c3b7d90d0a443278093d6d43a44afb27921eb2bcb476ffd10ac0aacd803452e19b50096836c4d7a97416739f44f2629d8cf80804155ec7b8c05eeaa33f49aae6dc7741cee66dc265b7d6889de69376aeb0f242e50558c5d047bb3158ca199d35fae7f5b8c4c64e90f3ec23998522ebf8a61c2fc224945e8fa3413c6 (by decide +kernel))))
          (@joinOK 111 111 112
            (singleOK 111 (testTri_ok 223 127 57 0x1dc3eff9ecb0b0031a1c169006c3c0ff51febd4a6b171bc597df052b43226261d7289722c945161b274e0098a5a9ef4bf41df8252ba4bf5ef2e7ca3821fea53987b362dfaad13681da34de0e6dcfe91d4bbdc2a290be3cd1ea601178c054df88bb832826b7a2f84a5a0644b5c876d0df06bedba36be9ffef9be906f7f08d3862f542d0259942b7d33c6b2859b599b6c99d5340f45f3089fcbeeb777a2976543ef0ceda578ffe8d270b04fbc5d514a9da1a8de2d15e45e655afa12cd1cce4f23d3414f9 (by decide +kernel)))
            (singleOK 112 (testTri_ok 225 347 63 0x2f2276e104c07e25d031513c8673528cb2d6ee8f4a29511de4ce3c5e96efd5109a684602544eb0a467d1ebdfb30702f7b5be3e954aef1917fd1092c6bbae471949ee18f7decf496d60ffd9636abdc32d15286a18956d20da4815d8dcc42e5277ce51c893eb5b6847538341a9a37c940425bf4c43c33aa316f57324630e3a9b09214caad2b100222dc311bd3856e2ecb5c193418ab6def4f1b1734265ed430d39bd767943d1c913c08039b45836570a06998ed9a3fcffb7073c2b1c86078565d1044e68f0c0a2ea148cfaed890adf11c88a5e0e334d36c56cf4a7b08a5772207563171e9adc20fe9d9d5be0d352e (by decide +kernel)))))
        (@joinOK 113 114 116
          (@joinOK 113 113 114
            (singleOK 113 (testTri_ok 227 227 61 0xe2 (by decide +kernel)))
            (singleOK 114 (testTri_ok 229 229 61 0x6b (by decide +kernel))))
          (@joinOK 115 115 116
            (singleOK 115 (testTri_ok 231 3407 77 0x88371932feceb8f510e9545bd0e1e87f615053811f2c0f08e863a326a85a463720945dd2f48c09ff0ac83ab70d414636bc41235567d7e2d3256ceae72d6675680b2de95b68d2925d4cc816267c304b19a6361aeca5dc02687268967f1140d328a3a5f8c3bf3ed6c77da570d70a25d045165bf71f9e7dfe104b1a46c2644044f88595060a2ecd41887e9a430f035f3dc726cf60ec30a7d7c253ba3d17f4604c1304e61515ec654c6127c45fe472dd99346573d417c8ea2b4d45c7018f620bfb8db4a4a21cfac09b768cfe8ce0a75317fab5b8c042dc69acf80ed7b07e81798c688bf2637aa7b8a038264e5cd1f85e80003a0c9d0f44f1a44357e232258b720d7851ff436c34c1f297af9aec2fc43a47eac86ef64583a323a006469a436fdeff071d5b4df85b85f5758e7e982d284fece6fc803495aaa334cbac9f2d08b6129d16bf65e9910aab31797cd08fa4b1a50076846a6 (by decide +kernel)))
            (singleOK 116 (testTri_ok 233 233 61 0x59 (by decide +kernel))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem blk117to153 : SpanOK 117 153 :=
  (@joinOK 117 135 153
    (@joinOK 117 126 135
      (@joinOK 117 121 126
        (@joinOK 117 119 121
          (@joinOK 117 118 119
            (@joinOK 117 117 118
              (singleOK 117 (testTri_ok 235 1949 73 0x855f9b6df9abec1eb4430228bb8aade549cf93104e21ab98536b6d6c2ad3bb1cda5d0051383fc81675d728a72b9fade40c86e268dbee5085774b36106d1e392c6d141849cd10146d6ec3da35d63a919696db2da8c14d8708748c9c3ef07867d417bc570d1df33a9efc191bbfb2578437ab6db0dcf2690a863299e50395998edbfd3b4893e042a0c0209569ea7b1f1e8a4018c5c84bae4a83ab01b77d683be002bcaea1526f6c77438aff663c93762ce509f1a3d477c01cf6ef1554e36cc99925755f0af55077b9252b7d781e18226f2557eede3f900397ea1ab70f6086190c85134a868cda9022452a6bb44325df086bf63581b6434687f5b3b0b339faba08aa7a43b50b04a4e022be48ebecdd3bc64ecdf9e67343c30fc140b6494fd9b03a692fd2d2cd94aa5f3a22c0ed2168e5ee0cc67bdeeb0fdb414a99a5deb0e04d6c7411 (by decide +kernel)))
              (singleOK 118 (testTri_ok 237 349 64 0x5802b66a310edf815fbfebafa0c1cbd5e588e7ed1ab2973c47766ac911c3169ff5b2406514102dd68d5ad595c4812f88db9092c2db94ae8c2595e3ec7c9c67149532bc0cc2e6fb79a0782ecc8708445566fd6c52c5249b21b3095ecc648aade3d52998564496f082e73a3b606f834a4ef9cb45a8d2620a839601085f410d27340bafe9b33a1d950504c1b156c7fe6c9f541ab4347f6e1734c9b981c645205a76412b51ad66da9133510726b17df6e4f51c852705e2c00558ee707fedf7ea6b0ba685a648f1bebf07cec9510ec738d86b92a4819e2c353488a85b84b3582c276640dc42e6f915483d60012bf50f244cf8ce3a5af5b5b985d0d559 (by decide +kernel))))
            (singleOK 119 (testTri_ok 239 239 61 0x1 (by decide +kernel))))
          (@joinOK 120 120 121
            (singleOK 120 (testTri_ok 241 241 61 0xb1 (by decide +kernel)))
            (singleOK 121 (testTri_ok 243 263 62 0x6529ec79ac56a970606f97f2e61c81ffef8914aa03de60541314cdb9efc279bb423fcbd7d2c20596d82bd700f1c3c46445cce84cc33e38fc79088fbf29e983c6e718a06b494d5ff604b7057aefc5eea0d4f4de5c904e414c43a556ec8e6879a6e425485c73bf0cdf93229bf72233287be890bdfa4bc44bdfb61ac67de2af26b23d10fb5f99bec3a893f463cc8668a7b5b00b64e67b8550845d27c24d8118e1a46b2fc4c052681e143d5c20545e5994f98e835c0d4626f68b04eab2af3163f037e77b882399da4d5eb0add78d7d065e9812796ea6a02b08eb6a74d9af10089034952da0c97504ba142e275bf935f3f8521b3f797b (by decide +kernel)))))
        (@joinOK 122 124 126
          (@joinOK 122 123 124
            (@joinOK 122 122 123
              (singleOK 122 (testTri_ok 245 991 70 0x2d1ef5edde50f2cd297fff1ab6c2522c17378ec6f9a59950f8e1ead63bf28c7babd317a5f3ece727ca8274d29499bb961edffed818598aa27bb109c1e20fd8447d51908a04d12d9b8be3bb233e3915b4cd9d4a4ccf3a87461172e86a149a58d7acde0f5e0cf046395161f7d33f0fbc3f53208311a6b357a0d9877590182e621d8b478392ba786e8dfbab3d0be5a7f69e11c71d993fe09d0e68416d18c6e7f0192e7c51af4225bd3a61f8452381051e2f57fa5a62b80c813d7e4f68e6ef12294447e724e16efdb1fea47c5cb001ce8d60f739e0c34a4f988defb5da1131b7e60a4d53a69cf5cbfa78db4af4a2de7e621a02673e90fe1334ae4456c8ced27b401600d1acaadf8713a7e147ed081b94f8ef561ece1469a98bc4fda8f0a0fb928f7ae198d31cd8744a203d58eee9bb930a317e (by decide +kernel)))
              (singleOK 123 (testTri_ok 247 1973 74 0x1c7f8afd88f108273a1c0ea79c565c0f8a2fb91d710ddce441ccc5445d808fcab087e2ffa9c7aba2714b3c175208a3b5938e25e12aaeb83d4180e88e9656a967d7e26938c0fc8bfd24d2fb600aeb87f86a05afaf5ce5a46a57b0babb4f01aaf0be9cfdc648c3bab0cd28de0e12d121e64a06ccd4e01bf5a6b5444cc2da710f77be4944ec59a3c733144b7dd0a42118df4c6c09e50c74780cd3482b6bceb0b215c546bc6e3e3db23c94d9e5cdbdc2ac29a15dc6ee166461ce7e06e07faac2b1fc86aff462bf0d0946328db9d527e7d25e40ca6d58c3103a3d66efac0eed8380b682102393dcebd0eba10f6ba89d3e3160733079ec509141408bf392e8952a188bca06996809115adfcc11e1553d83da2e543abf1bdb393efa3710c2237649b98c41e3123a5c19c757d10fc91eecb41fe9eea27b2bf78924606c568af9371ba52753dabbeafd526a14fa01d81f1b5fc1ef4104 (by decide +kernel))))
            (singleOK 124 (testTri_ok 249 2251 75 0x9159e24a92681df1cd42f27159ea5ae3267fae04a91e89e0ed80ade44bdbb94003e9447f3018eb84fdd0a6f987f1935993b909e14af56e2bc5aafd9a1e81e50aab5761917324c071e3dc2efdbd6940c7ef66cd0351ce842aab7036db7cbb791db8f0a929c69db8e8f7915f2a6aef7c81a360f54edae29444d2f34369bfc50a6b471903944c8668df90b2ef729b460846b8286c4917835b55828e107ab06a45b0c2c08079c7e5689df70b3de5d5a5a72e9be4a03de7d2996172723e144938373640939e0503570061bf020c4d83ba56ff6f764566830e63c4624943e14f33ad0b2f73c7500e97633224623c25622ed341e64805994adaa5810245d9ae25ae93dc157d6aa613200636d71a5f832ccfaa3f51b7173e70f67f56bb61e701a4a5cf460dfb4d5a517abceafe1474b5bb1422c14cb6c8bed86c81e58d27e0767747bec58531077f5accc99d89a267e64f2d51a77c71c1927ddfe89b4c88 (by decide +kernel))))
          (@joinOK 125 125 126
            (singleOK 125 (testTri_ok 251 251 62 0x1 (by decide +kernel)))
            (singleOK 126 (testTri_ok 253 863 69 0x6ecaa54515e311f88347190dcfde600d3008fbe551059e98d7528a3ef2097b257be17d6fbb767a373076744133286c4aa199d5cc14d5ee0492e0ba598a1a20bb41a7664cb6c5cc89b288bb2a8d1853c45a8409c987c7066b8e536c1b62d11112d910f8c310f2d298a80e4e4de75baa62d756d59d128c7445f5d62263057b85b2c418d98dc7ad01f28539baa0f9f0eee4712354c9c66f4a5be2ca9f242c8dd16c5da63e1d34d4598b316a832f6cba4b787342f4eb4789fea561e9c50d1d64cb80091a99c2c673357dad472ed8ce7951f326c01a32975247d0c8c2d280c118c22066fdf190d2a8a0aa05480d82523cd64d301e78f19512974cccc7441c9c9dcf37de28e94a962fa93e842deb40ef6f0880a02e18f1d1d2f04820215e5acfa5016370dc8790ac2529111978757265e5950e992bb2d0c (by decide +kernel))))))
      (@joinOK 127 131 135
        (@joinOK 127 129 131
          (@joinOK 127 128 129
            (@joinOK 127 127 128
              (singleOK 127 (testTri_ok 255 1609 73 0x4c93882fafe047c263ed83c3f510432de65eb47ed75db8cf890cb8fcc6c8d6efbc4e09272c34767ab40ff165c2257e4144ed58d0b9a8dc71713add346cb6d0dfd44f56cac9dbe5270f5c9c516afbefac4f93e9f7067e0b6101379a1bb0ff0a6d4900399a4b4ef4dfddd69339f687fc196766488e85d8ec28889bedd793f4a56b8912be7cc1b990eb21e32e42fe2635a39c8fb33d3d836fe24611951eba7c09281b0dc08b4c798930b6105b1e7b7f5e4569a9bb82c830e2202c126c42b1d70203ad8678f0cf719bdedd4f73f7a39ee4cc09a63f58759726fc2a460def1b1f3d7312b2fd35e3053a38a2d871933b8ac07e1f6f6f8103fc194f7ed838b44185b6a146589ae9fa0b3e83905b2d20e7f9d325bfbf2f8bed48b300b08b0b86f7193142cf1114624df43fb81b7197b04f9fcc29b270737d5ac2d62caa8b31634c45c5a8fab30e80d899e6c1ddcf266296d745ebe9a1203 (by decide +kernel)))
              (singleOK 128 (testTri_ok 257 257 62 0xf1 (by decide +kernel))))
            (singleOK 129 (testTri_ok 259 2777 76 0x21fcd7221b8282b71da98e8c1a581efdd12bffcd12c2236eda19cd9609e6153ed0fe898a0d57748d5ae2b5508701e10ac9580b65376d74e8a608315485f8c948ca1b8b6bea3a80c7f6136bbb153c1c0145ac167aacecb1ff7a91c59700e496e3b4e90b0c2a5d5b6eba3e0a6ffa867ecb0f77776ceccf1252ee75433715ba1c4e54a9d7eca139550432534fbd3570a01d13c37d2953089e0d0b227fef4759587b184764d9c16f5b5eb20ebca84088f71abe615fb646e8cf39b59750e7c0c90a99f32e771549be0b844397784dd2beed5272421451693f78ebeee104082cc0536bb19130cb1bb2499da985cbf3e9dc8472328c224a8c011d628eb5577a593c9817a0f38b1cd9741578d08fe577ed2a4689d658f8b3125fbb1a2028b3a89d6edeba33215a10003942947e204e508686208d360e0ca739894e6377e066f8c5a8b6eab8280f51c9be0ab31e4b37c1228ec01d61791825786e46f4b190bca911e79a93768c3192ee2b6465c6e2bf18cd5bbed52fb14 (by decide +kernel))))
          (@joinOK 130 130 131
            (singleOK 130 (testTri_ok 261 521 66 0x53ea0797669d9e36f69a6663081f562eac4519a8327904c8f15298c34295c62950f0cf9f9c01ebf2b8256a110a19690863c436dc6acacdaeb5b2059c65f669f3ed4400fa5fc22c942056c91100f7343ec7b23ca69ee263f9782f4a6c791ee395f7bfc4de9417afb88a519fabb14825bd4880becc22b327ff65dba0d6a62ca75e30b0aa8b2799bb43048b56051055a11a90c34c440a6d2c3c7002949da38195277d92865f200c6a2cccacafc0b5c4f320fba1f1c2725c484ff4f7d07b14211c4e0e8805df68b862930f776d6d04c13f611cf591dd07c969ef24acb71747077f32eaa8e0fa6ab441951b013e7be14e3fc667d8dd736880a49c0d5d0e1a4107987ab3c4e88533c4111d3deed561b827cfcb50c64ac76ec9a2d8aa28235859474274948bea4db3240 (by decide +kernel)))
            (singleOK 131 (testTri_ok 263 263 62 0x106 (by decide +kernel)))))
        (@joinOK 132 133 135
          (@joinOK 132 132 133
            (singleOK 132 (testTri_ok 265 1997 74 0x2249bc9e5a4f60d4555739dbe5ecbd8eb505dd7b94c65726dde342f4699a9b7b37afbc841f60bbdd53c24948ada1cda23a9bcdd8faec7bce67b376c76c5bf9d6605d3eba3749c7a55dc81d2b2447978363693b4efaecb776c736ea2c5940a5f83baff4aeb40bdeb1f4892a392ef04b182560f34b099202d2ca57fad6024603d7c2176f3f8a6a4cd9ad30cc798745d3d65343b8f11138155ef9d7aa2401aed8b970670b628a3a75629057afdefa48dcd7df4c5507e07643cd5f300799dc71436fe2254e10373d386846d4be8c8c39ed15e105fe861279a0e70a3fec4ca483a876e2924996f8b3f37d7d5f164fc84e7eacf75ecabf93ca77af6902d0095453ae04f7f059633e23ce0dd51c713cadf6fd04609ec6c595df238efe4154c4d33de1958055b6c7c0a18e02e7d1bf69b995ec70bd0f2d94d377ce0b41caa6d5e457013c8111f56be2d63919721dc414f49aa57eb9b259f187ffedc80984624909cc7e26cfd07e51b8bb82205f5f3cb (by decide +kernel)))
            (singleOK 133 (testTri_ok 267 2423 75 0x296e4d55c2f5763c4635de5083c46e757187d620755be210b591b42d1ec2219f6970f1338e3f59cec4e6ceec8eb8dc6b3edbd04338887b1d81d20044273eaa40bd45c842b8080c9bf448c2306a277a78faaddabc5194f501a052efc29565b03dc5a55e82ddead797ac17faf2dad8fa01e955b12571927de527cb6861467a66554b3c46131528e1a77adedd785c1a093106e6cd17c9fc78182084d5cb97ec6bef43a9556f885dae05b870eaabfc8c1fe6afb9f6b190e2ed4c40b8299a2431117a19862453b4b8f112f7f0c91b1fcd58802b6fe342fbf25ef252f0e33bd87f81c769f4b06ed049c1017536fee27d14c083e3e3dcac9a77a1d492d276ba46b14ac2c0ed9956efa0476752f91a8d579c14bccdb2ae315af7d4812f6dfbb54f3abc3bf8b4a2d17bde1661090f70d14f04335f1dd7f43f760d7f4dad06fda645b5e8d5f6a550a04690399703c2c1b7c7cbe17f087255f63fdd5cbec1db3d2a3e5adcc3db90a0c6824e90e72ac8b1dada04487a320a741695f565b (by decide +kernel))))
          (@joinOK 134 134 135
            (singleOK 134 (testTri_ok 269 269 63 0x52 (by decide +kernel)))
            (singleOK 135 (testTri_ok 271 271 63 0x1 (by decide +kernel)))))))
    (@joinOK 136 144 153
      (@joinOK 136 140 144
        (@joinOK 136 138 140
          (@joinOK 136 137 138
            (@joinOK 136 136 137
              (singleOK 136 (testTri_ok 273 661 68 0x2ac165edb3396aad21f22719ae61d30f768530b25372b4aa013c4ad3b8295469ac74170086edaaa18bfe23d4f4e3626375d5df51adf4601519f9179e6368dbb6faded3f89d6e0aa38509e0b36c7c9bf77bffe94c064cbfbeeccb15a5112fecf85fa60e7683a9ca7a2573922c4c16c1b8a918ac90537d238935dfa323ca6c92d3f88af32d8d9ff1d4baa481624cefd7ec4e2282c79fed21b77db387cd8771bdd1dbe08916a3fd4401d6439ab0557ab5ee55948487b6ec48e98fceff49f85dda12ea8a9ee0a30d68070bb00e00c0dd9661ad725bb06ea0acac9ac2203654c317faf107560b6088d2454cd678f3a95097e293f8e0337adcdee606f8251869e5c7f4fc7b74dac8cef02ce175e49d3f8f431d68f8e637313fad4923f7e1cd94149dd803657a9283a29cc355fb0f5bb51691ef2de1ef9c8db6a637c68af42789816839 (by decide +kernel)))
              (singleOK 137 (testTri_ok 275 2411 75 0x7e9486c4a7c47653b5364037a19833461a9c7ac7e8226d2e0ff4b491e102c5c0e72ae0a72b857c7d7b80d86f8c7a1b302136f871748c5a585fbc332ae3d0e60dbd7501f68897da9f252a967de44ca3861f976a5098bbd037505815c6742cf683545198560c641354a7c56af5facefb9c4e00c0af74ddb94cdbd50927d703711ce087af3a128ed83b689b18dab3569b085c1add5aa0c98f1bfd4bd2d04aa2cf5eda9929c8a12b0c1ec586bb39cebf866e06f479f41c53fb8171da9566f361f5bf8e514b8d0f9e34eef21e913413d7b38fee5f1d585154d7ef4c5539b25af3657b7827a43f5d55ac43b52cd17abd90f768a61ad2821fe0e2b7d4794a02859f73a00ff54afb220fd4a88f766092f5fbc803cf6a1b779e142d0bf01abc454f64a0bbd2bfa4ede2cbdb7c2cd1ccc2cab733e1479941210d225d4d39451f555905f48e1883f0d601f7b0bf6b6fb16a324c9d37a5cef4335692ef0b4740e55aa6ad9cba269f0be6d4d0d238bc42993c5013b39c2822b100fa37e8f6a014f4ff2f9a23b7b8e6 (by decide +kernel))))
            (singleOK 138 (testTri_ok 277 277 63 0x3c (by decide +kernel))))
          (@joinOK 139 139 140
            (singleOK 139 (testTri_ok 279 3001 77 0x2953486f323c96f65509e7aa7aee99f4aa4d50a0cfc46cbf2d76848d8ef4a118e10107bc5c13b8ee036ec0a9f87f678fe2f9836199ef359e3bd67182ee9f37d3295af7bf9af7e74a4f42a57bddebd3261734285d535fc42906db264eb5e77d6df66c71a42f31105209cc9cf33c542742ab7cb7063e005ff518a0072cc28b3cf6d1cefe06289a164b76311f884af1b47aa650a2381cb13572390f27b81ce8c7e1df682c56e57f56d5699ad0cab5ad201b744348606821ab49a09efda88b01b740a252d970a920d8591caeb1eed0ab6798c165584e637cd9af77ae780f55b0d10345050f1b6d9103b97189352acd6c163fcae198730de6a3c0bb5ec136155cdf96e65eb41a8e1a09e1da15c7474e75752daefae396a158c5ff3f758f7d2f337899d0a1e3e5310b89ade91d7eb6e4d9b4cecbc875f373a032391f7f5789a030c3c61ac8a98ac988bd773ae8ec61904026c4d4c2a03c71cf9c937a37379adb1526234f5cc35446a8f2d02e349d24205fb72a65f35105c5ddb159ef88ef646474c4f7021bd951ae787aa0fcff91f929b3c547e1fcaf (by decide +kernel)))
            (singleOK 140 (testTri_ok 281 281 63 0xe4 (by decide +kernel)))))
        (@joinOK 141 142 144
          (@joinOK 141 141 142
            (singleOK 141 (testTri_ok 283 197 61 0x153556c4c009426a61ee5acc6400ba76a7535d50034b5f8c796c7abc56a52c4abce6801b49c827685c843a2c12488207b65ff325be03a05752106a3c23c55cbe74de6eff1a4e4bb1fe13caf01c592333d443f503b81ad3be2999e6f43631738f54fae446d8aaa4fa45327521f32e07b8ab54bedf009f0fd47a514bbf7a85077ddd079f89f4f4ed083ca549ba9390e02d0b25aebbe00af7bb14e19b7f0a43634d87feecf46623b7e99945b40e72a62d3a5b8b7b092e35311f3f3cf4fd7b6768b5448cad0b30cea7cd8bd851be78bc679a28cf0de29148a316f99d59d0fca810da9b1f0e51664757d7c241c355cc3b40bc84c061f708105c69bb63b852997f46853479525f7568663e53556ba38811 (by decide +kernel)))
            (singleOK 142 (testTri_ok 285 2621 76 0x25964dd557410ef9918c66eef66b40b9e9d6149604920e05c252db98b58ef373503dc6700253c2149a01c2d9270d863e6f369facfe0e5e49ddf1b6c827701487556f167b52a41f49adc495d7a9256817bcb4b85a4a038081851848550b4a5e4c6d62bef78c5ce685a740af9e9514f6086028da2442368e96a19a9e1720994c1fc3eb46ab7cb2bca13989d00a19cde998addc5c732ae5ceef37c7bf079140ad92cfa77cb2afd6c819ef91f0dae175454665d3710dfe61d156a908a95c28e7a0f7bf0bfe43293002afcbb7cdd48dce29e040ae1ca740a7b4059073b11ac81ba7b4577002455ae69fb40e8fd9e14797ca6f30c02a1d435eff77cc7879553645a403ac31d575d57da5951542df3b56bcb8e2681ed852c5b23e2389105d4f0f48db392de24c88e834d538e3168c7a85b2cf233c948d0b26072e1720843ed5d26942768a20c4eb390a678e0aa5c2ef9c692e64a3c42056061ebe3dc39f5712da2262bf82dd5ed23656bda07984f58e52e72b3c769aab9029ecdbf1cf5cb3b7ef8a8d72561459f7283a91c20cc14619307fe6d0547675098 (by decide +kernel))))
          (@joinOK 143 143 144
            (singleOK 143 (testTri_ok 287 3253 77 0xfd0f363448bf66b6d94143bf1ccb5915e611e10a93b9b793671286669f78c578970d38677e4bc3512291da437ce8957c2935883554aa840a0f3fe8cd20a051b14d0178f231e8ae63d2e993b7f78376b6f18a4512d7132b2de6ed983f27f8abe13218c0ae0fd35d1507e300135ef8cb1747c5980533e7d938e4f55aa9667a3bbfeccd63c56fecd5bd87c4386d79e6e30f5ce38f866fd3c81c83ff2fc3e1be16b2095ae3548884003186135d9b650695b807023b73689aca18f8feb404753417c7e747fd494bd6b6e1fc7482541059485adcf14f4fdd98f88e81bd85bfde35b236af5774da5264d175a60c725fc699197bb0f130065584cacf16c8050bd9062e7619c311f76abb34616729fb48a29ce7e8ea8a70010edd794f439c13b98e5c472d576af2e55415e87f606c64f1083c152bdd17c5e8ff1852ce526db787b2196b998770bd7d64ab3b371f73ba446df6807232018128144d6f599c0b49d19ad9f197e49cec94d6901ff0372649f956e3db7b351e180ee992a4702113b388241b5692cafdc44db83228c3bc6f8927a2a00d759b0ae89d6c1e25d74b7dda3997bae30b0021 (by decide +kernel)))
            (singleOK 144 (testTri_ok 289 1289 72 0x34fecf3abb1544a7a8efa0ac7b7afa175d4a618c617fcc278fca669179aff93e3224f4a63c8c16f17b6a1655a4b6083db56991e5d7a8aa9caa2706c359d844fde9edf5d4c9b10b17346fbdf5dd973636dc4cf287d917d80ea416f1c65945113f20176cf79e057a0654be1df420af2365499f5da52c407330443bbda7b2cc5df6edae2552c2eb47a9aa381cdfcf2d539bf5c4e88aabb7604231144cb9719bb97b28351de8531bb4a1ffeeed0d477edf2fb17d0c5577445256592383f56636e485d8ab80e80c1332791b35a486fcde24fea088146aa700e504b083eb95f56bee6bccc842cdb4f5d1e3970efd1074452ad40b5288fba2ff206a25ca8471b0897bee1bb1ba1129632a815ff0ab7c41302363e4d02b5878a6e1dee6751b94c7958bafbde0e018207d3028f1d4798c0c12f9dcb03a951915c3f20a5fab339200232a255f528832ff50d1ad62942d53d3eafc77d850ac6ba8bd1211994c313ac9d3cdfda793b77acfa80eb64579ce336dd8cbef4c2a88c9fd0 (by decide +kernel))))))
      (@joinOK 145 149 153
        (@joinOK 145 147 149
          (@joinOK 145 146 147
            (@joinOK 145 145 146
              (singleOK 145 (testTri_ok 291 193 61 0x1d61da6e513e243bddb806463383a8a290bd439ae8f5e6e12f1ea3dd890b4e3c3c7211791bc618ec6bcfa196cbc6eaa949c4eb27866c7069f0fa8928d5335849c9bf1b04b7de5ef39fe12ed408c1b84654b38288db6a6ddf3e105064618ccb2ff15a9a27bb83bcb997cefda663abbf32b1ae0e2395ec8e1c418a30496a71541977f4f723111dee937a16ccdd206730be33394542e5e639fb90989303cfb5adbb3928d5d7b59b58bbe9ab586cd7d8d36379268796b66578bdd1b02551dcf4285a0166f30147fda47ca3ec0992e78d2b02cd780909d6fb00ff4902dc17d58d8c762dae1e9388be8bcc35bb6f112fab459f5ecb241030c7c8146a6ae425f95ed27e0a4586b227ef9690339b1976de7581ebafe7f55ea (by decide +kernel)))
              (singleOK 146 (testTri_ok 293 293 63 0x9b (by decide +kernel))))
            (singleOK 147 (testTri_ok 295 797 69 0x79a3d678b67e4d4b57ca68cc78ebf5ad034d7e8a1360670c90bee6692dca67892760612593b1d5586828dd4ca86baba96127258cf63717e7d81ba1a47cfc75feeb14623ed18c260315a3f22ec3a344e4d0662ff5f0018c6a94e76737621baa9db40237357c5c901f967d62015bddea520855483de541c7da674b0aecb6cc9ffb58c42df34026ddc7b0895d1187bdaed79543ccbf7096e49f40ffc36bf1b2b779dc53b6c36d66c303ca54199b36d168c2d175ebee40159eea317198d62cbc107d28ab7b79a870f954f5d980b03b01701f65a43e75756beab5d196fe4654662a0e9ef325e7091e4547f7a05e719bad61a193f666134bad073c31c2efa02eff0e6af4fa9524d597b04c3481757fa62bcf0c12c9bc020157fbc09b22975fd838425cb599766cc8ff66770c1d72aba7376f6e7b2477e95fbe8c362a661c65482af774ada28372b4b901f7c57ea8f43895103f288854bf85100da3ccb655ef5bc2b9e3d41fbdd (by decide +kernel))))
          (@joinOK 148 148 149
            (singleOK 148 (testTri_ok 297 2441 76 0x8421b2c70951ebc55cc1199791926e95ae9d107d0f794fce68082a5206903593e1791d3565ea6a1623e10d92d3115b18ce9053d6bc0cee8861d3d912091a0f6096b342f0dd77b8471f39f4d2c6d03017ba52220013506668d3f1070d385d34189f671fa24435fc450af605c9d0df0b2ac74966b121da81acc47e05bd8fa2d25868e6b54274c30a828e7b40aa0377d943cec52488e1337cedda6d5324121acb72de57e25fecd0fc494cb3028ba054b82ea0123388e7649f9f6ca037a4cd3912f893057c425464db4fd93a44f66d13a48fb170956835bf0d71a3d34ccb41a2505eebc3ed05ce9478213d06072ed1bc9fd348aab48a900b0e2695963c831d137dcb5d9b86d0fe8df6f85d187fda2260b1731aacf58469478d275e1630060fa0c501be5cf77abb386385a016d171cfaa7ff2f29750c3d04498f3a87cd3a6f23b8ac5c848fb2f4b2f1b94cbdc782895e05e4b27d991aa4f6cc7145d6d9dda97d8760d367ff308015622488b866bea2134a26d3baa72de2757195f0c1eed9f8d7c2bd3da4e99aa9d249ff2bf8e75af1242d851ed5068bb946214d54e8809f56a73c8d2713 (by decide +kernel)))
            (singleOK 149 (testTri_ok 299 1553 73 0xdca8f47ca1634550e6643412f3196406d59f8a6903c91367aeec3c7a5425ee798180bac65283e501a990eb4e5fb06cc72f04105fa94acca96b907694ec609a3446f4aa0f5f66660fe07b977b5d39a30cd051a239151c664c58889163f52df170631a123d88ccb23a353266354a331335a84c0d22b99a05bf5041584c609b9cfb17c6986aa5aae500c954cd9f2abf38ebd53d8a0a74c67efe82f65be6ba71332dd5ac4a77f23133cc99ea1b6bec337f20beaa4501833e1c5ac09a4bec4bab5064b5a7256ccf1f2321018cf11534d802ac110dbaf59cce7464754f4d6da1a01c0dd8b63ce12709f34d7d266049db8ba95f3d2f67d6cceb16d66b2a5da5eff60a6689366bc555de04056ac5a3a6e329df9dbe6fb7b986da82c2ddf11d0c1e229228f25edd9f6115766c8a8ea05ebf9372ebb04f270352d0eb758a46929d6d1e423f2c93f241ad90e586f9f28b0458c59448491e2012bc1dccbf46bb7f0b77eaf92ca466d6bc996ddab994a7072eb4d71cb7a61c157b430cb9618623c025c8da6ae672918c531419de8667d9060b (by decide +kernel)))))
        (@joinOK 150 151 153
          (@joinOK 150 150 151
            (singleOK 150 (testTri_ok 301 4973 80 0xd21558b345f2bc7cf9f1188440511739f85398ab2581da48c0312524c698bba9741d1704272701c912d654a5c377142fad984543f503544ca3f215695dc09f7344d58251bc5714a5a8b5618e816fd346e42a967d69b8853e90bea12cda0b2997ffae3203a88497cb76053a4f054e036e762207f6c2268109abee5b38a1b86f222d3681463e76856571146755338c90e3372361f691e4ff23e4544d44a00c2d88c02d6187b2217c5642fa92aaf6c413f740008acacc02a87bb00956e3fdfcd228a4f68386b0652d2ae5c2526a98d1b5bbc12eea778c7c49c79c166042a35b96279353517ab22231c8710893da8389f2555520f51ce782cf2266a8045c14bd2a69aab9e6af7092ced3740fcbb1ee50cbe07e12c6794e993a334f2d98683a67c51996131e9f15e2a793e46d19dd9d5a8797b17b833ff00c97cb2d11e56522ecc378d426eaaeec9c8eea15a3f7dd482a02e94d2e62d2f0522878a8940940f76befcd24fd1b949fca4e57dd73ae6d4da22c85e831b5eda2a01f61ea0d4f4d37ab81a063e4601b96faf44c0c0b4b3b25c54a2c095c4b172ea38a04318cfd97a358e81ca2fc6c04d04f0f67a751dbab4b24e69687a21b13cdfb65cdc2cac12bddb65dfbd98ce9f05e5105ad4ef5ec632a04 (by decide +kernel)))
            (singleOK 151 (testTri_ok 303 2 35 0x142c2c8a73ef37a0e63c02a86a1f5855668a094f15abaadaa794427b1d9a3295e9bff65a0c50 (by decide +kernel))))
          (@joinOK 152 152 153
            (singleOK 152 (testTri_ok 305 1129 71 0x130a908f185264caf5a2a14cb651daaa058a5b181731fb126980be163d5dc9b6d0a6596a98578e9f3c924ab8f6639e0ae1ec7aa52ddcc6de51110abb012e3011c60ec744627f576d78ebb90a45657d90817887762a780779d73ae1e0fe58d6cbfbc6b4bdd9871c28c4be7215720688c0fc2ac1a0215a3d899e0f51426311caae3c85e2309bce7fbf6d4217380582da5a3d418fcd99eb25fd8811cb141115172c4d51995b5c74facaf0c3a7155ed1a936862c93c4b1a360f974217a3ade86ca95437be3887d65c09497cbd074d780f29f1c01325a164258f782ec12317832a9074d6bdc6ad3a70788b2ba996ccc3e2177972725d11d5b6011144bdf54ac64631c3b7a6854a5fcd0bdd4dcf5217ded565a35ac0934235fa6a5141a16f8d9658bb8779095930274bf83c491f261561316e18f9ea820595066db62970cd953765096a687d01030cd43dae3d33cd3ce77ca742d906c4306ad0a8241c62b3e2f5ee9ea068a0600c133031c9c3d0e01ec59a2c1fc7e238a9cd625e562c017c448a8a1ccbf162b (by decide +kernel)))
            (singleOK 153 (testTri_ok 307 307 64 0x1 (by decide +kernel))))))))

private theorem range3to153 : SpanOK 3 153 :=
  (@joinOK 3 78 153 (@joinOK 3 40 78 blk3to40 blk41to78) (@joinOK 79 116 153 blk79to116 blk117to153))

end SunTriOdd

theorem OMA.solution : OMA.R_mo_383495_R2_H2_R1_H2_R1.H1 := by
  intro n hl hh he
  obtain ⟨j,hj⟩ := he
  rw [show n = 2*j+1 by omega]
  exact SunTriOdd.range3to153 j (by omega) (by omega)
