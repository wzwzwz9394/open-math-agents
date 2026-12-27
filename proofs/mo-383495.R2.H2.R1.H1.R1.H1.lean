import OMAReductions.R_mo_383495_R2_H2_R1_H1_R1

-- Credit: @mjkang-estrella
/-!
# Even degrees from 6 through 306 in Zhi-Wei Sun's trinomial question

The prime witnesses come from Zhi-Wei Sun, https://oeis.org/A223934/b223934.txt,
for his question https://mathoverflow.net/questions/383495 . We only need
a prime in the specified range. Minimality is neither used nor asserted.
Thanks to @jarrettbranch for the statement, @bigdegenenergy for R2,
kr for the parity reduction (commit 7c490ffda76) and the author of
https://lefttosolve.com/p/mo-383495.R2.H2.R1.H1.R1.H1 for splitting the finite range.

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
namespace SunTriEven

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

end SunTriEven

open Polynomial
namespace SunTriEven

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

end SunTriEven


open Polynomial
namespace SunTriEven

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

end SunTriEven


open Polynomial
namespace SunTriEven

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

end SunTriEven

open Polynomial
namespace SunTriEven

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

end SunTriEven

open Polynomial
namespace SunTriEven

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

end SunTriEven

namespace SunTriEven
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


private def SpanOK (l h : ℕ) : Prop := ∀ j : ℕ, l ≤ j → j ≤ h → PrimeWitness (2*j+0)

private theorem singleOK (l : ℕ) (h : PrimeWitness (2*l+0)) : SpanOK l l := by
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
              (singleOK 3 (testTri_ok 6 2 18 0x3d (by decide +kernel)))
              (singleOK 4 (testTri_ok 8 7 26 0x3bb924 (by decide +kernel))))
            (singleOK 5 (testTri_ok 10 17 32 0xa714668dc (by decide +kernel))))
          (@joinOK 6 6 7
            (singleOK 6 (testTri_ok 12 5 26 0x6571ea9 (by decide +kernel)))
            (singleOK 7 (testTri_ok 14 3 24 0x44aabc (by decide +kernel)))))
        (@joinOK 8 10 12
          (@joinOK 8 9 10
            (@joinOK 8 8 9
              (singleOK 8 (testTri_ok 16 109 45 0x127448ab7f67a8ba1c52275f66ef (by decide +kernel)))
              (singleOK 9 (testTri_ok 18 101 45 0x51d44c81b79f1ac92d288147cf21f8 (by decide +kernel))))
            (singleOK 10 (testTri_ok 20 229 50 0xc02caabf07928e07a9dec93e175817649c0316 (by decide +kernel))))
          (@joinOK 11 11 12
            (singleOK 11 (testTri_ok 22 2 23 0xc6c3 (by decide +kernel)))
            (singleOK 12 (testTri_ok 24 23 38 0x14a8913050a79705e27ade35b807 (by decide +kernel))))))
      (@joinOK 13 17 21
        (@joinOK 13 15 17
          (@joinOK 13 14 15
            (@joinOK 13 13 14
              (singleOK 13 (testTri_ok 26 107 47 0x1cf46646cecd9c473cfec7e05e5693a4309ae68b940a (by decide +kernel)))
              (singleOK 14 (testTri_ok 28 2 25 0xf6a4a2b (by decide +kernel))))
            (singleOK 15 (testTri_ok 30 2 25 0x3cce70dc (by decide +kernel))))
          (@joinOK 16 16 17
            (singleOK 16 (testTri_ok 32 37 42 0x6626fe9d8fb739be5bbd58a3a286ecf801ecdeaea0 (by decide +kernel)))
            (singleOK 17 (testTri_ok 34 107 48 0x18e9c8c859f475d78126bec0641fe109d53372274c3b8f23c8e6b42aba (by decide +kernel)))))
        (@joinOK 18 19 21
          (@joinOK 18 18 19
            (singleOK 18 (testTri_ok 36 37 42 0x9f5c8f5be175236fda980db99d5749edf0f13c025ef4d1c (by decide +kernel)))
            (singleOK 19 (testTri_ok 38 59 45 0x6efdd86442bc5f23cae13c15ddc066ca2f48e4ae388e53b8e9c02eec (by decide +kernel))))
          (@joinOK 20 20 21
            (singleOK 20 (testTri_ok 40 3 28 0x2833d98acdf4f116 (by decide +kernel)))
            (singleOK 21 (testTri_ok 42 7 33 0x24f9ebbd5c4f8f75e60f66b5e5e06a (by decide +kernel)))))))
    (@joinOK 22 31 40
      (@joinOK 22 26 31
        (@joinOK 22 24 26
          (@joinOK 22 23 24
            (@joinOK 22 22 23
              (singleOK 22 (testTri_ok 44 43 44 0x6081df4b33968a65ea1303218af846038a134b93413b6decd11c0d6876e4 (by decide +kernel)))
              (singleOK 23 (testTri_ok 46 2 27 0x25f27a745654 (by decide +kernel))))
            (singleOK 24 (testTri_ok 48 269 55 0x65cb7d514957ec56e10cacd8b56bf39bc151afc4c6beb1af75ce177548ca2e197363b7662215493ada73faee4ca760fd2 (by decide +kernel))))
          (@joinOK 25 25 26
            (singleOK 25 (testTri_ok 50 43 45 0x1e0b414f8e9db622fd1217e6a8ca8141bf75b4cf26ad0197357823c62ddd15e866e4 (by decide +kernel)))
            (singleOK 26 (testTri_ok 52 53 46 0x161aafa74563ad20d36c954acd4d7b4fadcce7610fbf5f3325703c19de23795f1daa02ba2b8 (by decide +kernel)))))
        (@joinOK 27 29 31
          (@joinOK 27 28 29
            (@joinOK 27 27 28
              (singleOK 27 (testTri_ok 54 3 30 0x197812092c58be8f14ce16 (by decide +kernel)))
              (singleOK 28 (testTri_ok 56 13 38 0x772acd3f8d8a86e9cd2850a83d1112813229e0e9fe7cd5127fe3 (by decide +kernel))))
            (singleOK 29 (testTri_ok 58 151 53 0xc736b44d0047c1ee41737b2d258c7a06962354cabec66838964fd33688ef513299ad8eb06a3404ced7765cfe97f2a959ab30796bf (by decide +kernel))))
          (@joinOK 30 30 31
            (singleOK 30 (testTri_ok 60 2 28 0xa2267789560388d (by decide +kernel)))
            (singleOK 31 (testTri_ok 62 13 39 0x90d16c8f93c56d182d6c5a840870c9a5afd94533b99b6a9cd51249a11 (by decide +kernel))))))
      (@joinOK 32 36 40
        (@joinOK 32 34 36
          (@joinOK 32 33 34
            (@joinOK 32 32 33
              (singleOK 32 (testTri_ok 64 5 33 0x123a204ea2702f131ff53111aeb67cc0f3cb07 (by decide +kernel)))
              (singleOK 33 (testTri_ok 66 331 58 0xe45d2de5c46a12504378c65188d3c944fe7a0631bff80f7ec3fc8e30e9232bc5c158f2b5661ac4899f6396994078c769bc6672aefe5c4ce41177d31286c25d3afc40c0537 (by decide +kernel))))
            (singleOK 34 (testTri_ok 68 67 49 0x13e01bbdce5f04e6a279615866218c28f98e0b34fecf3147ed4dee828eeb8f44b16db914c12f5b0e97121dcce34c63f6aa9a6803 (by decide +kernel))))
          (@joinOK 35 35 36
            (singleOK 35 (testTri_ok 70 151 53 0xf9324d80eca778838615919cf759cb64d9180bfe55ba389d093ea7a6a8baaddc79fcf5e911795734ee8298f8867c30afa9e947599dda43e8930657ed78af9a (by decide +kernel)))
            (singleOK 36 (testTri_ok 72 1151 65 0xa48fd5c028ba3ee48169c096227d59ec22484d0fa46c62b7c526769cce7d0e433abef14f2f50d698e8cb62eb5b65ebfe5eaf0bf0893844eb097e1d1511e89dde015865d5f7ca6e01a93399ce1366e170b136e9e3baf2ffe10d9b124 (by decide +kernel)))))
        (@joinOK 37 38 40
          (@joinOK 37 37 38
            (singleOK 37 (testTri_ok 74 397 59 0x7073db92f0b3d037a75a286a570aa5c0834d405fe09a77bcf0fddf91b18b6086dd6f196e173a30d1ac50bfff408a59d4c8b3a03463e282a279be0762bf9b6030a9a910be2248bfd8452e45fc637608f8 (by decide +kernel)))
            (singleOK 38 (testTri_ok 76 617 62 0x131b851592e93a64522387c896f7c25b2f99e13c1aaff4b2b2f645e3656c3e620e472ddd3aa613eca43aba65ff42b42f8580525a4c994e35c88933579ad3c55f66e595a5987e13d507edcbbdc1e06e09ce78797d12ff67b1c (by decide +kernel))))
          (@joinOK 39 39 40
            (singleOK 39 (testTri_ok 78 541 61 0xe46151950d4dd1130c23a43e0141dc2d4bf615db6d25d66114cf7f07d4f6208e838292a0bded8d064d7971be172f015f3216be77e84e6c90aaae46762e3640b01ce3d05ea84052dadf2b0aa4b359c998603e8c9374ae23a10 (by decide +kernel)))
            (singleOK 40 (testTri_ok 80 263 57 0x47349692582e0911f122f67a6bc50652426062032e0daecc1d158ab561a4dd01ae81f0a3d02cc1e9d458a5540a7b27e8a4007347c104fade80ab256f10d95b71b2c3051d60f2ac8ff505f3f270c66e21f (by decide +kernel))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem blk41to78 : SpanOK 41 78 :=
  (@joinOK 41 59 78
    (@joinOK 41 50 59
      (@joinOK 41 45 50
        (@joinOK 41 43 45
          (@joinOK 41 42 43
            (@joinOK 41 41 42
              (singleOK 41 (testTri_ok 82 2389 70 0xefcbac103da248ef3bed51cd69efd4ccb4c8d196d410e0631679cdc3090c2d233d586d15bed4d5d2e5a6a4123c325249f4422fccf8b0342f1dfe266724625533fac20e8712954a4db3c5416a4511b5448464e3a2d7fb9841f7ff3eaeeedcaa6bff4ba7cfce4d1e91c0eb20543e64f61b55dd34 (by decide +kernel)))
              (singleOK 42 (testTri_ok 84 43 47 0x126b010dc543882e217eb3621057ba6ddbdc14c48cde1c975f1627578cd1f5f8cbf513a69a1f499ff870858850d28b5d06b4d58518c26cc7a9 (by decide +kernel))))
            (singleOK 43 (testTri_ok 86 139 54 0xe13b0cbb247ddd68de827a6e962bd26d1f7674b273bdb2d4025e14b0b4034c6773e794e352509a4fab5697b9ac0649da823a42271604673a781143a3caa429745493c40556bb52cbfdf0ef684 (by decide +kernel))))
          (@joinOK 44 44 45
            (singleOK 44 (testTri_ok 88 37 46 0x44a8dad7e4bdc49068c8900d06548b9523afc5161388b6bdead81ffc6545db68ab69080f7f461bd36a3ed4d6c05e049b7d80aa82ca51c20856e (by decide +kernel)))
            (singleOK 45 (testTri_ok 90 151 55 0x2e0463a3ccb08d0e275d5be0c687a19b0ef1a3ca8debbc8901f13b8e3e8e85e0220e55e7fe5cba31b0c2ec54d27e77d8cb719907003643c6275e144f71e4617dd58c957e84d47da38f173c722c1c1b0b4a7 (by decide +kernel)))))
        (@joinOK 46 48 50
          (@joinOK 46 47 48
            (@joinOK 46 46 47
              (singleOK 46 (testTri_ok 92 239 57 0x398d12d88c14ad918cfff86490e790358da2726877b93732acc9cbfc668eefde6a3fe47020245e4efbd69b4883cb64dd6ab7d36ff69efc6525b7509c9e92a5c60b4b52390412f41ff4073996081bd60c142354911b8554b8a408bd (by decide +kernel)))
              (singleOK 47 (testTri_ok 94 89 52 0x6a3a85389037ff8e90fee834846802784b806e9cfccedf690204aeab6887589f526ff8c8703c48c8d7b1cfbafff52f73ef2a2ae9324fee4a615330730b47bbcd546bc05d10c395070d3ddd21 (by decide +kernel))))
            (singleOK 48 (testTri_ok 96 79 51 0x776889068516bce9db56a6ac9b65b082dc6b5ece1f16cc0dd96de93492851dfd72dc0776a98ee079f1213a13416fe66bb30d22015c6520e78ca41907adcd2cececd013a04156880c2b4caf5 (by decide +kernel))))
          (@joinOK 49 49 50
            (singleOK 49 (testTri_ok 98 631 63 0x97710be5933f44db411a0627b3fa5c9bbb45963ef1a254386e6566d8c5dc70b8928eb05a07fb48e9fdfeaec31400728a39ef94683cbaeee2034f7bf5b53aeb5cb52b2c20d0d50122630426934365f1dbe92afef6b1eb9ab98d77b676bab68665cde9926794e74aea7ca2823d44824195445b (by decide +kernel)))
            (singleOK 50 (testTri_ok 100 431 61 0x488a2b9ccfa781d809c324cf5f077ad43605abaa9a52ffee63c020bbe6b23b737a0923ad8b47cab379973fe4ae48618ec8e74ee03abaa9a6c2033fcba91cb332c605652cbf77ef309873e5628b9ee112c70c01cccce47b566395d62c5b99d1d50f16cef36ee095b6fc5dcd22042 (by decide +kernel))))))
      (@joinOK 51 55 59
        (@joinOK 51 53 55
          (@joinOK 51 52 53
            (@joinOK 51 51 52
              (singleOK 51 (testTri_ok 102 433 61 0x7a3a6e4c212b48a06c91f21b7f0323254c6b45404ed232ea341ce08862d5bf51611df855fc258399000d54c8330c874ae924c66ae9708ad30ef0efedc0edd3385f159174a4ce3611fc45ccadba5ceae01b2492cc2e05214a59e4d4dcb268842fae3d2ea906f3aef3531a23fcac79c10 (by decide +kernel)))
              (singleOK 52 (testTri_ok 104 43 48 0x5a401bf8c370b48c3799470790c7292a38bc4a0cd4d99edc2e7e2deacf73d0ba0cc91c723486c87820f0c645a5bd95e0dceae2f6ee91bfcddf6cfff0610f3acb9cfac55b66997 (by decide +kernel))))
            (singleOK 53 (testTri_ok 106 281 59 0xea34209fd196e20821e2b77623c55fe417c92828533b8a2d8a819b877fc0f2c4d0409878d6aa4ae787299691c7e72a2780132338448a62602daf03a59ff0c89fb227a2dbbbb42772f216c9f5cab00ebd153931b54ae29cad57a030d37d7fb0122bbecd2bbc9a7157e1feec5 (by decide +kernel))))
          (@joinOK 54 54 55
            (singleOK 54 (testTri_ok 108 673 64 0x16bd929f5988b530f7d61f951495be3cb71dee7178fafac11d0baa5823a29d92d47bb8107059489b3f132426e80d3428b640211b5f8dfb8bc239be18c95f3fa3e73c919d46f28caea160c25071d1e106ce25f9f8d241016f348c3009c789a68667d84e3ba525efc3bba6f8c3dd053aa85f587d38d687aa805b67c0cfc6c202 (by decide +kernel)))
            (singleOK 55 (testTri_ok 110 29 46 0x16c0a98020f5f01b884140313974155caf8966efe2bdd1ea66b06b1a5323e101f46566c937630dcc9458f8c9923aae0740971a058532fe2eda5d6f1fb6bfaa256cdf24 (by decide +kernel)))))
        (@joinOK 56 57 59
          (@joinOK 56 56 57
            (singleOK 56 (testTri_ok 112 1223 68 0xa2ad608a7ab034146f83d22c61fb28ae534fed2910d5c895a90b4aa4842528b4ad9613ea54c8a0bf8631806bda2f59fd594a73971ebb9f1cbfca7fa054fc0d4d411e3f4a1107c8768f74978430a77cfaa6aa7aec7bb32818e8cc28521ff502ba7ebaceb0b553caf6318a03dc281c9c63a76ee7878be26b335451f7fef3e897603acb2a66efba2fcb08ee7ea26e546ba (by decide +kernel)))
            (singleOK 57 (testTri_ok 114 743 65 0x39fac18030a6e596e338447cf4cb0df0c23befd70e6a29fe19a000af447d0ee7dcfd28cad333ebbfc351325e58c6fb0e9213ea2244545a9a3c5c7815dc38beecf3f53fc1078e79ce67d4a7cb900beadc24fa4d8d642cc9670fed65ac355c07d7cb7eb1f4f596cec5e15e7186abcb30d562937bee04307654560105f38c6c6c903312f02c925b2705 (by decide +kernel))))
          (@joinOK 58 58 59
            (singleOK 58 (testTri_ok 116 73 51 0x1415af1d12500aaf80ac14df3eccb84d076f13443a65e1aaf0c8fe2a063ab6501a9a9e1cb8f9dda592852cb1b4217f14d03e79f8183e7d8390f863f2a7a95c1349635e9e10f6fbbb1806570056cd99866796cbcec7d97dcda0b1 (by decide +kernel)))
            (singleOK 59 (testTri_ok 118 103 53 0x1bb57a293e051861d9d5c44b831c556f46bda62e192990c1ae4bab73c04671d10a6ef89125dc53576bcaa8abba2c1b97be41d4de484a242d62641a06e977f49bd6cc6cd75be465a2daea06e07665d1993b7fe9c6623e27af8338877cb8b48c33149ab6 (by decide +kernel)))))))
    (@joinOK 60 69 78
      (@joinOK 60 64 69
        (@joinOK 60 62 64
          (@joinOK 60 61 62
            (@joinOK 60 60 61
              (singleOK 60 (testTri_ok 120 211 58 0x2964086ff60bd80e453ac7b79bc228542242710c2266960eef0f5e3806140c599a6016bbdfc2d4572933a0317ae5a8abb5b8bda3ac6bdce49e70125857cf497eb8ecbaccee660774b6ccf079687e2f13d26836bb76818abed3d7b350594cf7e0d64f2850f1997572b64a11aaa94526dbc233ff00 (by decide +kernel)))
              (singleOK 61 (testTri_ok 122 239 58 0xa856667e1854892213d461209b77fa3ee6c2b423b1847cf5b2a8e71de186a6e9250d376f58b6db8b18a346e73066e12d3b329816e68115b2b0e7bf76764686852e0cd0b38dbfc5e5fa479a0856c15a2f89fbe134d82de693cfb9aaa71b1219f2fa69939af272cca28b0254fde2465f83f7dbfdfbc7c05f120 (by decide +kernel))))
            (singleOK 62 (testTri_ok 124 5 36 0x6d89d4912e7c1b56b128177b713274716c93527165875dbd49c25e4d0b835e6a06572759 (by decide +kernel))))
          (@joinOK 63 63 64
            (singleOK 63 (testTri_ok 126 241 59 0x149a3dc75398ea63ca3c8752fad09ee03113c3828adab0c389a3d1b4eea0cb73cbdaab4daabf1fd1f7e85c81129ca350b370805a13e67710f936425706715d38a6eae8e5a0919795c4464f649d1d07ed82b77836c7952f0357f6416da5d3a421102ac7da0d2840d3a15679d8c8320ef9217973fe456b2e5c0fc6e46c62 (by decide +kernel)))
            (singleOK 64 (testTri_ok 128 127 55 0x1fc496e1e637baea13c8888239754d7c45a44a4026f4e312e0ce6465b00ce2b0b6306441824df568413187f5623b577cc59856790c7c588dcb17eea3b9b72880eac9ee8b5cff436078a219d309ea166248a5f90008668f2ad12e01e9ee6dca89d5012001ab7f6687c3060ff8fafa2b07 (by decide +kernel)))))
        (@joinOK 65 67 69
          (@joinOK 65 66 67
            (@joinOK 65 65 66
              (singleOK 65 (testTri_ok 130 1289 68 0x3c7cc050fe551b297f78c23a9b5d4556e9bb9534673868ee86f1570dd8857d2cf8042bde2b321b26bab4314c057c26f8f1c3bf6d5e4e260592742fed748dd088a57dc82692697913cfec97fab08250a689ece7ff74199c79504dd1da16085c75febd020cdfa5417d5e1a8f2443f5df77fbc2e59a96de78c70c3b897e05635e31657fa33edd7685b8eb909407781df15c04e6b952376897bb401873c94c06d737868d38ddb9d32def (by decide +kernel)))
              (singleOK 66 (testTri_ok 132 41 49 0x4c4dcc0eacc52d10d1d21ae649a18cde135ffaf41a8bc7ee7f5e5f530f6c6bd9476991540f7c57e11f06ce664437972d5d15ca83bcb42321e48d225fea2338065ce0991a9085a00d047419935dc75050ab0bc312f2a0a6b5b (by decide +kernel))))
            (singleOK 67 (testTri_ok 134 337 61 0x594781c5882f9bee495c0f9a08f81535bd663ad7639c3650f828a5d5d282c745009bbb6b774894d589c09276dd0a5d6d2caf2e1765aee54a17859b4a7fe61c7e00c84b034569d3c71a3c32e94323eb992255eebcb30cd98651010d9ed996c560d74f1f089fbc65ec5999a1dd1709eda8ef8f674eac9f40927fac73c37188ad378f01184efe4ffd623ecd69bba (by decide +kernel))))
          (@joinOK 68 68 69
            (singleOK 68 (testTri_ok 136 11 41 0x5415f0122a25a413e739d854fec6202b59bee10b9c381aa379bd7c67fd7ad83dd95bdf3284e1114d48768bb8cddf05cb78981a39f724171260b426 (by decide +kernel)))
            (singleOK 69 (testTri_ok 138 1867 71 0x140c28a672239748d92b741708c44bc87a5a1c7aec6045724a0dd4adca3f471440609778d9c6276465a727790a32e169116cef1d671c77ec38bbfaa4ba209820d7817275e05632dd88b56efda84cfdb5b27279b42ec534a47a567ac8c04dabeb89acb44cabf3bdf9533fa17c2114ebffb27dedd2d2c9cc75d6dfc718b058fe9eaf4fcd5ea7acb61b10369c8602699ba2eac71186f10933f0f24061272b4648ed133f056588c396b184cbc983ae25ab338953bc7cfe9ea4af0e234f4 (by decide +kernel))))))
      (@joinOK 70 74 78
        (@joinOK 70 72 74
          (@joinOK 70 71 72
            (@joinOK 70 70 71
              (singleOK 70 (testTri_ok 140 41 49 0x25839b20ee7317241f7506a3689636a8586d33e34827bb76c31c9330a7da99af4f3f00579ced2eadcf53f9db994c704a7949dd1a3ea876026eb69603b116bb4a3c4a17ad95aef8128d2c91840ee56d937762d23b7f9727a8e7a97d8b6abd (by decide +kernel)))
              (singleOK 71 (testTri_ok 142 7529 79 0x9e124bbd3e14f11e873b21319e91ab6e6f1bd185a4c5f1ea73ea874dfad988db411608b4bb50a6c8f473f0690665b46c149c5263dd4b267b3c65a6c0df57228ce722aa21689a16373f8b9c46bbaaabdb93ac9626815815dd4c064c1c4c8ac74b3cb201aee18cbb65db6074288323b5815a8fc6053ffd4c56cc9970c47eb0ee733d8dd32a3f5ede803227d1d2141057c90e46c232159a5237469602d1eb3ab4c44d21008517485614576ad4198d6fe87b02ab8356c1af321952a26da2ca7d5a22f2c2cad2a51e8644d129868882412975ed125bc30dabd30a115561a29827163aa293bf9c5 (by decide +kernel))))
            (singleOK 72 (testTri_ok 144 4049 76 0x14366c55068cf2e5c73b0aaf949acc05f3e738251c1b82161547adda82cc6869007ac89aed8760cd13ed7313e6c6156c7b700c8058827c4c7ffe9a292bfd6bb5c3a80ea4b76cc2890290474aa5e6b7c5f73a60a063c28d7c920b66817290a4f107532123a3ad8d3bb80de5803c4e5607fabfd3845f3a74fdc52c4fe6c616828ed520fa2b629766a44a547504e2fb2491988648f7e7a414a6b4a2837fbf1fd4bfc02351c9d610a75b5152760ed2c55d87d6cf00895b579468a263178bcb1c81c3ba58e342338ba2457702773988dc0813251427cb31e0ad1c (by decide +kernel))))
          (@joinOK 73 73 74
            (singleOK 73 (testTri_ok 146 157 57 0xc53e315ff6ad0f03c47569234c0fd08bfc4a56730b5774404f1f5c7c99d0c8a780c424ecf6cdb6bcef44b1378a18495d7df3a1192affd6eaed7a43fd6e9b5928dab44731a44c8c2167cda7012ce61ec192de11d0f86e82bb183b60315494db49ccc0f214784b9b69d559e4d9093d1ffc7e87cf208ae065c94171c565aceeb8c9440faf8d38 (by decide +kernel)))
            (singleOK 74 (testTri_ok 148 3049 74 0xc04a57a4801afa84b1a84dcc8dafd9f5d590f3d81c9db1469c4d301db49896a621998a9d9a6db0db24915083d2ef4b30dea883c4ef14e2fde0a6e346aa2a6373ecd517254affa582b09a464995ab2c332eb66bfab3112ef690d701e13484a5cc7ec0740f679bf30611595be25daedce7895b53db913efd3c8815e1ffc9b1cda2e3720eab735ed162b3ba8b07ae417448e711e7f4517010efbd26d9a98c5751838f28760f4e1f5e0e30900e4c3a11ff44c2b2b4bb0765412ddb8bc556c3ad7bd9e8fb4c3668074899aa55ab140880b22d918ac7106116 (by decide +kernel)))))
        (@joinOK 75 76 78
          (@joinOK 75 75 76
            (singleOK 75 (testTri_ok 150 193 58 0x3566f4a64792b9f1b090473f05c8bb3be91f4293dbe3365d514221bb8534d432b771b1f64fb4f9c51f18540358d182ae69f5a0f1c8ca2a2223c608e7b9510db95fb2001dfc717f985600e875d397c1c77ac0d544e5d14e3fe0d4b795b9172a08d20ada923e30585fd2b7776e3915593e8915f401b56da8d4ed0671aa4c6a5580b4bfb758df049be4cae8d5946df09 (by decide +kernel)))
            (singleOK 76 (testTri_ok 152 149 57 0x1a1350599f24c145a8f56c00bd80a59f406b6e1886e89a4f3de4c21dd64c76ce84294f0ac44d0c7ce1a2ae8270f4946b00deb3c4084cff2a4182eac277c385564ffe9d0c027e5c7cf4d0e43add9060c29b84bc3a3674f763809801231e5ae669c2014dfa1e62f9f5eb5eec672de1ad068863dbf7bc5bd656d2554cb77678b6b3315cbdfe6ef2ccaab4f (by decide +kernel))))
          (@joinOK 77 77 78
            (singleOK 77 (testTri_ok 154 401 62 0x71a3990d97f40f10ad3edeee420183e5ee31b4133c24094c901ae29ae98582db46b61650ea3d469ec049926f770d2fc7d72d1a229fb78b276f4ffed2b98550f038130495911b7ff48b8875be46d3d41709ef2abc67b88ad755cefaa3f387fcf43d34bd1b495bb219584198af167a5a900ed4587cf1bcf87d63d76b689d6b2799bc2555b3c7ae1c5397e5e37ad75086a76a4a7548f653f70ae4cd6251a39e98da54839524a557a (by decide +kernel)))
            (singleOK 78 (testTri_ok 156 1201 69 0xdc56c00e50f67a5a5e9e47f631304a00effc7d6fc65c6ffa9b7c1b5d1edbae374d47c509cf9d8f67dbfc60aacdeab020634b7cff2141ff2f9b14e1095898fa12a21ffa9b6dfd40eece81643e79467040bdc8fcbae7ca1e5f7155940e65027e2367707de3c5262f9549789b2c5f9bf97eed2427bd9e8015d0ad8a8959066bb65ff6ef829687287e58b9a2c09aa0ea4bc661e7f1fd0f215354591e428aeb8196e6eaf37c259bc5d63e0e9cdb6fb498fa6c5dee2e44321da2cc9f4ffac1fce35a899aa6f8637a054c3 (by decide +kernel))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem blk79to116 : SpanOK 79 116 :=
  (@joinOK 79 97 116
    (@joinOK 79 88 97
      (@joinOK 79 83 88
        (@joinOK 79 81 83
          (@joinOK 79 80 81
            (@joinOK 79 79 80
              (singleOK 79 (testTri_ok 158 487 64 0x3b258a296fa52fcb31f6271cbf445ae6742cc7793c398221a28e1faadabed2b808adce193c4f9f28d89af1dc3d075929f23fb3ddfdb25db0694e7b4cb63c977b3e66a3fc3b80207e659e0a4e1eefd2005fe0f17c1e882c2e8ac012382a758a43f065506dd6de3bcbbb12fa3a73c6c07c0c1103e5deca5da1368b05b10939e4de29b8f6f2485e5b29def1214cf7250ce091237b78ceae417d05785f26f7220a996bba72c0020f83cec5c6605370b2d8b33 (by decide +kernel)))
              (singleOK 80 (testTri_ok 160 1423 70 0xb4256cb4c2728054bcd93b4c67c8f041287f2b94a29c78e4e426429ce515a8079eb3ef5a6d37eb5743b26631eba2dce129ed44c853038eee25954151151811a9767b394428a1d7147ea26a9a20fd3a34e4e924f5d785671003d60a236cddb54a3aab1a15ae3569b3b696fb71a9f4c31b82cc3cb33cdb4599fcce7b34dbc595b24676879049f8578f860bccccae4ac7ce2bd09bb1218be1d1db5795005ac12647648d4f1999d45103e988a930351f27ae679bace0591f278d6c4e28113e63998a4b6f4ffb7e7f6a8f2e6dc16fa18292a4c56 (by decide +kernel))))
            (singleOK 81 (testTri_ok 162 509 64 0x10905915a883b853921779d15107d0ffa5a68ea29ab499264a51f6fa00f699e4309d9ebced0f447e7beb3126567b187277c6abbfedd03e85876ac30070820dade77d040ad78ead54df4bce975fca363c3f6b2f8dc9220af8d04f009c9fb8719ad13cde088ffdf49295c64debd55ccf062267ce9a2f9730990dbef73ac101f8ae094b97531572a72f87982c446af1b19211e8f385b55c2cb45fe1608e50812e765c50df7f36683b58bf70f10db24e253b9706a9c0bf3a6 (by decide +kernel))))
          (@joinOK 82 82 83
            (singleOK 82 (testTri_ok 164 163 58 0x8a3e8b1be5e0e8461b9d4caed25ae7b6eca5a5a1e20892526c8bda374a847ea79282d18f69a222bfd771e889c60d6ac4eba2629965464e7f1e1688139e98df73307a081da3664d88511373c77f61a0e6e08b7287ad1d8b816da92be5b19bd6e756990b53c87d3840c26e9b3831d09dfac66dc99674f5b8e3acad28d60c09c2b27dac35fbaf1a6c4aada577bd27c5af3e4cf3844d79670 (by decide +kernel)))
            (singleOK 83 (testTri_ok 166 643 66 0xf112cba85c71eda443815687de9352909129a9231ff4b1c82e46535119366aefbb25dca0aa421814b4182337bcb67dbaea243bb8164cd69ed408ea0418d1578579c5e3f78f0dc2dfb22631d3643b6dca5f8008ba9311e87b1b7ff60fa52fa3b6a956e7669d07584aa7babe2c3afe89a4db21cc36d3f52804b8a146c36647a8b5214a48d69c6e42a512373797888b587449b18d7b3d47dc32381a4a07424539930b3cbdd583aff48258bddf67ef385d6ee680968a15fee57e49328901402f0c3523d (by decide +kernel)))))
        (@joinOK 84 86 88
          (@joinOK 84 85 86
            (@joinOK 84 84 85
              (singleOK 84 (testTri_ok 168 17 45 0x36b1313a8c1cf0afd5955a0ae6424ef3b78befc78c460ddb2eedef6ca79a0c70f587901dd6d8aa95eafa58200a73d1ac39b446127dc678a473c90339473c283ebc353714579190366ee6288373ea50d4971d451fbe3a (by decide +kernel)))
              (singleOK 85 (testTri_ok 170 499 64 0xaafa6e6b7499fe9aabf863ef66602254d503a2b85f857a9297c6cac28e25d982e80d69b091cde49f16d95447700ce81741d3e710038df75ac68738cdc6cd11ec0dcd6178e30afffaa47457a0bb284bb5fd26fa7ef985cc48abbdd63deb4b9c96483c77435873de900443487afd3b226baf9311e30405062a5f51d9cec251c65f2328df91a30af9690b4374e86e1ecd35f1c3185c53a5d35ed1861b38f0ec0c1d6ea69a891e870b324f5ee87b5c5326d01b606448af544d41a6222d3b08395 (by decide +kernel))))
            (singleOK 86 (testTri_ok 172 2 32 0x910a64979b34f7b1c57e94693b3a05cc54ca0b8e563 (by decide +kernel))))
          (@joinOK 87 87 88
            (singleOK 87 (testTri_ok 174 223 60 0x4815eb8a5e1e875f551c743c7b2e2591fd325dae04c8b66a14197f1f69fe6d56c6cb13740770694d68626d5ed456adc2a613969f0921f9c4efce4f3a44191171d0f352ad38be419e9167fcf81cd38f720237d6d63952559bc37cbdacbd44e0afcb97367f8decb4c6973fab6ec15ff0fe7295bdebf776ab3be300f7679e924ff2ecb91d07d9996f914b02f55b65b98a2c54e57559a9632e75af569fde6256bad63b868bf89583dee2e37 (by decide +kernel)))
            (singleOK 88 (testTri_ok 176 241 60 0x159cc1460538558b053ab8df91884223782f77c9a343ebec4d9790850bb768b441ca6aa831f298683d32199659cd5283c665e3f5e452920231fdbd05bdbd7eb984305e4a96aa13bca64c74406957ff2c528f111f723a74e9aec82b1621243296788645f84708a228bb0a8dffc262fdf0839848c71ea60a6acc1e86c931932d697c7d27d5e311d807884318a6aaffa4037bed6ee15fe9be56f8e5041769e7cdc662554ce579a5298812b2e3c25b82e (by decide +kernel))))))
      (@joinOK 89 93 97
        (@joinOK 89 91 93
          (@joinOK 89 90 91
            (@joinOK 89 89 90
              (singleOK 89 (testTri_ok 178 419 63 0x10cc25ad46888d76be1c33c7ef0014023bfcd1fc20bc431d815fda5744ea128fca42cfa71522c27da90d261e872ce94fdbebb03d43c118bd8d96848e5226417a4e16908b7c46f7f809b419f0117301f7144334aee6332163fbc6fb2ec4623661ebbefc90fcec497f347c698cf8ab16783810f76197d16bce2dd0d12dfb689d043dce1a69aa3e572c7ef4658fac028ab6e2d9f59cb3569d0e846cd2748626d90ad8201c1dc5f4515b54a6d070cf3fb72ad89cd65038d5c9b79ca6b6b068333bba7e90 (by decide +kernel)))
              (singleOK 90 (testTri_ok 180 223 60 0xf90922c02d2d96d853c64bae0205653c10244bdd613a1a3db2ab4ccdd8305761b38160c4a545aff8dd8ea9a7ef9d9719c6df32724c36028a8d47f1fdf2bc401586a631626d5e814f6e99023f55994cf5c4bb91bbc6cd1ad32fd983a330d413de60175a3933731423c36b8c49a5595bd21960b1d1d368babba6d96eff352396d99d595a1895937b8463ad6b91524d0dc82bbac3a8f981cdc95a6e98d4a4799c9ef08637091b78ba60ec8941dafb5f144 (by decide +kernel))))
            (singleOK 91 (testTri_ok 182 83 54 0xd761c6f31c445a271b151f8ae430cc905cf283d85f81ae644a26370843164bc3ed0e7871b9d84747df05e79fd2d69afe90426d882d842e7e27b1dbc516911a58d9573a14cb28f8c82b68bf086544b6a9f81694b0f2bf512e2b50469046bc2269effc4832fb5d1e1ab8912114e93330b8c6ef34d8a11aa363dcd5efecac98d393519b634243801975a380b844b8a9907a85 (by decide +kernel))))
          (@joinOK 92 92 93
            (singleOK 92 (testTri_ok 184 883 68 0xfac79fd8620cc0da176393be2d8a0d4c2257aa709daf05e8240a1e877e0296b8b916dd8e1e7bc74ee8b15d4ec3bc08779dcb8c94d4898cae4a375087a430e5de0e8cd2b98ebfe389d296c26fbd2c204b8434bef099a9d948dd86bf661f61afa02993c02b5a6795616ce92f397e04b4e0a7bcb98bbc7f367125cda34e4794f333dea6ef116fa4ba26f31b5b75b777733e819f51f27bbfe4bb837cef3b6b4834cdd6be813b71bac8c595b6682af2440af0ae8481f52cbddc1209e3b9f955d09ead5d062267b5ca8ce99e6767df8ad8ded8dc12f21c3d6eeb55c95f197611afa7a436 (by decide +kernel)))
            (singleOK 93 (testTri_ok 186 2213 73 0x28bdd3c4ee80cd568d30f32bcaa1f895edc45eb2146133987864d96262e4b98972594a92a0bc70ed86bff208ca58791a5f5e088efbc57aa102dad4cbcaa7571f170d745addd4e368186dd6e66b33e06149a6e5208ab0e601b26d7c60bf189bd76c2b8871858812ba0f6ed9b302fc14587af66bdade8f8010ff4b776ba601c5fd6c617c5162cb8da49f663c5086032df9abc5dad1957af6854bcd304a9766f0b31dd562c8fcbb7258a45a7240156b6a75c6e3055cdc33566f3e53488ead3c71d37e95f3f9e0fb413099cc1bd1eb0da3a2b84f1c47ed23e58a46e26f00a40629f7cfea70b8fd4f595a38b132c58786d7a269eea2571e2bfb2ab86f035d6b1550d3b8fa8 (by decide +kernel)))))
        (@joinOK 94 95 97
          (@joinOK 94 94 95
            (singleOK 94 (testTri_ok 188 6247 79 0x51d233dab8d8cd94627ced4ced8b414805b98158b8f6ea688bc302e9aece45ec2ea5a6596d903a68e0fdaae6ad3770fa6207e50025e9b65c2451f976c146c58f68144c5bab306288e6f831807b1c84695cf8d1cec11173f700ba9f4c53e9a9860f1c7ee2542145a14bc79bbe4f24949f2ceb737329bfd930c745ac9de52124d572a3d5b3fa52e06905bbd12c3823f467185272bf1c7998a08989c60e2471af378c7d7821135a96cba58aeec34108ae14e1d6aaa97780f0c47418a3019de8c2706280f80e0523d1cb3a5db3cb7f21541c652ad410c33fb0be18ae141079efc23a21efb2843072cb5b8fbc4912a44322fb0d667d23366ddd151442e1dcef81d79f3d59723a929e0fa72dfad5151877bf1184632cff55bde00583af8e6eea101531744e6a0d722b5a118 (by decide +kernel)))
            (singleOK 95 (testTri_ok 190 2099 73 0x14912c10af1469f9dcac2e37e155fe00ff525bfe54e03ad55f3fac65c499f948d95865e3bf321ee42c40750f8bd1c1804c1b43b5a0e77a11c03d16d6d24d7f3beb37c1e2e894f3d1d722b17d6c4212528f0c589864db70d26286d8af39cbe8755f017d25a1e84183a667fdba79935564439f5e6415e96aa5dbdbed40c9de3946f52d4525db717d2af2105cce1a0bf92a3b218a07b008270c31fd0ed1d63aaa2c47008973c7c29104eea13bf6f0e8e654bce8947f13cf18cdc26f6edc65e4e3d1aef9b7911d0faa39536c282af09f839385e5e5638e2b5193231f317de1766fbd999d0d2cb4968bcea7202669830cf8384b7eea6fce2ad53af3d03d60a40915f2da0fa199c924c (by decide +kernel))))
          (@joinOK 96 96 97
            (singleOK 96 (testTri_ok 192 2377 74 0x23b7f4cbb3bc2d64c7bf099ca4d5fe7fccc1fd96e2fd0ede520a70abe15fc6ec2349d896da634a182877aa7fc84c0616f3aa901a86b2d64ac089fc4d928589ebbcc26cbe52d266aece189771e1831ee5db2c8bd3f5e6d60dcb6e1cfee91883c87b68d884cc7f157d7c70351ee639c52d57085a4c0277ccd758fed2a4647b372fc63ded95cad18e4c66db43ba42f9c25a657d0a2edafb09bf5d7b5b283d69d8990844b057bd5fc0ac5b0cdabd03c100b35906e18b944e4ef310b5591a02f3e1e612bb6beb7e8541fc6e47b8ae2cd9f9c0d3c6fab31926490268a0f44d0a740242ebf358c522472f1b41c89204050ec7430a4850052776b93f2b41e187c48c0cbe1bec4dbff906d673c540ab243d0 (by decide +kernel)))
            (singleOK 97 (testTri_ok 194 1987 73 0xee3b92db9d7598b07c4f322121dba8f7981310069d8268957b04e17b295ebdf7d7a1cad96a9298c0f1ad742ac00a8d2de20056493f8181e65c108c9efdb6adf7478c0f18772ef2641c2a97c97b7fef8b4e9c9aeccd6726394d8899416ba0f1047c228e5db9802b6821f5c80efe90f411c4f13d0d0a379a6ddf6d0137b58164f965f2c3a602f9cd6f8c5453a190157db04f24c113821367ae42c68f3426c7cba41c83a9c90f5c4a98e0e1174985b831edb5eb310b272a303bc554e8e20d0b4957aed01b13c9e7e78c5dc587fb2650647cf109ad1c080bea1163dd60fbc91ac24a0214337db5e6ea96853644708fdb06c3881a77391cc9abdbc685e83ba13c3e1df8eddaa7d49cf423434 (by decide +kernel)))))))
    (@joinOK 98 107 116
      (@joinOK 98 102 107
        (@joinOK 98 100 102
          (@joinOK 98 99 100
            (@joinOK 98 98 99
              (singleOK 98 (testTri_ok 196 1879 72 0xa8a0e74de832eb0b421b9b58786f587467edf860e2e312d360be9d932a5bf316a0d6228619e0db7f651281b66cb1a1b7edea792e982bd7a96d045055a05960ce29e632e725e9bdaf4167c2d321bc9d3d1e57b1f5e4b60691c084dd03b61ced29be6d80f8471d10dacafbf759be3ed48c65a2e58184984ededa731d65169a111be42d47e44a8c6feecaef063b3c7680d942f5f1d87e8b5dfe96c63a8fbe60f5d7e2ad888d3b98b1a9ddcfb0393e7e01793a172647e824e9bb33f025279ab165cc494e00336dcb2e606f47647223687f2e5c22bd65b0fe4b657d8ab877abdde97c674230015c7f63da750ee75c10b4b99982ff200e09fa07ab789f672b2a874da9d0fe99d2934e2139a6ce9 (by decide +kernel)))
              (singleOK 99 (testTri_ok 198 1051 69 0x866706351387d3ee962c36bde83101ab4a6ad10ebab6021821b8ae394bb883890d47469af5f325839173b54778bc892c6b18c72c7a0ca120c41eae5d38d84fa392b84eca28f48270d873f01cc4e5776ba5376f96fa757818d79aeebb4beca261dafd00747a9fc1f1e0cd071b3855287c21c1cb2a7e190613aa7138fb13945f1e6ead3a603f6e7eeb4a15e6cb2a282975ddffabdd0c003749f35de3f985537b6c3c60a61f182758c6e09291f0ae3dff3d23dc9130d581429e0dfac59e5cecbf49b214d6ece2b98e2a089e67d150a273fbaa06142c213fe4a0d77371628aa9b0445a35df52454806db31f98c69f30c86dc6b87dcb6fab90bc6 (by decide +kernel))))
            (singleOK 100 (testTri_ok 200 433 64 0x6802c1e1187f2c00d9ed5ede781b391957d9640684c110ec1a0f339558f49de0f6a2fbe7c5a230ad9cf6b3367e2fb12a47fa7e61a862288f495c949f584a50d4dbfca4c5ceb5eefe82bc00efc8d4796469f689f0eadd67037661b933c6cb473b5ca0bd03103689da9c806abd19007f3ee3e15df4d7306e7da083c161567d90829133081d83d4ba9fdbb7464a6cc7588f6019fc33933ecf897202015db224fd24a5c1ce7bc7fdb5a9df6b8c7fc792d89f342b864dacc1dbb307eb0db67be21bcf1b2c70b8ce2f22ab668714eb26c7ea5f8e1ad2d9c44b7e9388f293 (by decide +kernel))))
          (@joinOK 101 101 102
            (singleOK 101 (testTri_ok 202 619 66 0x7ea6f5d274eff764984fa079684e2e6430402f3dbe2b639e59febaeb5c139147f8dc71e69682c0d699ae203af8c7528d8f97255d72b97e9f5db51fedd859f3bd9c20aee403004efa3d8fb82c1a9cd3cda2f4e3c4c40bb32b795a4a922f81f97507e1d58ab77023f3f0011708b3b816cff01f0091c08a03185753154cb91af26cca9bf1f7583fea02d465e3e9b6fdfda93edd8744dff9dde084e8e93e7264487afb685d0a840b03d480efb881b887eaa9010019a75e928ad23e8ed105b5f72f93c987e94e99e1b821865474542973360b868fd69b6bb6b671b5d9700147ca54e30a5635a33da0573a8dd5 (by decide +kernel)))
            (singleOK 102 (testTri_ok 204 151 58 0x9fcff639e70759b6115f753917a61af357e02f49c96c8fe8eab7781deff462781b41008c6cfa3b6dc9dbb7aae77f34d9e51b3bd2d35bc54c50c469b32c4ff9c4825b56d372b4bd0d5947230f8cac921a2cf5041314858da8882ef6a500d8e899fb24c7f2d6e798efbadd34eac15e2aca9664d6a9dbab4e6f83644e1f11f21e86e707c2737167f4f0eb4ccf6fbe558a2e9b6e7453b4f396c60453914ebb8004ba79bfe397e2ff0598858dd16ce31f33e8b610b076a9945c3ef (by decide +kernel)))))
        (@joinOK 103 105 107
          (@joinOK 103 104 105
            (@joinOK 103 103 104
              (singleOK 103 (testTri_ok 206 1307 71 0x8800469b649f8ea4f8ba900af5e0ab524e70e2033ffa636a8eac2f098113acb8857e18db0b6e6f3ae99cf4721cfb2016636edd78a543de379d17ab0040a15d76ed4b83f94debaa81bb7b5b8ca5b0935d6dbe3619acedb4078b33b87ea2ec463bb927cf61a4323855d8789dcf8f6db3f8f70f97f333811961cfdf355b1982a0fc53d6cce9e6dac7270f5774967770750b90595d681af2944523098d3c754bffc0cd15041f81a07aaeb0dea4f2a07b86e1abddf207b6bec46927c19c13ca08e3c83780e98bddfc2dfd152caa5d410e3bf8186a31a177231fb1094423a7bf778b62faaf3efa4cb6fa15e1fdb3e4787beb16f8f3ba4651a09b3ef7173e9251848eb8a60bfac6bd4cbab35e1ba (by decide +kernel)))
              (singleOK 104 (testTri_ok 208 23 47 0x13c8b34487bb5d2ef8b069494f1e19d54ff8702bd249831f08b5a087463d3f15fd831b8de41b8688a4da6257eb63920e8353ae2043a9166ef0a3e24be3ed42f79adada3ef184273b63a75fa1247bf95ed4615640a638cf44897934243a3e597df2f6881013275160c1aedc54da9bd6804fa61c9e75f6 (by decide +kernel))))
            (singleOK 105 (testTri_ok 210 1999 73 0x1b1e828cde62a19d652e402ecc955b45dd242455f99eb150b7955b6d095e33ab57f47bc3dcd6696517694823c8409480bbbe74480be4c51c2296de1ef2232dba60f51d4ee75a0fabc6aa588ed24f3897312f66554536380f3a18a2a7802941d5df714a436d1f310824441fd2ec10e3f2fadd2471479fb3a9d85a700cc6ec4462c59ee2f5137680b7eb2542960e75adf3c24cfac4063d23bfd1fd59ff2d4d1368ae978b8d237623ac77c40f1cfdcde50faf52b4436dabae847c990e46223123d1d61888cb68187374752316dc9cfb2fb1af9045bad8b9223b6ed03559d59f23d53ce1656d2ede4c7a575291777f2b5f013683d3939f32894329e3e004e3cd7e528ecf2e3915b2562f7235d4da7db8428ade45b45516c6b751a4f83e4550ebfc92 (by decide +kernel))))
          (@joinOK 106 106 107
            (singleOK 106 (testTri_ok 212 59 53 0x79f05cff20f32a4fa012e8f677e337f1f0bab79983c01ecd4b4138de133a840d766f7c33d6ea20cecd89e4d30af60dd79bd9b767f1f70fab3e20b17fab0bbef7bb002f7efe27940c772bbe38d59fa4e814f15670db9a1e41eac30c55d381636df75b59ea99c8e33835b11eb9cf38f4f5a1b9373ffbb3ac4f1ed1ffe37ac65d9228aecb92ef89bb32794f08fc1eab9837e8ac2e60b8537769613f11c6 (by decide +kernel)))
            (singleOK 107 (testTri_ok 214 1097 70 0x91031c1126cef399a0543c3184451a63c3e67c6210187342943f127ce0886e493494d238937afa3ca35763bf452e67d80cd8233dc3c4334b36c3ecfb3ecfd5933a362ab35713648bbd273fc370a59dc69e9045c185026bdab02ff6d4b6066ea7258991fbf96ee6fea0488c2d73f76fc3f0c43f25f9e1867a32aae278515bcbee9f55c149c04605a681a1e9f7eec6d0743c8c4b19eceead17a64c2f6994261f42db70ed4f924fad9459c4ce71db1e280ae521a03836a1f8f8c21413fe34233d203fc04dc487e0f67491deb062a3ea2f612b1a1e646a3f825f1f94d847b17db9a091baa817a3f8cf6466d1950d3e21f068083d3cc92feb3be4787e95c779ce28b108102dfafc722260d2004cf926b9 (by decide +kernel))))))
      (@joinOK 108 112 116
        (@joinOK 108 110 112
          (@joinOK 108 109 110
            (@joinOK 108 108 109
              (singleOK 108 (testTri_ok 216 2311 74 0x3bb3de665a9848e3c45b148811379d85353c97b4eaaae713c311d2e8fb6a523b3d70cdd213d93767c2cc76bdf01cfdedccbe41fd89ea25c13d6c7a88e3a8290dd538c0372f75cddbb38418abd49ddc24a3ab843d6b1fad1dbc82794e17aaf614b708ced88f4543178a6bce0aa112726e6de8cf70cdcf4a1e2e34bb274b3ac1cbc570c1cea678d58a883aded5201992d7d74d7a40e03e81db93818dbc09ef293e0ffe5d5169d3a0027f3a6f3eb7cd59d45672d899b0f901c0487608172aff63ad661788b79e03dcb1fdf8a857402a66b2e3e62bd7cf7bb97964de2add42ccae11f6f1275afb57c392921f861dccd8282f3484d4795ecebb14d05e3ea76d7ecd9fc475b064a49478654b2d97589f2de9458fd69b10c4ecfdb3ca0e2ec316d21740c5cf4f9a0c92da0aa224f5316c6 (by decide +kernel)))
              (singleOK 109 (testTri_ok 218 271 62 0x346772295dadcc33b6cca78f41402c6853253e23fbaa46843f71235b97b137af4a6042b5a96400a880ca0ed41332c89227eb72ae34221112bea9a137d72c918e8bb6a7a77f0d65e119db9dde6553464904b2141435864710712dcb49a33ed7a34da6bf564f982a0910af0895e1e18afe07d068124993e7736669b237dc5fea02bd0c77357f999df1f3684e7503aaa56e86b83d0de32420cd7c58528ebd1151ae21c2efe2b88a715b8debad571d2ad3fb3e90f973e4214e6560233b175d6c1fc4f9fd240f3d40c0075f91003d56388bec172cec640856ed5653f0594c3 (by decide +kernel))))
            (singleOK 110 (testTri_ok 220 6791 80 0x4ef83dd07403b062e28ae15b71faecfdef6aba365fdf84b11a44a6d5cdd762584ec619986981606f7167d8fcf6b122a09b5061a5263e49a7b6b8fc8de0c80b21fb6f1faefe704d4d1011b9f56e48583a588437b50ae006a7d72da75bfc0596c310d73bbfb6117f05b9d78e70d387fde57fcd8e2e6d3d2142d10c60dbe7ab0d266cb9621f9aef3cc781501a71405ee3e1c8917359d1ae47bb55c7a06bbe3679ba06f9606e9ccca4f1357e8860de60985f63969abc88c15a1532d42212bdbcf0ac0fc07b32e2a8ca6230141ed83af85552b3d6aac103b5335fcf5e8ca7e66a49ba17283abfc6b00147f27ae6b5ed3b63738e2265ed1b97b1cf9cca2eb30c2a5cea954305061b8094a4c00b3ac4f216a61fe8b36b880be295abb68ab35e4493db6777200cdca2efbc9bf04104c5f575708f68ea80d32c96c33cbd0a7cfd7020855e41f955303d701fcf2c017fd3dc6dc5028d4bd6cbf7194ab06de44ac843e3 (by decide +kernel))))
          (@joinOK 111 111 112
            (singleOK 111 (testTri_ok 222 1549 72 0x51d742e13330a621e36230899397b0017a25d84daf2e737a9e3392d6865ac6faadbd4373a8fcfe01aabfd68cfddde797c44aff4d8e61c6d87274fe4ccfe0cb4beef4b02a2d49e4385353b340721958e8d8faaf9de6ee6b951932b1c9eea5ee79c9a837ac4d103b15dff8f612ceeec1cda3767bb6e7db93de581cfcdecbd0d735ecfab0490825b36b83cafd02f8667d0496f205d679cdf9ad36b9cf728c1374ed80dee5c6d15c33fd420601635562ef12a0648662c0cd14be2223213578b32f499a5707b1d2e889132f0ae168e350325c72a88606423a2b40b3cd993325bd7fd2601de4b4dcc5399987cc9814b03d7731fd7b42ecc1755cd94583b7f042670183ae0d3c2aa2f8788db898d57f77808fcc4ffa82c04f9eb3d30bf4ed0ebdfd969b7ca63188dc6 (by decide +kernel)))
            (singleOK 112 (testTri_ok 224 223 61 0x6959824ea57a6026dab202e78e65b1ebb2d4a6eaeba4ed1794bbe6e49eb5ac3215b48388d9f7de598e8874c997c07112148fd4baf9a643add5375c2ed530d0dc15d8955de01ac5b13c3b531ae4003a1dd0dbd211df12344ac1ef6cb904839a182fddf45f769750669465c44a1d3b796a50e6264c2a9f055cdf7f9a282e188c9eea1fd21b087f4164c4a17f2d2328fe0b0694c149eeb17692b12b87815ca1a15f87b67bd41634914d94f232cbaf0fa259fc5d2580223c57633016c037c5a142df52c37bcbcbdee716707aeadfe3aa6bf7873f77162bc2a382897f8 (by decide +kernel)))))
        (@joinOK 113 114 116
          (@joinOK 113 113 114
            (singleOK 113 (testTri_ok 226 461 65 0xdcf2c37dd275a54a3a1a41c5a2e6bbe72314e46e95d20cc1f68161e0e83e4b8f2c457abe2177dea77d1d11d9a7c5d1c34d44f02c0e25ee69f95de5f9e22db6fc03d9dded46b547fca50b9050f8b5750ef17f520ece48e7c89a7fe142c2a1af789bcc9f006b545053acaf3be7d55b02c07b4f49b697e59769c873ebe4f11106a71334267725f524aec1e432d1175d4b1c3a950e582aa06872af2377f1b6eedb66b9f061dae77e45e10c18da9c0fd6a2dd2d71b6081b50ac062dfa81d8b63309bb6adbac6e8676fd163cefc98c73946efc26f1089b26616ab2c0ddd45c9a994321ee310c7a13938168ae7fc34b9efdf78d44e89277a34d5aa3ef78 (by decide +kernel)))
            (singleOK 114 (testTri_ok 228 227 61 0x10970fe63363afcf1dafcb6c82dacd3f598e8313caae75b6011729ab6755791cfff603f6d15ee78d1dc2643d36176ff66e27c945002275ebec350f9202fe24c16bb6f69265a09be0293f0986b27cb0a10143e193d1e00876b00f198b89a912d06893c2955c59948f51a0f9351042b9dc8cdeaddc913400147f06176146114a5918ba0f439a5027dff2bbf5ffeb4d89d968633967ebf4b38af48814177d30d1b5dc025b12fcdb125b43c1118e1d3639ce5d466c43dd6e8dda246085db9a892c77940d0814ab9e61a59d4f10a2d4032652f36184aca846ae482449487f17efc4c (by decide +kernel))))
          (@joinOK 115 115 116
            (singleOK 115 (testTri_ok 230 1051 70 0xcd8841593e67505cb7140c25a861d5cea06b6c605e2e4429682243277483aaa3d93389113348fa4b1c60484a22496764a1101bd770e8d78a343688febd4803dbe5a2bd37ddc39125ea69e9439e67900903a511137fa4be7123b19f6e13119b4015a699428d416c58eb22ed93694699ce122ea24916da59504b754a6528c84dc47d4255c9c74ea2a8ab4604a42749f9705cb44ad41b2bcfbedc39b7c6e91d67fbb7ed21face14162a21534448d8cc704e82f87f70d24463cb2c73b3205be785ce0d4b0ea2bc8f9d36043f0d90b45ad695bd87bb9f971fa5ebcc65b919e721914063fe39a880a0c926046ab8476c1e826d8d4ecb2aba54f057839416938a2b201d94472d4a6d628f914bd1060464453cd3e5d1c5f0b618175dc1379e21b1b68a2a7 (by decide +kernel)))
            (singleOK 116 (testTri_ok 232 883 69 0x55198f9956555110df6caafe2372327f10b60e0a33d2f1bbf842722c5baf78bffb1be181ca7115c199fb03de618c1185f11b097701f5edb0dc93f464292854e7d0cb51f2874229e8bf49bff21bfff21304287764763a19f21fe11b7183673c8947dade12f7ee64e926e6fbe1d4edba28b260f0c7e355b9a81de6e0b98998e8363e4cf9ea9cee78bb2115eab74c7c00d0bfead4586cfedffab210a9dd494de29099751cf1fab2df497186e076e29845652b23d4bde639390385fb345bdb825a81d25d64d2680a10787f90911a6bf240187efef12e80efb3f7c9dd5250f91cdb290f118bd1484f1ef7117c2172e17fc0a1656360c31b16ebd7a51b1b27b59d59a9c48343e2c6f1200a1777d957707fa4492f6f237a0194cd02c2d4f24d (by decide +kernel))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem blk117to153 : SpanOK 117 153 :=
  (@joinOK 117 135 153
    (@joinOK 117 126 135
      (@joinOK 117 121 126
        (@joinOK 117 119 121
          (@joinOK 117 118 119
            (@joinOK 117 117 118
              (singleOK 117 (testTri_ok 234 853 69 0x43b51ed64f8224f99342567c7fc809274715250d31183497fab127c7f0f282a1a1d33925905ea7b9cd2602aab378a890ed8993a38371cb717587e7d08210253ab0f5e846ef62f667597a5b2f55d4074bcb3e4b4d87649b9acac9fe2cdce8284ba1a161b3fbb8dc4b16c901c11231ce9b7cc16c948d456840c1b5aec505dbf83cee4bef461e0fa4c04d183f24e6d9660c2fa504e91ef0c809d894eaed778a2f76e41bee848807461b6a6cf5745d092cb89af92635681873378ac598e4a81bcf5474362fe2455055a3c4615f6ef4f796f1fd580039f18d78620ad9eabf8fde7bc2c70026b7ef85bebe640d4e1beca3e7a6b5fba90da423fa5665f9f94cb9300739d91e998d9bde997e44ca67f506a06532d1db9514c00703d67c72a0557 (by decide +kernel)))
              (singleOK 118 (testTri_ok 236 1699 73 0x111cbab26bb84ab8e0283c9d00d7a46feb546ab0812e42df3b34fa7dbde453d30712773b9914a75aa11f76229c7a9f062d9ab489c0839d5f19701acb51719332ec9af99a82cb2e4fd0fa1aa8974e1c857e09acfb196301059682708a0497c074897418a40b80f4f75523190b89b18efb32c97294a5c734536acc39cbfd76c6e11d36829b140a9ef4861f2f6206330221c133aaf1795acc17eff27441ceb7ee399cbe246d50254d98185cb5e9814393bd726d339f4add334f0235f2d8619ed8fc4b5994c35a83dd63c4e887d7db9af3bab994b959abcdd0434246d63f0cac53b872e970599a4eee76b820cf55d02b9ed20ead0ab4f4a0bfa105e9b294cfd2dab16b9e23d113c2d9f84e1488145645f1d8618de7ee2b81caa21c21e27df7900d69b2f404788fd9f16dc8a61046a2d3310cc152c7bf2c6558363674d1344e (by decide +kernel))))
            (singleOK 119 (testTri_ok 238 19 47 0x19ab0b4037ed1632785fa33b94bfbcb618d01a506de587948035a9460122de2cecc5b9b406f30505b4d2ea1bba53d988dba60f08eec244bf5e137fc5f0b62c098cb607e401ccda5264a39955544a40b58a6994cca4442ff6ad210632e193038f2e10386fdf48e668cd8e023c2a7be81011faf1e5178ade39fdbf21958c127 (by decide +kernel))))
          (@joinOK 120 120 121
            (singleOK 120 (testTri_ok 240 1039 70 0x17d163848f7fb257b58604e975b9a511150a72d3ad16afecbc9971961b65de9a6ed34439c72fb5b02802c82a8a082ddd0d50ed71cb791608e58c93c1ef8e730dcb90a657745344874b0a9e2503fa77530fe63bb6bfe0e6f22ea968ddcd443e469ef8b15fa2cdae4d44201d6f4825bcd7de94a5592b710334a82958690e598d6a8899fe8a692924f8fd396eb8a4efb6b731fb98703953a9be1c11bf3da57a703c80f32f2340cfc6b8e36d420de6589cc3b305e14ab451a4c01c469cd21cf3e5a5ebbba05b43824e9ab7854d814d5283b4bf58dd02c1108ffc2ebb017ecf31c8e2b40b5f6edf5a49914f5ca7bfcf678c68d0f1d54243836d078ac0870d839d7097436fc51d5068f4e9880c8cddd373e373560a2b63dc358645deec90f550d698e56b42367e5b14022668cc533bb9 (by decide +kernel)))
            (singleOK 121 (testTri_ok 242 337 63 0x73919eca28ee27fcdb49bae2fe45523cedff1d3e99880659ee054f7f218e0355dd2c044ae2254e7dc96e98202f16d5c28036767b967d364f510aaebcc956e4eb7146da213dd4eac741619ce512d8893d25a7d2573e9d061b82d280e3849707c1c699d1d3a2aa6e01a0ca189dac3f84c3abb1979d77e8a5b045b9d5e1e6d80acb008056dd9a1478c7fe69ed4eb0a1c69a2d4f3f61e3ead63273d6ffdedb8d70793bcc6ba0c64a6be50f6cd5e0207080fd183ca2f0fcd7f3ebc51fd555ac9fe7e84398db03aa4beb37712bf8e0cd2078e6e224bab5c29b7a1d7f537a235d2207a81a24948c95439d13243167e1f525456f71c8c5a8f5f221bd9fde83e7ab5b (by decide +kernel)))))
        (@joinOK 122 124 126
          (@joinOK 122 123 124
            (@joinOK 122 122 123
              (singleOK 122 (testTri_ok 244 2441 75 0x1b490d76dc368c740b488e98c5fde0a6a0f98138475189ffb5d38b64a2c6bb0e4a6836c1b34aa86be40d7c5a7e5799deb9dbbf779f937365a8b08159351e447d1cdde6a5266b149344b8157a6a90f5cf8100b1769cd8ee1b738c79f061aae3e33c3031f9407bd5807176fedb732001438f71f1fe5192a8f732a8fe4feab893ff9e0957a9a3b946e9683105034c207573b292af362511ca9e6ee0b99f13907128bd54f111865ce01fa0af78eae6d086e7157d8450d5cf0eb1d88d5f5c8316f4a15270de5762231ec1da01127ef13639efcec22bb8d785688e9d4d406505f49558669eb576486df921c0ff9cbcb34c43d4bfcfe1333c6a18a28fefec927c0f1a9d0dc04d6b682d47585975f7f1bc9aff7c17ecb6cba1b6def6b47e7c20b72851a051047fba564a8e9fffbd2549f32e430b96cddaf93ad94096b9a20dfd90b71a95ed2d37187435b4c297cbcc8abdab9730b36c008e7486ce3 (by decide +kernel)))
              (singleOK 123 (testTri_ok 246 2393 75 0x1fc2cbe8791b23d34e653928db61de901e656732efeacc50b69211c5c6dfac2e8d98fc00062fdb7ed9fbfe4c6a95c2e79bb75df1229ec921a76818f4f7782f8ad88d1a4fec309a301b91b477d77fd1279abdc6dec4f760568e675523dc065f89201561c223f0da37dbcfda571206f775bb5c3268b25574124d13da9671eff644abd4de4588ff01c4bc1115b084ea5fbb540105af2d2be6672f35b3d0ec2d7b7e2785d267162a730afc1bda1ac4cf121deff74d263209e1c62b1721e97fce781963ff2ac276baeacb1d55ee5fd68db5afea89ed69de49d7bf453d89ca42eead407015eee87e1cbc8b5fa4870652eb396af67d5d6590fa50341d7a0de0d0c1fbe5d2a7978a5ff86b35e8c75abd996338913720613949a7fd6b0526daf04b3ce3e73c969c2ed6b395ff491e5d64a36824fa0a0c1eb8c4fb1da8c29277668fd39815597f89e742d5650c326454df5ffdbbc03451f282a9227cf64b5 (by decide +kernel))))
            (singleOK 124 (testTri_ok 248 67 54 0xeef4425c1899c15302a2bc3e42f470af31985097ea35baf246c24eedcbc3218119c9b503f696b767d273dc194a47cff958e4048fdac085a1f21bbb1c21e8cd6f0198f80d1f431852707e8da2813eb45cf3ce8d19f28495c21390abee24b40df2519ef5165ea07e8f2a0b92d481d6dd82c6c0df3306b0aed38be3caf6d62ff9d4c483cfe9f56b847b6ac442bb53c06100db06697622d61bab6b6a825c26b009b30bcfafe99d6fd32cf05fcd921608c918b9437f031a4e2c4800978a8c (by decide +kernel))))
          (@joinOK 125 125 126
            (singleOK 125 (testTri_ok 250 947 70 0x9c6b74e1593a5c0b5e85b6bb67d262c7180d34ad6ea22be1779c34d9b761bf87323b3aaddd9fc5aab60523b409df62e41feb7041aacf0a25fc5741cfb5cb047450f770fe81907e3389757647f6dce1a0fcb7a712044b190db5e82247161c18d9dd6151665a57a7b99a7ab3385f038304c5bb3e5176a7ffbc9baa333df42217606b27237af93d0f968a5fcbacb398b8e6129e9256429289ba8f1c88c152f1c36fb18f6359f63d3966e4b90583fdf0c794d3f9010d8762d1d599abb12d47f6aec2ef448e505281e2f44a1b52aff9a6c4a98e7669338b4c35f7eba58085596a457ab127f0b2e290c1d1c192c8f18351c278e3d9f7f7c365f97c62806bcd9e5c2ac4b08689bdeb29a87616de7629db4a196356f39c99d95b776a749d3b7f253070bd90456c6c9f64e02fc461517910e91381a771b139af (by decide +kernel)))
            (singleOK 126 (testTri_ok 252 149 59 0x787ba8440aed480575a9305a55977a32f9dfb8fed720b73b9e72b93d4fcd973c9f0cf3bbb767562fe66f5f0ba8e6cdd67c9419c34f0115552f5e69cd6d99636f7dda0cacc816e5e6ae107fc01ee9f5603f3d13ece41d3a4d6c70166fc1c5e5876f675daba8f57e24e04cc70ef7421e689b4cbd6252402007cb27dee88a70825b488be82474453c56aef401516d81b7d89ea1fbc402a374897cad066189e371088aed79febd4457c5bdbb4c72315f745117c57ea0ae052f09e5ea60ef34809e35d2fa03f2b2b0a2565546d9cd91646531dc63a46ebdb425b9cbe2a863d24e085bc164175 (by decide +kernel))))))
      (@joinOK 127 131 135
        (@joinOK 127 129 131
          (@joinOK 127 128 129
            (@joinOK 127 127 128
              (singleOK 127 (testTri_ok 254 2473 75 0x498e9b31381952e0c0f4b8144243a92cf85708a6cadbc300f7a272ebd3598c5db6d06b71a42967131cdfda38b9ce1f6abdb96e9a7c57c439b502dae26f80837b40ff0377fbc38f88e91cc3956fc19aa1b8b87b332942e0c667c924d85083d183ed79e8b018dd6a674d18af23cb56ebb2b8659ea162c6a42fa6b1523f8b9cd6159c00f0896b262c18f5ebbffda5925432c0e12b07df5ec26e48076bd6dffe9b7c177e4f633b0342b41bbf01dd5f9d47dcc1a8e98c7a29041f9b5fe2c100e1dbdc93ab617856f6470559d739fad79b56e3e491991643d18799efe968a2b4b7ac26256b1a75839a7c4015616b3fc7bc2c0ba0bdcb86e3f993bec2eb475718f2a94650925947de1bd7ca6c142b200684e5ca02a4859e6401bcdcf130b68f78b2f468dca1e0e33a626101d266216ce928ed7bb9ca6ac1b7ba1e3faea905c5303424898a702d3f9dc53da8921f5fd35d3488af2d6187cc32d53e4d36b88d0187b8db2ad675ce0c6db6 (by decide +kernel)))
              (singleOK 128 (testTri_ok 256 89 56 0x2103b174f85a2b61f69c150e03da60e683775ef99a7ac2630db743869db48e7f474162ecb86b181fc6bccfbfa8940df653dd84f54b0d883547a06ee501e5e21635f113cdfe8fb7f31ba78822016a47245ea64e2bc5e60fc8b7a84da1f7e46320772d7d52d432dfb8bd3dd357b1970a3fb6f73442cf83f5c2c3e58fe7597c7715c8b9e9dd309e820743ef6865cc85d63dde6cbfd5f6812ed67b1baa6f81148738eb13272c450b302b7cc1be6f586a0300755ef5e4271cf68f9161da261de7b0922313a54e52f7d7ea1a8dc49a8e1c328 (by decide +kernel))))
            (singleOK 129 (testTri_ok 258 6571 81 0x7f2de19810072ac519da9f39053b418d6a3dd5a3b83a527ef2989b7c8778a304e95e50c1a09eefbddb3657f2761ba39686cd4b876edf9f8b3d2eec7c8e9d65fa388542bf0d4640cbc9fa4e4393415c58883e0f1cd73cd8e158b6d40b37228fbb5ea8c35e89ae9669225d2ca27500308704929fb1b968e8e04494f3dffe4c8fd89b3d4916d5fc6b889713ffbbf946d52f334cb1f38e0a0c9ece5f971699c4ead0b8834cb2e9f6a1ca20f2b2fbf5a4619a90f80bba4a526991d337be8c13f42002dc54987cf8871d324a05f0c931f00e29b90d51064f27682dd2477213c62646b025934fa6d8457d1d91f63a6fda19928119cd3a8b31ca067266b4400b21271c89845470acb2be5306cf46830ae6608f86a144bc309bd4f9441301b0ba0f766cbdcd7e8990a14233f04688ec36c284a31ae02b571f12ada859083560ff4864e6d888a03e60af219a76ab9fc3a8a4370271c9bcca798b966731c50bdd7cbcc15d45769ca032338fb3cca3af43051929ff79fcb16a5f46a8252b9d7343b84218172f959491aff7c2b528db6b518b593ba4b194d89296fdeed9ec08 (by decide +kernel))))
          (@joinOK 130 130 131
            (singleOK 130 (testTri_ok 260 4153 78 0x285c6e75837ff8be38b603c3cd861d0d52b5353a5da1642edf9421bcc7a16a54324e3506788804ab073d62253c815640fda15450cf5ddee5e0322a9028fefa3e5874f92f9c846a4b1c9663aa14c7ad0d8d792b7d66acba2aee75bb8e2a78ac223e379666791340adfbd76143d9708d978793cd0a3a47b01060c1b96a4fb888c2330a7b2992e584333c79a8185173a4b9c0199a29f232a9cf5c8707749f5441c4a5e76e973bf898b6a09f0aa70bc60a210596e1177f5aacb2e7fcf278116d19f757ebf660d92ae03545ad0ed51760bc6c5f0239ab519fd3c93ef2964da490dd6923eacd86c738c8eff4de225e7b70b0ff0aa3257171720449f5ead141b306c1bbefabcbc8c7f6759bdc8b23b57ebb5672d4c699edd31e4929196b9d91c3476ad6f8d303b201d2823678ecbe0f44ff8f04b43513f062d69353b3393d1e2919cbaf1f49748e960a144aec4f40d7a11490487d67b3de8d61383179ed7bce7c21e543f7edc02983203a6665f6345a2071f60f6247da99ed31ef045c2e89005050a91742aab795dc6fe (by decide +kernel)))
            (singleOK 131 (testTri_ok 262 13 45 0x1c7b6aeabe14579346224dd2a60110ed9fe3334b4e30fb4d8a0ae8ff3ae7cd10140b690fae23f370a306c570f6bfb91ddafa6248227e3a88250dd5293a469bf8a175d91d3faffcc528366fdbdfcf299f4e2f9950ac8f68d8b7efc292e9c13dd94b078f5a7c98de5a73aa15fece2c693decc576381a5f6361e5f (by decide +kernel)))))
        (@joinOK 132 133 135
          (@joinOK 132 132 133
            (singleOK 132 (testTri_ok 264 71 55 0x37da4660e43a3fe839d7f5981297bcd506332ed653819d3022d8453b2b01402ac6afaa5861a7bf1224192d3ffea078304794c042f77add65dd47c929b78a31114589c2636980f54dda452e20b656761c782d14ac635c911855c097b715bcd1b40e1b258388bde29a39b56262fe2d9b597e0975cf494d9f5bb1c122d06d748a91935b1af48b40163a5eb80a439be1724b323c2a0a750eca433e02ded628d7d667626c1721b9945843acc4dba24d80e644b3e3f2bb11cfa0b148b9b5d772bc6aca08d7625b5d412cbf5539c7 (by decide +kernel)))
            (singleOK 133 (testTri_ok 266 23 48 0x52c3a22c5d290e7b031de8e71d5c8b017a7176d186d3c2ec10f4fcbec2bfbfd1f1320eeb825bd784e7e05f7a2684f3aef31297991fe7e252f3093bc99edbbbc7f570bec9d22a695ac0e2017aa92a616a3ebd55e377483c8e2863221f791485ff9e9d7520c0737b17b338b1e89773997d99ebed102bd2bca33eb97a9e5e10c709d6dd684cd72b160467da42864cd6d1708b3ab4b15813a (by decide +kernel))))
          (@joinOK 134 134 135
            (singleOK 134 (testTri_ok 268 647 68 0x27107a8940b5840ffeb6322fae1628e06de15b0b2c7ca30ba3fe44a8b04bbfea7097ec2758226993558d6d0767f48307f8541e4c3a898769514f60005d7acde900ce2ce3408a0250a5a4043530fccdbd0ae747e3dbc820ce6b95ef5057aa7df4d53cec9b5b4b11b8efa64b4d559db6c564577b25a05aa0f53210f6d43127c0ad3b8b18644e7e7ff59efb4be90cedd33eaa6141cc16c1e9c769e26023894abd32f0bd3f3fe5734e302b9e49d088271e77bfb48e601a395ad17f24f8c66a600a06b573e85be9c9b672df4c8bf03ab6d1c5111b7367b3506dd5c2b7f2b2e4cc71506929add6007bb42b437205e1f9d21a5d48cdacc9ed7856c91f24b90295efbd971e72c78fea9e1e615453cfecfe6ea0bd93972d755a8365c221b128fdc3b0c919125c660a92f1334eeaaa3377149fdfba7f96f72ac4cc9f99f9 (by decide +kernel)))
            (singleOK 135 (testTri_ok 270 4019 78 0x7ad078b9b675541a5c814794d82af8ed5cba84e2c4256d587f0867c4e5a3b2c43e3084ab0416143bbf50595ef3026b81cceb92c1c9739498f021f206e1c62033efaf9348445602966053388af3aeb2bad4a246a9d6d693d91ef17729ab589afa97a491d74dd8efd07cb161e1c24d9cd6ee72935cb86d4b7dc44d90a2b9ff066175e7615a944e26ff9ece585e70ec6a1f03f2e228f652297620f0c7de0589ea6de41ff223d33fabb84bfa0c99bc0cd6c0a82945fe60509bc5c80e88435fe4597f9dbbd95e15f9d4dff072e3c7690f152816ded899e56c170844f06ee923d7f33256f450c3fe778c4535c07aceaf2fd494cce648781e051395563d80b9bacfcee86dfeafb74c98401141202d21fc9babe3023a48b61993ef616813e153da2e98d674c1606ae82f0a84acd39c824471714cde75627a3d79da15644d792fe5cd87c9a55f2a40c3acdd884d196fcda09f40547fcbdfd7476e336c7e744b0c9c13508331696efd00ce8f950fbbd9d8f02be15bb822c89badc5cf602d5ef2dc871917199c58f76ee37ca4b755dc7bb37e1d51df48462b93 (by decide +kernel)))))))
    (@joinOK 136 144 153
      (@joinOK 136 140 144
        (@joinOK 136 138 140
          (@joinOK 136 137 138
            (@joinOK 136 136 137
              (singleOK 136 (testTri_ok 272 1373 72 0xbc5c0b76f43ad606d7cb2ccdf103c64c87fccf70e0a3c4ed1365612cfa59d193dc4e8d20a911c3b516f383f94d44b40ff4563d990b4d6be5171fba812ad2acbc7fe3e39ee156ab29cdf0a03d7a0a9df0b249fb3fe16fc0cdc89a63a0047afa3fb92385a09433398f63f50f951dc8cabc55182ef1715a6349c5d9690dc6afb7987218244cb944ae800662364caf9b7e08ee7de16fc10be15572d9a6cd5d81284c03ea63462413f706900fcb90715f76ff2b60d6f94038cf57dd41eb2f026b1a0849754d7537a6c15ae3d071c2309ce24f79cb6b26cbca644bbefb94be4719897ae26d16494f0c116705f5ceec3320458ad6ef25655bf57fb599de8a135f65147af6ef4c1a2688622a6b9e22afb33fe0d626b07835e6bde57d4c53cd5f5d21a93c75692f80f3a2abd98e0e2e257214dab46d78606bcfbb61ca0067ce177abeadaf936cddfe706fb808f21a5265548bc65805eefa0f994839e5caa52c87d56be699bda1 (by decide +kernel)))
              (singleOK 137 (testTri_ok 274 2017 74 0xa4a6340f700d02be774dbf9a536901861c8351707f5c0005f28258d3773ce484eda7b0443229856503b3f8288ba87291693d35231d0def6bdaea1744d76ba89bd6e50f7b16d935ff63053c4833d3ed3d792996a5857585d48136d7811346b1f4ed9bd0ef96d434e63ee0f09521dbbe791a6a2ebdb275ec3accadca5f865a75294333c309cc30bd62c7f2d09680a77ff340e5d69f39a86190f2b423cd7eb795f9178b46455e246c338d19c2388e78b0ea01e050189722429ce9bf8eaa3b52b75ec83e4b55d6c627379a24147973ea7fc56cfcd08424166338a223c2126dc0c291c08fed4fe64c07ca38265e5a4245f165a612efd7d6fc88baf2a2ef75089be8f211d0d7c027ab4308e4a5fd4f4d552d482cb2790843c54f508d8105884fe58c8e7383372163f88546781547c947c5f12fd5b434dd2e2abe334a8e2f796f1d08b271f7365e31429dcd5639dd0d55f448fc4abf218c4ae4144b8054f409afc12cf7c73d2e52d66ab6845abf565c5738ff177c03b3c172239694 (by decide +kernel))))
            (singleOK 138 (testTri_ok 276 3697 78 0x5df3f7998cb67054028dc0c35897850da0f95f921e5654e229f35df9b75c6d0b9bf822585abda8e3f06d0be222267dcd581e701a9574dbffb29d53dd4fc5fb9f6367acd50cbf1f02b11e23a4bc5fa7d884b8af40f931e006655bb469d9c4db15d592183ad34a17c73bc831df12ffb985649fad7e964ee581b29fc90de40aa8ed40a0ceccc1b09bfa3e7732d27cdad43bd0a6caaa69620c128b86f90ad9602ac9b98df164ebf720233df8786d9816b8f299a93113d3312923f9ed99a6bb84ad1a92f5e7e7210db0774613c9d53fa0667fc7d25dc3e80bbfcc9ce57b593b1505a02ead481209cb9a4ebcbe039038ca48c47538325a6df65ea9738d17f92ae8fa0789da69aacfbd171dbc534e1a1f8f48c1b4dc29b94d1112421a5c93b556be7e4bf256b654a60141a95ee476b2e3c212e8af7873cbb0b7630bae46256e29af295b7a2842b7e301fb7990382156022b6a9010f637d59bdbf8acbabdb3ded3e84514181f9c3f98a9bc89b7d57f88dc109af2138a012394af14fd19b87559e0efc6953b6996065cad5ab301e95de3412fb3fa43ed45f759f3de2b53 (by decide +kernel))))
          (@joinOK 139 139 140
            (singleOK 139 (testTri_ok 278 547 67 0x9057930541000862642b104b5ad886bccae024bf293378044f2452e6425e523d5dd13f52bfba6750e36807f32a146837f081d435a991d4b84da52fee5a70bcc2cba4e7f3b29d1d95d1b0299cc80a3e2a60a17794b947ec0222f032fe4da546f1d0d6fe16290310d7317d4146cacbb7e43b73d56f14b67409fc8c54f606b9f97fef285e41ec0fe5f00f32330951c53e5834d4dad729daf7cb5b209dfb67c719e61bbdf41a25155ea9d335535bf2743af028b80dcad52038eb926a8eb8a91acac154bbd348abf36f541abf086e791baaba3f4587d81ab4f57248c1e59bf466c7767668eb9bb8d4f26a86edc866749a84636705809cae2c7a7947fa6b2add87311d3f09ceb00b37eabff3780ef738b70e4fadf498828ff0831b1223b7db94840907a815daa6fe4c5eea01471691cabff5e259c9cbbc930cb96661e4c168 (by decide +kernel)))
            (singleOK 140 (testTri_ok 280 59 54 0x2dfc69f7a2bac769d389134459ee1778aad92f1e6c53fc948a543167a330f5f1c1d2960a68b30799e0c3ce0a606d271d566835b6fd7e2959ae9ae7b1d8b866e244ab541c03c1bc0d34b61e0123782641da4c2c15332e1270354c35db02a56260212d42be73a2c872be69f7a9035dc88e1e98ecdbaec02ec5a2ba13382a5d8d6b0a55fd4cf2176fb732e04871cbc1a89f27edac4b56fda87f6134631b4379e1be8e5470efe12c87211e888bb78697caac888dd54d79dc2c105e94d5c495554135a547d54e05eeedf4520d82c15d4 (by decide +kernel)))))
        (@joinOK 141 142 144
          (@joinOK 141 141 142
            (singleOK 141 (testTri_ok 282 2731 76 0x9d0e7e5586ed1d65de7b0cf4d782e96420206c80772eff41f01bb6bdf85db4af4ea6e9753efc09a75cf233e6c0b450d8cc272e17f73b033f44c77bcf6285f206c85cccc307af86bf79d896d0ecd62c9065b4d973d77f463565f177e30dccdd4a34dff69d453a743ca11a55d59fc5496ef2c527d66ec8c885ab851fe9a4f2d9abb9fa4b755fb7056e7292bd8e8a11f5ad26552b44a20b86d134a47f5b0b4850319ca40f9e17137cad495b2b3f3033abf775547981a1f9efe4ff44929ac7d93981d3ebe83cf2c562d900950d72bd2072d46c65b3ecdd82a71f9327fa2145043cc7077402ac1663bf3f92db0aabf25c4605ab88c97f4b3d06475f48e5201962b8f897a26c8ff91fab770be8208782257b766da4dc550e7c78f54dfa2e5d31542e66505864483d53c9488988390f25ab007afd54d2a9f0fb7e43227f6ac8acd11a789eba64026e859e024a74859cc74575819a45a10278ede140686f1d1166f663389b3df98afb25b372d2c0b341d0c20e3fada9244bc99d9005804548a534a330e29e2fc03ccef6fcfb9050eb9d9bc66a431d9f (by decide +kernel)))
            (singleOK 142 (testTri_ok 284 283 63 0xd19b299262647e5fd01a07f6a23dad8b549b6fd14d324efae9abacfad9f5b272ac212771cf71857a9202ecc0ee3a6c61a24986b0a0b83c49983411d173b18cdf498f6c3f10bb71531a9c706bb4ed224ec1daa5e25de82261789de480dcb452febd2590dc68c8f243a2ab35ea9804d758326c0e345c5a38bc27ce30265ea0e6d2ca4e404254822612c985482fc63d11461fa548440d03a68d56ff92bffbdf066d1f63b4cfa98472ab76ffab1ca6fdc8f24272e8d283871fff6b9bbe0d4c68029c6d3c9af679fd6fae0011d6bc114ec648621c8afb0d38d059fc3a16b1745c4b100790137bff97f78516bcef71528ccf6738794f62cf55b5903935455e320a263ef4300164f0e990fdd448c4b9214a9bc091a5cf8b5883181a9986664b12f6f56764 (by decide +kernel))))
          (@joinOK 143 143 144
            (singleOK 143 (testTri_ok 286 2131 75 0x4ffda08177d0491a7166f0cd250e011a22d5653dd956a57734feec57a0839baa64f5c8403c315b2043126ca779fcd09dcdeed9eeb48b375ae68bf35a459ccfebb764f9d95c681a5e0ce072bedc8d91648f29532d752631cc346b2500fcd06af52e63bb3aa827bf075d0a3fea0873e50fe7d11ceb0f0ad0394a814e877a4995fdc6e6d1f90f32037c0b1c0211c3210db887a6d5e57be4def7045b979910eae2f962c90103f42bfcfd6940c8857f7e629b7c3d017bb9914d52a6284ef59c574f3d7ed07be0570a25e3430908d25d521c66e2cf6d6159bd9a184549143d34d21ee26d50b8c216d51d367a1b59ae5b9b239c52e379f46f1c249d35d92a6276aa79d88726e7fa8c830ac4ac151ec806448badb767a43bf29140082912dd05fb9fbf75561765565102bccb6ddf15e3f9ddcc6a98f90a1b8cffa4c6970c6e1ac4d72801ad836f1eaaf68eb029ab9950083e2b9ddb9fe25f5d69ed3944401ad352b7c2dbcf1c8bae4c08893e477995cfd5856420f1faaf1fb25e4bf8cb2d0e981f7643e65ea11d28256ef64ed7edba6 (by decide +kernel)))
            (singleOK 144 (testTri_ok 288 2099 75 0x32bd71fdacc2c92171aa1dc18654cfe21375142f4afe8afb8b64eb363f5002ef5a6d899a70f88f7c22e7c41aa5857d0e61b19fe25a9aed4ef4910e6c59b44e6909a4104b6b8c2283d7122a8e54abe3e54daa7fe3a16ac1ad30f918ac8a6c7438d3695d6199547baa3b66c99c6a086c969c80a4c37d34beac99ef9ace082aeda96c45a3c0b0ebf586fb8bb9e9a98eb1b813374fee260931cb678948a3df5c96fbb009a3c3e75e4e516f01ac9f5da1eee039dcd604683d431a867abddb8bc30f8f6ddd8b34149040aee2734bba78ea0eaaf0772f7de52d723fca2e59b736ba22fb4cfef74fd4eefe33dd8f8d887578159edd31e3296e2055d6e758ba0bacbd11d44aaeded4c2cd04ac0b9603c9029c0556bc70cf64b164ed1b7abc84ba949675a8b6f4ddd497ff7e5cee2920d8657297e3c5a74a6c288db3a7d0d23a546a8ec2e97ba073658905aabf2992367f63a56f73a599ec84102df2f0d2ecb7c484f3e7a1b3b36cd29a46bc56df45236cbe0f06aee48c2dbc61bb33b5f379bf9558478c91393bfad996c43881e667ff88ff8 (by decide +kernel))))))
      (@joinOK 145 149 153
        (@joinOK 145 147 149
          (@joinOK 145 146 147
            (@joinOK 145 145 146
              (singleOK 145 (testTri_ok 290 1699 74 0xdd57b763fc724b84b348bf54851bddbed81f98e8361b6271922cf9133035d09d91c42911e4eca7cfe85ea4ee4897525fcf3078b1520826c56901d9d02692150c38eaf06256d887d3c6cde901cc0cc26820560f4603fc07264dce2fe9c439a7c98ca80a1f7a9e033e93ec093189c7a77e51c2d04994ba6ee3e13b64ee84a37a5d731876d9e2cd853f7110311aacc195982d35f402823694d87ac2cd0682bef44b374542b7b31b9325d51eb43d024564e8dd2d41fb4afa44244f76dea75edcbd4373c68c520464be2f87ce83586c949b95dcd28df9a884e26ea2e81b7640f9e1f12718dbd9a1993fc37fed4e87e45b6b2b4bf6fd7111672c970647e3a5b63e041c31cc4c5bc562808f1fc7b748a810d8d1cb62a491dbf895bfd96368238c359d8aa41de7ba0f61d5dec1fa0061e34dad7101cebc6aa5150d4fa59ec8da8f2ca26703b5af78f1fa018df595a010deccc9808f43650e779299f068975a6dbe8807a166642e03dba661029657413dc99ccb52669021098e7166d7ca2f1d33af9f7ad0ba57607387 (by decide +kernel)))
              (singleOK 146 (testTri_ok 292 2683 76 0x17d5600af1d1f14e9773dffc246a1a9f3db7e76d3cf57be452975d39177881c0be0d029394b189e66e65d0dc02a04406296053b94784103595a668180c341d47762a191b6abe45d93530e2347d167950a35729c2881f8823658efd15de28300913979de6a303afd78cec6fb3d4927fdef0e2fccdbd6d4c00be4251899ce021e17117d4508499ee58a58c3205b12a8deb02a028ae7946ffc0e90ad624329abafe1e4bafc0bbef0a388a9bcf9a7cdd3ade38734a2d3c516856189d749df13b31c88d7660915c1e03379afee90bf0bd03f2ec693103fc2172647fcbd91770cfaeada0adaf24a35a269237e28cf44deec5ac7911cfb44cae74a3eefd0d7a80874100b1a64cf9a8ed935c85c5ecd3b345c7addc7eeff4a70ab489a9a22218f378f57fa94f3c89401ecef861288b55fafeae62aad41ccd73f80900b04c8cab6f89e2b010527c3ce1828ca07d54137218a8e4609178f517708524e18bea7748867d7d4cd8d676c94525ac52fe5cc0fc27d9fd78940c6e23c51a84afeb7b923152493224c58c5c4cf83d5a967cceedd8f1c4baed83089e774f6f6742709a408c705ab748 (by decide +kernel))))
            (singleOK 147 (testTri_ok 294 919 70 0x1b1fad52e9113b8d6eea47b8bbec9541f246d23cc14c34ebd1d80dc2ff36023b7fdc3632e23364dc757c343bff6a88866be5d4dab6dbfbe410418dfd1326cc4ef4798de1d0f3aa86f310114facfc2df4e1a353d775d0a758b23ff16c56c208925b7384c27deb3e684c80603a3c87974152c17415024b90d0cf554f4e0772e72d4a7529c13e3ba4ca12b95cd06ed31f90e74e8caa4de08fcda10d4be939cc09c4f9663c66b1e6edc6217dfd5ded7fe538a9e44afe64de2faea2e74a4836565136975eac227549f5c91d7d7d5da472e06ae76bc4d09a2b314eb04fe5e4646f0a41a4d967ceb603a5b213cf0d11033a1e588ca088ce44b473432a77ac796429d39816a91b18206c2565e6b8aec5094abea0d1f8f742f9b4df293de20a6868332ed3f8737d217fc0a9577de24707ea113b165d7a7300a0632d660fdb76c6713745ceeb4ef9af9ec19162a365cbbe67b90079d34bce205e5e7fd01614871146b6da0a998375a324ee45af05fe (by decide +kernel))))
          (@joinOK 148 148 149
            (singleOK 148 (testTri_ok 296 601 68 0xdb082ad45adc01fddb2ab0c46cbd7cf312f2ea1b888b6e9f8873885b3a2f062223e2b09d44ae9af3678aeec313e6020671ba271402c325a38cbad0a7ca8d0e487d1ff7696310d54827fd31649f94700831fb97e88b7a6f7ddd3b08716854ccc4bb7594f38c7d11ee13af97f9b01ffa0f481dd8081db187a2049eede6a9f8d89db7ac7b9e27112462a43f81c14427c1e1da18277f9013adf9d18e7724d380c625ab0b7c19d115929515fde43a876b59e9b4a3985f9413235d1bdfa69816322e7f827c6814a254a75907c1dcb82040d235ee4a421660b5e43f5f92f6cedec7ba8d02fd1826d5748df2f01ad4dae540e3301729bdf98d10f0b700efeee4a925d8bf417c157b4018c92a649e3434ebd0e149afc2b52e8bcd14a395ab5157c1b4b5f527e81428a1ad85ce149c9d9af7de66fb82a74ecf05ffdbc25c9fae2f557b2c877fb2bac2efaddceed38b545e748109a917bdffa6ff0 (by decide +kernel)))
            (singleOK 149 (testTri_ok 298 811 69 0x368392e2f35e4491c03d0d88ffb35926cd26008f2dc7fa9fcddfffc5f6fa26fcd55815a4b3cbfafe36736b1a007894f318d7e955ff16ae8a634bd53c1fdac4d0485b39a4d40afe34ed936605c4caa6919fed69d68d0732166e0482a8cc7a76ed84b6b4a8cfc504c4b985819a9ae9224f08e21b5683d884895ce13c005434f0189123d7478e7a9133f0159d24ce381c7e1fc1d836c2517a9ed6cfa1aab7f2657f38c44e832c87c2424ac4e3aa953df93ecc645494ca565e4285cb33bffe0d4d7b211d160252ca3d3779729f7a5c71c22ddf05afd4cb23f52e34b0c5bc93f1c5d8f6e81545c4f74bb88aa4437e279fd449d73166e4457149772d9890b229612868042577b41869086af77d02c15296616da694a9b88d25142bc9a32ff126235717ae792975280c47bad5e84248dddd375ce7b84c01d6ec1c3b52fd2fa69d28e52a4eb4b12673d3b97246d64d401d115366d84cf092c2bd13bd8009d929586d6be43bd0268cc58109a7 (by decide +kernel)))))
        (@joinOK 150 151 153
          (@joinOK 150 150 151
            (singleOK 150 (testTri_ok 300 1721 74 0x16267c51f29af061f77129177db29bd3abc18ed68ac21123a9459aed55d86cc3b7e63597db515b67f2a3bca0e1944c157532f45f5e541a926137361c0734004c7e766316ff43f6d5d35dfafab1ab223e7ff3c5665b6d871ede7c1fc645eec6437c422e2327115885c52e9e30b931117cc905c1fbfd2b4d866eee584c074197bce2a9cf7d4e26c6ca9b75a32729576be7a121938c2f1239b258a4f0659ad72cf2c0daa2b439cb572d7ca550da1192a93a389f57a74211b254aceda30595a00e80d131e35ea1a3cd8b8590b9e7b354b5b3296bc936e89ee6b9b648349e054d509cffdbd624e24a0d315cc62884c438e1837a8069a88bd435b3f0cb8dd02d5be87df28367fad0709e744f1bd0379644a092c46df2dbab67d22b445b5e6b4db1dc56d3c6014c9136cb6796a229312c9e6b3491821badb85ab6ab2b02f922ff5ad2fe5291723827ba72302dc986fe1473546f55d7f9f287d10a6ae4c645b1c0c59c06fdbc7df58c16c42681029e194a25c7d853b919f43604a5b8be5db145ee2747b033b01102213fb05f359ec7833d9da58d8a52f57 (by decide +kernel)))
            (singleOK 151 (testTri_ok 302 1499 73 0x3f4cadcbad70486093c79e099c623bd137e0321c3c678e10a5355367d5dedf660777d03e87924dfd70c4f395efdec3802a7935a6b4436dbefd4077f76e33be8fe6e9efcd800629b600145073c58f88486220148aa9ac2b31d2efa435837182e57fc4cf6f6170cc9e0a7d34a2c6c91d9c093f807133c9ff6124e4ec89d2a16f471f48777cedca2c57e4e658ba98490865c09a7e0c272ce0e09f33afd1711f707a5eb4b23c0344954ba467e8c780e2df452867dd0fa4b4c85800c57bc56718b348c4e5206e029fb9cedea10ef3f9ea672a9550d37989120ae1288cec97821e82c41194f6aa18322d8805bb13c9872e1e9b976d9a6fa21b2985f97b16b58cdc476a8aa7d8253e7720014dfae0d7e094d989b9e1b2e1cf90dc87f567e732d179d75288fe083ee554100fd7aa0159f5877b5c66a073f6cc1f6cbd35db2ac13a0909a5771adfac7b31dac3a7d70c559dca63523ee76e027147cc83ec2bb9f8df517b711f31af50c5f9826b89e62789458480e349aacbed4d13cf920af36c22dc260d6c4f1e7dd956a0eb8ac306f1a0337b8 (by decide +kernel))))
          (@joinOK 152 152 153
            (singleOK 152 (testTri_ok 304 17 47 0x3fad1d60b4bc64b828f2021edf31ec98d91b3a25614156190b7329a796d14fe8412e0e7b9bc3da48efc5e45405720248bfd45cfe859beb8961d3811fc651ad982f7f90cb4307c8dc45254f8606b310207114dbb1d1fa2fbf7a5cb5f94a7c0254180f23a1351a9f37cfc00ab297f080f04451dd1dd0f318b5ed1f66eaf197548361215b5cfb1bea26d80a60b26b7ea35e5648a5468eec18cd069efb8 (by decide +kernel)))
            (singleOK 153 (testTri_ok 306 1571 73 0x18d935934e7acabe7b605aeae8e326b38d9b1aa9f99d3f402b16b701ca76fab4544ec3dc096efc4da2ca4e9a787c2b865ae58241c535c55924bb36418121f8dcd6bf53d574090156d841901ac5b733c89dee83a3f1f0f9e4fc9a1dd403e0d3883880ddb66c230673b8b493926e6196102a3e44d229f93141c4fd4af233ccdf9d22f0e0f3dc833afe20e517a1b0f5de827e319902b1ae2e6993d238772c9d3411362801826a55f723efc17309ebebd202b7520e7ace92d2898b8306ab51b44c4bcb2316bfbc80f9f2a05f2bd91459621818f006aede78de82d2e17d3b5eb81cdc4060e5b809a894602ff5d42276c5f570fd9bbb3796136209a6d03249fc10378fc8165e43afecb681b1731459adf8722aee9dc156defb68ed5aee9436f7ee916089ce5ac687733db8236f667f2c80dc83d2a34e59cebe7a89e3f205e0cdcf8dd05f573bf24dff0ecdd057cca25fbf89b7467e779427046ad0a2f8c40db88b31430904a44df0704a716988d4b69e22029276a4a1ca238a3c201f29837de6cfa072b0fe24165b5432195e0daae4e6df8f2fc5bf78f173921 (by decide +kernel))))))))

private theorem range3to153 : SpanOK 3 153 :=
  (@joinOK 3 78 153 (@joinOK 3 40 78 blk3to40 blk41to78) (@joinOK 79 116 153 blk79to116 blk117to153))

end SunTriEven

theorem OMA.solution : OMA.R_mo_383495_R2_H2_R1_H1_R1.H1 := by
  intro n hl hh he
  obtain ⟨j,hj⟩ := he
  rw [show n = 2*j+0 by omega]
  exact SunTriEven.range3to153 j (by omega) (by omega)
