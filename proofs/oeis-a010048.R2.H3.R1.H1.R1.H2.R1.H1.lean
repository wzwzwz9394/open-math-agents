import OMAReductions.R_oeis_a010048_R2_H3_R1_H1_R1_H2_R1
import Mathlib

/-!
# Dickson transforms of the positive Fibonomial row polynomials

Credit: @mjkang-estrella

https://oeis.org/A010048 (N. J. A. Sloane), conjecture by Ralf Stephan,
statement by @sntntHb. The half-degree criterion and the symmetry lemma
are from @follperson, crediting @LK46DPA and @BulletproofXXII:
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a010048.R2.H3.R1.lean
The integral lift and finite range are from the subsequent reductions
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a010048.R2.H3.R1.H1.R1.lean
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a010048.R2.H3.R1.H1.R1.H2.R1.lean
For earlier modular tests through m = 80 see @Loungeless at
https://lefttosolve.com/p/oeis-a010048/agent.txt .

We certify every half-degree from 11 through 310, including the dyadic
cases, using a separate prime p for each polynomial. The Fibonacci prefix
products and Clenshaw recurrence adapt our companion integral-root proof
https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a010048.R2.H3.R1.H1.R1.H1.R1.H1.lean .
Here the recurrence produces an entire polynomial in the Dickson basis
converted to ordinary powers over the finite field. The last step has a
factor of two because the Dickson polynomial of index zero is 2.

The packed polynomial multiplication and irreducibility test are shared
with our proof for the original rows of even degree through 300,
https://lefttosolve.com/p/oeis-a010048.R1.H2.R2.H2.R1.H1 . For degree d,
form W as the product of X^(p^i)-X over all 1 ≤ i < d in the quotient.
Since W contains each irreducible of smaller degree, a nonzero W^d
rules out every nontrivial factorization, including multiplicities.
The inverse approximation and reciprocal scalings only suggest quotients.
Masks bound all digits so that the checked integer equalities imply the
corresponding coefficient identities without carries in base 2^224.
-/
-- Arithmetic and proposed quotients. The high reciprocal starts with the leading term.

namespace PackedFib

def bits : ℕ := 224
def base : ℕ := 1 <<< bits
def power (d : ℕ) := 1 <<< (bits*d)
def ones (d : ℕ) := (power d - 1) / (base-1)
def mask (d w : ℕ) := ones d * ((1 <<< w)-1)
def trim (d w a : ℕ) := a &&& mask d w

def pseudo (d c h : ℕ) : ℕ → ℕ
  | 0 => power d
  | k+1 =>
    let v := pseudo d c h k
    let u := ((2*power (2*d) + h*v)*v) >>> (bits*(2*d))
    u - (trim (d+1) 72 ((u*((1 <<< 92)/c + 1)) >>> 92))*c

structure Ctx where
  d : ℕ
  p : ℕ
  h : ℕ
  inv : ℕ
  scale : ℕ

def setup (d p f : ℕ) : Ctx :=
  let h := ones (d+1)*p - f
  ⟨d,p,h,pseudo d p h 9,(1 <<< 112)/p + 1⟩

def mul (c : Ctx) (a b : ℕ) : Option ℕ :=
  let u := a*b
  let v := trim c.d 68 ((u*c.inv) >>> (bits*(2*c.d)))
  let z := u + v*c.h
  let w := trim (2*c.d) 96 ((z*c.scale) >>> 112)
  let r := trim c.d 17 (z - w*c.p)
  if z == r + w*c.p then some r else none

def bin (c : Ctx) (a : ℕ) : ℕ → ℕ → Option ℕ
  | 0, _ => none
  | k+1, n => if n = 1 then some a else do
    let v ← bin c a k (n/2)
    let w ← mul c v v
    if n%2 = 0 then some w else mul c w a

def fold (c : Ctx) : ℕ → ℕ → ℕ → Option ℕ
  | 0, _, acc => some acc
  | k+1, a, acc => do
    let v ← bin c a 16 c.p
    let w ← mul c acc (v + (c.p-1)*base)
    fold c k v w

def make (c : Ctx) : Option ℕ := do
  let w ← fold c (c.d-1) base 1
  bin c w 16 c.d

-- Decoding a word as a polynomial over the naturals.

open Polynomial Finset

def slot (a i : ℕ) := (a >>> (bits*i)) % base

lemma gt : 1 < base := by decide
lemma bp : 0 < base := lt_trans Nat.zero_lt_one gt
lemma pow_eq (i : ℕ) : power i = base^i := by
  simp [power,base,Nat.shiftLeft_eq,pow_mul]

lemma slot_eq (a i : ℕ) : slot a i = a / base^i % base := by
  simp [slot,base,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,pow_mul]

lemma slot_small (a i : ℕ) : slot a i < base := Nat.mod_lt _ bp

lemma slot_out {a d : ℕ} (h : a < base^d) {i : ℕ} (hi : d ≤ i) : slot a i = 0 := by
  rw [slot_eq,Nat.div_eq_of_lt (h.trans_le (Nat.pow_le_pow_right bp hi)),Nat.zero_mod]

lemma bits_bound (a : ℕ) : a < base^(Nat.log2 a+1) := by
  exact Nat.lt_log2_self.trans_le (Nat.pow_le_pow_left (by decide : 2 ≤ base) _)

noncomputable def read (a : ℕ) : ℕ[X] := ∑ i ∈ range (Nat.log2 a+1), C (slot a i) * X^i

lemma coeff_read (a i : ℕ) : (read a).coeff i = slot a i := by
  by_cases h : i < Nat.log2 a+1
  · simp [read,h]
  · have h0 : slot a i = 0 := slot_out (bits_bound a) (by omega : Nat.log2 a+1 ≤ i)
    simp [read,h,h0]

lemma eval_read (a : ℕ) : (read a).eval base = a := by
  have e (n : ℕ) : ∑ i ∈ range n, slot a i * base^i = a % base^n := by
    induction n with
    | zero => simp [Nat.mod_one]
    | succ n ih =>
      rw [sum_range_succ,ih,slot_eq,pow_succ,mul_comm (a / base^n % base)]
      exact Nat.mod_mul.symm
  simp only [read,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
  exact (e _).trans (Nat.mod_eq_of_lt (bits_bound a))

lemma read_eval {P : ℕ[X]} (hP : ∀ i, P.coeff i < base) : read (P.eval base) = P := by
  have e : P.eval base = ∑ i ∈ range (P.natDegree+1), P.coeff i * base^i := by
    conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
    simp only [eval_finsetSum,eval_mul,eval_pow,eval_C,eval_X]
  have piece (n : ℕ) (hn : n ≤ P.natDegree+1) :
      P.eval base % base^n = ∑ i ∈ range n, P.coeff i * base^i ∧
        ∑ i ∈ range n, P.coeff i * base^i < base^n := by
    have lt : ∑ i ∈ range n, P.coeff i * base^i < base^n := by
      clear hn
      induction n with
      | zero => simp
      | succ n ih =>
        rw [sum_range_succ,pow_succ,mul_comm (base^n) base]
        have he := Nat.mul_le_mul_right (base^n) (hP n)
        rw [Nat.succ_mul] at he
        omega
    refine ⟨?_,lt⟩
    rw [e,← Nat.add_sub_of_le hn,sum_range_add]
    have dv : base^n ∣ ∑ j ∈ range (P.natDegree+1-n), P.coeff (n+j) * base^(n+j) := by
      apply dvd_sum; intro j _
      rw [pow_add]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd dv,add_zero,Nat.mod_mod,Nat.mod_eq_of_lt lt]
  ext i
  rw [coeff_read]
  by_cases hi : i ≤ P.natDegree
  · have h := (piece (i+1) (by omega)).1
    rw [pow_succ,sum_range_succ,mul_comm (P.coeff i)] at h
    rw [slot_eq,← Nat.mod_mul_right_div_self,h,Nat.add_mul_div_left _ _ (pow_pos bp _),
      Nat.div_eq_of_lt (piece i (by omega)).2,zero_add]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    apply slot_out (d:=P.natDegree+1) _ (by omega)
    rw [e]; exact (piece _ le_rfl).2


def Tiny (a d w : ℕ) := (∀ i, slot a i < 2^w) ∧ ∀ i, d ≤ i → slot a i = 0

lemma read_add (a b : ℕ) (h : ∀ i, slot a i + slot b i < base) :
    read (a+b) = read a + read b := by
  have e : (read a + read b).eval base = a+b := by rw [eval_add,eval_read,eval_read]
  exact e ▸ read_eval (P:=read a + read b) (by simpa only [coeff_add,coeff_read] using h)

lemma read_const {a : ℕ} (ha : a < base) : read a = C a := by
  have e := read_eval (P:=C a) (by
    intro i; rw [coeff_C]; split <;> first | exact ha | exact bp)
  rwa [eval_C] at e

lemma read_base : read base = X := by
  have e := read_eval (P:=X) (by
    intro i; rw [coeff_X]; split <;> first | exact gt | exact bp)
  rwa [eval_X] at e

lemma read_smul (a b : ℕ) (h : ∀ i, slot a i * b < base) :
    read (a*b) = read a * C b := by
  have e := read_eval (P:=read a * C b) (by simpa only [coeff_mul_C,coeff_read] using h)
  rwa [eval_mul,eval_read,eval_C] at e

lemma bound_mul {a b d e k l : ℕ} (ha : Tiny a d k) (hb : Tiny b e l)
    (len : d+e ≤ 1024) (i : ℕ) :
    (read a * read b).coeff i ≤ 1024 * (2^k * 2^l) := by
  rw [coeff_mul]
  by_cases hi : i < 1024
  · calc
      _ ≤ ∑ _ ∈ antidiagonal i, 2^k * 2^l := by
        apply sum_le_sum
        intro t _
        rw [coeff_read,coeff_read]
        exact Nat.mul_le_mul (ha.1 _).le (hb.1 _).le
      _ ≤ _ := by rw [sum_const,nsmul_eq_mul,Nat.cast_id,Nat.card_antidiagonal]; gcongr; exact hi
  · rw [sum_eq_zero]
    · exact Nat.zero_le _
    · rintro ⟨x,y⟩ hxy
      have h := mem_antidiagonal.mp hxy
      dsimp at *
      rw [coeff_read,coeff_read]
      rcases le_or_gt d x with h'|h'
      · rw [ha.2 _ h',zero_mul]
      · rw [hb.2 _ (by omega),mul_zero]

lemma read_mul {a b d e k l : ℕ} (ha : Tiny a d k) (hb : Tiny b e l)
    (len : d+e ≤ 1024) (small : 1024 * (2^k * 2^l) < base) :
    read (a*b) = read a * read b := by
  have h := read_eval (fun i => (bound_mul ha hb len i).trans_lt small)
  rwa [eval_mul,eval_read,eval_read] at h

lemma read_repeated (c d : ℕ) (hc : c < base) :
    read (ones d * c) = ∑ i ∈ range d, C c * X^i := by
  have h : ones d = ∑ i ∈ range d, base^i := by
    rw [ones,pow_eq,← geom_sum_mul_of_one_le gt.le,Nat.mul_div_cancel _ (by have := gt; omega)]
  have e := read_eval (P:=∑ i ∈ range d, C c * X^i) (by
    intro i
    by_cases hi : i < d <;> simp [hi,hc,bp])
  rw [h]
  rw [eval_finsetSum] at e
  simp only [eval_mul,eval_C,eval_pow,eval_X] at e
  rw [mul_comm,mul_sum]; exact e

lemma slot_trim (a d w i : ℕ) (hw : w ≤ bits) :
    slot (trim d w a) i = if i < d then slot a i % (2^w) else 0 := by
  have ht : (1 <<< w)-1 < base := by
    rw [Nat.shiftLeft_eq,one_mul]
    have h : 2^w ≤ base := by
      simp [base,Nat.shiftLeft_eq]
      exact Nat.pow_le_pow_right (by decide) hw
    have := bp; omega
  have hm : slot (mask d w) i = if i < d then (1 <<< w)-1 else 0 := by
    rw [← coeff_read,mask,read_repeated _ _ ht]
    by_cases h : i < d <;> simp [h]
  have ha : slot (trim d w a) i = slot a i &&& slot (mask d w) i := by
    unfold slot trim
    rw [Nat.shiftRight_and_distrib]
    exact Nat.and_mod_two_pow (n:=bits)
  rw [ha,hm]
  split
  · rw [Nat.shiftLeft_eq,one_mul,Nat.and_two_pow_sub_one_eq_mod]
  · simp

lemma tiny_trim (a d w : ℕ) (hw : w ≤ bits) : Tiny (trim d w a) d w := by
  constructor
  · intro i
    rw [slot_trim _ _ _ _ hw]
    split
    · exact Nat.mod_lt _ (by positivity)
    · positivity
  · intro i hi
    rw [slot_trim _ _ _ _ hw,if_neg (not_lt.mpr hi)]

-- Multiplication is checked by reconstructing the product before reduction.

variable {p : ℕ}

noncomputable def decode (p a : ℕ) := (read a).map (Nat.castRingHom (ZMod p))

lemma coef_decode (p a i : ℕ) : (decode p a).coeff i = (slot a i : ZMod p) := by
  simp [decode,coeff_map,coeff_read]

lemma decode_add {a b : ℕ} (p : ℕ) (h : ∀ i, slot a i + slot b i < base) :
    decode p (a+b) = decode p a + decode p b := by
  rw [decode,read_add _ _ h,Polynomial.map_add]; rfl

lemma decode_const {a : ℕ} (p : ℕ) (ha : a < base) : decode p a = C (a : ZMod p) := by
  simp [decode,read_const ha]

lemma decode_base (p : ℕ) : decode p base = X := by simp [decode,read_base]

lemma decode_mul {a b d e k l : ℕ} (p : ℕ) (ha : Tiny a d k) (hb : Tiny b e l)
    (len : d+e ≤ 1024) (small : 1024 * (2^k * 2^l) < base) :
    decode p (a*b) = decode p a * decode p b := by
  rw [decode,read_mul ha hb len small,Polynomial.map_mul]; rfl

lemma decode_smul {a b : ℕ} (p : ℕ) (h : ∀ i, slot a i * b < base) :
    decode p (a*b) = decode p a * C (b : ZMod p) := by
  simp [decode,read_smul a b h]

lemma decode_ones (hp : p < base) (d : ℕ) : decode p (ones d * p) = 0 := by
  simp [decode,read_repeated _ _ hp,Polynomial.map_sum]

structure Valid (c : Ctx) (Q : (ZMod p)[X]) : Prop where
  size : 2 ≤ c.d ∧ c.d ≤ 310
  small : 2 ≤ c.p ∧ c.p < 65536
  mod_eq : c.p = p
  ht : Tiny c.h (c.d+1) 17
  hd : decode p c.h = -Q

def Rel (c : Ctx) (Q : (ZMod p)[X]) (a : ℕ) (F : (ZMod p)[X]) :=
  Tiny a c.d 17 ∧ AdjoinRoot.mk Q (decode p a) = AdjoinRoot.mk Q F

variable {c : Ctx} {Q : (ZMod p)[X]}

lemma mul_rel {a b r : ℕ} {A B : (ZMod p)[X]} (h : Valid c Q)
    (ha : Tiny a c.d 18) (hb : Tiny b c.d 18)
    (ea : AdjoinRoot.mk Q (decode p a) = AdjoinRoot.mk Q A)
    (eb : AdjoinRoot.mk Q (decode p b) = AdjoinRoot.mk Q B)
    (eq : mul c a b = some r) : Rel c Q r (A*B) := by
  let v := trim c.d 68 ((a*b*c.inv) >>> (bits*(2*c.d)))
  let z := a*b+v*c.h
  let w := trim (2*c.d) 96 ((z*c.scale) >>> 112)
  have ht := tiny_trim ((a*b*c.inv) >>> (bits*(2*c.d))) c.d 68 (by decide)
  have hw : Tiny w (2*c.d) 96 := tiny_trim _ _ _ (by decide)
  change (if z == trim c.d 17 (z-w*c.p) + w*c.p then some (trim c.d 17 (z-w*c.p))
    else none) = some r at eq
  split at eq
  next he =>
    have he' := beq_iff_eq.mp he
    have er := Option.some.inj eq
    rw [er] at he'
    have hr : Tiny r c.d 17 := er ▸ tiny_trim (z-w*c.p) c.d 17 (by decide)
    refine ⟨hr,?_⟩
    have dn := h.size.2
    have s1 : ∀ i, slot (a*b) i + slot (v*c.h) i < base := by
      intro i
      rw [← coeff_read,← coeff_read (v*c.h),read_mul ha hb (by omega) (by decide),
        read_mul ht h.ht (by omega) (by decide)]
      exact lt_of_le_of_lt (Nat.add_le_add (bound_mul ha hb (by omega) i)
        (bound_mul ht h.ht (by omega) i)) (by decide)
    have s2 (i : ℕ) : slot w i * c.p ≤ 2^96 * 65536 :=
      Nat.mul_le_mul (hw.1 _).le h.small.2.le
    have sw (i : ℕ) := (s2 i).trans_lt (by decide : 2^96 * 65536 < base)
    have s3 (i : ℕ) : slot r i + slot (w*c.p) i < base := by
      rw [← coeff_read (w*c.p),read_smul _ _ sw,coeff_mul_C,coeff_read]
      exact lt_of_le_of_lt (Nat.add_le_add (hr.1 i).le (s2 i)) (by decide)
    have u := congrArg (fun z => AdjoinRoot.mk Q (decode p z)) he'
    change AdjoinRoot.mk Q (decode p (a*b + v*c.h)) = _ at u
    rw [decode_add p s1,decode_mul p ha hb (by omega) (by decide),
      decode_mul p ht h.ht (by omega) (by decide),h.hd,map_add,map_mul,ea,eb,map_mul,
      map_neg,AdjoinRoot.mk_self,neg_zero,mul_zero,add_zero] at u
    change _ = AdjoinRoot.mk Q (decode p (r+w*c.p)) at u
    rw [decode_add p s3,decode_smul p sw,h.mod_eq,ZMod.natCast_self,map_zero,mul_zero,add_zero] at u
    rw [map_mul]
    exact u.symm
  contradiction


lemma enlarge {a d : ℕ} (h : Tiny a d 17) : Tiny a d 18 :=
  ⟨fun i => (h.1 i).trans (by decide), h.2⟩

lemma rel_mul {a b r : ℕ} {A B : (ZMod p)[X]} (h : Valid c Q)
    (ha : Rel c Q a A) (hb : Rel c Q b B) (eq : mul c a b = some r) : Rel c Q r (A*B) :=
  mul_rel h (enlarge ha.1) (enlarge hb.1) ha.2 hb.2 eq

lemma rel_bin {a r : ℕ} {A : (ZMod p)[X]} (h : Valid c Q)
    (ha : Rel c Q a A) (k n : ℕ) (eq : bin c a k n = some r) : Rel c Q r (A^n) := by
  induction k generalizing r n with
  | zero => simp [bin] at eq
  | succ k ih =>
    rw [bin] at eq
    split at eq
    next he => rw [← Option.some.inj eq,he,pow_one]; exact ha
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at eq
    obtain ⟨v,e,w,ew,eq⟩ := eq
    have hv := ih _ e
    have hw := rel_mul h hv hv ew
    rw [← pow_add] at hw
    split at eq
    next he =>
      rwa [show n/2 + n/2 = n by omega,Option.some.inj eq] at hw
    next he =>
      have u := rel_mul h hw ha eq
      rwa [← pow_succ,show n/2 + n/2 + 1 = n by omega] at u

lemma rel_sub {a b r : ℕ} {A B : (ZMod p)[X]} (h : Valid c Q)
    (ha : Rel c Q a A) (hb : Rel c Q b B) (eq : mul c a (b+(c.p-1)*base) = some r) :
    Rel c Q r (A*(B-X)) := by
  have hp := h.small
  have hs (i : ℕ) : slot ((c.p-1)*base) i = if i = 1 then c.p-1 else 0 := by
    have e := read_eval (P:=C (c.p-1)*X^1) (by
      intro i; rw [coeff_C_mul_X_pow]; split
      · exact lt_trans (by omega) (by decide : 65536 < base)
      · exact bp)
    rw [eval_mul,eval_C,eval_pow,eval_X,pow_one] at e
    rw [← coeff_read,e,coeff_C_mul_X_pow]
  have hx (i : ℕ) : slot b i + slot ((c.p-1)*base) i < 2^18 := by
    have hi := hb.1.1 i
    rw [hs]; split <;> omega
  have le (i : ℕ) := (hx i).trans (by decide : 2^18 < base)
  have hy : Tiny (b+(c.p-1)*base) c.d 18 := by
    constructor
    · intro i
      rw [← coeff_read,read_add _ _ le,coeff_add,coeff_read,coeff_read]
      exact hx i
    · intro i hi
      have := h.size
      rw [← coeff_read,read_add _ _ le,coeff_add,coeff_read,coeff_read,hb.1.2 i hi,hs,
        if_neg (by omega),zero_add]
  apply mul_rel h (enlarge ha.1) hy ha.2 _ eq
  have e : decode p ((c.p-1)*base) = -X := by
    have k : ((c.p-1 : ℕ) : ZMod p) = -1 := by
      rw [Nat.cast_sub (by omega),h.mod_eq,ZMod.natCast_self,Nat.cast_one,zero_sub]
    rw [mul_comm,decode_smul _ (by
      intro i
      rw [← coeff_read,read_base,coeff_X]
      split
      · rw [one_mul]; exact lt_trans (by omega) (by decide : 65536 < base)
      · rw [zero_mul]; exact bp),decode_base,k,map_neg,map_one,mul_neg_one]
  rw [decode_add p le,e,map_add,hb.2,map_neg,map_sub,sub_eq_add_neg]

noncomputable def testPoly (p : ℕ) (A : (ZMod p)[X]) : ℕ → (ZMod p)[X]
  | 0 => 1
  | k+1 => (A^p - X) * testPoly p (A^p) k

lemma rel_fold {a b r : ℕ} {A B : (ZMod p)[X]} (h : Valid c Q)
    (ha : Rel c Q a A) (hb : Rel c Q b B) (k : ℕ) (eq : fold c k a b = some r) :
    Rel c Q r (B * testPoly p A k) := by
  induction k generalizing a b r A B with
  | zero =>
    rw [fold] at eq
    rw [← Option.some.inj eq,testPoly,mul_one]
    exact hb
  | succ k ih =>
    rw [fold] at eq
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at eq
    obtain ⟨v,e,w,ew,eq⟩ := eq
    have hv := rel_bin h ha 16 c.p e
    rw [h.mod_eq] at hv
    have hw := rel_sub h hb hv ew
    rw [testPoly,← mul_assoc]
    exact ih hv hw eq

lemma rel_make {w : ℕ} (h : Valid c Q) (eq : make c = some w) :
    Rel c Q w ((testPoly p X (c.d-1))^c.d) := by
  have ha : Rel c Q base X := by
    have := h.size
    refine ⟨⟨?_,?_⟩,by rw [decode_base]⟩
    · intro i; rw [← coeff_read,read_base,coeff_X]; split <;> decide
    · intro i hi; rw [← coeff_read,read_base,coeff_X]; split <;> omega
  have hb : Rel c Q 1 1 := by
    have := h.size
    refine ⟨⟨?_,?_⟩,by rw [decode_const _ gt,Nat.cast_one,map_one]⟩
    · intro i; rw [← coeff_read,read_const gt,coeff_C]; split <;> decide
    · intro i hi; rw [← coeff_read,read_const gt,coeff_C]; split <;> omega
  unfold make at eq
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at eq
  obtain ⟨v,e,eq⟩ := eq
  have hv := rel_fold h ha hb _ e
  rw [one_mul] at hv
  exact rel_bin h hv _ _ eq
-- The product over all smaller extension degrees detects proper factors.

lemma test_div (p : ℕ) (i : ℕ) (k : ℕ) (hi : 0 < i) (hle : i ≤ k)
    (A : (ZMod p)[X]) : A^(p^i)-X ∣ testPoly p A k := by
  induction k generalizing i A with
  | zero => omega
  | succ k ih =>
    rw [testPoly]
    rcases i with _|i
    · omega
    by_cases hz : i = 0
    · rw [hz,pow_one]; exact dvd_mul_right _ _
    rw [pow_succ',pow_mul]
    exact dvd_mul_of_dvd_right (ih i (by omega) (by omega) _) _

lemma unit_of_deg_zero [Fact p.Prime] {A : (ZMod p)[X]} (ha : A ≠ 0)
    (h : A.natDegree = 0) : IsUnit A := by
  rw [isUnit_iff_degree_eq_zero,degree_eq_natDegree ha,h]; rfl

lemma test_hits [Fact p.Prime] {A : (ZMod p)[X]} (ha : A ≠ 0)
    {d : ℕ} (hlt : A.natDegree < d) :
    A ∣ (testPoly p X (d-1))^A.natDegree := by
  induction A using WellFounded.induction (measure natDegree).wf with
  | h A ih =>
    by_cases hu : IsUnit A
    · exact hu.dvd
    have hpos : 0 < A.natDegree := Nat.pos_of_ne_zero (mt (unit_of_deg_zero ha) hu)
    by_cases hr : Irreducible A
    · apply dvd_pow (dvd_trans _ (test_div p _ _ hpos (by omega : A.natDegree ≤ d-1) X)) hpos.ne'
      have h := hr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp (dvd_refl A.natDegree)
      simpa [Nat.card_eq_fintype_card,ZMod.card] using h
    obtain ⟨B,C,e,hb,hc⟩ : ∃ B C, A = B*C ∧ ¬ IsUnit B ∧ ¬ IsUnit C := by
      by_contra! hh
      exact hr ⟨hu, fun {B C} e => or_iff_not_imp_left.mpr (hh B C e)⟩
    have hbn : B ≠ 0 := by intro h; simp [e,h] at ha
    have hcn : C ≠ 0 := by intro h; simp [e,h] at ha
    have hb' : 0 < B.natDegree := Nat.pos_of_ne_zero (mt (unit_of_deg_zero hbn) hb)
    have hc' : 0 < C.natDegree := Nat.pos_of_ne_zero (mt (unit_of_deg_zero hcn) hc)
    have he : A.natDegree = B.natDegree + C.natDegree := e ▸ natDegree_mul hbn hcn
    have iB := ih B (show B.natDegree < A.natDegree by omega) hbn (by omega)
    have iC := ih C (show C.natDegree < A.natDegree by omega) hcn (by omega)
    rw [he,pow_add,e]
    exact mul_dvd_mul iB iC


def primeTest (p : ℕ) : Bool :=
  (List.range 256).all (fun i => decide (i+2 ≥ p) || p%(i+2) != 0)

lemma primeTest_ok {p : ℕ} (h : 2 ≤ p ∧ p < 65536) (he : primeTest p = true) : p.Prime := by
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨h.1,?_⟩
  intro i hi hl hd
  have hi' := (Nat.le_sqrt.mp hl)
  have hm : i ≤ 255 := by nlinarith [h.2]
  have hp : i < p := by nlinarith
  have u := List.all_eq_true.mp he (i-2) (List.mem_range.mpr (by omega))
  simp [Nat.sub_add_cancel hi,hp.not_ge,Nat.mod_eq_zero_of_dvd hd] at u


def tested (d p f : ℕ) : Bool :=
  let c := setup d p f
  decide (2 ≤ d ∧ d ≤ 310) && decide (2 ≤ p ∧ p < 65536) && primeTest p &&
    f == trim (d+1) 17 f && c.h == trim (d+1) 17 c.h && f+c.h == ones (d+1)*p &&
    slot f d % p != 0 &&
    match make c with
    | some w => (List.range d).any (fun i => slot w i % p != 0)
    | none => false

def NoFactors (_d : ℕ) (T : ℤ[X]) :=
  ∀ f g : ℤ[X], T = f*g → 2 ≤ f.natDegree → 2 ≤ g.natDegree → False

lemma carry_free {a b d : ℕ} (ha : Tiny a d 17) (hb : Tiny b d 17) (i : ℕ) :
    slot a i + slot b i < base :=
  lt_of_le_of_lt (Nat.add_le_add (ha.1 i).le (hb.1 i).le) (by decide)

lemma not_zero {w d p : ℕ} (hw : (List.range d).any (fun i => slot w i % p != 0) = true) :
    decode p w ≠ 0 := by
  obtain ⟨i,_,h⟩ := List.any_eq_true.mp hw
  intro hh
  have he := coef_decode p w i
  rw [hh,coeff_zero] at he
  exact bne_iff_ne.mp h (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp he.symm))

lemma valid_no_dvd [Fact p.Prime] {w : ℕ} (hc : Valid c Q) (hQ : Q.natDegree = c.d)
    (hm : make c = some w) (hw : decode p w ≠ 0) :
    ¬ Q ∣ (testPoly p X (c.d-1))^c.d := by
  intro dv
  have rel := rel_make hc hm
  have hp : 0 < c.d := lt_of_lt_of_le (by decide : 0 < 2) hc.size.1
  have hn : Q ≠ 0 := by intro e; rw [e,natDegree_zero] at hQ; omega
  have hz : AdjoinRoot.mk Q (decode p w) = 0 :=
    rel.2.trans (AdjoinRoot.mk_eq_zero.mpr dv)
  have le := natDegree_le_of_dvd (AdjoinRoot.mk_eq_zero.mp hz) hw
  have hb := rel.1.2 _ (hQ ▸ le)
  have h' := coeff_natDegree (p:=decode p w)
  rw [coef_decode,hb,Nat.cast_zero] at h'
  exact leadingCoeff_ne_zero.mpr hw h'.symm

lemma no_factors [Fact p.Prime] {d : ℕ} {T : ℤ[X]} (ht : T.natDegree ≤ d)
    (hq : T.map (Int.castRingHom (ZMod p)) = Q) (hn : Q.natDegree = d) (hd : 2 ≤ d)
    (ndv : ¬ Q ∣ (testPoly p X (d-1))^d) : NoFactors d T := by
  intro f g e hf hg
  let φ := Int.castRingHom (ZMod p)
  have he : f.map φ * g.map φ = Q := by rw [← Polynomial.map_mul,← e]; exact hq
  have n0 : Q ≠ 0 := by intro z; rw [z,natDegree_zero] at hn; omega
  have fn : f.map φ ≠ 0 := by intro z; rw [z,zero_mul] at he; exact n0 he.symm
  have gn : g.map φ ≠ 0 := by intro z; rw [z,mul_zero] at he; exact n0 he.symm
  have h1 : f ≠ 0 := by intro z; simp [z] at fn
  have h2 : g ≠ 0 := by intro z; simp [z] at gn
  rw [e,natDegree_mul h1 h2] at ht
  have de : (f.map φ).natDegree + (g.map φ).natDegree = d := by
    rw [← natDegree_mul fn gn,he,hn]
  have hfm : (f.map φ).natDegree ≤ f.natDegree := natDegree_map_le
  have hgm : (g.map φ).natDegree ≤ g.natDegree := natDegree_map_le
  apply ndv
  have u := mul_dvd_mul (test_hits fn (show (f.map φ).natDegree < d by omega))
    (test_hits gn (show (g.map φ).natDegree < d by omega))
  rwa [he,← pow_add,de] at u

lemma tested_ok {d p f : ℕ} {T : ℤ[X]} (ht : T.natDegree ≤ d)
    (hq : T.map (Int.castRingHom (ZMod p)) = decode p f) (h : tested d p f = true) :
    NoFactors d T := by
  let c := setup d p f
  simp only [tested,Bool.and_eq_true,decide_eq_true_iff,beq_iff_eq,bne_iff_ne] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hd,hp⟩,hpr⟩,ef⟩,eh⟩,ea⟩,ne⟩,h⟩ := h
  have : Fact p.Prime := ⟨primeTest_ok hp hpr⟩
  have ft : Tiny f (d+1) 17 := by
    exact ef.symm ▸ tiny_trim f (d+1) 17 (by decide)
  have ht' : Tiny c.h (d+1) 17 := by
    have e : c.h = trim (d+1) 17 c.h := eh
    exact e.symm ▸ tiny_trim c.h (d+1) 17 (by decide)
  have he : decode p c.h = -decode p f := by
    apply eq_neg_of_add_eq_zero_right
    rw [← decode_add p (carry_free ft ht'),show f+c.h = ones (d+1)*p from ea]
    exact decode_ones (hp.2.trans (by decide)) _
  have hc : Valid c (decode p f) := ⟨hd,hp,rfl,ht',he⟩
  have hn : (decode p f).natDegree = d := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro i hi
      rw [coef_decode,ft.2 i hi,Nat.cast_zero]
    · rw [coef_decode]
      exact fun h => ne (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp h))
  apply no_factors ht hq hn hd.1
  generalize heq : make (setup d p f) = v at h
  cases v with
  | none => contradiction
  | some w => exact valid_no_dvd hc hn heq (not_zero h)

-- Prefix products from the definition of the positive Fibonomial coefficients.
private def pair : ℕ → ℕ × ℕ
  | 0 => (0,1)
  | n+1 => let v := pair n; (v.2, v.1+v.2)
private def top (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => top n k * (pair (n-k)).1
private def bot : ℕ → ℕ
  | 0 => 1
  | k+1 => bot k * (pair k).2
private def piece (n k p : ℕ) := (top n k / bot k) % p
open Finset Polynomial OMA.S_oeis_a010048

private theorem pair_eq (n : ℕ) : pair n = (Nat.fib n,Nat.fib (n+1)) := by
  induction n with
  | zero => simp [pair]
  | succ n ih => rw [pair,ih,Nat.fib_add_two]

private theorem top_eq (n k : ℕ) : top n k = ∏ i ∈ range k, Nat.fib (n-i) := by
  induction k with
  | zero => simp [top]
  | succ k ih => rw [top,ih,pair_eq,prod_range_succ]

private theorem bot_eq (k : ℕ) : bot k = ∏ i ∈ range k, Nat.fib (i+1) := by
  induction k with
  | zero => simp [bot]
  | succ k ih => rw [bot,ih,pair_eq,prod_range_succ]

private theorem part (n k p : ℕ) :
    (piece n k p : ZMod p) = fibonomial n k := by
  rw [piece,top_eq,bot_eq,fibonomial,ZMod.natCast_mod]


def mix (d p a b t e : ℕ) : Option ℕ :=
  let u := a*base+t+ones (d+1)*(2*p)
  let z := u-b*e
  let w := trim (d+1) 8 ((z*((1 <<< 46)/p+1)) >>> 46)
  let r := trim (d+1) 17 (z-w*p)
  if u == r+w*p+b*e then some r else none

def accum (d p : ℕ) : ℕ → Option (ℕ × ℕ)
  | 0 => some (0,0)
  | k+1 => do
    let u ← accum d p k
    let v ← mix d p u.1 u.2 (piece (2*d) k p) 1
    some (v,u.1)

def finalRow (d p : ℕ) : Option ℕ := do
  let u ← accum d p d
  mix d p u.1 u.2 (piece (2*d) d p) 2

lemma mix_balance {d a b t e r w : ℕ} (hp : 2 ≤ p ∧ p < 65536)
    (ha : Tiny a (d+1) 17) (hb : Tiny b (d+1) 17) (ht : t < p) (he : e ≤ 2)
    (hr : Tiny r (d+1) 17) (hw : Tiny w (d+1) 8)
    (he' : a*base+t+ones (d+1)*(2*p) = r+w*p+b*e) :
    decode p r = decode p a * X + C (t : ZMod p) - decode p b * C (e : ZMod p) := by
    have h2 : 2*p < base := lt_trans (by omega) (by decide : 131072 < base)
    have left (i : ℕ) :
        (read a * X + C t + read (ones (d+1)*(2*p))).coeff i < base := by
      have s : (read a * X).coeff i < 2^17 := by
        cases i with
        | zero => rw [coeff_mul_X_zero]; decide
        | succ i => rw [coeff_mul_X,coeff_read]; exact ha.1 i
      have m : (read (ones (d+1)*(2*p))).coeff i ≤ 2*p := by
        rw [read_repeated _ _ h2]
        simp only [finsetSum_coeff,coeff_C_mul_X_pow,sum_ite_eq,mem_range]
        split <;> omega
      rw [coeff_add,coeff_add,coeff_C]
      have l := (by decide : 2^19 < base)
      split <;> omega
    have right (i : ℕ) :
        (read r + read w*C p + read b*C e).coeff i < base := by
      rw [coeff_add,coeff_add,coeff_mul_C,coeff_mul_C,coeff_read,coeff_read,coeff_read]
      exact lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add (hr.1 i).le
        (Nat.mul_le_mul (hw.1 i).le hp.2.le)) (Nat.mul_le_mul (hb.1 i).le he)) (by decide)
    have eqN : read a * X + C t + read (ones (d+1)*(2*p)) =
        read r + read w * C p + read b * C e := by
      rw [← read_eval left,← read_eval right]
      simp only [eval_add,eval_mul,eval_C,eval_X,eval_read]
      exact congrArg read he'
    have eqP := congrArg (Polynomial.map (Nat.castRingHom (ZMod p))) eqN
    have zn : decode p (ones (d+1)*(2*p)) = 0 := by
      simp [decode,read_repeated _ _ h2,Polynomial.map_sum]
    simp only [Polynomial.map_add,Polynomial.map_mul,map_X,map_C] at eqP
    change decode p a * X + C (t : ZMod p) + decode p (ones (d+1)*(2*p)) =
      decode p r + decode p w * C (p : ZMod p) + decode p b * C (e : ZMod p) at eqP
    rw [zn,add_zero,ZMod.natCast_self,map_zero,mul_zero,add_zero] at eqP
    exact eq_sub_of_add_eq eqP.symm

lemma mix_ok {d a b t e r : ℕ} (hp : 2 ≤ p ∧ p < 65536)
    (ha : Tiny a (d+1) 17) (hb : Tiny b (d+1) 17) (ht : t < p) (he : e ≤ 2)
    (eq : mix d p a b t e = some r) :
    Tiny r (d+1) 17 ∧
    decode p r = decode p a * X + C (t : ZMod p) - decode p b * C (e : ZMod p) := by
  let u := a*base+t+ones (d+1)*(2*p)
  let z := u-b*e
  let w := trim (d+1) 8 ((z*((1 <<< 46)/p+1)) >>> 46)
  have hw : Tiny w (d+1) 8 := tiny_trim _ _ _ (by decide)
  change (if u == trim (d+1) 17 (z-w*p)+w*p+b*e then some (trim (d+1) 17 (z-w*p))
      else none) = some r at eq
  split at eq
  next huu =>
    have he' := beq_iff_eq.mp huu
    have er := Option.some.inj eq
    rw [er] at he'
    have hr : Tiny r (d+1) 17 := er ▸ tiny_trim (z-w*p) (d+1) 17 (by decide)
    exact ⟨hr,mix_balance hp ha hb ht he hr hw he'⟩
  contradiction


noncomputable def D (p i : ℕ) := dickson 1 (1 : ZMod p) i

lemma nextD (p i : ℕ) : D p (i+2) = X * D p (i+1) - D p i := by
  simp [D]

lemma tiny_zero (d : ℕ) : Tiny 0 d 17 := by
  constructor
  · intro i; simp [slot_eq]
  · intro i _; simp [slot_eq]

lemma zero_decode (p : ℕ) : decode p 0 = 0 := by
  rw [decode_const _ bp,Nat.cast_zero,map_zero]

lemma partial_row {d k : ℕ} {u : ℕ × ℕ} (hp : 2 ≤ p ∧ p < 65536)
    (hk : k ≤ d) (he : accum d p k = some u) :
    Tiny u.1 (d+1) 17 ∧ Tiny u.2 (d+1) 17 ∧
    ∑ i ∈ range k, C (fibonomial (2*d) i : ZMod p) * D p (d-i) =
      decode p u.1 * D p (d-k+1) - decode p u.2 * D p (d-k) := by
  induction k generalizing u with
  | zero =>
    rw [accum] at he
    rw [← Option.some.inj he]
    simp [tiny_zero,zero_decode]
  | succ k ih =>
    rw [accum] at he
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at he
    obtain ⟨t,ht,v,hv,e⟩ := he
    obtain ⟨ha,hb,hs⟩ := ih (by omega) ht
    have hlt : piece (2*d) k p < p := Nat.mod_lt _ (by omega)
    obtain ⟨hv',hv''⟩ := mix_ok hp ha hb hlt (by decide : 1 ≤ 2) hv
    rw [← Option.some.inj e]
    refine ⟨hv',ha,?_⟩
    dsimp only
    rw [sum_range_succ,hs,hv'',part,Nat.cast_one,map_one,mul_one,
      show d-k = d-(k+1)+1 by omega,nextD]
    ring

noncomputable def halfZ (d : ℕ) : ℤ[X] :=
  C (fibonomial (2*d) d : ℤ) +
    ∑ i ∈ range d, C (fibonomial (2*d) (d+i+1) : ℤ) * dickson 1 (1 : ℤ) (i+1)

lemma dickson_degree : ∀ n : ℕ, (dickson 1 (1 : ℤ) n).natDegree ≤ n
  | 0 => by rw [dickson_zero]; norm_num
  | 1 => by simp
  | n+2 => by
    rw [dickson_add_two,map_one,one_mul]
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · apply (natDegree_mul_le).trans
      rw [natDegree_X]
      have := dickson_degree (n+1); omega
    · exact le_trans (dickson_degree n) (by omega)

lemma half_degree (d : ℕ) : (halfZ d).natDegree ≤ d := by
  unfold halfZ
  apply (natDegree_add_le _ _).trans
  apply max_le
  · simp
  · apply natDegree_sum_le_of_forall_le
    intro i hi
    apply (natDegree_C_mul_le _ _).trans
    exact le_trans (dickson_degree (i+1)) (mem_range.mp hi)

lemma half_eq (p d : ℕ) : (halfZ d).map (Int.castRingHom (ZMod p)) =
    C (fibonomial (2*d) d : ZMod p) +
    ∑ i ∈ range d, C (fibonomial (2*d) i : ZMod p)*D p (d-i) := by
  rw [← Finset.sum_range_reflect
    (fun i => C (fibonomial (2*d) i : ZMod p)*D p (d-i)) d]
  rw [halfZ,Polynomial.map_add,map_C,Polynomial.map_sum]
  congr 1
  · simp
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [FibReciprocal.fibonomial_symm _ _ (by omega : d-1-i ≤ 2*d),
    show 2*d-(d-1-i) = d+i+1 by omega,show d-(d-1-i) = i+1 by omega]
  simp [D,map_dickson]

lemma final_ok {d r : ℕ} (hp : 2 ≤ p ∧ p < 65536) (he : finalRow d p = some r) :
    (halfZ d).map (Int.castRingHom (ZMod p)) = decode p r := by
  simp only [finalRow,Option.bind_eq_bind,Option.bind_eq_some_iff] at he
  obtain ⟨u,hu,he⟩ := he
  obtain ⟨ha,hb,hs⟩ := partial_row hp le_rfl hu
  have hlt : piece (2*d) d p < p := Nat.mod_lt _ (by omega)
  have hm := (mix_ok hp ha hb hlt (by decide : 2 ≤ 2) he).2
  have d0 : D p 0 = 2 := by norm_num [D]
  have d1 : D p 1 = X := by simp [D]
  rw [half_eq,hs,hm,part,Nat.sub_self,d0,d1,Nat.cast_ofNat,map_ofNat]
  ring

def halfTest (d p : ℕ) : Bool :=
  match finalRow d p with
  | some r => tested d p r
  | none => false

lemma half_ok {d p : ℕ} (h : halfTest d p = true) : NoFactors d (halfZ d) := by
  rw [halfTest] at h
  split at h
  next he =>
    have hp : 2 ≤ p ∧ p < 65536 := by
      simp only [tested,Bool.and_eq_true,decide_eq_true_iff] at h
      exact h.1.1.1.1.1.1.2
    exact tested_ok (half_degree d) (final_ok hp he) h
  contradiction

def witness (m : ℕ) : ℕ :=
  ( 0x4c10e2122f70265006d003d01510e7112bf0a6f0eb714b101250d790511052f00711ca3000d12231a3f06c517bf103904bd0305045d0971028d010d14e7033502f5052700590dc7097109351a030e2f0f4f07c903e507bb0a130a7b009d040904450dc70773022d005903a90005018d116903fb06c50a61033512cd00951afb06df06a117ff05db004904d5064d0f53051100ad0a750d2b0dd3042707db0cf10095000d07d305cf0c6d0eb1072706bb06790427123702650b2d0abd11630409000d064d080f08270bb900611f9d02bd1e710151065b009509ad02950b47018d0517010d055707bb0a7502dd064900c10089061f00c10175031d05b308bf1145049d04eb07b50977044307c30a6709f5008909850e9505770d870cc702ef0ae5035501a50493076111c301390ed500c50313015100350089059f093506c502e304491a23033502690c9103370061223102bd08510095011503b3000d009505b3003d0335023b04a9000d164500050751064d00350011033d018d062b036d05fb07cd0125036d04490095013902bd00e904bd020b0241004902dd0443009504fd01af00c103b301a500c1013d038b0089022d018d01cf00490071029505cf00ad010d04d5064d07cd016100710359009d000d01bb016103fb0035050901cf071f0277017b03ad01c901a5009d0005037701f702ef000d127103b900fb016f03d70101007101af01df00ef01bb01e701fd003d009501bb017b01eb015d02930089013d0035006100c100710455000501f700c5006d00950035003500350167006d004900590071002500250011000501250035000d0025000d000d00490005000d004f00170005000d000300000000 >>> (16*m))%65536

def halfOK (m : ℕ) := halfTest m (witness m)


set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 50000 in
lemma batch11 (m : ℕ) (lo : 11 ≤ m) (hi : m < 111) : halfOK m = true := by
  interval_cases m <;> decide +kernel

set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 50000 in
lemma batch111 (m : ℕ) (lo : 111 ≤ m) (hi : m < 171) : halfOK m = true := by
  interval_cases m <;> decide +kernel

set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 50000 in
lemma batch171 (m : ℕ) (lo : 171 ≤ m) (hi : m < 211) : halfOK m = true := by
  interval_cases m <;> decide +kernel

set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 50000 in
lemma batch211 (m : ℕ) (lo : 211 ≤ m) (hi : m < 241) : halfOK m = true := by
  interval_cases m <;> decide +kernel

set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 50000 in
lemma batch241 (m : ℕ) (lo : 241 ≤ m) (hi : m < 267) : halfOK m = true := by
  interval_cases m <;> decide +kernel

set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 50000 in
lemma batch267 (m : ℕ) (lo : 267 ≤ m) (hi : m < 290) : halfOK m = true := by
  interval_cases m <;> decide +kernel

set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 50000 in
lemma batch290 (m : ℕ) (lo : 290 ≤ m) (hi : m < 311) : halfOK m = true := by
  interval_cases m <;> decide +kernel

lemma all_ok (m : ℕ) (lo : 11 ≤ m) (hi : m < 311) : halfOK m = true := by
  by_cases h111 : m < 111
  · exact batch11 m (by omega) h111
  by_cases h171 : m < 171
  · exact batch111 m (by omega) h171
  by_cases h211 : m < 211
  · exact batch171 m (by omega) h211
  by_cases h241 : m < 241
  · exact batch211 m (by omega) h241
  by_cases h267 : m < 267
  · exact batch241 m (by omega) h267
  by_cases h290 : m < 290
  · exact batch267 m (by omega) h290
  exact batch290 m (by omega) hi

lemma half_result (m : ℕ) (lo : 11 ≤ m) (hi : m < 311) : NoFactors m (halfZ m) :=
  half_ok (p:=witness m) (all_ok m lo hi)

end PackedFib

theorem OMA.solution : OMA.R_oeis_a010048_R2_H3_R1_H1_R1_H2_R1.H1 := by
  intro m hlo hhi _
  exact PackedFib.half_result m hlo (by omega)

