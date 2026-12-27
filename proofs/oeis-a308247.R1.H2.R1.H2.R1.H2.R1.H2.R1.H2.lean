import OMAReductions.R_oeis_a308247_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a308247.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction oeis-a308247.R1.H2.R1.H2.R1.H2.R1.H2.R1
-- Credit: @Cameron-Lyons
-- H2 := ∀ d : ℕ, 0 < d → d < 186323681 →     (∀ p < 38, Nat.Prime p → ¬ p ∣ d) →     ∃ x ∈ Nat.smoothNumbers 38, ∃ y ∈ Nat.smoothNumbers 38, x = y + d ∧ x ≤ 4096 * 186323681

-- Source: Esteban Crespi de Valldaura, https://oeis.org/A308247
-- Source: my sharp height results for 23, 29 and 31, https://lefttosolve.com/r/146713
-- https://lefttosolve.com/r/146929 and https://lefttosolve.com/r/147088
-- Credit: @TataSatyaPratheek for the prime-power fold
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a308247.R1.H1.lean (via LTS Wiki)
-- Credit: @vavo for the primorial divisibility test
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a308247.R1.H2.R1.H1.lean (via LTS Wiki)
-- Credit: @evelyn-pearce3 for the example at 176182187 and the earlier computational proof
-- Source: https://github.com/evelyn-pearce3/open-math-agents/tree/ee54305c0777281d1b76fd0f550733b9c0d1a39b/research/oeis-a308247/six-terms
-- The original statement and reductions are due to @Dugongue,
-- @evelyn-pearce3 and @jeremymccartycollective-ai.

/-!
# The exact worst-case height for differences of 37-smooth numbers

For each positive integer d < 186323681, minimize x over positive 37-smooth
x and y with x = y+d. The maximum of these minima is 11194921562.
It occurs only at d = 176182187, for which the first pair is

    11194921562 = 2 * 11 * 19 * 29 * 31^4
    11018739375 = 3^2 * 5^4 * 7 * 23^4.

The same maximum holds for the smaller set of d in the statement.

## Coverage by blocks

Let W = 2^24, Y = 4W-1 and B = 2^18. A term for x has exponent x,
and a term for y has exponent Y-y. Their product has exponent Y+d.
We build the inputs from 34771 seeds, at the twelve scales 2^i 3^j 5^k
with i < 3 and j,k < 2. The decoder stores gaps and reuses subtrees.
Every operand is checked by divisibility into the 40th power of the
primorial. The proof needs no hypothesis on how the seeds were found.

For d in (a,a+W] use two products indexed by 0 ≤ k < 2. The first
operand starts at a+kW and spans 2W places. The reversed second
operand starts at (3-k)W and spans W places. Thus both products
start at a+3W. We add directly checked terms for 10820 more differences. Their gaps and second operands are packed
in short runs with two radices.

## Why a nonzero digit is sufficient

Bag.split_missing bounds the lower terms if a digit is absent.
We mask each first operand to retain only the low bit of each digit.
Below a missing digit i this leaves at most (B^i-1)/(B-1). This
estimate is stable under translating by a power of B. Thus we count
only second operands and extra terms when ruling out carries. With
fewer than B-1 such terms, a missing digit cannot receive a carry.
Four shifts and unions test the low 16 bits of all digits at once.

## Minimality and the boundary

In the other direction every smooth x below 2^40 passes the test.
An exhaustive prime-power traversal in groups indexed by the powers
of 2, 3 and 5 rules out y up to 11018739374 for the critical difference.
It also rules out x up to 763181797376 at d = 186323681. This last
statement is bounded. Unbounded exclusion is a separate hypothesis.
-/

namespace S37

def check (x : ℕ) := Nat.beq (Nat.mod (Nat.pow 7420738134810 40) x) 0
def cap (d : ℕ) := bif Nat.beq d 176182187 then 11194921562 else 11194921561
def testX (i _ : ℕ) := check i && Nat.ble i 268435455
def testY (i _ : ℕ) := Nat.ble i 67108863 && check (Nat.sub 67108863 i)
def extra (s y : ℕ) :=
  let d := Nat.sub s 67108863
  Nat.ble 67108863 s && check y && check (Nat.add y d) && Nat.ble (Nat.add y d) (cap d)

def times (d z : ℕ) := Nat.shiftLeft z (Nat.mul 18 d)

inductive Tape where
  | nil
  | point (y : ℕ)
  | run (n w scale data : ℕ)
  | pair (delta : ℕ) (a b : Tape)

def series (ok : ℕ → Bool) (w scale : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n+1, data, base =>
    let d := Nat.mul scale (Nat.mod data (Nat.shiftLeft 1 w))
    let i := Nat.add base d
    bif ok i then times d (Nat.add 1 (series ok w scale n (Nat.shiftRight data w) i)) else 0

def read (ok : ℕ → ℕ → Bool) : Tape → ℕ → ℕ
  | .nil, _ => 0
  | .point y, z => bif ok z y then 1 else 0
  | .run n w s t, z => series (fun i => ok i 0) w s n t z
  | .pair d a b, z => Nat.add (read ok a z) (times d (read ok b (Nat.add z d)))

def weight : Tape → ℕ
  | .nil => 0
  | .point _ => 1
  | .run n _ _ _ => n
  | .pair _ a b => Nat.add (weight a) (weight b)

/- The input is a collection of short gap codes. A code can be used
at several scales and in either order. The logical argument works for
every Tape, so correctness of the decoding strategy is unnecessary. -/
inductive Code where
  | row (first last n w data : ℕ)
  | b (a b : Code)

def flip (w : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | n+1, data, acc => flip w n (Nat.shiftRight data w)
      (Nat.add (Nat.shiftLeft acc w) (Nat.mod data (Nat.shiftLeft 1 w)))

def join (a b : ℕ × Tape) : ℕ × Tape :=
  (a.1,.pair (Nat.sub b.1 a.1) a.2 b.2)

def decode (rev : Bool) (s : ℕ) : Code → ℕ × Tape
  | .row x y n w t =>
    bif rev then (Nat.mul s y,.run (n+1) w s (Nat.shiftLeft (flip w n t 0) w))
    else (Nat.mul s x,.run (n+1) w s (Nat.shiftLeft t w))
  | .b a b =>
    let u := decode rev s a
    let v := decode rev s b
    bif rev then (v.1,.pair (Nat.sub v.1 u.1) v.2 u.2) else join u v

def forward (base scale : ℕ) (c : Code) :=
  let p := decode false scale c
  Tape.pair (Nat.sub p.1 base) .nil p.2

def backward (base scale : ℕ) (c : Code) :=
  let p := decode true scale c
  Tape.pair (Nat.sub (Nat.sub 67108863 base) p.1) .nil p.2

end S37

namespace S37

/- A Bag P v n certifies that v is a sum of at most n powers of B,
with each exponent satisfying P. Occurrences may repeat. -/
def B : ℕ := 2^18
lemma Bpos : 0 < B := by decide

lemma times_eq (d z : ℕ) : times d z = B^d * z := by
  change z <<< (18*d) = (2^18)^d * z
  rw [Nat.shiftLeft_eq,pow_mul,mul_comm]

inductive Bag (P : ℕ → Prop) : ℕ → ℕ → Prop where
  | nil (n : ℕ) : Bag P 0 n
  | unit {i : ℕ} (hi : P i) : Bag P (B^i) 1
  | add {x y n m : ℕ} (a : Bag P x n) (b : Bag P y m) : Bag P (x+y) (n+m)

variable {P Q R : ℕ → Prop} {x y n m : ℕ}

lemma Bag.up (h : Bag P x n) (d : ℕ) (f : ∀ i, P i → Q (d+i)) :
    Bag Q (B^d * x) n := by
  induction h with
  | nil n => rw [mul_zero];exact .nil n
  | @unit i hi => rw [← pow_add];exact .unit (f i hi)
  | add _ _ ha hb => rw [mul_add];exact .add ha hb

lemma Bag.change (h : Bag P x n) (f : ∀ i, P i → Q i) : Bag Q x n := by
  induction h with
  | nil n => exact .nil n
  | @unit i hi => exact .unit (f i hi)
  | add _ _ ha hb => exact .add ha hb

/- If d is absent, write the number as a multiple of B^(d+1)
plus a remainder whose size is bounded by the number of terms.
The extra factor of B makes the bound valid also at d = 0. -/
lemma Bag.split_missing (h : Bag P x n) {d : ℕ} (hd : ¬ P d) :
    ∃ u v, x = v + B^(d+1)*u ∧ B*v ≤ n*B^d := by
  induction h with
  | nil n => exact ⟨0,0,by simp,by simp⟩
  | @unit i hi =>
    rcases lt_or_gt_of_ne (show i ≠ d from fun e => hd (e ▸ hi)) with hl | hg
    · refine ⟨0,B^i,by simp,?_⟩
      rw [one_mul,← pow_succ']
      exact Nat.pow_le_pow_right Bpos hl
    · obtain ⟨u,hu⟩ := pow_dvd_pow B (show d+1 ≤ i from hg)
      exact ⟨u,0,by simpa using hu,by simp⟩
  | add _ _ ha hb =>
    obtain ⟨s,t,ht,ha⟩ := ha
    obtain ⟨u,v,hv,hb⟩ := hb
    refine ⟨s+u,t+v,?_,?_⟩
    · rw [ht,hv,mul_add]
      ac_rfl
    · rw [mul_add,add_mul]
      exact Nat.add_le_add ha hb

end S37

namespace S37

def supported (f : ℕ → ℕ → Bool) (base i : ℕ) := ∃ y, f (base+i) y = true

lemma shifted {f : ℕ → ℕ → Bool} {z d v n : ℕ}
    (h : Bag (supported f (z+d)) v n) : Bag (supported f z) (times d v) n := by
  rw [times_eq]
  apply h.up
  intro i hi
  simpa only [supported,add_assoc] using hi

lemma singleton {f : ℕ → ℕ → Bool} {z y : ℕ} (h : f z y = true) :
    Bag (supported f z) 1 1 := by
  have hi : supported f z 0 := ⟨y,h⟩
  simpa only [pow_zero] using (Bag.unit hi)

lemma series_ok (f : ℕ → ℕ → Bool) (w scale n data z : ℕ) :
    Bag (supported f z) (series (fun i => f i 0) w scale n data z) n := by
  induction n generalizing data z with
  | zero => exact .nil 0
  | succ n ih =>
    let d := Nat.mul scale (Nat.mod data (Nat.shiftLeft 1 w))
    rw [series]
    change Bag (supported f z) (bif f (z+d) 0 then
      times d (1 + series (fun i => f i 0) w scale n (Nat.shiftRight data w) (z+d)) else 0) (n+1)
    cases he : f (z+d) 0 with
    | false => exact .nil _
    | true =>
      rw [cond_true,Nat.add_comm n 1]
      exact shifted (.add (singleton he) (ih _ _))

lemma read_ok (f : ℕ → ℕ → Bool) (t : Tape) (z : ℕ) :
    Bag (supported f z) (read f t z) (weight t) := by
  induction t generalizing z with
  | nil => exact .nil _
  | run n w s x => exact series_ok f w s n x z
  | pair d a b ha hb => exact .add (ha z) (shifted (d:=d) (hb _))
  | point y =>
    rw [read]
    cases he : f z y with
    | false => exact .nil _
    | true => exact singleton he

end S37

namespace S37

structure Data (f : ℕ → ℕ → Bool) (z : ℕ) where
  value : ℕ
  terms : ℕ
  cert : Bag (supported f z) value terms

def piece {f : ℕ → ℕ → Bool} {z : ℕ} (t : Tape) (n v : ℕ)
    (hw : weight t = n) (hv : v = read f t z) : Data f z :=
  ⟨v,n,by rw [hv,← hw];exact read_ok f t z⟩

def fuse {f : ℕ → ℕ → Bool} {z : ℕ} (d : ℕ) (a : Data f z) (b : Data f (z+d)) :
    Data f z :=
  ⟨a.value + times d b.value, a.terms + b.terms, .add a.cert (shifted b.cert)⟩

end S37

namespace S37

def spread : ℕ → ℕ → ℕ
  | 0, v => v
  | n+1, v => spread n (v ||| (v >>> (Nat.shiftLeft 1 n)))

/- The low bit in each of l successive base-B digits. -/
def ones (l : ℕ) := (times l 1 - 1) / (B - 1)

lemma ones_spec (l : ℕ) : (B-1)*ones l + 1 = B^l := by
  have h : ∃ s, (B-1)*s+1 = B^l := by
    induction l with
    | zero => exact ⟨0,by simp⟩
    | succ l ih =>
      obtain ⟨s,hs⟩ := ih
      refine ⟨1+B*s,?_⟩
      rw [pow_succ',← hs]
      have hB : B = B-1+1 := (Nat.sub_add_cancel Bpos).symm
      generalize B-1 = u at hB ⊢
      rw [hB]
      ring
  obtain ⟨s,hs⟩ := h
  unfold ones
  rw [times_eq,mul_one,← hs,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by decide : 0 < B-1)]

lemma ones_succ (l : ℕ) : ones (l+1) = 1 + B*ones l := by
  have h := ones_spec (l+1)
  rw [pow_succ',← ones_spec l] at h
  change 262143 * ones (l+1) + 1 = 262144 * (262143 * ones l + 1) at h
  change ones (l+1) = 1 + 262144*ones l
  omega

lemma ones_bit {i l : ℕ} (h : i < l) : (ones l).testBit (18*i) = true := by
  induction l generalizing i with
  | zero => omega
  | succ l ih =>
    rw [ones_succ]
    cases i with
    | zero =>
      rw [mul_zero,Nat.testBit_zero,Nat.add_mod,Nat.mul_mod,show B%2 = 0 from rfl,zero_mul]
      decide
    | succ i =>
      rw [Nat.mul_succ,Nat.testBit_add]
      have he : (1 + B*ones l)/B = ones l := by
        rw [Nat.add_mul_div_left _ _ Bpos,Nat.div_eq_of_lt (by decide : 1 < B),zero_add]
      change ((1+B*ones l)/B).testBit (18*i) = true
      rw [he]
      exact ih (by omega)

lemma spread_find {n v k : ℕ} (h : (spread n v).testBit k = true) :
    ∃ i, k ≤ i ∧ i < k+2^n ∧ v.testBit i = true := by
  induction n generalizing v with
  | zero => exact ⟨k,le_rfl,by omega,h⟩
  | succ n ih =>
    rw [spread] at h
    obtain ⟨i,hl,hu,hi⟩ := ih h
    rw [Nat.testBit_or,Nat.testBit_shiftRight,Bool.or_eq_true] at hi
    rw [pow_succ]
    rcases hi with hi|hi
    · exact ⟨i,hl,by omega,hi⟩
    · have he : Nat.shiftLeft 1 n = 2^n := (Nat.shiftLeft_eq 1 n).trans (one_mul _)
      rw [he] at hi
      exact ⟨2^n+i,by omega,by omega,hi⟩

lemma selected {v : ℕ} {l i : ℕ} (h : spread 4 v &&& ones l = ones l) (hi : i < l) :
    ∃ j, 18*i ≤ j ∧ j < 18*(i+1) ∧ v.testBit j = true := by
  have h1 := congrArg (fun a : ℕ => a.testBit (18*i)) h
  change (spread 4 v &&& ones l).testBit (18*i) = (ones l).testBit (18*i) at h1
  rw [Nat.testBit_and,ones_bit hi,Bool.and_true] at h1
  obtain ⟨j,hj,hu,hb⟩ := spread_find h1
  exact ⟨j,hj,by omega,hb⟩

end S37

namespace S37

/- In an absent slot the lower part of the number, multiplied by B-1,
is at most n times the place value. We will use n equal to the number
of second operands, even if the product represents many more pairs. -/
def Bounded (P : ℕ → Prop) (x n : ℕ) : Prop :=
  ∀ d, ¬P d → ∃ u v, x = v + B^(d+1)*u ∧ (B-1)*v ≤ n*B^d

variable {P Q R : ℕ → Prop} {x y n m : ℕ}

lemma Bag.bound (h : Bag P x n) : Bounded P x n := by
  intro d hd
  obtain ⟨u,v,he,hv⟩ := h.split_missing hd
  exact ⟨u,v,he,(Nat.mul_le_mul_right v (Nat.sub_le B 1)).trans hv⟩

lemma Bounded.add (a : Bounded P x n) (b : Bounded P y m) :
    Bounded P (x+y) (n+m) := by
  intro d hd
  obtain ⟨s,t,ht,ha⟩ := a d hd
  obtain ⟨u,v,hv,hb⟩ := b d hd
  refine ⟨s+u,t+v,?_,?_⟩
  · rw [ht,hv,mul_add]
    ac_rfl
  · rw [mul_add,add_mul]
    exact Nat.add_le_add ha hb

lemma Bounded.up (a : Bounded P x n) (i : ℕ) (f : ∀ j, P j → Q (j+i)) :
    Bounded Q (x * B^i) n := by
  intro d hd
  by_cases hi : i ≤ d
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
    obtain ⟨u,v,he,hv⟩ := a j (fun h => hd (by rw [add_comm]; exact f j h))
    refine ⟨u,v*B^i,?_,?_⟩
    · rw [he,add_assoc i j 1,pow_add B i (j+1)]
      ring
    · rw [pow_add,← mul_assoc,mul_comm (B^i),← mul_assoc]
      exact Nat.mul_le_mul_right _ hv
  · obtain ⟨u,hu⟩ := pow_dvd_pow B (by omega : d+1 ≤ i)
    exact ⟨x*u,0,by rw [hu]; ring,by simp⟩

lemma Bounded.prod (a : Bounded P x 1) (b : Bag Q y m)
    (f : ∀ i j, P i → Q j → R (i+j)) : Bounded R (x*y) m := by
  induction b with
  | nil k => rw [mul_zero]; exact (Bag.nil k).bound
  | @unit i hi => exact a.up i (fun j hj => f j i hj hi)
  | add _ _ ha hb => rw [mul_add]; exact ha.add hb

lemma mask_bound (l d : ℕ) : (B-1)*(ones l % B^d) ≤ B^d := by
  rcases le_total l d with h | h
  · refine (Nat.mul_le_mul_left _ (Nat.mod_le _ _)).trans ?_
    exact (Nat.le.intro (ones_spec l)).trans (Nat.pow_le_pow_right Bpos h)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  have he : ones (d+j) = ones d + B^d * ones j := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < B-1)
    suffices e : (B-1)*ones (d+j) + 1 = (B-1)*(ones d + B^d * ones j) + 1 from
      Nat.add_right_cancel e
    rw [ones_spec,pow_add]
    calc
      B^d * B^j = B^d * ((B-1)*ones j+1) := by rw [ones_spec]
      _ = (B-1)*ones d + 1 + (B-1) * (B^d * ones j) := by
        rw [ones_spec d]; ring
      _ = _ := by ring
  rw [he,Nat.add_mul_mod_self_left]
  exact (Nat.mul_le_mul_left _ (Nat.mod_le _ _)).trans (Nat.le.intro (ones_spec d))

/-- Projecting the first operand to one bit per slot reduces its bound
to one. No assumption that its input list is duplicate-free is needed. -/
lemma Bag.project (a : Bag P x n) (l : ℕ) (small : n < B) :
    Bounded P (x &&& ones l) 1 := by
  intro d hd
  obtain ⟨u,v,he,hv⟩ := a.split_missing hd
  have hv' : v < B^d :=
    Nat.lt_of_mul_lt_mul_left (hv.trans_lt (Nat.mul_lt_mul_of_pos_right small (pow_pos Bpos d)))
  have hv2 := hv'.trans_le (Nat.pow_le_pow_right Bpos (Nat.le_succ d))
  have hm : x % B^(d+1) = v := by
    rw [he,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hv2]
  let p := x &&& ones l
  have mask (k : ℕ) : p % B^k = x % B^k &&& ones l % B^k := by
    dsimp only [p,B]
    rw [← pow_mul,Nat.and_mod_two_pow]
  have hp : p % B^(d+1) < B^d := by
    rw [mask,hm]
    exact Nat.and_le_left.trans_lt hv'
  have eq : p % B^(d+1) = p % B^d :=
    (Nat.mod_eq_of_lt hp).symm.trans (Nat.mod_mod_of_dvd _ (pow_dvd_pow B (Nat.le_succ d)))
  refine ⟨p/B^(d+1),p%B^(d+1),(Nat.mod_add_div p _).symm,?_⟩
  rw [one_mul,eq,mask]
  exact (Nat.mul_le_mul_left _ Nat.and_le_right).trans (mask_bound l d)


lemma Bounded.recover (h : Bounded P x n) (hn : n < B-1) {d i : ℕ}
    (lo : 18*d ≤ i) (hi : i < 18*(d+1)) (hbit : x.testBit i = true) : P d := by
  by_contra hd
  obtain ⟨u,v,he,hv⟩ := h d hd
  have hv' : v < B^d :=
    Nat.lt_of_mul_lt_mul_left (hv.trans_lt (Nat.mul_lt_mul_of_pos_right hn (pow_pos Bpos d)))
  have hv2 : v < B^(d+1) := hv'.trans_le (Nat.pow_le_pow_right Bpos (Nat.le_succ d))
  have hm : x % 2^(18*(d+1)) = v := by
    rw [pow_mul,he]
    change (v + B^(d+1)*u) % B^(d+1) = v
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hv2]
  have h0 : v.testBit i = false := Nat.testBit_eq_false_of_lt
    (hv'.trans_le (by rw [B,← pow_mul];exact Nat.pow_le_pow_right (by decide) lo))
  have h1 := congrArg (fun a : ℕ => a.testBit i) hm
  simp [Nat.testBit_mod_two_pow,hi,hbit,h0] at h1

end S37

namespace S37

def powers (N p : Nat) (f : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, s =>
    bif Nat.ble s N then (f s ||| powers N p f k (Nat.mul s p)) else 0

def collect (N : Nat) (f : Nat → Nat) : List Nat → Nat → Nat
  | [], s => f s
  | p :: ps, s => powers N p (collect N f ps) 40 s

abbrev Good (x : ℕ) : Prop := x ∈ Nat.smoothNumbers 38
def product : Nat := 7420738134810
lemma good_of_check {x : ℕ} (h : check x = true) : Good x := by
  have hp : Good product := by
    rw [Good,Nat.mem_smoothNumbers]
    decide +kernel
  have hpow : ∀ k, Good (product^k) := by
    intro k
    induction k with
    | zero => rw [pow_zero];exact Nat.mem_smoothNumbers_of_lt (by decide) (by decide)
    | succ k ih => rw [pow_succ];exact Nat.mul_mem_smoothNumbers ih hp
  apply Nat.mem_smoothNumbers_of_dvd (hpow 40)
  exact Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp h)

def Rep (d bound : ℕ) : Prop :=
  ∃ x ∈ Nat.smoothNumbers 38, ∃ y ∈ Nat.smoothNumbers 38, x = y+d ∧ x ≤ bound

lemma Rep.mono {d a b : ℕ} (h : Rep d a) (hab : a ≤ b) : Rep d b := by
  obtain ⟨x,hx,y,hy,he,hb⟩ := h
  exact ⟨x,hx,y,hy,he,hb.trans hab⟩

lemma cap_bounds (d : ℕ) : 268435455 ≤ cap d ∧ cap d ≤ 11194921562 := by
  unfold cap
  cases Nat.beq d 176182187 <;> decide

end S37

namespace S37

/- For the lower bound on the optimal cap we need *completeness*, both
for the divisibility test and for the full traversal. No list of seeds
occurs in either of these implications. -/

def other : List ℕ := [37,31,29,23,19,17,13,11,7]
def core : List ℕ := 5 :: other
def odds : List ℕ := 3 :: core
def primes : List ℕ := 2 :: odds

lemma prime_table {p : ℕ} (hp : p.Prime) (hlt : p < 38) : p ∣ product ∧ p ∈ primes := by
  have table : ∀ q : Fin 38, Nat.Prime q.val → q.val ∣ product ∧ q.val ∈ primes := by
    decide +kernel
  exact table ⟨p,hlt⟩ hp

lemma shrink {p u b : ℕ} (hp : 2 ≤ p) (hu : p * u < 2^(b+1)) : u < 2^b := by
  rw [pow_succ'] at hu
  have := Nat.mul_le_mul_right u hp
  omega

lemma divides_power {b z : ℕ} (hz : Good z) (hl : z < 2^b) : z ∣ product^b := by
  induction b generalizing z with
  | zero =>
    have := Nat.ne_zero_of_mem_smoothNumbers hz
    rw [pow_zero] at hl
    omega
  | succ b ih =>
    by_cases ho : z = 1
    · rw [ho];exact one_dvd _
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd ho
    have hdiv := (prime_table hp (Nat.mem_smoothNumbers'.mp hz p hp hd)).1
    obtain ⟨u,rfl⟩ := hd
    have hu : Good u := Nat.mem_smoothNumbers_of_dvd hz (dvd_mul_left _ _)
    rw [pow_succ']
    exact Nat.mul_dvd_mul hdiv (ih hu (shrink hp.two_le hl))

lemma check_of_good {x : ℕ} (h : Good x) (hu : x < 2^40) : check x = true :=
  Nat.beq_eq.mpr (Nat.mod_eq_zero_of_dvd (divides_power h hu))

def Factors (ps : List ℕ) (t : ℕ) : Prop :=
  0 < t ∧ ∀ p, p.Prime → p ∣ t → p ∈ ps

lemma collect_complete {N z : ℕ} {f : ℕ → ℕ} (hN : N < 2^40) (hz : z ≤ N)
    (hf : (f z).testBit 0 = true) :
    ∀ ps : List ℕ, (∀ p ∈ ps, 2 ≤ p) → ∀ s t, 0 < s → z = s*t → Factors ps t →
      (collect N f ps s).testBit 0 = true := by
  intro ps
  induction ps with
  | nil =>
    intro _ s t _ he ht
    have ho : t = 1 := by
      by_contra hn
      obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hn
      exact List.not_mem_nil (ht.2 p hp hd)
    rw [ho,mul_one] at he
    rw [collect,← he]
    exact hf
  | cons p ps ih =>
    intro hps
    have hp := hps p List.mem_cons_self
    have aux : ∀ b s t, 0 < s → z = s*t → Factors (p::ps) t → t < 2^b →
        (powers N p (collect N f ps) b s).testBit 0 = true := by
      intro b
      induction b with
      | zero =>
        intro s t _ _ ht hl
        rw [pow_zero] at hl
        exact False.elim (Nat.not_lt.mpr ht.1 hl)
      | succ b step =>
        intro s t hs he ht hl
        have hsN : s ≤ N := (Nat.le_mul_of_pos_right s ht.1).trans (he ▸ hz)
        rw [powers,show Nat.ble s N = true from Nat.ble_eq.mpr hsN,cond_true,
          Nat.testBit_or,Bool.or_eq_true]
        by_cases hd : p ∣ t
        · right
          obtain ⟨u,rfl⟩ := hd
          refine step _ u (Nat.mul_pos hs (by omega : 0 < p)) ?_ ?_ (shrink hp hl)
          · exact he.trans (Nat.mul_assoc s p u).symm
          · refine ⟨Nat.pos_of_ne_zero ?_,fun q hq hdu => ht.2 q hq (hdu.trans (dvd_mul_left _ _))⟩
            intro hu
            have := ht.1
            simp [hu] at this
        · left
          refine ih (fun q hq => hps q (List.mem_cons_of_mem _ hq)) s t hs he ⟨ht.1,?_⟩
          intro q hq hdq
          rcases List.mem_cons.mp (ht.2 q hq hdq) with heq|hin
          · exact False.elim (hd (heq ▸ hdq))
          · exact hin
    intro s t hs he ht
    exact aux 40 s t hs he ht (lt_of_le_of_lt (Nat.le_mul_of_pos_left t hs) (he ▸ hz.trans_lt hN))

lemma all_factors {z : ℕ} (hz : Good z) : Factors primes z :=
  ⟨Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers hz),
    fun p hp hd => (prime_table hp (Nat.mem_smoothNumbers'.mp hz p hp hd)).2⟩

end S37

namespace S37

def t0 : Code := (.b (.b
  (.row 1 153 31 4 2114484525836645223858670043817713942) (.b
  (.row 161 377 31 5 23641936932994207608434477984571533728756830280)
  (.row 391 725 31 5 17530251296545825045183904320142022582429356385))) (.b
  (.row 728 1224 31 6 12720372717868267617463824068180298382605965805585505153) (.b
  (.row 1225 1813 31 6 20618164283989879416391281396241725792828969185573425278)
  (.row 1827 2093 16 6 6503869869353084650651140317))))
def t1 : Code := (.b
  (.row 2197 2783 31 6 59938376813442939941820714854172162274691145445610395075) (.b
  (.row 2821 3553 31 6 38531717332786579389692657866119304114345096734276593052)
  (.row 3575 4329 30 7 219669008433175351116154332918020890066203277597824581750035849)))
def t2 : Code := (.b
  (.row 4375 5184 31 7 15735850616179863945189400200927938145275587084363658115596829340) (.b
  (.row 5225 6237 31 7 61208932697810550777134963036753059611796154465035473910455507470)
  (.row 6253 6552 11 7 31952501431419388596264)))
def t3 : Code := (.b
  (.row 6561 7657 31 7 56041909455147809123062876176939701846881997533170707613624698070)
  (.row 7659 8712 28 7 6480469083327140329091651083970686032471795504706656327325))
def t4 : Code := (.b
  (.row 8959 10143 31 7 112206710626037895184871051385327545471913034526225161785058641954)
  (.row 10175 10829 15 8 68378354955011554549969180762322754))
def t5 : Code := (.b
  (.row 10925 12325 31 8 7133386320087585827230010420947564757899252823754859946007097878499560200)
  (.row 12376 13041 13 8 2225119903118140756706956674065))
def t6 : Code := (.b
  (.row 13167 14725 31 8 130816386066040280548721242424795003818691390351166759854632599651272307208) (.b
  (.row 14848 16443 31 8 78169730647525354340443891434078638670983721663545465914621716177053229080)
  (.row 16456 17325 13 8 1811803036568251430177601315704)))
def t7 : Code := (.b
  (.row 17575 19208 31 8 86735332878055598455080708808173040642265583247497238724862627662160920833) (.b
  (.row 19343 21175 31 8 60275301269626748709408454933504970393504302317508826484710522706215389472)
  (.row 21275 21824 8 7 17706522732769957)))
def t8 : Code := (.b
  (.row 21879 24167 31 8 17871403399131864763784563015978257840128579704568655193612085804425230353)
  (.row 24200 26163 29 8 2482752527982458967216119208614074723912640661067220921569879653394963))
def t9 : Code := (.b
  (.row 26257 28611 31 9 21014016316147633669176875845301065418876868929377513837049363370111994968260483626) (.b
  (.row 28672 31096 31 8 65571311986583811696419615754755870824966931496274651892646871735367809539)
  (.row 31117 32725 17 9 938406475688755668187604076285425474942073952)))
def t10 : Code := (.row 32768 34937 27 9 6188346570643657418946996285110854624625013787106220623719731950053025875)
def t11 : Code := (.b (.b
  (.row 34969 37791 31 9 180792326585504872183389305082037576511693361602259900345139845750706910363549442574)
  (.row 37944 40579 31 9 542719355071217737812217690040183562353262524341439034904582991028180548953643162641)) (.b
  (.row 40600 43400 31 9 30802827179658133805790700070476205951333332009734254778912100983050697384615774784)
  (.row 43659 43681 1 5 22)))
def t12 : Code := (.b
  (.row 43771 46552 31 9 43834796421507995234884637916201152931156342135476917408004017352688254702521480861) (.b
  (.row 46575 49896 31 9 324875006428727772763249584714420860107505559525419197355007767245797461902107897873)
  (.row 50024 52416 26 9 2431265287345087084152486366166566013025468800716340753833808823686773)))
def t13 : Code := (.b (.b
  (.row 52479 55800 31 9 427683111463966895498274916167566445308258518236949827651990898556171719971603264009)
  (.row 55825 59200 31 9 286769668198060798244601593849636654943498582226101784140967479911742244797443022424)) (.b
  (.row 59432 62775 31 9 58927740778212075868590291491728923605551542283348939016339257118401333859412642456)
  (.row 62951 65527 23 10 187359106186541803845722140870806916643166256593734554431408477095024)))
def t14 : Code := (.b
  (.row 65569 69192 31 9 495220549631633988716296042565281448197611068196153031972601873559113385964033570198)
  (.row 69223 69696 6 8 70382167445393))
def t15 : Code := (.b (.b
  (.row 70091 74008 31 9 21403967677167655165383182356948688991376564925730800615442360408163540641283382538)
  (.row 74152 77824 31 9 727289773251797040214034656932509941631075070900856392672543714626924385223154626783)) (.b
  (.row 77841 82432 31 9 121850523709676332989341537479007027929031854949165497382381722998109582210289976006) (.b
  (.row 82467 86275 31 10 4125917172029076098259264027087182267482267176189089161648983848800762314831832336312603765)
  (.row 86411 86913 5 8 576003205237))))
def t16 : Code := (.b (.b
  (.row 87400 91287 31 9 372385333154615530044825787825879693490176484526135876513196582636037422912687315507)
  (.row 91333 96200 31 10 749647296487743008277086237161090428381813827815831840525719656008315929091348969222811764978)) (.b
  (.row 96237 100625 31 10 196450898529218253023694699747694592686337768312320242379854842390706605954174100392507498684)
  (.row 100672 104377 24 10 82822774674078784863153905393644967871559096730665249060631439280777263)))
def t17 : Code := (.b (.b
  (.row 104975 109417 31 10 85569978319347970867024973358472456312252740489768397196601773316892316958634053993622562000) (.b
  (.row 109503 114057 31 10 1026970602789020864268796259139605254104369497423151750824908161883749610673935721401617533961)
  (.row 114219 118976 31 10 344305239893972933275521249743365645883273635490010751230642742380724404865128690735253570700))) (.b
  (.row 119025 124659 31 10 163144900643471039584356268257814496152493960703229472911039739851274261519900626291506922590) (.b
  (.row 124729 129591 31 10 112164481929511336174080286629440947214170435869378197415080966595691510172763772108954362926)
  (.row 129600 130975 9 9 1317845307691190232719593))))
def t18 : Code := (.b
  (.row 131192 136648 31 10 315991313075264971432098422709962759273938959472598605419744080897068716327470316911104969997)
  (.row 137011 139601 13 10 263698866056119847871549409121311805704))
def t19 : Code := (.b (.b
  (.row 140049 145000 31 10 152952946453893586235761767966814014966161448007173881008274972142503437477590671593492718119) (.b
  (.row 145475 150903 31 10 421899579110174134169702271604410010007262036258731099165908905405650020353625531701733136392)
  (.row 151263 157325 31 10 119507277492385902633285659252359534055375824411214321731287930739436564364351638028210433286))) (.b
  (.row 157339 162925 31 10 28755974394942834496142971930917331394952502028270957030688063307200911630313310573036757226) (.b
  (.row 163096 169169 31 11 89708357425799745112470258624515560670920791807745341593656659176684635382806207153098064284015286301)
  (.row 169400 174592 26 10 392662751029298089372444793754668160091450842160725103530077635307231789083781))))
def t20 : Code := (.b (.b
  (.row 175032 181016 31 10 34880419924080441920222023360972340337213961754834033333651107367999782388916533282803293320) (.b
  (.row 181337 187200 31 10 27103401518256454636942458697064732918606450616151094225759255085870838443378317426626476142)
  (.row 187272 194481 31 10 1299810274325123113405855684126717290889618835600077641395156185676113445106058849765550291097))) (.b
  (.row 194579 201875 31 11 2244251685788219991184178611670702527359280539850401649722140210520110587539713642480287614708532439544) (.b
  (.row 202027 208537 31 10 312181803419598320320714417950968699533754625365744370664525780021981776889657271313142663416)
  (.row 208568 209525 5 10 54995069271681))))
def t21 : Code := (.b (.b
  (.row 210056 217152 31 10 769057127234728310060391337722107025686029923453808901152865170801732268518206958932632734861)
  (.row 217217 225216 31 10 564486229170719264176243502700979510075580792274316003636503849141731311978520122327638829252)) (.b
  (.row 225225 232713 31 11 354488499767177572168080201490459507292290489159157646701450093965231827479003616777358361169343068335) (.b
  (.row 232841 240448 31 10 609243509555584048776023842130056472370313357849847203600855145439705519377229819310926835796)
  (.row 240669 244559 16 11 8607137902861311593533696200127482562477668845064260))))
def t22 : Code := (.b
  (.row 244783 251875 31 10 332540513570347213419606767228707262379949963512567952317180803789602202890695177496714888209) (.b
  (.row 251896 261443 31 11 398204768285892634537213687464778394535537960180623048656303293669185096714794800663417761047312286216)
  (.row 261464 261800 2 9 38661)))
def t23 : Code := (.b
  (.row 262144 270400 31 10 421907634276464532346138106720024383568841699872503939686310897091564123590409706142938015384) (.b
  (.row 270504 278369 31 11 415868224775717800872920787475952434905763379220293403275290894046750390525957162127706570743716501725)
  (.row 278783 279531 3 9 9286640)))
def t24 : Code := (.b (.b
  (.row 279752 286781 31 10 516180150532577802630191936558201292868140806868502059366273510703122868322872965010583259159)
  (.row 287339 297073 31 10 171337838609625889134417664633108608499762931298739971252601599828936060912115803203039820230)) (.b
  (.row 298584 306559 31 10 331253383618164076788079452610318467455622120097057236378938254382966408501776794868182435007)
  (.row 307211 314433 27 11 140179561279163027245373024687690838245285277256894522974672031799265905983343657533725)))
def t25 : Code := (.b (.b
  (.row 314600 322344 31 11 647850292554676962423701179919353499813420403494685761321136445306363674965864290578765442103164268665)
  (.row 323323 333592 31 11 567130563846644767319060984702399589500321002157742304433367187649224761513436592988001703315143584960)) (.b
  (.row 333925 342225 31 11 369825921830861190668167876519666456001928102300475156700184155485359107325209986449911461856275372051)
  (.row 342287 349448 22 11 608275654844054171081141408013154706205676599786546685621434112916392441)))
def t26 : Code := (.b (.b
  (.row 350168 359975 31 11 85754600022059816248050669692252609026238222735755190086512050909545225282119029180112829017892753889)
  (.row 360000 370881 31 11 875265871018247715313476593971190040346240402485545050074304616188080036009304147720654297835637234112)) (.b
  (.row 371008 379456 31 11 1179186692654005806738937726940121359440696603104863626696808089743816668910445206838034379076104546496)
  (.row 380133 384475 14 11 1873888740260642652237291295392736117548204851)))
def t27 : Code := (.b (.b
  (.row 384659 395200 31 11 2677234673096190204270890359214797100017407573261178585818911383651679066605776257801217253619450370202)
  (.row 395352 405504 31 10 570815815108843802825416310197930116457424816807082690354030912339942228946733008517601462561)) (.b
  (.row 405769 417384 31 11 647654141017982022720633531564377098092051486987897677575407426804406940128435041439425014406824690742)
  (.row 417571 419328 8 10 180869405959869178180637)))
def t28 : Code := (.b
  (.row 419543 432117 31 12 1183851905911649808084928972975469895396679440058405969601361571641200084134523831056964044882488446283015291169) (.b
  (.row 432216 442225 31 12 89429829369099411214471092761928684484184154513530985775609985007525182478616442773602421396231461675683065984)
  (.row 442816 454181 30 11 331376322129020175318503253024030085782998900761419897804856268772056159813272499440829710039286151)))
def t29 : Code := (.b (.b
  (.row 454597 463736 31 11 755206126263171917844033520169211393250958921023232611632522484207005709938679844433851155267317065910)
  (.row 464373 476749 31 11 169250440700179610036895521264456953672828975132711042637900267344040394894737101790244831844939548906)) (.b
  (.row 476847 487475 31 10 103931045396090526167015174405406313870222878334850943096937500757381437680327197974222520697)
  (.row 487872 489325 2 11 2566344)))
def t30 : Code := (.b
  (.row 490048 501952 31 11 312800392902841279458970361452752004971724495719391108362858828054640285580276310320734746613830805632) (.b
  (.row 502200 513216 31 11 192635303409118593241759923793013007341633359682750725752985404757457884761824919767049761142554161377)
  (.row 513856 524216 26 11 15727870440822103191893220070287917451586662704233874096869201734470979936808231652623)))
def t31 : Code := (.b
  (.row 524475 536393 31 11 19822240871538709942013226022047823735649976645344458961479865511070907870255969465142069845314484301) (.b
  (.row 536648 549376 31 11 645479291667769913123460280857075430072893222338722603658130065782181109623943947620238173590304207077)
  (.row 550264 558467 22 11 3102983811096210076168188524094380718415722727951613061597528652222071824)))
def t32 : Code := (.b
  (.row 560439 573903 31 11 890295438036963555428656288816293414739786386845001374610214037313097075776851065271697038630464182561) (.b
  (.row 574200 586264 31 11 1172504354738783404774928797256504734972391580293335642044960979716948722485012802484283643399271541136)
  (.row 586432 593929 16 11 7215047256687322683652567284419603112090053632403995)))
def t33 : Code := (.b
  (.row 594297 604877 31 11 892712416179639173820840617675686436570297619601378143768686889332939239563820433985473283457324380336) (.b
  (.row 605000 618233 31 11 405266193254407673929105289218733901164829071623772823365340867724903457563062391296656576727984199856)
  (.row 619047 627264 22 11 221705128010234860332482149602402159110272967369062859753273458360158689)))
def t34 : Code := (.b
  (.row 629629 645575 31 11 520730213963425227192087712986067363740347391719402559184033602213020270139545612958181193294172576459) (.b
  (.row 645656 658944 31 11 995587866974939354944100266698702348124431730564701490783167577070213856482638502494245623301678174527)
  (.row 659456 663803 8 11 221636681486441076010037317)))
def t35 : Code := (.b
  (.row 664411 677768 31 11 2677734461811230333930846196721151472228527098318578502194160938111287975788173258842491424627602626826) (.b
  (.row 678249 692224 31 12 2198673387832671631373814444279167088676789092198522624229843490001792051386375786240952651786220949354882412895)
  (.row 692461 696969 11 11 236289244067439386848691939420924499)))
def t36 : Code := (.b
  (.row 699200 712008 31 11 2869775953898474631422064446873885340594671462813039620352185536134743940928548057747037070910864703896) (.b
  (.row 712327 726869 31 11 1107430261731981354906518624435581785942269914770555988690299371944975227466918499236882191877704122545)
  (.row 727552 733381 11 10 991272517644988131917229853024113)))
def t37 : Code := (.b
  (.row 734825 750789 31 11 1288661542900345888952969290328683530734397472999935338967275191794954972168592426611226292723675386502) (.b
  (.row 751400 765049 31 11 107321179841455279762535155816562374716922516060690565136880631189365109949801098453979599553144332577)
  (.row 765325 767637 9 10 1186041304913371310840620274)))
def t38 : Code := (.b
  (.row 769600 785213 31 11 2743329580759243679793176270455947677141893199322027980064391080694679292890372808659019787895257147688) (.b
  (.row 786600 799552 31 11 41673642584939058087529023514321013905039494401398783327047579651213099524913860327192225137490633163)
  (.row 800513 803551 5 11 18444653494519927)))
def t39 : Code := (.b
  (.row 804232 818363 31 11 520901406443028071185690613897133840097085540414547890070305113810327843645433198932368353223149535287) (.b
  (.row 818496 833976 31 12 336218917897954140115120517700889384908295748787972192051391444849464406859796586417540272930489496511182582005)
  (.row 834624 838071 6 11 31421164131625730056)))
def t40 : Code := (.b
  (.row 839800 858429 31 11 1650707966827980673118788412514292022537564526061568610017549337475109029371454059817886134455861670211)
  (.row 859027 873425 31 11 704712370614938030713248182971103180654886153828440179515068960456639386889067053799602719377432328261))
def t41 : Code := (.b
  (.row 874225 890307 31 11 1711070911568910466881195332464843013656457342714875019897522724539553922560522464460182897649594894686) (.b
  (.row 891072 906304 31 12 601469461214649647376573179897580034181404460387515524119143645089730850781034506398338440871525010918456275672)
  (.row 906471 908424 4 11 10514344970521)))
def t42 : Code := (.b
  (.row 908831 927333 31 12 1395173130906083124446080229394693557973386467138720430468563976991860622833674437468122756177860071723413465392)
  (.row 927675 942400 28 11 307618389834675503417437550466036833733837761859499415894964407660336461745373227163583031600))
def t43 : Code := (.b
  (.row 944775 961961 31 12 202072751755773813402217880850794330708341812774355534047712620144178573424406446152530761564006526600985741136)
  (.row 962104 978112 29 11 471974227703083048369394864984471264268088448805454911380355325772531349753864069038965422633263))
def t44 : Code := (.b
  (.row 979011 995904 31 12 2008087722935892924521422463410102247375924387830097282140415619098678669813684290919272261996595299135673840298)
  (.row 996632 1013173 28 12 8381371612537893779938337368577817368950746858843846127006961912534796414733428849329795359170015701))
def t45 : Code := (.b
  (.row 1013859 1030225 31 12 641477823343644872864797993137268955894753362775715838819620186152022943466155713412388580229101749387417575666)
  (.row 1031153 1048203 29 12 56457016144798944013816103799392759549147460691379164180788365285522117286631682435549024284163897049460))
def t46 : Code := (.b
  (.row 1049191 1067200 31 11 55244163906277948267862271381591065857298850275822426736316122233799371734148612890838119071749632046)
  (.row 1067857 1083456 25 13 2069326061324153328316346268462791166175261298863530499250871485947783285053857037533333494457388))
def t47 : Code := (.b
  (.row 1084039 1102725 31 11 1002715669364275613594731840428474528577094525184096185329260817455476271183674670495249095687838042321)
  (.row 1103011 1116808 24 11 14955549555578922298715091754173117802987688357674742403573316077164692966468872))
def t48 : Code := (.b
  (.row 1119371 1138176 31 12 2686829646661139914981173956394256931170738972774680576279925716743039764734389211164873366285009971712646919165)
  (.row 1139008 1153243 26 11 116218916479854945372950906385648826622389520014543656110325613853221092040589512835608))
def t49 : Code := (.b
  (.row 1154725 1171521 31 12 5190700549396278443324811906024226162895438494529461582980807245388301315544949942269303946288489231661301842076)
  (.row 1171827 1187329 26 11 36327637329291383548728491790400262260536378186611167626601320574147612577801824926758))
def t50 : Code := (.b
  (.row 1190475 1211573 31 12 1756869312110051898524250346051693774608713881989707075049759857766812852949921593758363709790347249101010711453)
  (.row 1212200 1223048 18 11 177435321643742001699741435334124699845252020636264731654360))
def t51 : Code := (.b
  (.row 1224704 1244672 31 12 1435496215791691396460391184234417656234617619275148825206555827806253326909755870850749146288901548135079604393)
  (.row 1245013 1258136 17 11 17983085179363650340237345007173147241949069360993895086))
def t52 : Code := (.b
  (.row 1258600 1276352 31 12 4258267234658035601063819828984371023311542970140258878444719327530126064156025588161031525064593764263953961072)
  (.row 1277479 1292669 28 11 410013705828271252707826788461602474655130028402252304385346385991911247077912637354389738218))
def t53 : Code := (.b
  (.row 1293824 1312168 31 12 453511346680878181243533419614097326584110932166147050261404130336050290186289970945024259634952181775336161309)
  (.row 1312200 1326663 21 11 2015482518185273098298126686221174596364067093471192422149590494579840))
def t54 : Code := (.b
  (.row 1328319 1353275 31 12 589617438533232582943289119557940483152908366149621336196054429231197707197104879077855635432384148345482445881)
  (.row 1353352 1362053 12 12 1551910979332317225454929374003459537936461))
def t55 : Code := (.b
  (.row 1363725 1382976 31 11 2082381738970959394138422189345267200163716971025714347020697895894172461973581953860870910779581667571)
  (.row 1383561 1397825 16 13 54690432259976365652057667544099520160239290503154664556069103))
def t56 : Code := (.b
  (.row 1398267 1421784 31 12 4525667017363957848333880445674134203933216998299906660216803111019117043967894231097933588836384421145960510662)
  (.row 1421875 1432809 19 12 22019707247916168231730074883000790288582962094913621478192551280934))
def t57 : Code := (.b
  (.row 1433151 1453025 31 12 3403542806726860247229344404226654428287223233113787643781250698751657774146324140113325820241022132908566237564)
  (.row 1454089 1467864 19 12 48883544029429713724368961193553643063316406139269353733144987078815))
def t58 : Code := (.b
  (.row 1468125 1489411 31 12 1566673426177985629350736534218488185287291587008357243596911054172709994871617232001874825979747101072639075116)
  (.row 1489472 1502200 19 12 81848171703095638457181658653750827878682346362741097974117190697088))
def t59 : Code := (.b
  (.row 1503128 1525797 31 12 1343648476324903270965070114171411854584485043559553707903608936240397913957116313952942647954099996025176429984)
  (.row 1526657 1537803 12 11 541085929667874601430509390401863556167))
def t60 : Code := (.b
  (.row 1540539 1564992 31 12 3694630245427587330451409125899019136307070094468544514156759167549891992959475041570496640690036026069522338728)
  (.row 1566136 1572032 13 11 3835825582362083765838250948669250747230280))
def t61 : Code := (.b
  (.row 1573775 1599507 31 12 213769916127552749352295120310144337910836980169922575439017406755772359144898953020169683025312159334690239262)
  (.row 1600225 1606792 15 11 22655150953444712330619749069987708295511439904856))
def t62 : Code := (.b
  (.row 1609699 1632033 31 12 3659366592271567532890807318067118275089315490434503403492254882631573479903288513237833797811223479707166713784)
  (.row 1633023 1642473 10 12 215542548534669855491935739782322505))
def t63 : Code := (.b
  (.row 1644032 1666775 31 12 4168832916862052450700502577189888455884530403483355670879579124198789940141413215426587080008784025689600645048)
  (.row 1667072 1677025 14 12 75363785976729214818455412496190837103252185515208))
def t64 : Code := (.b
  (.row 1678061 1701032 31 12 224050768197423273008094175739479479811591343181009006977634909446492743355033379391040503243768921413046843731)
  (.row 1701343 1712421 14 12 18092998656412939608314166422322696838009840456268))
def t65 : Code := (.b
  (.row 1712997 1739304 31 12 3682813189055037153385953656460412412832506714965227756727924903609423418044897622075878637084349112519779381732)
  (.row 1739375 1744587 14 10 1115163663730604284071841573594482865123834))
def t66 : Code := (.b
  (.row 1747928 1776424 31 12 3285964386315024714215442783875931664146843667815996509582819118670864155818596541251595068032565895720193436001)
  (.row 1776481 1781725 6 11 20977886511092875671))
def t67 : Code := (.b
  (.row 1783616 1806525 31 12 444148168125284960234650398642868162154182608920137259299350574488420396468369658425973194764139987550353245119)
  (.row 1807117 1816875 5 13 1455618877776904716))
def t68 : Code := (.b
  (.row 1818243 1846152 31 13 9481763195795202288515568343159349345521935002490230394669155609414944075287079879355208484945201743863370176443629265330)
  (.row 1846325 1852201 10 11 280420448081919012502090630163211))
def t69 : Code := (.b
  (.row 1853800 1876833 31 11 3013227696549231510487048954024620974372001743360714040333436931534720491937143396633520010411891884745)
  (.row 1877112 1886225 14 11 5577636763491455451053506856544499087589868361))
def t70 : Code := (.b
  (.row 1888768 1915067 31 12 259082831707878921945252893631730023103136177752872631517648347354377447776073293987428639178829431578015798984)
  (.row 1915200 1921192 8 11 31618006609756177616710723))
def t71 : Code := (.b
  (.row 1923584 1948583 31 12 3124265798666107362404605691208844413786347207569201023625246145061681747047133087392534838859365077771787272439)
  (.row 1950975 1956717 7 12 1157006713358149930480122))
def t72 : Code := (.b
  (.row 1957527 1984325 31 13 116183606958788405507601951418776405205298007666558097197514581158207692533288512856136798755982478545069201517149823152)
  (.row 1985984 1991488 12 10 384250482458149495007021997670075259))
def t73 : Code := (.b
  (.row 1992536 2021184 31 12 3440839085463711206600374434642847645724398035498757869994430274974706351595700771197152453251958105074882537413)
  (.row 2021789 2027025 7 11 6009909187835319683875))
def t74 : Code := (.b
  (.row 2027896 2056392 31 13 295058251943361185518924872802990258935461449064366625130241593732449952302812940488915397535426673261365207205991277248)
  (.row 2056509 2061675 7 12 4133002456018693199612376))
def t75 : Code := (.b
  (.row 2064384 2093663 31 12 1653512875624688216783431808838779368854912562207967670382515264300366806122192057234074252946827808528129446104)
  (.row 2093800 2096325 5 10 831742600562264))
def t76 : Code := (.b
  (.row 2097152 2126600 31 12 59148841189089722975617356865796511416264375701054766815194431496420381990818500321826918574333312723834775953)
  (.row 2126696 2131272 7 11 77719991383761470027897))
def t77 : Code := (.b
  (.row 2132273 2161341 31 12 1796807897189172366991127958729181781539579603779047848568768567567440793632411646504120319037772827643347316788)
  (.row 2161544 2166784 6 11 5451116673515521656))
def t78 : Code := (.b
  (.row 2167083 2199197 31 13 537226667663255527330117001139033641576568111569902950192407280968050949420702843379202054498774436965829947008601154157)
  (.row 2199375 2201031 2 11 15985))
def t79 : Code := (.b
  (.row 2202112 2226575 31 12 2684504035190483024784197113973746086365333960340493778654507986439031195116766822685339760325251794303242793048)
  (.row 2226952 2236248 11 12 372390564906840982101198455550797695151))
def t80 : Code := (.b
  (.row 2237301 2267800 31 13 1856050288719468461474784315060899496956618971002834123306130563360427594497204497753076445266065373924644976734411121355)
  (.row 2269696 2271773 2 12 120832))
def t81 : Code := (.b
  (.row 2272424 2302344 31 13 1329110417217170161651167186864239888579056508097003631879339625238054963697917546222292356077079702136142294246315852952)
  (.row 2304027 2305625 3 10 891852998))
def t82 : Code := (.b
  (.row 2307361 2337741 31 12 312432432878032240214179353460096189518285232216801694896241850387811249373722118620921108886605571740005855575)
  (.row 2338299 2340819 4 11 164457710188))
def t83 : Code := (.b
  (.row 2344375 2373217 31 12 1776493620968342153427653609653234750348670067569634356227845611140420911343437138263485511438414789781286154922)
  (.row 2373624 2376584 4 11 5776261563592))
def t84 : Code := (.row 2378475 2410625 30 13 1446800722700573901128446758473124978349905581052949522327829638154757890733330166278627473867211794386035201576634678)
def t85 : Code := (.b
  (.row 2412544 2437632 31 12 2600977212348277834722292534643489203458933259640451937221090703133747332448215908938416695899931260786179179023)
  (.row 2438667 2446136 7 12 5728252482269664860064104))
def t86 : Code := (.b
  (.row 2451176 2478175 31 12 1644036743374713776565746240724563654599225578120469208294793568572922422343961943990440109868990816675241751824)
  (.row 2478600 2480776 5 10 166500332992288))
def t87 : Code := (.row 2481875 2515779 30 13 47411588588515396708864104273711422228113576306209837874955504822135046396664136825215926827131663473015495682883706)
def t88 : Code := (.b
  (.row 2516591 2548147 31 13 7714003216553343032595374742749864357417673567148476611821717277017335405778961440887507766502175796165860581079374168273)
  (.row 2548584 2551275 4 10 889757407623))
def t89 : Code := (.b
  (.row 2553408 2582827 31 12 4223985400681340799701054930636180292631471309164164071988720834945865782837068114556495694402514224484815668344)
  (.row 2585843 2586051 1 8 208))
def t90 : Code := (.b
  (.row 2586584 2613393 31 12 1543249428401643053566640693426830129790677611696185110660840322493920837353875878117041073238062091512609352199)
  (.row 2614689 2614689 0 1 0))
def t91 : Code := (.b
  (.row 2621608 2650725 31 12 2642216012823592058802500183395376706534539661362945995012358157118824273734325625477088439469963690405573854887)
  (.row 2651864 2656192 4 11 4447152892459))
def t92 : Code := (.row 2657525 2691325 31 13 2965800398413061415274793293570622754208989744950710718419672308670614022026278235383596019629482008030829071227418357070)
def t93 : Code := (.b
  (.row 2692613 2723175 31 12 550699579444474061962818092004698620470756413364578227351427688159588834841884342120167730273036680826210201787)
  (.row 2723825 2725569 1 11 1744))
def t94 : Code := (.b
  (.row 2727225 2757573 31 12 6043403881118939698894082922516938713531763293339667973725158643040199419582319646366653433016473004393443986863)
  (.row 2757832 2760953 2 11 3937455))
def t95 : Code := (.b
  (.row 2764025 2789800 31 12 1116073773569821261758099388740672241930135727211232754681579206311773517255772805472295675678972441179087249560)
  (.row 2790207 2795584 5 11 24774522273473178))
def t96 : Code := (.row 2796325 2829897 28 12 308850703823559931580355240430816374309133099151871576104375606498899863120575954769038160346408712)
def t97 : Code := (.row 2831323 2865317 27 13 1172098395277018929590288898587441603469345788604074862172793016268056996915695781542356787979085896671309)
def t98 : Code := (.b
  (.row 2867157 2898469 31 12 86928676904811524169277169607923354009315414342166842571765193880246928899676306083227051979059590246839756362)
  (.row 2900800 2900800 0 1 0))
def t99 : Code := (.b
  (.row 2901096 2933125 31 12 820472297178735857578684571459100750593368318765703772289415345925839457452417023098020204800971299607291286699)
  (.row 2934225 2935296 1 11 1071))
def t100 : Code := (.row 2936801 2970792 28 13 1279866868494033997668435442907679478143719909950856689146385072399576458924398746718701147714556857040177127)
def t101 : Code := (.row 2972123 3005667 31 13 431268197290832138725458681616150102579802286733759519718944365267479585482041991783880711140298216855516939510406375406)
def t102 : Code := (.row 3006008 3035648 28 12 98809576574677623360689038880379263865145936961028804405689108471750023282786363403678517678502699575)
def t103 : Code := (.b
  (.row 3041064 3075625 31 12 1841478262924262024681298963184048101185116378838312564898264033312372473316969567751023925737397249933649388781)
  (.row 3075800 3075800 0 1 0))
def t104 : Code := (.row 3075975 3108248 28 13 23008753840471112316331458552812121692679819775986639406357573556094502454269143352043914075105055622815818736)
def t105 : Code := (.b
  (.row 3112200 3139136 31 12 1436154572543314775498196273706650968949553716775305029202923136581352639033932113180791920751302805790183892141)
  (.row 3139339 3145032 6 12 37330374351159003893))
def t106 : Code := (.row 3147331 3179267 25 13 18106053847858416869176880245405427036845907144445038067605183580903203225622587871619469483024421)
def t107 : Code := (.row 3182179 3214211 29 13 10749192557073941503412856701207192371668735804297920593436684184320336092539179585958907324529689690144053108957)
def t108 : Code := (.row 3215781 3246473 30 13 98825139463839953668909155889649043027358362774552469908116404822502687523935578948959051203677917024230060207236116)
def t109 : Code := (.row 3250611 3285504 29 12 21304370077873292052692914348486486931919273034363048488956778685309205570811053807173238027772348827238)
def t110 : Code := (.row 3286525 3317248 29 13 12928640443447099444957431450964136714919233098684407200498200470469035081790046987203677158983478348041747390651)
def t111 : Code := (.row 3325608 3354975 30 12 201425863686009020617768915012892252697958978653014690513579193009142318973563957832108365677932866477595007)
def t112 : Code := (.row 3356344 3390361 23 13 122606877171347001946153100673666075693871928655863260887027789346127391391224358219811080)
def t113 : Code := (.row 3390408 3425275 29 13 153259233389132272608147097545720079366477712581144102716993178701480185469924781680935323932897316493263978619097)
def t114 : Code := (.b
  (.row 3427391 3459463 31 13 280093163231365101931960677109887433363175912936048136975713062458285179316721117899325004885898568657742133307545289881)
  (.row 3460275 3460275 0 1 0))
def t115 : Code := (.row 3460600 3494413 24 13 738440482170918494281850713960558959086313563448074519288528312906116659882613830841239684403)
def t116 : Code := (.row 3496779 3529097 29 12 45195150390149753366311255076951566999945520240011264708969545735444101257644926254755530388728124806108)
def t117 : Code := (.row 3531359 3565000 27 13 1721861871951130426435591163320900720318762441965346378375227579257575238358304341778400325339243324309673)
def t118 : Code := (.row 3567725 3596992 28 12 51846351704381021485042239507662103505749387694494037274563096691667327209867482938878583660228686027)
def t119 : Code := (.row 3601432 3633903 25 12 226583196368974904103630533233493091250602502486789016309883787742068822743475469170667816)
def t120 : Code := (.row 3636776 3669512 31 13 2985920054593835462524541414645288884253164569146087384636532949549636996393402295800846652320812607188031658169332203619)
def t121 : Code := (.row 3671325 3704173 31 12 2935863733111419303804607282223148246872730346339240912675680961972831843586988421345372603576322536714947129883)
def t122 : Code := (.row 3705507 3735407 23 13 96372407170514570918788422412787992446846028423408145228097295928545640993345874486034550)
def t123 : Code := (.row 3741309 3773952 25 12 684825319393245856767163864126637370089229006570496211305419853762883524582957237125454683)
def t124 : Code := (.row 3774901 3809025 24 13 1476904697970639804065890645932106830563147646955900600132070845285451210063440952480324568026)
def t125 : Code := (.row 3809927 3843928 29 12 50545939155028629794696105991788870810314774141568290552649162483442474451969086142956124890476289390986)
def t126 : Code := (.row 3845632 3876488 18 13 3909327210598242865150871166042398819577249608099824029436550179027016)
def t127 : Code := (.row 3881273 3914600 27 13 2985098028964298543482055805915243300956934604932713068952468940674484837017319972383367369025006463246655)
def t128 : Code := (.row 3915083 3949400 22 13 22099954166838305507916399309545539808818701563198574255335025406289341241615221527733)
def t129 : Code := (.row 3949803 3983161 31 13 5512790724522108463830329061309529546773983712799771855206077385552243505201823919641122530355524838006776514187482948565)
def t130 : Code := (.row 3985267 4019400 25 12 895215751375634697842339392471410858982590319930211718455944107654288818955447985486135373)
def t131 : Code := (.row 4022200 4051944 27 12 2778523691732895922842041842557897072372319786250288208541908071941062326129032631830074821395979)
def t132 : Code := (.row 4060225 4087629 20 12 5900136985134778391951673179373926165094152039436044065724365657388204)
def t133 : Code := (.row 4089800 4121741 27 13 298615769606527439584672018380701401736757677447709725500538285269143902239966864317884997724883471107005)
def t134 : Code := (.row 4124575 4158216 29 13 26797119715260944942851218671185778400694277293484697446937869761962164868252768659361660493050048938809715500321)
def t135 : Code := (.row 4160000 4193728 24 13 2110516520155979377249637078013100940705541235756072366222014224927352060698480524711183466575)
def t136 : Code := (.row 4195800 4229225 26 13 11558560835349387308272637674349999773182402597579151805102242100384069125517179315533769046715458152)
def t137 : Code := (.row 4231249 4263957 26 12 3171812371103526871567471284652975350902841349412309286343484386868766167866108251166109814818)
def t138 : Code := (.row 4266944 4298525 26 13 27341611426627755393003905197980852847686298499127990084710041703465626925939216046825217336486790251)
def t139 : Code := (.row 4302397 4333736 21 13 755326760172432471640121904801799398450811654870930109214906122813568005395802968)
def t140 : Code := (.row 4336696 4366791 21 13 3688834128148884255191549905899362430649971403000167448343107561635503588367069417)
def t141 : Code := (.row 4369183 4403925 26 13 78609861163463349241516544185360503305944932530567813332988975160950904182031798950006839483380261514)
def t142 : Code := (.row 4405999 4437433 17 12 24381885350931857019535823664455933691903977551915613534639484)
def t143 : Code := (.row 4439448 4473873 28 13 3718450830328364902415163609256753194751546201072061432522719971165455860577504825996519385752300142818205800)
def t144 : Code := (.row 4475317 4505527 17 13 1102087078682576182493019627609494671255535882208668725508103423510)
def t145 : Code := (.row 4509725 4542824 26 13 129051134684040200552656720624940853378222842935299472279869507168375584113864863226578653724904997112)
def t146 : Code := (.b
  (.row 4544064 4587968 31 13 935641588088271532040281478135726812003387639237206256313771498252186307578482852047164300099375841917230149284455317965)
  (.row 4591224 4612608 18 12 5794131275760985041807731775900246004261034128883973881655982089))
def t147 : Code := (.b
  (.row 4614973 4667949 31 14 5949321274655941423515162739292542716938082536722626568917160926974190012424893416103244749580903667010567407553418902199319708867)
  (.row 4670479 4681800 12 12 9800564227132003123201870628167281101943881))
def t148 : Code := (.row 4683789 4717944 21 13 2282742245730400434543295195123668064412188544716005294033998139811894185943376875)
def t149 : Code := (.row 4720275 4753287 23 13 156665850842759269638226670504368313699522500707951586913831868764170246436697656935129781)
def t150 : Code := (.b
  (.row 4754376 4794867 31 13 5132446358999663301812631662415307162739069539136552577804396139764319133751535438860428968280514234527786872500185523584)
  (.row 4795200 4823104 16 13 61618631526528874482784191483633386812140665649697644871148224))
def t151 : Code := (.b
  (.row 4825600 4859624 31 13 3954326598252250065309763315405261647614575503225893992845138353448414246938433054567336481355138218314040206316107932352)
  (.row 4860504 4892481 16 13 94458646470042102015431758138940986868313887456425340917646833))
def t152 : Code := (.row 4893779 4926600 23 12 20150216035387539645927599199833693806837545363620996929646293672923290737857925516)
def t153 : Code := (.row 4928693 4963032 21 13 1576725878837454648788726628323168146037644709976559614831280733800189719333562252)
def t154 : Code := (.b
  (.row 4963959 5009837 31 13 1102757201660091212228767700111314122401939860833668118817720711202848885266508941160902804770843586631573112351709824380)
  (.row 5010984 5026203 14 12 83199400656949076085414770298026848782085684482939))
def t155 : Code := (.row 5034679 5065704 19 13 70016024456128735266599223544845422813228174778741735768626934853401863054)
def t156 : Code := (.row 5069407 5101096 22 13 31343918800444586524056400080765332970782563571931805895363800295295947724631603677081)
def t157 : Code := (.row 5105984 5137600 19 13 68497824921782475918812971660379390943020055278124007158831488570078692563)
def t158 : Code := (.row 5139576 5171400 20 12 183662069477235459745539327061494559112980345531093530864049838716858029)
def t159 : Code := (.b
  (.row 5173389 5230225 31 13 527836844945573412871017716928802130876093678594879493313711356799945692583131693855931618318989732142906156841980231888)
  (.row 5231281 5242069 8 12 76293958398015224594924500263))
def t160 : Code := (.b
  (.row 5242968 5282200 31 12 4620927969059445212170079709510496945428983503959991796813366905066906796758977513632488168976640011768608125352)
  (.row 5282739 5311089 14 13 497694216097945262996230860197916006502285191078423117))
def t161 : Code := (.row 5315288 5345361 22 13 260547619010037533925728335577890850533416221157620784047005429313802104222319952309)
def t162 : Code := (.row 5348200 5382575 22 13 33872868419548789153441382929502635614831482565531766713982265438202722593194799137241)
def t163 : Code := (.row 5382871 5417489 22 12 12656275336853279698592674432215618400078171306755909274196627884032544369100158)
def t164 : Code := (.row 5419375 5451776 29 12 71687155363293197426344794365992431849863121367654822824281225944155304091867939372431336362816935332561)
def t165 : Code := (.b
  (.row 5454059 5519657 31 14 2472272481954914160759022326963174088496828140138744263124085893698308863036662299768651737298355353235680119628967138524127694509)
  (.row 5519808 5521600 3 11 540092507))
def t166 : Code := (.row 5523427 5557167 21 13 1051086436634736135961887555568195730735994083691085442423205781509427294708785925)
def t167 : Code := (.row 5559400 5592059 13 13 176490349980776510400287139122307566767381433822168)
def t168 : Code := (.b
  (.row 5593600 5635211 31 13 532764396168576900125106320557297275430236417899928847719494156970966798428085872479898256837171837562918309408486099271)
  (.row 5635575 5658248 15 13 5155921495419030003781819425584504394202368666665488639734))
def t169 : Code := (.b
  (.row 5664256 5717547 31 13 6786112440244304890080048005819188961490568192358628542810488562232331324421881522786464762201613672076710050910410533221)
  (.row 5719525 5731187 11 12 1854376973850779128689929054635556340187))
def t170 : Code := (.row 5734400 5766376 16 13 79099292681381705500641352061999516389167427954291915755790936)
def t171 : Code := (.row 5767488 5797883 17 13 1758657273343451758852306983274232023886492225062278576535334683555)
def t172 : Code := (.b
  (.row 5802797 5845312 31 13 505173123569074852429931792446846255341187816860881997335356345910279513628352017774497491115353368187569788627380011411)
  (.row 5845851 5867048 13 13 50336290173992438141584602767456190238478199367981))
def t173 : Code := (.b
  (.row 5878600 5926401 31 13 4037802799449372829176898370978914500043177947606475161767132973342693836977806170990256804415147731205055839304218798293)
  (.row 5928325 5940616 8 12 57881729810432155029309094011))
def t174 : Code := (.row 5942475 5975653 13 13 130256552034447615537390736057144629609862198529525)
def t175 : Code := (.row 5977400 6011200 20 13 467468926988622540439990637870662166709972150002253648356020682207682506737915)
def t176 : Code := (.b
  (.row 6013189 6062931 31 13 5880517938684527883747895342474638344463727868281193284935881471165895331895197117911663477085846401868324362287121170755)
  (.row 6064344 6080247 13 13 22580611259012398505173052578951346491912243488304))
def t177 : Code := (.row 6084351 6114251 17 13 113653005312621693160427128943357438546766830759698322893458182593)
def t178 : Code := (.row 6118912 6151509 21 13 5622218459278554702140419488093028529713053690390853284866944503726267098643899031)
def t179 : Code := (.row 6156800 6182423 13 14 466937876013579242075071846570437962167148262467684553)
def t180 : Code := (.row 6186609 6220181 20 13 221923645716720768635977510672793921795236913699070556252673551819965474957012)
def t181 : Code := (.b
  (.row 6221592 6271672 31 13 1485469896115000598892929632355275218407111730953097778277139209097389376125199488288076421677269423621571263128564080872)
  (.row 6272721 6286475 3 14 1234805908247))
def t182 : Code := (.b
  (.row 6292363 6336512 31 13 689059546722612074998542708052409522158255263161105562649184632838837575356716719863997696467887258817875418026900914613)
  (.row 6336891 6361225 17 13 761066328911962159312719011416744085579398154527570935894604390684))
def t183 : Code := (.row 6361817 6396264 13 13 78960555157057146887362516358211780162123581943424)
def t184 : Code := (.row 6396416 6431117 19 12 200535314404167517590059534985866154434828839728483061281481209570981)
def t185 : Code := (.row 6433856 6465608 24 13 979092457698646697578470675482701166725882388436972438394924517779008388787900971453679542712)
def t186 : Code := (.row 6476184 6499064 13 13 116211001527267139003852825372666755290240586380200)
def t187 : Code := (.b
  (.row 6502275 6555897 31 14 6220159865191880541466463987895426800718443585613455128090437785594410496891533024220556929445265718596108591438586032386020394138)
  (.row 6558013 6570200 5 13 11887150911783240219))
def t188 : Code := (.row 6571537 6605027 19 13 126949148860380865760328139116539787126820257796097802694065907778084922471)
def t189 : Code := (.row 6606875 6640625 14 13 318085620480421668458134240963149563602357925535975298)
def t190 : Code := (.b
  (.row 6641019 6689304 31 13 2893950532478183573010990506519566580756871942521408902970566505425941078805585225330551559943536919760213488100449494349)
  (.row 6692301 6709469 8 13 6175572407400437593720124566907))
def t191 : Code := (.b
  (.row 6713539 6765473 31 13 232054519304460314267873666234514612193710467745202020901522416513592813316776634791357609655670688922041369489910215421)
  (.row 6768125 6776217 4 12 147211455192067))
def t192 : Code := (.row 6782139 6814808 17 13 1385200108840075653485967188581440590839163063894048573885062382205)
def t193 : Code := (.row 6818175 6850008 17 13 615505490031814728381672152455462744867346546893329388604537005033)
def t194 : Code := (.b
  (.row 6853077 6898073 31 13 11138501427698034355719667585829577559226957762006263755074863039545980915549929996277428848149805756626770610044146528934)
  (.row 6898689 6916399 8 14 641486585470339034780625900798463))
def t195 : Code := (.b
  (.row 6925919 6984263 31 13 3631549939836142269928629223741043185137433413233407623614081003523626493354609723261337934646730127910881299892624228833)
  (.row 6984824 6988275 4 11 1394562796703))
def t196 : Code := (.row 6992741 7022925 15 13 13470217053450294816640686025523454368780689214853681243171)
def t197 : Code := (.row 7026831 7055631 16 13 53441522791272945934845866473509622159775749622876708678248668)
def t198 : Code := (.b
  (.row 7064200 7118937 31 13 6903448223885576801845737474961028761432954015832887656550206367050403735671967380529076308075956804794424914614713386613)
  (.row 7122456 7128667 4 12 6258531749311))
def t199 : Code := (.row 7130529 7163200 20 13 1042158189400370556884059490002144949689016578147387185587480843819207600580262)
def t200 : Code := (.row 7166363 7199423 14 14 1417232125273747301649812847765804230670734104421815550541)
def t201 : Code := (.row 7204617 7232225 16 13 13357817974743635482243840418723180723956383218359705348351023)
def t202 : Code := (.row 7235800 7267392 23 13 542997477703152747222098278204303681002747561760538753013968761304836763685397463648037104)
def t203 : Code := (.row 7270648 7337421 27 14 106010020296645427606685022977161517713834974266919123523255132859120979051246476695911394204715704591215602076761)
def t204 : Code := (.b
  (.row 7341048 7394247 31 13 6991249255780293824100351050130897841311529969863835362979134860068058142781450448786697057068991226315429670111521819865)
  (.row 7397299 7407400 3 14 79606497954))
def t205 : Code := (.row 7410249 7444619 16 13 132355360386705177792362417157315773022796793055467172134594150)
def t206 : Code := (.row 7453888 7474999 17 13 956975043973302518158384059321556208447569462140258825429833507349)
def t207 : Code := (.row 7480000 7511688 21 12 127768740239694467445985018335036839343708876322355748651873254835213219968)
def t208 : Code := (.row 7515144 7542639 13 13 314154670671898768899566316319271715129033066955233)
def t209 : Code := (.b
  (.row 7558200 7612787 31 13 12261543885013275230675615611440269770885244771817418971503050074131815221925439302129417742227300747676921448511708728155)
  (.row 7614464 7617600 2 12 2169391))
def t210 : Code := (.row 7621432 7653672 16 13 31591007020631189743218974753628401894760240431678011578624136)
def t211 : Code := (.row 7659925 7687400 10 13 249492745236854138141231484756565512146)
def t212 : Code := (.b
  (.row 7691200 7740824 31 13 230326385995076495379533349054004843943156427161310172420158806778562443001372225600230907485428085258646367356637088128)
  (.row 7741800 7755363 13 12 2223231666186985302354849855219317248577804688))
def t213 : Code := (.row 7760075 7824896 30 14 356856211412833696683366272910791113292687213455978120413350320102622002352665564822168945626727621595692780791741797877859290)
def t214 : Code := (.row 7832088 7863401 18 12 66231719502121284011362423936128167770053316053658738218845715893)
def t215 : Code := (.row 7865000 7898319 22 13 21707975285063742446418737649073377736157406485542502901047542769438819631564257880289)
def t216 : Code := (.row 7904456 7968519 24 13 1310959621158634182217525543613582259958746939378775159824060117735963506709155403874157048339)
def t217 : Code := (.b
  (.row 7970157 8029287 31 13 5719532322308950891174987998872037757382571582715631278558992063134649620050306882026179507646770533343107326157765829768)
  (.row 8030664 8037304 6 12 91136133251377453600))
def t218 : Code := (.row 8041275 8072701 13 13 503329873666517630344496200042449756697988402531262)
def t219 : Code := (.row 8082752 8106399 11 13 1381654602187570415009672599653467915059523)
def t220 : Code := (.b
  (.row 8110872 8164233 31 13 2101410053132918061069503395797713719588336997359527142722019522995515938296131504272279352078198274898690333575065331600)
  (.row 8164800 8175816 3 12 64573562331))
def t221 : Code := (.row 8179479 8212104 9 13 38169618804580489566864559757066793)
def t222 : Code := (.row 8214536 8248383 19 13 158522144608401586664530398693011891286975282615630173069255032053496038801)
def t223 : Code := (.row 8249224 8282043 16 13 102596476174358755407865605452510363703400286407242819097913497)
def t224 : Code := (.row 8285851 8318525 18 13 6324147938493799923715142526549322611206866113330450698052150401720677)
def t225 : Code := (.row 8322743 8387379 26 13 119983938560317030911771675706774458462407863921600090367411184056278670096613499330569620633679560585)
def t226 : Code := (.b
  (.row 8389381 8449119 31 14 4655071733071726142440388853475239356147102138727892424800920721540840691951228716190861547268249756308365699415191559935590091798)
  (.row 8450568 8454537 5 12 135422529350934609))
def t227 : Code := (.row 8464897 8487800 12 13 9903589527297991812056737501875474999371850431)
def t228 : Code := (.row 8494577 8521063 8 13 1364418405242733533058726424679)
def t229 : Code := (.row 8528968 8561336 25 13 8171722789486134992594365068748867838708272035909047497686366473232946758574887946177119188321551)
def t230 : Code := (.row 8565568 8592584 14 13 586720498307623320787062970414696817183640807789888192)
def t231 : Code := (.row 8599059 8667648 30 13 610738726372088967895779395060955079928891320117567238397554570971649724742089406266525699599144381745791113948804304)
def t232 : Code := (.row 8672312 8701875 16 13 47810055639139550419793605536145108461050716250408660210541257)
def t233 : Code := (.row 8705224 8736200 18 13 2184932671943441576131343364570127725270464425086277552679928463969411)
def t234 : Code := (.row 8743059 8806952 25 14 183249489813745431109869041939928334228141479348582054635088251479591156856286058554827708765949914563082)
def t235 : Code := (.b
  (.row 8810200 8859375 31 13 602794073361887574422452374199950011889684719193441339504744733096974068155182648499605899342861951567460887670477972240)
  (.row 8862777 8870472 9 12 5716343029752694444220435313135))
def t236 : Code := (.row 8882368 8911672 10 13 424222539429295092023681708774356896841)
def t237 : Code := (.row 8915256 8947575 12 13 58235603146016845146481256642415804700862686003)
def t238 : Code := (.b
  (.row 8953637 9003456 31 13 3689382902996374665261429136912792358159358928589392970967341312731563575352803582852789687411681916584688538454099304938)
  (.row 9006151 9011200 2 12 6032889))
def t239 : Code := (.row 9018009 9070600 27 13 1872517588142018052271491926370139920764075228995574876998405839999653523339668292027255850425361049625423)
def t240 : Code := (.row 9089600 9118681 14 13 92790489191629509563064077675658869739390132266601896)
def t241 : Code := (.b
  (.row 9123016 9180952 31 13 223308504895730215462201779529329344589029300293794297821227015367066055061654453629678774019711094012738112541321986432)
  (.row 9183825 9225944 19 13 20478419627681707599599913334975732558337728620925513480042621442381841735))
def t242 : Code := (.row 9237800 9262025 11 14 1350622826361403871636766492803925691262026545)
def t243 : Code := (.b
  (.row 9262552 9322103 31 14 322517316003456316193740067580924860759642422724727541564202312142935618478918285707039521459473826214556091508813343875692642831)
  (.row 9323181 9331200 6 12 747361217450878254144))
def t244 : Code := (.row 9332687 9357481 7 14 57899981574013332886763439770)
def t245 : Code := (.row 9370361 9434425 29 14 3802902618371472958720612397925654127669206269828298837816616773891056076862510130357337481531902349909977613776539879183)
def t246 : Code := (.b
  (.row 9442719 9503329 31 13 11531563436544466869178024139147964909509676990805407586293489869332475869624473317898206040555203683511395766957883806)
  (.row 9506889 9506889 0 1 0))
def t247 : Code := (.row 9510813 9541800 11 14 6567653604754911188758271116537270187554042296)
def t248 : Code := (.row 9546075 9611875 26 14 2665470687877352367500214439819879012190391084728202007709330937675233384035200113827388035417392081280812709)
def t249 : Code := (.row 9613007 9644544 14 13 2633590974612419352539257676683060698175376306965925260)
def t250 : Code := (.b
  (.row 9648639 9737728 31 14 1286478057169060133572320386173978021940085834318324595371343792132796483184837474191063809509296621243797276934354583842437399378)
  (.row 9739301 9751104 8 13 4139840769875658321221123770322))
def t251 : Code := (.row 9752600 9784775 16 13 19672836053492749053471301853576301383093088602856906518376103)
def t252 : Code := (.b
  (.row 9787869 9849400 31 13 2333407536058292717410122527748421119024528252242046864336166399286757956700361255949430704557529595371310603755906192772)
  (.row 9854559 9854559 0 1 0))
def t253 : Code := (.row 9857133 9926323 25 14 251726533766647916840858728114619020508593877544126917925402544968003877124984416883344772030067897586651)
def t254 : Code := (.row 9927099 9960104 16 14 4488979529212620317286527020884766348853651639856041473613857893704)
def t255 : Code := (.b
  (.row 9961875 10050791 31 13 16234993694248777617504271821931059126184911761111472104331901673131213353367281334174427951755924555633478640790101003090)
  (.row 10051272 10065088 5 13 6738781995041757893))
def t256 : Code := (.b
  (.row 10068800 10125000 31 13 1634257331650098514850349088079871730592146828735156129563974276857295407891982891680698112003591807246455583727964939136)
  (.row 10128888 10135944 4 12 57262111721136))
def t257 : Code := (.row 10136896 10171175 12 13 9747441111854547965950032903886964979436102336)
def t258 : Code := (.row 10178623 10204425 13 13 343663874591175929473010005854947020119198919885913)
def t259 : Code := (.row 10207769 10275973 31 14 2505145640323179402808589930948099343522361121442275915884126576464439210646563382724944513821904546269985151144869930315698653992)
def t260 : Code := (.row 10276875 10310976 17 13 187242089989325435791384557183703639292580512789848580789359072820)
def t261 : Code := (.row 10314304 10342647 12 13 14450318061885819161174656177056124782198235803)
def t262 : Code := (.row 10350592 10379187 13 14 4784209241106078507517273643983854237809071911865729256)
def t263 : Code := (.b
  (.row 10392525 10465000 31 13 12818881896055996280940695485967222467002514811487870228178503351768978388784758064810345189011145155296588696236356199804)
  (.row 10469025 10485171 11 13 2682907141350647784863480183765758767653727))
def t264 : Code := (.b
  (.row 10487232 10575400 31 14 5372347170386707225255816155768548087072353837443854853528199673911178521211496793363605163340854486124368071021636542795232593215)
  (.row 10578744 10586624 9 12 11648504432248894696815110858585))
def t265 : Code := (.row 10591119 10621975 12 13 80842135909579052212714216358547267286310988401)
def t266 : Code := (.row 10626552 10658648 17 13 269468762113616872238283210906554339968118116389707447525432939161)
def t267 : Code := (.row 10662400 10694264 11 13 10433163484898479334721883148264354060764224)
def t268 : Code := (.row 10703693 10764800 21 13 331950021411522106987003889535670174392611375802838779948245953984373290439649598)
def t269 : Code := (.row 10767497 10800064 14 13 17231709045769649801665630160750891861385564956247640)
def t270 : Code := (.row 10802925 10832888 16 13 30387353778465455007257553448494307323445484127763780793797035)
def t271 : Code := (.row 10839829 10904157 21 14 13078123581963606957360376404405673380366106393166397799052215377607534022941754773783496)
def t272 : Code := (.b
  (.row 10909800 10983672 31 14 5678243225472377819169773661057559041087940648094638967554031346482599731454109579158362537833305250795074787506564344828641281944)
  (.row 10984375 11007432 10 13 533041203420214706932820427217195377265))
def t273 : Code := (.row 11016425 11044600 8 14 772434854897199784459788547610066)
def t274 : Code := (.row 11045727 11113784 22 14 24198994218898696891088948962090637002071470494935804643448674830049454005528535354283131753)
def t275 : Code := (.row 11115000 11183589 28 13 4539634127737055791678275595788446994787104755961458947088707060508856117883423117432425756979590994133569715)
def t276 : Code := (.row 11186136 11215512 18 13 10676157410902898091359908682414240916600672301953424598284015393899261)
def t277 : Code := (.b
  (.row 11221056 11321541 31 13 12117897388545668616885981890076358041875689676733757934866669097760480138156340284558324385573366341616255827565388410403)
  (.row 11323224 11323224 0 1 0))
def t278 : Code := (.row 11327400 11358856 15 13 2160731545231928482287641843687429407206810584000802914381)
def t279 : Code := (.b
  (.row 11364507 11413325 31 13 3657326864718863080080879333734888402905942395383659902152701401492161273509923491168493522749529475877266972333304398242)
  (.row 11424231 11425304 1 11 1073))
def t280 : Code := (.row 11431161 11463525 8 14 333741365160040326990938223822870)
def t281 : Code := (.row 11465208 11532456 26 14 5098690458694405447273804164787236264770250238555378946989757078048676475111338231819749823174242533757667297)
def t282 : Code := (.b
  (.row 11536200 11599848 31 14 5385947401936216681817968610526258184706777647854278283867039777710013166294506013200138864065750114719506890783691357007485814419)
  (.row 11603592 11603592 0 1 0))
def t283 : Code := (.row 11605568 11634021 11 13 50573172640394395288726826809123797626541)
def t284 : Code := (.row 11640200 11700675 20 13 449743607729517907102099184716504025493704577759306731776578764293384920150136)
def t285 : Code := (.row 11709243 11742912 16 13 186404966571173845948962964135877149419928554671159641869195581)
def t286 : Code := (.b
  (.row 11745000 11814803 31 13 2719631447912333504827979018938616240378338211007630393706094445515046932400208079037414376925988818491024977043920627091)
  (.row 11815321 11848473 12 14 70655939168319644171205034780279243743739916717351))
def t287 : Code := (.row 11859211 11878776 3 14 2195138792093)
def t288 : Code := (.row 11886400 11943503 31 13 8917291943874524303272257225515116624693234309065994046182883716447920868370030665240313936594337830308147029495606149595)
def t289 : Code := (.row 11954871 12017600 26 13 363979628661986010370129055419897218619043719387452940971409816847405690995488992453133075115393741833)
def t290 : Code := (.row 12023777 12056968 9 13 33253561219476329263696412488557791)
def t291 : Code := (.b
  (.row 12059775 12156075 31 14 2911576090804635250125876667690320662489944055126858724036656822346094080961598030689716111056376914406571468373919866924653120590)
  (.row 12158536 12160512 2 11 1715315))
def t292 : Code := (.b
  (.row 12164009 12232792 31 14 26126641300423993400541548148129929087694210653580067166892435724366667687850431806042729714058863474367975395837765258932229030031)
  (.row 12233125 12233125 0 1 0))
def t293 : Code := (.row 12235496 12267464 10 14 130929114452829640023226282895005950672216)
def t294 : Code := (.row 12273525 12302424 7 14 31423051721670792548925753483)
def t295 : Code := (.row 12306411 12372800 26 14 10129525996095522889079668259559586693100273060082667901197307989516372829433020451002196810515864505358521230)
def t296 : Code := (.row 12373504 12405952 13 14 209248716834202568854189316642600470193169214405477056)
def t297 : Code := (.row 12409397 12438216 11 13 1360075730298645051889328155003490988389891)
def t298 : Code := (.row 12446784 12472075 8 13 10086893923845246719008878490769)
def t299 : Code := (.b
  (.row 12481157 12560625 31 14 6046821757130096811602850892882848792674699235788785073250578221336501126725805386775221602803600606486531265227099916357390569531)
  (.row 12561944 12580425 6 13 58524708095952800254239))
def t300 : Code := (.b
  (.row 12584403 12683304 31 14 8970394149663015642780967771353916837192774282179972752502191862986559982918294334885840034720125377930814033264825895756796024485)
  (.row 12685673 12685673 0 1 0))
def t301 : Code := (.row 12689261 12718125 7 13 683360400145305030030784299)
def t302 : Code := (.row 12727143 12754973 17 12 9877742650807382872953348077306492655548582110799450104574510)
def t303 : Code := (.row 12760000 12784343 8 14 1178311640215783881564030774201685)
def t304 : Code := (.b
  (.row 12794600 12845056 31 13 795291842175852656677079763101885507525098671816830568775787400625744918789646717403448103877242249282323444935087514328)
  (.row 12846400 12862421 4 13 4444834076694987))
def t305 : Code := (.row 12877592 12896744 6 13 53983646246642638816415)
def t306 : Code := (.row 12898359 12931875 10 15 93515241205435514333631673516070081394707804)
def t307 : Code := (.row 12933739 13000000 25 13 6946788771998977153638503050736080883451221137509295581984037567671589046832835647579928676296554)
def t308 : Code := (.b
  (.row 13002688 13087529 31 14 1971790036577257821927450150805332945542184461762222662007196993667877069449775609323341603720350608821462719466240205634586937600)
  (.row 13088232 13107017 5 13 7285306941063994193))
def t309 : Code := (.row 13109544 13140625 10 14 71554509265523104570526024821379465300251)
def t310 : Code := (.row 13145671 13210776 23 14 2177740420705158379683064705549241531205038159353383095551613017845260591018188294090136384068025)
def t311 : Code := (.row 13213125 13279464 27 13 9113557648518705093236401048393773277157147692715303524739454106831290806405673179042903903948492712563)
def t312 : Code := (.row 13284800 13316017 13 13 445122305907884651252491321908731955767011778790277)
def t313 : Code := (.b
  (.row 13317632 13409600 31 14 4960705465170399218344895566092440497760311547759905602472818696312635048750722021403339096561013371792173358265993661688628856227)
  (.row 13409825 13417569 3 13 91889758324))
def t314 : Code := (.row 13421925 13455000 11 13 2003735524137818697374050313156537501772291)
def t315 : Code := (.b
  (.row 13460175 13552175 31 14 25046388200119991127309819903926879151852499392285901000306594163300388265058429247738616611426859506268344866683397360255696393009)
  (.row 13553384 13560547 1 13 7163))
def t316 : Code := (.row 13564089 13630771 26 14 9477077719662010378572336252922967714263517224085595398007622631256114992798608646989824946962296663402154322)
def t317 : Code := (.row 13639483 13699368 20 14 187822158483161350964827865148240032952294597326472399055952956886677362639616885253)
def t318 : Code := (.b
  (.row 13702689 13788775 31 14 1491987969168373208221857645753827855795483857309378961183102578668716121595543345832438518205543261127425923837264847690405889232)
  (.row 13791232 13800897 3 14 2207094604103))
def t319 : Code := (.row 13807808 13840227 11 14 1018958538619014434626689231296349542708136256)
def t320 : Code := (.b
  (.row 13844600 13925800 31 14 10627811857253439876891649091829878898684292958869120380632199955404036780075518490530551408671423489306415954418383524651325932752)
  (.row 13925925 13973949 19 13 69860866589403715683945642916878558816661812903370567459907500792086962651))
def t321 : Code := (.row 13983424 14048125 17 14 1646513341942098774489310837320337485088612932437380927150332801292059)
def t322 : Code := (.row 14052269 14117400 23 14 1226149503262571009541864652628833215636745037833605157951007472275535005444675043868784371146766)
def t323 : Code := (.row 14121864 14154088 15 12 585700306586186366887217158102811877584132210751481669)
def t324 : Code := (.b
  (.row 14158144 14247207 31 14 5977004812251776274539411508561115970376143102735120474319393646517984035862441889866888318392072613734962535321224987251694606023)
  (.row 14249144 14253800 1 13 4656))
def t325 : Code := (.row 14264991 14329471 19 14 2245002339830523942903592690469603473017205953337430983227551287900602809765518)
def t326 : Code := (.row 14332061 14396096 24 14 4554351479762724876831913479489057807364795611114883114968915634473905284931567754538455390750787875)
def t327 : Code := (.row 14402025 14467607 24 13 6599283055210334878767704331930803527185172849371368243573479285015674894988059223043379446552)
def t328 : Code := (.row 14471699 14505075 5 14 516180050229182080552)
def t329 : Code := (.row 14508837 14538447 5 14 181301001874593686979)
def t330 : Code := (.b
  (.row 14541175 14624064 31 13 1674479401747468089145625917834273159586786808369551897694944111742091934149654453589037753789024104253123181368984113506)
  (.row 14625000 14679704 22 13 82406284913093570775169611541194818445503076523074156752599139082537637951934141041616))
def t331 : Code := (.b
  (.row 14680064 14796288 31 14 3292731797437943377266188401864504109129957276099440248752587306502643465959955337917021914570168733192383001727452088678662063616)
  (.row 14799400 14817608 4 13 1944404217563288))
def t332 : Code := (.row 14824901 14850088 11 13 2536423922208951898956413026186419906888304)
def t333 : Code := (.row 14856192 14887719 14 13 633862031075310288484349858699633277816944439377396945)
def t334 : Code := (.row 14892408 14958027 21 14 1653309878577255650986423433403449772776313188306597209008402359253418379998963545490632)
def t335 : Code := (.row 14967277 15028867 22 13 79577677114024814107275402922095767733509139253783696279958233814955202598478529497963)
def t336 : Code := (.row 15036296 15098125 26 14 803361451689489531672245087747540512305094852309223632570915367146636584313753874333187980385617720404546313)
def t337 : Code := (.b
  (.row 15102549 15186325 31 14 13268469684068733087339437583147041430987407673917079990830001919591270948755183108959092562527347696743484662996068529409761117986)
  (.row 15189075 15202264 7 13 369230733523470701114377578))
def t338 : Code := (.row 15209747 15233751 7 13 1202570891231249234648309788)
def t339 : Code := (.row 15243125 15308433 16 14 3674640173920364047015097570438962876082609111479975711299077067088)
def t340 : Code := (.row 15309288 15376075 22 13 99246160133780608555095097485839516491827912386591760548466469267981126917161278474991)
def t341 : Code := (.b
  (.row 15380937 15467672 31 14 6226546342440902669787361616568485758237261115243585664101363330296402984918437629772169451052157916710555564693544036233512344480)
  (.row 15468489 15515136 11 14 4716801321852846515649821094680838497835572742))
def t342 : Code := (.row 15523091 15552824 10 14 119111950124093045110881280335110849414454)
def t343 : Code := (.b
  (.row 15555136 15651776 31 15 535332604153314794663348692598800434559473367875611358926036856141736578206869900984716061883675874216994248845857544947478518984701444357)
  (.row 15653736 15654375 1 10 639))
def t344 : Code := (.row 15658929 15720523 22 14 341538345188726936756834532033911468796030921761974652985709063636734565633579426954252042636)
def t345 : Code := (.row 15731352 15798272 17 14 92119044686059605821260234097024327826359171170872888583560628473058943)
def t346 : Code := (.b
  (.row 15799925 15899624 31 14 12521514597071138959712033902596670874149873788176949938389386351446073830087303860064227565567129123584052446707375390289211343747)
  (.row 15902208 15902411 1 8 203))
def t347 : Code := (.row 15906781 15931904 11 13 3223175877468788362207027564724520299593915)
def t348 : Code := (.b
  (.row 15940288 16035525 31 14 14183547129760822379845079961608098821938193542295681155151535706601320557228177983917498628684146828359166434942579435235256894077)
  (.row 16045568 16061175 5 13 6481992288572742464))
def t349 : Code := (.row 16078491 16146504 21 14 9915622175456712155878336325421355044203239401494290312263108281085706546990370668547109)
def t350 : Code := (.row 16149375 16216200 24 14 3767989312248780808727845232319377489749961604470694100830494799667770209981719510941731157165230184)
def t351 : Code := (.row 16222437 16252731 11 13 2770844924389674770686776324053973932909275)
def t352 : Code := (.row 16256875 16355768 25 14 340313709532866287228322965177822387298559107688514551389359564325658095373109067033216525438317714604181)
def t353 : Code := (.row 16360919 16422575 23 14 3742166931139298474778108884914646891602222011065663424770172064653190395481615627431065860391793)
def t354 : Code := (.row 16429504 16495083 28 13 7722562077507049537263043985812705739998672575106578106131812776252543244787418659839298416557471273534423747)
def t355 : Code := (.row 16500407 16560856 14 14 14902555865049008625287122260063106152649662221275612185836)
def t356 : Code := (.row 16569007 16595075 7 14 27584118535945515448165540972)
def t357 : Code := (.row 16607227 16636088 11 13 6403133692109355421394332056371214102858728)
def t358 : Code := (.b
  (.row 16643187 16743672 31 14 5242233227098795065308093217964914582929862447214801748311241840109795621860603612890198066422541224215451105006883473231336310005)
  (.row 16746975 16772063 13 13 133653622428306828527476517532723795040526294885108))
def t359 : Code := (.b
  (.row 16777216 16889575 31 14 4785918338997299373859175240517610248943694827097180869778625869852611096327425296638898085089934061948750235651991408448496795907)
  (.row 16890536 16915833 8 14 707670777838203559708382071358401))
def t360 : Code := (.row 16930368 16950717 5 14 345019364866994360319)
def t361 : Code := (.row 16953624 16986112 14 13 2799928262394139772309114430037809426116338377551168627)
def t362 : Code := (.row 16989401 17055675 23 14 2867893307949685884381282203602801231011104876188017535177657509001677879878084569732052050928935)
def t363 : Code := (.row 17058184 17124525 18 14 695041525350184803824276278286909571190317735155712743135051409101424034208)
def t364 : Code := (.row 17129825 17190459 10 14 462290337313863729838533087966048872615911)
def t365 : Code := (.b
  (.row 17197609 17282200 31 14 25796768009545173994345402769031327979563553283252031930160098018965914675479475608744246787589777634940265490829798412557242417906)
  (.row 17284608 17292352 4 13 892898807222415))
def t366 : Code := (.row 17305600 17334272 12 13 13470155172071390888388749462181745487127476005)
def t367 : Code := (.row 17336664 17402099 22 14 30833042525542508310187632308918819898187310044656573491699373558553626578882904367653802856)
def t368 : Code := (.row 17413253 17475507 10 15 854486221938371494588177694492422151862686472)
def t369 : Code := (.b
  (.row 17478504 17586296 31 15 61380183860110077837485470162469487684613535190418977795709313432584350512511092722755945911653582960036986954736535879391885731740507178456)
  (.row 17589312 17610453 13 13 98481239361337388749742105197696877877328780716544))
def t370 : Code := (.row 17616137 17643339 17 13 633198270454330543366709667536072909323132209075580747612671181559)
def t371 : Code := (.row 17655651 17755192 20 14 272241731040204427383828632357277222410216326081751009057296738711314148192093603429)
def t372 : Code := (.row 17765000 17819451 20 14 454726094196638083057767119605636211985794907332357705128140567599602603748579690848)
def t373 : Code := (.row 17826237 17895339 24 14 26179851896996205697600159069680565371680732379673801060138004125404771219295478477275683808428415995)
def t374 : Code := (.row 17898408 18000297 28 14 2449281159852131945728735166094678129851083081424353879059088193802513253813229300334944776516238933324443722349680216)
def t375 : Code := (.row 18003384 18034688 9 13 15765463632441983669841021313971029)
def t376 : Code := (.b
  (.row 18036575 18159075 31 15 4381738657037673714190627395264585184327143018674163585453838286004508639983672218860256167692076688020228960775966787189548894046969759246)
  (.row 18164817 18174184 4 13 127595906898684))
def t377 : Code := (.row 18177471 18243225 20 14 86444158263024688429898315460459208771195321842644976245826737042275753071595227009)
def t378 : Code := (.row 18248384 18337792 27 14 122778183561422603211447821350475497267272460051428995974976123771567588742306963744061925805834090510579848448632)
def t379 : Code := (.row 18351256 18447275 26 14 5218661261339410091025501008386251181645533652909472563070274121009106777885519148274804354794144670076783272)
def t380 : Code := (.row 18457569 18523648 21 15 17616318464766982644652238887201473954040983956404201649107611549850301670901945656981175468604)
def t381 : Code := (.b
  (.row 18531261 18635903 31 14 6517817050873140969050742033065443767496893851193847910142013894415707585761038511446148038424633235375774627413982503502289813756)
  (.row 18654219 18654656 1 9 437))
def t382 : Code := (.row 18666648 18699200 7 14 133681441383227906793165146816)
def t383 : Code := (.b
  (.row 18699800 18798923 31 14 16782315873004529814614504394732894276848129825323111679612467897080648829936724982268820538799478605491184034399190465304402199592)
  (.row 18799144 18870488 29 13 133894548260444245906248706379977863687183287290613722194016333605853512632983677552053543053423463192502987566232))
def t384 : Code := (.b
  (.row 18874368 18998784 31 14 26514192104451985393577629043191604344263685318863469482846908856270998955109720317864411514493119658630653832552100145792251724440)
  (.row 19000000 19046664 9 14 44887943327812424178368503444623361853))
def t385 : Code := (.row 19050187 19083537 9 14 6776977103423016901995055283311323296)
def t386 : Code := (.b
  (.row 19085625 19165223 31 14 417061052918795467322712536208121018111309716507702424301444167818225757812004319738175915406722108813573018600358914883159231388)
  (.row 19166400 19222528 11 14 20565673103401494514067335597111749425339745928))
def t387 : Code := (.row 19226727 19285000 15 14 740308505936603941430026433141082273169065146078920623308882401)
def t388 : Code := (.row 19300352 19395992 29 15 4378391091627610720484324266053908945594055194726557787332968666142043852156327126180465134965698987877491120222807232373813054051)
def t389 : Code := (.row 19400017 19501056 28 14 354031872171758812251596743711318027762378840115949825891653804431926038957744905556814039529644647553136240670299574)
def t390 : Code := (.row 19503747 19572593 19 14 25369990923628183794377307476673486922104299843451767440504685316680866310574362)
def t391 : Code := (.b
  (.row 19574275 19705907 31 14 18160671081526788172060426873362792505304933018047066774804771858029191221513313128146655361224441009768308038795604505230110765368)
  (.row 19709800 19712231 1 12 2431))
def t392 : Code := (.row 19713600 19743867 7 13 1735533915066742898467234117)
def t393 : Code := (.b
  (.row 19751875 19835361 31 14 436995023330965101333728333016690797688734844734892403286172211489908609815513355181624493874795346299086696715574736632914171506)
  (.row 19837224 19921059 20 15 323389096043624651453461311920665404510558044233248575608142219942858919502518541994954904))
def t394 : Code := (.b
  (.row 19934629 20062575 31 14 14503992887544856606899484226175875376561297270733551015137573346243966819915519220704130606241672325082303242511343430682051773290)
  (.row 20070099 20088775 5 13 33355300672035686629))
def t395 : Code := (.row 20098624 20131111 15 13 29909104985039085705869030150341228812599134957935046630408)
def t396 : Code := (.row 20132728 20266312 31 15 6684693343338607556903160551499637294522424634649538909977233440266294408964758684002779205605357403014472427585739555119485400426094691976)
def t397 : Code := (.row 20276325 20341673 17 14 229169849422421356661656437234732840017790324740296216584980538841760219)
def t398 : Code := (.row 20343224 20445957 31 14 706775447491236957166221483716772886185513158570871022891353692521874285830412416479865491565988368644183662685635117630773642888)
def t399 : Code := (.row 20451816 20549925 27 14 107223467108062083018735227598874337120944310193964532482195794445255005796637122199385149533971113260139756356893)
def t400 : Code := (.row 20556423 20615771 22 13 11708822115733384751235308996848118602202154405490332485217209417628697007939888137376)
def t401 : Code := (.row 20629687 20757425 29 14 24070093404765142892548887982097281592562291614428567091207734571121340703043542718375446694123820849274127478403432628553)
def t402 : Code := (.row 20766249 20795544 10 14 166149008323955574107656701894343631440911)
def t403 : Code := (.b
  (.row 20796875 20903113 31 14 3317506781068977281510999966797366846362989284086680031588227678950655445288790695514016880219527835212093825108125104237235279778)
  (.row 20904075 20962683 11 14 7630104769830269797268095746847395016490732541))
def t404 : Code := (.b
  (.row 20972864 21086975 31 14 11846552655167695731254786277327091387706579986802744053433384722757305176508168016798693724097508156618351383780269966573717021297)
  (.row 21095624 21133125 13 15 20029963846247357574867540985015176093327018315221041400))
def t405 : Code := (.row 21149037 21178872 10 14 7232054872461582576386254748172278173227)
def t406 : Code := (.row 21184856 21316689 29 15 4581822550625381257596019126050909217995475219067052812268263738549605993064772225546808872860497112621479882830951280655234403931)
def t407 : Code := (.row 21328659 21390625 16 14 2252790567805276065233420983382222268339309563359366989335167717933)
def t408 : Code := (.row 21395704 21494375 19 14 69760737203941821059951971042628774763088422994657697502334817286551957306868208)
def t409 : Code := (.b
  (.row 21498048 21564081 31 13 4743994472599404819132750561128958873201211233230273147411336138369393254103770884110284182532876618648338446350765046051)
  (.row 21566272 21600397 8 14 609151994807019555907776853488159))
def t410 : Code := (.row 21603608 21669025 14 15 47707371323377251276767328270473939220052375539195895468034431)
def t411 : Code := (.b
  (.row 21671936 21804552 31 14 8737991827363846752689873286835191493320693610357322347293959305768615220898020069608097724558766416163935528854176800624640396480)
  (.row 21804761 21804761 0 1 0))
def t412 : Code := (.row 21814793 21835625 7 13 347216351367029945594634772)
def t413 : Code := (.b
  (.row 21845824 21928725 31 14 8162254939404125512673058141748803287750769919091203067503051263836035628904058308925432037827028652278955591513560476849046593079)
  (.row 21938688 22015224 21 14 436425713862216234438220106598593266398014742070794488937861820042015345197355917149247))
def t414 : Code := (.b
  (.row 22024249 22157800 31 15 5536068660623347603968019973035087453093548304889495806143420802182866642254568473607311848226836164458994187842906104987485795402973614335)
  (.row 22160061 22194425 10 13 1329921440852710373093195645050568640003))
def t415 : Code := (.row 22201443 22229109 9 14 31071441298651754806951784766772740357)
def t416 : Code := (.b
  (.row 22230936 22337973 31 14 2973694725513396147096148756582082307844470931053263789379268436135501436834466592195312236052271694129050667916003865922851522600)
  (.row 22343373 22367275 9 13 38984479038212135016878068744635702))
def t417 : Code := (.row 22370117 22437688 10 15 167983166056861379484138199595295144194900451)
def t418 : Code := (.row 22441536 22532939 24 14 3760536130163172548856674724647504291426923415758865402178097870877658071329759215254838333439936811)
def t419 : Code := (.row 22544600 22642011 25 15 3255168319895886687333877361417115199793983073664764037468579560502446137074368883705238614597831512435839929561)
def t420 : Code := (.row 22649319 22710600 21 14 4616026235784025546740116366792891124795713379140712299091403815213949467165702291816756)
def t421 : Code := (.row 22720775 22857912 22 15 456577294067790934289887522257034312106153823385055270657319805954138909444549164219112978601183473)
def t422 : Code := (.b
  (.row 22859375 22991976 31 14 2731048333840827762836873656496231288455325739087202472821754820678555766144451513475802281496510634737013466207150133924465233817)
  (.row 22997464 23067317 25 14 1083780974192078599471188296065056050124974959221295233430617917680821677293959441515663228115000967037992))
def t423 : Code := (.b
  (.row 23068672 23208768 31 14 6412943197463434098608775646763327604199073853983772627058744861684168617678993574881682505190591103525597794858401617989205432829)
  (.row 23214877 23274459 10 14 159268824360061112916486576154565662084475))
def t424 : Code := (.b
  (.row 23279256 23390793 31 14 14061277883322285549977813856317376481681767489422117417404297741589015808615985457057451763990118098352887711677148933091832526656)
  (.row 23391459 23417152 5 15 25554551981143893836642))
def t425 : Code := (.row 23421475 23484825 20 13 555837532619547033173694019450003127752631820936737277121790638892895384724445)
def t426 : Code := (.row 23492521 23592569 16 15 1756118475671993786807498562767395909277808581475051606878965730060961631)
def t427 : Code := (.row 23594472 23695175 22 15 419122925196672653107393627095680538771430037819570954695387876534969673165389792640608114807843147)
def t428 : Code := (.row 23700600 23766336 21 14 1381417936823498467805220645812615346180672803947756946175812366236161781147175428696008)
def t429 : Code := (.b
  (.row 23770539 23887872 31 14 4324586346418464079720461004797691241709400756481042145373230377703735045212423955688914503434907195052919223332578269709718147188)
  (.row 23889272 23905728 4 14 5032307149450735))
def t430 : Code := (.b
  (.row 23913400 24062913 31 15 3087638143221970209221556705077456135928664885115290285856707345962335429957528036308512127948289507809039302370747388738832309170727454800)
  (.row 24068231 24115675 12 14 57620130302605250288075888412760533975074159167376))
def t431 : Code := (.b
  (.row 24117821 24223232 31 14 3539883987723190901351882820099894946029521193568432719696353426031050002377915796828464273535328753112415178840861818707418716570)
  (.row 24224200 24326575 19 15 40151098233921113513771110442593594248763366279407800473213835001388039088754087535717))
def t432 : Code := (.b
  (.row 24328512 24454976 31 14 5893168037727883042931748440161679134026970033646619694193174653808046635176599523625399220918624876225066843470821087372752381800)
  (.row 24455816 24460891 1 13 5075))
def t433 : Code := (.row 24475275 24532904 14 14 17063180996249208901078588205083500501382995205379973892226)
def t434 : Code := (.b
  (.row 24545025 24628032 31 14 5481314809422262390833006926182029979088646387832784704894586074012048726271413202091818442289695236468365960968816589698075984447)
  (.row 24635975 24641001 5 12 55773486596102296))
def t435 : Code := (.row 24644664 24744384 16 14 7372310339989270943688757281335669204010151391999345245414134860232)
def t436 : Code := (.row 24750369 24815903 13 14 1039725536249806310995589233920656159038181952549212348)
def t437 : Code := (.b
  (.row 24818157 24945800 31 15 8492842814400672607303041697842412967631863593254400088970298747492073542736122642983549805385655297734724027834145827825970506687097865627)
  (.row 24950025 24955000 2 12 5377615))
def t438 : Code := (.b
  (.row 24958125 25079131 31 14 4644567513150384105214588239133290651302285703628879268756168249967773443480220168286730358660527739290702774159804737740238905683)
  (.row 25081875 25160256 21 14 498795446385662186282745014621117433360450120013611497345002724490291103071121489528341))
def t439 : Code := (.b
  (.row 25166925 25323200 31 15 6326496279968948758835077674542393647557224292974977360085317730521778017494594199633273123173416476928828716995270667269765440531474253176)
  (.row 25325784 25375000 11 14 2263876417855744452604988434223113382376213973))
def t440 : Code := (.b
  (.row 25380971 25500629 31 14 22279264123748097182190391424604891569710786979928297104197143606386990353822047205577621233479281797783132617210637726764781407933)
  (.row 25502400 25515000 4 13 2405192554651855))
def t441 : Code := (.row 25524191 25577656 12 14 257042370045540791651961316815242404805149728199481)
def t442 : Code := (.row 25607725 25686584 15 14 498874187517671643557536057868908992728564076379096388000043475)
def t443 : Code := (.row 25698101 25788125 24 14 2327465622569945564281805273331501786817278150729373264736036823828503775927467005605123594675766422)
def t444 : Code := (.row 25795627 25864839 12 14 60276573070540525523333564875110825528925733454422)
def t445 : Code := (.b
  (.row 25865973 25946921 31 13 2226215843779340904560671719920786210976117367274751309752434082189813133558803003841230393710990265767641593510549262667)
  (.row 25949896 26000429 9 14 29837376840166225682109677672948058424))
def t446 : Code := (.b
  (.row 26004888 26147849 31 14 14074585467409937638096476005733254904651543913134619717662350072973333611737177806183933113211909682028832914856823493969954485040)
  (.row 26151736 26209512 8 14 1406294065020277476941134712745185))
def t447 : Code := (.b
  (.row 26215768 26338312 31 14 23590064757449708010529249479867654574311958981794049447797288217338346523201722213264598327843441962769517146371243342306183754343)
  (.row 26344296 26418925 16 14 2075949330471250754576396314680775369448223172441269280483354040152))
def t448 : Code := (.row 26424307 26562263 29 15 7153782632190866418673982914852331105759992693554289598198132502795799058523523861057587122562370249207578432759981648723710351885)
def t449 : Code := (.row 26567073 26631976 11 14 2981375124544070186624060704859805040130566954)
def t450 : Code := (.row 26635311 26737128 30 14 414980074071199812033040801590714422077895414476327435667258478920741888489121994758131350842062149316046679237736220937520634)
def t451 : Code := (.row 26749107 26839800 20 14 333018512637861151329078738539745613433164916763546208410757716200854968883352998860)
def t452 : Code := (.row 26849375 26911391 17 15 6882005576822023579614308451014568032849141987743933919668335946335027626732)
def t453 : Code := (.b
  (.row 26919424 27084519 31 15 12557058783751093541919059515704275073377024483360290258304899258829953858657616852492072973297563611134969625843492603707753704829128500183) (.b
  (.row 27086400 27227421 31 14 598578258900859758443575913861877809908717798744817821715739255112173374037009066135825233677933307298486851522469633399759468783)
  (.row 27229608 27259925 8 14 2440248480080353211325477783929093)))
def t454 : Code := (.b
  (.row 27262976 27447121 31 15 12889192678128638655441066827525809829256065418475435231079093065428426371567415361940266665450935278437859817395853614864307324045164021336) (.b
  (.row 27449856 27575275 31 14 19360447979595925825321310607919450105204034192319170679952606406325643359338500022845583351693058481362965588282924594854129257307)
  (.row 27579944 27607475 3 15 5414975556725)))
def t455 : Code := (.row 27613800 27682200 23 14 821355193939166642671351095918195760260404258444813236550166852360954857385705553086002138588376)
def t456 : Code := (.row 27682501 27779193 24 14 61980817797587192117504022472262371543438469026618688361227259972703269588646885209718276708074800378)
def t457 : Code := (.b
  (.row 27801800 27955304 31 14 15704733204718227842561348883627837839474318723569438520741529241815654566836177244441001145654566464676475100866115272080452461335)
  (.row 27956201 27956201 0 1 0))
def t458 : Code := (.b
  (.row 27971933 28100601 31 14 1432801648219820073811902205739476177534565072008285089704832665003087338578040119504150754061896129446873026733057593650132568266)
  (.row 28101304 28101304 0 1 0))
def t459 : Code := (.b
  (.row 28109312 28246725 31 15 152415478932322110309449441154928576576268465765747317718831086076891551301580093946724379941133356154916585942544168820257141828635069888)
  (.row 28250872 28306813 14 15 76581082652033682037599529156412937548128579916275968730301768))
def t460 : Code := (.b
  (.row 28317025 28475200 31 15 6698604872623436693507646362837545897340206097506959403198591135580724529292090452771130742409328102933458772705620675960719508854509314810)
  (.row 28480661 28520000 10 14 91997884595619173321352899763272465782131))
def t461 : Code := (.row 28527037 28659904 31 15 17839539855343846667739022113948787893700889373387625213378444877119942516338910264280003911272890912948099349994665061184936469534018910635)
def t462 : Code := (.b
  (.row 28661864 28811456 31 15 30572408623331265692852238832597707364338230242694472295304420349365646309159208068218437145299153302743610140273597567780455096435753782336)
  (.row 28813824 28831075 1 15 17251))
def t463 : Code := (.row 28837688 28937128 21 14 8355681085827668916018526997836319282590976345961337967504866336062036376241235617442320)
def t464 : Code := (.row 28940800 29006824 16 14 561768176634349388998209315539645811426873958045654514356692288717)
def t465 : Code := (.b
  (.row 29011136 29125512 31 14 100893669597193292317377577570172296875239688162688017297925544256207660958656793303819631528582171873322997631057679122513493784) (.b
  (.row 29129177 29295675 31 15 7824132036185529784409326939317801224342488336724711252032865704587396768498257539741353625903961440859974142114219869607417607439276410855)
  (.row 29299976 29356096 10 14 805791589131885766358207888949142737082616)))
def t466 : Code := (.b
  (.row 29370600 29518200 31 14 32904698348636527405737320336588729500030602529189082246604550956232534544813854970323507318250915663642410607182059216933682203573) (.b
  (.row 29531425 29637333 31 14 10693109047492157365877965351424759354659300102574189305728188319646326056390871742214509434710003694233854051688007831783403832543)
  (.row 29638973 29704961 13 14 3967467305411833721348189709054859950140665144512615387)))
def t467 : Code := (.row 29714776 29777693 15 15 11692958098570424548185693404897389946040811568370188332596499157992)
def t468 : Code := (.row 29785000 29883256 19 14 44869669341871783400913566952829658000055667218570111971715511454523640894148187)
def t469 : Code := (.row 29901725 30058171 31 15 4861465332621452258910335323300466287702859702395613412705345526783811721924741047007054067237194266548953648962505399204908537435112212144)
def t470 : Code := (.row 30065112 30194775 29 14 31871342117032174973633505071948737267260875239366803974368710633855778907755315193920580301798886591142441512795113211944)
def t471 : Code := (.b
  (.row 30199208 30386200 31 14 42558938529576545271935692455907431762653334094970485124003032734811417378218933570774026110961467788828373076930237600897419035593)
  (.row 30387175 30405947 6 13 61711601091279060477633))
def t472 : Code := (.b
  (.row 30413889 30527343 31 14 4653029045433055997486851321060830556430824371911691018384580913043487803838137339412824208625515002711453169185856379049346969962)
  (.row 30529048 30617600 13 15 39685523985279799797198166313783626313217662586951632466920))
def t473 : Code := (.b
  (.row 30621825 30748536 31 14 6842355261786212539257555913411208466016266229632176816033823866026407774810717565065391719817811382461897252460971128817834909055)
  (.row 30751424 30751424 0 1 0))
def t474 : Code := (.row 30759575 30932792 28 15 289965688489420161258142895165700335595542305774797404230441496973480467079983660841305673971817267027992437764577944375235945)
def t475 : Code := (.row 30938031 31034843 16 15 399356289820693845720410707975485562414169752851781443555859076171798553)
def t476 : Code := (.row 31050184 31102929 13 14 525560609326313719812723228655043640888027726877018616)
def t477 : Code := (.b
  (.row 31111717 31223808 31 14 40845718914661594493349960988233527395027617001182967118007549673012093089000248045944504640739789425534126050139540222535719191235) (.b
  (.row 31227075 31442112 31 16 8066712438413389486839644153862045546405224458978891202779652462462569612674738852222077257570147480712366523863272512609078833110123905707876623677)
  (.row 31443192 31453400 3 13 247170078109)))
def t478 : Code := (.b
  (.row 31465000 31621513 31 14 20432421970885096731956948282487877765952875403822078037752762257635218707473107294011486859870568032614130959935760202662255263840) (.b
  (.row 31622976 31753579 31 15 1030911616197777251854912290557159841490417695280225023790638858915617225690045215559371961026676205388508616554860535009999956570590939112)
  (.row 31758975 31799768 6 15 499289306918135284168330066)))
def t479 : Code := (.row 31808448 31867101 15 14 182097281822462049593269582504898730099347964804840666978405531)
def t480 : Code := (.row 31882136 31979584 18 15 32366981546014098115299523579164733074280840666673313492655267209500202462052968)
def t481 : Code := (.b
  (.row 31987319 32129361 31 14 12004681215374515174699684619633996409478785621955642685082322510426753480164129331800670443104780944597326798522443778851569164169)
  (.row 32138568 32155461 7 14 5051110572006026724567140361))
def t482 : Code := (.row 32160141 32290344 29 14 21062445406108250947701009580461766767298857076026430125373753646165869174720966456890825564571700839791154529350586143308)
def t483 : Code := (.row 32304811 32501875 31 15 22043824378228571377873920698013386203341123982534954258777473633744459804758743101812800063911816130497658428326804482715724697424367362389)
def t484 : Code := (.b
  (.row 32515119 32660264 31 14 9620573004454686628961121867617066017796422979738393658816121582452534333031475338087694747069844700164007288053837947226179913617)
  (.row 32665600 32709887 10 14 404946412277527755412349509640355654457525))
def t485 : Code := (.b
  (.row 32715683 32830784 31 14 18176844334478638149761068279121612484053788103758010999028302742145495845501568707419035256849333095525572911833396147038082173597)
  (.row 32833800 32847749 3 13 129230706936))
def t486 : Code := (.row 32860625 33025608 25 15 20253976883385825475759019794437684798170429311595509942674655775879245820312331550643671700297258932211017618887)
def t487 : Code := (.row 33031232 33131592 26 15 137916155996304212282614451370013845561176563066786937379450951077024018567223029066398171894372363324375106017929669)
def t488 : Code := (.row 33136675 33194304 9 15 3626799205620597939385450851856303034333)
def t489 : Code := (.b
  (.row 33207975 33326307 31 15 8451982384319756793772207026320587558733626920134597965828348437654085841960140708870183185440945757849570572818124023610265380805905220785) (.b
  (.row 33331025 33528825 31 15 14680623533712234508061363973527302018208572737926004133079346468180670181473476659120439967768349274744350744944773130902432946801958033796)
  (.row 33533248 33553377 3 14 953921525795)))
def t490 : Code := (.b
  (.row 33564069 33750171 31 15 48395899021464810753001185225328630319284182556840382853989782887215912221394880268486421452946248827943361251875419198493806893893194615067) (.b
  (.row 33750200 33852775 31 14 6799042642017272731728537211268351237831616980676991938905699126054481433050555662514436093043723911703888958220248436271706195776)
  (.row 33855296 33889856 8 14 365127694497065075576222367864153)))
def t491 : Code := (.row 33906600 33965568 12 14 133005804917297224383716637457762850225184324288837)
def t492 : Code := (.row 33974109 34069896 18 15 1075192614634027617680517821724784725893521834440309906226570122489261464207987211)
def t493 : Code := (.row 34080904 34247367 26 16 16152245334660188965798236685811918547638557260085412456130463400089745096982830184944531647608818913265756701535932934592528)
def t494 : Code := (.b
  (.row 34255000 34370413 31 14 27850964889403064419185222508804049393971863906315456950342633410130337560176077415100428632340666896897518988318917601980613313965)
  (.row 34372800 34391709 6 14 4142926585517322297950487))
def t495 : Code := (.b
  (.row 34398225 34577928 31 15 10257361107167156644008123140665411750929317312068412695842937587615198325390379284162266353202721524593485559707733215829187320891631616590)
  (.row 34589025 34595352 3 12 5917449222))
def t496 : Code := (.b
  (.row 34605064 34809425 31 16 31324025802923180748198176846171427160144100322402022297427858316160085152691877393086896310068576158502213274958303965626380386573595719507038508536)
  (.row 34812225 34812225 0 1 0))
def t497 : Code := (.row 34816408 34948067 22 16 341865171614011944359215295600420823362906760590591298698705250586236853656136218001573451733188945642464)
def t498 : Code := (.b
  (.row 34953464 35094976 31 15 1302601199131429325241464697772906396425347432133375220403138796133484302751696793551590130514966847400006980428277968902972623946872654103)
  (.row 35098200 35126875 7 14 1764427902065317937800122601))
def t499 : Code := (.row 35135617 35231400 15 15 15138908315766714960953531027392540361142177486751724747529681898103)
def t500 : Code := (.row 35235747 35299264 8 14 2089266469657517399069394745547614)
def t501 : Code := (.b
  (.row 35307657 35495325 31 15 27551643908454236135430167561257274700788151199369092361687077433673335835018401208727561666852757719364301218119174367805145428827585283639) (.b
  (.row 35496425 35597848 31 14 8794755879985908857042840818521998052688250230455065858932132073743221592080933218318854201317400871813826863296019172575175117791)
  (.row 35604800 35650368 10 14 27274762336943137132593972905384341438753)))
def t502 : Code := (.b
  (.row 35651584 35851816 31 15 9789966657063925496265339583352139125956774231378942365496455070392370655812009390626293325568546802478023334894991281323267057449036259264)
  (.row 35867403 35994816 21 15 36227507681079172302439368889467011775602676071486525514586671095698978878392186643516829467317))
def t503 : Code := (.row 36003331 36059975 14 14 57316808910271421021347551830415786849875284778523696811030)
def t504 : Code := (.row 36077769 36174600 24 14 138412827674860621216905384325041176831099043408864721683467651862574622458356474561866397426746654751)
def t505 : Code := (.row 36190144 36342592 26 15 1162361181475909895855654508722917890747961779811859550003978265865810970582810709135997483247902973629276064328948249)
def t506 : Code := (.row 36352225 36489728 27 15 9542637621253917460793237626065520100076360592350719850701673453240380053743079729356128698659102902608783933657050251551)
def t507 : Code := (.b
  (.row 36493975 36696600 31 16 1673275896401921344626093077421923382590309733855729304161938397746884356145403887668142244499632753351161857670265562307194369279234243899797213790)
  (.row 36698688 36698688 0 1 0))
def t508 : Code := (.b
  (.row 36700776 36837099 31 15 869429722387995202390295091718985323932761810663782610637973639173288516361166544954918868361482660223855243813872099533321170300171553069)
  (.row 36840411 36905625 14 14 5518174490167084850621724686808020462083579172185093578597))
def t509 : Code := (.row 36919784 37046891 22 15 1589592919649716610796124840279979113905940231813829616016633739255407749217820076037722689017812043)
def t510 : Code := (.row 37068525 37221912 28 15 252771914719515550365228167272146475577489253908291722132250699194099402375851036864953369557524325445193613582951041565136264)
def t511 : Code := (.row 37225408 37326016 17 15 26183093875479559171749177889889793864604074690410422730305515081139704473227)
def t512 : Code := (.row 37340523 37389375 12 15 1079951387620765317884994129918520280432430757547005)
def t513 : Code := (.b
  (.row 37407825 37536759 31 14 3206048762969874180721731612866406528279309780879491113874796036009371668732863698144470348167268112554745498367084017383248881007)
  (.row 37555000 37743552 27 15 24854456220956435859148667380402329097628466372871925969453924488051473687624397545366763993046095814588523095151083458227))
def t514 : Code := (.b
  (.row 37750625 37935625 31 15 38383603400537782719001372796376760559145548971748387730600535430606332224936780036972876844063721998480044231116622747941023375373836817388) (.b
  (.row 37953344 38063025 31 14 4118906251428774702065471402974274096324884030070246415058239250368560266490030435039940488136976396315619265733322640737061308032)
  (.row 38066600 38096487 6 14 4589348189173053704795224)))
def t515 : Code := (.row 38107251 38166425 14 14 24478359783926067859136818151302837544150210807051601314765)
def t516 : Code := (.row 38178413 38269539 13 15 8868716697009515461081130099117027811526666332140461260846)
def t517 : Code := (.row 38276056 38445075 29 15 13741623049365857181928113805954031903561919282059642365270140544640427972261230440585502585363060893226229992972558513702101942685)
def t518 : Code := (.row 38464569 38584832 19 15 5610232968782992801038083720317812902352835076170326405896865096564529687004728861138)
def t519 : Code := (.b
  (.row 38595403 38720000 31 15 18389157051702779040224227194861783950983906184300195252883834281214366545731687028018531739809326275572459828361452305453724687971838338229)
  (.row 38721573 38796975 11 15 19216710999077476525964491258020690700846942299611))
def t520 : Code := (.b
  (.row 38811136 39002216 31 15 6556399636089918395186767397617087563271084217571480842872693357923009393171094182198675639845311142116285976868443910422843265526189888781)
  (.row 39003624 39003624 0 1 0))
def t521 : Code := (.row 39016600 39144413 19 15 8660951800065148420486863286147560359351241529910843295757041761649753089192001015184)
def t522 : Code := (.b
  (.row 39150232 39300800 31 15 51169688243373619007370945251590290000521852020525007187439312624566632716155833760521679070229803199539042257382632137561681145329105505376)
  (.row 39301119 39306839 1 13 5720))
def t523 : Code := (.row 39322647 39425841 19 14 82980201719517284544387844042694897564823047668790170216128147085646061978900186)
def t524 : Code := (.row 39429544 39491272 13 14 1822852734930739965084997497246156588536695182343634016)
def t525 : Code := (.b
  (.row 39499537 39722904 31 15 22261933661219611632963655712678227724736266912871586322576507597979900878023010047672171961296092865648987265776918126759664027904053455780)
  (.row 39735800 39830175 20 14 1132388842009348528383761817431844018614639512648199785844927562384715175810922005755))
def t526 : Code := (.b
  (.row 39845888 40007825 31 15 6396277397268012520403679607430487906794030917676072329430313882899926229863969096011473903338207815554590098570869321105550513617326874919) (.b
  (.row 40017263 40125501 31 15 6489656211713014481488573966879408721251116001328344850251727171972111879681480258115759411046768404017116477174602483675334526345472541684)
  (.row 40130200 40174904 7 15 1613129186685963097554301233512)))
def t527 : Code := (.row 40202344 40264857 6 15 120746186825657206782336112)
def t528 : Code := (.row 40277432 40364632 13 15 16895856837258404669596246748398364497834448844713995108773)
def t529 : Code := (.row 40372416 40536925 28 15 933167830661865681846543774657415661663068710757194684294351742257649946995294449709162703513184977439555323555105202913577496)
def t530 : Code := (.row 40549743 40684553 28 14 3911302049425580637477072609260615989896021469330840859781351421740079876820889013622866785365649805311792512198592596)
def t531 : Code := (.b
  (.row 40691200 40885000 31 15 48192634202843759663163749449861231024374451034403255168006458481516888005899330010144605161655247741032233250857460197533644175814402443019)
  (.row 40885416 40885416 0 1 0))
def t532 : Code := (.b
  (.row 40896576 41075281 31 15 17284567087628640050995202022161375340458139625338483204775150959170740321037785656404445222075097551040233775880767754688846154514944131464)
  (.row 41080952 41100800 2 14 185524557))
def t533 : Code := (.row 41116608 41242901 18 15 493624001660771479007487966919617023438391251918875863288275458431872914090862297)
def t534 : Code := (.row 41250209 41416727 31 14 20313753135750911935891392128250300258186987475812753124983301364157136358637659066133148769724306626247387594753035816339690894103)
def t535 : Code := (.row 41420925 41515000 15 15 2514432672744324923659537382337788009801695006565770371928020273539)
def t536 : Code := (.row 41523911 41587200 15 14 290104846057088867924436015587666307847109185918182007227886174)
def t537 : Code := (.b
  (.row 41597325 41857893 31 15 22227477745922210663690561971663578007938485919516987875869733264887736548904975158953937541423029933990779028975443461328190934821778771763)
  (.row 41860800 41936552 14 15 24772880071150018763153692955021225448621447389325531340547981))
def t538 : Code := (.b
  (.row 41943744 42099200 31 14 9466252732344752708203352931021326228478798895078703563112079708020321354235431987617009783258788468839677445790197461905475980608) (.b
  (.row 42101937 42257600 31 15 23913660495368565491544213510806633219877476823635432208394231434563267825293696608315598135653759650664481696638967981679997905038196353359)
  (.row 42257943 42283208 5 14 14428104851055366017)))
def t539 : Code := (.row 42301952 42354325 6 15 567484591447913153701972893)
def t540 : Code := (.row 42370209 42465475 12 16 342130224516156543961437411238848448214877623265533100151)
def t541 : Code := (.b
  (.row 42469427 42625000 31 15 7933184980279182946062579102314175002631601950860790975830994703275694696277044914317593689443295666799348043338429736118758059308477810502)
  (.row 42628608 42641368 2 14 65020504))
def t542 : Code := (.row 42653799 42779583 19 15 21513691848008577513658992840310377256888079759864283162845544723250799646646815920537)
def t543 : Code := (.b
  (.row 42782047 42903091 31 14 14327104367594639364242576883927779032094310589962084172100783091107401161700474260299745382938544185525365981627336637405981707745)
  (.row 42920000 42989375 8 15 69091012429861724199377005193729080))
def t544 : Code := (.row 42999489 43198400 31 16 11588014895757234164518667293862392676891431960561723879187144170867775755643080589527096382154227061509566872129751475278609332535437721539456141656)
def t545 : Code := (.row 43202808 43339912 17 15 12963715332035066747445513705907105627723819162930232972397560808139958314927)
def t546 : Code := (.b
  (.row 43346277 43499417 31 14 3498511197928977636825440089163316320171764891235460508130695461473522482673284436778880816931510556941455350659269358159634489875)
  (.row 43500600 43510779 3 13 517023089113))
def t547 : Code := (.row 43517331 43614675 22 14 14870293181099639591219845355504491708559056165537607095118193247397110210943352512877740826)
def t548 : Code := (.row 43625043 43686936 5 15 13152722468855027604741)
def t549 : Code := (.b
  (.row 43698200 43901704 31 15 4372894147841520776002110419929344347509073224435304841284866322410930555025830077802187060706420688707716346041314736277969322910790521195)
  (.row 43908059 44032329 13 15 25687698067967581135255053632098620583806748622016357008348))
def t550 : Code := (.b
  (.row 44044011 44187416 31 14 9609782946782432775319805704987014030694800428034138851365030713729505900387744193765371792481823956960242845972458450418288200162)
  (.row 44190531 44387629 29 15 32503705621729036836094027489924059890937704288462773909560982125822563412769137324478183817315598478812568692096131287371683204093))
def t551 : Code := (.row 44396352 44457336 14 14 27806754311418922782655542960513280745801872078703762230071)
def t552 : Code := (.row 44469557 44558703 10 15 114134319129097943230920212126597638176151051)
def t553 : Code := (.row 44567336 44736472 22 16 2163607618960955766985744628166479299603735322881648198122220206060036464098422411393009156501461393146241)
def t554 : Code := (.row 44743027 44876601 25 14 584684730993520093527660130629586352189026298215290969345501536672397634907421612679891044734750599665293)
def t555 : Code := (.b
  (.row 44884063 45043775 31 14 1557435994536129064806417945242762615864034100989830615410041541347358849727809267719419460601265452745860263254795424924447952489)
  (.row 45045000 45088533 9 14 20422226426908939086896109863927932089))
def t556 : Code := (.row 45091123 45265984 27 15 16966687334340101809394345070955188618515131741784072473188485355906015942374419052432324567989660586908851713641422790197)
def t557 : Code := (.row 45305975 45436707 19 15 17715788900144884061292144752020344135983078442312256082659281061796038436939207579640)
def t558 : Code := (.row 45439317 45612749 27 14 469464935595449025664857606113844451093717030266212844116428368168234658996101334632877911801876436535962192161374)
def t559 : Code := (.row 45624663 45717777 19 14 18824600430115792307943548196733197324706197550916659127119680440437781299770810)
def t560 : Code := (.b
  (.row 45718848 45880000 31 15 5056116594876447027178916743549919316805917970510327112164401812188204101019643879936237339395885233256732773906739311044943267136553944867) (.b
  (.row 45891279 46118408 31 15 29632916672587425048035687020873031384221548650539865814836532767965530368404495322289482763886985332102779498676663926588065869570172533212)
  (.row 46131008 46131008 0 1 0)))
def t561 : Code := (.b
  (.row 46139904 46362825 31 15 40589924582590100387529234641433530310370796290440685181740829418040016131064271664781468120218770216683734784101565076157038131580535931469) (.b
  (.row 46380425 46542600 31 15 11122167436699057522297919958263276829236505032071994144067796955092660846134525001744150297554281349220003833068709440186280262019939011151)
  (.row 46543739 46551032 2 13 56680822)))
def t562 : Code := (.row 46560501 46657800 15 15 26644161249542756457164913117729651009437293144907102600133707925328)
def t563 : Code := (.row 46662561 46835000 28 15 568102531004144227849489268075012963617519431554311096236469723596718502714082233902268914513785617399822314248840434845534486)
def t564 : Code := (.row 46846107 46966283 16 15 941353969561625524109615041450430206175329050067677365265008696820834030)
def t565 : Code := (.b
  (.row 46988425 47143125 31 15 84934994749858685086554849704044398706575129688205530411130600544011778995386507594664230555013821836551772068274551282539761966270515736)
  (.row 47155625 47181256 4 14 11591343287699726))
def t566 : Code := (.b
  (.row 47186712 47376576 31 15 43540661223976279454734093725802981611509465530381832847418204472413062121157992833050244758432014255721156629869409410023616689575152553704)
  (.row 47376875 47385000 2 13 42470269))
def t567 : Code := (.row 47398400 47524928 21 14 5501476852972738052876377403840788136938111252210242308600763514691722222268862018162261)
def t568 : Code := (.row 47536423 47703656 21 16 32877378967956586093969686875298153601081209608297669220275832326012229375712534789626986605301662798)
def t569 : Code := (.row 47727225 47805224 11 15 7740091686884853215007136913769288494366136572767)
def t570 : Code := (.b
  (.row 47815229 48004957 31 14 38896550543479342145465724432434664303522962183613242469009085694964522361586291379679591431483773673038278591589099474820816719747) (.b
  (.row 48012800 48187139 31 15 2055582549193942923547143478584724110817698038022425412726375354527771070518702248399746504980532188465993679104632201609922749185620487679)
  (.row 48192664 48234375 9 15 4103349825935624976339542172540485470496)))
def t571 : Code := (.b
  (.row 48234496 48474225 31 15 23945640053282610844175069376430535702315136439807349715822276365630206198736719064188922702610457952980176178103053881812570997869920688640)
  (.row 48481433 48650625 27 15 21810580976051017138861047948495370157071478606197054343813248720196548807415816798355003067570735451571947354990777732391))
def t572 : Code := (.row 48663769 48757401 10 15 311612049247657980795519784768775634019330847)
def t573 : Code := (.row 48765704 48926691 29 15 23735662597114863586511463892101611219381787186694531513049445126343483333575642198592930327174818102573405171322148121025903856903)
def t574 : Code := (.row 48938175 49065984 28 14 2837095987128202158210842441037876121541829462861278281788312929668157005284395082636107358067331838819133804875911472)
def t575 : Code := (.row 49073713 49279671 23 15 12462996617248808425263296121359981422510404451057516647398477686124995737512743946332209573623089803794)
def t576 : Code := (.row 49296247 49468419 24 15 533815274705021355508493186857727150836519056560826685488628747718100758649823759507897548231999652682286025)
def t577 : Code := (.row 49492872 49631296 19 15 16382533309938583365378264658397049874444318517073947969452743976368367147435742369251)
def t578 : Code := (.row 49633472 49787200 31 15 21514461741980488236597577440250099189909250360847091542694471346398561930074277145096684324186519559331374507647514755190149503261571457344)
def t579 : Code := (.row 49810552 49900669 13 14 238378132818370132518075111325067441913476426778463008)
def t580 : Code := (.b
  (.row 49913703 50142807 31 15 1183661463623276711689609207945359985965747524446478990458849879659134201327797822698880665067293514034549508105813088494175174450750140042)
  (.row 50164200 50328531 23 15 8854688473075788001673731787600624179296673667992869330217803865999037004691678871186375727248446062933))
def t581 : Code := (.b
  (.row 50338904 50526091 31 16 70635974026265220449659169664532920951039284018558250739516054553135988064920641670041759073356124628218278823944836250243818817612644326550632598952) (.b
  (.row 50526497 50716899 31 15 5521866904540351142222920872139691329590691209092597610768225928644250718710897573657869130348335156026422388203766052145979110756055780383)
  (.row 50720175 50738688 2 14 40566438)))
def t582 : Code := (.row 50753024 50841175 21 14 24041512069857800917527582585522586367360149536329353341543326716380763660149991708691960)
def t583 : Code := (.row 50871744 51026248 13 15 26701084952632792090794486369145538928188034789940167969976)
def t584 : Code := (.row 51039576 51170112 21 15 14080213588533106052252020841430796981581557304883867368962025129393986464380248640180882479561)
def t585 : Code := (.row 51171328 51375269 25 15 31287410099672085200271344658118807375761662522193215251918505028088869145942073435176399900084981146563979317399)
def t586 : Code := (.b
  (.row 51387336 51520000 31 14 5553735702606166162026301846404424040676442282504031352300730188597401023054336560657973779467725905504942440678757832507205520601)
  (.row 51521679 51580683 9 14 65190199929425473915662764613115232670))
def t587 : Code := (.row 51591232 51724864 16 15 287882176760592567243313617126225059070411744211323071304022824815966464)
def t588 : Code := (.row 51735879 51897384 16 15 730723420191598594301787933505885997787146620227514010743724198894440798)
def t589 : Code := (.row 51907392 51992512 18 14 2092535286853190527515904573899573236223848099137570397753253961981163914432)
def t590 : Code := (.b
  (.row 52013925 52250112 31 15 3559397290114549734793785839441979376262136826341734575200512949157180641694416158040151923042251110553066380257132434442584337924868575411) (.b
  (.row 52250779 52399424 31 14 1668747424003722685173743825582854729526369622315474333061408861706113953167434637585551285532327803083621187025234759897782011277)
  (.row 52406393 52423371 3 14 478572578500)))
def t591 : Code := (.b
  (.row 52428800 52655625 31 15 27216138630302811635894722122117966755032984603565571473132287489735882849936789201964067094167749816745168227979018513918270128532784981159)
  (.row 52657189 52842031 25 16 71536756822283852671743575222107118128022514705216994386225442501604002460333852104951590014180466985621363528602956787))
def t592 : Code := (.row 52855000 52950625 7 16 360493318697889073082336169442320)
def t593 : Code := (.row 52953912 53125000 29 15 9206434677772078520140163214365397048441851311955817239079772567445917470139295359297962150866476176678380688907113756756017570087)
def t594 : Code := (.row 53128152 53255488 25 14 1952012808088273284873962293726671652195685065098765067232736184225759871356577323421953129178747389927)
def t595 : Code := (.row 53280351 53465544 29 15 1473735738340676097218750408366351209159685897338906344425407293212756388848096384736948555173080788595673347969215618572312544681)
def t596 : Code := (.row 53482275 53675752 24 16 737777993918107487637180696206026471636737575226617546169975880222660497909533579076170473504266002623216783546192)
def t597 : Code := (.row 53701011 53817291 17 14 148044676553277017071725069772145231330098175918503208783897130329922693)
def t598 : Code := (.row 53831569 53989416 28 15 366644025527285559828877917144599610901316253609324004553359966398535792580607006113252036109460570816360739647304576741511428)
def t599 : Code := (.b
  (.row 54006875 54219763 31 15 1128286873581303394890179441685678267783300606876630956762955764347116216181591927741323415310387576764567471221152720741080768105447755454) (.b
  (.row 54236875 54436248 31 15 23523589975115735935797724690972581002142432951402438389458635328796939310394004322193175990740072561315950628648655205260491416081517064392)
  (.row 54441023 54518464 7 15 14720913408918108226084145679518)))
def t600 : Code := (.b
  (.row 54526675 54723592 31 15 3980366101163798109917303490746025773466748893321232501380753328960873695307710127876137740263921958592985865410522204972569785392773220645) (.b
  (.row 54759159 54987741 31 15 9786354532411445870833850185162478667406180457310569194341463819832698159402276318306870391211816895385828007225274482315947389478208799561)
  (.row 55002321 55043807 8 14 4927405930842280203818440339426400)))
def t601 : Code := (.b
  (.row 55052800 55199232 31 15 15071767545623134921404777588247579565471692820741446046282095397213253356266960545552395459222380257270844652484677671677694675610496927896)
  (.row 55199375 55215433 1 14 16058))
def t602 : Code := (.b
  (.row 55233475 55515625 31 15 10330781579961947962282203298438091241854223520600106486964266390026785169496355853179952609487304693702854252765383276290178887894462831466)
  (.row 55523125 55572439 9 14 64935659422113575821179429703107125706))
def t603 : Code := (.b
  (.row 55581400 55850984 31 16 11713256706732005130574283442224346899315837411605049386889573063639197393720474934399669778775490558655732517825360367513428085385375004373540767264)
  (.row 55853568 55906200 16 14 2133146848015371430723142668210994548584196733855282780128929366729))
def t604 : Code := (.row 55929951 56089341 25 15 7746620979610766609523510481017855660926820593412277814703518561525813865649183310553425798973512794212850599098)
def t605 : Code := (.b
  (.row 56112056 56378987 31 15 5637639411274155613526188608218674086434921363651584205222653054952895670516696389500195591629548652196575348807949896233997157549566780296)
  (.row 56387368 56607232 25 16 562781127210915175360473343120450291477518504515500797397901854254182169849317027706399439766023084364214345598866298584))
def t606 : Code := (.b
  (.row 56631267 56807829 31 15 308919957775726294496044596803062757778221856679094504783125617470057165646549853982407017377275314858365481267158456225640949565565701981) (.b
  (.row 56810600 57032019 31 15 7800497787773757560703941839928455154268568653628710727405212296334830887360692314679729224917557025268558032913061797781808739077638489856)
  (.row 57034575 57146167 19 15 4491028156873850720536500039093044144819655805632188147354318470611448850417164723641)))
def t607 : Code := (.row 57149631 57305600 18 15 541976319945412134161885532608620037957780306723140166769406656483455920809185153)
def t608 : Code := (.b
  (.row 57326533 57595384 31 15 5373722000130103651346588503179077099695315941934562065206056542645947698376383531589194744692581245448457153032060333059743279015687098643)
  (.row 57600675 57662759 8 15 699951995470838221011441109100598102))
def t609 : Code := (.b
  (.row 57672648 57881593 31 15 4478846950223800282613749950004650712079095880591793464144099564571923931016955507183879915478832501136330349582163983628572710354118545976)
  (.row 57886400 58014144 24 15 232219751492852598955157468547653434161814056784284985431313897464201472205811533317368858483385912291772288))
def t610 : Code := (.row 58024967 58190472 22 15 577322750990114950489045811371049361782341607629987718566229074076173696279360456018390063624494073)
def t611 : Code := (.b
  (.row 58199375 58468168 31 15 15964747327889155835464166441988723334752285082036680626346318390516812050668661533496884665235935504211423004539935588035084477986094072592)
  (.row 58472975 58715263 31 16 11269634881148555005378705508840636755540774760953248329250276899892733062062620541636035728535188783258380408445661431500188181827437800275080977393))
def t612 : Code := (.b
  (.row 58725667 58922136 31 15 38851318280452377910256011430558582093793314437488120940461187472827267193511412059895928654043751655039130814644976816361722109215970855581) (.b
  (.row 58930025 59181759 31 15 9789362690302450751185239691027828004944509628999889712772452413026858773444921606866206180159888174524502846121916257359107841870207551127)
  (.row 59183784 59227047 4 15 493356816019513309)))
def t613 : Code := (.row 59246275 59414600 29 14 62702325348194952304622516226807465030735745389464212522962566093015469837787467336164868858314996321782600703039718629188)
def t614 : Code := (.b
  (.row 59445243 59732288 31 16 21153383166354660749544515546058097631155578001204360847090522885520370802807282234865205028142893502841106809537984774259889177555195647962433394605)
  (.row 59734675 59765625 7 14 46907974874324715592696730597))
def t615 : Code := (.b
  (.row 59769171 59960979 31 15 5824935856810633108641203579467824413993866459107606186323103500807205933009728327907262575854317884396327091552122718307260730889852886148)
  (.row 59963904 60108039 18 15 841520026662237631081452770524414392730500882840129380943181884589279497900791296))
def t616 : Code := (.row 60118443 60288767 20 16 340234979113100363622795996362810225997061975217944332582582807764754831466175036615744891128469)
def t617 : Code := (.b
  (.row 60296984 60598125 31 16 33630689745757319996372548135358898176121836241738729215236309613698321770501901832044025248403587163004490752542039400036999887305550655817521635971) (.b
  (.row 60603543 60766200 31 15 18025804726343083292530489935138361566955746059284227829125922260146020195385840485839750816816410600611644821755809048989834111247497921969)
  (.row 60771501 60813909 3 15 11404535125412)))
def t618 : Code := (.b
  (.row 60817408 61064575 31 15 6812555754329925194294610074191500322348845907981685770148217583452232910832739446457062434589965113271679565483759236296488418543885364736)
  (.row 61070009 61333272 26 16 41357529030095329122284858896709118432654085645186087609380087196589253586566957003508884638433307505205866425824835144780423))
def t619 : Code := (.row 61363575 61514075 23 15 3119917251032078850788270800221525850620753642036256275465735702518219937442145538678456794350327866161)
def t620 : Code := (.b
  (.row 61519549 61747525 31 15 33135937909079241976300134401636756599023027254675482810765521885405761268345427879184408064287138860159996323587822188975183479799029966659)
  (.row 61752600 61858225 18 15 191812156172761036850527725416424104381321417979222693445457785464919518209152680))
def t621 : Code := (.b
  (.row 61873427 62039439 31 15 58260819727667862858388042302168016214958975100583018106586465450414579853194162338004441529314449392485405424986885527873210511827622992301)
  (.row 62042112 62213125 20 16 310186037410807643153198568237833231386695727763914434901694232290369043911187273168761670271768))
def t622 : Code := (.row 62218312 62381704 19 15 33903861722475194268545478650070988977981558452765918070058489574410375800136647053471)
def t623 : Code := (.b
  (.row 62404056 62675459 31 16 58548809870124637649222538019617279722695698771985604796959348215344437524184921146198406767980742634211070943220126494060842890925613987848123648688) (.b
  (.row 62678889 62874063 31 15 27000725610390168335424608729354787457051612730652402177941848100486604599994891078773328703050854164354629155975147509960971220794029610376)
  (.row 62886400 62907208 5 14 917515757878913155272)))
def t624 : Code := (.b
  (.row 62914775 63085000 31 15 17700022054117658400058777070061551262946590576953081840597520150160038620233627354380680174552199238827476612230395273952280722554764039273) (.b
  (.row 63103352 63412811 31 15 4102613420186843752977586882213561101465705125118977715506302039978196430254785953728484752783995287012899087648227428142725628535537719479)
  (.row 63420651 63435789 3 13 379415211464)))
def t625 : Code := (.row 63442368 63602253 18 16 12355080328308684397393981740806349021780402879925260059250038820398269135469053159425)
def t626 : Code := (.b
  (.row 63619127 63859752 31 15 71381531470272508145960549179858046959386242748024287285217582672685398397331815211856263885148149565588195344128100545743284912399492486172)
  (.row 63861112 63951525 16 14 10738058970683327782079336613858176566127010861005522494823696564360))
def t627 : Code := (.b
  (.row 63964472 64242477 31 15 23786680265796164397947160136226330791180462684506206394104118015792750360027501391004019666096904397530965166936108013658341778641244256968)
  (.row 64245312 64304361 10 14 504386820397277603303203736318054067080061))
def t628 : Code := (.row 64315475 64474424 22 15 375407786220765533856326400703444533261800997344026174444328326758377223003768242243862151049001349)
def t629 : Code := (.b
  (.row 64497267 64815725 31 16 17020411299533024771466132338979036860804730495599351378367572689301255081497529669498414071513539564027955365497467997921831087520175423192798139573)
  (.row 64821757 65007371 31 15 2570433962252486706208092307216418294267260964951520161389718138382269874632471920903503307308738604132178107000836000971749096264182303514))
def t630 : Code := (.b
  (.row 65011712 65254721 31 15 2422964458997113176224596986415943660686511099141172325530928507222891154004620195322980667312660088359499858670617383926516311427314472117)
  (.row 65262267 65502367 25 15 49205543752084495717590020298211789786148236759571432909275301706573341057433139299829335635235363674019274329661))
def t631 : Code := (.row 65540200 65696832 18 15 89125881321052901894518853030483019698069180342046198005423121379942190467882373)
def t632 : Code := (.b
  (.row 65716288 65941128 31 15 19560956411647186983555077445905654228110142793744332699361408685635295787306757542668459818973378234712496751379113683624417545163099570385)
  (.row 65944611 66040975 12 16 252768244298385672694646619303720148411735145592499703974))
def t633 : Code := (.b
  (.row 66069432 66289664 31 15 6573582264748393705488268403392063128948309238035692237202526893050850856429414400014547678506170674142845902971606431622122617562104296353)
  (.row 66296600 66405339 16 15 29080845817650373997423285461084400316376219193791099042059674531956264))
def t634 : Code := (.row 66411189 66581944 18 15 10837279077573026829269142773262868481064069039431898076175739514591647251464579)
def t635 : Code := (.b
  (.row 66646528 66863125 31 15 4508187916039537416100484923796289942249698076175297769558374327012913064220715918183754512795911602180091257560622260095831819727719907064)
  (.row 66863329 67099032 20 16 104657760210327843600102417377679898542223935863811041483009676475668890009305818857376616093298))
def t636 : Code := (.b
  (.row 67115048 67308032 31 15 49376311301183984312259595554568303692745275629995161013884651985325571918540612685224475839849534095367978982908420352154024517406791468835) (.b
  (.row 67315325 67574507 31 16 70086645030369495326723767830435683951014327293031330265942371586479278951935197112579511475692918473722289631840645538649741009015908038776328819267)
  (.row 67579200 67806200 29 16 8512051077626620183080991117434297680261782619979040973657563306041567368060033067207820119491196768418763392179753255243532197415260534200)))
def t637 : Code := (.row 67810671 68146897 29 16 5576679884730098905312805214553898209502344671868279608114553519879816492557740870071644975116648054031540165821949045531710196167440337296)
def t638 : Code := (.b
  (.row 68158584 68361975 31 16 8116572241824819001600320572464231721984956019382286577269618724487910203513954550292757252756572928711479797484860497708029500879674902684223998091)
  (.row 68364049 68493425 21 15 5575440772861778321014561653357836228552559145321383043467335748601159684196258768545154905127))
def t639 : Code := (.b
  (.row 68515083 68762925 31 15 16810868865724016017103300784864816524028308386366017003515725502955556313424593803012674138845446024928955961419241239387669131843747194101) (.b
  (.row 68792472 69100625 31 16 5874162091406434120659218142720295358648593904381125592501147765762278086569112832376319155758938226816047201614093504396695953464353688228497985843)
  (.row 69104425 69186600 10 14 821886970812981516375302264418290164383662)))
def t640 : Code := (.b (.b
  (.row 69215993 69391872 31 15 15621421844337309319205874808293238091253433149962613283087953824957756671408802591008127930780371055887640167552692056590408045956488204999)
  (.row 69393016 69644575 31 16 8687827041529333608368467312789228103247076488915149069066782444281648194286400763775764965418891155266255521703526741353804109117879670732918431104)) (.b
  (.row 69666597 69854400 31 15 14104366011942774404152081241466595863629617609882549935796498370916530088406937276405621893072643949371017909005077240679016521735834272563)
  (.row 69854967 69889600 3 15 5567027616161)))
def t641 : Code := (.b
  (.row 69908125 70227648 31 16 10143359294505912448149485918493566691866776764555097055434823637960642921103102913533993553927364222230975880755466187615754591555731014145111264763)
  (.row 70241161 70253469 2 14 171214658))
def t642 : Code := (.b
  (.row 70259112 70545088 31 16 22451891717288854891738640789426655633899741365548538592151444043550109238344618177382034981279577463270022010378073532604353154863701596967300040176)
  (.row 70568600 70601544 7 14 116427723158211787685909332867))
def t643 : Code := (.b
  (.row 70620264 70805592 31 15 392533472795015821325133787312207651918971083951263770569443350740859083459928913742948763207986543394902279787956457578543733406582640655) (.b
  (.row 70812225 71049069 31 15 74365558312781963133858741374055769746006509907061503401757359769845413982070609270517270534714052402704846232299919650474419686881111496858)
  (.row 71058944 71296225 20 16 92860102793807816133759953439946558169136852008238733536914572897905124455490723480831196803841)))
def t644 : Code := (.b
  (.row 71322048 71632925 31 16 11953268898899728399719715369730557365590517252426639267066960111043565749113946328275323689147469601595396767998090948835525918906483543977520339352) (.b
  (.row 71633016 71849925 31 16 9833644691115265164228176985241711777590154217624827002578293739962116279391015014043806535742707874416959027621880388391911826189733579859614505544)
  (.row 71856072 72000000 25 15 10822089884181388465304385845475144387533006244789491236019253416325673518296229900375407985541375579166701855865)))
def t645 : Code := (.b
  (.row 72002925 72311616 31 15 33780618070652946219815303465434566374375558803106114988674576752654812097064811955736558565785341178011717143492665786569821223828574447947)
  (.row 72333261 72343925 4 13 4501998074537675))
def t646 : Code := (.b
  (.row 72371475 72618475 31 15 39995381886328985411679075171789696509132265154218110590954339782478507994827256467820339851882155859207372831002926745258226358188629410546)
  (.row 72654309 72696767 4 15 743872262287983580))
def t647 : Code := (.b
  (.row 72716800 72990400 31 16 9989741695147253313536146911219365722265475494576185088560395107563126168310868885642833191882955584723868978009931043237905031536741790535858744640) (.b
  (.row 72997848 73219419 31 15 41921760257726528980532039500473723121327891835838661128830182228496953115490714928378085830500500286453991611495872697449382112980989391912)
  (.row 73223352 73396197 21 15 12852125478911381279810545408731344798739918916524929849101511221427844013874912200214856076160)))
def t648 : Code := (.b
  (.row 73410624 73673512 31 15 20117170493648111140276919165752853474004048309887614608663489545129931441701126341606022518275372862186476368710034443371949269775631457811) (.b
  (.row 73674104 74048832 31 16 65657277061887770671170054563888913671011104014035480677722109374082660765471367337759710512081721687892942633600782987057035358800362845295726832328)
  (.row 74051208 74096200 7 14 149948470661399826541661631343)))
def t649 : Code := (.b
  (.row 74100416 74360000 31 15 17955198043604387949402449228492671225447852409459742164357058138949529541219866653486375404467578998695713966532362275425424352539568083064)
  (.row 74377400 74446400 12 15 679836199275016478995118219704982164345872592583004296))
def t650 : Code := (.b
  (.row 74449375 74701825 31 15 70486139724636941713376088210137817016347294851130341193407845508100467876745253462608953246040930697134205243035608899622412030728600802458)
  (.row 74705400 74788864 9 15 6721378139389200968554528004034271975797))
def t651 : Code := (.b
  (.row 74801727 75119768 31 16 18090751874179219289447490589028602680113915536424471745556432318027781006335406524939969567757059343082113433794199164223745766931912613439379344786) (.b
  (.row 75131225 75370333 31 15 48648880673634912138942174930746570933158205245430850137530213572950561092078118510871909524413681409766998133934895382812181222226256299884)
  (.row 75372479 75493061 9 16 2262934912643904385077581410257139262368872)))
def t652 : Code := (.b
  (.row 75504429 75739851 31 15 14104674634479722536214067814827953585716039639895055340929354665460184735122759240850261254018330601370068828692360915042208945488626535988) (.b
  (.row 75756352 76055112 31 16 40711458267605040716062261193167526322190567757713573914299155998375169982030738633184761066808043543772229417621076595308859036737257150625818870440)
  (.row 76055841 76190400 13 16 13006463116182389865481865695511251090273449794315647434754284)))
def t653 : Code := (.row 76201875 76544897 29 16 13172076911618381091763194407294140246364512379341701254448197067551902966343396457952417467760135694057367419592104717588220956158494524837)
def t654 : Code := (.b
  (.row 76548416 76801725 31 16 9580815548636350875569704912716886279815006661513532502749734945411152145841093846386334551331240707554144663348026935190581379762061304980486228979)
  (.row 76811053 76895000 14 14 26820513465051311709242924322668143137461686432158886946323))
def t655 : Code := (.b
  (.row 76899375 77164425 31 15 23471277961849528850141054138634633530977992176004852501168591362443389070052090804090030258343735881615456297111932910758527153119609983561) (.b
  (.row 77166999 77492800 31 16 20007382492930549373941247275449968149496686943307704893868820874975344600042114163587940322681339444081021467286901866380965472767846903385468982881)
  (.row 77493429 77580800 10 15 551992452413421232906432172656805864119488732)))
def t656 : Code := (.b
  (.row 77594624 77930325 31 16 35850371515646941239243579062057239592663440207765772018703327453820419809687022985888490375393711763357631150996491723527782991304152839295090562541) (.b
  (.row 77930424 78125000 31 15 1814577721766049529462660590747646424983439170123003334818332363553837939036570862499527238541097316595109213526819524414889457418945257439)
  (.row 78134787 78285123 14 16 2847976649206214799969315639148894465722663703289521334109607569981)))
def t657 : Code := (.b
  (.row 78302952 78531959 31 15 28815101846665178976146523553810629264855218697162797468584611000388641731305157493674623918518279394669543515051240260034286952420637545707)
  (.row 78547392 78632659 13 15 3866689037021837857776068581899301798280325223095849719872))
def t658 : Code := (.row 78655192 78992557 30 15 144850942533515178341467277474299882437736242079019252202973929952107805148884446469168632193655296167960839354717287523965820092141864)
def t659 : Code := (.b
  (.row 79006104 79306304 31 16 20019822755912603677274441351398838355420077801244044931279547988102668312397857401084983586242233748178540571694269939726508464627556925001973051225) (.b
  (.row 79317784 79565096 31 15 14816370771966279372769574555495426371784768287553689625032942175259126435680203471409927973111878901729919300923271644131881252338145436997)
  (.row 79567649 79680832 15 15 6028395185188330124614532926560803906094077600020907130190210648308)))
def t660 : Code := (.b
  (.row 79695000 79930175 31 16 109807587433569654730892814260386432524589087538996983357411492296728391633599127066386757301792769223890096301236361360480748471664940738368522113145) (.b
  (.row 79941312 80320163 31 16 15734517503496469359658622914370250093841915620135071627537271777302482273632852494242804898136386860541316303781873463461244441395418572550485536401)
  (.row 80322025 80371499 6 14 19153950964633858032104911)))
def t661 : Code := (.row 80393731 80727192 30 16 741243103863592605217421199665300898413332019853348405397727876767205355904977852493643249882902687537301905310741047841087277723987091318375046)
def t662 : Code := (.b
  (.row 80751528 80920000 31 14 10824568669110382389453559709385575234125580595912453573539545795543521070223520000507570192451032991892019913853039006461064202064)
  (.row 80935317 81087552 21 15 13575364282444019009174123242176887028119967091333094374987730894954213629572672839816302959278))
def t663 : Code := (.b
  (.row 81093425 81416881 31 16 122303904150103895481823343758182028246395388623979635188797957332692060526781829012024585251941643258390577916770106885668285868015503914006917154511) (.b
  (.row 81428984 81695075 31 15 24849297913943752375627373442190864426485152159175947305773487632270685882120976611060614985485243865327534193811550184706684088246467666632)
  (.row 81724175 81758656 3 15 13048142156664)))
def t664 : Code := (.b
  (.row 81800719 82068129 31 15 3244631234528736844005791784539777125859399175149798016401180529436686857016946616596058558586122169751024045864232065884882533181897840177) (.b
  (.row 82088512 82317312 31 16 31489234312672974517598035789455947395450848939906538651970121454049288502557982970224400579454798353422129947841687208801411447729712775328261409525)
  (.row 82325925 82487808 21 15 7095006074445132752100787618083493222766776442277128393707860726264214937588009295290222419102)))
def t665 : Code := (.b
  (.row 82488861 82813400 31 15 13446710092110376535136200032976323960589067567856700635615312877511448279458179707903350187966316243959132262193902724951838489439559799850)
  (.row 82818112 82835136 5 13 9910564272147206760))
def t666 : Code := (.row 82839744 83175521 25 16 131771593166579931571887243404054919432528552180198280786055224965327839574215943184646613543113099141897369093362831067)
def t667 : Code := (.b
  (.row 83194243 83431075 31 15 14429957604987321541857762158102317849003658556292873913132530244296289226707711522030877623795460561058738349403779306449645546758106290764) (.b
  (.row 83448225 83713981 31 15 77934828483638028238824742376750850941844798726099804463357582313469185532180794572055352924723948717726818138746927726047146046201769858156)
  (.row 83720000 83883737 19 15 4494723833406185565355510427740804930393502919690181373632876460672133530882993896935)))
def t668 : Code := (.b
  (.row 83897856 84190392 31 16 21599773827203634041358198375572926440527561689514024399506168919531578158993981819856738892757997134771652859978601768255048172142723331803742536751)
  (.row 84198976 84572824 31 16 35663641926142914961754712389793113629893334406215462612417832205407585203840151035666317001793273838010685106820436364956593098639635895248239347633))
def t669 : Code := (.b
  (.row 84587328 84829888 31 15 51170028860378416512868532297058916254521708738409285178388986748770443685066429524882183494222561520414336645904892641742965239048032796160)
  (.row 84864825 84931847 10 15 611843740972623371512096778411393461139708735))
def t670 : Code := (.b
  (.row 84968975 85230656 31 15 3163219259491233115394499229837896063266221109446420228349607634902523467496697407077616608588530092214351316101798385692021697139188931241)
  (.row 85240512 85276675 9 14 38896496300814971838660457848517435687))
def t671 : Code := (.b
  (.row 85295525 85631875 31 16 7277964388552164836338491720236226400478999070061947339623835420322894790793142836758130813245889197074402520921813973662566444987098205627665616475) (.b
  (.row 85648472 85951592 31 15 36682894509545702895681102889977223071249522303017272305550571852232158092434198980994236868167649988950885012320217857322131406752683645800)
  (.row 85966875 85982600 2 13 66158050)))
def t672 : Code := (.b
  (.row 85994216 86357824 31 16 6315531347206555981932568090287462994617394186614260301492535786010058939675985806721066042634106715635488809426165496173926774987839139747228652043) (.b
  (.row 86359273 86602437 31 15 11123990146909891430038778252524911720819707787438711169754216034288446375088218419731258067561354419201083240528040010595871628373822932946)
  (.row 86609600 86663104 8 15 196338858848700216099996144475603647)))
def t673 : Code := (.row 86683527 86999913 30 15 704345112326520079884093146759565385067295429070082106977395153964412910679459765747652943891670506249619094340030341320200922931988980)
def t674 : Code := (.b
  (.row 87044776 87368099 31 16 24269336600447691643892376053308486459209617184556645212805969506614228473855772670281202960588259278589450185049020775993364119019332911645536422633)
  (.row 87372792 87372792 0 1 0))
def t675 : Code := (.b
  (.row 87397184 87726528 31 16 14709777535637729458584943026486046008346996251018709985583724801418029610083356280563816954122251912324449814620919357807195313047335982058710446784) (.b
  (.row 87726807 87933608 31 15 26844546050800080049258791794285659577246676876301837519467104368588700146348349312876807607960363924738968987030923315840469811288521021290)
  (.row 87947613 88062975 11 16 5143193374470975840212407268259842318998288498166052)))
def t676 : Code := (.b
  (.row 88090821 88447464 31 16 7692110756011925190273476477067251116268238130323058172239220284516345369637367519980031896429210327155230233986531689550355092436277778745443589763)
  (.row 88449536 88771059 27 16 919612272990818387042830569308136460234727807033355640782783610439019788023337504054711765174429779011775783978152723889478962693))
def t677 : Code := (.row 88783128 89125000 30 16 271707918222366509910742702501872487027119702033014141198984866673104760735328375262693225551064164193967130881206748355252532299804898971878227)
def t678 : Code := (.b
  (.row 89130456 89416600 31 16 54502990808044775827870450730643699501037717059158730802396490338060065030416767370140637213815045011764706172245546128286943394590007546529905117224)
  (.row 89448219 89468712 5 13 19534077459511741140))
def t679 : Code := (.b
  (.row 89487359 89695431 31 15 90578019166180854895981714869405291096988428171553896998771851426116080663104609351001097297990683564799670533945921146576970197784102593) (.b
  (.row 89698392 90036947 31 16 3582649658900783431691311494701461427784541635385829209649075529663742151227684866035181373057724387599455367076245089733541714964706902203764244840)
  (.row 90043200 90168832 7 16 1379134636073419114335447550725757)))
def t680 : Code := (.b (.b
  (.row 90192384 90533888 31 16 33600095540752920983197616406001754608470290646168295715646792365362194456008392024418295897805378357393170058342438524223274436678050554623218563469)
  (.row 90536173 90818091 31 15 44712858089019162982823283557412141500630882159454165568671858569248467884426903289176046716217476421554090900430382679970095106358272796640)) (.b
  (.row 90836200 91102473 31 15 65337547819445413651908615194640366854046877220300384146723512820812431329344740776077805176999059132007481217800680817194290302985730597941)
  (.row 91103544 91223496 21 14 14565382821279226943859171905065953905893330566712786336369187824609589192886033259170696)))
def t681 : Code := (.b
  (.row 91232064 91629473 31 16 36989691985320959187667951488006351118519531345976553822206947739900025123611982978494967360298297600939332284910040183297928618642045455003524012224) (.b
  (.row 91638976 91941304 31 16 137232148166787916935100653976853307389736317029474759566919603363409885342487678026324303258226814874588728423901495597683002522277703352827240994453)
  (.row 91960000 92261169 29 16 1105691088015544526117244479994663709207500277628212119498541586519214915856081557557453750452141582678913144797423041874186939945189839569)))
def t682 : Code := (.b (.b
  (.row 92283191 92546181 31 15 9161045431253924937522017618382401506040895883907676856217489224055382687238163678550679100339312231662825489220163709345415149016523313102)
  (.row 92548544 92810497 31 15 34054211273332653956533876988893178052382974232012409172794534548832746875526753678769926729611490582906339998880642801374781890804331054144)) (.b
  (.row 92828736 93162719 31 16 16554732036653068528124486396176475755933612814625112716885571268747468162280824799195869041526283489722666743351195800253782680484126411720472991603)
  (.row 93165075 93297600 18 15 375114121560012578966399762212536545919606428473919919177745473115678759193842869)))
def t683 : Code := (.b (.b
  (.row 93339400 93791771 31 16 2806706123902639200021739156871244674656613333912306226864126900344701304300596985193094356276447158534828757759122194600541736782266479700928381176)
  (.row 93796875 94065400 31 16 145083428594880012567007817441351939403617772658941109268692687563998951916640834991795487101452456125137402978608080736606188242057278060241925117550)) (.b
  (.row 94068373 94342248 31 16 1097004429097747258762461578002866095332813454056406641093813688995208207411932434363293965780715694354804401778643479397844684048838805775541543275)
  (.row 94348800 94368904 2 15 77514059)))
def t684 : Code := (.b (.b
  (.row 94372525 94714191 31 16 26853398404652872469983930220689276806509929949750667296202521785014443807012928090183646139363350859120771866764160688005332539479823813127824548046)
  (.row 94720000 95122664 31 16 26423394307407436332338310717162403013977625598900898876255295179562097192365073204069496623257682148959080426959582536783202315702702236522460679944)) (.b
  (.row 95131575 95344375 31 15 718979802770840789836614862196914908100196734395938361200427548915559669619429611021498693617034168192046107575660297481550012516800311860)
  (.row 95349800 95415397 7 15 1947678220790804103268699968817)))
def t685 : Code := (.b
  (.row 95425781 95792697 31 16 89485235062130796341346810418591713878456691914798844901795907949802250152853390165014124672510049426510688181677183444198553917451905863911609999011) (.b
  (.row 95795000 96049800 31 16 11288537354585820318010496440189224883353600548881317306870848989361028230106913111679302296149918225195694611635904419121922982296014005670664474115)
  (.row 96058179 96455744 27 16 2218984618585930494673785930908181040491714578853438440184465643516897094477780921754982148000436843677564859300766204839294600590)))
def t686 : Code := (.b (.b
  (.row 96478200 96799941 31 16 28040065273627622762303134807720483593349571119110965172652658861104045404823635919360446995885414676453715032147842334092020192826182728270233016351)
  (.row 96833088 97144749 31 17 48435729958483943369660090356417143455699512373641595635371080807649142231062265408235630325225797872324748952337009019815023130547206714073749931101191945487)) (.b
  (.row 97152552 97430179 31 15 451731007452648996003871038020820074850746875887249074117825697025747719566812826065778418026300849196196628808227509568851759216967210915)
  (.row 97433336 97517056 13 15 15372978763763824311761415786580040609448799843793329457568)))
def t687 : Code := (.b
  (.row 97539673 97925373 31 16 129256327076479731553588451060827213287728679220927912483872300787550418297078013697875529895115822007263057718859949614631976174336526958960537258340) (.b
  (.row 97948747 98294391 31 16 7854927701623529008177068491065724195225750281898227678028493135331283742687988564245777854909232345691373528518799197014340554289620474548559546524)
  (.row 98298343 98564011 22 16 942753869854830514214287455959230725404166230400048828028828344730906891472640484701243861824006415144558)))
def t688 : Code := (.b (.b
  (.row 98571928 98847424 31 16 17557077061288636894379895656369856711234400158440624650382339034860703145112594706630178562038564986807897195823321840632336853821282297675000928296)
  (.row 98853048 99113417 31 15 18635756652327883447349496858321053968606263439338038852561079896581579613322030512195542401405300721910899129520988523736505117123981444208)) (.b
  (.row 99123200 99500625 31 16 9019001220346720449147234494155144502618696923387723459294561451940659813290133532638881973571339197605403108036423251268694534279946332597857181745)
  (.row 99503397 99599311 6 16 24524356864986686240484428059)))
def t689 : Code := (.b (.b
  (.row 99616392 100035000 31 17 36683937424302142609531392627543000127714039707592169008630178547934510190855450243285515247952994196362531181880404933121736185082262900297502066880168468344)
  (.row 100043944 100304127 31 16 996977961618100444271754520215718372265145199711711717601760081819477992043830067995150829217171167486941698277276225457349969286687374536016607768)) (.b
  (.row 100305491 100629529 31 16 27952637975628686232344248381475149688833372236964977918831547603014009999704981799011919890429723873835988431172544410807887827572575716315704001318)
  (.row 100630712 100656875 4 14 20119054130636511)))
def t690 : Code := (.b
  (.row 100675224 100998775 31 16 25919924330574819922195147193763734086039210719051831093537347643789459672541939424137947161788968836485902737774409995399617247921807494540753378021) (.b
  (.row 101022075 101313472 31 15 33664334583688560845443905069240968317937992920670661243127743155991832324634934293237444685459107204007102566852397333797760784689945608718)
  (.row 101316952 101695581 22 16 3049032921629067722997546686507517040480917865870724057456280597874058463488381801669172962174854685020289)))
def t691 : Code := (.b (.b
  (.row 101723648 101980008 31 15 24367107398734251307298707017486852456316199374532117480308446979136960513763394512813354841008842149663732650963322482883030234190925008064)
  (.row 101992275 102334475 31 16 28720660662538518217851327170236135885295217169460613726186280216901817360521010344035989595467157639882433118310858067590890857971534963207631813045)) (.b
  (.row 102343813 102542947 31 15 3265366042893533391999248279186082624264626971133719853757890980552336189666098774486360993154708491283068493807635044457462324895571522235)
  (.row 102543133 102757928 20 15 1530288996169407330647456409719205182505225527041658121840671538608310466563794751612202578)))
def t692 : Code := (.b
  (.row 102760448 103214232 31 16 28742230336946865689539403108543854287708685660732826397001712780429804738452870368744433227555794093942173907992979842279955366795553029749402315264) (.b
  (.row 103214248 103565504 31 16 2197904233255727051966973728705789886616930079003321794479962486188818143382209545385218776904559865128591476852578412416730965114222703848520360096)
  (.row 103574016 103792104 21 16 18965577190223238910889421016774022951386626720058223921003926098659955678667642963320173982645954048)))
def t693 : Code := (.b
  (.row 103812800 104125000 31 16 20803390667369222514784289534525496948399950979333457796683256879116424364112110119059046931266234657368766822648835681251520881180343195063963824840) (.b
  (.row 104135143 104481377 31 16 97601877322725881512408253786629635969841789302640106345987410281490342290268526467706988900664966541899381881708374328334161924146943216376585060834)
  (.row 104483925 104856136 31 16 37726371770810533484790753320603314360879195276758995015409222957529171425044817577923589970106227361003508682237018610389574529635311092376132912131)))
def t694 : Code := (.b
  (.row 104873483 105254072 31 16 40708013089626260669422454998173182051851064626934050218801041896018192895886777910365631721876553173311637607570576748192454180179175009454458473269) (.b
  (.row 105288183 105628600 31 16 87409076025837903780794551210584348340163539694691570640155348529312757273962818214839514459132025082575049067318801656808257844328282984485088339617)
  (.row 105644032 105905800 31 15 264880634891666807019541585749454967681485175425649620528163474167986440618891623624248889695191962719254925242141427934308315126078309783)))
def t695 : Code := (.b
  (.row 105910272 106278400 31 16 26301724907734775827108039856084535316846308182667971716187540511896361683442028609377546196616077690281896699838086386366312659204924796662506849608) (.b
  (.row 106285608 106618424 31 16 31258520116557390485724203058474000298737662178076415781503687695682783793758399328880891675187426676743373363378201905646993313598010669758958733856)
  (.row 106636257 106908984 15 16 989457911100576587721481231585614711334211042479163354628499108689646047)))
def t696 : Code := (.b (.b
  (.row 106959424 107221312 31 15 24083702207479448061058280780250487471726578299372895968259812356148196341440505608590414934004839455036703479530683395558195569872689794408)
  (.row 107221653 107490733 31 15 44745275924210131241793754647194280017456555414028586697753811537895524547530912327337511791104974597483822731218858632487359003771152800926)) (.b
  (.row 107491527 107868672 31 16 3293621209394325822822260404836467169809253654942204295178628546241718266094546778269693619793491587310272005485392571712264951321720551223905815340)
  (.row 107870049 108002664 11 15 14477527056157180296244686609575388969526394456543)))
def t697 : Code := (.b
  (.row 108011200 108400149 31 16 177156593162023066763132180567953902990420554882986146020644418825496142519777151683353927116896170784252609173399064178274556974315022359731170715264) (.b
  (.row 108417400 108804375 31 15 9014241392209091813830378965462684558273748707173836815612589204827005424197026216623537851317108678359471185355991948491386274368468788680)
  (.row 108810625 109046168 25 15 24052119978980478361820006835417990697055409969234357490478286157795922741438259566794900355879504396248980240748)))
def t698 : Code := (.b (.b
  (.row 109061953 109444608 31 16 9780647805642523086703436133071882725034548391299546248545380729502372787373933554967503401687863434746495211970538496351719809255609436199798283550)
  (.row 109472129 109682991 31 15 3245501977756123501025626130299300176278492124484776612077429629170696087749549853535587233696445958738741133268192143454444495918994788208)) (.b
  (.row 109697672 110095128 31 16 51746541120245225850649462042909142958179304279405526454175071406132265216929918578082583721932686542097554899914643080039547632324074112763130028856)
  (.row 110098125 110098125 0 1 0)))
def t699 : Code := (.b
  (.row 110119464 110515000 31 16 84652636212286400704440499127687990297938493387939605799944698292389443039589029080415208032318788168010346759810704888580209276653661274730304010031) (.b
  (.row 110538675 110935825 31 16 13839310762463972540887214328522739037855164482629490082809387144780331918258922241419863158601555989126418965860593797962720789596159640736197463610)
  (.row 110986200 111133539 20 15 704898409454152284648613301312614259439704665118029611293625676558169298648833258538175016)))
def t700 : Code := (.b
  (.row 111161875 111417768 31 15 19095844124039269230416487428509216577516616823069039878595650759732002507491817068945405577768716253877176280769274408736887696897352569312) (.b
  (.row 111436600 111846825 31 16 63217074530491678352517652439310122281669204691249418493680896636908546710433911450739286353125048108927460429073870910802140904029510433127281536200)
  (.row 111857031 112189400 31 15 19459221977982658973851863898644609850302963796222047799812294315465058866257247577699931833867722857402392817929026623323544902020059080825)))
def t701 : Code := (.b
  (.row 112207293 112653632 31 16 8238599715906017677347212443631228560943102606028062479992829759131605327105804794087942062694271246574527440306512984770654735354147009514117403244) (.b
  (.row 112679424 112974912 31 16 111484133118973970116627258312143803948283885796441808691360871039597545389926651604095291770350839747465849233247428323830137569517427868082638810328)
  (.row 112975625 113232704 26 15 683310139064323849513032278912162399900813463762409272532846656090102843326628562196097722379353735398943846567613420)))
def t702 : Code := (.b
  (.row 113259627 113659767 31 16 141995906433259818643335825937074182625030773384490477848581596850223692930320601408259391313856302000606172931455615349075185763099838435789995709845) (.b
  (.row 113666553 113981571 31 16 12222091768478946349423193052621048495500422829567566812708776647235039634751144773121363870064573839659248527978166926616751184102356209171036310228)
  (.row 113993152 114259768 17 16 352018794695963961175716595739862905478351218509830727855648055743367182787109711)))
def t703 : Code := (.b (.b
  (.row 114317775 114647643 31 16 21908662686756795947844200999594185617793745500999026119428882773269810429488033834131448788149870211335195352148959127581736893357274689623631412308)
  (.row 114656488 114982912 31 16 58414453041031093800492992819219119890710650238915056641969140593786859458246852153529762109364143804978890453562651696883104467765464148049289364559)) (.b
  (.row 115004853 115306659 31 16 3231450901466898914682915823963790877354206941278229914236834617616191453552545617880002472988197148804005886859718032236350644701492319111547978051)
  (.row 115306763 115336881 9 14 53881671114383975618195227736972444077)))
def t704 : Code := (.b
  (.row 115359552 115740856 31 16 161806843409330584192532394554232077029760395636020392262167567069300593525292120580811014222174210724449023858147537499040396606343940080788812020149) (.b
  (.row 115761789 116280000 31 17 27067334407944669152364600140760069936194413009164910940378282846454154373388060225301554258850730477899699966542298735402000359745219540822238569679012638235)
  (.row 116287448 116386875 10 16 264823883662723132907070551498453946692157243577)))
def t705 : Code := (.b
  (.row 116395328 116761975 31 16 48797312798316870007454799193900650487211002337737153821314806227823654692013232810682881908481402457227443949802182812049906537936736083889988175777) (.b
  (.row 116766117 117119800 31 16 31417992456624704225731648860617343920698571331386509638375612400666408604022650017389182720669994675656524075199748320233900687235600616137348569843)
  (.row 117126464 117437632 31 15 16739922036440762809632502352421913765232466693328126786778725977686474574133255895300980113923673992080409163615095999407883080762307679399)))
def t706 : Code := (.b
  (.row 117440512 117890325 31 16 33805661236990923631208830777015258619902365430772168631131386708865007621382701371038543570524943076289324640547021102251154389724055936763227014933) (.b
  (.row 117899712 118296659 31 16 96880705057919596086120661002461173263711735526904937361763984437427459781294105535134372719652431707656751331790232936498432491689068716262244758592)
  (.row 118300061 118482775 14 16 9232948036084196231724170440541432738650912549749858086477060512364)))
def t707 : Code := (.b
  (.row 118512576 118832175 31 16 98244550008546407877190944659156370226600843698408681940539511204508989503590877757614081118189682346158313806005334048892193957593187892025661943424) (.b
  (.row 118849536 119144025 31 15 11774850498300346566872085735713008754150403177385402728958054147730248007474726259389371751611500891572464252016856828029021173188138542728)
  (.row 119149056 119530489 25 16 603363007648749442150208874814968460591461243920365496783460707808244787371396583514476775563971053355307092786827232753)))
def t708 : Code := (.b
  (.row 119554897 119864569 31 16 12190522224535453182612172178843590636621190626639544517362923540732403470003596855321696904076573320993848956339261384078091157904306291892925833327) (.b
  (.row 119871675 120383263 31 16 104463861848890896024807586312747429948345501741672005303252414139213179480074296804545818638340738075667146302807373990075562469328070424334065213573)
  (.row 120388541 120577600 20 15 622475369583936024377342436076925120369698606549000116265868895713602233929341126610818115)))
def t709 : Code := (.b (.b
  (.row 120588264 120874523 31 15 12708658478312990300404259522517909583391204432423582390493942203405622716327214002163842079876132542764573318685644590237447952916808994928)
  (.row 120875944 121247927 31 16 6964791324482422012559469630402533498123023808576621644426919958641720735850700139297600460932059767176145186480019069175222331819063988373702771773)) (.b
  (.row 121262427 121608344 31 16 21601150303940588413928914340343574022538971464315449046070139361219165881618822602568753748686070011579685614027776352040186737560469774043323062117)
  (.row 121611875 121618112 3 12 4355910972)))
def t710 : Code := (.b
  (.row 121647253 122181696 31 16 83192205695999760973382243128718104634555836744968482559905541827923909680020823137550347702781113385990020273941087741716567559191143519541725788163) (.b
  (.row 122191223 122556987 31 16 8148121073063416201355711862025652069441305694417233327101631747138987785476738162248015420520210122762356027878498489167432298355124276466014538569)
  (.row 122557248 122676939 15 15 23924737741510420703630552269863659647702350703742633305634148456888)))
def t711 : Code := (.b
  (.row 122706221 123137443 31 16 38270268481270217815303495518158210292899664129040531308710597352447098839880591683516990319476295199324148260618649302360139706227053687764324254682) (.b
  (.row 123143104 123420024 31 16 30590030441493959287014606348651389476553002846471410927261425794401881898804783903726528586533402448414899532289511970554833583183077261243328697145)
  (.row 123421207 123722984 21 16 136205630816880969052213374870578853521720100900773501537308443041669506010281634913231666089755158697)))
def t712 : Code := (.b
  (.row 123741376 124185425 31 16 2176351924726464171985588075809713851776999090653801840852393358328083646623435389301106905340874804845050952463908991839816644629900139833423501704) (.b
  (.row 124195400 124602247 31 16 2645995762277049676845030324712529607730889924508831106330944325836775754087613942019784242205806502297050056382603240439633637557776560433040208257)
  (.row 124609375 124769513 10 16 743872791752096114479455257905157954574229179433)))
def t713 : Code := (.b
  (.row 124783659 125125000 31 16 15608886036394866103995607168944596118662165323499943778176020595806788276413616402487109398216059770731923313982342839292792180072164175834308228941) (.b
  (.row 125125083 125406875 31 15 46597221795709144589523582310690962841723297163968292936524128088909966296438688426649811767948519902738706688189908116725674261073869431997)
  (.row 125408151 125765541 27 16 229671638861740484441064600961142203470354367648734445423740097485005203682591583535486987640477502056414910998318092324162068060)))
def t714 : Code := (.b
  (.row 125850816 126242816 31 16 16980002624013599280379535061151821650114019351983123815133820821701900807088118315406217612083247006116875527420413511856279151292762651227311718175) (.b
  (.row 126256025 126735175 31 16 31274089393419252369928828877047769022898940976291415044030058207861088974721268789876309076905254281901223149199463127845707558252642515394637343330)
  (.row 126735336 126868399 9 15 5762252695768356529250890188339350346864)))
def t715 : Code := (.b
  (.row 126883341 127189683 31 16 92663161433790834112003948914794143790415653180867383082765829770177842515461187900446154550843026600642658223924991858335404883806576122038209686672) (.b
  (.row 127196992 127540413 31 16 40623556659461957006963995133926637494409714235430988985166988896772885711155602298252133349885847166567121955865007912585743636688983246844924269531)
  (.row 127552392 127906632 29 16 2983333533245938081650576301404338609104751201673354407614476829083743377577110015555486826601820353279882606172276749326458168414399107825)))
def t716 : Code := (.b
  (.row 127929375 128341675 31 16 144487543006525620860940637149768447677425294939337332144380781273951176400126170224791003381716886173417214815138311876038120142212478572598018772460) (.b
  (.row 128364544 128876544 31 16 11863221015079426816880789658521480995358200791144110011290134002390286883264784694915983515998529750631346124288864905941827224834081955603204289655)
  (.row 128882593 128970752 11 15 7868538054782309281415336728198107206686449640038)))
def t717 : Code := (.b
  (.row 128988549 129293281 31 16 22451667455133086593357181817858019448383760851880582235035153397932668547521109100764686883269139488695526793978449201094675001265599535412743712572) (.b
  (.row 129334725 129724416 31 16 11940772270249751806424444144634361796822179509739113359732701411082231305997051976895068919314598716179508083604439480697925702292606822303201432656)
  (.row 129726072 130021848 24 16 9788313729405446112178228690659085990575494189135185261304914754841980747003137239969641306096842113561771581967816)))
def t718 : Code := (.b
  (.row 130055000 130564675 31 16 59316293305421666929313131984788119347265154861742771554715111016793270376388068948684035542066308928977498996193128282707029328220125220924920169640) (.b
  (.row 130572104 130972149 31 17 19247247950490140564151459931415743434553796625247580083765133485755187868408076951044505046386357666899905875087262094459526547378768032690211050444254351749)
  (.row 130977792 131068168 10 16 106621818087373105909751119361084752458624468616)))
def t719 : Code := (.b
  (.row 131073536 131441688 31 16 17656843269534226095647221174463756418729250749255830281276992798534085977172321661968315725198309906330466961875482582253719228522205641889323614872) (.b
  (.row 131469325 131785216 31 16 17381981290715201737233364355624036463497688443925090059972370059443787490420098363499490984781346305513329882574780168349771554043157643454899905611)
  (.row 131788800 132117336 27 16 4048005051287098482320266558919969133439692808277928970649391573682269385082258939358038076774256488788407721858827047453717367161)))
def t720 : Code := (.b
  (.row 132120576 132614433 31 16 18150712832424653545826403199498850097489481719606310792708722252172417551222523122049480174962020567329205224437513873155685429561328274876233421352) (.b
  (.row 132626648 133021811 31 16 27596875052925561797811186553195853712920098551383392390294550921885768816713102259801011198887988147374459473890820379742472093010054073383524444448)
  (.row 133023232 133166592 10 16 244062810294192025745376620946621872418194524055)))
def t721 : Code := (.b
  (.row 133194600 133599375 31 16 36605761170201865302846468846471335329647925519494375682087216437169974226339859247291144968586227225316428564867506542366090660454678108267675656525) (.b
  (.row 133620179 133966283 31 16 52780140498637285288402809511257039805195421788788900449315976937164022692689226524013824036183935211830381870160503762286658414074604023134064030829)
  (.row 133970837 134203797 27 15 68826350029137787746674353261337163885481053119846732972437117593876480746060151507623118955212675215065919056704888343868)))
def t722 : Code := (.b (.b
  (.row 134217728 134719424 31 16 43490293411981775271219485263215092438309911192142660995742831309136986602192596255676035574074759310076541846669009309040475038606830991105204488216) (.b
  (.row 134731800 135131976 31 17 25769888958295399166234736613045507765486648024702349751336173208646891418287363260661210832614660485152232806807764632954329262740454739188619426015877409256)
  (.row 135133768 135638104 31 16 28445657893137250729164895511929229310138235471189579577070816666674867933383092300953911748994606472645367438894750264762806553489967378080186964681))) (.b
  (.row 135646111 135924503 31 15 4541974484090845470981572216646920154038179849581025976109457109200263104990790575472287936172847795024083110685844711090761357498210225769) (.b
  (.row 135939375 136281600 31 16 29544252431574150391268485803307004575926104330443752438791583428244761743375228555719318908000845017066814468646333568068836367132806271083128068730)
  (.row 136294400 136307223 1 14 12823))))
def t723 : Code := (.b (.b
  (.row 136334016 136784648 31 16 79742246371597271915690815497024368130503589019959627200718697179124152529541528676610634214486396870295976851698882056869174615922337347614037328947)
  (.row 136789037 137276928 31 16 34565426072242791867434641097947834171300008691374271012274708514987567335466985908577518921110920121334351270721637206249945960339779883357877129086)) (.b
  (.row 137292727 137780461 31 16 14248502985033936379637078131791311838752260023765011409596714555560610158096956670818880841285107041625335810338258244130487376386957818985283891849) (.b
  (.row 137783592 138105000 31 16 60328039728718918782166197703929119897182206030958481263679674942880471404674624339025757343332811692530614701003392277111313319078633643028439834368)
  (.row 138142312 138384675 18 16 132393139608626016894336979419470729782368886560236762961724916088145840731942133696088))))
def t724 : Code := (.b (.b
  (.row 138423775 138777800 31 16 78178046794807177563448459558478557870291272109957312582690636770222284519193638003687758184137008557324444288697227889732904084150300465526643561010)
  (.row 138783125 139188357 31 16 29939033751356248363105533638021390049694418249410834959536834340413577331059922378973551548832261949391865702384568756288730984965875554501941731972)) (.b
  (.row 139209048 139804056 31 16 8059533744662347018403564672446671230146027042909540075069231012893897642050411215979135185192415886379862350461731298367790240262600252238529502393) (.b
  (.row 139809163 140124897 31 15 32263201224205568188984481625617162598450841304134152429982402768957978320785848631897268905949068758002627403572656463917274143950165488302)
  (.row 140160625 140506632 24 16 9583143585241640796139291986013517478869637263893895537048771029928307930052701589575436147460540600188873275285287))))
def t725 : Code := (.b (.b
  (.row 140511800 140865984 31 16 1398600896071065214251626724933330948772599829206643840192288680860462641649194902147416904401224190122409561310278805678296391842418962582121942769)
  (.row 140875000 141125733 31 15 3297348507875882629223270633850976346832635430788339016562816012954044196888730484010467173979337171953777591178803985195804180066995967131)) (.b
  (.row 141134400 141789248 31 17 42231244284833137919666985633417783929592447131516978409205986674280758074897629601217339431140858504323629929099978820226036883289945058076169954378872926232) (.b
  (.row 141791067 142207416 31 17 27120696606465062018606161890422889487979266446769522969943439556673269819815538912032611385349938026751169361863898702688221653686830158761171847396652747730)
  (.row 142211979 142585443 26 16 21149479362559707903988890273774894831082780720686023841769284985433029879135845947801249329147292220209113608753897043656984))))
def t726 : Code := (.b (.b
  (.row 142609896 143000000 31 16 28570372443244456729582064710430770103851396793179552335633480939625106078255560870334273468213254615418871531539101774517948854922314248031419639149)
  (.row 143029568 143351208 31 15 34254146510194773368591501181101653475573719332989050740632755307244202463555495249340533070312395616526120595229297132267388993477145538304)) (.b
  (.row 143360000 143890344 31 16 127583692841672304265599929654564324695011227780821999774136288195964900148635986877358797108726862233303197561671079892587299393830701221978205852224) (.b
  (.row 143894961 144277504 31 16 15362186316432580810000696784536081264280207857781434459917282894055854831418108910848911330168312542903623984218667260420117939677010017344312778848)
  (.row 144292600 144674816 21 17 71365066029622382317832479931024420870752242374251532657054622087008718807848908419221113570976743509602416))))
def t727 : Code := (.b (.b
  (.row 144706419 145139200 31 16 10615912932861181137924624515848801761863651140966777383721034165966553041271555233690154251431599369907001326217865809153455312217367053552486401546)
  (.row 145145000 145525625 31 16 1177606502554130260440310566234572287603496571217446941649070903792045424458177640798656848613036061228630255643505471477942550750620071725807313405)) (.b
  (.row 145526069 145933528 31 17 27831371113186442159551397173414579475787711427323304852813917690457221503426198450551174159096619712236885538923107582943460026388368970671974888054746919130) (.b
  (.row 145939968 146320200 31 16 21802355755428049479957172404758428185290898042762651510626851015034197170827344950434671654784598039627866738252736364317731891569684450052006807367)
  (.row 146321791 146791359 29 16 38216130646119459081727437736838206317088870497846315174483031614055335570840657443641599155218352437917684757974487488315680997201557527118))))
def t728 : Code := (.b (.b
  (.row 146810048 147283136 31 16 17023293973693179756955800422591828777114843451997525424490746264190499691621274364605252921541252546851618256951348583234944778555458024692981388608)
  (.row 147294392 147660552 31 16 60491662634007268526144316761527830183875331793976098487109882768135489294116068284182660246631110082314359350195800592977170689870063601541164369555)) (.b
  (.row 147665128 148073536 31 16 15259427159253034167764541099625709236596144196446640942363385216860200721713242608470311194271084170320420594795395580946698909250079946477341773968) (.b
  (.row 148078125 148398075 31 15 14392784215203668540917920544613140751834461173405667359027512691181080365817633321107798588179060424569474931830154588326612002250760943514)
  (.row 148440600 148878639 23 16 21071182457766315652717168343322774625426959159366589320841225391025939069338150937477229656175298974235507499))))
def t729 : Code := (.b (.b
  (.row 148913336 149465043 31 16 49408591494336509145291522526325223181273686191626008612595320322104711056855180725162256723399516636020942902471530671768130721350650231815601984507)
  (.row 149478187 149811200 31 16 34639298795558198308755510717409063242284633390879945589011158631692324427795996390844426776905579702606525935263607435716797474205904319525122408733)) (.b
  (.row 149812416 150280000 31 16 23173146310189017532379980834487059100361983063492703691357519829660548041612329680371758872837157458917311640526687264296942368422640346348548601979) (.b
  (.row 150329725 150693048 31 16 1165224424468459027673384892283011552349116027193702174544284513530568712647306395362251443446733359480425132650858367050175802858229734839186104203)
  (.row 150705625 150963904 26 16 39604485194956907532285576777945593034436798913484334990839355562707794264799278052145933757843979074548251873395412020699519))))
def t730 : Code := (.b (.b
  (.row 150994944 151455023 31 17 45640393624583921251064635662494094337519485892445102940499540989617583288760581340872409313689980893895083137618443724815706147270317177561916546706207017243)
  (.row 151488064 151885888 31 16 51550055446546099571065924208689820612078340825440321382534609756996824434088697932219821885256367060537439631276560345449506761908880908737570678904)) (.b
  (.row 151905625 152497800 31 17 43924730465190115941863155594107363082988526150614411970717668708943043606053191783287550352696982978412368622921933270440211688145149393099436464109307697319) (.b
  (.row 152504417 152856275 31 16 21540447819945650177098623063706025994026457095816888017999132245519149910784901889948932324017743860718776017599801786990477356006168669138481259248)
  (.row 152875008 153065000 20 16 203642454355211497000011225521208446820576790772122736305897936023658388618109841995102326885117))))
def t731 : Code := (.b (.b
  (.row 153104567 153451584 31 16 82141541521662496383032619794937298001417140514439057113712457112236546172064947483896988010707764318028170447864639075521029809843253981882473255777)
  (.row 153479977 153979200 31 17 9972254523792496981786741288338597063899311753658353814175451887100619252619434078090965724732970408231053756937542982461262622060231282609801338255058686570)) (.b
  (.row 153989927 154528704 31 17 18449337431763789999380974116135309469613509689468341303290741037368785474531507089517461762696539056528010962921483450600612857880565629586234787156464382033) (.b
  (.row 154529375 154975275 31 16 86622474175956610844047898222685464945040224451618082252299600425858855800640686734466872931685622806672593983877728929255885725834761678796625705440)
  (.row 154977984 155167936 17 15 18521990055773164055886351417644013669765434843363270439036687251140886785933))))
def t732 : Code := (.b (.b
  (.row 155198593 155585000 31 16 72190454423216481469675974048246445880911659114681038163990097514181453391651076142030686995297974700212563283275264483104345128028226801312746636807)
  (.row 155599623 156075049 31 16 1127412731307443548790386715233631013857011864215575303876983797405326617883557549304040712467934882535665342504252119996857502783458544173891981356)) (.b
  (.row 156076184 156475072 31 16 3796402930970413787562777097598314773037868399831094048385504169807648075807458349400367530263571921336513317708026533601643118480212846924552082053) (.b
  (.row 156481325 157056489 31 17 32225775686875731286898991468851078433340855667465088567942457704405846095805882823155564057394153579283971022967090013205928428377579512227970649766097607016)
  (.row 157063816 157279563 8 16 194126800471643142719048145420898887992))))
def t733 : Code := (.b (.b
  (.row 157292032 157628025 31 16 11238306406337436476108821986783120885072355100104262944433064519751009850323419567427797942125135594895992661983985923171704043203282829379359160488)
  (.row 157647256 158086656 31 16 33967846534270558413007477373541764483323966335950570406428967517996029590717890984619615783187968574913397597063057334576968629110870190684566000935)) (.b
  (.row 158101504 158475751 31 17 5091627950636376383426544696908531387546936503322978419324362478421380938097375168677171139925841466824726290751396030231556398378653643278237500680767436693) (.b
  (.row 158484375 158840000 31 16 155928878122503448489363121912483397310218955656419855081722331458266846254526748581128510838436685245895894202204389430408300631492357611189456610790)
  (.row 158847808 159368472 25 17 5467762092687250434835518379133086021242772047684193774850935181694969260202839977261595927457905436520818166300563203553662464))))
def t734 : Code := (.b (.b
  (.row 159398239 159983343 31 17 38343346984990167659465857397098612455019414052710951639020199558435363286395841107413593495504652542295773286195969408240928809556984170141736971945462509596)
  (.row 159997727 160381507 31 16 8400804329722924154119679263651029158029662319817842632175282129703122492518835744825355167260377739757058579830813421350286159661407739010430537780)) (.b
  (.row 160385225 160870625 31 16 18484221087249938699729184060192942161917538038731803083414486039021721693008322521186409387408987388420325693398438116914909202290350054548538836700) (.b
  (.row 160875000 161212051 31 16 32426233270945648442656287793755648120339488029360554519316965502807075179066047215871025297924700084067787608955820584258060819139374594713888195056)
  (.row 161222600 161476744 17 16 639847046086871666140615074336323280281723620000329465349430980202060951436423224))))
def t735 : Code := (.b (.b
  (.row 161480704 162084307 31 17 985648089037252348737604226701262912242162001105937517245076708426073202591202031587458331735419686615269853558643467020751576747218537755064377402981761536)
  (.row 162112104 162545152 31 16 18921255358512224609781185759407147734453865826707089497341336014544871121570049654384654371093314503097367853468792347507563009404995965571088320043)) (.b
  (.row 162556875 163087925 31 16 20344465459785533657061018539461719992214159369016546083650879548038721226225113897800476388603121929741872428906117756596881066232141714704839227590) (.b
  (.row 163109376 163545088 31 16 63001265563421812169766779974686549716085383868486379348599681821664892895773320718902733144715662461587821409978863426906194002902411578649882139617)
  (.row 163545525 163567656 4 14 9184025266090692))))
def t736 : Code := (.b (.b
  (.row 163578125 164026863 31 16 77095732811015957598065960957943327778275410541927599835274243564529126532370791081339176245322568054366903588446841201990626255547886672902810636448)
  (.row 164041313 164528936 31 16 28570252705641052842605371497473356911957520464455529799991443490347754876434860505853303805734829992898239583120408917174756869097105444182360939458)) (.b
  (.row 164538297 164926168 31 16 19255242829790362081482918892435406521902800115583713475341478165832152145788824108932994887064530414711673599455000570855761308356229431060430291476) (.b
  (.row 164951217 165602151 31 17 51693939347772073110476930385235470125856288915749140312088111914754384902912131010930743087617306721312347884336680022060723924782234672451384885859491259352)
  (.row 165644375 165663225 2 14 154428625))))
def t737 : Code := (.b (.b
  (.row 165677967 166059400 31 16 59588643082766008503263242002582518938625562016908970471424027213351536952214389627988177799607191325477740420536238290474100545556525416167897643568)
  (.row 166075525 166476024 31 17 124478250856207802715448304586101935012966932588226798176146758759417182378499795104683624094410958586854400052796216006835830608840640616972370264192147787530)) (.b
  (.row 166487409 166913208 31 17 2082676822476657886419969753578270277356943190021384842748875773078737351820222702885115804878201138468767195288799766999618089347812930886030046489759991592) (.b
  (.row 166924800 167340096 31 16 25000132427617472936094309326869443131612977900657782498360790098509610292771059265192782108347751446436386681147760841759093228763729258463610537536)
  (.row 167379416 167736725 19 17 1769385771357145670042634585208794626174129189264115963886178429567828653006233297027732256864304))))
def t738 : Code := (.b (.b
  (.row 167782912 168323584 31 16 19455193116696355355636411346857814634199818141340769068055528158722907560712940489554035560625464160559323296124538431639157067951261653833856440587)
  (.row 168328125 168716925 31 16 65948540108926265184689098272366823255471453603969539408967904054459099168114909725553386949239477134647635580003677948088305336252402935142443065475)) (.b
  (.row 168747491 169203125 31 16 33805509834474835919712359568898097197015346603338355161699011544603270119745687249172346397909636471416255796878736649227015821491858247099746694024) (.b
  (.row 169221312 169574400 31 16 15609065526909530282314080154033553426438204189693911578724624324456362174098412624124652522806644758118932881350189848021125829495178044419697820063)
  (.row 169586703 169834392 18 16 243343697687187268860871739095766537996959681087229156161622126526376846020790094867289))))
def t739 : Code := (.b (.b
  (.row 169869312 170519976 31 17 52643041920847329496319154409693611134751082316921089432962126388229594449244256785881854994687619840011654463891254612440033009465984326561977774933338888024)
  (.row 170533512 171011225 31 16 35042148785593039437284181320117324795485156691391712843885552035360043209390086768753159717608958103663646921407635363606715358273166471560654105793)) (.b
  (.row 171016677 171560025 31 16 46021306993625384131989209989862442229495854677919279807040141378791527704381996610874013472614234212860585438628789265994286483958613673069312883728)
  (.row 171596997 171955000 25 16 1182968567991713570777783039169525121594706420789262057414103324150227956804572874635282779961308373026130136340228018058)))
def t740 : Code := (.b (.b
  (.row 171984384 172262376 31 16 24274813189481139754652883460019784519595365365541173431658272317449043370939738258303863224486047973508806248412205451962548775526422465039045282072)
  (.row 172265625 172767168 31 16 92479594537441078936624570445310871006150380814217651585249914905646053860453468706074774167005289043687238496654375357616361312642091011827784161688)) (.b
  (.row 172768824 173337304 31 17 124394450011208544423011912801172533971655525159400024933774494756091470322703822802035248155840352568549274059784340687097865410466375489356453116196971104800) (.b
  (.row 173344600 173830144 31 17 37511804909431143736314777559060994705917945962919591178411214235323710358907524424495072446985119219883084238798426524481322048331666349564724888559760842160)
  (.row 173838600 174061888 12 17 3038215677492009089784237729952250695582818789869503401826352))))
def t741 : Code := (.b (.b
  (.row 174108025 174534325 31 16 12630960419946352386602911693474448548716043739694148781311888564223558620020208623114020260384187415132559934495836491521526509765071040900331299790)
  (.row 174542400 174915000 31 16 44875362205448134676362283799742494211663830315590524864193963675789345465182297478773241650188084159283161138660056940466616246658717898433407556415)) (.b
  (.row 174924288 175354507 31 16 13523748528636678012047722297793997493274239722174745644951918353139960469871165982950426192963518398581733498917879474372550464102076714975001708729) (.b
  (.row 175379617 175952483 31 16 24082733460134431932554623224281934284889112587006137267234758487635810753390774856552428406063942847587829716216220861069185079863386866920908985146)
  (.row 175960064 176153337 16 16 55735238996153745390788909829081965309369656922961511061665205416773420257128))))
def t742 : Code := (.b (.b
  (.row 176168475 176810200 31 17 115720680676047726134530240555152578762603759577580974502801180687542020507080507634685803996702483311227732652481034772775536359577930899181198874203443045960)
  (.row 176863401 177243957 31 16 12637324398372284369363410793870789527206735945523597041206813487308835842993612769248429221614979104270450371452833050226238512638638979862171780351)) (.b
  (.row 177247168 177693208 31 16 82449628570047224823994212168051026904364074851028278346862505364417347021237294240494108569405233465968856399199068961546838174783338841342602656640) (.b
  (.row 177694803 178202024 31 16 2072085418159420319063202069652373395022786127106840435231390319552160028505394972814489518501192814731428183636634058618103585935846464305519663021)
  (.row 178206875 178247907 3 15 33535179201893))))
def t743 : Code := (.b (.b
  (.row 178258717 178618869 31 16 9356044795979238708037627818348596067834953191391019290338275850885026640096954899072262333613670549784422391969924599960768691549849558092580065692)
  (.row 178623225 179159075 31 17 90433644812561401630450138177755861579471108527397712058537434131072834866818531665495619706344078076545782980482852890155259545594732666731308657022053030983)) (.b
  (.row 179173800 179806088 31 16 75821528060001513087679767892840753878233406760095196135206192076151413977744316179755528366737727377954043225010622912256953805883213298214196590288) (.b
  (.row 179838648 180263512 31 16 10989361295899334666070016700428309444504626924317853947047247350456318865778247463803665722049775484801342850284415245404257134226898921244438199529)
  (.row 180289375 180352575 1 16 63200))))
def t744 : Code := (.b (.b
  (.row 180356800 180887616 31 16 91760060602801862270933691205747657870830332222380764747043988326509926683442153263980804230345239303814654303884907759513451132907852673113672214216)
  (.row 180895000 181198472 31 16 4545383265991462223696947193280863016517787826564799044364650548482830713197972236890105059330156133903953269941162461396636735173677335217578096297)) (.b
  (.row 181204672 181622273 31 16 145623601816957288687445655199721289379052108893031834351033554684944954184911708828594681430634739082135160380939665063908625820611733659754565014336) (.b
  (.row 181628447 182433125 31 17 121733369289232900486794131684574731709877552817585973026053995612564002972150721515291662475449615906899320767522143093905004176720151981473499314289960440153)
  (.row 182449400 182449400 0 1 0))))
def t745 : Code := (.b (.b
  (.row 182478527 182942208 31 16 43729843204159358817567052831707421776292632210614394368497112735857082095653871345460599617058181524612742003107429855779029168913519419046950543566)
  (.row 182945224 183498048 31 16 7527919690970819351388057844393796429687130291207035310893977470174193836927721915766791713560508169114528426334130502004899928007813944574759956984)) (.b
  (.row 183510376 183982799 31 16 9637804145031472718507837670138926168219821042802629175644802202723710620014416900475137585502586876016219245808638028195799474319466237851552655953) (.b
  (.row 183988224 184421875 31 16 36847993466250361260428155566941637416812756020593903105380093117289639319874927536986300620413236956505519677412566710626775015253556647314071556451)
  (.row 184451904 184538536 6 16 55421083212348478857419097832))))
def t746 : Code := (.b (.b
  (.row 184549376 185145912 31 17 170477189185058782108643690213702914729064692169033702392648973948604839513350317458205174759677335930829751567623721965615043954463920059663381378501402168097)
  (.row 185177600 185595800 31 16 152731618420460603555339291276924932749460958794718046275049705601814938604575775075492536856480435948919976096599050003702094737782803591945108586560)) (.b
  (.row 185602175 186279093 31 17 150989658457409696331244931418824694820371950129761429447653834617648785604447065861225762407302572583003705489742651751566698481141777235033885256262418316878)
  (.row 186283123 186642225 25 16 618375292170899152672484358719330853870743620665262010295759056054394974710286740039732921924243831142089341828795433862)))
def t747 : Code := (.b (.b
  (.row 186653947 187071112 31 16 28835947450486154561386561024523935546600444177213307434493697973707306038997384664007359989398778227389339618261315854865224606735739720586244400365)
  (.row 187071808 187474763 31 16 32428967038022854668111859204813733643890829810083237065254063837350863682886767009527787544630053870549035709997782560896254224239232084882113376960)) (.b
  (.row 187502632 188087137 31 16 7495596716167902591709693016476904727516573114658915704914084784887100015563463003701497529632988702464088355991054205802853661075088289374564021720)
  (.row 188116992 188740552 28 17 113734422378741636302115263863814797089605265519502868013744546210508768341075499851622880786786464984399515933200559913162126835323649926114065)))
def t748 : Code := (.b (.b
  (.row 188755776 189330687 31 17 4315337415680050208376952123078965231269405374932636282750500746676694677661374315669050542443972061241764927884771946111993330651913897431851741212032579065)
  (.row 189335475 189750625 31 16 22555169073252111197630541815447027658744320897711157044612610443120904880004385526766399454324612704077921592684159596847648222403260904958724483605)) (.b
  (.row 189782775 190215872 31 16 55401677107009194696945875537913335023012732250891769929450243361751945692334686439508442228729452012680111213909558494166195328619057640318725801377) (.b
  (.row 190303321 190757952 31 16 170597625604570144897536918982740762118372870396525712130417500624012847877333909265180998430782833691788677914523650561764420711257290604608513458146)
  (.row 190765575 190836152 4 15 586793342821111289))))
def t749 : Code := (.b (.b
  (.row 190840832 191324224 31 16 53145803570120720400931145602944683661310751290573855897512693224259326436790737568056351657671032270327069526942727439913889320327633646772087490387)
  (.row 191326075 192098816 31 17 24011641333333886125868436066931228737480105073659689981094371603150518232768963431375159015577236941444391926891344515435476624696757695474999169951801163117)) (.b
  (.row 192129847 192567109 31 16 4086581502255411778729791995209248499915543514537912919658949872207817479734626943019864064859723957341809367796743980997406235473110169005721470172)
  (.row 192578125 192925400 24 17 79096706081109743319287042386580025130628273180242214292762012812856928069970455664848436000570725513251504026019083195083)))
def t750 : Code := (.b (.b
  (.row 192942568 193529336 31 17 29282710699906836609164029156715705238103272383313151712543505852186858232225804128549145459597448620726061073064419250285076363436751084916348090733227422603)
  (.row 193540347 193810625 31 16 48237333533141231660371523733905973779545098940909228987732052800746955085145841464585277385038849054281601746203485992079939587987813993799255659053)) (.b
  (.row 193812597 194386275 31 16 66643176818702675981322094013022398936431411240104397456464107659661889693131216841321828981146684503000473121826792289525207704860257905151890657748) (.b
  (.row 194403573 195004467 31 17 148327671929217038475282377854348931989554632756555553497317670228320860628540715693379263975640303291667727338334092548595449990327815230264806877072434016888)
  (.row 195012675 195021225 1 14 8550))))
def t751 : Code := (.b (.b
  (.row 195047424 195558912 31 17 79491898809284963529255261342217895411713613030881616833564882687785717730402934049624281827709801344510112472410524359042719936027658444046068088691601968645)
  (.row 195559837 196115400 31 17 89809361116321252381111817411508302511991211777394104949696236717837058433499557156954547730721217271893935791014430870410930420925770742055845344836644374779)) (.b
  (.row 196144011 196625000 31 16 39285388549690154269601188022622361266453748137837762826098025655532398343475948725240102252085804348442043830412790042224470749663324079639516698349) (.b
  (.row 196661248 196941175 31 15 41469038891844934809214097688547604997028112714857813805951309575431557779079112147158187890610817167733395702613760538236032958604475896120)
  (.row 196945408 197128008 12 16 151724108865306787257375726419317074708780289335812953160))))
def t752 : Code := (.b (.b
  (.row 197140625 197777728 31 17 40759978139007394463332436107558662318959367666706285799540969333438321003467084717746012026156099793827334677991726511717412782435924159631047740616641757487)
  (.row 197778357 198341627 31 17 56618533437219749915377511870880961129996460853195627224572309879216588649834753264925376182442897814792387007958274075991974716124713980848581276499588617426)) (.b
  (.row 198346225 199020744 31 16 34164424301189498978269152743839035666770020996440574069048443711956803618320085271010566432498968267397933515379506248864899843159493980117670901199)
  (.row 199057131 199218249 11 16 7708677166466734260995868137553495481391476979875053)))
def t753 : Code := (.b (.b
  (.row 199253925 199629504 31 16 12041796315989414261195942406691542869336047268605950453991866276763070415306923248024344123564029780235979232977600800946343490907371989708013309339)
  (.row 199632433 200107544 31 16 32242314168900843338395167654058164004543013444792684379989452150311292716960807961597032253532051202989967900352369247701047168446141901081187720591)) (.b
  (.row 200121229 200655000 31 16 68529277747644005472633015092654062568501799433664867234209244387780741423601856521549888344151650330365670566942834704705496238490270640423643256386) (.b
  (.row 200658601 201143063 31 16 5992260699392786780930198130491682628889885335398231273642845605887981016129808095746724224031432523078375095583035107776501959030628463595486388887)
  (.row 201145856 201305475 8 16 89816836650820277410412380055649911104))))
def t754 : Code := (.b (.b
  (.row 201331053 202052079 31 17 176855802259630355835853609790896869484233697204019993722430606462520465100849087827368677429156139763362506032308067897923507735830112817245109334127511867643)
  (.row 202068800 202543627 31 16 43199493681324769991684591772559505110273901664860921195222956736622153757561447324820956301197341100885964134449255327377002423501942248927666642827)) (.b
  (.row 202559896 203039551 31 16 3515334969604095142253065028677378169304514219000473143100888713300499336665003965736225152381089500722550393012977279573020864484769583964601983080)
  (.row 203045381 203415121 17 17 67675155459640575627685883196235134882530757707305180324159209891317555668949926938963)))
def t755 : Code := (.b (.b
  (.row 203470696 203860800 31 16 17307306212008335677522521791740751579609742192858289186460022094368037366405845493006876646592800643300649457675151779762238879493645555744138004824)
  (.row 203878325 204366799 31 16 35488940784934977791385175405655702215075188528480383610213440195146486576590874097576122293676254650508156746623005321144123157977714126252087378179)) (.b
  (.row 204374016 205069725 31 17 63141607226415569182514901398594166932888857290178877811541591454737136938472825829911460482964351747596806154511228394613063074504002880586091209511715099528)
  (.row 205083359 205519375 21 16 57037898917312193296921693298578813427853038409280023966653361011114175762193614201427007025583767641)))
def t756 : Code := (.b (.b
  (.row 205532899 206014375 31 16 69624437573006680260333100064871921503575308924290924187455680642079997105721935933256746274604802685231025418591219733433619052638702588165532732101)
  (.row 206023675 206695112 31 16 130605196675057057381303283434030693352713805388211038851847175461328835721504182917382787596694226565591209887452053619668124706657433666273805423437)) (.b
  (.row 206714475 207083968 31 16 5194723725679417252611669814269685246725057486166494523054892580743502195809082809400095371434156427881738318989694418357997555102957985741237982588) (.b
  (.row 207114752 207515000 31 16 14419451322637103183538123458410483355930448497802675549764456452246830602402793979300112922273062673701671337106456930187944806545091420814731012193)
  (.row 207536175 207605853 4 15 235233082700496265))))
def t757 : Code := (.b (.b
  (.row 207618048 208324800 31 17 13491873767483902612317935590077693595951443287004207788391818613053422233034004886397504334385135672567377837065250066312806905052812111100040938402661145736)
  (.row 208324872 208783267 31 16 20914071685970108176882289814153002158457244693265156009339252289182978597871108048938060037908442242246602506842498201508912200416441365712685768765)) (.b
  (.row 208795275 209470131 31 17 16036046806914612744290519275698464804621247241579433003413507600001223783933905620769094593264400093140832045502322587689735629274266548014737408696582846404)
  (.row 209513304 209684475 7 16 663864427019991380648199608309601)))
def t758 : Code := (.b (.b
  (.row 209721231 210203136 31 17 328947591307726529472128125509105313320501716166776504733944846690913031596789987990635105217063872748875971888845984904728815257942356901705334283788667458353)
  (.row 210212352 210602392 31 16 148311533333742665446615673438693043956854463857999361006775975556558712097125278757788821132334642749563894205002076392560337594135409904076526945445)) (.b
  (.row 210608125 211264200 31 17 17270051263294351865588348153685552842743060903794043137132994322748882574825651491868088778471591949853296132709273171033092074116229562595686142564146498704)
  (.row 211266225 211811347 31 16 67237249612963876974877458665722974496894892904999875985627603876836790582737130547492935529934732773337669436539005166234275022830461025892130114382)))
def t759 : Code := (.b (.b
  (.row 211813049 212536584 31 17 128983365796996069944077054245982251671688475674569092129398700577232824652649592921649757237478296300358784442358839787440757701324734712830994892392702293506)
  (.row 212551119 213145592 31 17 170493998660332467923970641155793218043501265573930126201305540234008677387001345093658271529315831357746164680399673279630795721598359628111683765742388140760)) (.b
  (.row 213182567 213593193 31 16 1405224661512266519059663332297526949769585843742137159603461648500761660239488325349601874457397216429683231073239940750862393537754973673972375056)
  (.row 213595704 213897024 21 16 13668627203488997959107326136537861173699299589044925255263808487869027742983196436268712134954792295)))
def t760 : Code := (.b (.b
  (.row 213929375 214505291 31 17 28908783336510762587117702213567204513775298210466906852151994448939316426074132524300080454908570647705789646090165716521153948497481673980244494987003696484)
  (.row 214511616 215109279 31 16 194661131097365645929628509059954126805070178086351408724596700065793734615171918864865484296990396884328511766875800640888183985011822168472660092743)) (.b
  (.row 215109675 215817536 31 17 19978126139441660204098464538382582870325756562243824722923392627977953050517472324406953946219166796388907025485184197326003903622735408588203982902090812885)
  (.row 215818264 215999784 6 17 1178017948168515487796499392423)))
def t761 : Code := (.b (.b
  (.row 216020025 216512153 31 16 22390504690767614306409541610494583706149845689552750783145076391015249263773223601040729155056949209337861464916154021171883580986634066353419947968)
  (.row 216529544 216991775 31 16 17678605327515356132655024186951564821137941111894180168952673821409160191811616901914743511259233432163421750320268140091478743725220312592890993051)) (.b
  (.row 217000000 217642568 31 16 37361095585783480588221932433612610190664397415163290425959232949636967584732842368286962788574086506257597669969358110193555461868540978629199480768) (.b
  (.row 217667736 218016925 31 16 15777449746925030348933356850324411323318913063701825954613129489581201148545370503234868582660869146046265399586346709909414975460257445163422153664)
  (.row 218017800 218101653 3 16 95578697845323))))
def t762 : Code := (.b (.b
  (.row 218103808 218656256 31 17 65216786754557989553034977881935053065544043889924638805171430719405448275938131802170357730439985518176705918396176912932074122640091427417495174749160082727)
  (.row 218658447 219366875 31 17 46428014754118784555903374073825456749068247016280702264183697569683697333660450393069097951922730362719958382187324314652907666333704642943890810705761798806)) (.b
  (.row 219428352 220059917 31 17 176024499171117288460459534010384527348308839984080075486406121723979342177875286833726320450480795253935792260212280127691355392570396895708048157117128933656)
  (.row 220075200 220173800 9 15 6785218457850183523187587405361467098584)))
def t763 : Code := (.b (.b
  (.row 220255000 220859800 31 17 135231747157139313067781246345776722815044664698523075333154916181068617262584096520857962222641492623535136954044175633135368046983154839761651647737547981472)
  (.row 220862213 221317339 31 17 65597781544833427383439341616108724977951852326735642044619791757330305283031734559560234070356233474161933893624310839484546272449393075238775117521338794062)) (.b
  (.row 221325129 221743575 31 16 61810773706462015758497820606534826519490958972835690200508494553928916013272460072531678043033505182447849523122493060411514873412242366640439570456)
  (.row 221743775 222275053 26 17 214720045816342264551988124957592597921948313535709816002511283392008376434312561298714620106835069157677240642140038772648891646777)))
def t764 : Code := (.b (.b
  (.row 222312825 223044800 31 17 1592298667973103548379418986950704108851022123148473331518357569264969960465640929882856934159501868455279068039574778768370952945037127730061218370913849150)
  (.row 223057016 223642432 31 17 17561929062981485922092219729953219604096219955853731459046747348591035671196126699269612539700929466606269526997384486450895253570843283571304631618088087955)) (.b
  (.row 223649608 224236936 31 17 43173602086509500307236896708030463620763796235310914683685263802610967660134801060219723306134109038358499090103422739522255702967149696314984782466865183679)
  (.row 224242200 224386200 7 16 433576403812499314187845973344680)))
def t765 : Code := (.b (.b
  (.row 224396073 224804808 31 16 13211636332869196148731826965129995138575191304967532856877827918619990554434548095248210789442346367181841066766151715974964304838655190686621897810)
  (.row 224810432 225325009 31 17 24402941244307764396100624552345316131956816536387697923781515250616561050339128613196567336299494859090155626493444471713097718619805528546163927312741312165)) (.b
  (.row 225329832 225973384 31 17 127572426348115094236780195614718518699156390481050532646620096058379026909570633096289933867246426939163216830651705607104022409586644380799847004945849007448) (.b
  (.row 225973800 226442304 31 16 7192717067376751946753356384947920723513833253593782120555783110539121854536676736989858389733736329172181881453913401189258568873472358684023685319)
  (.row 226454504 226474325 2 15 607847671))))
def t766 : Code := (.b (.b
  (.row 226502325 227296069 31 18 26249132318026769244537398951428674363326757709779281305741654184881150328588305631512647432994671756344156056216367863594013879116511212552165842219699670113424519480)
  (.row 227327400 227892973 31 16 11728619040074785237574958723920296432066482362770252987626076511376577962137221518651366977595084550443569358700869828582215709177759685631520845968)) (.b
  (.row 227908800 228451763 31 16 71877698442140549765134344916632470002818398511426932292886856785991479101823685941757734639039627682885232316830653443352255224272366543777766595288)
  (.row 228462696 228556800 3 16 68174011707864)))
def t767 : Code := (.b (.b
  (.row 228589893 229051251 31 16 56325830514030360251486468190508728087667264851033562429288709067638289289428560821315252574391854985357568792160607732466074793445316544398038080428)
  (.row 229082392 229594176 31 17 131959903020917955842193520231793583244404539400103382492186700836013188750419963151836012448948919389339754370966160328537875783742965017286307419960683169472)) (.b
  (.row 229595625 230198904 31 16 37296505586690842172501096918867360792655504243388577027097823693056872051148788071506114580528906755900235163893720782837611020574949695782092023319)
  (.row 230207488 230682249 14 17 113397381979762012054664367245953704529444969241907840797935977903707869)))
def t768 : Code := (.b (.b
  (.row 230701504 231367104 31 17 63174441172028842633619158240033554861087950098010684748150966876036085014016519088620066138820754896589080603062340541692103903075173546163457142615817620447)
  (.row 231382648 231800625 31 16 128645009382610886070605523886973163658768559165111163102342525462982668473760604352941805921424694796542942730828354747661898502785597317730746578267)) (.b
  (.row 231834200 232438943 31 17 32071638379115727503556924629391979690139704766400868574430617755853520688681267068841493537152047229824355412997347548684288421196009451308708961318613979283)
  (.row 232442600 232783551 16 17 622446029606474655773275162127969475662228292697393397000014858197386255989093289)))
def t769 : Code := (.b (.b
  (.row 232793757 233157925 31 16 29086374253531193705962313785944601517433768950787729160762246559939554526618822923824619570732077815296095840585063173138124771592710096311102299258)
  (.row 233164800 233719787 31 17 15375696917554059105041413970316355350875979392837052567230348875847548315582650912131930180403341248917951443072329925087311365100581077156688732808177417647)) (.b
  (.row 233722944 234483579 31 17 27164487592625331955802261468800175899545367297658809313574158168941596487376565755860669009075447320555888740172629950408630566461876737646108334672447559104)
  (.row 234495625 234873639 18 16 188735344755268327961737458069874593431961430881005732496365859859755265508414062808159)))
def t770 : Code := (.b (.b
  (.row 234948483 235445000 31 17 91844261010326084554049866558928045209305828767193410632591969058569167374636575330511605792355636021219435600699158248175997188198000774594860396722953142205)
  (.row 235469025 236145600 31 17 9985668162844120311937082809284196542254884032161917213311742449498145260499115540955588354616230989571852244733003327809220922606871331080128668783750032095)) (.b
  (.row 236232425 236667392 31 17 17162007040285413714064495802713911967595684234198637523590639024683719405447360916187726754046036439076997847787909819094235265998868669451727449093869816148)
  (.row 236671875 236969425 20 16 98599778316776538460927311320513471524791234585695397427853054033305433013826987485813981307990)))
def v0 : Code := (.b t0 t1)
def v1 : Code := (.b t2 t3)
def v2 : Code := (.b v0 v1)
def v3 : Code := (.b t4 t5)
def v4 : Code := (.b t6 t7)
def v5 : Code := (.b v3 v4)
def v6 : Code := (.b v2 v5)
def v7 : Code := (.b t8 t9)
def v8 : Code := (.b t10 t11)
def v9 : Code := (.b v7 v8)
def v10 : Code := (.b t12 t13)
def v11 : Code := (.b t14 t15)
def v12 : Code := (.b v10 v11)
def v13 : Code := (.b v6 (.b v9 v12))
def v14 : Code := (.b t16 t17)
def v15 : Code := (.b v13 v14)
def v16 : Code := (.b v6 (.b v9 v10))
def v17 : Code := (.b v6 v9)
def v18 : Code := (.b t18 t19)
def v19 : Code := (.b t20 t21)
def v20 : Code := (.b v19 t22)
def v21 : Code := (.b v18 v20)
def v22 : Code := (.b v11 v14)
def v23 : Code := (.b t9 v8)
def v24 : Code := (.b v23 t12)
def v25 : Code := (.b v4 t8)
def v26 : Code := (.b v3 t6)
def v27 : Code := (.b t24 t25)
def v28 : Code := (.b t26 t27)
def v29 : Code := (.b v27 v28)
def v30 : Code := (.b t28 t29)
def v31 : Code := (.b v30 t30)
def v32 : Code := (.b v29 v31)
def v33 : Code := (.b t23 v32)
def v34 : Code := (.b v14 v18)
def v35 : Code := (.b t13 v11)
def v36 : Code := (.b v35 t16)
def v37 : Code := (.b v7 t10)
def v38 : Code := (.b t7 v37)
def v39 : Code := (.b t32 t33)
def v40 : Code := (.b t34 t35)
def v41 : Code := (.b v39 v40)
def v42 : Code := (.b t36 t37)
def v43 : Code := (.b t38 t39)
def v44 : Code := (.b v42 v43)
def v45 : Code := (.b v41 v44)
def v46 : Code := (.b t40 t41)
def v47 : Code := (.b t42 t43)
def v48 : Code := (.b v46 v47)
def v49 : Code := (.b t44 t45)
def v50 : Code := (.b v48 v49)
def v51 : Code := (.b v45 v50)
def v52 : Code := (.b t31 v51)
def v53 : Code := (.b t22 t23)
def v54 : Code := (.b v19 v53)
def v55 : Code := (.b v54 v27)
def v56 : Code := (.b t17 v18)
def v57 : Code := (.b v56 t20)
def v58 : Code := (.b v10 t14)
def v59 : Code := (.b t11 v58)
def v60 : Code := (.b t46 t47)
def v61 : Code := (.b t48 t49)
def v62 : Code := (.b t50 t51)
def v63 : Code := (.b v61 v62)
def v64 : Code := (.b t52 t53)
def v65 : Code := (.b t54 t55)
def v66 : Code := (.b v64 v65)
def v67 : Code := (.b v63 v66)
def v68 : Code := (.b t56 t57)
def v69 : Code := (.b t58 t59)
def v70 : Code := (.b v68 v69)
def v71 : Code := (.b t60 t61)
def v72 : Code := (.b t62 t63)
def v73 : Code := (.b v71 v72)
def v74 : Code := (.b v70 v73)
def v75 : Code := (.b v67 v74)
def v76 : Code := (.b v60 v75)
def v77 : Code := (.b t64 t65)
def v78 : Code := (.b t66 t67)
def v79 : Code := (.b v77 v78)
def v80 : Code := (.b t68 t69)
def v81 : Code := (.b t70 t71)
def v82 : Code := (.b v80 v81)
def v83 : Code := (.b v79 v82)
def v84 : Code := (.b t72 t73)
def v85 : Code := (.b t74 t75)
def v86 : Code := (.b v84 v85)
def v87 : Code := (.b v83 v86)
def v88 : Code := (.b v76 v87)
def v89 : Code := (.b t30 t31)
def v90 : Code := (.b v30 v89)
def v91 : Code := (.b v28 v90)
def v92 : Code := (.b v91 v41)
def v93 : Code := (.b t21 v53)
def v94 : Code := (.b v93 v29)
def v95 : Code := (.b v14 t18)
def v96 : Code := (.b t15 v95)
def v97 : Code := (.b t76 t77)
def v98 : Code := (.b t78 t79)
def v99 : Code := (.b v97 v98)
def v100 : Code := (.b t80 t81)
def v101 : Code := (.b t82 t83)
def v102 : Code := (.b v100 v101)
def v103 : Code := (.b t84 t85)
def v104 : Code := (.b t86 t87)
def v105 : Code := (.b v103 v104)
def v106 : Code := (.b v102 v105)
def v107 : Code := (.b t88 t89)
def v108 : Code := (.b t90 t91)
def v109 : Code := (.b v107 v108)
def v110 : Code := (.b t92 t93)
def v111 : Code := (.b t94 t95)
def v112 : Code := (.b v110 v111)
def v113 : Code := (.b v109 v112)
def v114 : Code := (.b v106 v113)
def v115 : Code := (.b v99 v114)
def v116 : Code := (.b t96 t97)
def v117 : Code := (.b t98 t99)
def v118 : Code := (.b v116 v117)
def v119 : Code := (.b t100 t101)
def v120 : Code := (.b t102 t103)
def v121 : Code := (.b v119 v120)
def v122 : Code := (.b v118 v121)
def v123 : Code := (.b t104 t105)
def v124 : Code := (.b t106 t107)
def v125 : Code := (.b v123 v124)
def v126 : Code := (.b t108 t109)
def v127 : Code := (.b t110 t111)
def v128 : Code := (.b v126 v127)
def v129 : Code := (.b v125 v128)
def v130 : Code := (.b v122 v129)
def v131 : Code := (.b t112 t113)
def v132 : Code := (.b t114 t115)
def v133 : Code := (.b v131 v132)
def v134 : Code := (.b t116 t117)
def v135 : Code := (.b t118 t119)
def v136 : Code := (.b v134 v135)
def v137 : Code := (.b v133 v136)
def v138 : Code := (.b t120 t121)
def v139 : Code := (.b t122 t123)
def v140 : Code := (.b v138 v139)
def v141 : Code := (.b t124 t125)
def v142 : Code := (.b t126 t127)
def v143 : Code := (.b v141 v142)
def v144 : Code := (.b v140 v143)
def v145 : Code := (.b v137 v144)
def v146 : Code := (.b v130 v145)
def v147 : Code := (.b v115 v146)
def v148 : Code := (.b t128 t129)
def v149 : Code := (.b t130 t131)
def v150 : Code := (.b v148 v149)
def v151 : Code := (.b t132 t133)
def v152 : Code := (.b t134 t135)
def v153 : Code := (.b v151 v152)
def v154 : Code := (.b v150 v153)
def v155 : Code := (.b v147 v154)
def v156 : Code := (.b v49 v60)
def v157 : Code := (.b v48 v156)
def v158 : Code := (.b v44 v157)
def v159 : Code := (.b v158 v67)
def v160 : Code := (.b v90 v45)
def v161 : Code := (.b t136 t137)
def v162 : Code := (.b t138 t139)
def v163 : Code := (.b v161 v162)
def v164 : Code := (.b t140 t141)
def v165 : Code := (.b t142 t143)
def v166 : Code := (.b v164 v165)
def v167 : Code := (.b v163 v166)
def v168 : Code := (.b t144 t145)
def v169 : Code := (.b t146 t147)
def v170 : Code := (.b v168 v169)
def v171 : Code := (.b t148 t149)
def v172 : Code := (.b t150 t151)
def v173 : Code := (.b v171 v172)
def v174 : Code := (.b v170 v173)
def v175 : Code := (.b t152 t153)
def v176 : Code := (.b t154 t155)
def v177 : Code := (.b v175 v176)
def v178 : Code := (.b t156 t157)
def v179 : Code := (.b t158 t159)
def v180 : Code := (.b v178 v179)
def v181 : Code := (.b v177 v180)
def v182 : Code := (.b v174 v181)
def v183 : Code := (.b v167 v182)
def v184 : Code := (.b t160 t161)
def v185 : Code := (.b t162 t163)
def v186 : Code := (.b v184 v185)
def v187 : Code := (.b t164 t165)
def v188 : Code := (.b t166 t167)
def v189 : Code := (.b v187 v188)
def v190 : Code := (.b v186 v189)
def v191 : Code := (.b t168 t169)
def v192 : Code := (.b t170 t171)
def v193 : Code := (.b v191 v192)
def v194 : Code := (.b t172 t173)
def v195 : Code := (.b t174 t175)
def v196 : Code := (.b v194 v195)
def v197 : Code := (.b v193 v196)
def v198 : Code := (.b v190 v197)
def v199 : Code := (.b t176 t177)
def v200 : Code := (.b t178 t179)
def v201 : Code := (.b v199 v200)
def v202 : Code := (.b t180 t181)
def v203 : Code := (.b v201 v202)
def v204 : Code := (.b v198 v203)
def v205 : Code := (.b v183 v204)
def v206 : Code := (.b v122 v123)
def v207 : Code := (.b v115 v206)
def v208 : Code := (.b v74 v87)
def v209 : Code := (.b v70 t60)
def v210 : Code := (.b v67 v209)
def v211 : Code := (.b v60 v210)
def v212 : Code := (.b v157 v63)
def v213 : Code := (.b t182 t183)
def v214 : Code := (.b t184 t185)
def v215 : Code := (.b t186 t187)
def v216 : Code := (.b v214 v215)
def v217 : Code := (.b t188 t189)
def v218 : Code := (.b t190 t191)
def v219 : Code := (.b v217 v218)
def v220 : Code := (.b v216 v219)
def v221 : Code := (.b v213 v220)
def v222 : Code := (.b t192 t193)
def v223 : Code := (.b t194 t195)
def v224 : Code := (.b v222 v223)
def v225 : Code := (.b t196 t197)
def v226 : Code := (.b t198 t199)
def v227 : Code := (.b v225 v226)
def v228 : Code := (.b v224 v227)
def v229 : Code := (.b t200 t201)
def v230 : Code := (.b t202 t203)
def v231 : Code := (.b v229 v230)
def v232 : Code := (.b t204 t205)
def v233 : Code := (.b t206 t207)
def v234 : Code := (.b v232 v233)
def v235 : Code := (.b v231 v234)
def v236 : Code := (.b v228 v235)
def v237 : Code := (.b t208 t209)
def v238 : Code := (.b t210 t211)
def v239 : Code := (.b v237 v238)
def v240 : Code := (.b t212 t213)
def v241 : Code := (.b t214 t215)
def v242 : Code := (.b v240 v241)
def v243 : Code := (.b v239 v242)
def v244 : Code := (.b t216 t217)
def v245 : Code := (.b t218 t219)
def v246 : Code := (.b v244 v245)
def v247 : Code := (.b t220 t221)
def v248 : Code := (.b t222 t223)
def v249 : Code := (.b v247 v248)
def v250 : Code := (.b v246 v249)
def v251 : Code := (.b v243 v250)
def v252 : Code := (.b v236 v251)
def v253 : Code := (.b t224 t225)
def v254 : Code := (.b v252 v253)
def v255 : Code := (.b v221 v254)
def v256 : Code := (.b v124 v128)
def v257 : Code := (.b v256 v145)
def v258 : Code := (.b v257 v154)
def v259 : Code := (.b t61 v72)
def v260 : Code := (.b v259 v87)
def v261 : Code := (.b v66 v74)
def v262 : Code := (.b t226 t227)
def v263 : Code := (.b t228 t229)
def v264 : Code := (.b t230 t231)
def v265 : Code := (.b v263 v264)
def v266 : Code := (.b v262 v265)
def v267 : Code := (.b t232 t233)
def v268 : Code := (.b t234 t235)
def v269 : Code := (.b v267 v268)
def v270 : Code := (.b t236 t237)
def v271 : Code := (.b t238 t239)
def v272 : Code := (.b v270 v271)
def v273 : Code := (.b v269 v272)
def v274 : Code := (.b v266 v273)
def v275 : Code := (.b t240 t241)
def v276 : Code := (.b t242 t243)
def v277 : Code := (.b v275 v276)
def v278 : Code := (.b t244 t245)
def v279 : Code := (.b t246 t247)
def v280 : Code := (.b v278 v279)
def v281 : Code := (.b v277 v280)
def v282 : Code := (.b t248 t249)
def v283 : Code := (.b t250 t251)
def v284 : Code := (.b v282 v283)
def v285 : Code := (.b t252 t253)
def v286 : Code := (.b t254 t255)
def v287 : Code := (.b v285 v286)
def v288 : Code := (.b v284 v287)
def v289 : Code := (.b v281 v288)
def v290 : Code := (.b v274 v289)
def v291 : Code := (.b t256 t257)
def v292 : Code := (.b t258 t259)
def v293 : Code := (.b v291 v292)
def v294 : Code := (.b t260 t261)
def v295 : Code := (.b t262 t263)
def v296 : Code := (.b v294 v295)
def v297 : Code := (.b v293 v296)
def v298 : Code := (.b v290 v297)
def v299 : Code := (.b v130 v133)
def v300 : Code := (.b v107 t90)
def v301 : Code := (.b v99 (.b v106 v300))
def v302 : Code := (.b t264 t265)
def v303 : Code := (.b t266 t267)
def v304 : Code := (.b v302 v303)
def v305 : Code := (.b t268 t269)
def v306 : Code := (.b t270 t271)
def v307 : Code := (.b v305 v306)
def v308 : Code := (.b v304 v307)
def v309 : Code := (.b t272 t273)
def v310 : Code := (.b t274 t275)
def v311 : Code := (.b v309 v310)
def v312 : Code := (.b t276 t277)
def v313 : Code := (.b t278 t279)
def v314 : Code := (.b v312 v313)
def v315 : Code := (.b v311 v314)
def v316 : Code := (.b t280 t281)
def v317 : Code := (.b t282 t283)
def v318 : Code := (.b v316 v317)
def v319 : Code := (.b t284 t285)
def v320 : Code := (.b t286 t287)
def v321 : Code := (.b v319 v320)
def v322 : Code := (.b v318 v321)
def v323 : Code := (.b v315 v322)
def v324 : Code := (.b v308 v323)
def v325 : Code := (.b t288 t289)
def v326 : Code := (.b t290 t291)
def v327 : Code := (.b v325 v326)
def v328 : Code := (.b t292 t293)
def v329 : Code := (.b t294 t295)
def v330 : Code := (.b v328 v329)
def v331 : Code := (.b v327 v330)
def v332 : Code := (.b t296 t297)
def v333 : Code := (.b t298 t299)
def v334 : Code := (.b v332 v333)
def v335 : Code := (.b v331 v334)
def v336 : Code := (.b v324 v335)
def v337 : Code := (.b v136 v144)
def v338 : Code := (.b v337 v154)
def v339 : Code := (.b t91 v112)
def v340 : Code := (.b v339 v206)
def v341 : Code := (.b v99 v106)
def v342 : Code := (.b t300 t301)
def v343 : Code := (.b t302 t303)
def v344 : Code := (.b v342 v343)
def v345 : Code := (.b t304 t305)
def v346 : Code := (.b t306 t307)
def v347 : Code := (.b v345 v346)
def v348 : Code := (.b t308 t309)
def v349 : Code := (.b t310 t311)
def v350 : Code := (.b v348 v349)
def v351 : Code := (.b v347 v350)
def v352 : Code := (.b t312 t313)
def v353 : Code := (.b t314 t315)
def v354 : Code := (.b v352 v353)
def v355 : Code := (.b t316 t317)
def v356 : Code := (.b t318 t319)
def v357 : Code := (.b v355 v356)
def v358 : Code := (.b v354 v357)
def v359 : Code := (.b v351 v358)
def v360 : Code := (.b v344 v359)
def v361 : Code := (.b t320 t321)
def v362 : Code := (.b t322 t323)
def v363 : Code := (.b v361 v362)
def v364 : Code := (.b t324 t325)
def v365 : Code := (.b t326 t327)
def v366 : Code := (.b v364 v365)
def v367 : Code := (.b v363 v366)
def v368 : Code := (.b t328 t329)
def v369 : Code := (.b v368 t330)
def v370 : Code := (.b v367 v369)
def v371 : Code := (.b v360 v370)
def v372 : Code := (.b v228 v231)
def v373 : Code := (.b v221 v372)
def v374 : Code := (.b v167 v174)
def v375 : Code := (.b v256 (.b v137 t120))
def v376 : Code := (.b v113 v118)
def v377 : Code := (.b t332 t333)
def v378 : Code := (.b t334 t335)
def v379 : Code := (.b v377 v378)
def v380 : Code := (.b t331 v379)
def v381 : Code := (.b t336 t337)
def v382 : Code := (.b t338 t339)
def v383 : Code := (.b v381 v382)
def v384 : Code := (.b t340 t341)
def v385 : Code := (.b t342 t343)
def v386 : Code := (.b v384 v385)
def v387 : Code := (.b v383 v386)
def v388 : Code := (.b t344 t345)
def v389 : Code := (.b t346 t347)
def v390 : Code := (.b v388 v389)
def v391 : Code := (.b t348 t349)
def v392 : Code := (.b t350 t351)
def v393 : Code := (.b v391 v392)
def v394 : Code := (.b v387 (.b v390 v393))
def v395 : Code := (.b v380 v394)
def v396 : Code := (.b t352 t353)
def v397 : Code := (.b t354 t355)
def v398 : Code := (.b v396 v397)
def v399 : Code := (.b t356 t357)
def v400 : Code := (.b v399 t358)
def v401 : Code := (.b v398 v400)
def v402 : Code := (.b v395 v401)
def v403 : Code := (.b v234 v251)
def v404 : Code := (.b v403 v253)
def v405 : Code := (.b v181 v190)
def v406 : Code := (.b t121 v139)
def v407 : Code := (.b (.b v406 v143) v154)
def v408 : Code := (.b v121 v129)
def v409 : Code := (.b t360 t361)
def v410 : Code := (.b t362 t363)
def v411 : Code := (.b v409 v410)
def v412 : Code := (.b t364 t365)
def v413 : Code := (.b t366 t367)
def v414 : Code := (.b v412 v413)
def v415 : Code := (.b v411 v414)
def v416 : Code := (.b t359 v415)
def v417 : Code := (.b t368 t369)
def v418 : Code := (.b t370 t371)
def v419 : Code := (.b v417 v418)
def v420 : Code := (.b t372 t373)
def v421 : Code := (.b t374 t375)
def v422 : Code := (.b v420 v421)
def v423 : Code := (.b t376 t377)
def v424 : Code := (.b t378 t379)
def v425 : Code := (.b v423 v424)
def v426 : Code := (.b t380 t381)
def v427 : Code := (.b t382 t383)
def v428 : Code := (.b v426 v427)
def v429 : Code := (.b v425 v428)
def v430 : Code := (.b (.b v419 v422) v429)
def v431 : Code := (.b v416 v430)
def v432 : Code := (.b v277 v278)
def v433 : Code := (.b v274 v432)
def v434 : Code := (.b v197 v203)
def v435 : Code := (.b v167 (.b v170 t148))
def v436 : Code := (.b v137 v140)
def v437 : Code := (.b t384 t385)
def v438 : Code := (.b t386 t387)
def v439 : Code := (.b v437 v438)
def v440 : Code := (.b t388 t389)
def v441 : Code := (.b t390 t391)
def v442 : Code := (.b v440 v441)
def v443 : Code := (.b v439 v442)
def v444 : Code := (.b t392 t393)
def v445 : Code := (.b t394 t395)
def v446 : Code := (.b v444 v445)
def v447 : Code := (.b t396 t397)
def v448 : Code := (.b t398 t399)
def v449 : Code := (.b v447 v448)
def v450 : Code := (.b v443 (.b v446 v449))
def v451 : Code := (.b t400 t401)
def v452 : Code := (.b t402 t403)
def v453 : Code := (.b v451 v452)
def v454 : Code := (.b v450 v453)
def v455 : Code := (.b (.b v279 v288) v297)
def v456 : Code := (.b v221 v224)
def v457 : Code := (.b t149 v172)
def v458 : Code := (.b v143 v154)
def v459 : Code := (.b t404 t405)
def v460 : Code := (.b t406 t407)
def v461 : Code := (.b v459 v460)
def v462 : Code := (.b t408 t409)
def v463 : Code := (.b t410 t411)
def v464 : Code := (.b v462 v463)
def v465 : Code := (.b t412 t413)
def v466 : Code := (.b t414 t415)
def v467 : Code := (.b v465 v466)
def v468 : Code := (.b v461 (.b v464 v467))
def v469 : Code := (.b t416 t417)
def v470 : Code := (.b t418 t419)
def v471 : Code := (.b v469 v470)
def v472 : Code := (.b t420 t421)
def v473 : Code := (.b v472 t422)
def v474 : Code := (.b v471 v473)
def v475 : Code := (.b v468 v474)
def v476 : Code := (.b v308 (.b v315 v316))
def v477 : Code := (.b v227 v235)
def v478 : Code := (.b v477 v239)
def v479 : Code := (.b v168 t146)
def v480 : Code := (.b t424 t425)
def v481 : Code := (.b t426 t427)
def v482 : Code := (.b v480 v481)
def v483 : Code := (.b t428 t429)
def v484 : Code := (.b t430 t431)
def v485 : Code := (.b t432 t433)
def v486 : Code := (.b t434 t435)
def v487 : Code := (.b v485 v486)
def v488 : Code := (.b t436 t437)
def v489 : Code := (.b v488 t438)
def v490 : Code := (.b v487 v489)
def v491 : Code := (.b (.b t423 (.b v482 (.b v483 v484))) v490)
def v492 : Code := (.b v317 v321)
def v493 : Code := (.b v492 v335)
def v494 : Code := (.b v242 v250)
def v495 : Code := (.b v494 v253)
def v496 : Code := (.b v175 t154)
def v497 : Code := (.b t440 t441)
def v498 : Code := (.b t442 t443)
def v499 : Code := (.b v497 v498)
def v500 : Code := (.b t444 t445)
def v501 : Code := (.b t446 t447)
def v502 : Code := (.b t448 t449)
def v503 : Code := (.b t450 t451)
def v504 : Code := (.b v502 v503)
def v505 : Code := (.b t452 t453)
def v506 : Code := (.b v504 v505)
def v507 : Code := (.b (.b t439 (.b v499 (.b v500 v501))) v506)
def v508 : Code := (.b v354 t316)
def v509 : Code := (.b v351 v508)
def v510 : Code := (.b v344 v509)
def v511 : Code := (.b t155 v180)
def v512 : Code := (.b v186 t164)
def v513 : Code := (.b t454 t455)
def v514 : Code := (.b t456 t457)
def v515 : Code := (.b t458 t459)
def v516 : Code := (.b v514 v515)
def v517 : Code := (.b t460 t461)
def v518 : Code := (.b t462 t463)
def v519 : Code := (.b v517 v518)
def v520 : Code := (.b t464 t465)
def v521 : Code := (.b (.b v513 (.b v516 v519)) v520)
def v522 : Code := (.b t317 v356)
def v523 : Code := (.b v522 v370)
def v524 : Code := (.b v281 v284)
def v525 : Code := (.b t165 v188)
def v526 : Code := (.b t466 t467)
def v527 : Code := (.b t468 t469)
def v528 : Code := (.b t470 t471)
def v529 : Code := (.b v527 v528)
def v530 : Code := (.b v526 v529)
def v531 : Code := (.b t472 t473)
def v532 : Code := (.b t474 t475)
def v533 : Code := (.b v531 v532)
def v534 : Code := (.b t476 t477)
def v535 : Code := (.b v533 v534)
def v536 : Code := (.b v530 v535)
def v537 : Code := (.b v380 (.b v387 t344))
def v538 : Code := (.b v287 v297)
def v539 : Code := (.b t173 v195)
def v540 : Code := (.b t478 t479)
def v541 : Code := (.b t480 t481)
def v542 : Code := (.b t482 t483)
def v543 : Code := (.b v541 v542)
def v544 : Code := (.b t484 t485)
def v545 : Code := (.b t486 t487)
def v546 : Code := (.b v544 v545)
def v547 : Code := (.b t488 t489)
def v548 : Code := (.b v540 (.b (.b v543 v546) v547))
def v549 : Code := (.b t345 v389)
def v550 : Code := (.b v549 v393)
def v551 : Code := (.b v550 v401)
def v552 : Code := (.b v308 v311)
def v553 : Code := (.b v217 t190)
def v554 : Code := (.b t490 t491)
def v555 : Code := (.b t492 t493)
def v556 : Code := (.b t494 t495)
def v557 : Code := (.b t496 t497)
def v558 : Code := (.b t498 t499)
def v559 : Code := (.b t500 t501)
def v560 : Code := (.b (.b v554 (.b v555 v556)) (.b (.b v557 v558) v559))
def v561 : Code := (.b v416 (.b v419 t372))
def v562 : Code := (.b v314 v322)
def v563 : Code := (.b v225 t198)
def v564 : Code := (.b t502 t503)
def v565 : Code := (.b t504 t505)
def v566 : Code := (.b t506 t507)
def v567 : Code := (.b t508 t509)
def v568 : Code := (.b t510 t511)
def v569 : Code := (.b t512 t513)
def v570 : Code := (.b (.b v564 (.b (.b v565 v566) (.b v567 v568))) v569)
def v571 : Code := (.b t373 v421)
def v572 : Code := (.b t514 t515)
def v573 : Code := (.b t516 t517)
def v574 : Code := (.b t518 t519)
def v575 : Code := (.b t520 t521)
def v576 : Code := (.b t522 t523)
def v577 : Code := (.b t524 t525)
def v578 : Code := (.b (.b v572 (.b v573 v574)) (.b (.b v575 v576) v577))
def v579 : Code := (.b v344 v351)
def v580 : Code := (.b t209 v238)
def v581 : Code := (.b t526 t527)
def v582 : Code := (.b t528 t529)
def v583 : Code := (.b t530 t531)
def v584 : Code := (.b t532 t533)
def v585 : Code := (.b t534 t535)
def v586 : Code := (.b t536 t537)
def v587 : Code := (.b v581 (.b (.b (.b v582 v583) (.b v584 v585)) v586))
def v588 : Code := (.b t217 v245)
def v589 : Code := (.b t538 t539)
def v590 : Code := (.b t540 t541)
def v591 : Code := (.b t542 t543)
def v592 : Code := (.b t544 t545)
def v593 : Code := (.b t546 t547)
def v594 : Code := (.b t548 t549)
def v595 : Code := (.b (.b v589 (.b v590 v591)) (.b (.b v592 v593) v594))
def v596 : Code := (.b t321 v362)
def v597 : Code := (.b v267 t234)
def v598 : Code := (.b t550 t551)
def v599 : Code := (.b t552 t553)
def v600 : Code := (.b t554 t555)
def v601 : Code := (.b t556 t557)
def v602 : Code := (.b t558 t559)
def v603 : Code := (.b t562 t563)
def v604 : Code := (.b t561 v603)
def v605 : Code := (.b t564 t565)
def v606 : Code := (.b t566 t567)
def v607 : Code := (.b t568 t569)
def v608 : Code := (.b v607 t570)
def v609 : Code := (.b t572 t573)
def v610 : Code := (.b t574 t575)
def v611 : Code := (.b t576 t577)
def v612 : Code := (.b t578 t579)
def v613 : Code := (.b t349 v392)
def v614 : Code := (.b t582 t583)
def v615 : Code := (.b t581 v614)
def v616 : Code := (.b t584 t585)
def v617 : Code := (.b t586 t587)
def v618 : Code := (.b t588 t589)
def v619 : Code := (.b v618 t590)
def v620 : Code := (.b t592 t593)
def v621 : Code := (.b t594 t595)
def v622 : Code := (.b t596 t597)
def v623 : Code := (.b t598 t599)
def v624 : Code := (.b t600 t601)
def v625 : Code := (.b t604 t605)
def v626 : Code := (.b t606 t607)
def v627 : Code := (.b t610 t611)
def v628 : Code := (.b t612 t613)
def v629 : Code := (.b t616 t617)
def v630 : Code := (.b t618 t619)
def v631 : Code := (.b t622 t623)
def v632 : Code := (.b t624 t625)
def v633 : Code := (.b t628 t629)
def v634 : Code := (.b t630 t631)
def v635 : Code := (.b t634 t635)

def weave (f : ℕ → ℕ → Code → Tape) (z : ℕ)
    (c1 c2 c3 c4 c5 c6 c10 c12 c15 c20 c30 c60 : Code) : Tape :=
  (Tape.pair 0 (Tape.pair 0 (Tape.pair 0 (f z 1 c1) (Tape.pair 0 (f z 2 c2) (f z 3 c3))) (Tape.pair 0 (f z 4 c4) (Tape.pair 0 (f z 5 c5) (f z 6 c6)))) (Tape.pair 0 (Tape.pair 0 (f z 10 c10) (Tape.pair 0 (f z 12 c12) (f z 15 c15))) (Tape.pair 0 (f z 20 c20) (Tape.pair 0 (f z 30 c30) (f z 60 c60)))))

end S37

namespace S37

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x0 : Data testX 0 := by
  refine piece (weave forward 0
    v15 v16 v17 (.b v6 v7)
     (.b v6 t8) v6 (.b v2 v3) (.b v2 t4)
     v2 (.b v0 t2) v0 t0)
    7992 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x1 : Data testX 131072 := by
  refine piece (weave forward 131072
    v21 v22 v12 (.b v8 v10)
     v24 v9 v25 (.b t5 v4)
     v26 (.b t3 v3) v1 t1)
    3334 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x2 : Data testX 262144 := by
  refine piece (weave forward 262144
    v33 v21 v34 v22
     v36 v12 v24 v9
     v38 v25 v26 v1)
    4545 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x3 : Data testX 524288 := by
  refine piece (weave forward 524288
    v52 v33 v55 v21
     v57 v34 v36 v12
     v59 v24 v38 v26)
    6141 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x4 : Data testX 1048576 := by
  refine piece (weave forward 1048576
    v88 v52 v92 v33
     v94 v55 v57 v34
     v96 v36 v59 v38)
    8223 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x5 : Data testX 2097152 := by
  refine piece (weave forward 2097152
    v155 v88 v159 v52
     v160 v92 v94 v55
     (.b t19 v54) v57 v96 v59)
    10924 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x6 : Data testX 4194304 := by
  refine piece (weave forward 4194304
    v205 v207 v208 v211
     v212 (.b v44 v50) (.b v90 v39) (.b v28 v31)
     v29 (.b v93 t24) (.b t19 t20) (.b t15 t16))
    7939 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x7 : Data testX 6291456 := by
  refine piece (weave forward 6291456
    v255 v258 v115 v260
     v261 (.b v60 v67) (.b v40 v44) (.b t31 v41)
     v90 (.b t25 v28) v93 (.b t17 t18))
    6453 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x8 : Data testX 8388608 := by
  refine piece (weave forward 8388608
    v298 v183 v299 v301
     v87 (.b v74 v77) v50 (.b v44 t40)
     v41 v31 v27 t19)
    5527 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x9 : Data testX 10485760 := by
  refine piece (weave forward 10485760
    v336 v204 v338 v340
     v341 (.b (.b v78 v82) v86) (.b v60 v63) (.b (.b t41 v47) v49)
     v44 (.b t31 v39) v28 t20)
    4880 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x10 : Data testX 12582912 := by
  refine piece (weave forward 12582912
    v371 v373 v374 v375
     v376 (.b v99 (.b v102 v103)) (.b v66 v68) (.b v60 (.b v61 t50))
     v48 (.b v40 t36) v30 t21)
    4400 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x11 : Data testX 14680064 := by
  refine piece (weave forward 14680064
    v402 v404 v405 v407
     v408 (.b v104 v113) (.b v69 v73) (.b t51 v66)
     v156 (.b t37 v43) v89 v53)
    4022 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

def xPage0 : Data testX 0 :=
  (fuse 4194304 (fuse 524288 (fuse 131072 x0 (fuse 131072 x1 x2)) (fuse 524288 x3 (fuse 1048576 x4 x5))) (fuse 6291456 (fuse 2097152 x6 (fuse 2097152 x7 x8)) (fuse 2097152 x9 (fuse 2097152 x10 x11))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x12 : Data testX 16777216 := by
  refine piece (weave forward 16777216
    v431 v433 v434 v435
     v436 v206 (.b v79 v80) v209
     v63 (.b v46 t42) v39 t24)
    3723 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x13 : Data testX 18874368 := by
  refine piece (weave forward 18874368
    v454 v455 v456 (.b v457 v181)
     v458 (.b v256 v133) (.b v81 v86) (.b v259 v77)
     v66 (.b t43 v49) v40 t25)
    3473 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x14 : Data testX 20971520 := by
  refine piece (weave forward 20971520
    v475 v476 v478 (.b v190 (.b v191 t170))
     (.b v167 v479) (.b v136 (.b v140 v141)) (.b v99 v100) (.b v78 (.b v80 t70))
     v70 (.b v60 t48) v42 t26)
    3260 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x15 : Data testX 23068672 := by
  refine piece (weave forward 23068672
    v491 v493 v495 (.b (.b t171 v196) v203)
     (.b (.b t147 v173) v496) (.b v142 v154) (.b v101 v105) (.b t71 v86)
     v73 (.b t49 v62) v43 t27)
    3078 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x16 : Data testX 25165824 := by
  refine piece (weave forward 25165824
    v507 v510 v274 (.b v221 t192)
     (.b v511 v512) (.b v167 v168) (.b v109 v110) (.b v99 t80)
     v79 (.b v64 t54) v46 t28)
    2927 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x17 : Data testX 27262976 := by
  refine piece (weave forward 27262976
    v521 v523 v524 (.b (.b (.b t193 v223) v227) v231)
     (.b v525 (.b v193 t172)) (.b v169 v173) (.b v111 v118) (.b (.b t81 v101) v103)
     v82 (.b t55 v68) v47 t29)
    2784 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x18 : Data testX 29360128 := by
  refine piece (weave forward 29360128
    v536 v537 v538 (.b v234 (.b v239 (.b v240 t214)))
     (.b v539 v203) v181 (.b v121 v123) (.b v104 v300)
     v86 (.b v69 t60) v49 t30)
    2658 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x19 : Data testX 31457280 := by
  refine piece (weave forward 31457280
    v548 v551 v552 (.b (.b t215 v250) v253)
     (.b v213 (.b v216 v553)) v190 v256 v339
     v99 v259 v60 t31)
    2553 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

def xPage1 : Data testX 16777216 :=
  (fuse 8388608 (fuse 4194304 (fuse 2097152 x12 x13) (fuse 2097152 x14 x15)) (fuse 4194304 (fuse 2097152 x16 x17) (fuse 2097152 x18 x19)))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x20 : Data testX 33554432 := by
  refine piece (weave forward 33554432
    v560 v561 v562 (.b v266 (.b v269 t236))
     (.b t191 (.b v224 v563)) (.b v193 v194) (.b v133 v134) (.b v118 t100)
     v102 (.b v77 t66) v61 t32)
    2461 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x21 : Data testX 35651584 := by
  refine piece (weave forward 35651584
    v570 (.b v571 v429) v335 (.b (.b t237 v271) v432)
     (.b (.b t199 v235) t208) (.b v195 v203) (.b v135 v140) (.b (.b t101 v120) v123)
     v105 (.b t67 v80) v62 t33)
    2355 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x22 : Data testX 37748736 := by
  refine piece (weave forward 37748736
    v578 (.b v443 v444) v579 (.b v279 (.b v284 (.b v285 t254)))
     (.b (.b v580 v242) t216) (.b v213 (.b v216 v217)) (.b v143 v148) (.b v124 (.b v126 t110))
     v109 (.b v81 t72) v64 t34)
    2287 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x23 : Data testX 39845888 := by
  refine piece (weave forward 39845888
    v587 (.b (.b v445 v449) v453) (.b v358 t320) (.b t255 v297)
     (.b (.b v588 v249) v253) (.b v218 v224) (.b v149 v153) (.b t111 v133)
     v112 (.b t73 v85) v65 t35)
    2202 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x24 : Data testX 41943040 := by
  refine piece (weave forward 41943040
    v595 (.b v461 (.b v464 v465)) (.b (.b v596 v366) v369) (.b v308 t272)
     (.b v266 v597) (.b v227 v231) (.b v163 v164) (.b v136 t120)
     v118 (.b v97 t78) v68 t36)
    2139 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x25 : Data testX 44040192 := by
  refine piece (weave forward 44040192
    (.b (.b v598 (.b (.b v599 v600) (.b v601 v602))) t560) (.b v466 v474) (.b v380 (.b v383 t340)) (.b (.b (.b t273 v310) v314) v316)
     (.b (.b t235 v272) v275) (.b v234 v239) (.b v165 v479) (.b v406 v141)
     v121 (.b t79 v100) v69 t37)
    2078 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x26 : Data testX 46137344 := by
  refine piece (weave forward 46137344
    (.b (.b v604 (.b v605 v606)) v608) (.b t423 (.b v482 (.b v483 t430))) (.b (.b t341 v385) (.b v390 t348)) (.b v492 (.b v325 t290))
     (.b (.b v276 v280) v282) (.b v242 v244) (.b t147 (.b v171 t150)) (.b v142 (.b v148 t130))
     v125 (.b v101 t84) v71 t38)
    2012 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x27 : Data testX 48234496 := by
  refine piece (weave forward 48234496
    (.b (.b t571 (.b v609 v610)) (.b (.b v611 v612) t580)) (.b t431 v490) (.b v613 v401) (.b (.b t291 v330) v334)
     (.b v283 v287) (.b (.b v245 v249) v253) (.b t151 v496) (.b t131 v153)
     v128 (.b t85 v104) v72 t39)
    1960 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

def xPage2 : Data testX 33554432 :=
  (fuse 8388608 (fuse 4194304 (fuse 2097152 x20 x21) (fuse 2097152 x22 x23)) (fuse 4194304 (fuse 2097152 x24 x25) (fuse 2097152 x26 x27)))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x28 : Data testX 50331648 := by
  refine piece (weave forward 50331648
    (.b v615 (.b (.b v616 v617) v619)) (.b t439 (.b v499 (.b v500 t446))) (.b v416 t368) (.b v344 (.b v347 t308))
     v297 (.b v266 v267) v511 (.b v163 t140)
     v133 v300 v77 t40)
    1909 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x29 : Data testX 52428800 := by
  refine piece (weave forward 52428800
    (.b t591 (.b (.b v620 v621) (.b v622 v623))) (.b t447 v506) (.b (.b (.b t369 v418) v422) t376) (.b (.b t309 v349) v508)
     v308 (.b v268 v272) v512 (.b (.b t141 v165) v168)
     v136 (.b t91 v110) v78 t41)
    1866 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x30 : Data testX 54525952 := by
  refine piece (weave forward 54525952
    (.b (.b v624 (.b t602 t603)) v625) (.b v513 v516) (.b (.b t377 v424) v428) (.b v522 v363)
     (.b v311 v312) v432 (.b v525 t168) (.b v169 t148)
     v140 (.b v111 t96) v80 t42)
    1810 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x31 : Data testX 56623104 := by
  refine piece (weave forward 56623104
    (.b v626 (.b (.b t608 t609) v627)) (.b v519 v520) (.b v439 (.b v440 t390)) (.b v366 v369)
     (.b v313 (.b v318 v319)) (.b v279 v284) (.b (.b t169 v192) t172) v457
     v143 (.b t97 v117) v81 t43)
    1774 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x32 : Data testX 58720256 := by
  refine piece (weave forward 58720256
    (.b (.b v628 (.b t614 t615)) v629) v530 (.b t391 (.b v446 t396)) (.b v380 v381)
     (.b v320 v327) (.b v287 t256) (.b v539 t176) v177
     v150 (.b v119 t102) v84 t44)
    1735 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x33 : Data testX 60817408 := by
  refine piece (weave forward 60817408
    (.b v630 (.b (.b t620 t621) v631)) v535 (.b (.b t397 v448) v453) (.b (.b v382 v386) t344)
     (.b v330 v334) (.b (.b t257 v292) v296) (.b (.b t177 v200) v202) v180
     v153 (.b t103 v123) v85 t45)
    1692 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x34 : Data testX 62914560 := by
  refine piece (weave forward 62914560
    (.b (.b v632 (.b t626 t627)) v633) (.b v540 v543) (.b v461 (.b v462 t410)) v550
     (.b v344 v347) (.b v304 (.b v305 t270)) (.b v213 (.b v214 t186)) v186
     v163 (.b v124 t108) v97 t46)
    1669 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x35 : Data testX 65011712 := by
  refine piece (weave forward 65011712
    (.b v634 (.b (.b t632 t633) v635)) (.b v546 v547) (.b (.b t411 v467) t416) v401
     (.b v350 v352) (.b t271 v311) (.b t187 v553) v189
     v166 (.b t109 v127) v98 t47)
    1619 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

def xPage3 : Data testX 50331648 :=
  (fuse 8388608 (fuse 4194304 (fuse 2097152 x28 x29) (fuse 2097152 x30 x31)) (fuse 4194304 (fuse 2097152 x32 x33) (fuse 2097152 x34 x35)))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x36 : Data testX 67108864 := by
  refine piece (weave forward 67108864
    (.b (.b t636 t637) (.b t638 t639)) (.b v554 (.b v555 v556)) (.b (.b t417 v470) v473) (.b t359 (.b v411 v412))
     (.b v353 v357) (.b v314 v316) (.b t191 (.b v222 t194)) (.b v191 t170)
     v479 (.b v131 t114) v100 t48)
    1594 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x37 : Data testX 69206016 := by
  refine piece (weave forward 69206016
    (.b (.b t640 t641) (.b t642 t643)) (.b (.b v557 v558) v559) (.b t423 (.b v482 t428)) (.b v413 (.b v419 t372))
     (.b v363 t324) v492 (.b t195 v563) (.b t171 v194)
     (.b t147 v171) (.b t115 v134) v101 t49)
    1568 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x38 : Data testX 71303168 := by
  refine piece (weave forward 71303168
    (.b (.b t644 t645) (.b t646 t647)) (.b v564 (.b v565 v566)) (.b (.b t429 v484) t432) (.b v571 (.b v423 t378))
     (.b (.b t325 v365) v369) (.b v327 t292) (.b t199 v231) (.b v195 v199)
     v172 (.b v135 t120) v103 t50)
    1535 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x39 : Data testX 73400320 := by
  refine piece (weave forward 73400320
    (.b (.b t648 t649) (.b t650 t651)) (.b (.b v567 v568) v569) (.b (.b t433 v486) v489) (.b t379 v428)
     (.b v380 t336) (.b (.b t293 v329) v334) (.b v234 t208) (.b v200 v202)
     v496 v406 v104 t51)
    1499 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x40 : Data testX 75497472 := by
  refine piece (weave forward 75497472
    (.b (.b t652 t653) (.b t654 t655)) (.b v572 (.b v573 v574)) (.b t439 (.b v499 t444)) (.b v439 t388)
     (.b (.b t337 v382) v384) (.b v344 (.b v345 t306)) (.b v580 t212) (.b v213 v214)
     (.b t155 (.b v178 t158)) (.b v141 t126) v107 t52)
    1477 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x41 : Data testX 77594624 := by
  refine piece (weave forward 77594624
    (.b (.b t656 t657) (.b t658 t659)) (.b (.b v575 v576) v577) (.b (.b t445 v501) t448) (.b (.b t389 v441) v444)
     (.b v385 v390) (.b t307 v350) (.b (.b t213 v241) t216) (.b v215 v217)
     (.b t159 t160) (.b t127 v148) v108 t53)
    1455 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x42 : Data testX 79691776 := by
  refine piece (weave forward 79691776
    (.b (.b t660 t661) (.b t662 t663)) (.b v581 (.b v582 v583)) (.b (.b t449 v503) v505) (.b v445 (.b v447 t398))
     (.b v393 t352) v508 (.b v588 t220) (.b v218 t192)
     (.b (.b t161 v185) t164) (.b v149 t132) v110 t54)
    1427 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x43 : Data testX 81788928 := by
  refine piece (weave forward 81788928
    (.b (.b t664 t665) (.b t666 t667)) (.b (.b v584 v585) v586) (.b v513 v514) (.b t399 v453)
     (.b (.b t353 v397) v400) (.b v522 t320) (.b (.b t221 v248) v253) (.b t193 v223)
     v525 (.b t133 v152) v111 t55)
    1406 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

def xPage4 : Data testX 67108864 :=
  (fuse 8388608 (fuse 4194304 (fuse 2097152 x36 x37) (fuse 2097152 x38 x39)) (fuse 4194304 (fuse 2097152 x40 x41) (fuse 2097152 x42 x43)))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x44 : Data testX 83886080 := by
  refine piece (weave forward 83886080
    (.b (.b t668 t669) (.b t670 t671)) (.b v589 (.b v590 v591)) (.b v515 v517) (.b v461 t408)
     (.b t359 (.b v411 t364)) (.b v596 v364) (.b v262 (.b v263 t230)) v227
     v191 (.b v161 t138) v116 t56)
    1383 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x45 : Data testX 85983232 := by
  refine piece (weave forward 85983232
    (.b (.b t672 t673) (.b t674 t675)) (.b (.b v592 v593) v594) (.b v518 v520) (.b (.b t409 v463) v465)
     (.b (.b t365 v413) v417) (.b v365 v369) (.b t231 v597) v231
     (.b v192 t172) (.b t139 v164) v117 t57)
    1368 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x46 : Data testX 88080384 := by
  refine piece (weave forward 88080384
    (.b (.b t676 t677) (.b t678 t679)) (.b v598 (.b v599 v600)) (.b v526 v527) (.b v466 (.b v469 t418))
     (.b v418 v422) v380 (.b t235 (.b v270 t238)) v234
     v539 (.b v165 t144) v119 t58)
    1338 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x47 : Data testX 90177536 := by
  refine piece (weave forward 90177536
    (.b t680 t681) (.b (.b v601 v602) t560) (.b v528 v531) (.b t419 v473)
     v425 (.b v383 t340) (.b t239 v275) v239
     (.b v199 t178) (.b t145 t146) v120 t59)
    1321 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x48 : Data testX 92274688 := by
  refine piece (weave forward 92274688
    (.b t682 t683) (.b v604 v605) (.b v532 v534) (.b t423 (.b v480 t426))
     v428 (.b (.b t341 v385) t344) (.b v276 v278) (.b v240 t214)
     (.b t179 v202) (.b t147 t148) v123 t60)
    1302 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x49 : Data testX 94371840 := by
  refine piece (weave forward 94371840
    (.b t684 t685) (.b v606 v608) (.b v540 v541) (.b t427 (.b v483 t430))
     v439 (.b v549 t348) (.b v279 v282) (.b t215 v244)
     (.b v213 t184) (.b t149 t150) v124 t61)
    1283 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x50 : Data testX 96468992 := by
  refine piece (weave forward 96468992
    (.b t686 t687) (.b t571 (.b v609 v610)) (.b v542 v544) (.b t431 (.b v485 t434))
     v442 (.b v613 v396) (.b v283 t252) (.b v245 v247)
     (.b t185 v215) (.b t151 t152) v126 t62)
    1270 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x51 : Data testX 98566144 := by
  refine piece (weave forward 98566144
    (.b t688 t689) (.b (.b v611 v612) t580) (.b v545 v547) (.b t435 v489)
     v446 (.b v397 v400) (.b t253 v286) (.b v248 v253)
     v553 (.b t153 t154) v127 t63)
    1244 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

def xPage5 : Data testX 83886080 :=
  (fuse 8388608 (fuse 4194304 (fuse 2097152 x44 x45) (fuse 2097152 x46 x47)) (fuse 4194304 (fuse 2097152 x48 x49) (fuse 2097152 x50 x51)))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x52 : Data testX 100663296 := by
  refine piece (weave forward 100663296
    (.b t690 t691) (.b v615 v616) (.b v554 v555) (.b t439 (.b v497 t442))
     v449 (.b t359 v411) v293 (.b v262 v263)
     (.b t191 v222) (.b t155 v178) v131 t64)
    1231 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x53 : Data testX 102760448 := by
  refine piece (weave forward 102760448
    (.b t692 t693) (.b v617 v619) (.b v556 v557) (.b t443 (.b v500 t446))
     v453 (.b v414 t368) v296 (.b v264 v267)
     v223 v179 v132 t65)
    1216 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x54 : Data testX 104857600 := by
  refine piece (weave forward 104857600
    (.b t694 t695) (.b t591 (.b v620 v621)) (.b v558 v559) (.b t447 (.b v502 t450))
     v461 (.b (.b t369 v418) t372) v304 (.b v268 t236)
     v563 v184 v134 t66)
    1201 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x55 : Data testX 106954752 := by
  refine piece (weave forward 106954752
    (.b t696 t697) (.b v622 v623) (.b v564 v565) (.b t451 v505)
     v464 (.b v571 t376) v307 (.b t237 v271)
     (.b t199 (.b v229 t202)) (.b v185 t164) v135 t67)
    1183 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x56 : Data testX 109051904 := by
  refine piece (weave forward 109051904
    (.b t698 t699) (.b v624 t602) (.b v566 v567) (.b v513 t456)
     v467 (.b (.b t377 v424) t380) (.b v309 t274) (.b v275 t242)
     (.b t203 t204) (.b t165 t166) v138 t68)
    1175 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x57 : Data testX 111149056 := by
  refine piece (weave forward 111149056
    (.b t700 t701) (.b t603 v625) (.b v568 v569) (.b t457 v515)
     v471 (.b t381 v427) (.b t275 v312) (.b t243 v278)
     (.b (.b t205 v233) t208) (.b t167 t168) v139 t69)
    1149 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x58 : Data testX 113246208 := by
  refine piece (weave forward 113246208
    (.b t702 t703) (.b v626 t608) (.b v572 v573) (.b v517 t462)
     v473 (.b v437 t386) (.b v313 v316) (.b v279 t248)
     v580 (.b t169 t170) v141 t70)
    1148 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x59 : Data testX 115343360 := by
  refine piece (weave forward 115343360
    (.b t704 t705) (.b t609 v627) (.b v574 v575) (.b t463 v520)
     (.b t423 v480) (.b t387 (.b v440 t390)) (.b v317 v319) (.b t249 v283)
     v240 (.b t171 t172) v142 t71)
    1127 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

def xPage6 : Data testX 100663296 :=
  (fuse 8388608 (fuse 4194304 (fuse 2097152 x52 x53) (fuse 2097152 x54 x55)) (fuse 4194304 (fuse 2097152 x56 x57) (fuse 2097152 x58 x59)))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x60 : Data testX 117440512 := by
  refine piece (weave forward 117440512
    (.b t706 t707) (.b v628 t614) (.b v576 v577) (.b v526 t468)
     (.b v481 v483) (.b t391 v444) (.b v320 t288) (.b v285 t254)
     (.b v241 t216) (.b t173 t174) v148 t72)
    1116 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x61 : Data testX 119537664 := by
  refine piece (weave forward 119537664
    (.b t708 t709) (.b t615 v629) (.b v581 v582) (.b t469 v528)
     v484 (.b v445 t396) (.b t289 v326) (.b t255 t256)
     v588 (.b t175 t176) v149 t73)
    1104 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x62 : Data testX 121634816 := by
  refine piece (weave forward 121634816
    (.b t710 t711) (.b v630 t620) (.b v583 v584) (.b v531 t474)
     v487 (.b (.b t397 v448) t400) v330 (.b (.b t257 v292) t260)
     (.b v247 t222) (.b t177 v200) v151 t74)
    1094 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x63 : Data testX 123731968 := by
  refine piece (weave forward 123731968
    (.b t712 t713) (.b t621 v631) (.b v585 v586) (.b t475 v534)
     v489 (.b t401 v452) v334 (.b t261 v295)
     (.b t223 v253) v202 v152 t75)
    1066 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x64 : Data testX 125829120 := by
  refine piece (weave forward 125829120
    (.b t714 t715) (.b v632 t626) (.b v589 v590) (.b v540 t480)
     (.b t439 v497) (.b v459 t406) v344 (.b v302 t266)
     (.b v262 t228) v213 v161 t76)
    1075 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x65 : Data testX 127926272 := by
  refine piece (weave forward 127926272
    (.b t716 t717) (.b t627 v633) (.b v591 v592) (.b t481 v542)
     (.b v498 v500) (.b t407 (.b v462 t410)) v347 (.b t267 (.b v305 t270))
     (.b t229 v264) (.b v214 t186) v162 t77)
    1063 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x66 : Data testX 130023424 := by
  refine piece (weave forward 130023424
    (.b t718 t719) (.b v634 t632) (.b v593 v594) (.b v544 t486)
     v501 (.b t411 v465) (.b v348 t310) (.b t271 t272)
     v597 (.b t187 t188) v164 t78)
    1032 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x67 : Data testX 132120576 := by
  refine piece (weave forward 132120576
    (.b t720 t721) (.b t633 v635) (.b v598 v599) (.b t487 v547)
     v504 (.b v466 t416) (.b t311 v352) (.b t273 v310)
     (.b t235 v270) (.b t189 t190) v165 t79)
    1045 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

def xPage7 : Data testX 117440512 :=
  (fuse 8388608 (fuse 4194304 (fuse 2097152 x60 x61) (fuse 2097152 x62 x63)) (fuse 4194304 (fuse 2097152 x64 x65) (fuse 2097152 x66 x67)))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x68 : Data testX 134217728 := by
  refine piece (weave forward 134217728
    t722 (.b t636 t637) (.b v600 v601) (.b v554 t492)
     v505 (.b (.b t417 v470) t420) (.b v353 t316) (.b v312 t278)
     v271 (.b t191 t192) v168 t80)
    1021 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x69 : Data testX 136314880 := by
  refine piece (weave forward 136314880
    t723 (.b t638 t639) (.b v602 t560) (.b t493 v556)
     v513 (.b t421 t422) v522 (.b t279 v316)
     v275 (.b t193 t194) t146 t81)
    1016 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x70 : Data testX 138412032 := by
  refine piece (weave forward 138412032
    t724 (.b t640 t641) v604 (.b v557 t498)
     (.b v514 t458) (.b t423 t424) v361 (.b v317 t284)
     (.b v276 t244) (.b t195 t196) t147 t82)
    998 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x71 : Data testX 140509184 := by
  refine piece (weave forward 140509184
    t725 (.b t642 t643) (.b v605 v606) (.b t499 v559)
     (.b t459 t460) (.b (.b t425 v481) t428) (.b v362 t324) (.b t285 v320)
     (.b t245 t246) (.b t197 t198) v171 t83)
    1004 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x72 : Data testX 142606336 := by
  refine piece (weave forward 142606336
    t726 (.b t644 t645) v608 (.b v564 t504)
     (.b t461 v518) (.b t429 t430) (.b t325 v365) (.b v325 t290)
     (.b t247 v282) (.b t199 v229) t150 t84)
    975 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x73 : Data testX 144703488 := by
  refine piece (weave forward 144703488
    t727 (.b t646 t647) (.b t571 v609) (.b t505 v566)
     v520 (.b t431 t432) v369 (.b t291 t292)
     v283 v230 t151 t85)
    982 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x74 : Data testX 146800640 := by
  refine piece (weave forward 146800640
    t728 (.b t648 t649) (.b v610 v611) (.b v567 t510)
     v526 (.b (.b t433 v486) t436) (.b t331 v377) (.b (.b t293 v329) t296)
     v285 v232 v175 t86)
    964 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x75 : Data testX 148897792 := by
  refine piece (weave forward 148897792
    t729 (.b t650 t651) (.b v612 t580) (.b t511 v569)
     (.b v527 t470) (.b t437 t438) (.b v378 t336) (.b t297 v333)
     v286 (.b v233 t208) t154 t87)
    954 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

def xPage8 : Data testX 134217728 :=
  (fuse 8388608 (fuse 4194304 (fuse 2097152 x68 x69) (fuse 2097152 x70 x71)) (fuse 4194304 (fuse 2097152 x72 x73) (fuse 2097152 x74 x75)))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x76 : Data testX 150994944 := by
  refine piece (weave forward 150994944
    t730 (.b t652 t653) v615 (.b v572 t516)
     (.b t471 t472) (.b t439 t440) (.b t337 v382) (.b v342 t302)
     (.b v291 t258) (.b t209 t210) (.b t155 t156) t88)
    946 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x77 : Data testX 153092096 := by
  refine piece (weave forward 153092096
    t731 (.b t654 t655) (.b v616 v617) (.b t517 v574)
     (.b t473 v532) (.b (.b t441 v498) t444) v384 (.b t303 (.b v345 t306))
     (.b t259 v294) (.b t211 t212) (.b t157 t158) t89)
    941 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x78 : Data testX 155189248 := by
  refine piece (weave forward 155189248
    t732 (.b t656 t657) v619 (.b v575 t522)
     v534 (.b t445 t446) (.b v385 t344) (.b t307 t308)
     v295 (.b t213 t214) t159 t90)
    932 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x79 : Data testX 157286400 := by
  refine piece (weave forward 157286400
    t733 (.b t658 t659) (.b t591 v620) (.b t523 v577)
     v540 (.b t447 t448) v549 (.b t309 v349)
     v302 (.b t215 t216) t160 t91)
    928 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x80 : Data testX 159383552 := by
  refine piece (weave forward 159383552
    t734 (.b t660 t661) (.b v621 v622) (.b v581 t528)
     (.b v541 t482) (.b (.b t449 v503) t452) v391 (.b v352 t314)
     (.b v303 t268) (.b t217 t218) (.b t161 t162) t92)
    916 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x81 : Data testX 161480704 := by
  refine piece (weave forward 161480704
    t735 (.b t662 t663) v623 (.b t529 v583)
     (.b t483 t484) t453 (.b v392 t352) (.b t315 t316)
     (.b t269 v306) (.b t219 t220) (.b t163 t164) t93)
    908 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x82 : Data testX 163577856 := by
  refine piece (weave forward 163577856
    t736 (.b t664 t665) v624 (.b v584 t534)
     (.b t485 v545) t454 (.b t353 v397) (.b t317 t318)
     v309 (.b t221 v248) t165 t94)
    900 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x83 : Data testX 165675008 := by
  refine piece (weave forward 165675008
    t737 (.b t666 t667) (.b t602 t603) (.b t535 v586)
     v547 (.b t455 v514) v400 (.b t319 t320)
     v310 v253 v188 t95)
    890 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

def xPage9 : Data testX 150994944 :=
  (fuse 8388608 (fuse 4194304 (fuse 2097152 x76 x77) (fuse 2097152 x78 x79)) (fuse 4194304 (fuse 2097152 x80 x81) (fuse 2097152 x82 x83)))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x84 : Data testX 167772160 := by
  refine piece (weave forward 167772160
    t738 (.b t668 t669) v625 (.b v589 t540)
     v554 v515 (.b t359 v409) v596
     v312 v262 t168 t96)
    894 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x85 : Data testX 169869312 := by
  refine piece (weave forward 169869312
    t739 (.b t670 t671) v626 (.b t541 v591)
     (.b v555 t494) v517 (.b v410 t364) v364
     (.b v313 t280) (.b v263 t230) t169 t97)
    879 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x86 : Data testX 171966464 := by
  refine piece (weave forward 171966464
    t740 (.b t672 t673) (.b t608 t609) (.b v592 t546)
     (.b t495 t496) (.b v518 t464) (.b t365 v413) (.b v365 t328)
     (.b t281 t282) (.b t231 t232) v192 t98)
    876 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x87 : Data testX 174063616 := by
  refine piece (weave forward 174063616
    t741 (.b t674 t675) v627 (.b t547 v594)
     (.b t497 v558) t465 v417 (.b t329 t330)
     (.b t283 v319) (.b t233 t234) t172 t99)
    863 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x88 : Data testX 176160768 := by
  refine piece (weave forward 176160768
    t742 (.b t676 t677) v628 (.b v598 t552)
     v559 t466 (.b v418 t372) (.b t331 t332)
     v320 (.b t235 t236) t173 t100)
    853 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x89 : Data testX 178257920 := by
  refine piece (weave forward 178257920
    t743 (.b t678 t679) (.b t614 t615) (.b t553 v600)
     v564 (.b t467 v527) v571 (.b t333 v378)
     v325 (.b t237 t238) v195 t101)
    857 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x90 : Data testX 180355072 := by
  refine piece (weave forward 180355072
    t744 t680 v629 (.b v601 t558)
     (.b v565 t506) v528 v423 v381
     v326 (.b t239 t240) t176 t102)
    849 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x91 : Data testX 182452224 := by
  refine piece (weave forward 182452224
    t745 t681 v630 (.b t559 t560)
     (.b t507 t508) v531 v424 (.b v382 t340)
     (.b v328 t294) t241 (.b t177 t178) t103)
    836 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

def xPage10 : Data testX 167772160 :=
  (fuse 8388608 (fuse 4194304 (fuse 2097152 x84 x85) (fuse 2097152 x86 x87)) (fuse 4194304 (fuse 2097152 x88 x89) (fuse 2097152 x90 x91)))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x92 : Data testX 184549376 := by
  refine piece (weave forward 184549376
    t746 t682 (.b t620 t621) (.b t561 t562)
     (.b t509 v568) (.b v532 t476) v426 (.b t341 t342)
     (.b t295 v332) v276 (.b t179 t180) t104)
    833 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x93 : Data testX 186646528 := by
  refine piece (weave forward 186646528
    t747 t683 v631 (.b t563 v605)
     v569 t477 v427 (.b t343 t344)
     v333 v278 t181 t105)
    826 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x94 : Data testX 188743680 := by
  refine piece (weave forward 188743680
    t748 t684 v632 (.b v606 t568)
     v572 t478 v437 (.b t345 t346)
     v342 v279 t182 t106)
    826 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x95 : Data testX 190840832 := by
  refine piece (weave forward 190840832
    t749 t685 (.b t626 t627) (.b t569 t570)
     (.b v573 t518) (.b t479 v541) v438 (.b t347 t348)
     (.b v343 t304) v282 (.b t183 t184) t107)
    810 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x96 : Data testX 192937984 := by
  refine piece (weave forward 192937984
    t750 t686 v633 (.b t571 t572)
     (.b t519 t520) v542 v440 v613
     (.b t305 v346) t250 (.b t185 t186) t108)
    810 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x97 : Data testX 195035136 := by
  refine piece (weave forward 195035136
    t751 t687 v634 (.b t573 v610)
     (.b t521 v576) v544 v441 v396
     v348 (.b t251 t252) t187 t109)
    812 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x98 : Data testX 197132288 := by
  refine piece (weave forward 197132288
    t752 t688 (.b t632 t633) (.b v611 t578)
     v577 (.b v545 t488) v444 (.b v397 t356)
     v349 (.b t253 t254) v217 t110)
    785 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x99 : Data testX 199229440 := by
  refine piece (weave forward 199229440
    t753 t689 v635 (.b t579 t580)
     v581 t489 v445 (.b t357 t358)
     v352 t255 t190 t111)
    799 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

def xPage11 : Data testX 184549376 :=
  (fuse 8388608 (fuse 4194304 (fuse 2097152 x92 x93) (fuse 2097152 x94 x95)) (fuse 4194304 (fuse 2097152 x96 x97) (fuse 2097152 x98 x99)))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x100 : Data testX 201326592 := by
  refine piece (weave forward 201326592
    t754 t690 t636 (.b t581 t582)
     (.b v582 t530) t490 v447 (.b t359 t360)
     v353 v291 t191 t112)
    783 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x101 : Data testX 203423744 := by
  refine piece (weave forward 203423744
    t755 t691 (.b t637 t638) (.b t583 v616)
     (.b t531 t532) (.b t491 v555) v448 (.b t361 v410)
     v355 v292 v222 t113)
    786 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x102 : Data testX 205520896 := by
  refine piece (weave forward 205520896
    t756 t692 t639 (.b v617 t588)
     (.b t533 v585) v556 v451 v412
     v356 (.b v294 t262) t194 t114)
    780 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x103 : Data testX 207618048 := by
  refine piece (weave forward 207618048
    t757 t693 t640 (.b t589 t590)
     v586 v557 v452 (.b v413 t368)
     t320 t263 t195 t115)
    766 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x104 : Data testX 209715200 := by
  refine piece (weave forward 209715200
    t758 t694 (.b t641 t642) (.b t591 t592)
     v589 (.b v558 t500) v459 (.b t369 t370)
     (.b t321 t322) t264 v225 t116)
    775 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x105 : Data testX 211812352 := by
  refine piece (weave forward 211812352
    t759 t695 t643 (.b t593 v621)
     (.b v590 t542) t501 v460 (.b t371 t372)
     (.b t323 t324) (.b t265 v303) t198 t117)
    759 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x106 : Data testX 213909504 := by
  refine piece (weave forward 213909504
    t760 t696 t644 (.b v622 t598)
     (.b t543 t544) t502 v462 (.b t373 t374)
     (.b t325 t326) v305 (.b t199 t200) t118)
    762 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x107 : Data testX 216006656 := by
  refine piece (weave forward 216006656
    t761 t697 (.b t645 t646) t599
     (.b t545 v593) (.b t503 v565) v463 (.b t375 t376)
     (.b t327 v368) v306 (.b t201 t202) t119)
    750 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

def xPage12 : Data testX 201326592 :=
  (fuse 8388608 (fuse 4194304 (fuse 2097152 x100 x101) (fuse 2097152 x102 x103)) (fuse 4194304 (fuse 2097152 x104 x105) (fuse 2097152 x106 x107)))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x108 : Data testX 218103808 := by
  refine piece (weave forward 218103808
    t762 t698 t647 t600
     v594 v566 v465 (.b t377 t378)
     t330 t272 t203 t120)
    744 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x109 : Data testX 220200960 := by
  refine piece (weave forward 220200960
    t763 t699 t648 (.b t601 t602)
     v598 v567 v466 (.b t379 t380)
     t331 (.b t273 t274) t204 t121)
    742 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x110 : Data testX 222298112 := by
  refine piece (weave forward 222298112
    t764 t700 (.b t649 t650) (.b t603 t604)
     (.b v599 t554) (.b v568 t512) v469 (.b t381 t382)
     (.b v377 t334) (.b t275 t276) (.b t205 t206) t122)
    733 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x111 : Data testX 224395264 := by
  refine piece (weave forward 224395264
    t765 t701 t651 t605
     (.b t555 t556) t513 v470 t383
     (.b t335 t336) t277 (.b t207 t208) t123)
    742 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x112 : Data testX 226492416 := by
  refine piece (weave forward 226492416
    t766 t702 t652 t606
     (.b t557 v602) t514 v472 t384
     (.b t337 t338) v313 t209 t124)
    728 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x113 : Data testX 228589568 := by
  refine piece (weave forward 228589568
    t767 t703 (.b t653 t654) (.b t607 t608)
     t560 (.b t515 v573) t422 (.b t385 t386)
     (.b t339 t340) v316 v238 t125)
    724 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x114 : Data testX 230686720 := by
  refine piece (weave forward 230686720
    t768 t704 t655 (.b t609 t610)
     t561 v574 t423 (.b t387 t388)
     t341 v317 t212 t126)
    717 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x115 : Data testX 232783872 := by
  refine piece (weave forward 232783872
    t769 t705 t656 t611
     (.b v603 t564) v575 v480 (.b t389 t390)
     v385 v319 t213 t127)
    719 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

def xPage13 : Data testX 218103808 :=
  (fuse 8388608 (fuse 4194304 (fuse 2097152 x108 x109) (fuse 2097152 x110 x111)) (fuse 4194304 (fuse 2097152 x112 x113) (fuse 2097152 x114 x115)))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def x116 : Data testX 234881024 := by
  refine piece (weave forward 234881024
    t770 t706 (.b t657 t658) t612
     (.b t565 t566) (.b v576 t524) v481 (.b t391 t392)
     v388 t286 v241 t128)
    715 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

end S37

namespace S37

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def y16 : Data testY 33554432 := by
  refine piece (weave backward 33554432
    v548 v551 v552 (.b (.b t215 v250) v253)
     (.b v213 (.b v216 v553)) v190 v256 v339
     v99 v259 v60 t31)
    2553 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def y17 : Data testY 35651584 := by
  refine piece (weave backward 35651584
    v536 v537 v538 (.b v234 (.b v239 (.b v240 t214)))
     (.b v539 v203) v181 (.b v121 v123) (.b v104 v300)
     v86 (.b v69 t60) v49 t30)
    2658 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def y18 : Data testY 37748736 := by
  refine piece (weave backward 37748736
    v521 v523 v524 (.b (.b (.b t193 v223) v227) v231)
     (.b v525 (.b v193 t172)) (.b v169 v173) (.b v111 v118) (.b (.b t81 v101) v103)
     v82 (.b t55 v68) v47 t29)
    2784 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def y19 : Data testY 39845888 := by
  refine piece (weave backward 39845888
    v507 v510 v274 (.b v221 t192)
     (.b v511 v512) (.b v167 v168) (.b v109 v110) (.b v99 t80)
     v79 (.b v64 t54) v46 t28)
    2927 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def y20 : Data testY 41943040 := by
  refine piece (weave backward 41943040
    v491 v493 v495 (.b (.b t171 v196) v203)
     (.b (.b t147 v173) v496) (.b v142 v154) (.b v101 v105) (.b t71 v86)
     v73 (.b t49 v62) v43 t27)
    3078 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def y21 : Data testY 44040192 := by
  refine piece (weave backward 44040192
    v475 v476 v478 (.b v190 (.b v191 t170))
     (.b v167 v479) (.b v136 (.b v140 v141)) (.b v99 v100) (.b v78 (.b v80 t70))
     v70 (.b v60 t48) v42 t26)
    3260 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def y22 : Data testY 46137344 := by
  refine piece (weave backward 46137344
    v454 v455 v456 (.b v457 v181)
     v458 (.b v256 v133) (.b v81 v86) (.b v259 v77)
     v66 (.b t43 v49) v40 t25)
    3473 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def y23 : Data testY 48234496 := by
  refine piece (weave backward 48234496
    v431 v433 v434 v435
     v436 v206 (.b v79 v80) v209
     v63 (.b v46 t42) v39 t24)
    3723 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

def yPage2 : Data testY 33554432 :=
  (fuse 8388608 (fuse 4194304 (fuse 2097152 y16 y17) (fuse 2097152 y18 y19)) (fuse 4194304 (fuse 2097152 y20 y21) (fuse 2097152 y22 y23)))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def y24 : Data testY 50331648 := by
  refine piece (weave backward 50331648
    v402 v404 v405 v407
     v408 (.b v104 v113) (.b v69 v73) (.b t51 v66)
     v156 (.b t37 v43) v89 v53)
    4022 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def y25 : Data testY 52428800 := by
  refine piece (weave backward 52428800
    v371 v373 v374 v375
     v376 (.b v99 (.b v102 v103)) (.b v66 v68) (.b v60 (.b v61 t50))
     v48 (.b v40 t36) v30 t21)
    4400 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def y26 : Data testY 54525952 := by
  refine piece (weave backward 54525952
    v336 v204 v338 v340
     v341 (.b (.b v78 v82) v86) (.b v60 v63) (.b (.b t41 v47) v49)
     v44 (.b t31 v39) v28 t20)
    4880 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def y27 : Data testY 56623104 := by
  refine piece (weave backward 56623104
    v298 v183 v299 v301
     v87 (.b v74 v77) v50 (.b v44 t40)
     v41 v31 v27 t19)
    5527 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def y28 : Data testY 58720256 := by
  refine piece (weave backward 58720256
    v255 v258 v115 v260
     v261 (.b v60 v67) (.b v40 v44) (.b t31 v41)
     v90 (.b t25 v28) v93 (.b t17 t18))
    6453 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def y29 : Data testY 60817408 := by
  refine piece (weave backward 60817408
    v205 v207 v208 v211
     v212 (.b v44 v50) (.b v90 v39) (.b v28 v31)
     v29 (.b v93 t24) (.b t19 t20) (.b t15 t16))
    7939 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def y30 : Data testY 62914560 := by
  refine piece (weave backward 62914560
    v155 v88 v159 v52
     v160 v92 v94 v55
     (.b t19 v54) v57 v96 v59)
    10924 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def y31 : Data testY 65011712 := by
  refine piece (weave backward 65011712
    v88 v52 v92 v33
     v94 v55 v57 v34
     v96 v36 v59 v38)
    8223 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def y32 : Data testY 66060288 := by
  refine piece (weave backward 66060288
    v52 v33 v55 v21
     v57 v34 v36 v12
     v59 v24 v38 v26)
    6141 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def y33 : Data testY 66584576 := by
  refine piece (weave backward 66584576
    v33 v21 v34 v22
     v36 v12 v24 v9
     v38 v25 v26 v1)
    4545 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def y34 : Data testY 66846720 := by
  refine piece (weave backward 66846720
    v21 v22 v12 (.b v8 v10)
     v24 v9 v25 (.b t5 v4)
     v26 (.b t3 v3) v1 t1)
    3334 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
def y35 : Data testY 66977792 := by
  refine piece (weave backward 66977792
    v15 v16 v17 (.b v6 v7)
     (.b v6 t8) v6 (.b v2 v3) (.b v2 t4)
     v2 (.b v0 t2) v0 t0)
    7992 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

def yPage3 : Data testY 50331648 :=
  (fuse 12582912 (fuse 6291456 (fuse 2097152 y24 (fuse 2097152 y25 y26)) (fuse 2097152 y27 (fuse 2097152 y28 y29))) (fuse 3670016 (fuse 2097152 y30 (fuse 1048576 y31 y32)) (fuse 262144 y33 (fuse 131072 y34 y35))))


end S37

namespace S37

/-- A short run of direct witnesses. The remainder gives the next gap
and the quotient gives the offset of the current second operand.
Every decoded pair goes through the same arithmetic check. -/
def runPoints (base g b : ℕ) : ℕ → ℕ → Tape
  | 0, _ => .nil
  | n+1, t =>
    let w := Nat.mod t b
    .pair (Nat.mod w g) (.point (Nat.add base (Nat.div w g)))
      (runPoints base g b n (Nat.div t b))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 6000000 in
def e0 : Data extra 67108864 := by
  refine piece
    .nil 0 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 6000000 in
def e1 : Data extra 83886080 := by
  refine piece
    .nil 0 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 6000000 in
def e2 : Data extra 100663296 := by
  refine piece
    .nil 0 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 6000000 in
def e3 : Data extra 117440512 := by
  refine piece
    .nil 0 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 6000000 in
def e4 : Data extra 134217728 := by
  refine piece
    (.pair 606564 .nil (.pair 10046538 (.pair 8357318 (.pair 5549544 (.point 39237696)
    (.point 34571875))
    (.pair 1632460 (runPoints 33604725 219255 47183294277045 6 79483993860737306089730426036941882668630125810156796032529097744500)
    (.point 36830170)))
    (.pair 4221092 (.pair 2000904 (.point 37588785)
    (.point 37361961))
    (.pair 325000 (.point 71842221)
    (runPoints 35787640 757225 5211488993200 3 13342941813745506477487799))))) 15 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 6000000 in
def e5 : Data extra 150994944 := by
  refine piece
    (.pair 106642 .nil (.pair 9191460 (.pair 3889308 (.pair 1691158 (.point 36100064)
    (.pair 626978 (.point 37578125)
    (runPoints 34208811 539899 6348774921810 6 43391487986017301211958562799585516541948671613557371915639412984064362154628)))
    (.pair 2823196 (.pair 1161712 (runPoints 33626747 483223 15010223162675 5 366318691817890078465247417176310624078062599652970597816886304031)
    (runPoints 34474930 228949 9369527878767 8 217732593661629314469236846638067258269502731754458269695098915668560034081028984875514595305473596288))
    (.pair 802296 (runPoints 34171875 200321 6458211820115 6 18275277944888783703391043167417859645970193725663785113506592822167861367425)
    (runPoints 34193341 430265 6568440549275 6 2658857327949646478847278668463104883575447528383498893029064164))))
    (.pair 2847048 (.pair 1329438 (runPoints 34000561 490153 14932158724993 7 1136824127030203788873680526026431281025129300751669134493058485712341428136475328485281311)
    (.pair 587328 (.point 106528136)
    (runPoints 35388339 207773 12522595686199 8 604720739789757822788130211779333178596278915307324734240732263015465682202018777652068636039720316626574)))
    (.pair 2882772 (.pair 1152976 (runPoints 33713771 230311 6375329763845 11 23553715205061642852621901985240455233911646509571407948352839103929402125389688689961848543440835012322493260174422259503439723196683550649)
    (runPoints 34514375 396259 18636104754749 9 271141676858056281262642510321734344092550842767432251462754685639486285243280366979040018715496604337914434114796033306))
    (.pair 1735510 (runPoints 33605209 293651 17599881065888 10 2077644477380269227208525099784805957015195142241137768376272334055033319975905169291603065578744733644870170203442521741143445721300)
    (.point 39866112)))))) 80 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 6000000 in
def e6 : Data extra 167772160 := by
  refine piece
    (.pair 145590 .nil (.pair 8092872 (.pair 4386436 (.pair 2257822 (.pair 1245900 (runPoints 34757541 321503 14597391360279 7 141229932846140959200199723868431528110055496868975238826817322799127320215743359154927892771)
    (runPoints 33601095 298569 21303471999618 7 36054583751534897495071034459804045743048529541057077265584615668693262370124236108436729564))
    (.pair 1086272 (runPoints 36273622 176891 6757232485289 21 129084763494589302653029815469516750956418958820440353350055271190719597827836174861752736922571735992442975222538158880771056898672707865732853780879134430320837372403896484275757338320673018950043527258373186396746816709899052013523608005533915534586423669651330851129)
    (runPoints 35194250 168040 25258227672200 21 282137193532155481126383174288320017803302617356549061190436852321554370005249457464708900331851798269582483880927740761479986773028848611371528837304910923186543883353424249275375203315704950970075677750346679031156517917028836811868250490889007460431612387196686746711705427535728)))
    (.pair 1325514 (.pair 1220814 (runPoints 34768019 303913 11520614566191 10 41186649093793515514342094344355802162741765886104194194180910566722388135646132869718431253672562955260962610247925420031677834641)
    (.point 34730575))
    (.pair 1283144 (runPoints 33922525 230109 9061851655428 15 4322358364403773439964170280912497513897379880278260699549867550575163071721736226368563397968507777848433541359446960191458596362123794800480809635952119374957736489593229714252509518681491018)
    (runPoints 35592271 290887 18028052854406 14 4499194278804786991600598561564523139468149952898753242553688273372948054216862662143290520027120846884276026797344619389405860184994072537601924972630480737399343990450152))))
    (.pair 4276588 (.pair 2279898 (.pair 1202772 (runPoints 33866105 117919 10114445741799 21 1269941933643334310026813717709626088468791489579071105357637595074841941086983327179004146484352428986895579267207368415078569973748956524012523868489543526706351242705629015771145901788195048332862062553918635086679908178642204617445872166616003461473666340914438211601314)
    (runPoints 33589647 216637 47288440301236 24 1224898900997197662104761827770305333397350514095836838392784798769339635172173066377054591726094885039442387757943527698031558949104208939069928775304501777624740468397122349952573680623184109615293429693144299009512975545189479207294898427907635487197184757989720551762090289312103629204969602051173151791261394266728787143220))
    (.pair 1023706 (runPoints 33766875 146323 41922271261323 27 63974912510348121640892974231767748851483407518935270584856952680079141673543918002223114562237923002844178609490904778649511817857146603105209325211629803197829122811482433720163691281038613391240117742034977038975434216804003646060724327336310152826427030066413014332209146207062074923776917337561645693250373155548603598764405585989197370387028102053698660767351177)
    (runPoints 34048399 123637 8738814862599 25 8088173269868135459762792802255497966718930746747262028951383213991392620257963184010649130765058750052736472345505116560422867198550582428225285805494954488977784240145514007437728376077087721436104409521998248655869090753958962705734898739421200406532079256951502604805890215076964142962157852794819882723314571392652931)))
    (.pair 2199374 (.pair 1154684 (runPoints 35364050 219481 9125868757591 21 44051957283917022435958576882001714850694496353259644436586423508588961838599868430231553192741755837696430974165379540349649749690120728883678696973754348595595322499204958990322116163082908521679679505784568356253460118623141433579887825069297294658321938166697678656034)
    (runPoints 34032640 128243 2963844620123 21 4555834514124605715221236109703515896765067211285196921088456014795466785033051725751842815450879858513759028999273052826398990484061307121715580512049493315986865718842806186070179999377445057534179459259356249691216188290795992289744313717631762084987352481382))
    (.pair 1069216 (runPoints 34262272 110025 10663742817225 24 1076722420281574504082250136775688047278625748359846974410492736707107099376566386021231956073586709784407840782511830136684212399772646217303756467000049155960697392018447054754298560930760114581761393240616000944052246461828947084249695918667470355241658479642960524247825762242494811520618328191236846781743487)
    (runPoints 33633873 95145 8414902479705 30 1240022593638153197014801281268524253757220535221855274428846089680954054023426363326621149212255342261415815938670784550732099234828824043790615798508243587570789957420576880705140471298605466650372001059156629776396120847202223908172961871104260963873221435667041312861816420483029862884045107822069807149777272759865115655782897849400517646013261440937847417548585952610805620805473706)))))) 289 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 6000000 in
def e7 : Data extra 184549376 := by
  refine piece
    (.pair 23780 .nil (.pair 8878936 (.pair 4256118 (.pair 2103580 (.pair 1016488 (runPoints 34693120 127395 13699434701475 27 31943333763877085828051440083096769307944948161154932726599847632985483342029834832113409376268453771219451475812078472370771867290634482683473623447142065420453272809192673861590341501219264704390112249058091432821082304617321046929938303161927804482333755974922375885131941213935891661205622546825750331439432844023119991748355354328529307732010649499)
    (runPoints 33819016 186059 12760109488115 34 8935473962598076071314774320596489858350365594940202166768332330027449896177360019606363834304929694299263280101393866105014724170332527301520334185643501582434462405841992015408180942373967134934338266762794075624308531393691891676517905554513860569325791390301794113563627576833602596597731618638646263681520103659672815711833152253793820860165238459361145165933510698366561005382967583467406172305001989066041358402874858255580642487085140792))
    (.pair 1079558 (runPoints 34306272 95587 6843640065323 29 75775369079060579625504575510054582134194777749222449018360166803574899840560668871158186899970810400176892630987783829997784224336967174736135811501691151844775532266886690970395664357789015812658263231779031262882595870568225001799675551168182789446506693287678199573268091545851456100104429177132512554766197936860596105420395808093452677212681100167894082210536449094)
    (runPoints 35971252 106917 10120292036781 38 78347837781924293126295391618420939520344767911086425501297672687512760510487714733452823289752197208761986893930961206531583494056096001810642779790310782216475942922285621212486493686082737963547290954651574050039643313044800895136197050234111300101668936623036941299800891183855821812061063111330312761315396099149474162694918353256650991480245679718483365499424474249101978926083346422770891281182276050989068869540046927695077303345392097422128819098197701670292666684340289211286303691258)))
    (.pair 2059822 (.pair 1017832 (runPoints 34024250 86503 14734158236546 40 9335275458018845923413798867185023599878904223509798599552868407183556926784371917207003859519161658509268373938801948452575076662043927408903816394101780347994481225510636069318616479281755291424669196160288381086689619603520249437259486935473265103334574545394303793519309265780925582395354099903083516398937263301001431423358358330928507303496829512876482393285169889498010523604167917667726972743521534627935078162114389278114274341408420243251668689031929507449359724627089110212904715386012830014291010339408499791181377)
    (runPoints 35958637 75311 11170774893356 39 16147637040949530130662383411916208120802511224742403679759034468743440465430569248752802874519075286294203420466728609162351101609947417341169742810725376887175375482583083191635423623794453910759309633584416570956713325833559247245962754120101030062317896714331188721327117832098873664353818231010740617317688386746927350181174022018797704226685020752646184329482782340748627495803873586608123655271819814648345768044270924635622847617192994880067997135387517590759510190413825017032756662675402373094151978))
    (.pair 858306 (runPoints 34765200 109047 6739957674681 40 49769226220196914527736831690484943457851708864973145042416649961741537876298097790349571391634109692959057791507069649543683799194703004772131301893554239732768798499685342732847568237925314783437186729137074395378868961802724344755535667850885788455586623070936421930319645616365595274859957912389222751959077415046068636821542397892189102824790180765102182735492119640666143592025081146108821083744866545760740282650195279607433279466169859315996995533305517141245924964693754931863600800875933818588946053151)
    (.pair 837624 (runPoints 33658963 111301 31029178728063 30 6637372402616428131927421651043173625536455632718837586390245921219950452580181864481096903625984948913228838335898301570588546362656133800229398453399193820291219719865592936858297231266417053621960574776579591155457834482658823646866058082713822060867043148525978841405011020558230537447182872924424256466749348265359185556314999136088131022726627633637773887465002301957591882376901583175294195142045)
    (runPoints 33567695 55291 8327726175046 40 220363338324012035822610102907665646647389066612810299566277246038433106419309530907448187868574446423297582250589062241526010763420614893031642254131571159724547057924140916570777956111741119053673669796813921375977900784160302690598446829092035783078985390723646725847236435340013755760258579267005208796297510782920030791047083859748693018238604177046033022308583102432743590100338870850816224520193200765739929643617538232206967349385954841680804183325227430732453904967689031065963326979181847247009274280189749)))))
    (.pair 4149314 (.pair 2086980 (.pair 1060304 (runPoints 33571125 76605 18839015757105 39 171217332817617536210858252434790073352594271290779150295098068755869914618271743683303283481987461392994859635327708044830476844642660537601453163818505244737733506969085401467668906702427874496768453877092063656896125851526072852353923918836891276718449412151397443127135368445630774851723947033291202627222716391261166410910112688889241448216906081526454283876096726063519435512011927970170773214466170035458882099654401069309711179145622293274191878896471506869173769164264883962805976699291209283523840484691419)
    (runPoints 34140625 73055 21615822934035 40 35200564968535207796400413243020407282725159586284539915870353447037114179273288000862521307255237710922412643650397053370307919861592033103969568150344324484615102049589159656814893371900035660064231282928268171788004391175047597841277783713448703132511693980157089001943235202604054765731672526210447987531126771412473490027509301937499966738378909810027696872257167487641019664503078160188889581845175653768795934811007113109464305390326933694038193545444143810118324608088082189595181545895374520917301551331403141046447076992925))
    (.pair 680634 (runPoints 33816224 61279 3723004480699 40 6896723011850819339303393336099185592306001910013426889082263629800425870016229116595616492428223641436207850593435273281120397991032875470652089230177377997066462626295496407269510068598357677336046756676405716790775475596214470379743724167036460624610791419956326094753970852022536621787408250094073696400702307235402775606161747834507216929790554141986294934260571667659040820477665210546119950763709233629350208073408575367049261523395900562490204849315135083320765110465584832223064585172613604703)
    (.pair 776490 (runPoints 33997824 71995 11236047408740 40 1641789821181861827153456484570530086312067488256298849395369539498239245486758399508658133128047723847219718699231426280911365402003324656986065175840291094482630227352007866947157087849647353952154538899647391513406096660758531114905062532894528149426110575984276883118296664525600695835276941402316133798859511481938207359061902575872385242073383795948835242970930703544796834386918858971991517357871680376080009625767929959071015552564349124577535355933980800308378700689218271789574675008123296267355890466770253423)
    (runPoints 33779187 83875 23763095279000 40 422403949900355091418637260474550198657276902159128063251295429284358095294855905248625681205765560450233803233034871689386366204908361216874059389626502195222969623717028737025915084085503812658397182988232862637337663776207140078451865378148762816148671821668016029487201695722428347965410831152119489085501592741963214368649281882896655128198677439777737182813824282322933475787492360935240115497075412766477174833760011040689124117938619496762890819560539364168175925312232151552522559968410420412994958662923896446812047870318078))))
    (.pair 1142178 (.pair 432598 (runPoints 33993336 39545 3210952487985 40 125385121863868275452754007653906065124064684305488987563213658556537871960970825439924032500661117652657947525569028337944488119640576390783472613158876558550759653658788387294898000222775769907140224003655435915975552936065703427078133908734909131478123520598790157054263204241390634473520686394689942644684196643689356972375255684726945781461811893281446076533823121351177888920267676975878115599869700191433624666314875682296212344543294162374359480142050616962329628744405040489726358311897764795)
    (runPoints 33576751 95227 9867502587723 40 580927199761547763111745866933551951355808722046174171181664019079118615035923270173545367954181634367915643855319350625792688726844431210891731364587164216288588400531681669336375800718972657559371611824652223006523962563332435035296335439657381565389932477480766299776462864101617357567348882992142105430333742722549068444287690524422272545625112503529239611411043405916553153479708805788946751845844670404071556104194381311502210912936649679304549850559635331330689483604847145568505306337420563931220849401675390250))
    (.pair 879952 (runPoints 33582939 113127 20478454865505 40 22286135612781652724959464102822825473110747805944778242564316959638425778136014559465082086437240176853850783941083801974476432699445171457156778095242543947924117006163824425355880778151731146763286725928005312801624505555813722027745663672644659635118914629222529448980600905711148167633727786421303842984320137760849706233972550446943239626675091119613805261836112079987020609068042070387723984934079709562765553446550464085004925640422235727280345667513121603956042926236478110777081172110777727067136728778680701873724313901710)
    (.pair 724866 (runPoints 33806080 61965 4082427454140 40 149793049198038389547637859772466088912582345817396864466887317717358398895584181032322495500101449072842574759933561906823017073244252919280636895362005089252910426573079210280325374408873465515302325774842234506573684736314777221568884543958136743847513873736176785588709198638246186094341904172615676662686631758775722410592383134707963951725338088975708859508545565870089152819982642943734435634922708072346313263737765147680294472823121182344944303734105284278759110353480775577287831915753593144171)
    (runPoints 33560703 85741 9407321606490 40 7801915526976288722119377360920503517185334333896555464259016694777976873681126546917914270898308356619924994377895635986083751495781809922876957644265511770342670575937154800706470471152445388948085284201538349906354654878780174756741015414633257514986515201845373886881108160324314584108347700065984573600043163255914415665633470625455262432674249547458053764619601864324897788261177255001891429205757869980847460080804848687083077680498858656825602748519291177674558674085295286604645612607800736424511808750375990))))))) 716 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 6000000 in
def e8 : Data extra 201326592 := by
  refine piece
    (.pair 5524 .nil (.pair 9441000 (.pair 5044284 (.pair 2808546 (.pair 1001160 (.pair 542886 (runPoints 33799500 47755 7767070046110 37 31835474580854407252254853596282193111010458492007286287944320767979361384323868464037329594771310202189943331115131257955844481702743439354216640217928158907269637209975240976521447590362758667435530154215516942638581623077670243623896458636468771265764878815123917195969897980743497539977344459709075575977545198126683627088085762137298651241663008218396067037621028201406855390973346445523607462787247697788976349697233952618027323097584136159115710871237158091178928880971)
    (runPoints 33554432 46273 9961359642462 37 7344782865989600132812392295065360754330026669194065771625371780993308128391235535656315746303239881865317197656735284584984257115205492174792924268033133116703544523660456240355970074714200289052492301075688354823891571372063557851348680922630283080879011891663656175602776944905582285687395402537727927198756849389087812181604068416733789299279395204941696516077893975597056879492455787707369027302805653278437300071330716179545674098731734462486891604585674388466303868858319421))
    (.pair 623644 (runPoints 33982983 65009 4718440787123 40 118455664857614385968868508841767923515215586188069975078886181042115059609676718410802136980711249361073669787516769450366011814502334344189056691227924298038133829717267358747863043878061586047313422180759792853746904572791511664330709728112178631631478690172959783572007579422366415546334477741233130306529664344988740868720106953593338230040055593659984626143436019013675001574769923660954732394060348763550473059015563257701146095146362098863237305052233886235771785608741233116716700615461260770598958)
    (.pair 476036 (runPoints 33743385 50577 8739411140706 35 78780084190817168283841645259548625346148300367401355784082964674332095500208144250188298452996780162080651429060214095364410286466983902734805706854149091170242814738290432930672153985811791297824347365431228142610568560136623443681422151849508341677776638173042910000478545132894797696080326597575907179023420859530172091892505803032627951637132164677671199707277346882359768176038580346637976479576082382427543334490207564821615337915049448209452426)
    (runPoints 34890625 66215 9863063535660 40 59924911549035119497195297173626790508969000412642398159986377947704537757620669206025834120534324034619406360955852063143284575707438012899295890803656329128234669983861650908513058329808750461053084604151407589776052521569961414328789119932398264467769006590451980075254463391707469427388185040525257311164062092218289150451992796353252218587614385546942415373452067094772013304050102491971244150487569781425383383821431690387126093779680534518904564863210043998387863019037420179087251717071673867004355850134877625))))
    (.pair 1163052 (.pair 807118 (runPoints 33563440 57241 8873789516701 40 73361007615620081791488385621800255546317403541405234333966857033062850128824475904165470864569014018276558848583761638237728520472917455544708236194027972081713824147728406716022097988943897427884933492735233066877061146011677745062287955438082712236492230350154391327466740891449530922222225290963619318307222880858243226550508462999745420579870818885574634151067862428010594351282880194252038398470078604503028259074516500990109423126766770549201416855585743755698069410328575988781143329671086955677922662591342912)
    (runPoints 33593938 29595 1651086345960 39 27042910059337047930293032497649118203940561723509731372891890405154011738773539822577004703849439858407740240968806877373603954861421587574704697903363676090682111312819021747064340873684212187734283221801055942491578791532267041439637469908482577313871596927165795618221168294949680687330966173810769134198193935734576317587605491040417935693745697654609158898547765405327797270746235675144076304628798692850273748813403740275481499498864477678947023831003960745553374062226))
    (.pair 416728 (runPoints 33774125 27623 2190625082101 38 690719456499605237379538994301619446441644730872471903213658958326249354162515059050705796972410259143734870196851404472920530637728379319590752726895701840730721983710941483972249039307597483301873253334893247092668690665449777555283395650375422057486483774188678705628816841686064034708137329612375579761987857697723796591228857926795353721190789606048053807523265806627195377287736436180108298225020234428404463274807212576288317883991469270891283449347925573638346)
    (.pair 324578 (runPoints 34003476 30346 4987816557442 37 19076788133549436672326757675968069733471228723147838698335632103063465156378564748247281918144275796095372720178930438666521307698288223770300251528316612167099806609207315461449609415059494049754654217939755000169745947970778427077135891030472933079622590271321903836288735606195231198177497499542128979646214823297897184185014044245329005196143689081407725451395324868122493540605080107201322149661188282166797067235472064732520387845657236296111586380693031113594946)
    (runPoints 33984375 51009 2761444494753 34 202343574152955183941579611386893108462255088528900416111899974629509711550962739353187648878510042882954147912813660142822508892837858773100207577214724459603725559774170473854250004243516234899211096895766399018179121542485315532937970741926557586664503337371847218373597136917239256401546713855774935048295337508550273040098621810635076437315768144099014021602142724524105174272318994971415975501298972312103483041767389)))))
    (.pair 2237776 (.pair 849640 (.pair 457390 (runPoints 34514375 60357 11328933212322 39 8492065148984682852763836489914308806634346288853373615544887799570242237503398678596823166604903442649764029446135999023964332373125120551395084467674282899323964231563703755848464847664608233030399193513195954567184001629018774019318601871884999672787861123365586281626456585207704554971751920813686723238669114545517559117687442259643285147842763079556302740425296978159234542317285722624170597439481579621023215307409195950770570018795712017797394676863379746956457206929507538095429876278246088674450567)
    (runPoints 34281225 52753 23271241235899 38 2205335332789430824184096140198455877991040300112545150764095742259116608459273376375809647475610965427600909652451333153264577524458127002844118673970302432129804419826045473710254563002975560075991504013817929559584929525068760710244897851759338419714389462213564083020272191414829612118650467841760336923998675918958841938570054225362285397367160116254878548073260398486638992711144852540888309759538454223066184644636825416667688955431195552777403741695651375578780290725018848433781756041399618670529269))
    (.pair 457184 (runPoints 33560703 33841 1795394525666 40 1420082224980330146084268281171449646014977426034695310081466195148821005166842251705928810674005199708595919831664175409148337617228322576785489192867705413119908169397197553274507535519725895361568119286911092427241619837623811637571937293442044390432340775955115544664359037030173329902372532462887872260979598135776466925288028073608585709315275175966319022063888794758915231981125946223156267958587322301524769060625325409896629802430082297941532104152509783564287836584123)
    (.pair 443640 (runPoints 34165625 37573 13179734865323 40 62985425862265407981353058474574305447196603145897506910497458804977097787322402522218858794903659672186818268778316659163331151424652492340421218807684863211357948671634289966177428146119242589877979334474010646401087157999885779229516391793507251306900173974026742248671498855847762515667904293585350865331922117586040144793185503595920269979706756255374670383374824064058513940515010199171563816930663534503042870476894573327718249664548039780675270470798573088297224167398238611643875486376385869809489918511075220775981)
    (runPoints 33559515 55563 2770643660952 40 178884321346870609369660629435562416166500825952050613293349968251781549403290550378151719857200232389331590453201198101604442451778856781075201367867420099256098459491624334246482385997662582120533079448600333968025686867188720638992876553893444838033220053264149909066125000625285326262136063226801906639201937629686811067567735192925248832884988913730574686113574742501484710841957142577224045844252739093237577076307489980084763616869608824474577535595473550293042981108163320451547694244381307))))
    (.pair 906654 (.pair 443016 (runPoints 33919641 37901 7240936816601 40 1791666333640230097342630241548728069432492875920546908455410413915154599875935342125289664965540182894597833531832046055656874680056693254988181967131600720530964905755050167244136057219930840002861756551529475821617432769122513409491068947875237276783384933989474132757294819206393471977669048074501995097135408575880787170441596711640400864086941271279180625308705483745939894059098567166502044949022131864633220116967836665916548150073355775931583729781308469315799496117050387499073442109006824596035337982450)
    (runPoints 33604920 45747 2958793861257 40 4636987283569534213783371462401343287071655707261544889875236406953559543158822851900461741649850028418807829097239254765515131143342532595462714499178425881191272735272927166169852082903378131649571448200089155913449322454066176245207772003818893665806386978913942982520840803857294043145927570799929959442546017459086614009863155163439300682873230942545825933625786708531940521397932709737398775073354327652090993674860667680381163881414947788046524829078398840556759596783810322352901518563157050))
    (.pair 367304 (runPoints 33586454 28891 3726935301952 40 40723568636003893767164523477841756475826540368936940797349316387224923178997302381916805925657742882589170470770281382416464774803577997776688931298272587913018463244292802261392034417935301940932126748253540873527046013206865572430079007650670859853691062156226206946636015899736630524454049076971465509285007584699684316516810465993191553263293673416728830642504289550966700179141383255739558816783800791870089515521922726058827757354158835762311808702722371097735511714893071000313507073096359093498)
    (.pair 516298 (runPoints 33922525 36769 6767528590320 40 324938212878524672990232037644557568176409178983871950859017412423815625555857127525719777977106006944040956988396177754363676535933876332352589535887724056223354168768401103690725873935243217097862348747487669528816662055575049010145613440137883117348841449347990473260460475702002798059260988495580903192273099783647137658141063066686750210720212082640559986755386446623710399547906873043595058922247763527120973030144044842078062011097308163720063822928805453252039446281197427716483635192185791017722247282290)
    (runPoints 33560703 30235 10083197409115 40 624607290026479908317513301062717642755108210654252241039746653308722391254830881188367361753129812795199159905283968382900600771153988287758263747309545818408098006123313511461096981322521938640011116307784406285182943484217280183592044447993404713768733063057348182861970540466299061672455748504378720427180733463699055186683814113185387227104556003527476009613020427068416983844122658741493007567828244795750522657837841436884887130913231518006582455420274118549327778039536856225674040506349329450647859222868875753))))))
    (.pair 3853428 (.pair 2091585 (.pair 718504 (.pair 332620 (runPoints 33785505 30943 5316925633525 40 7387038096147599063844593920427900462222384817448158451935502122318474700942221917018716474711803731814656861250116547889402404917708367783687496867123602599295104393601956326894362431308573000386654901002174119034595572646710839927822092823419612367360165649139175697645701635644406272769511964312712880160522346986194882790408000725593848270162608485185109321913624732891271702080786237198010119145884301236911438600552861727653564757749613303449678578027111252242818483397159851159584442033651140234143664)
    (runPoints 33756580 48051 3553208557110 40 2544923009470418070947340484945431877192860824111545137841131694016984893567576895042911586992888073564626461117566487733648001655307238087442777920747534407799677885081474891737625292886445474190237779814727683931199703114577048109836963121005635742315455323122498943442861167300597764240154109247972981729199796671609099886502633542869707676433579376715438597416005294859077713829432721043944979768290265059416935614136754864150952842107452410047424071845266173633238615671850232615455189410791066279))
    (.pair 402284 (runPoints 33944442 45827 2533686200582 40 2568112743851260241951699013009682386539224767900279994361689362944237196727976587911697689549205496554819561700562541457988124776221541064342334753165030512071951403023680587519362590510394262988992276352343796358029064211711567692258472815665500807169788418730761396195295845730791280678753528727412052726604578890151269422530532535620062071016571170179246956912487023690532176806387340268765142633500995884628154840073484794463622020378470578043784323674078126413508271844872479048855765808492)
    (.pair 423258 (runPoints 34259940 31569 4382421112893 40 906397397641956881215270590433103718923122135932440405417284213541951209200478712216411785462934289217377003742548170578448119508418142708369893880321336019838664765790003537801532262485943382397778430361920952600640792005583813384402552946924727723334383228036418792187523672807655793017484108338898164308555515675411698298115053133522303655127598384487831295183999655635704403749206809258335668718540375118409963339726336777974200021258587484129779841006188653731459493697499619708501687502)
    (runPoints 33615959 39267 7031954425437 40 1038813588103940065128200803291261126975654951460764664174348311331016419490019480433749611315384469754896943836712541472649117145204417396771306994516580058606871055354180069564667986383790280728010794697368147481247231260654344141085214066924342626137025068414492902346407984829272637792811532509008781060412590054489807758988080505454856209239420299932286560913490379757865160846579854858737610318939688569469200794746326296013896191350291498950336229493809111156228229963641020284017057197063676371322867000631))))
    (.pair 807169 (.pair 461551 (runPoints 33803679 40722 2457329956158 40 189841640943236560167673666968436281361795837590926535311618720925309265195053649148427542358770127057274531453683154441508168685635782455961012769297847850433819261506203445165856084558648143671772400014814142367006893942859058341089202625354508885668834228703381719715835291719829621031974359783575406832685596470389363283116464024552520944414991080864424433729255890560794623699242153064751787903608565187074976562707764311803803669572125209643421821618171601231477480383430360166887664071975)
    (runPoints 33658560 24369 6983492100189 40 4652330581971299970452221552977652071675888512518155945947225604826134926540049146432515413923374689568512144592931637361975900133923932353374445616269530417806885967625318964416708518056684969511567116558814887067600736482994447821416262716803351231184099072457409806009695015852021989180559699041566398826509902660673830496110670145265448888123711102782078170622613690633554617433690126331889769445494243227695577208034719314500411853640688696798396100503728521215243370728151414907958722019847494260515048404))
    (.pair 283164 (runPoints 34345179 19095 1775500398315 40 621014822950305414159639672874514800423083426841743273576297624204322635375826520151645141656546050837134054435386634067601668452989198021515593005126710197948485678013136866133388783631449023739573865831310554073556693137693376994704524773131362791576506615625051828579302473005763455258013686002710865877478070228977895219538508385856735561191612714257498044944132358422939244495441835825545264761003899881895627637113845005844285797323368874326930870190179785283840324366406699243423526)
    (.pair 307470 (runPoints 33841717 40531 7178770995523 39 77743393674387528894456113353284806425281850367527117582759277974503832260220055555490710863093130238628527226287456873794880483665649923338574369612682323871691198885313281032903995369037881880952293799278498856689157010351912433778568022282768031424633147066639740744660895781245595390389864724158904120782655156317042193553490575160122616415499675083176462732919448019187353966070818451446605801729638445926585453909809698306732152976757293814079830951978780436611741372189513939304039210144801246)
    (runPoints 33933625 35715 3502648658715 40 2253994972190487552840946784096029389669172420720651770224001486239857696273737312432355747136909710910758974792602310486146321497804202838401738057707990660014338437945255771831727570581375288741074913291792661729328880974735971687240333407308907852190230496645199801107795182109344810858258991502372640884773832239719527916314427985420960715741094544539235064993297010109510321069510813492303915904505469173975799157174396639435973670994074758486609526265921475752837376274395499749467842668248667956)))))
    (.pair 1518036 (.pair 582178 (.pair 245890 (runPoints 34689248 19955 4636151755105 40 64814386997858252382474972180066607500348307222134407206725903919934061822743560729369223787629758841840407610279597129060142074148095547919670480846874566896860399178660203826551621832968031060269137055635980800796380490418366256119410950851661241421023890172798642984689927555879907274456828801604341135410612021707427250988293500874467588804650799519267826629263397543951281461029700499110666504369361190236626570974924224713470550372690081198701037166216798452686303192848338944633380184990913403338505)
    (runPoints 33580920 30601 4632661827230 40 52349836499553629316486767712816097894762738950680152210075087007629854750084191816302749098254246960622972222161111085407655196870785359709249053731440793988332886480952841983529880136990910733212914487433917937779210378258315670268675286216348085936462076583852201387434343467704297353492315056886903989364872283583258549903424254900356417733496156958543996720707117931334396500048581486013943223647261073286212877370624672573282502250886359092068418979076853490722350128243423924865273070984944556332463))
    (.pair 329432 (runPoints 33659659 26055 2421371060685 40 174149971895462214179848166556914463866866857892692709509267325116676879090519706486910820687549472072213408334732096585820361663964623647945471922981316654144234001409155871386247317627687897998735782435443430195241576063830850131725177945892923389842532872835050671038137252451751192303447451850088815851096383258526174805775025428970883308479594073677921047002540223565888404206109041482770676856739823668665646239716776294387236538509253085784982829809109119755348829332371952081568557907549)
    (.pair 272026 (runPoints 33972224 24075 12010979774475 40 5313728023651548034403861877957848160302165603297501814831390869582061533200656739756464940876181767716750894426675567135769671656315952527955924052495741597832362741935878630271029904515509580630669755001773600301138449477271476345002717041151632397980709575948664510431915111941001385778350736758038114946738785509411178442015944059648273686695010970991840674234482309000375806694339566442052854547379158722835853230248217746611612880744363543560982647432122124552602313277072613092531082145425088105909177161466903987155)
    (runPoints 34132736 30421 1527319159680 39 819950381865741125723492754123430930643493550869829532205049016442476892181865365521863086298865324920292694116734548924359061886845468829447362904067596979113038659945832891236843803617752247885398713932420448213366335562346104343844349259383900980212516683116441943526649633656988669511216837543743873593708309263183550862648298864836018667307091057358553697893015114743190316425792672249521970805237770513874016000067718024922426115691536829925092304713675251794813758920))))
    (.pair 1012840 (.pair 273546 (runPoints 33761945 20707 2353556191217 40 36464136082879759388083085924287609751047183114575030149054154924017270365258164448523977432284503732974458130588468198810521267934332502048533498672175177102878998621411701147456848976107276786035641388509993951334376733026201377587376528099699205475570771032863770946160290629621096689599750227163218673495823171361161494182268608337843249066984744941039371244929373587913167676376598077067902330763767392546251048912003916188023674485189628186086913947613559212776607875765751067589240463958)
    (.pair 416674 (runPoints 33792759 44845 14472588095220 40 1381288960476204592778958774817744091022268425241729799179669899148957044654275863199210048807404222874091430887817615469102899713404746673768431428827735769376326334302708386749865330398358655490793781919548111739383139113102177743509446569024735230352935930330637538896167025659528619197667025599528990001607564480464775701516707834900705784979814031940215491586293203661785988750881778371491594345202379464884414776780625981821347338558309946792822357866308807747103126720135047700186171714940777467983142571373006921389023)
    (runPoints 33740850 36887 2848973014937 40 1540045037816039508313378972160479354523407453260168069750053329457957430893095709901984034421540078027881993217218303925567678104331228005060365706720739572068431876182816193969840229764571962977480678353833370509862173878645666071106187778512598723343904292731795126902054997526589385488172982730456177983249153698770632159929424464998872142710747360039000793313897574917380762105335854387575971998055971512138004272157858644771710557565328853141111515019455266531096690273401950579325756246886216)))
    (.pair 298446 (runPoints 33713771 40267 1710193407513 38 59051630936987803551150683151195044342171427620199358027186296572854555448307124638204815295072026933552560171246379752664101935281713723759226508582997575741548864505848362348946485194288436390450027861705218923312252305978960508057881884861620557509694202730434530911067256457628415903223362591688796858427029912982284053935098243795766310307380493477821856266749882863357237853753788541046437037185905113262535523190072921461210596934489700112890091246280824290)
    (.pair 296558 (runPoints 34111656 40141 6121433056070 34 180027478235527042628610707319172440228822576342976161549365582834590207291773234904216882334095896881223146728519765513573200642910172567701063768263501743498108336889766426921114040865013036098578261871260808118876241437602136016609303726549368452089082516835760522776955434930034735513347070569631285799845454329613959100628902976934983047542470180795534285610278854970118695872846877121840824654673878880804383862986101302728328275)
    (runPoints 34184475 29187 4523670510075 40 1432381246992246404102219497700063103567741691407476141853899537284648038480707146399309893656992646445116357124106723257207696204146168987537511388669048927442098406692935600857225185037400918050601386703568996268441914079807819865947691881642157594977704625938656797695429617677193482697290297535339667049882643036732958449982445235466205728792642486589404174428858469309511006272598672488966039236123728526332745100076932233976484227416070839928361051595191901054584406936952009215022216335805176866857)))))))) 1604 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 6000000 in
def e9 : Data extra 218103808 := by
  refine piece
    (.pair 3282 .nil (.pair 9350044 (.pair 4938276 (.pair 2640394 (.pair 1169322 (.pair 694794 (.pair 344284 (runPoints 33853440 31949 1735073033165 31 3591427693325055885601025490064513554269053387355035885222940838364234339134820744998801787538171984742751788908019200154783461341761036129268142272279116887703603039556240934161716469956500461866735084840300208720215376134917965712947227288324570376950078635309396270956628295708218854215110037323693779573309802473069691109580105310430014250407756107999146398711721413990648292)
    (runPoints 33787663 33103 4839845499538 36 42797590923552977640866748830381399515720893119236211759681656273972562237837610497245727726919513917806236493760691815616961102973590209015419584838363293480193221227640377313494029937302899204287116802659283310794306344331722752983671105255713780833203966586243630899507344304045135726153945797559501140501337770705975005754651163835555674504187300971676520586759797513708499760004345324839209081217105935618861324525025146381958680996825742879616045468))
    (.pair 214528 (runPoints 33659659 18973 2190007209718 40 14821216395803635998114234634357130900906079688320619944613043585859607698658403041302633603627944723433848480140349593487031045443582442847592055181793379855632792346181140173358167536493574525056169698139509900020256358181087279931394860186230398798073130168818630524690946992215189383436749208309858789168107979850607743872985221594890929259130377460034123284663946723659069116341642704116480841758603640736616704460321591467653570588566902874227863251613844350769793564765068723002797835597)
    (runPoints 34165625 27356 4140012613856 40 202610079818113774122090982460875247845899479053347306612056734199627455050504327785707208621959019898904866273977345509567592044450864115420316962183256001024922986365571391826179421964926694374242244070899618007451030157306711323222780231512165895034865690721002979447570627035338222572386259955422601061069870338813784604331950894526219472370984960167725874789131358138822924145606058949509050926231443085656865709795380937487853774837127039515091471746424298854202821568856966858340470080150640209432)))
    (.pair 626380 (.pair 312960 (runPoints 33579448 28211 3016776517558 40 13464246669794510753370014781669021304194478046091809406505149404404541100914918160517398429625991664291506470626298731135330755353727394302651029124757440512908695087700730101597275010120020615382624913049531577715998150019903701782751305927673463396983893094855616432269879350429067815846002052564649583058295905416956277405211607164752387757993067018424962719174850888184260770651992381649545216832892312651976537878525133241562036628803137040840265853581044602918538970859228566303741086199354345)
    (runPoints 34930764 45417 3760152319329 36 120730303208512067364012221618150071569663900481749609260388155116503245530939132896907146976704720717272776347732200627932219850724217258413826339338060895030948775975761204635538396122853181565135390558535187101655338536708815178511874403248494723477727842046764749030803677216068273744819747868957332707195371513522005890267712171550632067840932074978561722462482227415549276551688445059942135186640828798206210313126981574814565203289556539443678463))
    (.pair 267780 (runPoints 34138125 32385 6600490643925 40 5915439519445986650164143936894148617176762346901757823484144806452294868056632208679526070549686148092307898777392126659880856899105736143362728936780654658212603757361134423052425984899536867812440597114155660765222754219669484283154347056268951633217918339464888475384141354516899317043564636538055901578691201253164701876423306989544266981283646045148662256362625889802568050424309555091903625169952595801878715397703324209585855289935565363298629723920327327175691223047716408784849202789392288349762620894)
    (.pair 260274 (runPoints 34339712 24835 2509719749930 40 2068920465528438836736892985951298862726833577814459828607693177495150671540472869788479978651139289050467274960413735581123727831102340073216375992469970854924227064346606583658573289277237508622524361738213011052646937732022915461880174727301204770122881532087175015435368982917156990767649211942064229838798872456625534679551670857724712321330569998662226108402386081187545525908574285843200660454753909160891122449765258565855294807098790616919852337315744174244637671665645622479481905698278)
    (runPoints 33803679 47749 30347082509445 39 43717887173736051547137516466999476682008440298562982798882009501780858214851101470531664172755150905261402395861376544261477919059420937989128094602506856919009942619711720687550422269611858833125497308917410964554853053873688994912610296193571293133938283183983900398164125902289159989289038272005215070511398183316986533991064442655507507287589011292113915513526793359243144190638109944706927115303775005605854010459712051070320301915647391059810982369327349597190630680944613162324953697889571454259785703523513713110677)))))
    (.pair 1181558 (.pair 616136 (.pair 293358 (runPoints 33745850 23365 2888056222755 40 44822172272264589299656534502298580926991143733871601883189359155927003778464607668753799656303756085145974934991262479686324407363958781360086127800729018510880377314093464290101311866649600179866793252901650970527989629515390293853635432127624676019868716762883154050726363202500699186719695647644405268161387368190909695369308430746440316721806042100508049222565007654061399860396284823324351045916935419370781963645022279337802650503120654343581419257577615493915688068143047212970108922435323)
    (runPoints 34415667 25421 5599315230454 40 11012784401607567083818217279682024722440886332873379295047028899913309206670403993986045634319075105920840893226618151721383453545703493336401457380727075292515922960667881426825618702663948874119971526700037667844668046645474659076947198182894485296183038782657579329210051425456011853772783101958940366819339282293413988184219608171745863282365202269659089292814045383958129663016013324777557607945473116264148954863367743965798816655675236923303070957403456724882620134127665847811338301753405331053992034))
    (.pair 302356 (runPoints 33889856 39187 2640183762390 40 25111452478267892967149768818579597409261019168362443590626737641740608398423448986776315349392677552907244094437450165015489252706499359203485230048819569041309194184407765315974576933517566057995360535106474883863820952705610679992614562709643231488772493061719160201565292003481955079027511171672437961969110146157442586330357713457073430508777953726321590615472635502592627650430738973939896227544844460051196759239807443964483138287371332339331895270176851888000807127618132863563860930881368)
    (runPoints 34170277 27591 4068509511759 40 182664690913690833707092483782268980767913902676798823127383594367343332539652634805956675576524767204530928276118151391445235726594532989633121443019886725651790117436330845616101515221122813093277042314961240112883991817385700309415772541783230421944754593162684118544452411451038572944281204479133543183534917491744882813742253005430762426832105354350770109871248057187607622593117357923637971532424490177131294927009899621437924692840171511735756833791205262396744649155657998475663483170828344669210)))
    (.pair 611842 (.pair 244870 (runPoints 33786701 16835 10858264478425 40 18278936495112282879991128350818838330090376504654662167159766441903112823017342680052204429832205804834354758716758561429347332176878376488074284139460325748971233776490807377662026283147328940688517372155409706924615194053376990231006429423108480867120310647181913342892707400005501634164318865860118683412586597288937104590222565593938382536850190704733811530601659916424464265254244258969669210685719179231069582523746822161800739361426703696615226890827253497716958171249190711214022290561957489365169218599205807990)
    (runPoints 33933625 53573 7431588701160 40 3378217310945624406773553802637339024653466121496720761537504977545739256953010509127670980430018744140941823628246458771266903147873466784758022758982631584251020743528053753331428331765982764686993223052461562941024664105674479501799396808543118506977595819889094497925044751431436114977730020159893444421124259251677261054811015804801498722016937209562144391378450173987362694903152703883142432297047808741820886642455307342782057301165917597978565816917923865816729844553799058742616394892270942367399163761418))
    (.pair 261186 (runPoints 33615959 32901 4751869616637 40 34649644746682949725352934938818519332441570139651462668164178739380153193987058488082791312142233658259455779637925480380805027113379094904128782821856872618968229021209624630896953496231252864791529057554812863537365311898662831519133555761036494610758064355146761566499097886284373652348611264403436824584269079532643506520249955897094929489851737235965060142028517996373555277590508804307376769050739522658806715139770106169570685981133651213338916910902604408626666795966896680980979622937431133479842)
    (.pair 242964 (runPoints 33843940 29305 4996170943230 40 316165755847460286197883320328108637585145714206924466423323495823712487972065687521274433354809260516249779517224814821489721719858997482662993897507528491554755181967702952087527273639538554461727928283979195300181420276702869122247687279102392209665013242820413698822062135183112963286228755695855718483977031595135834330104159050493095459971847901531276158004973399214084488593516923471627554756238684867480064986687634748147496598649421219145115748476387545852320155271568103520029040607847745026847254)
    (.point 3404728789))))))
    (.pair 2038044 (.pair 984388 (.pair 455338 (.pair 252778 (runPoints 33698267 44061 6252367550574 40 440819261588535775155424784574496354999677228913165784410928822389036900799147639086499367071125288800114101077300818665224128494626547607594947097137015913223725664593800396028066349742805424928809928977231017200804433055155573833261303945094387341222915465737611501329229856188786588644799290786992236065099665085843829742619934375610139924348582631618341078776770164043165865024140298759031013119107095669895933045885056521681309547779692131249027486794363014124779570860564342392507290279333282265935705402)
    (runPoints 33644544 28361 2890277252553 39 145426772938587680899133377049547532913434284940285788330032734429538049233186669121765208165897069269975506067377579719142578992553372215219655643234596466961772631063624247247111716193503150448621533863166395795351134206213707779019449686080113873311603563327759718983739714802455213631709763639906862967015686198891319503804786477854394887957909694043619162524134440313047862049878744064274437166275899674866574455949795944269895961437408825479729320243948626478099961054922039006545))
    (.pair 264786 (runPoints 33662720 32147 8693869430907 37 56348867981299096541125918898458050838703611322373008363915847598316574986704916314649127267379989090713264441468552438041654988367887155674200835988132503265102617118851434066124168429390434258639455105980797660814001514670848261240430035642514153148485733435559909196932920847263259417724964663419175158145792060184777919406930202959095631383416988619837701419991475398676055569476938865602415722676715204700811565526397998036967307215405376869734435875327433148716112985946550)
    (runPoints 33785505 39391 5174404832498 35 595941088160985867950141046957049465187342629528564985153956531216785347106711991836142919061961504607399753830198662082846912843121626760196228516279446784746709655500010243395431482711387717585619414381481252805116575101139465218094553917391924952388064269931040818543378567102147818493632828645719509609525947526403850259777431637908798389749244473162179241043572625134790903792809201603699709040181834329085335307409308840760870)))
    (.pair 430188 (.pair 178647 (runPoints 34327097 12905 1226073452245 38 92182397973872598599350888519554887343926299745305757047230130964416673562604864729318006307354914430452393488746292929350608511020757152891934402499953052615592019539232916026021589427533480319205130766350727905955252592531923515411132130224282209385944045802421547812030328013672901851936087143417940079145057713394581162162791704282585023631232899598683095349975875152122268807443988885319099540536925611358476687153744597471642516012024430960789195339147)
    (runPoints 34061312 21835 1837401646795 40 25711847047799134502308589097032561402792442175930840903787648535309993982909229563188788404138701913424750440900272930624214406542567556645652438194146989355808655350389605735160633979513709860854135227904621691862055985461222094443582855719849760008336409827973542530239153229643489495952409238508025871430349902294272283118860085476968655253471242601070457385211013674357523346156542436894041742812880003114233178495933143250234496384132942904469108499533419792336011022060484208121891064))
    (.pair 196790 (runPoints 33750171 16507 850107693810 39 155952471550080500873182069831322515709506261678490169576533166107957048118715675830132933303851129820671031586168989736864808738264652373165254110106584665794052058081542916971641779825900689750033650540209809092852197902619917991409880104429323223110971449901665954361354234249395887193023857715991601439749634130800207115768175351129651643297754469502084680647925926419720047461344980550555882748396004836635736946425602346156507836257685984930447262287384013984)
    (.pair 203100 (runPoints 33934950 30613 29077246751674 38 766837169078259788364677744496347703402608363831824451405525015839635444393267818326334613625707809605699446913777000216815774306769405831151921138663422779822408329053016939849007076115041352633581184405794364250617822209666417603968899210987575628216942112078002871360238341731441372843306041897095228265526710313129869740655629086567631795892238253856357774568901084699295852276113071582812680523838301195152112498565790559435326584406142007816475265299039189905888951051456971324098862080782717479259608700)
    (runPoints 33653646 13793 968753286020 40 75509141885787930396528415013792501575171215709140502768347632445897121057564084027512873448776113493383467073923464918783939689539125778458579795549710516228929641972530141265560043978381047577313626132261065316769654956003465772756914355255693070519520773706545487455759970479638395431245362989612082104976825033700448988631814804896418866751440203863732914721321106345263145857743491084660542361911789052316178225247344694557417784587181495893804726008111052575732259183098352)))))
    (.pair 1363560 (.pair 677974 (.pair 319786 (runPoints 33571328 52913 13579084513939 40 56064666040244803796623851100789184697857002083671025148267722278608977593488281276616584656170793865536512655054069401953915754933515416501180269930111385328744042576973526333775640714362635819244197105971157304243789046021081747294909433263264493083590073505133632201843746592251244816857441284327543638325205889173285149581103280125896393170582449247200603315882002617091767098232773215695442176423299121725775285170390824687701965561699917133208512346348692395558657063779853130528736857922284911295581963922697384791306)
    (runPoints 33698267 39151 7858032798259 40 24736535008231720189765883550479034060668033356315025113989997475866914632359395850663022951789173533384427100733720645952762975828808966178983595888709937099488200719491156865273893292403099704829939012178384244107133948455684501576777259243947599061165591221913773885655548345153048639899812668685068357543465679702759933396812139687231774354735804115310237264298998246255126466355742677200101443588233106975824478383340632579172793273723900759151395747948216358506004263939681088014726657828280839585889297011627))
    (.pair 191312 (runPoints 33586454 17139 1930637514513 40 10615391144587274217747928622537460946827623811836351009251871371921361708643301103900414992821929229829304547890973179583849646819384882802490624906236053657620565527363683057122380299312841192458736394700474149230361482605395901452635396651989977291304522918189871318693149878411518252267565608518863678100218181743485986369656834541445936547759390344853616934737950005397938072697386125290044868003146283516544207482975810778318468787215642127330418353228135333670687350593649333353499224)
    (.pair 248748 (runPoints 33734898 17885 5498029692155 39 1457741147542680560894351352007134734738268230048522231876551319167911613164054361649315243111348934448540109868421737208055448351561716010730306668335667758476018112255751050198265784512050859882557001060380883564248953808259406129212628743831719326037703616505639416044293201852944913121656104188543335538234298505918706506393367305491327930271983261247424402165616756383323283686467134099297660740745277932494348613047318670508105851639427004359752968147012115835645491113197009098455300530955)
    (runPoints 33825600 29778 1708494912978 40 363119983547597204069632452687461310036904522769711717880404452775623611490911909688230356367831647677881329253656354475428103511395893215637800083576040456760569147600594533031288905568912651950365521977575531891213171850119167268194658697284704277964764521131590316630173828085913466503605592328750093641623576911384824587036027295982221120860816572511054518884382575831725780084071706439010963189940534275776380309423989552619861502455381540468471092221468742202544657361933512506687646))))
    (.pair 336592 (.pair 194626 (runPoints 33642378 19003 6076232224627 39 726847164286192217165144204756907726960590110303622532256377565600557059564523243847382191023774338794411382298139372647894318480247192366123779561090016832741637065847793821817044024893277450656802779666370770209553518049371631066496008119648046713198651085980188704339444195897162079754338067459891258650718496070644040526923607578917347497920985413066496971512885578202526349931721847237152413571088271242814000829398516253405363196583153924530057048222648889395339357676750807539862742652237204)
    (runPoints 35265440 9415 1326672931815 36 26272370225441259046818757164895463849992176639004632697130292344922961349662232702263332467715256186282186429703146315332991761361334443838208492446434543753297423650364876601800909343587800658238810098926339531645091585837898882342561484676656960090321219298742532510850406424147053434195045932848398571960591856757007309494562881226775846096815323295569575239844303603953439950650748239529465184430769156883433119164157396200312928376))
    (.pair 175050 (runPoints 33782994 14987 1280417087621 40 12383524204057719338579572246766405524381573384749899041622517879530315757928691907686784057987349278572039085846287879204434249063766428260797744667915278944510325106386438950556998957907816817254742126168755604962030680429639776457298201431710435637329774575439677323042724582466644620872950074231001357464847012269138899239568806975885880683646957303976116411307012069458587767582800004665985572654113625378471167518924965149999224833545721340444733734684156596126177943586801484052)
    (.pair 223160 (runPoints 33567695 18725 2784717754525 40 304621810830448255576937003275775618988852005623268313584586932791674394030865292093428465134036827729963736878234538017831341451422083197603725556033796154954175695645491801468108175779650613945428518879014773211989261962260058208448264961536992457506391247235216043318095760445557422958711855766615168884426719954187047335514898853078870103793589762490238164459753373519795362174133312404721943764036239804846145635159492355469703650611416566203095945255137811379990941485147469564156075523088859)
    (runPoints 33629485 23371 5026584572576 40 171769383178382007678561929000681139568265900152236589659986933772738767162387155786366050405061170443029719939315695819452015060100511879942202501990985794763955225124957806030180077345318025489952812884323501016224720654072331144444250034408616637008969432061257751388547764991208610860828393821698679923288970477350234593261748915355042982811655411889143850699597933047756033798828807304092898404981881167613596765869732601345546353569611902146394753247448919506068870152379254759912368919514314057765030)))))))
    (.pair 4039566 (.pair 1934208 (.pair 895076 (.pair 454482 (.pair 272006 (runPoints 33684245 29221 3293876532983 39 52898455124472465754896695382463962715893702726441736182491530810494585064629611840088332199937508648042809061169474020575897959824179000743227181688391193852387725674472783916873876989096081292175606486193840755942074076590947919221235381966004686211698694531242150683858464758501591488405540668143393907783470965639152191995689067348979397578184547671779875817271388069180069776893763364184195512812666854450115016514535299333536962842859465040960250462132886054595028604329536028174750)
    (runPoints 33583653 24047 3545305672356 38 309492356475817989054854855466371207631992147684580647735844084252785711679980935263072786491453675009177989384063878717284755488675479387392404065607059902157162262420464232210625101441585332424959812736734263658981597336095691743950329266994213757368286780906735649325565412028836719394732018944338689646136271433230645708574289645132631781580239910007818700018568789575457784845038010922854372746491629779277500141277729117352699116746124236619236124676398002401440049750944))
    (.pair 189240 (runPoints 33554432 14342 618277438598 40 1384819314740633668466076330732639453366550089410133234288480539183637507417490244373968240411925958975464624991225556526828531772055307568834257026227280479758093646231123892223843442278008225304831152979031166017628685923352617095218597994025207406568745271668316475890758234690772522034184138876588362469892753922524402134553715181936895789424137727008397780801580032295099937052062706726138436799349828154198909745001962636465645411260172929585864258597656302506424932)
    (runPoints 34245344 29413 1874086267141 40 26380373420241220121454775141762130729948879290366847546634914035873006824282348665231319940905329899583471989609684291861193689286709218891331581971111777969852811060116053461394596679139170966900760333690382994626497801416420261440813701075594547812616411779192403513953618122685919132039927737644461534765710304169442116458652702992221966336927635338710832474881053049069661112011593399673669073050740037217322432646838522986726114536845435786577725031102040754228741272129529729758800861)))
    (.pair 357406 (.pair 220114 (runPoints 34299693 16991 1728314886103 40 1077615706884609309154748277633340080340540956130894367288134754376868609097271871200521120603696303208850351428839442662823949249013689229359672591244574442053056376615415566667089337259654779737453952804512939673563854784967902713803136103467232821189909859907749068472632048224626661886541073851077213291541233091350214643432060056902803708993121951077392496935451359696613944625615484945797222374304942685992189763042032573864344118026301972575360853648541970347071875344469492533237592)
    (runPoints 33684245 12777 2246444742117 39 19602319348629011673736395614835623748885942502871204325452775942157067548675398541671042507917419394996587388682452305169125800356534123981979278482421317044995856764590696833376885038563105616401946972014477387450714867449787234470104484404534221395207006863570342043510289511826762874716376814112065399216965030300170650560855796644208128549269233941886584338468080118242072109672650214800916792863554759589895702885402149926066576785499745290379267199269896173213793485147487349))
    (.pair 187400 (runPoints 34493445 19497 5889420341916 40 107750234483680264212122788490255841688423202906827694950557904143917228963157396212389291216932977468596756101252411954229162002362165464187237330204866614346032884999300800113262910194182368032460683530741904331628597189563587825141180442347328242197601085331524968002870880213607660152875822224734428421006105182706347677275745029450695293475901344072083976013768442194465827451503923082122554384097851314462783277318115242823871030610785289309472397887686015043497627263866263343066199343093970403935751396)
    (.pair 225414 (runPoints 33569900 23705 3192913423645 39 11029459566928035265182779173567883233534535628205346418947576892379213442865468758101875984020895648772021498518328404472963051678352526002552788693950150589828199465306989332203610418787911460357931339676934286427571164060683145583321792102107248425144484492174744259892465285600808735872679290960420817926209547844957589418363684390160067354483381780077070648850024133776311342659847490290506084404322496737051326504691502209339541442893311697019926338748136687279686625671686801051851)
    (runPoints 33615959 28003 8420275751751 39 429890475838140308790423264237845825046141428512284343913055794751396385288346364839955977320196208561580922429859957048878089963101328084019900306198603244618298490567856670140038555115284965956738846140106808112166583716553904449727435585228471107226500937513356604659670303202069266921437538406205494443219736871562015755396815893163059430246406689716833575896967963139189801187589734596867446163945331002084721859940709599621713781556088167021635514591195261087630694476694570170587886294040589722762)))))
    (.pair 1015182 (.pair 432462 (.pair 239774 (runPoints 33659659 20191 1991373658227 40 352040856841420668473015790243797786197159554376020838171875719020189947735468194545431771208159438353251800025619208945709152814398663993295919689978956689918216384818420910732251460169793385000968806913153721322464909503659668780174961912042277721896728788990783975056758738266169362616664395810608338726727458967730696611551832133073976977508070191880917045226189057046998590996130440879029273767129661431642154385506918648694741697141664839488458540560518840703368042657986913548977392537)
    (runPoints 34100421 28291 9020488594780 38 258115630736247925467114718803845198554757039385011999791750801556178708295685355159197046815586852510126793422586691146359893154202255590743212568707603822490841226809715043697953307353815257597615163661601151429781175389658963362144679252480043357135917251473009180672748951941967715551398087511686738373399383968083185053111427067262292007557471771394225572920716925819146907963413218057082624115982445864861916931677472720043154296153103793366952458710804970561730271420263219682065288264))
    (.pair 176408 (runPoints 33554432 11031 975841629639 40 34195259531346228773314984032076118769247847328074827650005633525390944128860192234923195746648402618349277168507996590561217430240405370738816102586480271374891488190634498961470068961176856451585140613630440789064041741856057145658534288826716854178748734044111730303485496266496361104422492645344940234958941141109394353327684814669998625933656126241761251631236068775383916557382145156345999384084045181199033596382802418799841069720323442947582562589999293276311814259687278)
    (.pair 198640 (runPoints 33998258 16333 11336460072617 40 47819601499335649042732582964154605532787308196877085959722763541863216945174235618068819361466550861535684252285130026334304404732539445959501009246930879342686909816400500634912399320234029099540005120589732738375077623102121394264566426870878836032987145213066858725431490399504480568344397889979211666551209764254844457460478232052466779229829018413522438410282246708646828257537330066953548677185089027395609560643709113740640693081566561901576504348582554324294563607434996038065864863320877505670169394117717367797)
    (runPoints 33659659 33867 3190689386514 40 3493206634861866312018535613682431832534192407191666318191490004025353219955934323743461584808117790230442595452813516407276798051003892991651113388707578953998162635008761261830470480958681506444120724967367993147095573977603907289446018127902463264084486696734965952600748748382760935610711549785837235994186998602378551298278814380426489128432182168520505691130290715995645571803406473993269119602020742400838153072158485664479431571067570084690931654230235951261670144666830841754299445466175535))))
    (.pair 463632 (.pair 213710 (runPoints 33932034 15627 2314274579859 40 78206439657888526856852937234558575251759224894343740892029792433683321682733458148598247067147466309632942613462598023674587134021582912185009379879273337092754248495990686331438527220648943133371875729729045121020513455554754967449460801510782426902259414885590792692409104843252162057220376605048963382787293778765634145154302277170039824811085682487900888027617318489652982217002648915071570037193862613274686634252382361565391756547027956983594912926739193591583775122837747641131652577557)
    (runPoints 33581664 21759 1874884927809 40 15021834807019451019515876611001417388863156966942632570674749790689668700079615022850701858058112809316040664471666614761974120833840180175715415475481197346088013705286139931820921471299302109479369746227918237224009558367674571802276274931781728490606673884006109614133312516673378117297613183403400529300673370199638283334114157708882569618353070057550897949467882001451064881041488424896671097386602821176255478701687975115297457397834256474227889997871248573551590229747898914773551064))
    (.pair 220776 (runPoints 34138125 19213 2982866301713 40 3045117762170140321322011402121300474464987732613261845991982013978554695491968613713030892790109510236804161549900334136851895795643020453704541039384941675371946183197037653335089401097475890132513983650311662518472846033824030370153389496062915554356342213395878852850825172033459081436436315424580946176181901694553348883638288468107193086216274599512771983503077588483506441553509235639875811293098145580500902780320734406495299686241910436608884907299625367254068058727647813459039723172610264)
    (.pair 235848 (runPoints 33635000 20775 3931899954975 40 8220969537056754831797889979037126387468427495216221517237564004995360861545076164810725956999982218154182120096680288340749106530201096336080906989715026330686262879530215179169432671613730977388833551063558188501125215181067615490196071640307918005581816123845934000135402406011331468179518050605913107608318244521793832482637824334844655660334724149604170607295500678693125850157391334780715320233658349090719086466751448726532458282554559280841895435281924233381399235887483160959433449790599497260)
    (runPoints 34664448 12295 4571072267785 40 15771214638755850741175269237284639912803716952251413264285244399814618368143772204940045523225719046114814869602332348812606987536168559361660903765842867134286555142427104259264962136436365097290972184049061637041367207686189187849717823680579246673402441152759527301009220550594277048699804182357745987818564494130592230296442196732052755966021634302713896135311573520593694858771985332668088599796970911695150064903883918663388528838439168284181413200290666214085488964217919598040639586815093793254669))))))
    (.pair 1529744 (.pair 715674 (.pair 404772 (.pair 177276 (runPoints 33826005 20581 1888799397397 39 13410802837260022229715098794168179843784492621925683630653966396208027314075791504958290438411153590007644309591774819033233222624716510532747348325840854688853708342829442481418888689136550369909585270430576228970448907492101150214152886739632496869873649666913175272316220546662891735331366940638953200411709009207151624503787849924963038722814564673456019475357354221830605848771129325926030716847619637474408280777668266778445456608335548237142238809990595365854512040427414)
    (runPoints 34038576 34355 5856975243375 39 83547148769423010912386772138816772129934525713386642018518993431020270670467413470051591452081565523698878038777693965071782381909396147084455414479067916222901438132640659476694480270968542061319078204213685018638013275632015726358260025364846666002514012940876042087323507550618601431203450719087297903349176766048760335450730103300075466357738553540016484580038045641787138206107518577798243977582298366256194725210692969508317245252707554535309705446041116294601320205332089711791753997505608))
    (.pair 142160 (runPoints 34987225 14937 3224205835617 32 4346188171759369033533130944703180290585254199832058597251863897261282208476805362895176416218364680400285485768895526367572039860552308856950823296551874786151028276333037642258626821357391420739799473689842708676056225788988894613477423175731621293829386372450737960455459543279166930540969642959152530860035811991491461249703612168294259485513554178274310155198925381416723172960484652831307859962)
    (runPoints 34356609 14605 1813309289935 40 14244817007767576176246307674079674743169989006121684895645482347267090028016374670832295677121757043396599426590797688910318501624197252134244027624520212853209853747216594333055145472064403573855318722606142867185525036375589433594176538980098951741361679030260600004561489617324446901537911683378114970322011728357953992068809509923319497595833602815685540461617380869092143569172994976758720454159027729378188610392335200980761897241875284771476022899695132201700730931506365009393656370)))
    (.pair 252080 (.pair 782 (.point 1848100864)
    (runPoints 33880275 18655 3273484296810 40 4854531285048711784051089029933996341062078042144572301290335447514308416687972559805887258243966581804760130678136573799462918319404529213356015365888965327882517756988536841177541069606698032803443860830195100434507856087326291590896993703638787443580918510637457202543827622136310247872188870808716187966367530560310360527900268484363579651610342585591752721686852013305254144906219095541275375567634138332761083503669508049329428100066001909805612466931028031811140649296755408724040984931860908))
    (.pair 201172 (runPoints 33647614 22941 9324847265148 36 72070399039979351521675486513885505742208538529817561987668163106771322659724946541381394228403052916952215084946108075809803082700041716963019801323491961569927040423170084133149353227430542998354346836079635565557965630386275874670362806040873517643674650811444689387701328283031956747060648912233538419918227574854847652422520842601895074063384738246974117857013984286614163251810661496572103753998374004922631072923578234797427098069855179280332297036040080580077)
    (.pair 150986 (runPoints 34078720 14329 3409532260449 39 29127212640885815562894281362077047448465596432094240434900143336833260312334127770496662352166032322249261609268651231892288262616959617836053596008066568927510545785624559331322307632556150549855175978098646026709815053181703901955553256841260725291125631699545374515399867302494532076172336833622199504091644783888920049685733160827421783302697559458204378383682202536452774188445254902657536870918816339326320278817220468865867888565161909181643357127460563769288253950559925796867614)
    (runPoints 33647614 20671 4881299281677 40 1838280378728135025133757106182244993096445049180232197945183471494691303026836278961249251060734755933370203519073606941521640050575414260985119030658732298738115399150439152608992824198476677877693713007573199051681842038482009979626870482629017569558910276964823295705645906620338824190694719763275829730782614748922818854242509984574734227556656121211843945840049089955326347039672671666162076559169720195234399578887275645089775360875545044721048521853734796617008938264050980310458446707399097574357357)))))
    (.pair 876562 (.pair 326110 (.pair 156820 (runPoints 34117200 14225 1114561481725 37 23350198774984796741206593312781641869979111935966209310284118590862041882538260392944690279099515986727261002444412911490166784213443627052565421769454584513190114369565618445051838582945829148292152192390763823489377371752808209127983855243113829145569888490830185706926725472844748279948571297118825633187728051357572451084203810153748055523751203267555237508955529231124541618442455963865618361839244434106878873382127664459665460632560476421)
    (runPoints 35704075 20629 10820410650105 33 54246256798883968046107571880952273878100650215725407268165983562190915177622100778503724138761555404440956836655326780988679493824857232249739585104799529145000862032737960186627660806463295136391566425391935410037943034190651436412641233861186308755563146860031584820758473014095995986634556472852691553488292230843818569212380985668249307562020243588244984511022905508667443526702750359182568203918864302325113161529262825592))
    (.pair 157452 (runPoints 33633873 19341 4259719921023 40 14970689240919114812344432445705195695598068106276005784034441559703537441834578738573445836336829520371899315769723035316719730378225874058253111392432851970508707271137091895535262280079715187879951394382415214919538392016467144555059089051354610565635839994103189841114505686928484866420395998555346716366512354620443595673360246321878479348659506459168518577453286564888010180100688472046654951673462415483909456802109489465883510247223635702641954024671336712818442075891802219833052561224616572221146)
    (.pair 207956 (runPoints 33593616 42858 3732684509340 40 3817205471037170949343822865288864094515619305861046063774813749805961493509542308730524339588104615917468770747156362863295051284914537284749972330585988977623501832023589041903987632271690924883063738967555808335308955081274063092412664713400878994497508154433032944621202847494315348298116583998486748302636819543633048853428119350638852164365515882874803134274042089097700517044043006778773253886097901565765904507157937968921260691846902433567032472312281698373019035184576319422976171072048300394)
    (runPoints 33579448 11939 12975971133542 40 30110606981029970673385545297138460817738587481714304527411939504546173951940391470470542813227929143566623624549732876096075796505672484207600763323122446694006135600916485135238844495696545955895958655640804240034583612087206277489993715660435583193591383308238986054766011919509702652808699603125688215505778692665701895383099804547400179238451496191625055305949054882359599273534571035297120806836447680882608875961590337653393228046306012205124890068725085053684965277647443953645071037190479696276660861221445414228154))))
    (.pair 387554 (.pair 189918 (runPoints 33785551 18459 3769667021043 40 962581296653328162443486713911869040678202592215684145885406844453984768114240372951243956311766361116231633487527091722160392610531903290878568812128261977882128936194214509698596636715676360722962244962689139207697578653889712258441139488399818571835951762904541851904080087951792216288584265603999982753896284291338124845849809928911219186207027101868133644161063790886793359263853806455523179250262699889855218291014102446118435911787767021818018307077815050836494602766543563170729491)
    (runPoints 33698267 17809 3387053800031 40 26865523510780439380786505194562174139609058067569266159051745148955070044813803477056551582879955185407459488447811055316858695999691761899789738505973476327035543914668023118495039334172225927959117957705337214477184188549916896204401007339495589023761132446883487924250588458167690139033260460786341961162263851656083656084733612694336491511957047935586260760632817028880335327730557978298029220364180449863405906698444761593018211228005509950385556077085294063150447405529356623879595299279746971))
    (.pair 208300 (runPoints 35045376 23738 13720035829500 40 104063024637669532218303080220514692553059257472027576739555918847527283615582111781026085362268583437152590682476662104342407736148041856035395458097595458435129138606911331431280992867362665554627841293713420386011016839497406976241390970818723983957975075914951199247162342855779267157586596454354334480209311327361034369623061408439668841769131852563598540498741879615691683115917367132375262862444190504488646750771709823369619248280157375011361344158837806239872567409631435395449548991592294389293700292643429507807864)
    (.pair 188042 (runPoints 34240128 20899 3316028613952 40 5745902547066759965920165796450717105264693389657961821934259073480632963817392217272664399626425587648416957714065561444204137562826142042485156886322408616066663277167414229156980963146203968135324054869420898259986471313973919479269597034708578179371962668994377977003665503985628618851002780924480829808669460181257940214183760461925998286282211264331000747555724103641697011159913047450217424303811665438859967210798607431449282584671085948528114497891626941695073415930029049112915677437328809)
    (runPoints 33906925 16939 3283095552165 40 12401389754834430094770063712838014702950454911527174507540840629201811679203803149423570978023820507646884981048114552957481488488454733647920500758709266080000600999301746521135170132470564495798826369165915689383849425983758163701186020394935669366335361368658498439528189241162536847106179267045557642904508778805350795002579796016539965455027908176185492298335776112229607586058540751570553724828987914497161200513768552030714020273642015988947334375335802497567611240368306668448592174921514124))))))))) 2851 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 6000000 in
def e10 : Data extra 234881024 := by
  refine piece
    (.pair 5132 .nil (.pair 9223708 (.pair 4794826 (.pair 2486524 (.pair 1269220 (.pair 542370 (.pair 161418 (runPoints 33732743 15805 1219075717010 39 812058367296813503467823724643714617714644110865936506278241308947508471627388465636366892107046707972844045293099251513715871041472962093430845416643949542287052179390333465577950054724198769402750294608092902365571978092892217621553815390961294950445154509070048477682752195237506067772586234107449734989005755150360332924747909237725379206210942188913943178773464495928129289157414233407885235824763522940220954752929749328536452926563937910947447861363450299078320068)
    (.pair 230188 (runPoints 33906925 30529 4197009230705 40 218228244356551099595404040986523508721325602720590952035707766820378827166753466795900660396860794455325386156974717957014521113196242042278575269711016490345632250311700269377830085365895220077198767961222001672939501638010367092829985449078976465556041159268428736626324460122476269579110092974433706095434393419726182945684576851347154389921338486872816053870457747222250535975036978955867583546269448112692684643702677500771806403141129458331793727437870375069947073758643743075548396104250419977807)
    (runPoints 34621911 26523 2439724016583 40 263709531216289635839917137928784385547721082332918571052603894648815978927457007095487515936767307515769941235817696676461218248671264219642507787499803535529959375253127146761383607966038630280168824616894801638080333363813788462893045730456659344318716994503576204632932023016653088090706936537086656931311988495034925982029513822463288365849345525956995543044311376299122480884398665157408203237757783528268507103725360459151431831534606475464098634941657474002979958525841075555926801235705)))
    (.pair 328896 (.pair 139590 (runPoints 34481447 12865 1265866546940 40 12459967575862781592046952397406378877968648188216945237346028138548299850284327998406267534430773347998359243428233427672322963737423147817799321773815168505063604849583855810854158747910813075523721765459309768177329225380437162979650618135061384643528464457820473865698641730784419073920877676499343048590066334543078772577935166694916147970673762900316947094482631539069414259858905104170096641131000646803774886935997844016495112761961364792512681888235902880269536339764206648676)
    (runPoints 34212500 19725 1412020062225 40 163019157193228048467772398388852907339101219593387039663187350750103906678438724466748267971839755587220404459102028792534493472995712146188615358229138042970161949818188672101227324084372123244952981485168103839873579749673981230325739456107413128775580300663154788229730845850450224361297164572921868253247529444551589554033065104563425406606080994136424330820531992250051306467859705893309656687320837264884413132253040783360913186466866013239933260459945316005186091534301515709160))
    (.pair 279672 (runPoints 34779861 18349 2938344913735 40 677416123936964397248291647316849672450619645089667049582377448077195629971782915771680691585867933568523145976806632002746984933063808982914442666655331374774911738371371764837984900083516409701964520627475256024189922249882295991541014198267433553373085733065580080082643041986091669198648596233775403356557646411408279664721631155982165127009592564953162273172138691357638777623657674870584431625264949999790739703731201081410208283465483408165879285859105284062927515767492546775326128923566009)
    (runPoints 33800000 11029 1076499342279 40 3883916982629175014498608420154875358674700131920426483687760296410212684315894717151753312519662794375947120999158458865499725052589265814192434527162581247406446962942721121785485234687101205302489399694516831607690028851628594213431225577804927437910907017700899234959513726361889272671479263028613859971152857668824650627022323679341704381404104591551371972342429811608288602479558509716611720864481891130968698284848222960548688795031415623081668373236305713569094381667957974))))
    (.pair 636900 (.pair 357000 (.pair 181808 (runPoints 33668976 12173 1854896006278 40 15424148046701593769188047278551136774868128667671061783069560999446171710339639001936852517384792692404583004910180278590985691259175740400372772982965622392809765907083670088104898594807204103392414874781700527117532224102906136981811491839380871989540832027560510237362168530250116185877638080767438342733966573321644156311729387524052060560953830891135743266993632442121571696779619084756406362969854995159769588770262754300956442759279718416314969657133503453357274524007681163864563342)
    (runPoints 33786701 18067 1283793160517 40 2842289619485443522377264873246073992854571863352827498611607954837581845259251088925607255205930416967844630492812525761916913015236591290004701267254134780353600835039133240425538148789824780951850816395142173977430377450325121033722545111450973149358733050698060679901172110521581436322675323996726174200988607679104008050606117004947392452654635774798126389396434590403214068863582148173653225270256897512022614046836980311668911008564349432064381682887371368640640365600467406178))
    (.pair 175500 (runPoints 33673640 13317 1938543358458 40 15189581204651755355125798851980049391553134499241783856666187099269555509761544568750959202128758118704910155005016196774965931534025775159797341647149351030053574069449922571139260298180356894025756572633711292824827793405928005888825559558729601974228778106882009146762091245714383645861707592021611250462525041525664390271587025980847914634455572862701992825219942685294908785265406188328470681090967816280346264372884766234358249296786145265956178217569392790957754555289138698773343047)
    (runPoints 33659659 11681 9888868553544 31 325299467078229110839885977798277775031511978710631049566071529507179568142005720646803149442971656615336658045493134491748346079713735805566583685735842281853603437603403055876425560403780317348643831417414064600802335498214444541995630422253862830547355816328411491969417958568599698525350662893742713185432936290902664682902790902455968203046805809345965560376005742524673153469089126322537730727604)))
    (.pair 309236 (.pair 135966 (runPoints 34100421 12961 1670643154505 40 628161408649382246389567174526834430687224588813327673445111890131911848305260091884803731928451057237540379928273832647046260802938487677489053126237283435636291579135420596423658965028718221316189099227745399167708799585614455081008234983977738804824144625222868779095274753353116528204793883810682450828374086611363081980171042426582962632122556727200276728103635656589937066851211795677215753366545676775408210362787666659187201581639801456055761888678425221886967721871123529073123)
    (runPoints 33776028 14221 2833688803828 40 3513175613014476370167594244665033472471300298100736648033199375538375139051698560728687751260288824639752426181554742862044853549385692009535754204346785850567730338337862752468832411936592586925879198489518961687019455111804483247445306235310291930869615246443912539519586283759195960157162488427941557184570516991288311271572033095693482723525505144662651694916575063231245915864077614533554658194306022325978082606147818545808012093650466064836535498536510484452240239625287289254466605313134))
    (.pair 143964 (runPoints 33889856 26461 6596005867296 39 3200790398388496457815161310651182812824472218838311450191312782755187525674432982243637851725209322111482175033514721064245896752756270462057590168963444782481828707331378568243595968555245272316042843006609282491368758111924647062627083350992822696633921973393284022540104266091102469507157716271636230745190666080383172323702367248171423565141551149161718387823377569944187215559924234931163439127890826460478519095606460694015717373587845565742971255146127540995821114871074597850875567363005733)
    (runPoints 34170240 9797 1842669097692 40 2170940550203842424246181314213951586889159207840370964598986496228847978142230126678246354046728602715426517420537996852454661670894255112824100555138429967585130879833518954714668647853485411950448990114380255825849933705907048891233174290892347212817585471578341686614676809927250446628448223394687216743672036022610165777550242244856014164288182755164222047235950172315126109633539369757745175587988276960938020191829439500301817962531082616633082838221964622719595472375899003445416851)))))
    (.pair 1167126 (.pair 588626 (.pair 163710 (runPoints 33647614 16293 4166959776048 40 96922583804960458131889737264730922563055902443821989356591097664479853664198078365910728500893625358016100535156003407486861796754106675326049558890386563268098431289861851385634938014737325261333423403813037753555848759631624968079539501064421817820593242807469791603423590267157374481815356383266093089615457570829652498835542016219334632493752585577958533493081635230029852053901100111893588967615202708173633620701510403521021973057677534267927244691284014983837333411495581033772497621872086568653)
    (.pair 213534 (runPoints 34610514 26913 6902460863256 39 15844191000938898646723489060802444721600076994418869929938786470902239489973849418132594795276639332000653628463528719573554052060115145796867549283896555370650750193798796186185417752521536684139708709195466196823353975774875882969708956600757819023576910312719049486526108254011978944335188079469657296051788711705621094053081334144035230395203581137855323954269193783400219886992785870716595624656388263693854958463355979791281015300189296819202438949825398055617762943203063652959139047687984751)
    (runPoints 33582939 17245 1821463754665 40 1270749641617886245434494477040722963563154452060955616833751348330644001235097189269125904146307576194645428628363462277751756093356516161872478859737067985791344827540212487460261078650316622594047763261478858427363718599825208844326353629527572375155442600350394427776135138959434670753035626668975369887856020319987304693809354532982515726498862918334586215999406626037477414598669858576056547209207668380662104482495120800182661233390671013409162347846722803200679757225397088876540398)))
    (.pair 261184 (.pair 91168 (runPoints 33659659 8737 1533133960529 32 437414194630486732510348178111150491359553144386838366622657428638981149964841534384553240214879682005289520729706669257928042678669798334384702362845013163810946450267475848337499676918256581965896064025241702707106435161357331525260855723091068666013732675829608646969215896187521874384342876332099037576879477735107880920023056098990277637515492182302678952308882278883078885709170962829)
    (runPoints 33560703 13459 1034019895846 39 18567782933420629919995183925584960733794799890986419147151185415505158381030431591569634696324617102733163091295661536324185291713472456538857147126033208909604235370314624549032717027083913627610111790878969699064089540371405852266388204262276450023920377107004748964777935357819219751869376390400357472888729921375145146957260511016537646595470089129687206729703654070141335527901806034354414639642825713369799804388103303944225358868128352745856243813738155211274))
    (.pair 191946 (runPoints 33635000 21037 2019876664021 37 35918953608998122789182165386620326993117233758235520772532776487709398237771059742151623876494626665185691328674734633812417274893351107187378570068494467001134858051004356373303761103776174942667391968293592449134058633716628553027462975956606586851630700596709306912761539760759575392781313248971957513066604878794222731159652719245535892552161088701647763730277777921880608588548288183151095947634394847715019678811470854060103048048380412201597369763)
    (runPoints 33600000 11565 3448553483565 35 910328829900527489224186834850142310862761922720247940960897316111176699245682071300171508831067672050599913207379015037747248556610635716894928495903114269734138382850123335157227644015659066948405563400434811553556471817079453682798045908045968122666958607792901051499185427436694593924772269824501845818213037517871066283172868805827762077702283941592934531839017618474694148684554710547556275765673210751850365107784483164719004259135))))
    (.pair 647078 (.pair 360758 (.pair 187454 (runPoints 34013781 22253 3012749553660 39 11101685318016380949079815130724221754594738914531051962456579061419993428532780507891127646162342192791248498903164808229337504317375048787222353232272473946490365627733936831993788565594459212187922817687536260017325833064216741362535314159035641682545212864592182544937527679621724424812881980381293895788043495799547777127740829553174091776193784176525857909068283397452711307051683486201475826434413017050313883148657168839698604072296998316152960974557615302460546627676216647492)
    (runPoints 34184997 13201 3335295077529 40 270828177633635743491634084138134457091578405247944092386795677466237401070984219838518552759361019856709750142959042773862809558865965217178446459559057151458827187876732544488226395640961416313104119595882030869130851899588056641444744004351650561855107410805312111296320250347453571188221456575775104127758316919469086726209765130603762295024871142083954164718036302281231306372807329383908518031868513500165754774286636050424458988972863907739471644861732285977471212553945041860584503499495655573))
    (.pair 122086 (runPoints 33603115 12541 1630119185790 40 147820320875676391429732663187154189796936701746808774029479780979953515181862639666971033702373074893120640568395418345970719742405041377961191638830032990199230063656362548795206645122899787885924506032479633121234177171675737103034024127198069520826259417790261984273734582983199444257262806901476899590301724067359295970272423285769165094265604329844103643505090445382175361228466248951978072694121878265508973937377373885722894529584466354303408775368934288721860593080254046441042822)
    (runPoints 34547825 19329 3474778930302 40 200154916268082544389252675715947790136301303321991512874439815587044607567918107368641070842523314111398227224846100905817381747729040827879736547663779043365693097177953230989900723826639067191438826241455172980047086333993986851915558521828086426322960780797920265482541054245664173809918801144462905164313910265289340571478562106424520642456641374215696134202826718177662071636408618274681940208251391538374505329181352486032274586890345090188177324077332810909295907055130484956180184102932575681)))
    (.pair 231042 (.pair 119898 (runPoints 33860761 11903 547218249711 39 1544296475766121417217445946274691261623765998198843635371928762344713631957217491563381437915486668376755013723579947972654233230549165515206975635458531404726892326230596852840162491271058102162616727772376371566911176318516986171856504135555988590922040824823421028194017236673081883034574318705720335203120351075132848960040544575043719657686814831963495195002376719715965248983007883450960529942883066840509139382824083535435613641821002053529714392676)
    (runPoints 34730575 16381 3631552852809 39 675856363257320430904457838087716897348937407208797945818946230900892914607564124759688320850614011543809422650517997471971716598258125980637986615519903674339749826117307386647138171353653404966230626139604904863593080781772056021555890073794608682470398832431528661250220473991256750686782944767741185039491325716032474327203967442600886299431173464514113694185282298773210589415830664447542911979285962582370204777703694610642405264789091077547919907513154619901419937278522068422404561))
    (.pair 106560 (runPoints 34032640 6981 1405370534802 40 116919215065390935033143733559122597180602726824687550376135071450552570446176664754360509144749363178241205473180797805660357738878457742480700158967540027918010088417901414873144033692896845659164595675027919938552361256698319647131310668979549587840306700713531614759455122069838521310087900551967341319708607702029284647430975822684474512651963545437690774038460226660332005360827442315959083251472127174891811944389230150261516682746884804625699278241802427126772929186415550309841)
    (runPoints 33589647 17905 4443163028210 40 708860625344581230102559733497246918146083903826929980470784772897464843377479655979359298206649051642322576193387143884683409703198827540548149535832851768194319628194280781154446490292542016323105929747285225994928760383705114763592977897793555681067414686603957897224725661786239350639769814732506417612038308525914407836395867071006746270442700452460384177619201600268650799794518957698681799224948644082789153040174832623901934916388961147115235705372281242767664997218136557695902216509865186210536))))))
    (.pair 2467968 (.pair 1291848 (.pair 464390 (.pair 169178 (runPoints 33694375 17793 3346998562386 40 57100024321031532438029268406583121525991486358437858333141863600568009468740991998547924944973531643609669541098434548226284339264343336666931395606167718916962848828940310423372836985551655831823504357255304449541107823557670565433486332952480481309621234366789929823178120048547848092771288461971979591701583035553475904289792967598676323827218805310898864612721209722058380449577153639099099552871498758039459372761070184800662233318803890681203613957690176597644588214062932316292067623832129713)
    (.pair 167616 (runPoints 33615959 18237 2583506289063 40 1514638868985879188207032870269811314822931734819303417510696358821627467128867670383039072085366312575287453774491950546214373647550487425918285369505217395786993178636679933426421669369960494457049528461017273113213596827255020605550932297729585386335019074992554083612796925169966719030781025013268975625612957314301650297941838334895570452075469739358858428972819658861147278073945296710342280055361805047547302072613926987700561385659530477968708487227356502190835645089050478174925295288469)
    (runPoints 34543665 9561 14455196362041 36 3353625491189723384608614979897586515610039769586784374359589939228535548733861812532416769296990139065443224440937014949482017338089386656704401753571158884688923414641789941054196163858778744995166934759824312912223099176153950056895334794982104867964225887565029439705600505548288491977778452275794385961751228979024619131184408409702568962637200572849774751689613970592356919489576399038552771363342272214048640957467521280993490733908590424923411753702388221815474376)))
    (.pair 383280 (.pair 167994 (runPoints 33779200 14141 2852805990486 40 78892202723723887997979983376350058599064365838811454942284422489290973226626287531535665431358101475399345459655747160160461446487276866889964975446319495292885568364401202289015212652375402263818700284563861083131206054370844740094351120490745662686293653115223699869389259793087956745378545618448231819921309903719629926218830314316325156400928159844659913703238911346867886421805332000765878289290060199148589012059609500380805734038001211463922049076673819301474370754832614708865260249191667)
    (runPoints 33640000 27016 5010806216064 40 1080514974977031498246995807699595196259653998245038614983399208238297742702509398372039991970442611884216158982823632015768430631202652991758834682892990203541614251242249331055672826224006260555977854197257180315679442395850341142489008903373958399251083610412036696194102287772549086091311430934772803891397474909854597876328435123827872381029604308016171852838810132044359205337306723881798546750892700938276871743418628038489618334187715732506611696734941331871763003399059924186441814594182406664865786))
    (.pair 229072 (runPoints 33697300 29079 1964918511144 40 179561941583944460977294084001817789440315347884666389820563104053189190743662280169337971453837136439556920329397100507270455931127869747152160150842378084688531228088233984275242254143194643136752185734773180403800564175774032644058581933770503968467394511458883000293766301386482348620909897685874241152567158724171748629024147546399833349841148205573336974601345442682713468418114691108634768385828974027785109170824058491101803866403760903800707251918071040817957934460406315937233873619)
    (runPoints 34068034 15049 3949496685883 40 165558310409480514345600133427640871523566271337580206475557218390850093990504487980409857684429972499420742779092550484241485268780703591830076582140027258209462886859866221573922612098703528615546007722961701696224547307447615808894408465375107989817417934968408187026395469856122712420833581960942286095947152122903174250426178912131860939313697222941267809890723180223528904339413610776630515783342077129214544595223122769511586074633671380233907730398800005649559040014404299682774510556722842371429))))
    (.pair 561264 (.pair 246444 (.pair 105896 (runPoints 34028049 7959 925269143673 34 25306279761189094760906858442926813313156698417269534205843173797348324850128363475244551503679370363031007957961985144544319784006483724737687406167934820089445205321495883419325452968946841150915980025469368174769314489268163464103752989215893284288215103299358323304012820065201908239923471441967235794327980701679117092620294334624520389387084329944825962323740457684738033382621569663992228582090604261)
    (runPoints 33786701 22931 2530956383700 40 66353908635729905916069575481226964057144227210200362070861944734746811272652747989615589044245975406680691340699630581682664478221646927354228684199196770015386112808542872257398071590409064439022050612188679967424680202928317328040335585904286946917082319708231372683513813779652370600386679266700076158425464855455529797118896219037914161152470333375232228591887283035104283909524477438784629674810200052261680828311315628640740064390239836694555537570037186833359846295454453849252874909568))
    (.pair 112856 (runPoints 33930589 9415 1425628780905 40 134618851863206614744874561825858476251722218408015550629858675846461194018294441216570289612245361841068431968581583680738003981037438602161454991273094527609528472455438891169319189243924141937235751182608155352210047517386617074393700110645676700128157943552452600847883302294174165079958554093411438659867804053259527669471873967365963796746870585104758106653333119673209840897546519186505440146979707452093838926504065309183943151399758189765839689333801642380414512336282112757268)
    (runPoints 33988416 19369 2682552383014 40 59308567028738736061900647463851140183826716724905114614983912973828859903709791769101135656161476565549200608167192988207097562736876849739112175760838262093354147070513568874737877117078943509235822048284415298593651013419232780234416794025954080771899793132320118728028898806612810603757573783820848486361786029982768131345320254906232139453088349630440218747737597694745493787747949727013752771480493399375934870003908260448255086351404127447697379866169307596129196680602873433399643476312966)))
    (.pair 303000 (.pair 173328 (runPoints 33596560 23821 6370038426941 40 79234848809725500243492111897685176448278686645416487075935989770670773933831485679106486464983486632423952506062774574239521734027206066368805830410464879702298400721888439783101769552678087104469144375243617869251648450927892639348354951214824553898352841504636162061333065952824134951923160910763918911111346370556792318749968003456924058648480420999909095537250533372067194373205938630115139814974640817004162825667691805358590777907474230838836969541346333118203471061911250581219716753856804687901147219057)
    (runPoints 34610415 13741 1041175810493 39 603884182604215339472440595158157237415922011214645380863119625631022562888621083978165764140812647735315193888195442876217739238505539010330700827895159259508881605809389562711675390095005138168446258086864261634092839335358138633456096944061833133205028736816203741536636915460206073309357302284561277586316244390052613869280082153337426531884224235553042898328845974040574315425809907276325899930343630380855976497102223880420841798094832049836865579615560625098787))
    (.pair 155706 (runPoints 34142563 14137 2441348740769 36 63601254087381659309200178534042985335540045846508718995489541565552121710261328546863540610700867338789009349712958479926264279135067968910170205608464331424141738562677553787447691067046747845284856615060012254189945217983688982424820349408509810748170855202352173406160193864425666467846362617928141647944250256758851430463430531282104353779016171534570529298632211420610674782295061564492886072004655631529418877479182475376425585400185168350)
    (runPoints 33669792 12683 728441725451 40 914485825428656780765233629137162351572182977509077158836796150077109408616811154240817605901981923214439748245502109411976128021200813677650586801814569676461756523087223794918086628525509156463265588747530042044752067619100559997154776901361293317469014867258772529107552776592714322625286392288005310916966373653279961841998234322500603885851409441364771506486892959464810455447518343758235711504408664319807834398679965228555367173054779577202567812012069168331584603120)))))
    (.pair 987932 (.pair 417350 (.pair 133706 (runPoints 33785505 12151 1333725534865 39 5318500960852767831179292539520146369832440917294387704496212740772382610468248417213177620859743462852554870245206041054920755605020496752129439044950959705231131678153221580632140323247439916385221980053380524254444679625325368380962959104669100768597342894952482064494213760396281017076715235489542564416425384793219527115510852930229463192861145330595412349324621099537291653554166844218001403252083342560207281001751696543810388032758418499516689780789300496530049107)
    (.pair 142680 (runPoints 34165625 11631 3939781144956 40 11124228265984436109302895158186915944312853481354523296688912539405757066283543898253810464574222211808511353476582085477499307422372110110458328765439051698363184572447851954888632712770100795079532292683171331107360757975709145986477177537709790250640610380445364978417548499554554767425502161453823545004804935902162819086719480630571082027047714957582796270280314748959811304781669548601077843488506476596218681216095148731760684842477079855447961868573651324450499496716944413514074271712038467512)
    (runPoints 34040000 19225 4919852005325 40 460878471979092636479898800055181532054564280132663070754193066646049227563368343875495232903020920706307258219313397201170325422456651871417349634741086734749122552870692688164146787645471701684693768609883958625227836197590252648984575031391468226105124774980206710159412755412436036927178904378153903818565295472477551638482084678839592560303834664022274829883476143349934720654710058816806214788939045710105287788309500348895921610304855262703934355773994452814355517036848832997312037421993037650767744)))
    (.pair 275434 (.pair 185014 (runPoints 34897148 20103 10417306149285 40 51311782786794706290750958251608969604216026625286529717991125037416975047996600872861290155242090984556810336158598832963995044907042033351457125295825780770915660772990861379543424213242313893491417735552699835091511152779901225045520811075042638727618590034203627439070672523322721482313534530547801432295111501313244945444576462232453918317236374040183854658608948301849196960736763160798140579533515548767873649532620197361353449631105366796181489034434818609514695344247623682706445538232163502054503224082374791213)
    (runPoints 33753139 6596 556402935004 40 11129345353883269161438512314714965284940382687717408889977286224599348949609039182148694696893735161602410659871951375868355192548595397202947782142465114003610728534771845768239069888853460008221948026428626108206839513224968743542779329557167506607602733101498969275067765853453645496995748071011841378072605741979366598130082213815313375011641517909652499882518990991415587287230141741857505635776331127369660569424087668822006240481096850724054476840708614614701716))
    (.pair 163170 (runPoints 33575584 16129 1720338898025 40 89077696599458268296336976284947097993804195910548950842383558406261552780292933420179057621629727429674961080950508213312488303325095600808933354558483516008212316352656731573552364010233665880780890044885917866192124226285059348156842893404093389087175992246433405836963967636886797286751350385027004399655977440698507287767521839636150082196605879845663611424174632168585186017561781329149327966528777964669206776983281603408834108700202057312296765675015328451335930916910361086133711)
    (runPoints 33776875 16345 1846164006995 40 1506094646989344108443658080615734488364950429356863238778189644537186004879078048343439263746853038173090627972031915012192800488601455252415969103014156463487187294154506190481014079973465981824644541028142540796101824102229703280978501031899996155813246997095200014420540673027313548311333384208327165978722449798227039446356314647570331889682955603024261791975403904231100787840553846159678488364368626027270633702756441011548942990047737918379870216765973902039981467319380358450183393))))
    (.pair 412932 (.pair 207654 (.pair 136764 (runPoints 33813450 13195 1789292813945 40 308602666677867109983513948463460572253740084484356327842903357294023128783607805225318030351249316185937576584132645642231054541082838009779423728633572473714281222523877982210456996522389163760003370406155373369268414550768048739331839661147897237182676544025142875626852884288929181489354006426340363681057980317490660834508810332185738829502435516985037288035066023432576770232781869857264023477689009109510027652672769060508179070846583645877018172684126987829589961598465)
    (runPoints 33601365 6315 69371146539465 28 102309217180665984781277715555654467315662164678185916808866548803852228456239460335437976209022390970516476034834278631838681242580509524776499892665783090272442166396312412312210977129382441731397067390322746789640414189882627091346580173505755856508409342095623736460530635120190801190099083594702126013356946231577116404673775174361673062884524024139754551783564916473261974747759673))
    (.pair 90361 (runPoints 33817590 6403 475735523744 39 113216278139867106530607244851000858525976668280630681456623084245731164999802664477291507993274439957390312551490513065938480756518739247134360978300316222873618569125445876375207616780862180890053251378929505197231112662591156358998291320078736769397368169093359165569186568233725287298470248146715739643029503179570936932219095990829834010299035565903713486225716915832183504272650597567433569402279462882053004105497555638994833986461397367792309586411)
    (runPoints 34241428 12411 2941314364296 36 7700817024753825057500816816062043639302003895291384451904018019346652621416326333183788710163618313271619416732955294172090307606060736114712361171265769808510260086119327437687140020673460539853329726380974342842813741636883285752848765665862928588391484900043739811336770658702518224554620435803451765007044518438586042347345698721259846379285343057685946411260027490689709822024085549545127372274834675644670176595224656016890208676536825040523)))
    (.pair 253300 (.pair 102256 (runPoints 34621911 8539 628684985070 40 1396972685670740283595518947478508067293685302385388899661273746798554754931113717929333694115123002290834958110807401238574324084573547299267791751497234751813370596822138908789139252146646615701529498684916674660203096494051827669789880687807380144943297100854086847974050244425429088805535137720874935481048339055935442469376013764917417164667156572946550583066051967117011874638035724190260070927189476455928967299536597622286452485069912669137130537878981360264385116)
    (runPoints 34332984 16781 3689496972608 40 16027637894166332428060434313879701393832969784976689176463068512771080500483051972970912838733346366616691723717094368156074219732519528674057948015109342378678816539827942933932394317780503352374817462547317851986738145537187220201203178251957274842996351279748700888994006565256315093027067861532778083528537106805760779011082839030279681511800136225266766660182147801801628789121840121484527997166710286121159355068585472829855064094835008566636946847708615266071641811068556518470067642493455684508))
    (.pair 168752 (runPoints 33583653 15384 1458109242528 40 468041103892509164559721098486801135758259357631091251625832648428756208452562354560688069511926056302317078495306625832214730914341561456807715802621951161459591254081212955192680820116497565661349312597653329829046528008494047052665582614894764902353871888704940846597851451680682461684388164795032537467654769540482108489316883566004945047537409356672536439823767278933449814303724646476741952724388189217727859830267758804263065024201988669872013470006795847913261135458841399748062)
    (runPoints 33581664 14325 2450390450625 40 86854058255103640884931088886684827828272425914871546581142116938792040841432988464467140329164070645915760028758501903172864096350408981505667843988024682051066561893570701091506568725844480063824125795936477011941090573659491287262960419203952555913947775575075679401468622138576327180528971202285454311423026562378377042673297668102861592491097374300426210184142562435108943874247867671859698808897682866382385484883745907234288801951664691331036998413266723521239929133265649533057626396123)))))))
    (.pair 3932148 (.pair 2083298 (.pair 1037952 (.pair 443888 (.pair 162192 (runPoints 34237728 20721 14202659514660 40 322702581875003389202140061045630300995519816526970810408205341945499529263639506148790001451425407150873105006227974049471098002878918775526992506536182444488550552082153088295519457175811439480118790159352334565832219596887665076140320278262436103681244022239569863034951131671444595502219123169938414195757817257866798208122712954942402512764233968133461909677172885569160208726582399301899002571520168979228665725647022843940677885027890839143571194546061227906947882413913271687650166573327199324738742049676770008530648)
    (.pair 173810 (runPoints 33629485 13096 846651423520 40 51155128032235948576650048590936814127117423567900016757643809054455271093477354807962113194802860162547625170299367042206289207881927053534141172397905518810623457393877676066419264771344625498263096825114192445320599995044846794207078008156921582560671061002290152997169028491088007567850152078084225640736135776801498733998622375861372110727444125003130391334227408396021663368782203574972803171039806283824188010164468517924694560732667470967028302796977353942132313703850)
    (runPoints 34649316 14089 3500322965253 40 88677681239976944376151876913072172262701297549484039228502299951484879616873402802830906597607672902811130263258672808078440479361027610567423750774319811018943748673240832234898082769016028293404581461743635523777469741520524050369050157142471464202177201515688216897784643254284864747058279145825957552298061137815487711141185477255233777622585085935016855268849460619188465919430190770882681992264135800021124626074937634047818259039247371835126612889201284922572677685479668937706290425460069877)))
    (.pair 354522 (.pair 167914 (runPoints 33698267 20839 5552141896938 40 78398639694787421844062126230644319222480956408849201545694475380862248106251409349748322362376249275069639823757389488981296086848325455277375272325035900040361182770606366122491972564086522475007206262793340972765916201792444166806439588000783489586478524186333208249815625162342574978459335069881879408215638739344455541147262984089525790192552353824675164818843952283336347799607508861408734452612986128123363174938959421177751536651794804129370027321152333391195481629264016532911759229135536601744676737)
    (runPoints 33629485 15175 1109878877175 40 11576502258323714162027708774102773650383502560397456229908497953356326436446978744428709802744463929963545180495119434372421262427847115024625985577316729175419678513954560146552128083945875611346088325492725833324282106357267265821974391375754110604852025856932136466380434236697652516704358778005787136772703780464043904067362774072325422381253978356899553503600712527194389695686484670067123961858446709436242840491408811556789100653311906068758849541360655385953632529704327301))
    (.pair 173896 (runPoints 33826005 18019 2041732817924 40 73535069183013802420175531223342157938732541485543093731082311182588909448714546244867719681192207024190755492597420493136504318039711128810349365828531634117494700629925739681564955013253596574846946816761796807929835243723826632994965911774445454411912025375446820020233493238720026967128277896883161211641848625845738711903839939863214690496410359046158894805112434108745484730832549198141128106389927749215855351459922448330029487484508514471995553985466367319373587540329718777096744289)
    (runPoints 34000561 10701 846817642440 33 1020869104477471426523658446611133776201073635056302248443233057902339493916183290660826556771299703333335744565244036473720025626172103826851195268781801752696617566947221391829335074049389361395292319483382575840981530494426340233897662163937334863052637318282879124943781893986449688570150843775062883220330405115379334576539724853984570659558835571847243356496574370295953466084679622001741))))
    (.pair 553844 (.pair 262836 (.pair 117470 (runPoints 33792759 18495 5572824050655 40 238799023166781740516071696975019888886681877299569274844923711875949796375191338323598000265680160671573117282827941797005729807912853791648189197561602864303501067411759793995818744075219611357648893227298525298549940709222189020215355622222994217692742385582763250577760753056126496849921563725286868746809756393677882653980555252939411021767121316757180578454777350906192736725640515784095803635532893013004536077150784351351447576102860890007794593318513540646706161776768116561700409802055034768149377641)
    (runPoints 33575850 11111 1099356161884 40 836235113639592461002909135336477801242161429178381949084782453293866393932310428157420728760042460856186017060203057004147966743480601297468411401790706862825128957602572724771069670968745172203993421718772436855549350045353739371665286868299478071215541360467511757194855552526498907704103157529225491766665048145371836439251699282778352227997171056338026962357767960445156637112427049904226341751166171273336035680173685608299212697980214388772428629176064817036705131446583286))
    (.pair 137558 (runPoints 33744000 17587 2009045475443 40 34573214024787194180310192764926882803459799897685072289538952735780472779096012528854333279685770853524420954605892751499046918597293082512216143713510739680527512489515388615185651315505684250467140453456602482483055833760029479146596511921412301630107122186622671425895901486003458688516201046941268273470184337410932706840732643202980271336296831709260729371673038865075079443090776826904303871898958036472917781936457738759330152321688222425648493391126694784473419678675952229858288509)
    (runPoints 36000888 20453 2145865151170 40 3664501804438695798542484452744557761117303245935069460588707920020115992990238302253432533937027017253953787814367906163452210587661611992047227361860297537035447649274705002544938989282395307784445202229235149321696218739053173981468441932297844888593403647950193165124508682413779979327009599346511494130250268325948972494333675774048233974445563555267689314493750499528163207883266166123412198810007081092636448352770646837656393910116333722141734331903063674660084558040899195675618380318)))
    (.pair 294942 (.pair 134586 (runPoints 34009088 12265 1080283943145 40 2655425824264340735696887172888751039650585213123813503541890884143477010536233110056929560754068325091323091625500498964820748653419514104537272317413122677480447859477699277928598979598107726095055985769777337535677367439057303106532071121461024236205252654928227899634694537519633500020030551126155972176956513308536275037311739134447864981264073113771173441317466323554784098677328256577854526418467657825366130152778809608249367088922845726779554197855004818270236692741153247)
    (runPoints 33684245 12079 3657849797116 40 200018860290983165611381046293057143717786522039562646543766291993411648095618855652894947356564951887264280647346287020037183510258000524067250598935044045089405406048125021138406238052623857392686440196864762354931354889700244787936146293167946031151156635015013249010471051769565338377236689321601961491556678697906585390201760559968801300717712626898758186928629750343931630924234110397651501895918364815089751799305047012902633805124573304009866489817239253026934990552613844053225414973727268370))
    (.pair 109084 (runPoints 33582939 15333 2036733172896 40 414175769471416043072755005293657247515098515452848666982616961479965617841188562915789671447199576420456646670250226099824093973971693935991185253978202534948015753121827883919778234102264487228807590185917467751726056707586775864275980592981042357563186522358213601352280712254732969019317752127528681110187760126790075919256847634722204032421490411585545824073207388770433592870059598992990737948808800134245888802899395579210561118212912781214665164594199006025785181658082536212087703835)
    (runPoints 33953175 9889 2604227100761 40 26240058052358205764517769099164885423947140083372771540011139416021923567142787703528040795839391216190442741727556167108931673007868721476570503816783987759609532629585096731898549922767803103352119711877860969811020561472495528715224573465894693212067453864545395134995846908237715525416442974919806835142392581536726621137606809261002549547180614613521433348966229348578892152319053625102854423440967180324361248718083247877115278086414334378845226636661790667515702741226266442739111165457057)))))
    (.pair 853864 (.pair 462478 (.pair 164220 (runPoints 34571999 13903 1105399751806 39 6076636091052898371756758745662836832384977239578385624385412229175226907694706340145454997658041222451891128643804798696193748886294460694909835195110568756934096011376086342977654094003378142337848731488638807363287016169337566162110088494320080030824933492401811207285452487288321192622879282451868259153786170274246159399028850307815365647562394234839060863044479341745478056705638743801632962277072160135761882779110146594043382267857677478473274339333646756317136)
    (.pair 141532 (runPoints 34009088 13905 2426907965265 40 1169054707055605184245491033383961727278357900223529533604218636200127824827958166197431536519580134136953404089678675791793978739336321333817202139756104336735044124904178343472719852891515398202449204515694233036980967151931239569430256003910546792575308398196631882236157238622975125073927047490519790434483950541614335361718347653193181912012800278005399013460617728797498776717573264017017033812486857257823621956703720795228719507258692889122621625178599440595849451156967039944713470478242)
    (runPoints 33659659 12031 633654326477 40 1231729777030783154916028958909220928630346843385065894533875639262494611279328669073453050204057106217173884752651896355549752605167376078795091835583114182591593015017645770672247517568410663764647684946256199710804367609504201430820177129925411596919926875809357830456046743943011897789514863521437679986073532938812503943791092212136044976223885917920002329354201094531003413089223097932364632991715011036670414746931076357264010717153725601735618216960277019900040591)))
    (.pair 196916 (.pair 71006 (runPoints 33659659 6401 2024382449142 35 17800494467564334421907778310231236154302867272673939815260484359440470966999913861637691092062469793351963760769433258074198401057061272756087852423080828575499814780076683394606134085336482291788392239843502936119011877925556304647824719099784013290259300356618039654498338153958720861157845187943860346313836893750057055851701093072316933542175055424533289093210142282477134858542085132959159305189500833349272040691257687584972)
    (runPoints 33874929 9925 672578205050 38 47654540570257210878764694506919726769028935855219827198678333067755291476254926279304143304645609133453952145613200086331267260985819705749736193214648079620775035830439592847090036166897758818854780524398974985657048364079371757372787067408895656044362059110634853054897363868641034614055899961320368037681140396842873958516758406395624333405549186498564978546732906706323525243868579794766287845733508323155280706339554113037470747864684421555820))
    (.pair 98724 (runPoints 33763425 10693 1736920588049 40 126224064899436284772889173269325053071969109790803754067052538699906083426766989047062706778776869104419197363812202945318698573465133608363250214795793847815008416327405146800998868185563805842156752344699582183630687630895478189861421436267901605538400926261314437081884496476041702296387636610105743318913784768420584192147183271793668288554953047488079758220959844701055979392848906380901716913364565010156184096424868276433746717032860151426165458575972054099583537196483855695963149)
    (runPoints 33658963 6851 511137099213 40 377328464561941680141138820927046633120997704358073921411742162913614870857813980614230196111304171150481942238202796800839205229628718240702241884758284446639155954811466877912528715895252869058383712780019916190171010402611687577552015289326034221909203093565877556917537766493143187086641401087543385756397824528877152937000911837347253706087559650655539645660773884293249423312357625680540312280714371241761811436275070722848156596409668623387518605025856900895665))))
    (.pair 541586 (.pair 238740 (.pair 115236 (runPoints 34028049 11947 1794027467440 39 87840667760672757765502874229495771697055809537689098252711890203325109853264839484559858921274703677427120789272081958209290424082542295626283732069284424409958498010405374943113738749153042029238300356598961798758502469097076760532850267053046718060680875301961742573999048676449562220276949217076002416687108927127570936029898303688352488094350711357403054614992279964496728566162470688316333485730091738888216218212849461260926947072713278965145180433085460717124304032085)
    (runPoints 34375000 22383 5764379045400 40 1236864277626461475916757384771495813064028926270828135641729569129437589867748494582523693676798602365690810391485383232805223177538462396573481712259894478774886299713132465277847442149261589175752909570345029580876619132488631468948779070255723729693294871831490869883716806981557745763447168884056847058871013764780138128737688456766536164588194621096839865707746835878209146677989771518015116598070277707524267350721080927973707767533594490226232776582004008527220453719816405253269994077119818322267817764))
    (.pair 183878 (runPoints 33758208 25673 6876805645181 40 28169729170500334533035261051672030767583108210800529360912542891351005188737201893712965733185936851889045798289032792765776747340440916070521363610603521899409958242545018625310522491636643113204754924802163357376656599805381153217951280559643771146780742789052538947687246118241380912116776664951041810976295107919596385231370174778529477196058695776155232328222537759900437075474859778880192169488756419929878469184133063798963468699679065499008864318694397482811885329602650312652834932313426704765178642764)
    (runPoints 33728682 13135 647450761510 38 7365515483553235479950153859677120328663930169255676212925935599344313215408885301066419936713360800061681676154135857382275186942705070022491194379536135643515772659062781569419723186057133362020498645354860483277031799651672063731711543874224988168263796700368580419308450177530171627586596407000843814627185468552629566662474961072869360435900604804988006324942043697024391552323829552666358267241813074132951485050361523785144392629256520589751)))
    (.pair 201090 (.pair 88570 (runPoints 33610544 8983 1352895332906 30 287208725353500113942417333349731334657307267591315479857590181351292878747410343774592410021630963324180402420809062625009642555992757399038107814840342280442298688603630723974120161122625234945276336226239439167967544042315250499986929933596894353755426707038421243520758850195414036166816960750723861585367647562478600945379114589052003679580631724200646566598)
    (runPoints 33710040 9983 1117757536368 39 24878425708706511031344630742368920927013273862069300982251867639638136994355235288337018681788794117824234553991554040734317415738995826881224534194483059057533827596338851165492091051644434196172399033022607575717226709137595519662737318009163720082477873837744332572265963697047829594157384411183523809856959334910237898553484580750299486797944695512862091369527922607956619346124979938791629239367481965497023989139370987462675683244546908517366496069496446084605072))
    (.pair 118300 (runPoints 33816224 15349 2905350767953 40 111100225255593611960247137658986110842492938411556748033503935048587578332344136542194052515767493122485317414755363020037105929975250739649498103598547889005484168941246047223421826495082039366106929001969437941776554443652195184338302994586800204758234075499724154899358069050694391591566924016652002683667167636958787435046925552814233405196321253416657042324253412249235054846266535549765009228050845954867911247343698733185573642570161075334901729671946071742557205890645400236262032912924822)
    (runPoints 34286560 13045 17273071069590 39 8507857444961545392373605607841080669873366803822927160569142247781324610467338464765869335670887118202348313648560842337269918779960614619888295445796001912899767852073383824246980737871988616154798845133015970913313134334728392901176921942441559962915798421278017160717574392675350472459547465625855369903981378370226554657629430286613918574424388723218410841159782508296070210691709309688202040864885389417450622646562924803609243552249606718447844117051494726880517502006847548273436273891798597492800578363723))))))
    (.pair 1833914 (.pair 901074 (.pair 448752 (.pair 188772 (runPoints 33860761 18019 4276334218685 40 169917522573676122571208423562607433128512257845393477546621976514921032093954961822137014708267378921142653586383864227762584393456842999011252680202348823633363179624547890241257793327973327400457676661719365698789651224729851676376957703453034181733241495555566289142636269474955305001995629359256666255796451197326034424328541453220110155345336338172205039849975974757732536010703260817840331333143138211992794370469724976654522910097643852047847130825622880657083520098396590794221989152154209746627)
    (.pair 149340 (runPoints 33576751 9379 1035067612375 40 307284138035514151706633299114391659066967461757266823434254381027283003187246529741477347846213359975940950270158742963292296166165309370620860462692618646556825088323637256473016963630306630554741490490516905393975470033567735459904276574896765061824851719704926283834364921183759487966837627619353482574126254929919683972509510013628539327257945030178462003475461096324979604843370978284520847477847994382389979381552239333194488502429535004016519368266498108821873098887949348)
    (runPoints 33786701 10863 1340027634150 40 1263938392446693940308406750184281632459755531166480239542755423982909191739731772903512569491399038685275857248260944723450178579841578229123035894326439747116651732055040611073298574404014369884708784179221329195619116828845137732844285691645018130465315609081202871444682797719589632049200050676679909994596720229444374307302021690703837543767958968842131691061003706771632860060732309964545405601164349282953613682890686929641230963344887137208038003602961786603812835003008158461)))
    (.pair 237192 (.pair 123498 (runPoints 34514488 11301 972110878599 37 15851513706624236086443722636358540054895312787097879268216244000306070250852371453363330646100401833783145574925329076295290124450634514304402593871998253994430964492069052070050735208151061760662888802004130469527369676723692069548556747372722618692453973241646907012566772874494176277543069092853551631909539694633408010966561264681135674223869185048194208125895227917130289469418553907850556203157060106129098133094553814226520936854300016)
    (runPoints 34418215 6423 736665341478 40 1428649044989228417573015601520466416848085932000205215783174525759705880288537687630623160089430667386059547726729396095943201254341510301164916931305471411852402573728582925387325870356082110328547283581613928221345203443746199373298531396963922782963626794540432710434010707391324173579570789491995666974914327784030170342820708152216915783616089169388438943462864597318013213388563932278468074316015173335111436554364414415537148635924912816804147894691705614625144709358))
    (.pair 88716 (runPoints 34283520 11323 1332196026863 40 13753051004711681142918931860919668519140352057850159866273895704458464517557288652187093355754834368093630345515692449586335470449496160733162734931785856728329932802179682616446897225501178369131856172060776269965536940519975169124040781013178868086524573512274653005499225764443812939470322176637127202839517930228296013447539072131214941611196219572880182295639369276629088966405254751667932227228826822827149005002197950818660895546539079564566214169929378004872421961740637069862)
    (runPoints 33787663 20637 2391126332445 39 497253298106894610815830542018765256620147656694707578347526043745066739751698140755452110814667025618978170833524165896357254885461488558949780375904344569219110178398661388118694868156295443039319889953521809727083851811185268110648038828077114548713544655061593386551421985817439821915222332468739987384868785574349884144951307097591809844253265317393217022681262331767824603659121651364544180761508170374505694711475159621200147230189725497204799852075306534383791724583763288167))))
    (.pair 447428 (.pair 225608 (.pair 121266 (runPoints 33725241 8857 2920148338645 40 157388657903455721822777952852671066947894688719845037410118876336151789601310879211450952497438009208123725496134125755575975684258215426958723010791655857782765496271847456881377792359216860577089142431693845781480871154150728917553527981856726392925614313794405487640208201303499881142243295263096533528414910042545355930844140910442447049162193348339281171990246737415439184945309329371922585166565926513026393770792452179878251266086502721983035163268801749577521254934928286029211943866966194)
    (runPoints 34432541 10249 3859245576500 39 3516640935602486161802376974969301317018454216379772202107882533231746116742782548896415646267364889042278064294952451145543119598564748941276177817881347925849699952298297119706194640587385308342998245295885700268915931913612243787127454547999742008706414020935209307754470918713628707945330837820383112880529819295033844181076773953340950575318649307132816432980540725321448844422550084724701588952857485265096482817218560770969851325156481147496064990594732496548775642947099960640116726))
    (.pair 109176 (runPoints 34980125 13561 1174894242969 40 177216953347290618172706322206583899953289085094165156557994829611701359429241839403659765751475145767947371054375429223043703609559178219466087622540130431155541637107987675635756947780612474326668807447244286756449151608983305289065466887110260047222331896627244348138353704390955561467387834305964875556955501725908187644585871244649235069812411244092655675337430853544875023609600275126166211658623956029570642736820935267662399720769676910537770276595860886177731003207098278000)
    (runPoints 33753139 8945 1552670675905 40 4716060956463387783004305717928159661425490479452414522721113769605673850081175194493742380797576663054231494684969731419978042975499597741563998386666237545613557266933657804133744348552862652934577004859629208639207773804126422626140454908729004511990697592383375135719909548796803009581972521534618510337895775241028622539384650938193474033649339164572336214197377558674685591604823004492651691771355176852614592300012554212038004192746262852671032944528426438498839437967808759312995)))
    (.pair 255706 (.pair 143418 (runPoints 33640000 14641 1498932783766 39 157316767689587126023831264681960147858398991694160664086933852123329275988085043759890166975668622392897946690643008586734583813531534756408818243171907035759613715412232776267922445490146739059858782043864660193553804248471107810644821376225676775286915466209074319353498272460467608266761407126732536250814154253231061939025761962743750593225289879880205183702190136014862584376048664274944859084001749939352524180259575758598620845370025950542579221126000452769297600248)
    (runPoints 33560703 10639 6433014157297 37 13505537586301576838653692281966951637436134880858937581645433431892285834498618432028977813870030243304838703200309980216043426045799638220116732279108365869310885595708107814862317924794614317035098531406072666497224538215152282512091819695790249540384272577730567514236576373751298422284002171778187012200122415321653229856672194751874112420708829262701092091263908017570166050350256731709201623463546527860543413107894854159703998383807617257839458694323445090822718862))
    (.pair 111936 (runPoints 34150400 12091 5919592451152 40 76514153493232575497492456349851597962531937415265891958349283168271590801934703841103652309621287357086039905460121433195632300788641732028202439590949410266595487500504381234603520407275242780786968693618020642417246884787061758107327608194617198122987546821360588953272194743048335692040186742248067795995639162769028828966319120895806944182015900225212955383382949420944217036355663733879028445865327432769379209290189395976460550962964417197302108418626505941845198972158069958082816602227006204502359569)
    (runPoints 33792192 11511 1623181212432 40 154245698090098354646312719026390270853582768424673367537423041557266012313800178778218100595243821251097480332087597960089129345543456031181889949728520565172190254660572270823337207337276395996828773268689567522001698814277676836584992219825520215103569118138134605912356081193089271287040964554106499096198334608957798463762446768751666210828244038743184599134766478292125537727032369546242868597340513042499430394305994871613352688993354949669129022827919241262179103238328546218159212)))))
    (.pair 866326 (.pair 328414 (.pair 100686 (runPoints 33564375 9547 508588270897 35 3346411015832930140859643214581663594976185054564257656582149888821870993311493687437377255127577470698277853455983729947277799191792992956247004820240207725194328973320810090346538313011390075901906365236200701690745471647911145203617672984599230089151070034489226102953776256036290271248079778055053383411952753952003249675681797913781663718188570903491495538913979142285268310982928665676114531922136668640)
    (.pair 114252 (runPoints 33564375 12910 1218298174150 40 516537963536483756392037461069041034915216097196806059115699828582988629430383945904899077152140187900779848980837390044670857510559480613524689381610789947305276212681358799416809914807188620255376991820740308546110960805861991382635480974375928028112053997555378411433867878670673617349439821883954739492300925335559668588613337482683919579747767022828883092571226805676772706097523057106890906837754601225532120472128842140485059438798630272714966367741320612423688922407102968408)
    (runPoints 33704177 17221 1726925306979 40 359329095564590213673804760267122923046078179245741544788071822334389456751797721684832857724881216199351596702875853983404351287551486698060761304916246939631618119979016871920893799707043673045664588220551425643989807353931739230272093789551600880301017804675935176144230575140258512014770648193531227518548976904510196416043062680473153043464471222504905515284575109178501063046469219413061844294083599374718669748551082775386965612204556980016831203903454243095082673067436116888895050)))
    (.pair 292302 (.pair 157974 (runPoints 33630807 18545 1524755082545 40 383678634753471565892407253739992663057786662150607609494881630630886176644376070573289352529111781636550589361141809243249799298741101995823707518588369926960571483520943303682175564531189055048387624302141918927546697629997608710762962538105743654655298405880547036582841880987648132125910599783658626285396937381919239363730732934871841047380354508081452285984912381611924946927321407696652366018747689287152013280499156755268664354739609226786725670090536514498631618650622749130415)
    (runPoints 33883460 10631 813983564380 40 44021611770086181289901592088885409619012877261478972350490846533064611557974976506835689926724894624213083712449259608272591858353313183567068193896923369329423530110862749962156154660876297043546371524979229284921147322806565607707446386837804800441473477099308754924777324807897045972541716452603391278924339311117369978644918965892221005798433195056724230840515277565167031295339083921881606318752457368038416743936532063246592299005482763725255510705041529406714695190998))
    (.pair 145250 (runPoints 34659872 22735 4526160030455 38 2210364482273525138268855728518901809466185574502473984035036371276943181067255394854243599689275391542759682183699553513058115130528898807640816306722212565152273610783302702041997186135442061666979274432561423291473509497095250272220185438986857803678539580437269661949458012722949897396239924456172988160750578631411488870892100084020070374389131219572144081377977351316816890097183215075717701640274696483216228121831483026869139604750834251049945719104381522545989164880310627)
    (runPoints 33827365 10287 1967500497681 40 391924922138032086641880350115025044610710497974780332284090697487222563327278409304934924706347928782330177177837714529590132195013550119546194040159018300081889849358909171272516850349799491931567647878277867112789958748398305626406346896191816485756032107134927144641183461753240160678757416926378497508059219045953527363352275725020631467151996762870236746438462664392782362945267111435063427974182959464986812078800140304054976511824798141575584238066138487115572732920992103406527363))))
    (.pair 546140 (.pair 241352 (.pair 110540 (runPoints 34090875 13399 2735930099274 40 27624241852875481822872653731566926143205889156721576692831652219306002088874046237370681349874148727079307100661245464435037806291013452963810431411402231775886696896614527794304031045017132382997787437505447527009433021651588845196081655789980829801738327094716826326613224888120189258191086760957976333444215103992639827058094017896013600433979093981557375391227292754118999874005762628371606761566082339092390939760599444934389683960058996482197481422736817187342617258371036988093282580759455)
    (runPoints 33993047 8983 2177818775366 40 87605747316946074602660016315530557307845451755197615209409803186606337255036932290511618530085364765406360364217921271432568244865638333307197334427280679697409711993819552971657725833914078886508341406074940428430702745104728042537118324577435714695874848680869614126466405187253343926723102733669584577026646189856390031658501105788197527296966153351887851715325675666963744736449706045612074214035385715162684626706324504963638355370950516094297624019457314154168497320644377642744959765))
    (.pair 142402 (runPoints 34289343 21847 1485272817329 40 6762273694308834540341151418870527109634644518047714987946382184760898769524006980883011392746139460425348569262405639195821463874709594585170480359638140528090920437350568375225488975662457784579886761908790049290080675704207405318583288072744170820533721947548023357640101801149732450029706849615622979241841775027130139451563575981341221973860712845048939622251029613106012600282230670405628357335479355464939192365522807293841340799526130974170335956467796728036616360563100352875982)
    (runPoints 33892300 11643 825488618499 40 14935358961393753163297858779535446405540118168350309940979302436244385222306573740575439344409980936681839185389231362124232424422175881764263701560868792611635835237886621094631035641094675780290696440500794072424769476169640602042760299579257627649090478057763464700391321159910436540120751683400801859067705658653935672738855403373649184413167722010529734925801324929658956129777182064385661580006327147815823742208799153486636406416078009961755538355847589885813028606866)))
    (.pair 178954 (.pair 86818 (runPoints 33767712 7493 1668861857977 37 27991857982828428595295876092230793916287005486788152543445534395288198263777237246986557122171168542247397691402854684706848027794048035727731661772664290371716405374425959658451400101577759367982750465283141060513258066224629862748660903965216360169568608196970808032776576253566443060037527692280552598100868138956763864154965278686213399149484980369320304828467724969084122716063203129492599837173821394154158622094286426822749120555991919812043152)
    (runPoints 33753139 7279 642318394930 40 387805679978822414704439366263693712219821136733830198051949734808965415280046930252653708505859043809835291765706273478791524724616751405224177321504104570792268899330871323123555541699155806426973460552399352929201636545324822912072023603428937683399040436410269741240601322170247419212803753542705923765047316525530086399245100558341222337573701187632328378025157591532572047829927955652233378432215879990437464638753961656113733613509456447820850098145464781386250883))
    (.pair 80600 (runPoints 34774712 10671 1609080356775 29 14412084390453331509110873949978551895794349755964045146721556588865279241545649655843651353624418666844423817590056771836806730378374679646727354431130749634580736365831034645524042572034576442395607672077453217931678472734319290872197613860218022850942474882699266806862437025855638573847537703689451874593778695615927436780819967523517771642998842009)
    (runPoints 33626747 13857 3305826438678 40 51913796877629874880460409519018526352420501121069122440664534701197658781373222255569030356564934061224296064238913678409655360988366849257325267893149321117976309497296095541055386278177257550575943764716781984936894632606104295764939873203815106680529584139492952217038803554939359679992012038593734296366206414885406754801968604313340510399548376794114131681863661803514499686973955043796943202275236317010070824329404460265745585082880710063338640585522437782174761988880977203403963469622732784))))))))) 4675 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 5000 in
set_option maxHeartbeats 6000000 in
def e11 : Data extra 251658240 := by
  refine piece
    (.pair 880 .nil (.pair 849072 (.pair 354052 (.pair 130462 (runPoints 33682649 15239 1446701054680 40 257760041371333092480430809514396623508639541000064639633905709950286677792367211274100218992976507590824208011135592264210699483202644931804084444447078530466803897138062539100603201413147399927320787389466413476068948532193625044766331138920085248165897683241503906598024358501715796751822746426200730999883886433617499980697103768207154312107757666606048855974439214516494910945601185664508634970462012051782536620136856650231390636401055362256086372526087126920757010808787797123355)
    (.pair 94140 (runPoints 34425391 10993 6119772682369 39 10922573384012777619431009397861993978151956723848670974084906307423942199564585661118490297860868375992541673384102395023901835088546776287050210472574571107196889626582704882653284269413469301964012624897433346849891590717489456260956779250666441747997704274041427647878481598255634667495161945449455104067109301221728160350168057561070632861482548754339731322055141447699891346821019373452637888906739374899582317296621898305295216155838811021450316612431244272226149309577954265400)
    (runPoints 33640178 11067 3200441637141 40 26164869718665645519552473906824740764981738717944416315026823028324522839827720495141146932510660029842090462623705967549534367749265366795779039225983594167062540677353718896464512720824761244717122666953331713747272017686920588312129405962682804860697177829027963597881267109252111068722803529525575209467598629370630890972216499871382387102312637412098403862403596332238291378402190817666460375893288553312572368318353656898279684420132422679870784583996866788040177665786589130683886294389791701)))
    (.pair 262698 (.pair 148634 (runPoints 33725241 15277 1505037853768 40 8249715369432965076284931271399856888796336817052226952034200246929789541617308999022709983261775875812555869987433876696623494174629991699154620952688986574956978429034753331363162735514437895050731137400672187687856637891251997531254841561403665714604895271878109655655651283725547117154020237758374582520976969338935711848109259899208566083631215800158008121142884172038070986745830958520840356863478882691490163799067253146407383932564179918729650361671681112914347231626098892114949)
    (runPoints 33793210 9463 704313044059 40 252203995387105556138315290668372289432392693518114794895504980921877341304217298108540966877407677094431471406766640226321604864900018438081870315295953061264555451826743848559893693332675797626167491135343104341800890383117726803463768664312050442117518126802932483083456938714976044758173782356827906261885968518174647488731427462456635108638126878346716880222087495535858664845593428697328435567900835296171918986743304830167913602462979333010494117441075329198189999079))
    (.pair 118160 (runPoints 33888400 11869 14645176013325 36 23316757859461015973307982919800711027798228716332912008276082459479199431023484989790720249497958511001256583568637820775153220453204314079000717140990100895828969074086160822814410909646896815745863337945223651436840494749859698277758394136595444443292894754265035456062025045847919055824473607648467383199001494835620245793947238757066915013725831889107298578579558898579691420844666691161543451343313174909119796917241254949917657089432896685474458777102693206448702076)
    (runPoints 34285888 9811 4730610222643 40 315794579904936279424321810122701878664333923002226622528413305820516867044410713059201576776737935948343881633940790740036477124638489790803595810497164426161013985783700367948058827801811971034246497528840223558929254464219571013503730934834028533708842813595329442937339334967063172928927408089035295660856829564165409532250448560718601544328390424062859522099690448548584500701986823958446455459181864687517734834088435209022355246810585871970044875816154576644445374810758829786999483917054174765802813))))
    (.pair 455280 (.pair 222864 (.pair 138480 (runPoints 33775616 11617 2335815784920 40 25061101374737702631628407946735422827521143818651568097360327949036962199007219745113397857603934888404502965067917864167242503432746821146320602728814891235894582824332198979846045907357518697580130542407908049763100906284031008964302909360411053378406391916915253946671935379368423259247887095852941805231624546002832835301307546001127456130731438185572998648921185200068063859021096603451775809793461661917757497495239062763214087749040157124322439232984992229734034121398818872799935866295)
    (runPoints 34474232 6087 2456748315903 36 16330220067005497751243277241818932977137421667092014079748871227707406791044328531608785458549450546683229515918263955141494562328439903468067185396394144839784877463032706686262223363348231769582543556444653993756992909877822742013145885714785072773705146672989565384955280991545406434347037741321652036822953492777425305409149178683936875317341094063330170492494458741571817321794407184120795987521874500391385207639225549435218086620140210556))
    (.pair 109044 (runPoints 33567695 16115 1975641276070 40 303419598756150822123909060203206923093795071289223889410039848513191164591807908508800950504431003566160710099126786871377719411020959868809659207140619575438479336005178100308689630287127362777356705945980061128598668661734818359426571856713114845887301122350226358696721303360743106250454962581949104841438348510026323533178463852638382323985892837826485658544342505036324754560416841413816808618294914282123887691254319913344771197841496152208855136017227232604337375054935829655281069536)
    (runPoints 34011900 9595 1720058123955 40 434655594784815766103577815853659399929741190044470418669307576329903328429581882783273162134548357704505699911260572958346524358232382612873976853348100440615286268326247260929740752932504479299182495483181315568611657660006140816774270678889710827069474530462768458186706946598915833642923252718810345073491427928628866965438900936256589900144894584987390540083620086244343159392981941003188096405550272184805622214588503298649636482860147686397419624384986571911529514654955832826223921)))
    (.pair 236412 (.pair 117400 (runPoints 34164108 8161 2017756194784 40 637128146191599044530996404504489925492353861905993515652509125052800634466903672401904303230581076779316855562234250271621085466087028082591463609721743373518633800584786380996931632281492378718099578259301198936032265758490425006416569383416722482556687191355474164356747938366891256869725804077700749676334799842306240572159368196333629283062969714328644791153369196879447117588633837743971855404881199993898544485722501104186075232676291631796749915740381810322244115343680719095050947003)
    (runPoints 33993047 10507 6732086742283 40 12693556073726557858445860539383919017511242294349715262547380503102972476080051491096270693171535243161421713787671903897930971125615132410049305659399764361386247054814833836030469405200578160739370466998290142153501084960435070861781368534387148395718155568259449149836764833194843816397811801848723630400705248177410500943038962438447873232580328098359932134797285178811556572125127172119323531759125036597746034003655962341298191963651368875127892942774070546033478809283811777611864078614357723548595781534))
    (.pair 131056 (runPoints 34209120 10167 7251149144967 40 357015850681407033504545729935120536640298922423307944530092918690434817261986940813104256651185249413999626591083513283941121747046878943352787741850366076690278922246234989781039304397218107153052972537463826924295600076766625410309917402783451988277900073979993045257115034790729591189365404210817823289509855218350359011078794302736328777597772202201356026741199462912699938643421058822502114634059827971731034489907794786128759470019572751762168856655762537638578735069230606405870094820731215083933674631107)
    (runPoints 33852775 8449 1124094889974 39 1828962715305107650765481926951458752216868883203311425175259078145526457571116765178241166688305819795713246783731408038672773303945172681266735040622169643086982840743665349673991038223063748341943340751944011453578978897349119908141428526799118609838909859363208157709804269226131796562692255519982009333380366479636905141923973359049438035659997406168395215675429796132982450639919388915198386646092846455213391722830895968190676431703031661371958421511893022386050)))))) 590 ?_ (by decide +kernel) ?_
  case refine_2 => conv_rhs => whnf

end S37

namespace S37

def Present (a s : ℕ) : Prop :=
  ∀ d, a+s = 67108863+d → Rep d (cap d)

lemma from_pair (a b i j : ℕ)
    (hx : supported testX a i) (hy : supported testY b j) : Present (a+b) (i+j) := by
  obtain ⟨_,hx⟩ := hx
  obtain ⟨_,hy⟩ := hy
  simp only [testX,testY,Bool.and_eq_true,Nat.ble_eq] at hx hy
  intro d he
  have hi : Good (a+i) := good_of_check hx.1
  have hj : Good (67108863-(b+j)) := good_of_check hy.2
  exact ⟨a+i,hi,67108863-(b+j),hj,by omega,hx.2.trans (cap_bounds d).1⟩

lemma from_exception (a i : ℕ) (hi : supported extra a i) : Present a i := by
  obtain ⟨y,hy⟩ := hi
  intro d he
  have h : Nat.sub (67108863+d) 67108863 = d := Nat.add_sub_cancel_left _ _
  simp only [he,extra,h,Bool.and_eq_true,Nat.ble_eq] at hy
  exact ⟨_,good_of_check hy.1.2,_,good_of_check hy.1.1.2,rfl,hy.2⟩

def Valid (a l : ℕ) : Prop := ∀ d, a < d → d ≤ a+l → Rep d (cap d)


/- A product for first operands starting at a and reversed second operands
starting at b is indexed from a+b. Products with the same origin can be
added before inspecting their digits. -/
structure Counts (z : ℕ) where
  value : ℕ
  terms : ℕ
  cert : Bounded (Present z) value terms

def convolve {a b : ℕ} (x : Data testX a) (y : Data testY b)
    (small : x.terms < B) : Counts (a+b) :=
  ⟨(x.value &&& ones 33554432)*y.value,y.terms,
    (x.cert.project 33554432 small).prod y.cert (from_pair a b)⟩

def plus {z : ℕ} (u v : Counts z) : Counts z :=
  ⟨u.value+v.value,u.terms+v.terms,u.cert.add v.cert⟩

def extras {z : ℕ} (e : Data extra (z+16777216)) : Counts z :=
  ⟨times 16777216 e.value,e.terms,by
    have h : Bag (supported extra z) (times 16777216 e.value) e.terms := shifted e.cert
    exact (h.change (from_exception z)).bound⟩

def verify {z : ℕ} (l : ℕ) (u : Counts z) : Bool :=
  let bits := Nat.shiftRight u.value (Nat.mul 18 16777216)
  let low := bits &&& Nat.sub (times l 1) 1
  Nat.ble u.terms 262142 && Nat.beq (spread 4 low &&& ones l) (ones l)

lemma correct {a l : ℕ} {u : Counts (a+50331648)}
    (h : verify l u = true) : Valid a l := by
  simp only [verify,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at h
  have n : u.terms < B-1 := Nat.lt_succ_of_le h.1
  intro d hl hu
  have hb : spread 4 ((u.value >>> (18*16777216)) &&& (times l 1 - 1)) &&& ones l = ones l := h.2
  obtain ⟨i,h1,h2,h3⟩ := selected hb (show d-a-1 < l by omega)
  rw [Nat.testBit_and,Bool.and_eq_true,Nat.testBit_shiftRight] at h3
  have hp : Present (a+50331648) (16777215+(d-a)) :=
    u.cert.recover n (by omega) (by omega) h3.1
  exact hp d (by omega)

end S37

namespace S37

def counts0 : Counts 50331648 :=
  plus (convolve (fuse 16777216 xPage0 xPage1) yPage3 (by decide +kernel))
    (plus (convolve (fuse 16777216 xPage1 xPage2) yPage2 (by decide +kernel))
    (extras e0))

set_option maxHeartbeats 6000000 in
lemma part0 : Valid 0 16777216 :=
  correct (u := counts0) (by decide +kernel)

def counts1 : Counts 67108864 :=
  plus (convolve (fuse 16777216 xPage1 xPage2) yPage3 (by decide +kernel))
    (plus (convolve (fuse 16777216 xPage2 xPage3) yPage2 (by decide +kernel))
    (extras e1))

set_option maxHeartbeats 6000000 in
lemma part1 : Valid 16777216 16777216 :=
  correct (u := counts1) (by decide +kernel)

def counts2 : Counts 83886080 :=
  plus (convolve (fuse 16777216 xPage2 xPage3) yPage3 (by decide +kernel))
    (plus (convolve (fuse 16777216 xPage3 xPage4) yPage2 (by decide +kernel))
    (extras e2))

set_option maxHeartbeats 6000000 in
lemma part2 : Valid 33554432 16777216 :=
  correct (u := counts2) (by decide +kernel)

def counts3 : Counts 100663296 :=
  plus (convolve (fuse 16777216 xPage3 xPage4) yPage3 (by decide +kernel))
    (plus (convolve (fuse 16777216 xPage4 xPage5) yPage2 (by decide +kernel))
    (extras e3))

set_option maxHeartbeats 6000000 in
lemma part3 : Valid 50331648 16777216 :=
  correct (u := counts3) (by decide +kernel)

def counts4 : Counts 117440512 :=
  plus (convolve (fuse 16777216 xPage4 xPage5) yPage3 (by decide +kernel))
    (plus (convolve (fuse 16777216 xPage5 xPage6) yPage2 (by decide +kernel))
    (extras e4))

set_option maxHeartbeats 6000000 in
lemma part4 : Valid 67108864 16777216 :=
  correct (u := counts4) (by decide +kernel)

def counts5 : Counts 134217728 :=
  plus (convolve (fuse 16777216 xPage5 xPage6) yPage3 (by decide +kernel))
    (plus (convolve (fuse 16777216 xPage6 xPage7) yPage2 (by decide +kernel))
    (extras e5))

set_option maxHeartbeats 6000000 in
lemma part5 : Valid 83886080 16777216 :=
  correct (u := counts5) (by decide +kernel)

def counts6 : Counts 150994944 :=
  plus (convolve (fuse 16777216 xPage6 xPage7) yPage3 (by decide +kernel))
    (plus (convolve (fuse 16777216 xPage7 xPage8) yPage2 (by decide +kernel))
    (extras e6))

set_option maxHeartbeats 6000000 in
lemma part6 : Valid 100663296 16777216 :=
  correct (u := counts6) (by decide +kernel)

def counts7 : Counts 167772160 :=
  plus (convolve (fuse 16777216 xPage7 xPage8) yPage3 (by decide +kernel))
    (plus (convolve (fuse 16777216 xPage8 xPage9) yPage2 (by decide +kernel))
    (extras e7))

set_option maxHeartbeats 6000000 in
lemma part7 : Valid 117440512 16777216 :=
  correct (u := counts7) (by decide +kernel)

def counts8 : Counts 184549376 :=
  plus (convolve (fuse 16777216 xPage8 xPage9) yPage3 (by decide +kernel))
    (plus (convolve (fuse 16777216 xPage9 xPage10) yPage2 (by decide +kernel))
    (extras e8))

set_option maxHeartbeats 6000000 in
lemma part8 : Valid 134217728 16777216 :=
  correct (u := counts8) (by decide +kernel)

def counts9 : Counts 201326592 :=
  plus (convolve (fuse 16777216 xPage9 xPage10) yPage3 (by decide +kernel))
    (plus (convolve (fuse 16777216 xPage10 xPage11) yPage2 (by decide +kernel))
    (extras e9))

set_option maxHeartbeats 6000000 in
lemma part9 : Valid 150994944 16777216 :=
  correct (u := counts9) (by decide +kernel)

def counts10 : Counts 218103808 :=
  plus (convolve (fuse 16777216 xPage10 xPage11) yPage3 (by decide +kernel))
    (plus (convolve (fuse 16777216 xPage11 xPage12) yPage2 (by decide +kernel))
    (extras e10))

set_option maxHeartbeats 6000000 in
lemma part10 : Valid 167772160 16777216 :=
  correct (u := counts10) (by decide +kernel)

def counts11 : Counts 234881024 :=
  plus (convolve (fuse 16777216 xPage11 xPage12) yPage3 (by decide +kernel))
    (plus (convolve (fuse 16777216 xPage12 xPage13) yPage2 (by decide +kernel))
    (extras e11))

set_option maxHeartbeats 6000000 in
lemma part11 : Valid 184549376 1774304 :=
  correct (u := counts11) (by decide +kernel)

end S37

namespace S37

theorem covered (d : ℕ) (hl : 0 < d) (hu : d < 186323681) : Rep d (cap d) := by
  by_cases h0 : d ≤ 16777216
  · exact part0 d (by omega) (by omega)
  by_cases h1 : d ≤ 33554432
  · exact part1 d (by omega) (by omega)
  by_cases h2 : d ≤ 50331648
  · exact part2 d (by omega) (by omega)
  by_cases h3 : d ≤ 67108864
  · exact part3 d (by omega) (by omega)
  by_cases h4 : d ≤ 83886080
  · exact part4 d (by omega) (by omega)
  by_cases h5 : d ≤ 100663296
  · exact part5 d (by omega) (by omega)
  by_cases h6 : d ≤ 117440512
  · exact part6 d (by omega) (by omega)
  by_cases h7 : d ≤ 134217728
  · exact part7 d (by omega) (by omega)
  by_cases h8 : d ≤ 150994944
  · exact part8 d (by omega) (by omega)
  by_cases h9 : d ≤ 167772160
  · exact part9 d (by omega) (by omega)
  by_cases h10 : d ≤ 184549376
  · exact part10 d (by omega) (by omega)
  exact part11 d (by omega) (by omega)

theorem covered_uniform (d : ℕ) (h0 : 0 < d) (hd : d < 186323681) : Rep d 11194921562 :=
  (covered d h0 hd).mono (cap_bounds d).2

theorem covered_elsewhere {d : ℕ} (h0 : 0 < d) (hd : d < 186323681) (hn : d ≠ 176182187) :
    Rep d 11194921561 := by
  have h := covered d h0 hd
  have he : Nat.beq d 176182187 = false := Bool.eq_false_iff.mpr (fun a => hn (Nat.beq_eq.mp a))
  rwa [cap,he,cond_false] at h

end S37

namespace S37

def hits (d y : ℕ) : ℕ := bif check (Nat.add y d) then 1 else 0

def scan (d N : ℕ) := collect N (hits d) primes 1

lemma excluded {d N : ℕ} (hs : scan d N = 0) (hu : N+d < 2^40) :
    ¬ Rep d (N+d) := by
  rintro ⟨x,hx,y,hy,rfl,hb⟩
  have hyN : y ≤ N := by omega
  have htest := check_of_good hx (hb.trans_lt hu)
  have hbit : (hits d y).testBit 0 = true := by
    change (bif check (y+d) then (1 : ℕ) else 0).testBit 0 = true
    rw [htest,cond_true]
    decide
  have h : (scan d N).testBit 0 = true :=
    collect_complete (by omega : N < 2^40) hyN hbit primes (by decide)
      1 y (by decide) (one_mul y).symm (all_factors hy)
  simp [hs] at h



/- To keep kernel reduction small, group the tests by the exponents of 2, 3 and 5.
There are no assumptions on how large an odd part may be. The traversal
checks its product with the power of two against N. -/

lemma powers_zero {N p : ℕ} {f : ℕ → ℕ} {b s : ℕ}
    (h : ∀ j, j < b → f (s * p^j) = 0) : powers N p f b s = 0 := by
  induction b generalizing s with
  | zero => rfl
  | succ b ih =>
    have h0 : f s = 0 := by simpa using h 0 (Nat.zero_lt_succ b)
    have ht : powers N p f b (s*p) = 0 := by
      apply ih
      intro i hi
      rw [mul_assoc,← pow_succ']
      exact h (i+1) (Nat.succ_lt_succ hi)
    rw [powers]
    change (bif Nat.ble s N then (f s ||| powers N p f b (s*p)) else 0) = 0
    simp [ht,h0]



/- Use four cases for the power of five. The final case includes all
exponents from three upwards, with the same upper bound on the value. -/
def slot (d N s k : ℕ) :=
  if k < 3 then collect N (hits d) other (s * 5^k)
  else collect N (hits d) core (s * 5^3)

def entry (d N k : ℕ) :=
  slot d N (2^(k/160) * 3^(k/4%40)) (k%4)

lemma slot_zero {d N s : ℕ} (h : ∀ k, k < 4 → slot d N s k = 0) :
    collect N (hits d) core s = 0 := by
  unfold core
  rw [collect]
  apply powers_zero
  intro k hk
  by_cases small : k < 3
  · simpa only [slot,if_pos small] using h k (by omega)
  have big := h 3 (by decide)
  simp only [slot,lt_self_iff_false,if_false,core,collect] at big
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 3 ≤ k)
  rw [pow_add,← mul_assoc]
  generalize s * 5^3 = u at big ⊢
  clear h small
  have step : ∀ b z : ℕ, powers N 5 (collect N (hits d) other) b z = 0 →
      ∀ i, i < b → z * 5^i ≤ N → collect N (hits d) other (z * 5^i) = 0 := by
    intro b
    induction b with
    | zero => intro z _ i hi; omega
    | succ b ih =>
      intro z hz i hi hsmall
      have bound : z ≤ N := (Nat.le_mul_of_pos_right z (by positivity : 0 < 5^i)).trans hsmall
      rw [powers,show Nat.ble z N = true from Nat.ble_eq.mpr bound,cond_true] at hz
      have pair : collect N (hits d) other z = 0 ∧
          powers N 5 (collect N (hits d) other) b (z*5) = 0 := Nat.or_eq_zero_iff.mp hz
      cases i with
      | zero => simpa only [pow_zero,mul_one] using pair.1
      | succ i =>
        rw [pow_succ',← mul_assoc] at hsmall ⊢
        exact ih _ pair.2 i (by omega) hsmall
  by_cases enough : u * 5^l ≤ N
  · exact step 40 u big l (by omega) enough
  · unfold other
    rw [collect,powers,show Nat.ble (u*5^l) N = false from Bool.eq_false_iff.mpr
      (fun he => enough (Nat.ble_eq.mp he)),cond_false]

def Passed (d N a b : ℕ) : Prop := ∀ k, a ≤ k → k < b → entry d N k = 0

lemma via_fin {d N a b : ℕ}
    (h : ∀ i : Fin (b-a), entry d N (a+i.val) = 0) : Passed d N a b := by
  intro k hl hu
  have h1 : entry d N (a+(k-a)) = 0 := h ⟨k-a,by omega⟩
  rwa [Nat.add_sub_of_le hl] at h1

lemma Passed.combine {d N a b c : ℕ} (u : Passed d N a b) (v : Passed d N b c) :
    Passed d N a c := by
  intro k ha hc
  by_cases h : k < b
  · exact u k ha h
  · exact v k (by omega) hc


lemma scanned {d N : ℕ} (h : Passed d N 0 6400) : scan d N = 0 := by
  unfold scan primes
  rw [collect]
  apply powers_zero
  intro i hi
  rw [one_mul,odds,collect]
  apply powers_zero
  intro j hj
  apply slot_zero
  intro k hk
  have he := h (160*i+4*j+k) (by omega) (by omega)
  rw [entry,show (160*i+4*j+k)/160 = i by omega,
    show (160*i+4*j+k)/4%40 = j by omega,show (160*i+4*j+k)%4 = k by omega] at he
  exact he

end S37

namespace S37

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
lemma lowerCases0 : Passed 176182187 11018739374 0 4 := via_fin (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
lemma lowerCases1 : Passed 176182187 11018739374 4 12 := via_fin (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
lemma lowerCases2 : Passed 176182187 11018739374 12 160 := via_fin (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
lemma lowerCases3 : Passed 176182187 11018739374 160 166 := via_fin (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
lemma lowerCases4 : Passed 176182187 11018739374 166 182 := via_fin (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
lemma lowerCases5 : Passed 176182187 11018739374 182 325 := via_fin (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
lemma lowerCases6 : Passed 176182187 11018739374 325 350 := via_fin (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
lemma lowerCases7 : Passed 176182187 11018739374 350 491 := via_fin (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
lemma lowerCases8 : Passed 176182187 11018739374 491 646 := via_fin (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
lemma lowerCases9 : Passed 176182187 11018739374 646 805 := via_fin (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
lemma lowerCases10 : Passed 176182187 11018739374 805 971 := via_fin (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
lemma lowerCases11 : Passed 176182187 11018739374 971 1288 := via_fin (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
lemma lowerCases12 : Passed 176182187 11018739374 1288 1838 := via_fin (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
lemma lowerCases13 : Passed 176182187 11018739374 1838 2388 := via_fin (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
lemma lowerCases14 : Passed 176182187 11018739374 2388 2938 := via_fin (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
lemma lowerCases15 : Passed 176182187 11018739374 2938 3488 := via_fin (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
lemma lowerCases16 : Passed 176182187 11018739374 3488 4038 := via_fin (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
lemma lowerCases17 : Passed 176182187 11018739374 4038 4588 := via_fin (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
lemma lowerCases18 : Passed 176182187 11018739374 4588 5138 := via_fin (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
lemma lowerCases19 : Passed 176182187 11018739374 5138 5688 := via_fin (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
lemma lowerCases20 : Passed 176182187 11018739374 5688 6238 := via_fin (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
lemma lowerCases21 : Passed 176182187 11018739374 6238 6400 := via_fin (by decide +kernel)

theorem unique_obstruction : ¬ Rep 176182187 11194921561 :=
  excluded (scanned (Passed.combine (Passed.combine (Passed.combine (Passed.combine lowerCases0
    lowerCases1)
    (Passed.combine lowerCases2
    (Passed.combine lowerCases3
    lowerCases4)))
    (Passed.combine (Passed.combine lowerCases5
    (Passed.combine lowerCases6
    lowerCases7))
    (Passed.combine lowerCases8
    (Passed.combine lowerCases9
    lowerCases10))))
    (Passed.combine (Passed.combine (Passed.combine lowerCases11
    lowerCases12)
    (Passed.combine lowerCases13
    (Passed.combine lowerCases14
    lowerCases15)))
    (Passed.combine (Passed.combine lowerCases16
    (Passed.combine lowerCases17
    lowerCases18))
    (Passed.combine lowerCases19
    (Passed.combine lowerCases20
    lowerCases21)))))) (by decide)

end S37

namespace S37

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
lemma boundaryCases0 : Passed 186323681 762995473695 0 1 := via_fin (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
lemma boundaryCases1 : Passed 186323681 762995473695 1 3 := via_fin (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
lemma boundaryCases2 : Passed 186323681 762995473695 3 4 := via_fin (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
lemma boundaryCases3 : Passed 186323681 762995473695 4 5 := via_fin (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
lemma boundaryCases4 : Passed 186323681 762995473695 5 7 := via_fin (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
lemma boundaryCases5 : Passed 186323681 762995473695 7 9 := via_fin (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
lemma boundaryCases6 : Passed 186323681 762995473695 9 12 := via_fin (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
lemma boundaryCases7 : Passed 186323681 762995473695 12 15 := via_fin (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
lemma boundaryCases8 : Passed 186323681 762995473695 15 19 := via_fin (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
lemma boundaryCases9 : Passed 186323681 762995473695 19 26 := via_fin (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
lemma boundaryCases10 : Passed 186323681 762995473695 26 60 := via_fin (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
lemma boundaryCases11 : Passed 186323681 762995473695 60 161 := via_fin (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
lemma boundaryCases12 : Passed 186323681 762995473695 161 163 := via_fin (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
lemma boundaryCases13 : Passed 186323681 762995473695 163 164 := via_fin (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
lemma boundaryCases14 : Passed 186323681 762995473695 164 166 := via_fin (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
lemma boundaryCases15 : Passed 186323681 762995473695 166 168 := via_fin (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
lemma boundaryCases16 : Passed 186323681 762995473695 168 171 := via_fin (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
lemma boundaryCases17 : Passed 186323681 762995473695 171 175 := via_fin (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
lemma boundaryCases18 : Passed 186323681 762995473695 175 181 := via_fin (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
lemma boundaryCases19 : Passed 186323681 762995473695 181 196 := via_fin (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
lemma boundaryCases20 : Passed 186323681 762995473695 196 321 := via_fin (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
lemma boundaryCases21 : Passed 186323681 762995473695 321 323 := via_fin (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
lemma boundaryCases22 : Passed 186323681 762995473695 323 325 := via_fin (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
lemma boundaryCases23 : Passed 186323681 762995473695 325 328 := via_fin (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
lemma boundaryCases24 : Passed 186323681 762995473695 328 332 := via_fin (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
lemma boundaryCases25 : Passed 186323681 762995473695 332 337 := via_fin (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
lemma boundaryCases26 : Passed 186323681 762995473695 337 348 := via_fin (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
lemma boundaryCases27 : Passed 186323681 762995473695 348 480 := via_fin (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
lemma boundaryCases28 : Passed 186323681 762995473695 480 482 := via_fin (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
lemma boundaryCases29 : Passed 186323681 762995473695 482 485 := via_fin (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
lemma boundaryCases30 : Passed 186323681 762995473695 485 489 := via_fin (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
lemma boundaryCases31 : Passed 186323681 762995473695 489 495 := via_fin (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
lemma boundaryCases32 : Passed 186323681 762995473695 495 507 := via_fin (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
lemma boundaryCases33 : Passed 186323681 762995473695 507 641 := via_fin (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
lemma boundaryCases34 : Passed 186323681 762995473695 641 644 := via_fin (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
lemma boundaryCases35 : Passed 186323681 762995473695 644 648 := via_fin (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
lemma boundaryCases36 : Passed 186323681 762995473695 648 654 := via_fin (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
lemma boundaryCases37 : Passed 186323681 762995473695 654 671 := via_fin (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
lemma boundaryCases38 : Passed 186323681 762995473695 671 803 := via_fin (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
lemma boundaryCases39 : Passed 186323681 762995473695 803 808 := via_fin (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
lemma boundaryCases40 : Passed 186323681 762995473695 808 816 := via_fin (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
lemma boundaryCases41 : Passed 186323681 762995473695 816 960 := via_fin (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
lemma boundaryCases42 : Passed 186323681 762995473695 960 964 := via_fin (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
lemma boundaryCases43 : Passed 186323681 762995473695 964 971 := via_fin (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
lemma boundaryCases44 : Passed 186323681 762995473695 971 1000 := via_fin (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
lemma boundaryCases45 : Passed 186323681 762995473695 1000 1125 := via_fin (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
lemma boundaryCases46 : Passed 186323681 762995473695 1125 1138 := via_fin (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
lemma boundaryCases47 : Passed 186323681 762995473695 1138 1284 := via_fin (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
lemma boundaryCases48 : Passed 186323681 762995473695 1284 1300 := via_fin (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
lemma boundaryCases49 : Passed 186323681 762995473695 1300 1447 := via_fin (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
lemma boundaryCases50 : Passed 186323681 762995473695 1447 1602 := via_fin (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
lemma boundaryCases51 : Passed 186323681 762995473695 1602 1760 := via_fin (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
lemma boundaryCases52 : Passed 186323681 762995473695 1760 1921 := via_fin (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
lemma boundaryCases53 : Passed 186323681 762995473695 1921 2091 := via_fin (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
lemma boundaryCases54 : Passed 186323681 762995473695 2091 2562 := via_fin (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
lemma boundaryCases55 : Passed 186323681 762995473695 2562 3112 := via_fin (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
lemma boundaryCases56 : Passed 186323681 762995473695 3112 3662 := via_fin (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
lemma boundaryCases57 : Passed 186323681 762995473695 3662 4212 := via_fin (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
lemma boundaryCases58 : Passed 186323681 762995473695 4212 4762 := via_fin (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
lemma boundaryCases59 : Passed 186323681 762995473695 4762 5312 := via_fin (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
lemma boundaryCases60 : Passed 186323681 762995473695 5312 5862 := via_fin (by decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
lemma boundaryCases61 : Passed 186323681 762995473695 5862 6400 := via_fin (by decide +kernel)

theorem cutoff_exclusion : ¬ Rep 186323681 763181797376 :=
  excluded (scanned (Passed.combine (Passed.combine (Passed.combine (Passed.combine (Passed.combine boundaryCases0
    (Passed.combine boundaryCases1
    boundaryCases2))
    (Passed.combine (Passed.combine boundaryCases3
    boundaryCases4)
    (Passed.combine boundaryCases5
    boundaryCases6)))
    (Passed.combine (Passed.combine (Passed.combine boundaryCases7
    boundaryCases8)
    (Passed.combine boundaryCases9
    boundaryCases10))
    (Passed.combine (Passed.combine boundaryCases11
    boundaryCases12)
    (Passed.combine boundaryCases13
    boundaryCases14))))
    (Passed.combine (Passed.combine (Passed.combine (Passed.combine boundaryCases15
    boundaryCases16)
    (Passed.combine boundaryCases17
    boundaryCases18))
    (Passed.combine (Passed.combine boundaryCases19
    boundaryCases20)
    (Passed.combine boundaryCases21
    boundaryCases22)))
    (Passed.combine (Passed.combine (Passed.combine boundaryCases23
    boundaryCases24)
    (Passed.combine boundaryCases25
    boundaryCases26))
    (Passed.combine (Passed.combine boundaryCases27
    boundaryCases28)
    (Passed.combine boundaryCases29
    boundaryCases30)))))
    (Passed.combine (Passed.combine (Passed.combine (Passed.combine boundaryCases31
    (Passed.combine boundaryCases32
    boundaryCases33))
    (Passed.combine (Passed.combine boundaryCases34
    boundaryCases35)
    (Passed.combine boundaryCases36
    boundaryCases37)))
    (Passed.combine (Passed.combine (Passed.combine boundaryCases38
    boundaryCases39)
    (Passed.combine boundaryCases40
    boundaryCases41))
    (Passed.combine (Passed.combine boundaryCases42
    boundaryCases43)
    (Passed.combine boundaryCases44
    boundaryCases45))))
    (Passed.combine (Passed.combine (Passed.combine (Passed.combine boundaryCases46
    boundaryCases47)
    (Passed.combine boundaryCases48
    boundaryCases49))
    (Passed.combine (Passed.combine boundaryCases50
    boundaryCases51)
    (Passed.combine boundaryCases52
    boundaryCases53)))
    (Passed.combine (Passed.combine (Passed.combine boundaryCases54
    boundaryCases55)
    (Passed.combine boundaryCases56
    boundaryCases57))
    (Passed.combine (Passed.combine boundaryCases58
    boundaryCases59)
    (Passed.combine boundaryCases60
    boundaryCases61))))))) (by decide)

end S37

namespace S37

def Rough (d : ℕ) : Prop := ∀ p < 38, Nat.Prime p → ¬ p ∣ d

lemma critical_rough : Rough 176182187 := by
  have h : ∀ p : Fin 38, Nat.Prime p.val → ¬ p.val ∣ 176182187 := by decide +kernel
  exact fun p hp => h ⟨p,hp⟩

theorem sharp :
    IsLeast {B : ℕ | ∀ d, 0 < d → d < 186323681 → Rep d B} 11194921562 := by
  refine ⟨covered_uniform,?_⟩
  intro b hb
  have h := hb 176182187 (by decide) (by decide)
  by_contra hn
  exact unique_obstruction (h.mono (by omega))

theorem sharp_rough :
    IsLeast {B : ℕ | ∀ d, 0 < d → d < 186323681 → Rough d → Rep d B} 11194921562 := by
  refine ⟨fun d hd hu _ => covered_uniform d hd hu,?_⟩
  intro b hb
  have h := hb 176182187 (by decide) (by decide) critical_rough
  by_contra hn
  exact unique_obstruction (h.mono (by omega))

theorem only_critical {d : ℕ} (hd : 0 < d) (hu : d < 186323681) :
    ¬ Rep d 11194921561 ↔ d = 176182187 := by
  constructor
  · intro h
    by_contra hn
    exact h (covered_elsewhere hd hu hn)
  · rintro rfl
    exact unique_obstruction

end S37

theorem OMA.solution : OMA.R_oeis_a308247_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro d hd hu _
  exact (S37.covered_uniform d hd hu).mono (by decide : 11194921562 ≤ 4096 * 186323681)
