import OMAReductions.R_oeis_a373613_R1_H2_R1_H3_R1

-- Step oeis-a373613.R1.H2.R1.H3.R1.H1: hypothesis H1 of reduction oeis-a373613.R1.H2.R1.H3.R1
-- Credit: @Cameron-Lyons
-- H1 := ∀ n : ℕ, 100000000 < n → n ≤ 34359738368 →     ∃ k a u v : ℕ, 0 < u ∧ u ≤ 2*2^a ∧ 0 < v ∧ v ≤ (2*2^a-1)*u+1 ∧       n = k*(4*k-3) + 2^a*(u*v)

-- Source: https://oeis.org/A373613
-- Credit: Somu and Tran for the conjecture, @darealpandaboi for the
-- statement, @John-A-McMahon and @ksepehr for the reductions.

/-!
# A practical summand and a decagonal summand

This proves the finite product-witness hypothesis for
100000000 < n ≤ 34359738368. The separate unbounded hypothesis
is not used.

Put f(k) = k(4k-3) and let B be a power of two. Lifting one bit at
a time gives a representation n = f(r)+Bz with r < B. Replacing r
by r+Bj decreases z by j(4Bj+8r-3). Thus each r needs a union of
translations of a single product table.

Mark N-uv when 1 ≤ u ≤ 2B and 1 ≤ v ≤ (2B-1)u+1 and uv ≤ N.
A geometric series produces all entries for one u by an exact
division followed by a shift. The reversed indexing lets right shifts discard
unusable entries. Only the forward implication from a marked bit
to a valid witness is needed. This permits small tables and a
few extra tuples, which are validated individually.

The five intervals use B = 256, 512, 1024, 2048, 4096. Each is
checked in batches over r. Every computation, including the
construction of each table, is justified by kernel reduction.
-/

namespace Decagonal

def f (k : ℕ) := k*(4*k-3)

def Good (n : ℕ) : Prop :=
  ∃ k a u v : ℕ, 0 < u ∧ u ≤ 2*2^a ∧ 0 < v ∧ v ≤ (2*2^a-1)*u+1 ∧
    n = f k + 2^a*(u*v)

def delta (B r j : Nat) :=
  Nat.mul j (Nat.sub (Nat.add (Nat.mul 4 (Nat.mul B j)) (Nat.mul 8 r)) 3)

theorem add_back (k : ℕ) : f k + 3*k = 4*k^2 := by
  cases k with
  | zero => rfl
  | succ m =>
    unfold f
    rw [mul_comm 3, ← mul_add, Nat.sub_add_cancel (by omega)]
    ring

/-- For a fixed residue class, all further decagonal numbers in this
progression can be handled by translations in the quotient. -/
theorem translate (B r j : ℕ) (hB : 0 < B) :
    f (r+B*j) = f r + B*delta B r j := by
  change f (r+B*j) = f r + B*(j*(4*(B*j)+8*r-3))
  cases j with
  | zero => simp
  | succ m =>
    have u : 3 ≤ 4*(B*(m+1))+8*r := by
      have : 0 < B*(m+1) := by positivity
      omega
    have h := congrArg (fun v => B*(m+1)*v) (Nat.sub_add_cancel u)
    linarith only [add_back (r+B*(m+1)), add_back r, h]

theorem fsmall {B r : ℕ} (hr : r < B) : f r ≤ 4*B^2 := by
  have t := Nat.pow_le_pow_left hr.le 2
  have h := add_back r
  omega

/-- At the next power of two, either keep r or increase r by the
old modulus. The quotient changes by an odd number, so exactly one
of the choices yields an even quotient. -/
theorem locate (a n : ℕ) (hn : 4*(2^a)^2 ≤ n) :
    ∃ r z : ℕ, r < 2^a ∧ n = f r + 2^a*z := by
  induction a with
  | zero => exact ⟨0,n,by decide,by simp [f]⟩
  | succ a ih =>
    rw [pow_succ] at hn ⊢
    let B := 2^a
    have hB : 0 < B := by unfold B; positivity
    have small : 4*B^2 ≤ n := by
      refine le_trans ?_ hn
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show B ≤ B*2 by omega) _)
    obtain ⟨r,z,hr,e⟩ := ih small
    change r < B at hr
    change n = f r + B*z at e
    change 4*(B*2)^2 ≤ n at hn
    change ∃ r z : ℕ, r < B*2 ∧ n = f r + B*2*z
    by_cases h : z % 2 = 0
    · refine ⟨r,z/2,by omega,?_⟩
      rw [mul_assoc B, show 2*(z/2)=z by omega]
      exact e
    let d := delta B r 1
    have hd : d = 4*B+8*r-3 := by
      change 1*(4*(B*1)+8*r-3) = _
      simp
    have he : f (r+B) = f r + B*d := by simpa only [mul_one] using translate B r 1 hB
    have le : f (r+B) ≤ n := (fsmall (show r+B < B*2 by omega)).trans hn
    have dz : d ≤ z := by
      apply Nat.le_of_mul_le_mul_left _ hB
      omega
    have eq : d+2*((z-d)/2) = z := by omega
    refine ⟨r+B,(z-d)/2,by omega,?_⟩
    rw [he, add_assoc, mul_assoc B, ← mul_add, eq]
    exact e

end Decagonal

namespace Decagonal

/-- Bits at N-u, N-2u, ..., N-T*u, where T is bounded both by the allowed
size of v and by the requested extent N of the table. -/
def line (B N u : Nat) :=
  let cap := Nat.min (Nat.div N u) (Nat.add (Nat.mul (Nat.sub (Nat.mul 2 B) 1) u) 1)
  let whole := Nat.sub (Nat.shiftLeft 1 (Nat.mul u cap)) 1
  Nat.shiftLeft (Nat.div whole (Nat.sub (Nat.shiftLeft 1 u) 1)) (Nat.sub N (Nat.mul u cap))

def roll (B N : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => Nat.lor (line B N (Nat.add k 1)) (roll B N k)

def progression (u : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => 2^u * progression u k + 1

theorem radix {u : ℕ} (hu : 0 < u) : 1 < (2:ℕ)^u := by
  exact one_lt_pow₀ (by decide) hu.ne'

theorem geom {u : ℕ} (hu : 0 < u) (k : ℕ) :
    (2^(u*k)-1)/(2^u-1) = progression u k := by
  have sm := radix hu
  have h : 2^(u*k) = 1+(2^u-1)*progression u k := by
    induction k with
    | zero => simp [progression]
    | succ k ih =>
      rw [mul_add, mul_one, pow_add, ih, progression]
      have e : 2^u = 1+(2^u-1) := by omega
      linarith only [e]
  rw [h,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ (by omega)]

theorem progress_bit {u : ℕ} (hu : 0 < u) (k i : ℕ)
    (h : (progression u k).testBit i = true) : ∃ v < k, i = u*v := by
  induction k generalizing i with
  | zero => simp [progression] at h
  | succ k ih =>
    rw [progression, Nat.testBit_two_pow_mul_add _ (radix hu)] at h
    split at h
    · have t : (2^0 : ℕ).testBit i = true := h
      rw [Nat.testBit_two_pow,decide_eq_true_eq] at t
      exact ⟨0,by omega,by omega⟩
    · obtain ⟨v,hv,e⟩ := ih _ h
      exact ⟨v+1,by omega,by rw [mul_add,mul_one]; omega⟩

theorem shift {x j i : ℕ} (h : (x <<< j).testBit i = true) :
    ∃ z, i = j+z ∧ x.testBit z = true := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨i-j,by omega,h.2⟩

theorem line_ok {B N u i : ℕ} (hu : 0 < u) (h : (line B N u).testBit i = true) :
    ∃ v, 0 < v ∧ v ≤ (2*B-1)*u+1 ∧ i+u*v = N := by
  let cap := min (N/u) ((2*B-1)*u+1)
  change ((((1 <<< (u*cap))-1) / ((1 <<< u)-1)) <<< (N-u*cap)).testBit i = true at h
  obtain ⟨j,hj,h⟩ := shift h
  rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq,one_mul,one_mul,geom hu] at h
  obtain ⟨v,hv,e⟩ := progress_bit hu cap j h
  have le : cap ≤ (2*B-1)*u+1 := min_le_right _ _
  have bound : u*cap ≤ N := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le hu).mp (min_le_left _ _)
  have high := Nat.mul_le_mul_left u hv.le
  refine ⟨cap-v,by omega,by omega,?_⟩
  rw [Nat.mul_sub]
  omega

def Product (B N i : ℕ) : Prop :=
  ∃ u v, 0 < u ∧ u ≤ 2*B ∧ 0 < v ∧ v ≤ (2*B-1)*u+1 ∧ i+u*v = N

theorem roll_ok {B N cap i : ℕ} (hc : cap ≤ 2*B)
    (h : (roll B N cap).testBit i = true) : Product B N i := by
  induction cap with
  | zero => simp [roll] at h
  | succ k ih =>
    change (line B N (k+1) ||| roll B N k).testBit i = true at h
    rw [Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · obtain ⟨v,hv,top,e⟩ := line_ok (Nat.succ_pos k) h
      exact ⟨k+1,v,Nat.succ_pos k,hc,hv,top,e⟩
    exact ih (by omega) h

end Decagonal

namespace Decagonal

def brush (V B r : Nat) : Nat → Nat
  | 0 => V
  | j+1 => Nat.lor (Nat.shiftRight V (delta B r (Nat.add j 1))) (brush V B r j)

/-- Index the mask from the upper end. Translating a product to a larger
integer then amounts to a right shift, which discards unusable bits. -/
theorem brush_bit {V B N r k i : ℕ} (hv : ∀ z, V.testBit z = true → Product B N z)
    (h : (brush V B r k).testBit i = true) :
    ∃ j, Product B N (delta B r j + i) := by
  induction k with
  | zero =>
    refine ⟨0,?_⟩
    rw [show delta B r 0 = 0 from Nat.zero_mul _, zero_add]
    exact hv i h
  | succ j ih =>
    change ((V >>> delta B r (j+1)) ||| brush V B r j).testBit i = true at h
    rw [Nat.testBit_or,Nat.testBit_shiftRight, Bool.or_eq_true] at h
    rcases h with h|h
    · exact ⟨j+1,hv _ h⟩
    exact ih h

theorem brush_ok {a V N r k i : ℕ} (hv : ∀ z, V.testBit z = true → Product (2^a) N z)
    (hi : i ≤ N) (h : (brush V (2^a) r k).testBit (N-i) = true) :
    Good (f r + 2^a*i) := by
  obtain ⟨j,u,v,hu,su,hv',sv,eq⟩ := brush_bit hv h
  have e : i = delta (2^a) r j + u*v := by omega
  refine ⟨r+2^a*j,a,u,v,hu,su,hv',sv,?_⟩
  rw [translate _ _ _ (by positivity), e, mul_add, add_assoc]

/-- A supplement gives the residue, quotient and the four witnesses.
The test below checks the inequalities and the identity before it
includes the corresponding bit. -/
abbrev Supplement := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

def extra (N B r : ℕ) : List Supplement → ℕ
  | [] => 0
  | (s,i,k,a,u,v)::t =>
    let rest := extra N B r t
    bif Nat.beq r s then
      if i ≤ N ∧ 0 < u ∧ u ≤ 2*2^a ∧ 0 < v ∧ v ≤ (2*2^a-1)*u+1 ∧
        f r + B*i = f k + 2^a*(u*v) then
        Nat.lor (Nat.shiftLeft 1 (N-i)) rest
      else rest
    else rest

theorem extra_ok {N B r i : ℕ} {xs : List Supplement} (hi : i ≤ N)
    (h : (extra N B r xs).testBit (N-i) = true) : Good (f r+B*i) := by
  induction xs with
  | nil => simp [extra] at h
  | cons x xs ih =>
    rcases x with ⟨s,z,k,a,u,v⟩
    rw [extra] at h
    cases eq : Nat.beq r s
    · rw [eq] at h
      exact ih h
    rw [eq] at h
    by_cases t : z ≤ N ∧ 0 < u ∧ u ≤ 2*2^a ∧ 0 < v ∧ v ≤ (2*2^a-1)*u+1 ∧
        f r + B*z = f k + 2^a*(u*v)
    · simp only [cond_true, if_pos t] at h
      change ((1 <<< (N-z)) ||| extra N B r xs).testBit (N-i) = true at h
      rw [Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with one|next
      · rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at one
        have eqi : i = z := by omega
        rw [eqi]
        exact ⟨k,a,u,v,t.2⟩
      exact ih next
    · simp only [t,if_false,cond_true] at h
      exact ih h

/-- A compact mask for lo ≤ z < hi. -/
def band (lo hi : ℕ) := Nat.sub (Nat.shiftLeft 1 hi) (Nat.shiftLeft 1 lo)

theorem band_bit {lo hi z : ℕ} (h : lo ≤ z) (u : z < hi) :
    (band lo hi).testBit z = true := by
  have e : band lo hi = (2^(hi-lo)-1) <<< lo := by
    change (1 <<< hi) - (1 <<< lo) = _
    rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq,Nat.shiftLeft_eq,one_mul,one_mul,
      Nat.sub_mul,one_mul,← pow_add,Nat.sub_add_cancel (by omega)]
  rw [e,Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, Bool.and_eq_true,
    decide_eq_true_eq, decide_eq_true_eq]
  omega

end Decagonal

namespace Decagonal

structure Panel where
  a : ℕ
  lower : ℕ
  upper : ℕ
  jumps : ℕ
  table : ℕ

def Sound (p : Panel) :=
  ∀ z, p.table.testBit z = true → Product (2^p.a) (p.upper/2^p.a) z

theorem prepared {a L H J cap : ℕ} (hc : cap ≤ 2*2^a)
    (t : {v : ℕ // v = roll (2^a) (H/2^a) cap}) : Sound ⟨a,L,H,J,t.val⟩ := by
  intro z h
  change t.val.testBit z = true at h
  rw [t.property] at h
  exact roll_ok hc h

def row (p : Panel) (xs : List Supplement) (r : ℕ) :=
  let B := Nat.pow 2 p.a
  let N := Nat.div p.upper B
  let lo := Nat.sub N (Nat.div (Nat.sub p.upper (f r)) B)
  let hi := Nat.sub N (Nat.div (Nat.sub p.lower (f r)) B)
  let m := band lo hi
  let all := Nat.lor (extra N B r xs) (brush p.table B r p.jumps)
  Nat.beq (Nat.land all m) m

def batch (p : Panel) (xs : List Supplement) : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, r => row p xs r && batch p xs k (Nat.add r 1)

def Rows (p : Panel) (s t : ℕ) := ∀ r, s ≤ r → r < t → ∀ z : ℕ,
  p.lower < f r + 2^p.a*z → f r + 2^p.a*z ≤ p.upper → Good (f r + 2^p.a*z)

theorem row_ok {p : Panel} {xs : List Supplement} {r z : ℕ}
    (hp : Sound p) (small : 4*(2^p.a)^2 ≤ p.lower) (hr : r < 2^p.a)
    (h : row p xs r = true) (lo : p.lower < f r + 2^p.a*z)
    (hi : f r + 2^p.a*z ≤ p.upper) : Good (f r + 2^p.a*z) := by
  let B := 2^p.a
  have hb : 0 < B := by unfold B; positivity
  let N := p.upper/B
  let m := band (N-(p.upper-f r)/B) (N-(p.lower-f r)/B)
  let v := extra N B r xs ||| brush p.table B r p.jumps
  have test : v &&& m = m := Nat.eq_of_beq_eq_true h
  have le : f r ≤ p.lower := (fsmall hr).trans small
  have h1 : (p.lower-f r)/B < z := by
    apply (Nat.div_lt_iff_lt_mul hb).mpr
    rw [mul_comm]
    change p.lower < f r+B*z at lo
    omega
  have h2 : z ≤ (p.upper-f r)/B := by
    apply (Nat.le_div_iff_mul_le hb).mpr
    rw [mul_comm]
    change f r+B*z ≤ p.upper at hi
    omega
  have leN : (p.upper-f r)/B ≤ N := Nat.div_le_div_right (Nat.sub_le _ _)
  have mark : m.testBit (N-z) = true := by
    apply band_bit <;> omega
  have t : (v &&& m).testBit (N-z) = true := by rw [test, mark]
  rw [Nat.testBit_and, Bool.and_eq_true] at t
  have marked := t.1
  unfold v at marked
  rw [Nat.testBit_or,Bool.or_eq_true] at marked
  rcases marked with a|b
  · exact extra_ok (h2.trans leN) a
  exact brush_ok hp (h2.trans leN) b

theorem extract {p : Panel} {xs : List Supplement} {k s r : ℕ}
    (h : batch p xs k s = true) (hs : s ≤ r) (ht : r < s+k) :
    row p xs r = true := by
  induction k generalizing s with
  | zero => omega
  | succ k ih =>
    rw [batch, Bool.and_eq_true] at h
    by_cases e : s = r
    · rw [← e]; exact h.1
    exact ih h.2 (by change s+1 ≤ r; omega) (by change r < s+1+k; omega)

def Ready (p : Panel) := Sound p ∧ 4*(2^p.a)^2 ≤ p.lower

theorem block {p : Panel} (hp : Ready p) (s k : ℕ) (xs : List Supplement)
    (h : batch p xs k s = true) (t : s+k ≤ 2^p.a := by decide) : Rows p s (s+k) := by
  intro r hs ht z h1 h2
  exact row_ok hp.1 hp.2 (ht.trans_le t) (extract h hs ht) h1 h2

theorem join {p : Panel} {s t u : ℕ} (a : Rows p s t) (b : Rows p t u) :
    Rows p s u := by
  intro r hs hu
  exact if h : r < t then a r hs h else b r (by omega) hu

theorem finish {p : Panel} (hp : Ready p) (all : Rows p 0 (2^p.a))
    {n : ℕ} (lo : p.lower < n) (hi : n ≤ p.upper) : Good n := by
  obtain ⟨r,z,hr,e⟩ := locate p.a n (hp.2.trans lo.le)
  subst n
  exact all r (by omega) hr z lo hi

end Decagonal

namespace Decagonal

/- Product table for 2^8. The conversion computes a literal once.
The subtype equality certifies the result by definitional equality. -/
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
def seed8 : {v : ℕ // v = roll 256 1048576 512} := by
  conv => pattern (roll 256 1048576 512); reduce
  exact ⟨_,rfl⟩

def p8 : Panel := ⟨8,100000000,268435456,32,seed8.val⟩

theorem ready8 : Ready p8 := by
  exact ⟨prepared (a := 8) (L := 100000000) (H := 268435456) (J := 32)
    (cap := 512) (by decide) seed8,by decide +kernel⟩

theorem rows8_0_64 : Rows p8 0 64 :=
  block ready8 0 64 [] (by decide +kernel)

theorem rows8_64_128 : Rows p8 64 128 :=
  block ready8 64 64 [] (by decide +kernel)

theorem rows8_0_128 : Rows p8 0 128 := join rows8_0_64 rows8_64_128

theorem rows8_128_192 : Rows p8 128 192 :=
  block ready8 128 64 [] (by decide +kernel)

theorem rows8_192_256 : Rows p8 192 256 :=
  block ready8 192 64 [] (by decide +kernel)

theorem rows8_128_256 : Rows p8 128 256 := join rows8_128_192 rows8_192_256

theorem rows8_0_256 : Rows p8 0 256 := join rows8_0_128 rows8_128_256

theorem stage8 {n : ℕ} (lo : 100000000 < n) (hi : n ≤ 268435456) : Good n :=
  finish ready8 rows8_0_256 lo hi

/- Product table for 2^9. The conversion computes a literal once.
The subtype equality certifies the result by definitional equality. -/
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
def seed9 : {v : ℕ // v = roll 512 2097152 560} := by
  conv => pattern (roll 512 2097152 560); reduce
  exact ⟨_,rfl⟩

def p9 : Panel := ⟨9,268435456,1073741824,32,seed9.val⟩

theorem ready9 : Ready p9 := by
  exact ⟨prepared (a := 9) (L := 268435456) (H := 1073741824) (J := 32)
    (cap := 560) (by decide) seed9,by decide +kernel⟩

theorem rows9_0_64 : Rows p9 0 64 :=
  block ready9 0 64 [] (by decide +kernel)

theorem rows9_64_128 : Rows p9 64 128 :=
  block ready9 64 64 [(90,615799,346,8,173,7109)] (by decide +kernel)

theorem rows9_0_128 : Rows p9 0 128 := join rows9_0_64 rows9_64_128

theorem rows9_128_192 : Rows p9 128 192 :=
  block ready9 128 64 [] (by decide +kernel)

theorem rows9_192_256 : Rows p9 192 256 :=
  block ready9 192 64 [] (by decide +kernel)

theorem rows9_128_256 : Rows p9 128 256 := join rows9_128_192 rows9_192_256

theorem rows9_0_256 : Rows p9 0 256 := join rows9_0_128 rows9_128_256

theorem rows9_256_320 : Rows p9 256 320 :=
  block ready9 256 64 [] (by decide +kernel)

theorem rows9_320_384 : Rows p9 320 384 :=
  block ready9 320 64 [] (by decide +kernel)

theorem rows9_256_384 : Rows p9 256 384 := join rows9_256_320 rows9_320_384

theorem rows9_384_448 : Rows p9 384 448 :=
  block ready9 384 64 [(401,590306,145,8,269,4397)] (by decide +kernel)

theorem rows9_448_512 : Rows p9 448 512 :=
  block ready9 448 64 [(500,701042,244,8,67,20971)] (by decide +kernel)

theorem rows9_384_512 : Rows p9 384 512 := join rows9_384_448 rows9_448_512

theorem rows9_256_512 : Rows p9 256 512 := join rows9_256_384 rows9_384_512

theorem rows9_0_512 : Rows p9 0 512 := join rows9_0_256 rows9_256_512

theorem stage9 {n : ℕ} (lo : 268435456 < n) (hi : n ≤ 1073741824) : Good n :=
  finish ready9 rows9_0_512 lo hi

/- Product table for 2^10. The conversion computes a literal once.
The subtype equality certifies the result by definitional equality. -/
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
def seed10 : {v : ℕ // v = roll 1024 4194304 560} := by
  conv => pattern (roll 1024 4194304 560); reduce
  exact ⟨_,rfl⟩

def p10 : Panel := ⟨10,1073741824,4294967296,32,seed10.val⟩

theorem ready10 : Ready p10 := by
  exact ⟨prepared (a := 10) (L := 1073741824) (H := 4294967296) (J := 32)
    (cap := 560) (by decide) seed10,by decide +kernel⟩

theorem rows10_0_32 : Rows p10 0 32 :=
  block ready10 0 32 [] (by decide +kernel)

theorem rows10_32_64 : Rows p10 32 64 :=
  block ready10 32 32 [] (by decide +kernel)

theorem rows10_0_64 : Rows p10 0 64 := join rows10_0_32 rows10_32_64

theorem rows10_64_96 : Rows p10 64 96 :=
  block ready10 64 32 [] (by decide +kernel)

theorem rows10_96_128 : Rows p10 96 128 :=
  block ready10 96 32 [] (by decide +kernel)

theorem rows10_64_128 : Rows p10 64 128 := join rows10_64_96 rows10_96_128

theorem rows10_0_128 : Rows p10 0 128 := join rows10_0_64 rows10_64_128

theorem rows10_128_160 : Rows p10 128 160 :=
  block ready10 128 32 [] (by decide +kernel)

theorem rows10_160_192 : Rows p10 160 192 :=
  block ready10 160 32 [] (by decide +kernel)

theorem rows10_128_192 : Rows p10 128 192 := join rows10_128_160 rows10_160_192

theorem rows10_192_224 : Rows p10 192 224 :=
  block ready10 192 32 [] (by decide +kernel)

theorem rows10_224_256 : Rows p10 224 256 :=
  block ready10 224 32 [] (by decide +kernel)

theorem rows10_192_256 : Rows p10 192 256 := join rows10_192_224 rows10_224_256

theorem rows10_128_256 : Rows p10 128 256 := join rows10_128_192 rows10_192_256

theorem rows10_0_256 : Rows p10 0 256 := join rows10_0_128 rows10_128_256

theorem rows10_256_288 : Rows p10 256 288 :=
  block ready10 256 32 [] (by decide +kernel)

theorem rows10_288_320 : Rows p10 288 320 :=
  block ready10 288 32 [] (by decide +kernel)

theorem rows10_256_320 : Rows p10 256 320 := join rows10_256_288 rows10_288_320

theorem rows10_320_352 : Rows p10 320 352 :=
  block ready10 320 32 [] (by decide +kernel)

theorem rows10_352_384 : Rows p10 352 384 :=
  block ready10 352 32 [] (by decide +kernel)

theorem rows10_320_384 : Rows p10 320 384 := join rows10_320_352 rows10_352_384

theorem rows10_256_384 : Rows p10 256 384 := join rows10_256_320 rows10_320_384

theorem rows10_384_416 : Rows p10 384 416 :=
  block ready10 384 32 [] (by decide +kernel)

theorem rows10_416_448 : Rows p10 416 448 :=
  block ready10 416 32 [] (by decide +kernel)

theorem rows10_384_448 : Rows p10 384 448 := join rows10_384_416 rows10_416_448

theorem rows10_448_480 : Rows p10 448 480 :=
  block ready10 448 32 [] (by decide +kernel)

theorem rows10_480_512 : Rows p10 480 512 :=
  block ready10 480 32 [] (by decide +kernel)

theorem rows10_448_512 : Rows p10 448 512 := join rows10_448_480 rows10_480_512

theorem rows10_384_512 : Rows p10 384 512 := join rows10_384_448 rows10_448_512

theorem rows10_256_512 : Rows p10 256 512 := join rows10_256_384 rows10_384_512

theorem rows10_0_512 : Rows p10 0 512 := join rows10_0_256 rows10_256_512

theorem rows10_512_544 : Rows p10 512 544 :=
  block ready10 512 32 [] (by decide +kernel)

theorem rows10_544_576 : Rows p10 544 576 :=
  block ready10 544 32 [] (by decide +kernel)

theorem rows10_512_576 : Rows p10 512 576 := join rows10_512_544 rows10_544_576

theorem rows10_576_608 : Rows p10 576 608 :=
  block ready10 576 32 [] (by decide +kernel)

theorem rows10_608_640 : Rows p10 608 640 :=
  block ready10 608 32 [] (by decide +kernel)

theorem rows10_576_640 : Rows p10 576 640 := join rows10_576_608 rows10_608_640

theorem rows10_512_640 : Rows p10 512 640 := join rows10_512_576 rows10_576_640

theorem rows10_640_672 : Rows p10 640 672 :=
  block ready10 640 32 [] (by decide +kernel)

theorem rows10_672_704 : Rows p10 672 704 :=
  block ready10 672 32 [] (by decide +kernel)

theorem rows10_640_704 : Rows p10 640 704 := join rows10_640_672 rows10_672_704

theorem rows10_704_736 : Rows p10 704 736 :=
  block ready10 704 32 [] (by decide +kernel)

theorem rows10_736_768 : Rows p10 736 768 :=
  block ready10 736 32 [] (by decide +kernel)

theorem rows10_704_768 : Rows p10 704 768 := join rows10_704_736 rows10_736_768

theorem rows10_640_768 : Rows p10 640 768 := join rows10_640_704 rows10_704_768

theorem rows10_512_768 : Rows p10 512 768 := join rows10_512_640 rows10_640_768

theorem rows10_768_800 : Rows p10 768 800 :=
  block ready10 768 32 [(796,1515908,2332,9,409,7321), (798,1215818,4894,10,739,1522)] (by decide +kernel)

theorem rows10_800_832 : Rows p10 800 832 :=
  block ready10 800 32 [] (by decide +kernel)

theorem rows10_768_832 : Rows p10 768 832 := join rows10_768_800 rows10_800_832

theorem rows10_832_864 : Rows p10 832 864 :=
  block ready10 832 32 [] (by decide +kernel)

theorem rows10_864_896 : Rows p10 864 896 :=
  block ready10 864 32 [] (by decide +kernel)

theorem rows10_832_896 : Rows p10 832 896 := join rows10_832_864 rows10_864_896

theorem rows10_768_896 : Rows p10 768 896 := join rows10_768_832 rows10_832_896

theorem rows10_896_928 : Rows p10 896 928 :=
  block ready10 896 32 [] (by decide +kernel)

theorem rows10_928_960 : Rows p10 928 960 :=
  block ready10 928 32 [] (by decide +kernel)

theorem rows10_896_960 : Rows p10 896 960 := join rows10_896_928 rows10_928_960

theorem rows10_960_992 : Rows p10 960 992 :=
  block ready10 960 32 [] (by decide +kernel)

theorem rows10_992_1024 : Rows p10 992 1024 :=
  block ready10 992 32 [] (by decide +kernel)

theorem rows10_960_1024 : Rows p10 960 1024 := join rows10_960_992 rows10_992_1024

theorem rows10_896_1024 : Rows p10 896 1024 := join rows10_896_960 rows10_960_1024

theorem rows10_768_1024 : Rows p10 768 1024 := join rows10_768_896 rows10_896_1024

theorem rows10_512_1024 : Rows p10 512 1024 := join rows10_512_768 rows10_768_1024

theorem rows10_0_1024 : Rows p10 0 1024 := join rows10_0_512 rows10_512_1024

theorem stage10 {n : ℕ} (lo : 1073741824 < n) (hi : n ≤ 4294967296) : Good n :=
  finish ready10 rows10_0_1024 lo hi

/- Product table for 2^11. The conversion computes a literal once.
The subtype equality certifies the result by definitional equality. -/
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
def seed11 : {v : ℕ // v = roll 2048 8388608 560} := by
  conv => pattern (roll 2048 8388608 560); reduce
  exact ⟨_,rfl⟩

def p11 : Panel := ⟨11,4294967296,17179869184,32,seed11.val⟩

theorem ready11 : Ready p11 := by
  exact ⟨prepared (a := 11) (L := 4294967296) (H := 17179869184) (J := 32)
    (cap := 560) (by decide) seed11,by decide +kernel⟩

theorem rows11_0_16 : Rows p11 0 16 :=
  block ready11 0 16 [] (by decide +kernel)

theorem rows11_16_32 : Rows p11 16 32 :=
  block ready11 16 16 [] (by decide +kernel)

theorem rows11_0_32 : Rows p11 0 32 := join rows11_0_16 rows11_16_32

theorem rows11_32_48 : Rows p11 32 48 :=
  block ready11 32 16 [] (by decide +kernel)

theorem rows11_48_64 : Rows p11 48 64 :=
  block ready11 48 16 [(51,2319319,2099,11,631,3662)] (by decide +kernel)

theorem rows11_32_64 : Rows p11 32 64 := join rows11_32_48 rows11_48_64

theorem rows11_0_64 : Rows p11 0 64 := join rows11_0_32 rows11_32_64

theorem rows11_64_80 : Rows p11 64 80 :=
  block ready11 64 16 [] (by decide +kernel)

theorem rows11_80_96 : Rows p11 80 96 :=
  block ready11 80 16 [] (by decide +kernel)

theorem rows11_64_96 : Rows p11 64 96 := join rows11_64_80 rows11_80_96

theorem rows11_96_112 : Rows p11 96 112 :=
  block ready11 96 16 [] (by decide +kernel)

theorem rows11_112_128 : Rows p11 112 128 :=
  block ready11 112 16 [] (by decide +kernel)

theorem rows11_96_128 : Rows p11 96 128 := join rows11_96_112 rows11_112_128

theorem rows11_64_128 : Rows p11 64 128 := join rows11_64_96 rows11_96_128

theorem rows11_0_128 : Rows p11 0 128 := join rows11_0_64 rows11_64_128

theorem rows11_128_144 : Rows p11 128 144 :=
  block ready11 128 16 [] (by decide +kernel)

theorem rows11_144_160 : Rows p11 144 160 :=
  block ready11 144 16 [] (by decide +kernel)

theorem rows11_128_160 : Rows p11 128 160 := join rows11_128_144 rows11_144_160

theorem rows11_160_176 : Rows p11 160 176 :=
  block ready11 160 16 [] (by decide +kernel)

theorem rows11_176_192 : Rows p11 176 192 :=
  block ready11 176 16 [] (by decide +kernel)

theorem rows11_160_192 : Rows p11 160 192 := join rows11_160_176 rows11_176_192

theorem rows11_128_192 : Rows p11 128 192 := join rows11_128_160 rows11_160_192

theorem rows11_192_208 : Rows p11 192 208 :=
  block ready11 192 16 [] (by decide +kernel)

theorem rows11_208_224 : Rows p11 208 224 :=
  block ready11 208 16 [] (by decide +kernel)

theorem rows11_192_224 : Rows p11 192 224 := join rows11_192_208 rows11_208_224

theorem rows11_224_240 : Rows p11 224 240 :=
  block ready11 224 16 [] (by decide +kernel)

theorem rows11_240_256 : Rows p11 240 256 :=
  block ready11 240 16 [(252,2428507,252,11,653,3719)] (by decide +kernel)

theorem rows11_224_256 : Rows p11 224 256 := join rows11_224_240 rows11_240_256

theorem rows11_192_256 : Rows p11 192 256 := join rows11_192_224 rows11_224_256

theorem rows11_128_256 : Rows p11 128 256 := join rows11_128_192 rows11_192_256

theorem rows11_0_256 : Rows p11 0 256 := join rows11_0_128 rows11_128_256

theorem rows11_256_272 : Rows p11 256 272 :=
  block ready11 256 16 [] (by decide +kernel)

theorem rows11_272_288 : Rows p11 272 288 :=
  block ready11 272 16 [] (by decide +kernel)

theorem rows11_256_288 : Rows p11 256 288 := join rows11_256_272 rows11_272_288

theorem rows11_288_304 : Rows p11 288 304 :=
  block ready11 288 16 [(302,2261213,4398,11,1097,2027)] (by decide +kernel)

theorem rows11_304_320 : Rows p11 304 320 :=
  block ready11 304 16 [] (by decide +kernel)

theorem rows11_288_320 : Rows p11 288 320 := join rows11_288_304 rows11_304_320

theorem rows11_256_320 : Rows p11 256 320 := join rows11_256_288 rows11_288_320

theorem rows11_320_336 : Rows p11 320 336 :=
  block ready11 320 16 [] (by decide +kernel)

theorem rows11_336_352 : Rows p11 336 352 :=
  block ready11 336 16 [(339,4343659,2387,11,881,4918)] (by decide +kernel)

theorem rows11_320_352 : Rows p11 320 352 := join rows11_320_336 rows11_336_352

theorem rows11_352_368 : Rows p11 352 368 :=
  block ready11 352 16 [] (by decide +kernel)

theorem rows11_368_384 : Rows p11 368 384 :=
  block ready11 368 16 [] (by decide +kernel)

theorem rows11_352_384 : Rows p11 352 384 := join rows11_352_368 rows11_368_384

theorem rows11_320_384 : Rows p11 320 384 := join rows11_320_352 rows11_352_384

theorem rows11_256_384 : Rows p11 256 384 := join rows11_256_320 rows11_320_384

theorem rows11_384_400 : Rows p11 384 400 :=
  block ready11 384 16 [] (by decide +kernel)

theorem rows11_400_416 : Rows p11 400 416 :=
  block ready11 400 16 [(403,2953967,4499,11,659,4423)] (by decide +kernel)

theorem rows11_384_416 : Rows p11 384 416 := join rows11_384_400 rows11_400_416

theorem rows11_416_432 : Rows p11 416 432 :=
  block ready11 416 16 [] (by decide +kernel)

theorem rows11_432_448 : Rows p11 432 448 :=
  block ready11 432 16 [] (by decide +kernel)

theorem rows11_416_448 : Rows p11 416 448 := join rows11_416_432 rows11_432_448

theorem rows11_384_448 : Rows p11 384 448 := join rows11_384_416 rows11_416_448

theorem rows11_448_464 : Rows p11 448 464 :=
  block ready11 448 16 [(456,3380134,8648,11,953,3394), (460,2543102,27084,11,641,1733)] (by decide +kernel)

theorem rows11_464_480 : Rows p11 464 480 :=
  block ready11 464 16 [] (by decide +kernel)

theorem rows11_448_480 : Rows p11 448 480 := join rows11_448_464 rows11_464_480

theorem rows11_480_496 : Rows p11 480 496 :=
  block ready11 480 16 [] (by decide +kernel)

theorem rows11_496_512 : Rows p11 496 512 :=
  block ready11 496 16 [] (by decide +kernel)

theorem rows11_480_512 : Rows p11 480 512 := join rows11_480_496 rows11_496_512

theorem rows11_448_512 : Rows p11 448 512 := join rows11_448_480 rows11_480_512

theorem rows11_384_512 : Rows p11 384 512 := join rows11_384_448 rows11_448_512

theorem rows11_256_512 : Rows p11 256 512 := join rows11_256_384 rows11_384_512

theorem rows11_0_512 : Rows p11 0 512 := join rows11_0_256 rows11_256_512

theorem rows11_512_528 : Rows p11 512 528 :=
  block ready11 512 16 [] (by decide +kernel)

theorem rows11_528_544 : Rows p11 528 544 :=
  block ready11 528 16 [] (by decide +kernel)

theorem rows11_512_544 : Rows p11 512 544 := join rows11_512_528 rows11_528_544

theorem rows11_544_560 : Rows p11 544 560 :=
  block ready11 544 16 [] (by decide +kernel)

theorem rows11_560_576 : Rows p11 560 576 :=
  block ready11 560 16 [] (by decide +kernel)

theorem rows11_544_576 : Rows p11 544 576 := join rows11_544_560 rows11_560_576

theorem rows11_512_576 : Rows p11 512 576 := join rows11_512_544 rows11_544_576

theorem rows11_576_592 : Rows p11 576 592 :=
  block ready11 576 16 [(579,2148709,4675,11,599,3517)] (by decide +kernel)

theorem rows11_592_608 : Rows p11 592 608 :=
  block ready11 592 16 [] (by decide +kernel)

theorem rows11_576_608 : Rows p11 576 608 := join rows11_576_592 rows11_592_608

theorem rows11_608_624 : Rows p11 608 624 :=
  block ready11 608 16 [] (by decide +kernel)

theorem rows11_624_640 : Rows p11 624 640 :=
  block ready11 624 16 [] (by decide +kernel)

theorem rows11_608_640 : Rows p11 608 640 := join rows11_608_624 rows11_624_640

theorem rows11_576_640 : Rows p11 576 640 := join rows11_576_608 rows11_608_640

theorem rows11_512_640 : Rows p11 512 640 := join rows11_512_576 rows11_576_640

theorem rows11_640_656 : Rows p11 640 656 :=
  block ready11 640 16 [] (by decide +kernel)

theorem rows11_656_672 : Rows p11 656 672 :=
  block ready11 656 16 [] (by decide +kernel)

theorem rows11_640_672 : Rows p11 640 672 := join rows11_640_656 rows11_656_672

theorem rows11_672_688 : Rows p11 672 688 :=
  block ready11 672 16 [] (by decide +kernel)

theorem rows11_688_704 : Rows p11 688 704 :=
  block ready11 688 16 [] (by decide +kernel)

theorem rows11_672_704 : Rows p11 672 704 := join rows11_672_688 rows11_688_704

theorem rows11_640_704 : Rows p11 640 704 := join rows11_640_672 rows11_672_704

theorem rows11_704_720 : Rows p11 704 720 :=
  block ready11 704 16 [(705,2330446,27329,11,773,1129), (715,2236697,6859,11,571,3758)] (by decide +kernel)

theorem rows11_720_736 : Rows p11 720 736 :=
  block ready11 720 16 [] (by decide +kernel)

theorem rows11_704_736 : Rows p11 704 736 := join rows11_704_720 rows11_720_736

theorem rows11_736_752 : Rows p11 736 752 :=
  block ready11 736 16 [] (by decide +kernel)

theorem rows11_752_768 : Rows p11 752 768 :=
  block ready11 752 16 [] (by decide +kernel)

theorem rows11_736_768 : Rows p11 736 768 := join rows11_736_752 rows11_752_768

theorem rows11_704_768 : Rows p11 704 768 := join rows11_704_736 rows11_736_768

theorem rows11_640_768 : Rows p11 640 768 := join rows11_640_704 rows11_704_768

theorem rows11_512_768 : Rows p11 512 768 := join rows11_512_640 rows11_640_768

theorem rows11_768_784 : Rows p11 768 784 :=
  block ready11 768 16 [] (by decide +kernel)

theorem rows11_784_800 : Rows p11 784 800 :=
  block ready11 784 16 [(789,2695162,789,11,947,2846)] (by decide +kernel)

theorem rows11_768_800 : Rows p11 768 800 := join rows11_768_784 rows11_784_800

theorem rows11_800_816 : Rows p11 800 816 :=
  block ready11 800 16 [] (by decide +kernel)

theorem rows11_816_832 : Rows p11 816 832 :=
  block ready11 816 16 [] (by decide +kernel)

theorem rows11_800_832 : Rows p11 800 832 := join rows11_800_816 rows11_816_832

theorem rows11_768_832 : Rows p11 768 832 := join rows11_768_800 rows11_800_832

theorem rows11_832_848 : Rows p11 832 848 :=
  block ready11 832 16 [] (by decide +kernel)

theorem rows11_848_864 : Rows p11 848 864 :=
  block ready11 848 16 [] (by decide +kernel)

theorem rows11_832_864 : Rows p11 832 864 := join rows11_832_848 rows11_848_864

theorem rows11_864_880 : Rows p11 864 880 :=
  block ready11 864 16 [] (by decide +kernel)

theorem rows11_880_896 : Rows p11 880 896 :=
  block ready11 880 16 [(884,2645519,2932,11,859,3062)] (by decide +kernel)

theorem rows11_864_896 : Rows p11 864 896 := join rows11_864_880 rows11_880_896

theorem rows11_832_896 : Rows p11 832 896 := join rows11_832_864 rows11_864_896

theorem rows11_768_896 : Rows p11 768 896 := join rows11_768_832 rows11_832_896

theorem rows11_896_912 : Rows p11 896 912 :=
  block ready11 896 16 [] (by decide +kernel)

theorem rows11_912_928 : Rows p11 912 928 :=
  block ready11 912 16 [] (by decide +kernel)

theorem rows11_896_928 : Rows p11 896 928 := join rows11_896_912 rows11_912_928

theorem rows11_928_944 : Rows p11 928 944 :=
  block ready11 928 16 [(941,2458601,13229,11,1373,1543)] (by decide +kernel)

theorem rows11_944_960 : Rows p11 944 960 :=
  block ready11 944 16 [] (by decide +kernel)

theorem rows11_928_960 : Rows p11 928 960 := join rows11_928_944 rows11_944_960

theorem rows11_896_960 : Rows p11 896 960 := join rows11_896_928 rows11_928_960

theorem rows11_960_976 : Rows p11 960 976 :=
  block ready11 960 16 [(969,3173617,21449,11,1249,1823)] (by decide +kernel)

theorem rows11_976_992 : Rows p11 976 992 :=
  block ready11 976 16 [] (by decide +kernel)

theorem rows11_960_992 : Rows p11 960 992 := join rows11_960_976 rows11_976_992

theorem rows11_992_1008 : Rows p11 992 1008 :=
  block ready11 992 16 [] (by decide +kernel)

theorem rows11_1008_1024 : Rows p11 1008 1024 :=
  block ready11 1008 16 [] (by decide +kernel)

theorem rows11_992_1024 : Rows p11 992 1024 := join rows11_992_1008 rows11_1008_1024

theorem rows11_960_1024 : Rows p11 960 1024 := join rows11_960_992 rows11_992_1024

theorem rows11_896_1024 : Rows p11 896 1024 := join rows11_896_960 rows11_960_1024

theorem rows11_768_1024 : Rows p11 768 1024 := join rows11_768_896 rows11_896_1024

theorem rows11_512_1024 : Rows p11 512 1024 := join rows11_512_768 rows11_768_1024

theorem rows11_0_1024 : Rows p11 0 1024 := join rows11_0_512 rows11_512_1024

theorem rows11_1024_1040 : Rows p11 1024 1040 :=
  block ready11 1024 16 [] (by decide +kernel)

theorem rows11_1040_1056 : Rows p11 1040 1056 :=
  block ready11 1040 16 [] (by decide +kernel)

theorem rows11_1024_1056 : Rows p11 1024 1056 := join rows11_1024_1040 rows11_1040_1056

theorem rows11_1056_1072 : Rows p11 1056 1072 :=
  block ready11 1056 16 [] (by decide +kernel)

theorem rows11_1072_1088 : Rows p11 1072 1088 :=
  block ready11 1072 16 [] (by decide +kernel)

theorem rows11_1056_1088 : Rows p11 1056 1088 := join rows11_1056_1072 rows11_1072_1088

theorem rows11_1024_1088 : Rows p11 1024 1088 := join rows11_1024_1056 rows11_1056_1088

theorem rows11_1088_1104 : Rows p11 1088 1104 :=
  block ready11 1088 16 [] (by decide +kernel)

theorem rows11_1104_1120 : Rows p11 1104 1120 :=
  block ready11 1104 16 [] (by decide +kernel)

theorem rows11_1088_1120 : Rows p11 1088 1120 := join rows11_1088_1104 rows11_1104_1120

theorem rows11_1120_1136 : Rows p11 1120 1136 :=
  block ready11 1120 16 [] (by decide +kernel)

theorem rows11_1136_1152 : Rows p11 1136 1152 :=
  block ready11 1136 16 [] (by decide +kernel)

theorem rows11_1120_1152 : Rows p11 1120 1152 := join rows11_1120_1136 rows11_1136_1152

theorem rows11_1088_1152 : Rows p11 1088 1152 := join rows11_1088_1120 rows11_1120_1152

theorem rows11_1024_1152 : Rows p11 1024 1152 := join rows11_1024_1088 rows11_1088_1152

theorem rows11_1152_1168 : Rows p11 1152 1168 :=
  block ready11 1152 16 [(1153,2774207,5249,11,919,2963)] (by decide +kernel)

theorem rows11_1168_1184 : Rows p11 1168 1184 :=
  block ready11 1168 16 [] (by decide +kernel)

theorem rows11_1152_1184 : Rows p11 1152 1184 := join rows11_1152_1168 rows11_1168_1184

theorem rows11_1184_1200 : Rows p11 1184 1200 :=
  block ready11 1184 16 [(1196,2485036,5292,11,599,4062)] (by decide +kernel)

theorem rows11_1200_1216 : Rows p11 1200 1216 :=
  block ready11 1200 16 [] (by decide +kernel)

theorem rows11_1184_1216 : Rows p11 1184 1216 := join rows11_1184_1200 rows11_1200_1216

theorem rows11_1152_1216 : Rows p11 1152 1216 := join rows11_1152_1184 rows11_1184_1216

theorem rows11_1216_1232 : Rows p11 1216 1232 :=
  block ready11 1216 16 [] (by decide +kernel)

theorem rows11_1232_1248 : Rows p11 1232 1248 :=
  block ready11 1232 16 [] (by decide +kernel)

theorem rows11_1216_1248 : Rows p11 1216 1248 := join rows11_1216_1232 rows11_1232_1248

theorem rows11_1248_1264 : Rows p11 1248 1264 :=
  block ready11 1248 16 [] (by decide +kernel)

theorem rows11_1264_1280 : Rows p11 1264 1280 :=
  block ready11 1264 16 [] (by decide +kernel)

theorem rows11_1248_1280 : Rows p11 1248 1280 := join rows11_1248_1264 rows11_1264_1280

theorem rows11_1216_1280 : Rows p11 1216 1280 := join rows11_1216_1248 rows11_1248_1280

theorem rows11_1152_1280 : Rows p11 1152 1280 := join rows11_1152_1216 rows11_1216_1280

theorem rows11_1024_1280 : Rows p11 1024 1280 := join rows11_1024_1152 rows11_1152_1280

theorem rows11_1280_1296 : Rows p11 1280 1296 :=
  block ready11 1280 16 [] (by decide +kernel)

theorem rows11_1296_1312 : Rows p11 1296 1312 :=
  block ready11 1296 16 [] (by decide +kernel)

theorem rows11_1280_1312 : Rows p11 1280 1312 := join rows11_1280_1296 rows11_1296_1312

theorem rows11_1312_1328 : Rows p11 1312 1328 :=
  block ready11 1312 16 [(1314,2168029,9506,11,967,2063), (1324,2243669,13612,11,1163,1621), (1327,3385846,1327,11,607,5578)] (by decide +kernel)

theorem rows11_1328_1344 : Rows p11 1328 1344 :=
  block ready11 1328 16 [(1331,2150084,1331,11,683,3148)] (by decide +kernel)

theorem rows11_1312_1344 : Rows p11 1312 1344 := join rows11_1312_1328 rows11_1328_1344

theorem rows11_1280_1344 : Rows p11 1280 1344 := join rows11_1280_1312 rows11_1312_1344

theorem rows11_1344_1360 : Rows p11 1344 1360 :=
  block ready11 1344 16 [(1352,2963783,1352,11,1579,1877), (1353,2635834,6473,10,1873,2731)] (by decide +kernel)

theorem rows11_1360_1376 : Rows p11 1360 1376 :=
  block ready11 1360 16 [] (by decide +kernel)

theorem rows11_1344_1376 : Rows p11 1344 1376 := join rows11_1344_1360 rows11_1360_1376

theorem rows11_1376_1392 : Rows p11 1376 1392 :=
  block ready11 1376 16 [] (by decide +kernel)

theorem rows11_1392_1408 : Rows p11 1392 1408 :=
  block ready11 1392 16 [] (by decide +kernel)

theorem rows11_1376_1408 : Rows p11 1376 1408 := join rows11_1376_1392 rows11_1392_1408

theorem rows11_1344_1408 : Rows p11 1344 1408 := join rows11_1344_1376 rows11_1376_1408

theorem rows11_1280_1408 : Rows p11 1280 1408 := join rows11_1280_1344 rows11_1344_1408

theorem rows11_1408_1424 : Rows p11 1408 1424 :=
  block ready11 1408 16 [] (by decide +kernel)

theorem rows11_1424_1440 : Rows p11 1424 1440 :=
  block ready11 1424 16 [] (by decide +kernel)

theorem rows11_1408_1440 : Rows p11 1408 1440 := join rows11_1408_1424 rows11_1424_1440

theorem rows11_1440_1456 : Rows p11 1440 1456 :=
  block ready11 1440 16 [] (by decide +kernel)

theorem rows11_1456_1472 : Rows p11 1456 1472 :=
  block ready11 1456 16 [(1459,2547767,17843,11,677,2851)] (by decide +kernel)

theorem rows11_1440_1472 : Rows p11 1440 1472 := join rows11_1440_1456 rows11_1456_1472

theorem rows11_1408_1472 : Rows p11 1408 1472 := join rows11_1408_1440 rows11_1440_1472

theorem rows11_1472_1488 : Rows p11 1472 1488 :=
  block ready11 1472 16 [(1475,2135888,3523,11,811,2609)] (by decide +kernel)

theorem rows11_1488_1504 : Rows p11 1488 1504 :=
  block ready11 1488 16 [] (by decide +kernel)

theorem rows11_1472_1504 : Rows p11 1472 1504 := join rows11_1472_1488 rows11_1488_1504

theorem rows11_1504_1520 : Rows p11 1504 1520 :=
  block ready11 1504 16 [] (by decide +kernel)

theorem rows11_1520_1536 : Rows p11 1520 1536 :=
  block ready11 1520 16 [] (by decide +kernel)

theorem rows11_1504_1536 : Rows p11 1504 1536 := join rows11_1504_1520 rows11_1520_1536

theorem rows11_1472_1536 : Rows p11 1472 1536 := join rows11_1472_1504 rows11_1504_1536

theorem rows11_1408_1536 : Rows p11 1408 1536 := join rows11_1408_1472 rows11_1472_1536

theorem rows11_1280_1536 : Rows p11 1280 1536 := join rows11_1280_1408 rows11_1408_1536

theorem rows11_1024_1536 : Rows p11 1024 1536 := join rows11_1024_1280 rows11_1280_1536

theorem rows11_1536_1552 : Rows p11 1536 1552 :=
  block ready11 1536 16 [] (by decide +kernel)

theorem rows11_1552_1568 : Rows p11 1552 1568 :=
  block ready11 1552 16 [(1558,2110544,3606,11,877,2383)] (by decide +kernel)

theorem rows11_1536_1568 : Rows p11 1536 1568 := join rows11_1536_1552 rows11_1552_1568

theorem rows11_1568_1584 : Rows p11 1568 1584 :=
  block ready11 1568 16 [] (by decide +kernel)

theorem rows11_1584_1600 : Rows p11 1584 1600 :=
  block ready11 1584 16 [] (by decide +kernel)

theorem rows11_1568_1600 : Rows p11 1568 1600 := join rows11_1568_1584 rows11_1584_1600

theorem rows11_1536_1600 : Rows p11 1536 1600 := join rows11_1536_1568 rows11_1568_1600

theorem rows11_1600_1616 : Rows p11 1600 1616 :=
  block ready11 1600 16 [] (by decide +kernel)

theorem rows11_1616_1632 : Rows p11 1616 1632 :=
  block ready11 1616 16 [] (by decide +kernel)

theorem rows11_1600_1632 : Rows p11 1600 1632 := join rows11_1600_1616 rows11_1616_1632

theorem rows11_1632_1648 : Rows p11 1632 1648 :=
  block ready11 1632 16 [(1641,3448681,617,10,953,7247), (1647,2275501,4719,10,59,75841)] (by decide +kernel)

theorem rows11_1648_1664 : Rows p11 1648 1664 :=
  block ready11 1648 16 [] (by decide +kernel)

theorem rows11_1632_1664 : Rows p11 1632 1664 := join rows11_1632_1648 rows11_1648_1664

theorem rows11_1600_1664 : Rows p11 1600 1664 := join rows11_1600_1632 rows11_1632_1664

theorem rows11_1536_1664 : Rows p11 1536 1664 := join rows11_1536_1600 rows11_1600_1664

theorem rows11_1664_1680 : Rows p11 1664 1680 :=
  block ready11 1664 16 [] (by decide +kernel)

theorem rows11_1680_1696 : Rows p11 1680 1696 :=
  block ready11 1680 16 [] (by decide +kernel)

theorem rows11_1664_1696 : Rows p11 1664 1696 := join rows11_1664_1680 rows11_1680_1696

theorem rows11_1696_1712 : Rows p11 1696 1712 :=
  block ready11 1696 16 [] (by decide +kernel)

theorem rows11_1712_1728 : Rows p11 1712 1728 :=
  block ready11 1712 16 [] (by decide +kernel)

theorem rows11_1696_1728 : Rows p11 1696 1728 := join rows11_1696_1712 rows11_1712_1728

theorem rows11_1664_1728 : Rows p11 1664 1728 := join rows11_1664_1696 rows11_1696_1728

theorem rows11_1728_1744 : Rows p11 1728 1744 :=
  block ready11 1728 16 [] (by decide +kernel)

theorem rows11_1744_1760 : Rows p11 1744 1760 :=
  block ready11 1744 16 [] (by decide +kernel)

theorem rows11_1728_1760 : Rows p11 1728 1760 := join rows11_1728_1744 rows11_1744_1760

theorem rows11_1760_1776 : Rows p11 1760 1776 :=
  block ready11 1760 16 [] (by decide +kernel)

theorem rows11_1776_1792 : Rows p11 1776 1792 :=
  block ready11 1776 16 [] (by decide +kernel)

theorem rows11_1760_1792 : Rows p11 1760 1792 := join rows11_1760_1776 rows11_1776_1792

theorem rows11_1728_1792 : Rows p11 1728 1792 := join rows11_1728_1760 rows11_1760_1792

theorem rows11_1664_1792 : Rows p11 1664 1792 := join rows11_1664_1728 rows11_1728_1792

theorem rows11_1536_1792 : Rows p11 1536 1792 := join rows11_1536_1664 rows11_1664_1792

theorem rows11_1792_1808 : Rows p11 1792 1808 :=
  block ready11 1792 16 [] (by decide +kernel)

theorem rows11_1808_1824 : Rows p11 1808 1824 :=
  block ready11 1808 16 [] (by decide +kernel)

theorem rows11_1792_1824 : Rows p11 1792 1824 := join rows11_1792_1808 rows11_1808_1824

theorem rows11_1824_1840 : Rows p11 1824 1840 :=
  block ready11 1824 16 [] (by decide +kernel)

theorem rows11_1840_1856 : Rows p11 1840 1856 :=
  block ready11 1840 16 [(1850,4880741,22330,11,1811,2161)] (by decide +kernel)

theorem rows11_1824_1856 : Rows p11 1824 1856 := join rows11_1824_1840 rows11_1840_1856

theorem rows11_1792_1856 : Rows p11 1792 1856 := join rows11_1792_1824 rows11_1824_1856

theorem rows11_1856_1872 : Rows p11 1856 1872 :=
  block ready11 1856 16 [] (by decide +kernel)

theorem rows11_1872_1888 : Rows p11 1872 1888 :=
  block ready11 1872 16 [(1883,2665967,12123,11,829,2878)] (by decide +kernel)

theorem rows11_1856_1888 : Rows p11 1856 1888 := join rows11_1856_1872 rows11_1872_1888

theorem rows11_1888_1904 : Rows p11 1888 1904 :=
  block ready11 1888 16 [(1894,2676452,12134,11,631,3797)] (by decide +kernel)

theorem rows11_1904_1920 : Rows p11 1904 1920 :=
  block ready11 1904 16 [(1906,2318846,28530,11,613,1201)] (by decide +kernel)

theorem rows11_1888_1920 : Rows p11 1888 1920 := join rows11_1888_1904 rows11_1904_1920

theorem rows11_1856_1920 : Rows p11 1856 1920 := join rows11_1856_1888 rows11_1888_1920

theorem rows11_1792_1920 : Rows p11 1792 1920 := join rows11_1792_1856 rows11_1856_1920

theorem rows11_1920_1936 : Rows p11 1920 1936 :=
  block ready11 1920 16 [] (by decide +kernel)

theorem rows11_1936_1952 : Rows p11 1936 1952 :=
  block ready11 1936 16 [] (by decide +kernel)

theorem rows11_1920_1952 : Rows p11 1920 1952 := join rows11_1920_1936 rows11_1936_1952

theorem rows11_1952_1968 : Rows p11 1952 1968 :=
  block ready11 1952 16 [(1957,2293688,12197,11,1259,1597)] (by decide +kernel)

theorem rows11_1968_1984 : Rows p11 1968 1984 :=
  block ready11 1968 16 [] (by decide +kernel)

theorem rows11_1952_1984 : Rows p11 1952 1984 := join rows11_1952_1968 rows11_1968_1984

theorem rows11_1920_1984 : Rows p11 1920 1984 := join rows11_1920_1952 rows11_1952_1984

theorem rows11_1984_2000 : Rows p11 1984 2000 :=
  block ready11 1984 16 [] (by decide +kernel)

theorem rows11_2000_2016 : Rows p11 2000 2016 :=
  block ready11 2000 16 [] (by decide +kernel)

theorem rows11_1984_2016 : Rows p11 1984 2016 := join rows11_1984_2000 rows11_2000_2016

theorem rows11_2016_2032 : Rows p11 2016 2032 :=
  block ready11 2016 16 [] (by decide +kernel)

theorem rows11_2032_2048 : Rows p11 2032 2048 :=
  block ready11 2032 16 [] (by decide +kernel)

theorem rows11_2016_2048 : Rows p11 2016 2048 := join rows11_2016_2032 rows11_2032_2048

theorem rows11_1984_2048 : Rows p11 1984 2048 := join rows11_1984_2016 rows11_2016_2048

theorem rows11_1920_2048 : Rows p11 1920 2048 := join rows11_1920_1984 rows11_1984_2048

theorem rows11_1792_2048 : Rows p11 1792 2048 := join rows11_1792_1920 rows11_1920_2048

theorem rows11_1536_2048 : Rows p11 1536 2048 := join rows11_1536_1792 rows11_1792_2048

theorem rows11_1024_2048 : Rows p11 1024 2048 := join rows11_1024_1536 rows11_1536_2048

theorem rows11_0_2048 : Rows p11 0 2048 := join rows11_0_1024 rows11_1024_2048

theorem stage11 {n : ℕ} (lo : 4294967296 < n) (hi : n ≤ 17179869184) : Good n :=
  finish ready11 rows11_0_2048 lo hi

/- Product table for 2^12. The conversion computes a literal once.
The subtype equality certifies the result by definitional equality. -/
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 9000 in
def seed12 : {v : ℕ // v = roll 4096 8388608 560} := by
  conv => pattern (roll 4096 8388608 560); reduce
  exact ⟨_,rfl⟩

def p12 : Panel := ⟨12,17179869184,34359738368,22,seed12.val⟩

theorem ready12 : Ready p12 := by
  exact ⟨prepared (a := 12) (L := 17179869184) (H := 34359738368) (J := 22)
    (cap := 560) (by decide) seed12,by decide +kernel⟩

theorem rows12_0_32 : Rows p12 0 32 :=
  block ready12 0 32 [] (by decide +kernel)

theorem rows12_32_64 : Rows p12 32 64 :=
  block ready12 32 32 [(37,5842843,37,12,953,6131)] (by decide +kernel)

theorem rows12_0_64 : Rows p12 0 64 := join rows12_0_32 rows12_32_64

theorem rows12_64_96 : Rows p12 64 96 :=
  block ready12 64 32 [] (by decide +kernel)

theorem rows12_96_128 : Rows p12 96 128 :=
  block ready12 96 32 [(107,5527096,8299,12,827,6602)] (by decide +kernel)

theorem rows12_64_128 : Rows p12 64 128 := join rows12_64_96 rows12_96_128

theorem rows12_0_128 : Rows p12 0 128 := join rows12_0_64 rows12_64_128

theorem rows12_128_160 : Rows p12 128 160 :=
  block ready12 128 32 [] (by decide +kernel)

theorem rows12_160_192 : Rows p12 160 192 :=
  block ready12 160 32 [] (by decide +kernel)

theorem rows12_128_192 : Rows p12 128 192 := join rows12_128_160 rows12_160_192

theorem rows12_192_224 : Rows p12 192 224 :=
  block ready12 192 32 [] (by decide +kernel)

theorem rows12_224_256 : Rows p12 224 256 :=
  block ready12 224 32 [(224,4643902,224,12,1499,3098)] (by decide +kernel)

theorem rows12_192_256 : Rows p12 192 256 := join rows12_192_224 rows12_224_256

theorem rows12_128_256 : Rows p12 128 256 := join rows12_128_192 rows12_192_256

theorem rows12_0_256 : Rows p12 0 256 := join rows12_0_128 rows12_128_256

theorem rows12_256_288 : Rows p12 256 288 :=
  block ready12 256 32 [] (by decide +kernel)

theorem rows12_288_320 : Rows p12 288 320 :=
  block ready12 288 32 [(318,4213277,12606,12,1009,4022)] (by decide +kernel)

theorem rows12_256_320 : Rows p12 256 320 := join rows12_256_288 rows12_288_320

theorem rows12_320_352 : Rows p12 320 352 :=
  block ready12 320 32 [] (by decide +kernel)

theorem rows12_352_384 : Rows p12 352 384 :=
  block ready12 352 32 [] (by decide +kernel)

theorem rows12_320_384 : Rows p12 320 384 := join rows12_320_352 rows12_352_384

theorem rows12_256_384 : Rows p12 256 384 := join rows12_256_320 rows12_320_384

theorem rows12_384_416 : Rows p12 384 416 :=
  block ready12 384 32 [(391,4335013,391,12,601,7213), (391,6118340,49543,12,647,5752)] (by decide +kernel)

theorem rows12_416_448 : Rows p12 416 448 :=
  block ready12 416 32 [(423,5389037,423,12,1031,5227)] (by decide +kernel)

theorem rows12_384_448 : Rows p12 384 448 := join rows12_384_416 rows12_416_448

theorem rows12_448_480 : Rows p12 448 480 :=
  block ready12 448 32 [] (by decide +kernel)

theorem rows12_480_512 : Rows p12 480 512 :=
  block ready12 480 32 [] (by decide +kernel)

theorem rows12_448_512 : Rows p12 448 512 := join rows12_448_480 rows12_480_512

theorem rows12_384_512 : Rows p12 384 512 := join rows12_384_448 rows12_448_512

theorem rows12_256_512 : Rows p12 256 512 := join rows12_256_384 rows12_384_512

theorem rows12_0_512 : Rows p12 0 512 := join rows12_0_256 rows12_256_512

theorem rows12_512_544 : Rows p12 512 544 :=
  block ready12 512 32 [(522,7706264,21002,12,1423,5113), (540,5484329,8732,12,1907,2837)] (by decide +kernel)

theorem rows12_544_576 : Rows p12 544 576 :=
  block ready12 544 32 [(573,4795256,4669,12,1217,3923)] (by decide +kernel)

theorem rows12_512_576 : Rows p12 512 576 := join rows12_512_544 rows12_544_576

theorem rows12_576_608 : Rows p12 576 608 :=
  block ready12 576 32 [] (by decide +kernel)

theorem rows12_608_640 : Rows p12 608 640 :=
  block ready12 608 32 [] (by decide +kernel)

theorem rows12_576_640 : Rows p12 576 640 := join rows12_576_608 rows12_608_640

theorem rows12_512_640 : Rows p12 512 640 := join rows12_512_576 rows12_576_640

theorem rows12_640_672 : Rows p12 640 672 :=
  block ready12 640 32 [(648,4346063,6792,11,487,17665), (662,5896459,12950,12,593,9668)] (by decide +kernel)

theorem rows12_672_704 : Rows p12 672 704 :=
  block ready12 672 32 [(674,6464851,8866,12,2399,2663)] (by decide +kernel)

theorem rows12_640_704 : Rows p12 640 704 := join rows12_640_672 rows12_672_704

theorem rows12_704_736 : Rows p12 704 736 :=
  block ready12 704 32 [] (by decide +kernel)

theorem rows12_736_768 : Rows p12 736 768 :=
  block ready12 736 32 [] (by decide +kernel)

theorem rows12_704_768 : Rows p12 704 768 := join rows12_704_736 rows12_736_768

theorem rows12_640_768 : Rows p12 640 768 := join rows12_640_704 rows12_704_768

theorem rows12_512_768 : Rows p12 512 768 := join rows12_512_640 rows12_640_768

theorem rows12_768_800 : Rows p12 768 800 :=
  block ready12 768 32 [] (by decide +kernel)

theorem rows12_800_832 : Rows p12 800 832 :=
  block ready12 800 32 [(801,5271143,21281,12,571,8458)] (by decide +kernel)

theorem rows12_768_832 : Rows p12 768 832 := join rows12_768_800 rows12_800_832

theorem rows12_832_864 : Rows p12 832 864 :=
  block ready12 832 32 [(855,5320794,4951,12,1061,4993), (863,6009271,4959,12,1031,5806)] (by decide +kernel)

theorem rows12_864_896 : Rows p12 864 896 :=
  block ready12 864 32 [] (by decide +kernel)

theorem rows12_832_896 : Rows p12 832 896 := join rows12_832_864 rows12_864_896

theorem rows12_768_896 : Rows p12 768 896 := join rows12_768_832 rows12_832_896

theorem rows12_896_928 : Rows p12 896 928 :=
  block ready12 896 32 [(927,4392911,21407,12,859,4594)] (by decide +kernel)

theorem rows12_928_960 : Rows p12 928 960 :=
  block ready12 928 32 [] (by decide +kernel)

theorem rows12_896_960 : Rows p12 896 960 := join rows12_896_928 rows12_928_960

theorem rows12_960_992 : Rows p12 960 992 :=
  block ready12 960 32 [] (by decide +kernel)

theorem rows12_992_1024 : Rows p12 992 1024 :=
  block ready12 992 32 [(1009,4554677,46065,12,599,4146)] (by decide +kernel)

theorem rows12_960_1024 : Rows p12 960 1024 := join rows12_960_992 rows12_992_1024

theorem rows12_896_1024 : Rows p12 896 1024 := join rows12_896_960 rows12_960_1024

theorem rows12_768_1024 : Rows p12 768 1024 := join rows12_768_896 rows12_896_1024

theorem rows12_512_1024 : Rows p12 512 1024 := join rows12_512_768 rows12_768_1024

theorem rows12_0_1024 : Rows p12 0 1024 := join rows12_0_512 rows12_512_1024

theorem rows12_1024_1056 : Rows p12 1024 1056 :=
  block ready12 1024 32 [(1048,4957426,5144,12,569,8669)] (by decide +kernel)

theorem rows12_1056_1088 : Rows p12 1056 1088 :=
  block ready12 1056 32 [(1078,4329022,50230,12,653,2858)] (by decide +kernel)

theorem rows12_1024_1088 : Rows p12 1024 1088 := join rows12_1024_1056 rows12_1056_1088

theorem rows12_1088_1120 : Rows p12 1088 1120 :=
  block ready12 1088 32 [(1113,4745036,17497,12,631,7048), (1117,5747953,9309,12,1399,4049)] (by decide +kernel)

theorem rows12_1120_1152 : Rows p12 1120 1152 :=
  block ready12 1120 32 [] (by decide +kernel)

theorem rows12_1088_1152 : Rows p12 1088 1152 := join rows12_1088_1120 rows12_1120_1152

theorem rows12_1024_1152 : Rows p12 1024 1152 := join rows12_1024_1088 rows12_1088_1152

theorem rows12_1152_1184 : Rows p12 1152 1184 :=
  block ready12 1152 32 [(1179,4361999,1179,12,1609,2711), (1182,4483709,9374,12,739,5953)] (by decide +kernel)

theorem rows12_1184_1216 : Rows p12 1184 1216 :=
  block ready12 1184 32 [] (by decide +kernel)

theorem rows12_1152_1216 : Rows p12 1152 1216 := join rows12_1152_1184 rows12_1184_1216

theorem rows12_1216_1248 : Rows p12 1216 1248 :=
  block ready12 1216 32 [(1224,4511021,17608,12,643,6547), (1242,4256804,13530,12,821,4969)] (by decide +kernel)

theorem rows12_1248_1280 : Rows p12 1248 1280 :=
  block ready12 1248 32 [(1257,4864253,50409,12,1493,1597)] (by decide +kernel)

theorem rows12_1216_1280 : Rows p12 1216 1280 := join rows12_1216_1248 rows12_1248_1280

theorem rows12_1152_1280 : Rows p12 1152 1280 := join rows12_1152_1216 rows12_1216_1280

theorem rows12_1024_1280 : Rows p12 1024 1280 := join rows12_1024_1152 rows12_1152_1280

theorem rows12_1280_1312 : Rows p12 1280 1312 :=
  block ready12 1280 32 [] (by decide +kernel)

theorem rows12_1312_1344 : Rows p12 1312 1344 :=
  block ready12 1312 32 [] (by decide +kernel)

theorem rows12_1280_1344 : Rows p12 1280 1344 := join rows12_1280_1312 rows12_1312_1344

theorem rows12_1344_1376 : Rows p12 1344 1376 :=
  block ready12 1344 32 [] (by decide +kernel)

theorem rows12_1376_1408 : Rows p12 1376 1408 :=
  block ready12 1376 32 [] (by decide +kernel)

theorem rows12_1344_1408 : Rows p12 1344 1408 := join rows12_1344_1376 rows12_1376_1408

theorem rows12_1280_1408 : Rows p12 1280 1408 := join rows12_1280_1344 rows12_1344_1408

theorem rows12_1408_1440 : Rows p12 1408 1440 :=
  block ready12 1408 32 [(1409,4620127,42369,12,1063,2699), (1418,5343742,1418,12,761,7022)] (by decide +kernel)

theorem rows12_1440_1472 : Rows p12 1440 1472 :=
  block ready12 1440 32 [(1440,4695143,17824,12,577,7603)] (by decide +kernel)

theorem rows12_1408_1472 : Rows p12 1408 1472 := join rows12_1408_1440 rows12_1440_1472

theorem rows12_1472_1504 : Rows p12 1472 1504 :=
  block ready12 1472 32 [(1488,4214447,7632,11,53,156971)] (by decide +kernel)

theorem rows12_1504_1536 : Rows p12 1504 1536 :=
  block ready12 1504 32 [] (by decide +kernel)

theorem rows12_1472_1536 : Rows p12 1472 1536 := join rows12_1472_1504 rows12_1504_1536

theorem rows12_1408_1536 : Rows p12 1408 1536 := join rows12_1408_1472 rows12_1472_1536

theorem rows12_1280_1536 : Rows p12 1280 1536 := join rows12_1280_1408 rows12_1408_1536

theorem rows12_1024_1536 : Rows p12 1024 1536 := join rows12_1024_1280 rows12_1280_1536

theorem rows12_1536_1568 : Rows p12 1536 1568 :=
  block ready12 1536 32 [(1548,4644426,17932,12,881,4918), (1561,7097683,50713,12,919,4993)] (by decide +kernel)

theorem rows12_1568_1600 : Rows p12 1568 1600 :=
  block ready12 1568 32 [(1575,4911629,17959,12,1087,4231), (1579,4303279,58923,12,613,1493), (1598,5178571,38462,12,929,4022)] (by decide +kernel)

theorem rows12_1536_1600 : Rows p12 1536 1600 := join rows12_1536_1568 rows12_1568_1600

theorem rows12_1600_1632 : Rows p12 1600 1632 :=
  block ready12 1600 32 [(1616,4386832,9808,12,787,5458)] (by decide +kernel)

theorem rows12_1632_1664 : Rows p12 1632 1664 :=
  block ready12 1632 32 [] (by decide +kernel)

theorem rows12_1600_1664 : Rows p12 1600 1664 := join rows12_1600_1632 rows12_1632_1664

theorem rows12_1536_1664 : Rows p12 1536 1664 := join rows12_1536_1600 rows12_1600_1664

theorem rows12_1664_1696 : Rows p12 1664 1696 :=
  block ready12 1664 32 [(1675,5109679,1675,12,1049,4871), (1694,5109067,26270,12,1447,3067)] (by decide +kernel)

theorem rows12_1696_1728 : Rows p12 1696 1728 :=
  block ready12 1696 32 [(1727,5872003,9919,12,2333,2477)] (by decide +kernel)

theorem rows12_1664_1728 : Rows p12 1664 1728 := join rows12_1664_1696 rows12_1696_1728

theorem rows12_1728_1760 : Rows p12 1728 1760 :=
  block ready12 1728 32 [] (by decide +kernel)

theorem rows12_1760_1792 : Rows p12 1760 1792 :=
  block ready12 1760 32 [(1760,6099439,14048,12,607,9736), (1763,5452921,1763,12,1811,3011), (1767,5374808,30439,12,613,7297), (1787,4325614,5883,12,617,6961)] (by decide +kernel)

theorem rows12_1728_1792 : Rows p12 1728 1792 := join rows12_1728_1760 rows12_1760_1792

theorem rows12_1664_1792 : Rows p12 1664 1792 := join rows12_1664_1728 rows12_1728_1792

theorem rows12_1536_1792 : Rows p12 1536 1792 := join rows12_1536_1664 rows12_1664_1792

theorem rows12_1792_1824 : Rows p12 1792 1824 :=
  block ready12 1792 32 [(1801,5536918,1801,12,659,8402)] (by decide +kernel)

theorem rows12_1824_1856 : Rows p12 1824 1856 :=
  block ready12 1824 32 [(1848,4541714,1848,12,769,5906)] (by decide +kernel)

theorem rows12_1792_1856 : Rows p12 1792 1856 := join rows12_1792_1824 rows12_1824_1856

theorem rows12_1856_1888 : Rows p12 1856 1888 :=
  block ready12 1856 32 [(1860,5498651,18244,12,1321,3919), (1869,4615322,8013,11,71,128339)] (by decide +kernel)

theorem rows12_1888_1920 : Rows p12 1888 1920 :=
  block ready12 1888 32 [] (by decide +kernel)

theorem rows12_1856_1920 : Rows p12 1856 1920 := join rows12_1856_1888 rows12_1888_1920

theorem rows12_1792_1920 : Rows p12 1792 1920 := join rows12_1792_1856 rows12_1856_1920

theorem rows12_1920_1952 : Rows p12 1920 1952 :=
  block ready12 1920 32 [(1939,7476961,10131,12,577,12791), (1944,4742279,18328,12,1433,3083), (1949,4865836,22429,12,607,7213)] (by decide +kernel)

theorem rows12_1952_1984 : Rows p12 1952 1984 :=
  block ready12 1952 32 [(1973,4282756,22453,12,883,4297)] (by decide +kernel)

theorem rows12_1920_1984 : Rows p12 1920 1984 := join rows12_1920_1952 rows12_1952_1984

theorem rows12_1984_2016 : Rows p12 1984 2016 :=
  block ready12 1984 32 [] (by decide +kernel)

theorem rows12_2016_2048 : Rows p12 2016 2048 :=
  block ready12 2016 32 [] (by decide +kernel)

theorem rows12_1984_2048 : Rows p12 1984 2048 := join rows12_1984_2016 rows12_2016_2048

theorem rows12_1920_2048 : Rows p12 1920 2048 := join rows12_1920_1984 rows12_1984_2048

theorem rows12_1792_2048 : Rows p12 1792 2048 := join rows12_1792_1920 rows12_1920_2048

theorem rows12_1536_2048 : Rows p12 1536 2048 := join rows12_1536_1792 rows12_1792_2048

theorem rows12_1024_2048 : Rows p12 1024 2048 := join rows12_1024_1536 rows12_1536_2048

theorem rows12_0_2048 : Rows p12 0 2048 := join rows12_0_1024 rows12_1024_2048

theorem rows12_2048_2080 : Rows p12 2048 2080 :=
  block ready12 2048 32 [(2063,4417207,14351,12,563,7496)] (by decide +kernel)

theorem rows12_2080_2112 : Rows p12 2080 2112 :=
  block ready12 2080 32 [(2098,4235141,18482,12,859,4547)] (by decide +kernel)

theorem rows12_2048_2112 : Rows p12 2048 2112 := join rows12_2048_2080 rows12_2080_2112

theorem rows12_2112_2144 : Rows p12 2112 2144 :=
  block ready12 2112 32 [(2120,6219838,2120,12,1493,4166)] (by decide +kernel)

theorem rows12_2144_2176 : Rows p12 2144 2176 :=
  block ready12 2144 32 [] (by decide +kernel)

theorem rows12_2112_2176 : Rows p12 2112 2176 := join rows12_2112_2144 rows12_2144_2176

theorem rows12_2048_2176 : Rows p12 2048 2176 := join rows12_2048_2112 rows12_2112_2176

theorem rows12_2176_2208 : Rows p12 2176 2208 :=
  block ready12 2176 32 [(2176,4246468,26752,12,661,5374), (2177,4283113,6273,12,613,6932), (2189,5557612,10381,12,787,6934), (2199,4826711,34967,12,1427,2549)] (by decide +kernel)

theorem rows12_2208_2240 : Rows p12 2208 2240 :=
  block ready12 2208 32 [(2214,5712491,10406,12,601,9337), (2224,4496269,14512,12,787,5458), (2234,5583031,186,11,53,210863)] (by decide +kernel)

theorem rows12_2176_2240 : Rows p12 2176 2240 := join rows12_2176_2208 rows12_2208_2240

theorem rows12_2240_2272 : Rows p12 2240 2272 :=
  block ready12 2240 32 [] (by decide +kernel)

theorem rows12_2272_2304 : Rows p12 2272 2304 :=
  block ready12 2272 32 [(2295,5540099,22775,12,659,7646)] (by decide +kernel)

theorem rows12_2240_2304 : Rows p12 2240 2304 := join rows12_2240_2272 rows12_2272_2304

theorem rows12_2176_2304 : Rows p12 2176 2304 := join rows12_2176_2240 rows12_2240_2304

theorem rows12_2048_2304 : Rows p12 2048 2304 := join rows12_2048_2176 rows12_2176_2304

theorem rows12_2304_2336 : Rows p12 2304 2336 :=
  block ready12 2304 32 [(2311,5003737,26887,12,797,5399)] (by decide +kernel)

theorem rows12_2336_2368 : Rows p12 2336 2368 :=
  block ready12 2336 32 [(2338,8098456,51490,12,569,9692), (2343,5097506,22823,12,1091,4211), (2351,6217132,26927,12,1367,4034), (2360,4370866,14648,12,1861,2239)] (by decide +kernel)

theorem rows12_2304_2368 : Rows p12 2304 2368 := join rows12_2304_2336 rows12_2336_2368

theorem rows12_2368_2400 : Rows p12 2368 2400 :=
  block ready12 2368 32 [(2381,4251202,14669,12,1523,2657), (2396,5916553,2396,12,1499,3947)] (by decide +kernel)

theorem rows12_2400_2432 : Rows p12 2400 2432 :=
  block ready12 2400 32 [] (by decide +kernel)

theorem rows12_2368_2432 : Rows p12 2368 2432 := join rows12_2368_2400 rows12_2400_2432

theorem rows12_2304_2432 : Rows p12 2304 2432 := join rows12_2304_2368 rows12_2368_2432

theorem rows12_2432_2464 : Rows p12 2432 2464 :=
  block ready12 2432 32 [] (by decide +kernel)

theorem rows12_2464_2496 : Rows p12 2464 2496 :=
  block ready12 2464 32 [(2470,4450399,14758,12,571,7432), (2478,4730756,39342,12,1571,2053), (2482,7347283,2482,12,2473,2971)] (by decide +kernel)

theorem rows12_2432_2496 : Rows p12 2432 2496 := join rows12_2432_2464 rows12_2464_2496

theorem rows12_2496_2528 : Rows p12 2496 2528 :=
  block ready12 2496 32 [(2519,5474947,10711,12,571,9403)] (by decide +kernel)

theorem rows12_2528_2560 : Rows p12 2528 2560 :=
  block ready12 2528 32 [(2541,5587143,6637,12,1289,4306), (2545,5475121,18929,12,1879,2731)] (by decide +kernel)

theorem rows12_2496_2560 : Rows p12 2496 2560 := join rows12_2496_2528 rows12_2528_2560

theorem rows12_2432_2560 : Rows p12 2432 2560 := join rows12_2432_2496 rows12_2496_2560

theorem rows12_2304_2560 : Rows p12 2304 2560 := join rows12_2304_2432 rows12_2432_2560

theorem rows12_2048_2560 : Rows p12 2048 2560 := join rows12_2048_2304 rows12_2304_2560

theorem rows12_2560_2592 : Rows p12 2560 2592 :=
  block ready12 2560 32 [] (by decide +kernel)

theorem rows12_2592_2624 : Rows p12 2592 2624 :=
  block ready12 2592 32 [(2617,4463113,10809,12,1867,2333)] (by decide +kernel)

theorem rows12_2560_2624 : Rows p12 2560 2624 := join rows12_2560_2592 rows12_2592_2624

theorem rows12_2624_2656 : Rows p12 2624 2656 :=
  block ready12 2624 32 [(2631,4414562,6727,12,1129,3877), (2640,5557319,2640,12,617,9007)] (by decide +kernel)

theorem rows12_2656_2688 : Rows p12 2656 2688 :=
  block ready12 2656 32 [(2661,4449722,14949,12,907,4673), (2672,8319203,2672,12,1567,5309)] (by decide +kernel)

theorem rows12_2624_2688 : Rows p12 2624 2688 := join rows12_2624_2656 rows12_2656_2688

theorem rows12_2560_2688 : Rows p12 2560 2688 := join rows12_2560_2624 rows12_2624_2688

theorem rows12_2688_2720 : Rows p12 2688 2720 :=
  block ready12 2688 32 [(2690,4616158,39554,12,1181,2621), (2704,4943527,2704,12,1999,2473), (2713,4439497,2713,12,967,4591)] (by decide +kernel)

theorem rows12_2720_2752 : Rows p12 2720 2752 :=
  block ready12 2720 32 [(2722,4740754,674,11,79,120191), (2731,5495767,10923,12,1181,4561)] (by decide +kernel)

theorem rows12_2688_2752 : Rows p12 2688 2752 := join rows12_2688_2720 rows12_2720_2752

theorem rows12_2752_2784 : Rows p12 2752 2784 :=
  block ready12 2752 32 [(2756,5137738,23236,12,863,5351)] (by decide +kernel)

theorem rows12_2784_2816 : Rows p12 2784 2816 :=
  block ready12 2784 32 [(2808,4630046,19192,12,599,7142)] (by decide +kernel)

theorem rows12_2752_2816 : Rows p12 2752 2816 := join rows12_2752_2784 rows12_2784_2816

theorem rows12_2688_2816 : Rows p12 2688 2816 := join rows12_2688_2752 rows12_2752_2816

theorem rows12_2560_2816 : Rows p12 2560 2816 := join rows12_2560_2688 rows12_2688_2816

theorem rows12_2816_2848 : Rows p12 2816 2848 :=
  block ready12 2816 32 [] (by decide +kernel)

theorem rows12_2848_2880 : Rows p12 2848 2880 :=
  block ready12 2848 32 [(2865,5886239,11057,12,907,6367)] (by decide +kernel)

theorem rows12_2816_2880 : Rows p12 2816 2880 := join rows12_2816_2848 rows12_2848_2880

theorem rows12_2880_2912 : Rows p12 2880 2912 :=
  block ready12 2880 32 [(2890,4573573,27466,12,1277,3011), (2896,5045933,19280,12,757,6197), (2901,6210683,2901,12,653,9511)] (by decide +kernel)

theorem rows12_2912_2944 : Rows p12 2912 2944 :=
  block ready12 2912 32 [] (by decide +kernel)

theorem rows12_2880_2944 : Rows p12 2880 2944 := join rows12_2880_2912 rows12_2912_2944

theorem rows12_2816_2944 : Rows p12 2816 2944 := join rows12_2816_2880 rows12_2880_2944

theorem rows12_2944_2976 : Rows p12 2944 2976 :=
  block ready12 2944 32 [] (by decide +kernel)

theorem rows12_2976_3008 : Rows p12 2976 3008 :=
  block ready12 2976 32 [(2988,6352196,7084,12,1747,3613)] (by decide +kernel)

theorem rows12_2944_3008 : Rows p12 2944 3008 := join rows12_2944_2976 rows12_2976_3008

theorem rows12_3008_3040 : Rows p12 3008 3040 :=
  block ready12 3008 32 [(3023,4378306,23503,12,613,6277)] (by decide +kernel)

theorem rows12_3040_3072 : Rows p12 3040 3072 :=
  block ready12 3040 32 [(3070,4364509,11262,12,1103,3853)] (by decide +kernel)

theorem rows12_3008_3072 : Rows p12 3008 3072 := join rows12_3008_3040 rows12_3040_3072

theorem rows12_2944_3072 : Rows p12 2944 3072 := join rows12_2944_3008 rows12_3008_3072

theorem rows12_2816_3072 : Rows p12 2816 3072 := join rows12_2816_2944 rows12_2944_3072

theorem rows12_2560_3072 : Rows p12 2560 3072 := join rows12_2560_2816 rows12_2816_3072

theorem rows12_2048_3072 : Rows p12 2048 3072 := join rows12_2048_2560 rows12_2560_3072

theorem rows12_3072_3104 : Rows p12 3072 3104 :=
  block ready12 3072 32 [(3086,5008567,11278,12,853,5737), (3096,5367707,39960,12,953,4006)] (by decide +kernel)

theorem rows12_3104_3136 : Rows p12 3104 3136 :=
  block ready12 3104 32 [(3109,4311322,27685,12,673,5308), (3111,5981057,3111,12,757,7901)] (by decide +kernel)

theorem rows12_3072_3136 : Rows p12 3072 3136 := join rows12_3072_3104 rows12_3104_3136

theorem rows12_3136_3168 : Rows p12 3136 3168 :=
  block ready12 3136 32 [(3144,5075372,19528,12,641,7352), (3163,4306447,35931,12,859,3557)] (by decide +kernel)

theorem rows12_3168_3200 : Rows p12 3168 3200 :=
  block ready12 3168 32 [(3194,4508951,3194,12,1163,3877)] (by decide +kernel)

theorem rows12_3136_3200 : Rows p12 3136 3200 := join rows12_3136_3168 rows12_3168_3200

theorem rows12_3072_3200 : Rows p12 3072 3200 := join rows12_3072_3136 rows12_3136_3200

theorem rows12_3200_3232 : Rows p12 3200 3232 :=
  block ready12 3200 32 [(3213,4581887,3213,12,883,5189), (3214,7593727,27790,12,709,9661)] (by decide +kernel)

theorem rows12_3232_3264 : Rows p12 3232 3264 :=
  block ready12 3232 32 [(3237,7518776,23717,12,2539,2749)] (by decide +kernel)

theorem rows12_3200_3264 : Rows p12 3200 3264 := join rows12_3200_3232 rows12_3232_3264

theorem rows12_3264_3296 : Rows p12 3264 3296 :=
  block ready12 3264 32 [] (by decide +kernel)

theorem rows12_3296_3328 : Rows p12 3296 3328 :=
  block ready12 3296 32 [(3325,4513378,9469,11,313,28349)] (by decide +kernel)

theorem rows12_3264_3328 : Rows p12 3264 3328 := join rows12_3264_3296 rows12_3296_3328

theorem rows12_3200_3328 : Rows p12 3200 3328 := join rows12_3200_3264 rows12_3264_3328

theorem rows12_3072_3328 : Rows p12 3072 3328 := join rows12_3072_3200 rows12_3200_3328

theorem rows12_3328_3360 : Rows p12 3328 3360 :=
  block ready12 3328 32 [(3353,4385434,9497,11,61,141257)] (by decide +kernel)

theorem rows12_3360_3392 : Rows p12 3360 3392 :=
  block ready12 3360 32 [(3363,5747096,32035,12,829,5737), (3364,5429257,3364,12,1669,3253), (3379,4535749,3379,12,587,7727), (3388,5188717,15676,12,1063,4666)] (by decide +kernel)

theorem rows12_3328_3392 : Rows p12 3328 3392 := join rows12_3328_3360 rows12_3360_3392

theorem rows12_3392_3424 : Rows p12 3392 3424 :=
  block ready12 3392 32 [(3398,6404191,11590,12,1549,4057)] (by decide +kernel)

theorem rows12_3424_3456 : Rows p12 3424 3456 :=
  block ready12 3424 32 [(3433,4624051,7529,12,1021,4486), (3438,5344364,11630,12,673,7762), (3440,4197133,28016,12,1039,3313), (3451,5317282,7547,12,2243,2351), (3452,4183393,52604,12,587,2543)] (by decide +kernel)

theorem rows12_3392_3456 : Rows p12 3392 3456 := join rows12_3392_3424 rows12_3424_3456

theorem rows12_3328_3456 : Rows p12 3328 3456 := join rows12_3328_3392 rows12_3392_3456

theorem rows12_3456_3488 : Rows p12 3456 3488 :=
  block ready12 3456 32 [] (by decide +kernel)

theorem rows12_3488_3520 : Rows p12 3488 3520 :=
  block ready12 3488 32 [(3508,5781772,11700,12,983,5758)] (by decide +kernel)

theorem rows12_3456_3520 : Rows p12 3456 3520 := join rows12_3456_3488 rows12_3488_3520

theorem rows12_3520_3552 : Rows p12 3520 3552 :=
  block ready12 3520 32 [] (by decide +kernel)

theorem rows12_3552_3584 : Rows p12 3552 3584 :=
  block ready12 3552 32 [] (by decide +kernel)

theorem rows12_3520_3584 : Rows p12 3520 3584 := join rows12_3520_3552 rows12_3552_3584

theorem rows12_3456_3584 : Rows p12 3456 3584 := join rows12_3456_3520 rows12_3520_3584

theorem rows12_3328_3584 : Rows p12 3328 3584 := join rows12_3328_3456 rows12_3456_3584

theorem rows12_3072_3584 : Rows p12 3072 3584 := join rows12_3072_3328 rows12_3328_3584

theorem rows12_3584_3616 : Rows p12 3584 3616 :=
  block ready12 3584 32 [(3595,6016228,15883,12,1471,3931)] (by decide +kernel)

theorem rows12_3616_3648 : Rows p12 3616 3648 :=
  block ready12 3616 32 [(3627,4475054,52779,12,787,2246), (3643,5050702,36411,12,719,5242)] (by decide +kernel)

theorem rows12_3584_3648 : Rows p12 3584 3648 := join rows12_3584_3616 rows12_3616_3648

theorem rows12_3648_3680 : Rows p12 3648 3680 :=
  block ready12 3648 32 [(3663,4297316,48719,12,983,2027), (3669,4245902,3669,12,1367,3106)] (by decide +kernel)

theorem rows12_3680_3712 : Rows p12 3680 3712 :=
  block ready12 3680 32 [(3682,6301894,24162,12,1321,4349), (3701,5116297,15989,12,941,5186)] (by decide +kernel)

theorem rows12_3648_3712 : Rows p12 3648 3712 := join rows12_3648_3680 rows12_3680_3712

theorem rows12_3584_3712 : Rows p12 3584 3712 := join rows12_3584_3648 rows12_3648_3712

theorem rows12_3712_3744 : Rows p12 3712 3744 :=
  block ready12 3712 32 [(3721,6233228,11913,12,653,9354)] (by decide +kernel)

theorem rows12_3744_3776 : Rows p12 3744 3776 :=
  block ready12 3744 32 [(3747,4481189,20131,12,1667,2459)] (by decide +kernel)

theorem rows12_3712_3776 : Rows p12 3712 3776 := join rows12_3712_3744 rows12_3744_3776

theorem rows12_3776_3808 : Rows p12 3776 3808 :=
  block ready12 3776 32 [(3784,4434226,7880,12,1499,2927), (3797,5560999,3797,12,673,8263)] (by decide +kernel)

theorem rows12_3808_3840 : Rows p12 3808 3840 :=
  block ready12 3808 32 [(3808,4675591,5856,11,127,73327), (3829,5164366,3829,12,1549,3334)] (by decide +kernel)

theorem rows12_3776_3840 : Rows p12 3776 3840 := join rows12_3776_3808 rows12_3808_3840

theorem rows12_3712_3840 : Rows p12 3712 3840 := join rows12_3712_3776 rows12_3776_3840

theorem rows12_3584_3840 : Rows p12 3584 3840 := join rows12_3584_3712 rows12_3712_3840

theorem rows12_3840_3872 : Rows p12 3840 3872 :=
  block ready12 3840 32 [(3864,4252106,3864,12,937,4538)] (by decide +kernel)

theorem rows12_3872_3904 : Rows p12 3872 3904 :=
  block ready12 3872 32 [(3882,6333753,28458,12,1039,5349)] (by decide +kernel)

theorem rows12_3840_3904 : Rows p12 3840 3904 := join rows12_3840_3872 rows12_3872_3904

theorem rows12_3904_3936 : Rows p12 3904 3936 :=
  block ready12 3904 32 [(3904,4425229,10048,11,53,163831), (3927,4568034,3927,12,587,7782)] (by decide +kernel)

theorem rows12_3936_3968 : Rows p12 3936 3968 :=
  block ready12 3936 32 [] (by decide +kernel)

theorem rows12_3904_3968 : Rows p12 3904 3968 := join rows12_3904_3936 rows12_3936_3968

theorem rows12_3840_3968 : Rows p12 3840 3968 := join rows12_3840_3904 rows12_3904_3968

theorem rows12_3968_4000 : Rows p12 3968 4000 :=
  block ready12 3968 32 [(3970,5431819,57218,12,823,2734), (3972,4450991,12164,12,719,6011)] (by decide +kernel)

theorem rows12_4000_4032 : Rows p12 4000 4032 :=
  block ready12 4000 32 [(4004,6332071,4004,12,2221,2851), (4016,7661938,8112,12,1303,5843), (4023,5006114,4023,12,1423,3518), (4026,4679903,16314,12,647,6856)] (by decide +kernel)

theorem rows12_3968_4032 : Rows p12 3968 4032 := join rows12_3968_4000 rows12_4000_4032

theorem rows12_4032_4064 : Rows p12 4032 4064 :=
  block ready12 4032 32 [] (by decide +kernel)

theorem rows12_4064_4096 : Rows p12 4064 4096 :=
  block ready12 4064 32 [(4086,4615658,4086,12,1109,4162)] (by decide +kernel)

theorem rows12_4032_4096 : Rows p12 4032 4096 := join rows12_4032_4064 rows12_4064_4096

theorem rows12_3968_4096 : Rows p12 3968 4096 := join rows12_3968_4032 rows12_4032_4096

theorem rows12_3840_4096 : Rows p12 3840 4096 := join rows12_3840_3968 rows12_3968_4096

theorem rows12_3584_4096 : Rows p12 3584 4096 := join rows12_3584_3840 rows12_3840_4096

theorem rows12_3072_4096 : Rows p12 3072 4096 := join rows12_3072_3584 rows12_3584_4096

theorem rows12_2048_4096 : Rows p12 2048 4096 := join rows12_2048_3072 rows12_3072_4096

theorem rows12_0_4096 : Rows p12 0 4096 := join rows12_0_2048 rows12_2048_4096

theorem stage12 {n : ℕ} (lo : 17179869184 < n) (hi : n ≤ 34359738368) : Good n :=
  finish ready12 rows12_0_4096 lo hi

end Decagonal

theorem OMA.solution : OMA.R_oeis_a373613_R1_H2_R1_H3_R1.H1 := by
  intro n lo hi
  change Decagonal.Good n
  by_cases h8 : n ≤ 268435456
  · exact Decagonal.stage8 lo h8
  by_cases h9 : n ≤ 1073741824
  · exact Decagonal.stage9 (by omega) h9
  by_cases h10 : n ≤ 4294967296
  · exact Decagonal.stage10 (by omega) h10
  by_cases h11 : n ≤ 17179869184
  · exact Decagonal.stage11 (by omega) h11
  exact Decagonal.stage12 (by omega) hi
