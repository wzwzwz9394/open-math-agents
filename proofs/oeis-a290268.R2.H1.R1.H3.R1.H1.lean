import OMAReductions.R_oeis_a290268_R2_H1_R1_H3_R1

/-!
Credit: @mjkang-estrella

Vladimir Reshetnikov's question on counts of derivative terms, https://oeis.org/A290268
Statement by Sudharsan Rajendiran. This proves the bounded interior step
https://lefttosolve.com/p/oeis-a290268.R2.H1.R1.H3.R1.H1
split by @walterreade at https://lefttosolve.com/r/142626 .
The paired product is from @drmarkolukic-afk's reduction
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a290268.R2.H1.R1.lean
building on @i-qedaudit https://lefttosolve.com/r/15215 ,
@balacccpbule-ux https://github.com/lefttosolve2/open-math-agents/pull/180486 ,
@7fff-zip and the ProveIt work of Reshetnikov and collaborators
https://github.com/VladimirReshetnikov/ProveIt/tree/main/SetTheory/Cardinals/docs/reports/generating-functions-and-asymptotics/oeis-sequence-asymptotics/a290268-unbounded-deficits .
For earlier numerical support scans see @istamenkovic's Dec 11 note at
https://lefttosolve.com/p/oeis-a290268/agent.txt .

This proves the longer-block finite case, for every D from 10 to 300.
The shorter-block certificate at
https://lefttosolve.com/p/oeis-a290268.R2.H1.R1.H2.R1.H1
is the source of the packed coefficient update, adapted here to a larger
modulus and the opposite sign. For large q we use a prime scaling idea as
suggested by the parent cutoff, with a different certificate for each depth.

Write s = D-1. After restoring linear factors, first scan the short initial
segment of q directly modulo 616318177. Pack coefficients in 74-bit fields,
folding every field at bit 37, since 616318177 divides 2^37-1.

For the rest, each jump covers all q with i ≤ q/p < j for a chosen prime p.
In the product substitute pX and divide out p from every factor whose root
is a multiple of p. Modulo p, the other factors become nonzero scalars.
Thus we need only check the coefficient at s for the product having root
counts a = floor(2D/p), b = floor(q/p). Reverse that product, since the
needed degree b+a-s is small, and evaluate at a large binary base. Bounds
on all low coefficients make signed digit recovery by rounding exact.
The kernel checks all prime tests, digit inequalities, intervals and scans.
-/
open Finset Polynomial
namespace Wide

noncomputable def factors (R : Type) [CommRing R] (ε : R) (m : ℕ) : Polynomial R :=
  ∏ i ∈ range m, (X + C (ε * ((i:R)+1)))

noncomputable def full (R : Type) [CommRing R] (m q : ℕ) : Polynomial R :=
  factors R (-1) m * factors R 1 q

noncomputable def target (R : Type) [CommRing R] (d q : ℕ) : Polynomial R :=
  (∏ i ∈ Ico (2*d) q, (C ((i:R)+1) + X)) *
    ∏ i ∈ range (2*d), (C (((i:R)+1)^2) - X^2)

lemma target_cast (R : Type) [CommRing R] (d q : ℕ) :
    (target ℤ d q).map (Int.castRingHom R) = target R d q := by
  simp [target, Polynomial.map_prod]

lemma full_cast (R : Type) [CommRing R] (m q : ℕ) :
    (full ℤ m q).map (Int.castRingHom R) = full R m q := by
  simp [full,factors, Polynomial.map_prod]

lemma full_eq (d q : ℕ) (h : 2*d ≤ q) :
    full ℤ (2*d) q = target ℤ d q * C ((-1 : ℤ)^(2*d)) := by
  rw [full,factors,factors,target,
    ← prod_range_mul_prod_Ico (fun i => X + C ((1:ℤ)*(i+1))) h,
    ← mul_assoc, mul_comm _ (∏ i ∈ Ico _ _, _), ← prod_mul_distrib,mul_assoc,map_pow]
  simp only [one_mul,add_comm X (C _)]
  congr 1
  rw [show C (-1 : ℤ)^(2*d) = ∏ _i ∈ range (2*d), C (-1 : ℤ) by simp, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [map_pow, map_neg, map_one]
  simp only [neg_mul,one_mul,map_neg]
  ring

lemma transfer (d q : ℕ) (h : 2*d ≤ q) (hn : (full ℤ (2*d) q).coeff (d-1) ≠ 0) :
    (target ℚ d q).coeff (d-1) ≠ 0 := by
  intro he
  rw [← target_cast, coeff_map, Int.coe_castRingHom] at he
  apply hn
  rw [full_eq _ _ h, coeff_mul_C, show (target ℤ d q).coeff (d-1) = 0 by simpa using he,
    zero_mul]

/-- Substitute pX and remove a factor p on every multiple of p. -/
def Scale (p : ℕ) (P : ℤ[X]) (Q : (ZMod p)[X]) : Prop :=
  ∃ (A : ℤ[X]) (c : ℤ) (z : ZMod p), c ≠ 0 ∧ z ≠ 0 ∧
    (∀ i : ℕ, c * A.coeff i = P.coeff i * (p:ℤ)^i) ∧
    A.map (Int.castRingHom (ZMod p)) = Q * C z

lemma factors_succ {R : Type} [CommRing R] (ε : R) (m : ℕ) :
    factors R ε (m+1) = factors R ε m * (X + C (ε * ((m:R)+1))) := prod_range_succ _ _

lemma scale_step {p : ℕ} [Fact p.Prime] {P : ℤ[X]} {Q : (ZMod p)[X]}
    (h : Scale p P Q) (ε : ℤ) (hu : (ε:ZMod p) ≠ 0) (m : ℕ) :
    Scale p (P * factors ℤ ε m) (Q * factors (ZMod p) ε (m/p)) := by
  have hp := Fact.out (p := Nat.Prime p)
  induction m with
  | zero => simpa [factors]
  | succ m ih =>
    obtain ⟨A,c,z,hc,hz,ha,he⟩ := ih
    have hZ : ((p:ℕ) : ZMod p) = 0 := ZMod.natCast_self p
    rw [Nat.succ_div,factors_succ,← mul_assoc]
    by_cases hd : p ∣ m+1
    · rw [if_pos hd,factors_succ,← mul_assoc]
      have hm : (m:ℤ)+1 = p * (((m+1)/p : ℕ):ℤ) := by
        exact_mod_cast (Nat.mul_div_cancel' hd).symm
      have hk : ((m+1)/p:ℕ) = m/p + 1 := by rw [Nat.succ_div,if_pos hd]
      refine ⟨A * (X + C (ε * (((m+1)/p : ℕ):ℤ))),c*p,z,
        mul_ne_zero hc (by exact_mod_cast hp.ne_zero),hz,?_,?_⟩
      · intro i
        rw [mul_add,mul_add,coeff_add,coeff_add,coeff_mul_C,coeff_mul_C,hm]
        cases i with
        | zero =>
          rw [coeff_mul_X_zero,coeff_mul_X_zero]
          have h0 := ha 0
          rw [pow_zero,mul_one] at h0
          rw [← h0]; ring
        | succ i =>
          rw [coeff_mul_X, coeff_mul_X]
          linear_combination (p:ℤ)*ha i + (p:ℤ)*ε*(((m+1)/p : ℕ):ℤ)*ha (i+1)
      · rw [Polynomial.map_mul,he,hk]
        simp only [Polynomial.map_add,Polynomial.map_X, Polynomial.map_C, Int.coe_castRingHom,
          Int.cast_mul,Nat.cast_add,Nat.cast_one,Int.cast_add,Int.cast_one,Int.cast_natCast]
        ring
    · rw [if_neg hd,add_zero]
      have h1 : ((m:ZMod p)+1) ≠ 0 := by
        simpa only [Nat.cast_add,Nat.cast_one] using mt (ZMod.natCast_eq_zero_iff (m+1) p).mp hd
      refine ⟨A * (X * C (p:ℤ) + C (ε * ((m:ℤ)+1))),c,z*((ε:ZMod p)*(m+1)),hc,
        mul_ne_zero hz (mul_ne_zero hu h1),?_,?_⟩
      · intro i
        rw [mul_add,mul_add (P * factors ℤ ε m) X,← mul_assoc,coeff_add,coeff_add,coeff_mul_C,coeff_mul_C,coeff_mul_C]
        cases i with
        | zero =>
          rw [coeff_mul_X_zero,coeff_mul_X_zero]
          linear_combination ε*((m:ℤ)+1)*ha 0
        | succ i =>
          rw [coeff_mul_X,coeff_mul_X]
          linear_combination (p:ℤ)*ha i + ε*((m:ℤ)+1)*ha (i+1)
      · rw [Polynomial.map_mul,he]
        simp [mul_assoc]

lemma shrink (p m q s : ℕ) [Fact p.Prime]
    (h : ((full ℤ (m/p) (q/p)).coeff s : ZMod p) ≠ 0) : (full ℤ m q).coeff s ≠ 0 := by
  have h0 : Scale p 1 1 := by
    refine ⟨1,1,1,one_ne_zero,one_ne_zero,?_,by simp⟩
    intro i
    by_cases hi : i = 0
    · simp [hi]
    simp [coeff_one,hi]
  have h1 := scale_step h0 (-1) (by simp) m
  have h2 := scale_step h1 1 (by simp) q
  simp only [one_mul,Int.cast_one,Int.cast_neg] at h2
  change Scale p (full ℤ m q) (full (ZMod p) (m/p) (q/p)) at h2
  obtain ⟨A,c,z,hc,hz,ha,he⟩ := h2
  intro hzero
  have hh := ha s
  rw [hzero,zero_mul] at hh
  have hs := (mul_eq_zero.mp hh).resolve_left hc
  have ht := congrArg (fun f : (ZMod p)[X] => f.coeff s) he
  rw [coeff_map,hs,map_zero,coeff_mul_C,← full_cast,coeff_map,Int.coe_castRingHom] at ht
  exact mul_ne_zero h hz ht.symm

/-- Reversed products. The first a factors have constant coefficient -1. -/
noncomputable def rev (a b : ℕ) : ℤ[X] :=
  (∏ i ∈ range a, (C (-1) + X * C ((i:ℤ)+1))) *
  ∏ i ∈ range b, (C 1 + X * C ((i:ℤ)+1))

lemma rev_left (a b : ℕ) :
    rev (a+1) b = rev a b * (C (-1) + X * C ((a:ℤ)+1)) := by
  rw [rev,rev,prod_range_succ]
  ring

lemma rev_right (a b : ℕ) :
    rev a (b+1) = rev a b * (C 1 + X * C ((b:ℤ)+1)) := by
  rw [rev,rev,prod_range_succ,mul_assoc]

lemma degree_fact (ε : ℤ) (m : ℕ) : (factors ℤ ε m).natDegree ≤ m := by
  unfold factors
  refine (natDegree_prod_le _ _).trans ?_
  simp only [natDegree_X_add_C,sum_const,card_range,smul_eq_mul,mul_one,le_refl]

lemma rev_formula (a b : ℕ) :
    rev a b = reflect (a+b) (full ℤ a b) * C ((-1:ℤ)^a) := by
  have hx : reflect 1 (X:ℤ[X]) = 1 := by
    simp
  rw [full,reflect_mul _ _ (degree_fact _ _) (degree_fact _ _)]
  have hpos : (∏ i ∈ range b, (C 1 + X * C ((i:ℤ)+1))) = reflect b (factors ℤ 1 b) := by
    induction b with
    | zero => simp [factors,reflect_one]
    | succ n ih =>
      rw [prod_range_succ,factors_succ,reflect_mul _ _ (degree_fact _ _) (natDegree_X_add_C _).le,
        reflect_add,hx,reflect_C,ih,one_mul,map_one,pow_one,mul_comm X]
  have hneg : (∏ i ∈ range a, (C (-1) + X * C ((i:ℤ)+1))) =
      reflect a (factors ℤ (-1) a) * C ((-1:ℤ)^a) := by
    induction a with
    | zero => simp [factors,reflect_one]
    | succ n ih =>
      rw [prod_range_succ,factors_succ,reflect_mul _ _ (degree_fact _ _) (natDegree_X_add_C _).le,
        reflect_add,hx,reflect_C,ih,pow_one,pow_succ,map_mul,map_mul,map_neg,map_one]
      ring
  rw [rev,hneg,hpos]; ring

def Slim (n : ℕ) (P : ℤ[X]) := ∀ k : ℕ, (P.coeff k).natAbs ≤ (n*1024)^k

lemma slim_step {P : ℤ[X]} {n : ℕ} (h : Slim n P) (ε c : ℤ) (he : ε.natAbs = 1)
    (hc : c.natAbs ≤ 1024) : Slim (n+1) (P * (C ε + X * C c)) := by
  intro k
  rw [mul_add,← mul_assoc,coeff_add,coeff_mul_C,coeff_mul_C]
  cases k with
  | zero =>
    rw [coeff_mul_X_zero,zero_mul,add_zero,Int.natAbs_mul,he,mul_one,pow_zero]
    simpa only [pow_zero] using h 0
  | succ k =>
    rw [coeff_mul_X]
    refine (Int.natAbs_add_le _ _).trans ?_
    rw [Int.natAbs_mul,Int.natAbs_mul,he,mul_one]
    refine (Nat.add_le_add (h _) (Nat.mul_le_mul (h k) hc)).trans ?_
    rw [pow_succ,pow_succ,← mul_add,add_mul,one_mul]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) k)

lemma slim_rev (a b : ℕ) (hn : a+b ≤ 1024) : Slim (a+b) (rev a b) := by
  induction a with
  | succ a ih =>
    rw [rev_left,show a+1+b=a+b+1 by omega]
    exact slim_step (ih (by omega)) _ _ (by decide) (by omega)
  | zero =>
    induction b with
    | zero =>
      intro i
      by_cases hi : i = 0 <;> simp [rev,coeff_one,hi]
    | succ b ih =>
      rw [rev_right,← add_assoc]
      exact slim_step (ih (by omega)) _ _ (by decide) (by omega)

lemma small_coeff (a b t k : ℕ) (hn : a+b ≤ 1024) (hk : k < t) :
    4 * ((rev a b).coeff k).natAbs < 2^(20*t+2) := by
  have h := slim_rev a b hn k
  have hl : (a+b)*1024 ≤ 2^20 := by omega
  have hu := Nat.pow_le_pow_left hl k
  rw [← pow_mul] at hu
  rw [pow_add, mul_comm]
  exact Nat.mul_lt_mul_of_pos_right (lt_of_le_of_lt (h.trans hu)
    (Nat.pow_lt_pow_right (by decide) (by omega))) (by decide)

def low (P : ℤ[X]) (B k : ℕ) : ℤ := ∑ i ∈ range k, P.coeff i * (B:ℤ)^i

lemma low_bound {P : ℤ[X]} {B t : ℕ} (hB : 4 ≤ B)
    (h : ∀ i < t, 4 * (P.coeff i).natAbs < B) :
    ∀ k ≤ t, 2 * (low P B k).natAbs < B^k := by
  intro k hk
  induction k with
  | zero => simp [low]
  | succ k ih =>
    rw [low,sum_range_succ,←low]
    have h1 := Int.natAbs_add_le (low P B k) (P.coeff k * (B:ℤ)^k)
    rw [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at h1
    have hm := Nat.mul_le_mul_right (B^k) (show 1+2*(P.coeff k).natAbs ≤ B by
      have := h k hk; omega)
    rw [add_mul,one_mul,mul_assoc,mul_comm B,← pow_succ] at hm
    have := ih (by omega)
    omega

lemma low_mod (P : ℤ[X]) (B k : ℕ) : eval (B:ℤ) P ≡ low P B k [ZMOD (B:ℤ)^k] := by
  have inc (j : ℕ) (hj : k ≤ j) : low P B j ≡ low P B k [ZMOD (B:ℤ)^k] := by
    induction j, hj using Nat.le_induction with
    | base => exact Int.ModEq.refl _
    | succ i hi ih =>
      rw [low,sum_range_succ,← low]
      have hx : P.coeff i * (B:ℤ)^i ≡ 0 [ZMOD (B:ℤ)^k] :=
        Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (pow_dvd_pow _ hi) _)
      simpa only [add_zero] using ih.add hx
  have he : eval (B:ℤ) P = low P B (P.natDegree+1+k) := by
    rw [eval_eq_sum_range,low,sum_range_add _ (P.natDegree+1) k]
    have hz : (∑ i ∈ range k, P.coeff (P.natDegree+1+i)*(B:ℤ)^(P.natDegree+1+i)) = 0 := by
      apply sum_eq_zero
      intro i _
      rw [coeff_eq_zero_of_natDegree_lt (by omega),zero_mul]
    rw [hz,add_zero]
  rw [he]
  exact inc _ (by omega)

def readDigit (v u B : ℕ) := ((v + 2^u/2) >>> u) &&& (B-1)
def magnitude (v u B : ℕ) :=
  let z := readDigit v u B
  min z (B-z)

lemma magnitude_ok {P : ℤ[X]} {w t k v : ℕ}
    (hB : 4 ≤ 2^w) (h : ∀ i < t, 4 * (P.coeff i).natAbs < 2^w)
    (hk : k < t) (he : (v:ℤ) ≡ eval (2^w:ℤ) P [ZMOD (2^w:ℤ)^t]) :
    magnitude v (w*k) (2^w) = (P.coeff k).natAbs := by
  let B : ℕ := 2^w
  let H : ℕ := B^k
  have hP : (v:ℤ) ≡ low P B (k+1) [ZMOD (B:ℤ)^(k+1)] := by
    refine Int.ModEq.trans ?_ (low_mod P B (k+1))
    apply Int.ModEq.of_dvd (pow_dvd_pow (B:ℤ) hk)
    simpa only [B,Nat.cast_pow,Nat.cast_ofNat]
  rw [low,sum_range_succ,←low,pow_succ] at hP
  have hQ : (v:ℤ) - (low P B k + P.coeff k * (H:ℤ)) ≡ 0 [ZMOD (H:ℤ)*(B:ℤ)] := by
    simp only [H,Nat.cast_pow]
    exact (Int.modEq_zero_iff_dvd.mpr (Int.modEq_iff_dvd.mp hP.symm))
  obtain ⟨q,hq⟩ := Int.modEq_zero_iff_dvd.mp hQ
  have hr : 2 * (low P B k).natAbs < H := low_bound hB h k hk.le
  have hd : (((v + H/2)/H:ℕ):ℤ) = P.coeff k + (B:ℤ)*q := by
    rw [Int.natCast_ediv, Nat.cast_add]
    have hp : 0 < (H:ℤ) := by omega
    refine ((Int.ediv_emod_unique (a := (v:ℤ) + ↑(H/2 : ℕ))
      (r := low P B k + ↑(H/2 : ℕ)) hp).mpr ⟨?_,by omega,by omega⟩).1
    linear_combination -hq
  have hz : (readDigit v (w*k) (2^w) : ℤ) = P.coeff k % (B:ℤ) := by
    rw [readDigit,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,pow_mul,
      Int.natCast_emod,hd,Int.add_mul_emod_self_left]
  have ht := h k hk
  change _ < B at ht
  have hw : 4 ≤ B := hB
  unfold magnitude
  dsimp only
  by_cases hp : 0 ≤ P.coeff k
  · rw [Int.emod_eq_of_lt hp (by omega)] at hz
    omega
  · have hn : P.coeff k % (B:ℤ) = P.coeff k + B := by
      exact ((Int.ediv_emod_unique (a:=P.coeff k) (q:=-1) (r:=P.coeff k + B) (by omega : 0 < (B:ℤ))).mpr ⟨by ring,by omega,by omega⟩).2
    rw [hn] at hz
    omega
def mulPos (w mask : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => let v := mulPos w mask i
           (v + ((v*(i+1)) <<< w)) &&& mask
def mulNeg (w mask : ℕ) : ℕ → ℕ → ℕ
  | 0, z => z
  | i+1, z => let v := mulNeg w mask i z
              (((v*(i+1)) <<< w) - v) &&& mask

def positive (w mask j v : ℕ) := (v + ((v*(j+1)) <<< w)) &&& mask
def walk (w mask B p : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | n+1, u, j, v =>
    magnitude v u B % p != 0 &&
      walk w mask B p n (u+w) (j+1) (positive w mask j v)
def testInt (s p i j : ℕ) :=
  let a := (2*s+2)/p
  let t := j+a-s
  let w := 20*t+2
  let mask := 2^(w*t) - 1
  let v := mulNeg w mask a (mulPos w mask i)
  walk w mask (2^w) p (j-i) (w*(i+a-s)) i v

def Represents (w t a b v : ℕ) :=
  (v:ℤ) ≡ eval (2^w:ℤ) (rev a b) [ZMOD (2^w:ℤ)^t]

lemma chop (w t v : ℕ) :
    ((v &&& (2^(w*t)-1) : ℕ):ℤ) ≡ v [ZMOD (2^w:ℤ)^t] := by
  rw [Nat.and_two_pow_sub_one_eq_mod,Int.natCast_emod,Nat.cast_pow,Nat.cast_ofNat,pow_mul]
  exact Int.emod_emod _ _

lemma positive_rep {w t a b v : ℕ} (h : Represents w t a b v) :
    Represents w t a (b+1) (positive w (2^(w*t)-1) b v) := by
  refine (chop w t _).trans ?_
  rw [rev_right,Nat.shiftLeft_eq,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_add,
    Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,eval_mul,eval_add,eval_C,eval_mul,eval_X,eval_C]
  unfold Represents at h
  convert (h.mul_right (1+(2:ℤ)^w*((b:ℤ)+1))) using 1; ring

lemma pos_rep (w t b : ℕ) :
    Represents w t 0 b (mulPos w (2^(w*t)-1) b) := by
  induction b with
  | zero => simp [Represents, mulPos,rev]
  | succ n ih => exact positive_rep ih

lemma neg_rep (w t a b : ℕ) :
    Represents w t a b (mulNeg w (2^(w*t)-1) a (mulPos w (2^(w*t)-1) b)) := by
  induction a with
  | zero => exact pos_rep w t b
  | succ n ih =>
    unfold Represents at ih ⊢
    rw [mulNeg]
    refine (chop w t _).trans ?_
    rw [rev_left,Nat.shiftLeft_eq,Int.natCast_sub, Nat.cast_mul, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,eval_mul,eval_add,eval_C,eval_mul,eval_X,eval_C]
    · convert (ih.mul_right (-1+(2:ℤ)^w*((n:ℤ)+1))) using 1; ring
    · exact le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos n))
        (Nat.le_mul_of_pos_right _ (by positivity))

lemma walk_ok (w t p s a b v n : ℕ) (hw : w=20*t+2)
    (hs : s ≤ b+a) (ht : b+n+a-s=t) (hn : b+n+a ≤ 1024)
    (hr : Represents w t a b v)
    (h : walk w (2^(w*t)-1) (2^w) p n (w*(b+a-s)) b v = true)
    (q : ℕ) (hl : b ≤ q) (hu : q < b+n) :
    ((rev a q).coeff (q+a-s)).natAbs % p ≠ 0 := by
  induction n generalizing b v with
  | zero => omega
  | succ n ih =>
    rw [walk,Bool.and_eq_true,bne_iff_ne] at h
    rcases eq_or_lt_of_le hl with rfl | hq
    · have hB : 4 ≤ 2^w := Nat.pow_le_pow_right (n:=2) (by decide) (show 2 ≤ w by omega)
      have hn' : a+b ≤ 1024 := by omega
      have hm := magnitude_ok (P:=rev a b) (t:=t) (k:=b+a-s) hB
        (by rw [hw]; exact small_coeff a b t · hn') (by omega) hr
      rw [hm] at h
      exact h.1
    · apply ih (b+1) _ (by omega) (by omega) (by omega) (positive_rep hr) _ hq (by omega)
      rw [show b+1+a-s=b+a-s+1 by omega,mul_add,mul_one]
      exact h.2

lemma unit_test (s p i j q : ℕ) [Fact p.Prime]
    (h1 : s ≤ i + (2*s+2)/p) (h2 : j + (2*s+2)/p ≤ 1024)
    (h3 : i ≤ q/p) (h4 : q/p < j) (h : testInt s p i j = true) :
    (full ℤ (2*s+2) q).coeff s ≠ 0 := by
  let a := (2*s+2)/p
  let t := j+a-s
  let w := 20*t+2
  have hr := walk_ok w t p s a i _ (j-i) rfl h1 (by unfold t; omega)
    (by unfold a; omega) (neg_rep w t a i) h (q/p) h3 (by omega)
  rw [rev_formula,coeff_mul_C,coeff_reflect,revAt_le (by omega),
    show a + q/p - (q/p+a-s) = s by omega,Int.natAbs_mul,Int.natAbs_pow] at hr
  simp only [Int.natAbs_neg,Int.natAbs_one,one_pow,mul_one] at hr
  apply shrink p
  intro hz
  have he := congrArg (fun x : ZMod p => x^2) hz
  have hx (x : ℤ) : (x.natAbs:ZMod p)^2 = (x : ZMod p)^2 := by
    cases x <;> simp [Int.natAbs]
    ring
  rw [← hx,zero_pow (by decide)] at he
  exact hr (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp
    (eq_zero_of_pow_eq_zero he)))

/-- A coarse uniform endpoint for the given cutoff. -/
noncomputable def threshold (s : ℕ) :=
  2*s * max (max 3200 (2*(s+1)))
    (Nat.clog 2 ((∏ k ∈ Ico s (2*s),
      (∏ j ∈ range k, (X + C (j+1) : Polynomial ℕ)).coeff s)^3))

lemma threshold_bound (s : ℕ) (hs : s < 300) : threshold s ≤ 12000000*s := by
  let P (k : ℕ) := ∏ j ∈ range k, (X + C (j+1) : Polynomial ℕ)
  have hb (k : ℕ) (hk : k ≤ 600) : eval 1 (P k) ≤ 2^(10*k) := by
    induction k with
    | zero => simp [P]
    | succ k ih =>
      have he : P (k+1) = P k * (X + C (k+1)) := prod_range_succ _ _
      rw [he,eval_mul,eval_add,eval_X,eval_C,mul_add 10 k,mul_one,pow_add]
      exact Nat.mul_le_mul (ih (by omega)) (by omega)
  have hc (k : ℕ) (hk : k < 600) : (P k).coeff s ≤ 2^6000 := by
    apply le_trans _ ((hb k hk.le).trans (Nat.pow_le_pow_right (by decide) (by omega)))
    by_cases h : s ≤ (P k).natDegree
    · rw [eval_eq_sum_range]
      simpa using (single_le_sum (f:=fun i => (P k).coeff i * (1:ℕ)^i)
        (fun i _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le h)))
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      exact Nat.zero_le _
  let N := ∏ k ∈ Ico s (2*s), (P k).coeff s
  have hN : N ≤ 2^(6000*s) := by
    calc
      _ ≤ ∏ _k ∈ Ico s (2*s), (2^6000:ℕ) := prod_le_prod' fun k hk =>
        hc k (by have := (mem_Ico.mp hk).2; omega)
      _ = _ := by rw [prod_const,Nat.card_Ico,show 2*s-s=s by omega,pow_mul]
  have hL : Nat.clog 2 (N^3) ≤ 6000000 := by
    apply Nat.clog_le_of_le_pow
    refine (Nat.pow_le_pow_left hN 3).trans ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (n:=2) (by decide) (show 6000*s*3 ≤ 6000000 by omega)
  change 2*s * max (max 3200 (2*(s+1))) (Nat.clog 2 (N^3)) ≤ _
  have := Nat.mul_le_mul_left (2*s) (show max (max 3200 (2*(s+1))) (Nat.clog 2 (N^3)) ≤ 6000000 by omega)
  omega

abbrev Jump := ℕ × ℕ × ℕ

def path (s g : ℕ) : ℕ → List Jump → Bool
  | f, [] => decide (g ≤ f)
  | f, (p,i,j)::l =>
    decide (i*p ≤ f ∧ s ≤ i+(2*s+2)/p ∧ j+(2*s+2)/p ≤ 1024) &&
      testInt s p i j && path s g (j*p) l

lemma path_ok (s f g q : ℕ) (L : List Jump) (hp : ∀ x ∈ L, x.1.Prime) (h : path s g f L = true)
    (hl : f ≤ q) (hu : q < g) : (full ℤ (2*s+2) q).coeff s ≠ 0 := by
  induction L generalizing f with
  | nil => simp only [path,decide_eq_true_eq] at h; omega
  | cons x L ih =>
    obtain ⟨p,i,j⟩ := x
    have hpp : p.Prime := hp _ List.mem_cons_self
    have : Fact p.Prime := ⟨hpp⟩
    simp only [path,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨hf,h1,h2⟩,ht⟩,hr⟩ := h
    by_cases hn : j*p ≤ q
    · exact ih (j*p) (fun x hx => hp x (List.mem_cons_of_mem _ hx)) hr hn
    exact unit_test s p i j q h1 h2 ((Nat.le_div_iff_mul_le hpp.pos).mpr (hf.trans hl))
      ((Nat.div_lt_iff_lt_mul hpp.pos).mpr (lt_of_not_ge hn)) ht

def step (mask c z : ℕ) : ℕ :=
  let w := z * (18889465931478580854784 + c)
  (w &&& mask) + ((w >>> 37) &&& mask)

def mask : ℕ → ℕ
  | 0 => 0
  | d+1 => mask d * 18889465931478580854784 + 137438953471

def minus (m : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => step m (616318177-(i+1)) (minus m i)

def skip (m : ℕ) : ℕ → ℕ → ℕ
  | 0, z => z
  | i+1, z => step m (i+1) (skip m i z)

def scan (m shift : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | n+1, j, z =>
    let w := step m j z
    (w >>> shift) % 18889465931478580854784 % 616318177 != 0 && scan m shift n (j+1) w

def row (d f : ℕ) : Bool :=
  let m := mask d
  scan m (74*(d-1)) (f-2*d-2) (2*d+2) (skip m (2*d+1) (minus m (2*d)))

def cell (z i : ℕ) := (z >>> (74*i)) % (18889465931478580854784 : ℕ)

lemma cell_zero (z : ℕ) : cell z 0 = z % (18889465931478580854784 : ℕ) := by simp [cell]

lemma cell_succ (z i : ℕ) : cell z (i+1) = cell (z / (18889465931478580854784 : ℕ)) i := by
  unfold cell
  rw [show 74*(i+1) = 74+74*i by omega, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow z 74]

lemma cell_mix (x c y i : ℕ)
    (h : ∀ j ≤ i, cell x j * c + cell y j < (18889465931478580854784 : ℕ)) :
    cell (x*c + y) i = cell x i*c + cell y i := by
  induction i generalizing x y with
  | zero =>
    have h0 := h 0 (by omega)
    simp only [cell_zero] at *
    have e : (x*c + y)%(18889465931478580854784 : ℕ) = (x%(18889465931478580854784 : ℕ)*c + y%(18889465931478580854784 : ℕ))%(18889465931478580854784 : ℕ) := by
      rw [Nat.add_mod (x%(18889465931478580854784 : ℕ)*c), Nat.mod_mul_mod, Nat.mod_mod, ← Nat.add_mod]
    exact e.trans (Nat.mod_eq_of_lt h0)
  | succ i ih =>
    have h0 := h 0 (by omega)
    simp only [cell_zero] at h0
    have split : x*c+y = (x%(18889465931478580854784 : ℕ)*c + y%(18889465931478580854784 : ℕ)) + (18889465931478580854784 : ℕ) * (x/(18889465931478580854784 : ℕ)*c + y/(18889465931478580854784 : ℕ)) := by
      calc
        _ = (x%(18889465931478580854784 : ℕ)+(18889465931478580854784 : ℕ)*(x/(18889465931478580854784 : ℕ)))*c + (y%(18889465931478580854784 : ℕ)+(18889465931478580854784 : ℕ)*(y/(18889465931478580854784 : ℕ))) := by rw [Nat.mod_add_div, Nat.mod_add_div]
        _ = _ := by ring
    rw [cell_succ, split, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt h0,
      zero_add, cell_succ, cell_succ]
    apply ih
    intro j hj
    rw [← cell_succ, ← cell_succ]
    exact h _ (by omega)

lemma mask_cell (d i : ℕ) (h : i < d) : cell (mask d) i = (137438953472 : ℕ)-1 := by
  induction d generalizing i with
  | zero => omega
  | succ d ih =>
    rw [mask, mul_comm, add_comm]
    cases i with
    | zero =>
      rw [cell_zero, Nat.add_mul_mod_self_left]
    | succ i =>
      rw [cell_succ, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (by decide),
        zero_add]
      exact ih i (by omega)

lemma lo (w d i : ℕ) (h : i < d) :
    cell (w &&& mask d) i = cell w i % (137438953472 : ℕ) := by
  have hn : cell (w &&& mask d) i = cell w i &&& cell (mask d) i := by
    unfold cell
    rw [Nat.shiftRight_and_distrib]
    exact Nat.and_mod_two_pow (n := 74)
  rw [hn, mask_cell _ _ h]
  exact Nat.and_two_pow_sub_one_eq_mod _ 37

lemma hi (w d i : ℕ) (h : i < d) :
    cell ((w >>> 37) &&& mask d) i = cell w i / (137438953472 : ℕ) := by
  rw [lo _ _ _ h]
  unfold cell
  rw [← Nat.shiftRight_add, add_comm 37, Nat.shiftRight_add,
    Nat.shiftRight_eq_div_pow _ 37, Nat.mod_mod_of_dvd _ (by decide : (137438953472 : ℕ) ∣ (18889465931478580854784 : ℕ))]
  exact (Nat.mod_mul_right_div_self _ (137438953472 : ℕ) (137438953472 : ℕ)).symm

lemma fold_cell (w d i : ℕ) (h : i < d) :
    cell ((w &&& mask d) + ((w >>> 37) &&& mask d)) i = cell w i % (137438953472 : ℕ) + cell w i / (137438953472 : ℕ) := by
  have a := cell_mix (w &&& mask d) 1 ((w >>> 37) &&& mask d) i (by
    intro j hj
    rw [lo _ _ _ (by omega), hi _ _ _ (by omega)]
    have hw : cell w j < (18889465931478580854784 : ℕ) := Nat.mod_lt _ (by decide)
    omega)
  rwa [mul_one, mul_one, lo _ _ _ h, hi _ _ _ h] at a

def Packed (d z : ℕ) (P : Polynomial (ZMod 616318177)) : Prop :=
  ∀ i < d, cell z i < 2*(137438953472 : ℕ) ∧ (cell z i : (ZMod 616318177)) = P.coeff i

lemma shift_zero (z : ℕ) : cell (z * (18889465931478580854784 : ℕ)) 0 = 0 := by simp [cell_zero]
lemma shift_succ (z i : ℕ) : cell (z * (18889465931478580854784 : ℕ)) (i+1) = cell z i := by
  rw [cell_succ, Nat.mul_div_cancel _ (by decide)]

lemma extend {d z c : ℕ} {P : Polynomial (ZMod 616318177)} (hp : Packed d z P) (hc : c ≤ 616318177) :
    Packed d (step (mask d) c z) (P * (C (c : (ZMod 616318177)) + X)) := by
  intro i hi'
  let w := z * ((18889465931478580854784 : ℕ)+c)
  have hw : cell w i < (18889465931478580854784 : ℕ) := Nat.mod_lt _ (by decide)
  change cell ((w &&& mask d) + ((w >>> 37) &&& mask d)) i < _ ∧ _
  simp only [step, fold_cell _ _ _ hi']
  constructor
  · omega
  · have foldZ : ((cell w i % (137438953472 : ℕ) + cell w i / (137438953472 : ℕ) : ℕ) : (ZMod 616318177)) = (cell w i : (ZMod 616318177)) := by
      have eq := congrArg (fun n : ℕ => (n : (ZMod 616318177))) (Nat.mod_add_div (cell w i) (137438953472 : ℕ))
      simp only [Nat.cast_add, Nat.cast_mul, show (↑(137438953472 : ℕ) : (ZMod 616318177)) = 1 by decide, one_mul] at eq
      exact_mod_cast eq
    change ((cell w i % (137438953472 : ℕ) + cell w i / (137438953472 : ℕ) : ℕ) : (ZMod 616318177)) = _
    rw [foldZ, show w = z*c + z*(18889465931478580854784 : ℕ) by dsimp [w]; ring, cell_mix, Nat.cast_add, Nat.cast_mul,
      (hp i hi').2, mul_add, coeff_add, coeff_mul_C]
    · cases i with
      | zero => rw [shift_zero, Nat.cast_zero, coeff_mul_X_zero]
      | succ i => rw [shift_succ, coeff_mul_X, (hp i (by omega)).2]
    · intro j hj
      have hx := (hp j (by omega)).1
      have hy : cell (z*(18889465931478580854784 : ℕ)) j < 2*(137438953472 : ℕ) := by
        cases j with
        | zero => rw [shift_zero]; decide
        | succ j => rw [shift_succ]; exact (hp j (by omega)).1
      have hz := Nat.mul_le_mul_left (cell z j) hc
      omega


lemma minus_ok (d n : ℕ) (hn : n ≤ 600) :
    Packed d (minus (mask d) n) (factors (ZMod 616318177) (-1) n) := by
  induction n with
  | zero =>
    rw [minus,factors,range_zero,prod_empty]
    intro i _
    cases i with
    | zero => simp [cell_zero]
    | succ i =>
      rw [cell_succ,Nat.div_eq_of_lt (by decide : 1 < (18889465931478580854784:ℕ))]
      simp [cell, coeff_one]
  | succ n ih =>
    rw [minus,factors_succ]
    have hf := extend (c := 616318177-(n+1)) (ih (by omega)) (by omega)
    rw [Nat.cast_sub (by omega), ZMod.natCast_self,
      zero_sub, Nat.cast_add,Nat.cast_one, add_comm (C _)] at hf
    rw [neg_one_mul]
    exact hf

lemma plus_ok (d n z : ℕ) (hn : n ≤ 600000) (hp : Packed d z (factors (ZMod 616318177) (-1) (2*d))) :
    Packed d (skip (mask d) n z) (full (ZMod 616318177) (2*d) n) := by
  induction n with
  | zero => simpa only [skip,full,factors,range_zero,prod_empty,mul_one]
  | succ n ih =>
    have hf := extend (c:=n+1) (ih (by omega)) (by omega)
    rw [Nat.cast_add,Nat.cast_one, add_comm (C _)] at hf
    rw [skip,full,factors_succ,one_mul,←mul_assoc]
    exact hf

lemma scan_ok (d n j z : ℕ) (hn : n+j ≤ 600000)
    (hp : Packed d z (full (ZMod 616318177) (2*d) j))
    (good : scan (mask d) (74*(d-1)) n (j+1) z = true)
    (hd : 0 < d) (q : ℕ) (h1 : j < q) (h2 : q ≤ n+j) :
    (full (ZMod 616318177) (2*d) q).coeff (d-1) ≠ 0 := by
  induction n generalizing j z with
  | zero => omega
  | succ n ih =>
    simp only [scan, Bool.and_eq_true, bne_iff_ne] at good
    have next : Packed d (step (mask d) (j+1) z) (full (ZMod 616318177) (2*d) (j+1)) := by
      have hf := extend (c := j+1) hp (by omega)
      rw [Nat.cast_add,Nat.cast_one, add_comm (C _)] at hf
      rw [full,factors_succ,one_mul,←mul_assoc]
      exact hf
    rcases eq_or_lt_of_le (show j+1 ≤ q from h1) with eq | lt
    · subst q
      rw [← (next (d-1) (by omega)).2, Ne, ZMod.natCast_eq_zero_iff]
      exact fun hdvd => good.1 (Nat.mod_eq_zero_of_dvd hdvd)
    · exact ih (j+1) _ (by omega) next good.2 lt (by omega)

lemma direct_ok {d f q : ℕ} (h : row d f = true) (hd : d ≤ 300) (hd' : 10 ≤ d)
    (hf : f ≤ 600000) (hq : 2*d+2 ≤ q) (hq' : q < f) :
    (full ℤ (2*d) q).coeff (d-1) ≠ 0 := by
  intro he
  apply scan_ok d (f-2*d-2) (2*d+1) _ (by omega)
    (plus_ok d _ _ (by omega) (minus_ok d _ (by omega))) h (by omega) q (by omega) (by omega)
  rw [←full_cast,coeff_map,he,map_zero]

/-- Look up a prime by its nine-bit index. -/
def primeAt (i : ℕ) : ℕ :=
  (0x11000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011000011a28afd8e94bf7d12296db617603cdf546b474a0d3d40f52538faf531fb832bd8132675a121bc7b1d97d119f57116c54113f9551185590f5e7f0d7b3d0bd35f0a5f9509197507fb550700610624370562fd04b9a304250303a2b503305f02cc050274150226f101e34701a7e50173d5014629011e1500fad900dbf700c0ef00a93700946d00823100722f0064210057d1004d0500438b003b390033eb002d890027ef002303001ead001ae300178d00149900120d000fd1000ddb000c25000a9700094900082100071f00063d00057700055d00055700055100052f00052900052700051b0005170005150005030004ff0004fd0004eb0004e10004bd0004b10004a90004a300049d00049300048b00048100047f00046900046300045d00044500044300043f00042d0004270004250004090004070003fd0003fb0003f50003f10003e50003df0003d10003cb0003c70003ad0003a900039700038f00038b00037300037100036d00035f00035500034700033d00033b00033700033500032b00032900031d0003130003050003010002f50002ef0002e70002e30002dd0002d70002cf0002c50002bd0002b30002ab0002a50002a100029500029300028d00028700028300028100027700026b00026900026500025f00025900025700025100024b00024100023900023300022d00022300021d00020b0002090001fd0001f70001f30001eb0001e70001df0001d30001cf0001cd0001c90001c10001bb0001b70001b10001af0001a50001a300019900019100018d00017f00017b00017500016f00016700016100015d00015b00015100014b00013d00013900013700013300012500011b00011900011500010f00010d0001070001010000fb0000f10000ef0000e90000e50000e30000df0000d30000c70000c50000c10000bf0000b50000b30000ad0000a70000a300009d00009700009500008b00008900008300007f00007100006d00006b00006700006500006100005900005300004f00004900004700004300003d00003b00003500002f00002b00002900002500001f00001d000017000013000011 >>> (24*i)) % 16777216

def trial (p : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => p%(n+2) != 0 && trial p n

def isPrime (p : ℕ) :=
  let b := 2^((p.log2+2)/2)
  decide (2 ≤ p ∧ p < b*b) && trial p b

lemma trial_ok (p n : ℕ) (h : trial p n = true) (d : ℕ) (hd : 2 ≤ d) (hu : d ≤ n+1) :
    ¬ d ∣ p := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [trial,Bool.and_eq_true,bne_iff_ne] at h
    rcases eq_or_lt_of_le hu with rfl|hl
    · exact fun e => h.1 (Nat.mod_eq_zero_of_dvd e)
    exact ih h.2 (by omega)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 30000 in
lemma primes_ok : ∀ i : Fin 512, isPrime (primeAt i) = true := by decide +kernel

lemma pool : ∀ i : Fin 512, (primeAt i).Prime := by
  intro i
  have h := primes_ok i
  simp only [isPrime,Bool.and_eq_true,decide_eq_true_eq] at h
  have hu := Nat.sqrt_lt.mpr h.1.2
  exact Nat.prime_def_le_sqrt.mpr ⟨h.1.1,fun d hd hd' => trial_ok _ _ h.2 d hd (by omega)⟩

/-- A jump is 29 bits, low end first: prime index, lower and strict upper
limits for the quotient. -/
def unpack : ℕ → ℕ → List Jump
  | 0,_ => []
  | n+1,z =>
    (primeAt (z%512),(z >>> 9)%1024,(z >>> 19)%1024) :: unpack n (z >>> 29)

lemma primes (n z : ℕ) : ∀ x ∈ unpack n z, x.1.Prime := by
  induction n generalizing z with
  | zero => simp [unpack]
  | succ n ih =>
    intro x hx
    rw [unpack,List.mem_cons] at hx
    rcases hx with rfl|h
    · exact pool ⟨z%512,Nat.mod_lt _ (by decide)⟩
    exact ih _ _ h

def Good (s : ℕ) := ∀ q : ℕ, 2*(s+1)+2 ≤ q → q < threshold s →
    (full ℤ (2*(s+1)) q).coeff s ≠ 0


def Cover (s f g : ℕ) := ∀ q : ℕ, f ≤ q → q < g → (full ℤ (2*s+2) q).coeff s ≠ 0

lemma piece (s f g n z : ℕ) (h : path s g f (unpack n z) = true) : Cover s f g :=
  fun q => path_ok s f g q _ (primes n z) h

lemma chain {s f g k : ℕ} (a : Cover s f g) (b : Cover s g k) : Cover s f k := by
  intro q hl hu
  exact (lt_or_ge q g).elim (a q hl) (fun h => b q h hu)

lemma certify (s f : ℕ) (hc : (decide (9 ≤ s ∧ s < 300 ∧ f ≤ 600000) && row (s+1) f) = true)
    (ht : Cover s f (12000000*s)) : Good s := by
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨hl,hu,hf⟩,hd⟩ := hc
  intro q hq1 hq2
  rcases lt_or_ge q f with hq|hq
  · exact direct_ok hd (by omega) (by omega) hf hq1 hq
  rw [show 2*(s+1)=2*s+2 by omega]
  exact ht q hq (hq2.trans_le (threshold_bound _ hu))

set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 50000 in
lemma batch9 (s : ℕ) (hl : 9 ≤ s) (hu : s < 166) : Good s := by
  interval_cases s
  · exact certify 9 136 (by decide +kernel)
      (piece 9 136 108000000 32 0x38098001c04bf40e025f407012f7038097a01c04bc40e025dc07012eb038097401c04b940e025c407012df038096e01c04b640e025ac07012d3038096801c04b340e0259407012c7038096201c04b040f02560078127c03c092801e048d00f02440078121303c090581e048140f024040681000 (by decide +kernel))
  · exact certify 10 153 (by decide +kernel)
      (piece 10 153 120000000 35 0x1e054000f029fa07814fa03c0a7b81e053d00f029e207814ee03c0a7581e053a00f029ca07814e203c0a6f81e053700f029b207814d603c0a6981e053400f0299a07814ca03c0a6381e053100f0298207814be03c0a4881e051a80f02894078143503c0a1201e050640f02822078140b03c0a0381e0500c0d028040701200 (by decide +kernel))
  · exact certify 11 170 (by decide +kernel)
      (piece 11 170 132000000 34 0x1102e0008816fd0440b7d02205bdc1102de808816f10440b7702205bac1102dd008816e50440b7102205b7c1102db808816d90440b6b02205b4c1102da008816cd0440b6502205b1c1102d8808816c10480b5902405a001202caa09016380480b12022058601202c1e08816090400b0281e0580c0e028040701400 (by decide +kernel))
  · exact certify 12 187 (by decide +kernel)
      (piece 12 187 144000000 34 0x120320009018fd0480c7d024063dc12031e809018f10480c77024063ac12031d009018e50480c710240637c12031b809018d90480c6b0240634c12031a009018cd0480c650240631c120318809018c104c0c5c0260622013030b8098183e04c0c14824060701303024090180c04c0c038240600c1002c040781600 (by decide +kernel))
  · exact certify 13 204 (by decide +kernel)
      (piece 13 204 156000000 48 0x440d8082206bfc11035fa0881afb0440d7c82206bdc11035ea0881af30440d7882206bbc11035da0881aeb0440d7482206b9c11035ca0881ae30440d7082206b7c11035ba0881adb0440d6c82206b5c11035aa0881ad30440d6882206b3c110359a0881acb0440d6482206b1c110358a0901ac30440d6082206afc13035460981a7c04c0d2d02606904130345e0981a210480d0c0260684413034160981a0704c0d02024060080f030020701800 (by decide +kernel))
  · exact certify 14 299 (by decide +kernel)
      (piece 14 299 168000000 33 0xa81d000540e7e82a073e815039ee0a81cf40540e7882a073b815039d60a81ce80540e7282a0738815039be0a81cdc0540e6c82a0735815039a60a81cd00540e6682a07328150398e0a81cc40540e6082c072e816039120b01c5d0580e1f82c070a415038380b01c120540e0602c0701c15034060881a02 (by decide +kernel))
  · exact certify 15 266 (by decide +kernel)
      (piece 15 266 180000000 51 0x2807c041403dfe0a01efd0500f7d82807be41403dee0a01ef50500f7982807bc41403dde0a01eed0500f7582807ba41403dce0a01ee50500f7182807b841403dbe0a01edd0500f6d82807b641403dae0a01ed50500f6982807b441403d9e0a01ecd0500f6582807b241403d8e0a01ec50500f6182807b041403d7e0a01eae0500f47028079cc1403cb40a01e460500f1c028078b01403c440a01e1a0500f0a0280783c1403c160a01e080500f028240701013038040881c01 (by decide +kernel))
  · exact certify 16 345 (by decide +kernel)
      (piece 16 345 192000000 49 0xa82101054107f82a083f415041f60a820f9054107b82a083d415041e60a820f1054107782a083b415041d60a820e9054107382a0839415041c60a820e1054106f82a0837415041b60a820d9054106b82a0835415041a60a820d1054106782a0833415041960a820c9054106382a0831415041860a820c1054105f82c082a416041120b0206a058102882c080f4160405e0b02024058100d82c08050150401e0b0200a0581003826080141503c060981e02 (by decide +kernel))
  · exact certify 17 255 (by decide +kernel)
      (piece 17 255 204000000 50 0x16046020b822ff05c117e82e08bec17045f20b822f705c117a82e08bcc17045e20b822ef05c117682e08bac17045d20b822e705c117282e08b8c17045c20b822df05c116e82e08b6c17045b20b822d705c116a82e08b4c17045a20b822cf05c116682e08b2c17045920b822c705c116282e08b0c17045820b822bf060115383008a1018044c40c02249060111c030088a4180443e0b0221805c11090300883417044120b0220605c10020240800c15040040b01e00 (by decide +kernel))
  · exact certify 18 272 (by decide +kernel)
      (piece 18 272 216000000 30 0x1f049fe0f824fb07c127b83e093cc1f049de0f824eb07c127383e0938c1f049be0f824db07c126b83e0934c1f0499e0f824cb07c126383e0930c1f0497e100248e080122d03e090e020048420f82414080120503a0881416044060e83600050110102e0a00012040020902000 (by decide +kernel))
  · exact certify 19 289 (by decide +kernel)
      (piece 19 289 228000000 35 0x3809c001d04dfa0e826fa074137b83a09bd01d04de20e826ee074137583a09ba01d04dca0e826e2074136f83a09b701d04db20e826d6074136983a09b401d04d9a0e826ca074136383a09b101d04d820f026b8078134403c099701e04c7c0f02629074130e03c098481c04c180f0260706c12020280900c1c044020982200 (by decide +kernel))
  · exact certify 20 340 (by decide +kernel)
      (piece 20 340 240000000 37 0xf02900078147e83c0a3e81e051ee0f028f4078147883c0a3b81e051d60f028e8078147283c0a3881e051be0f028dc078146c83c0a3581e051a60f028d0078146683c0a3281e0518e0f028c407814608400a2d42005108100285a080141e0400a0a01f050340f8281107c140503a098181a04c080a826030741a0083c0e0001504c040d02800 (by decide +kernel))
  · exact certify 21 323 (by decide +kernel)
      (piece 21 323 252000000 35 0x3e0ac0020055fa1002afa080157b8400abd020055e21002aee08015758400aba020055ca1002ae2080156f8400ab7020055b21002ad608015698400ab40200559a1002aca08015638400ab1020055821082aba08415448420a974210547e1082a29080150e0420a8481f054180f02a0806c14028340a00c1f04c020b02600 (by decide +kernel))
  · exact certify 22 609 (by decide +kernel)
      (piece 22 609 264000000 48 0x74168083a0b3fc1d059fa0e82cfb074167c83a0b3dc1d059ea0e82cf3074167883a0b3bc1d059da0e82ceb074167483a0b39c1d059ca0e82ce3074167083a0b37c1d059ba0e82cdb074166c83a0b35c1d059aa0e82cd3074166883a0b33c1d0599a0e82ccb074166483a0b31c1d0598a0e82cc3074166083a0b2fc1e059560f02c8b078163683c0b1501e058800f02c31078161283a0b0701e0582e0f02c10078160583a0b0201c0540a0d82a03 (by decide +kernel))
  · exact certify 23 357 (by decide +kernel)
      (piece 23 357 276000000 52 0x78178083c0bbfc1e05dfa0f02efb078177c83c0bbdc1e05dea0f02ef3078177883c0bbbc1e05dda0f02eeb078177483c0bb9c1e05dca0f02ee3078177083c0bb7c1e05dba0f02edb078176c83c0bb5c1e05daa0f02ed3078176883c0bb3c1e05d9a0f02ecb078176483e0bb1c1e05d8a0f82ec3078176083c0bafc1f05d580f82e8c07c173783e0b9581f05c840f82e3407c171403e0b8781d05c300f82e1207c170703a0b8281d058100e02c0506c16020300b00c1c054040e82a00 (by decide +kernel))
  · exact certify 24 374 (by decide +kernel)
      (piece 24 374 288000000 50 0x1f0620210030ff080187e8400c3ec20061f210030f7080187a8400c3cc20061e210030ef08018768400c3ac20061d210030e708018728400c38c20061c210030df080186e8400c36c20061b210030d7080186a8400c34c20061a210030cf08018668400c32c200619210030c708018628400c30c200618210030bf08818530440c20422060be1103047084181b8440c0a02206038110301508418078420c0282105c0e0d82e05070170203e0d00820058020c82c00 (by decide +kernel))
  · exact certify 25 374 (by decide +kernel)
      (piece 25 374 300000000 53 0x1083301084197f8420cbf421065f610832f9084197b8420cbd421065e610832f108419778420cbb421065d610832e908419738420cb9421065c60e832e208419700420cb7821065b810832da084196c0420cb5821065a810832d208419680420cb38210659810832ca08419640420cb18210658810832c208419600440caec2206530110327b088192e8440c9202206470110322a08819100420c8602106424110320e07c19050400c0201f0600a0e83004068180183e0b8081c068020f02c00 (by decide +kernel))
  · exact certify 26 1025 (by decide +kernel)
      (piece 26 1025 312000000 48 0x881a808440d3fc22069fa11034fb0881a7c8440d3dc22069ea11034f30881a788440d3bc22069da11034eb0881a748440d39c22069ca11034e30881a708440d37c22069ba11034db0881a6c8440d35c22069aa11034d30881a688440d33c220699a11034cb0881a648440d31c220698a11834c30881a608440d2fc2306958118348d08c1a378460d1582306884118343408c1a140460d0782106830118341208c1a070400d02c22064100e83206 (by decide +kernel))
  · exact certify 27 962 (by decide +kernel)
      (piece 27 962 324000000 87 0x3e0dc081f06e020f8370007c1b7f83e0dbf81f06dfa0f836fc07c1b7d83e0dbe81f06df20f836f807c1b7b83e0dbd81f06dea0f836f407c1b7983e0dbc81f06de20f836f007c1b7783e0dbb81f06dda0f836ec07c1b7583e0dba81f06dd20f836e807c1b7383e0db981f06dca0f836e407c1b7183e0db881f06dc20f836e007c1b6f83e0db781f06dba0f836dc07c1b6d83e0db681f06db20f836d807c1b6b83e0db581f06daa0f836d407c1b6983e0db481f06da20f836d007c1b6783e0db381f06d9a0f836cc07c1b6583e0db281f06d920f836c807c1b6383e0db181f06d8a0f836c407c1b6183e0db081f06d820f836c007c1b5f8440dac82206d3411036830881b368440d9682206c92110363d0881b190420d8a42206c44108361c0801b0c0440d84c2106c20110360c07c1b0503e0d024210680e0f83405 (by decide +kernel))
  · exact certify 28 999 (by decide +kernel)
      (piece 28 999 336000000 87 0x400e408200720210039000801c7f8400e3f820071fa10038fc0801c7d8400e3e820071f210038f80801c7b8400e3d820071ea10038f40801c798400e3c820071e210038f00801c778400e3b820071da10038ec0801c758400e3a820071d210038e80801c738400e39820071ca10038e40801c718400e38820071c210038e00801c6f8400e37820071ba10038dc0801c6d8400e36820071b210038d80801c6b8400e35820071aa10038d40801c698400e34820071a210038d00801c678400e338200719a10038cc0801c658400e328200719210838c80801c638400e318200718a10038c40841c618400e308200718210038c00801c5f8460e2cc2307138118388608c1c388460e1702307098118383e08c1c1a8460e0a82207048118381e08c1c0c0460e0502307020118380c0801c050400d8242206c0e1003605 (by decide +kernel))
  · exact certify 29 442 (by decide +kernel)
      (piece 29 442 348000000 53 0x1303b010981d7f84c0ebf426075f61303af90981d7b84c0ebd426075e61303af10981d7784c0ebb426075d61303ae90981d7384c0eb9426075c61303ae10981d6f84c0eb7426075b61303ad90981d6b84c0eb5426075a61303ad10981d6784c0eb3426075961303ac90981d6384c0eb1426075861303ac10981d5f84e0eab4270751c1383a7209c1d2c84e0e910270746c1383a2809c1d0f0480e86026074241383a0e0901c050480e020210700c10038050901b018460d80821068020f03400 (by decide +kernel))
  · exact certify 30 513 (by decide +kernel)
      (piece 30 513 360000000 54 0x2707a021383cff09c1e7e84e0f3ec27079f21383cf709c1e7a84e0f3cc27079e21383cef09c1e7684e0f3ac27079d21383ce709c1e7284e0f38c27079c21383cdf09c1e6e8500f36c28079b21383cd709c1e6a8500f34c28079a21403ccf0a01e668500f32c28079921403cc70a01e628500f30c28079821403cbf0a01e570500f23828078e61403c5a0a01e2304e0f0e028078581403c220a01e0d0500f05026078201203c0d0941d0504a0e820220740c1083a05094200183c0e01026070041103601 (by decide +kernel))
  · exact certify 31 667 (by decide +kernel)
      (piece 31 667 372000000 90 0x2307e041203f010901f800480fbfc2407dfc1203efd0901f7e0480fbec2407df41203ef90901f7c0480fbdc2407dec1203ef50901f7a0480fbcc2407de41203ef10901f780480fbbc2407ddc1203eed0901f760480fbac2407dd41203ee90901f740480fb9c2407dcc1203ee50901f720480fb8c2407dc41203ee10901f700480fb7c2407dbc1203edd0901f6e0480fb6c2407db41203ed90901f6c0480fb5c2407dac1203ed50901f6a0480fb4c2407da41203ed10901f680480fb3c2407d9c1203ecd0901f660480fb2c2407d941203ec90901f640480fb1c2407d8c1203ec50901f620480fb0c2407d841203ec10901f600480fafc2707d641383e9a09c1f4184e0f9b42707cb41383e4909c1f1e84e0f8c82607c521383e220981f0e04a0f8602707c281203e1109c1f0684c0f02826078101183c060881e028480e8101f074061283a02 (by decide +kernel))
  · exact certify 32 690 (by decide +kernel)
      (piece 32 690 384000000 52 0xa82080854103fc2a081fa15040fb0a8207c854103dc2a081ea15040f30a82078854103bc2a081da15040eb0a820748541039c2a081ca15040e30a820708541037c2a081ba15040db0a8206c8541035c2a081aa15040d30a820688541033c2a0819a15040cb0a820648541031c2a0818a15040c30a82060854102fc2b0815a158408e0ac2039056101642b0808815840360ac20140541007c280803215040130a420078540f82c2407c121383e070841f030460f81428080061483c02 (by decide +kernel))
  · exact certify 33 713 (by decide +kernel)
      (piece 33 713 396000000 49 0x15843010ac217f85610bf42b085f615842f90ac217b85610bd42b085e615842f10ac217785610bb42b085d615842e90ac217385610b942b085c615842e10ac216f85610b742b085b615842d90ac216b85610b542b085a615842d10ac216785610b342b0859615842c90b0216385610b142c0858615842c10b0215f85e10a942f08502178425f0bc212305e108d42f0844e168421c0b8210b058108402d08016150400809420030560f8102207c061403e02 (by decide +kernel))
  · exact certify 34 510 (by decide +kernel)
      (piece 34 510 408000000 52 0xb0228085a113fc2d089fa16844fb0b4227c85a113dc2d089ea16844f30b4227885a113bc2d089da16844eb0b4227485a1139c2d089ca16844e30b4227085a1137c2d089ba16844db0b4226c85a1135c2d089aa16844d30b4226885a1133c2d0899a16844cb0b4226485a1131c2d0898a16844c30b4226085a112fc2e08956170448b0b8223705c111542e0888417044340b4221405c110782b0883016844120b82207056108282a0841013042060b0220204a1000c2907c041503c00 (by decide +kernel))
  · exact certify 35 663 (by decide +kernel)
      (piece 35 663 420000000 50 0x2d08e0217046ff0b8237e85c11bec2e08df217046f70b8237a85c11bcc2e08de217046ef0b8237685c11bac2e08dd217046e70b8237285c11b8c2e08dc217046df0b8236e85c11b6c2e08db217046d70b8236a85c11b4c2e08da217046cf0b8236685c11b2c2e08d9217046c70b8236285c11b0c2e08d8217046bf0c8235286411a003208cbc19046460c8231b0641189c2f08c3818046160c4230785c1102c2d0881013844060b427020541080c2a080041604e00 (by decide +kernel))
  · exact certify 36 986 (by decide +kernel)
      (piece 36 986 432000000 48 0xbc248085e123fc2f091fa17848fb0bc247c85e123dc2f091ea17848f30bc247885e123bc2f091da17848eb0bc247485e1239c2f091ca17848e30bc247085e1237c2f091ba17848db0bc246c85e1235c2f091aa17848d30bc246885e1233c2f0919a17848cb0bc246485e1231c2f0918a18048c30bc246085e122fc330914c19848810cc242f8661211c320906e19048280cc240e06612054310901e188460a0b0230404e1181c31088081284403 (by decide +kernel))
  · exact certify 37 1015 (by decide +kernel)
      (piece 37 1015 444000000 93 0x1504b020ac258085612c002b095fe1584afe0ac257e85612bf02b095f61584afa0ac257c85612be02b095ee1584af60ac257a85612bd02b095e61584af20ac257885612bc02b095de1584aee0ac257685612bb02b095d61584aea0ac257485612ba02b095ce1584ae60ac257285612b902b095c61584ae20ac257085612b802b095be1584ade0ac256e85612b702b095b61584ada0ac256c85612b602b095ae1584ad60ac256a85612b502b095a61584ad20ac256885612b402b0959e1584ace0ac256685612b302b095961584aca0ac256485612b202b0958e1584ac60ac256285612b102b095861584ac20ac256085612b002b0957e1684ab80b4255085a12a382d094f81684a690b4252c85a129242d0947c1604a370b4251705a1289c2d094401684a1b0a4250c058128542d094221504a0f0b0240605212028290901214848080a02403854118142a08c081304603 (by decide +kernel))
  · exact certify 38 578 (by decide +kernel)
      (piece 38 578 456000000 37 0x1c04d000e4267e872133e839099ee1c84cf40e42678872133b839099d61c84ce80e426728721338839099be1c84cdc0e4266c8721335839099a61c84cd00e4266687213328390998e1c84cc40e42660878132e03c099101d84c5d0f0261f078130a439098381d84c120cc250705c128282a094121a850050c0240204e1200c37088021304400 (by decide +kernel))
  · exact certify 39 1007 (by decide +kernel)
      (piece 39 1007 468000000 35 0x7413c003a09dfa1d04efa0e8277b87413bd03a09de21d04eee0e8277587413ba03a09dca1d04ee20e8276f87413b703a09db21d04ed60e8276987413b403a09d9a1d04eca0ec276387413b103b09d821e04ebb0f4274607a139803d09c841e04e2d0e8270f878138543b0981a1984c090ac26040741281028094061c86a01 (by decide +kernel))
  · exact certify 40 1102 (by decide +kernel)
      (piece 40 1102 480000000 51 0x6814404340a1fe1a050fd0d0287d868143e4340a1ee1a050f50d02879868143c4340a1de1a050ed0d02875868143a4340a1ce1a050e50d0287186814384340a1be1a050dd0d4286d86a14364340a1ae1a050d50d4286986a14344350a19e1a850cd0d4286586a14324350a18e1a850c50d4286186a14304350a17e1b050ac0d8284606c141b8360a0aa1b050420d4281a06a140a0360a03c19050180d428090641383c3509c141604e090b027040641401430098081484c03 (by decide +kernel))
  · exact certify 41 1131 (by decide +kernel)
      (piece 41 1131 492000000 50 0x350a6021b052ff0d8297e86c14bec360a5f21b052f70d8297a86c14bcc360a5e21b052ef0d8297686c14bac360a5d21b052e70d8297286c14b8c360a5c21b052df0d8296e86c14b6c360a5b21b052d70d8296a86c14b4c360a5a21b052cf0d8296686c14b2c360a5921b052c70d8296286c14b0c360a5821b052bf0dc295686c14a38370a4e41b852590dc292286c148dc360a4521b852200d8290c06c14848330a01e1b0500a0b42804868138183409c081504e03 (by decide +kernel))
  · exact certify 42 1160 (by decide +kernel)
      (piece 42 1160 504000000 36 0xf82a8007e153f43f0a9f41f854f70fc2a7a07e153c43f0a9dc1f854eb0fc2a7407e153943f0a9c41f854df0fc2a6e07e153643f0a9ac1f854d30fc2a6807e153343f0a9941f854c70fc2a6207e15304420a97421054891082a2e884150fc420a8521f8541c1042a0907a148302f0a4141d858060c42802860170103e0f4041885003 (by decide +kernel))
  · exact certify 43 1160 (by decide +kernel)
      (piece 43 1160 516000000 89 0x18857020c82b8086415c00320adfe19056fe0c82b7e86415bf0320adf619056fa0c82b7c86415be0320adee19056f60c82b7a86415bd0320ade619056f20c82b7886415bc0320adde19056ee0c82b7686415bb0320add619056ea0c82b7486415ba0320adce19056e60c82b7286415b90320adc619056e20c82b7086415b80320adbe19056de0c82b6e86415b70320adb619056da0c82b6c86415b60320adae19056d60c82b6a86415b50320ada619056d20c82b6886415b40320ad9e19056ce0c82b6686415b30320ad9619056ca0c82b6486415b20320ad8e19056c60c82b6286415b10320ad8619056c20c82b6086415b00320ad7e1b056b20d82b4d06c15a10360acde1a8565c0d82b2586c158f8360ac681b056290d82b1106815870310ac321a856150d02b0886a15038330a81618854090d0290386014814310a4081605003 (by decide +kernel))
  · exact certify 44 1189 (by decide +kernel)
      (piece 44 1189 528000000 88 0xc82c8106616404330b20019858ff0cc2c7f066163f4330b1f819858fb0cc2c7d066163e4330b1f019858f70cc2c7b066163d4330b1e819858f30cc2c79066163c4330b1e019858ef0cc2c77066163b4330b1d819858eb0cc2c75066163a4330b1d019858e70cc2c7306616394330b1c819858e30cc2c7106616384330b1c019858df0cc2c6f06616374330b1b819858db0cc2c6d06616364330b1b019858d70cc2c6b06616354330b1a819858d30cc2c6906616344330b1a019858cf0cc2c6706616334330b19819858cb0cc2c6506616324330b19019858c70cc2c6306616314330b18819858c30cc2c6106616304330b18019858bf0e02c5887016258380b1001c058690e02c2a87016114370b0701b0582f0e02c1387016078370b0301c058130c82b0886c15834340ac1418056090d42e0386c15014330a8081685203 (by decide +kernel))
  · exact certify 45 1218 (by decide +kernel)
      (piece 45 1218 540000000 88 0xcc2d8106816c04340b6001a05aff0d02d7f06816bf4340b5f81a05afb0d02d7d06816be4340b5f01a05af70d02d7b06816bd4340b5e81a05af30d02d7906816bc4340b5e01a05aef0d02d7706816bb4340b5d81a05aeb0d02d7506816ba4340b5d01a05ae70d02d7306816b94340b5c81a05ae30d02d7106816b84340b5c01a05adf0d02d6f06816b74340b5b81a05adb0d02d6d06816b64340b5b01a05ad70d02d6b06816b54340b5a81a05ad30d02d6906816b44340b5a01a05acf0d02d6706816b34340b5981a05acb0d02d6506816b24340b5901a05ac70d02d6306816b14340b5881a05ac30d02d6106816b04340b5801a05abf0e42d5907216a60390b5021c85a6a0e42d2b87216918390b4761c85a2f0e42d1386e1687c380b4321c05a150dc2c0887016034350b01418858090dc2b0386415814340ac081705403 (by decide +kernel))
  · exact certify 46 966 (by decide +kernel)
      (piece 46 966 552000000 54 0x3c0ba021e05cff0f02e7e878173ec3c0b9f21e05cf70f02e7a878173cc3c0b9e21e05cef0f02e76878173ac3c0b9d21e05ce70f02e728781738c3c0b9c21e05cdf0f02e6e8781736c3c0b9b21e05cd70f02e6a8781734c3c0b9a21e05ccf0f02e668781732c3c0b9921e85cc70f02e6287a1730c3c0b9821e05cbf0f82e5607c172303e0b8de1f05c560f82e2107a170d03d0b8501f05c1e0e42e0c07a17048390b41e1d85a0b0bc2d05066168243b0b00c18858050d42f020661780c2c0ac081d05402 (by decide +kernel))
  · exact certify 47 1173 (by decide +kernel)
      (piece 47 1173 564000000 52 0xf42f8087c17bfc3e0bdfa1f05efb0f82f7c87c17bdc3e0bdea1f05ef30f82f7887c17bbc3e0bdda1f05eeb0f82f7487c17b9c3e0bdca1f05ee30f82f7087c17b7c3e0bdba1f05edb0f82f6c87c17b5c3e0bdaa1f05ed30f82f6887c17b3c3e0bd9a1f05ecb0f82f6487c17b1c3e0bd8a1f05ec30f82f6087c17afc3f0bd5a1f05e8e0fc2f3907e179643f0bc8a1f05e370f82f1487e178803e0bc301f05e120e82e0786e17030350b8141d05a080e82d0286c16010300b0061c06602 (by decide +kernel))
  · exact certify 48 1702 (by decide +kernel)
      (piece 48 1702 576000000 86 0x370c2041b861010dc308006e183fc370c1fc1b860fd0dc307e06e183ec370c1f41b860f90dc307c06e183dc370c1ec1b860f50dc307a06e183cc370c1e41b860f10dc307806e183bc370c1dc1b860ed0dc307606e183ac370c1d41b860e90dc307406e1839c370c1cc1b860e50dc307206e1838c370c1c41b860e10dc307006e1837c370c1bc1b860dd0dc306e06e1836c370c1b41b860d90dc306c06e1835c370c1ac1b860d50dc306a06e1834c370c1a41b860d10dc306806e1833c370c19c1b860cd0dc306606e1832c370c1941b860c90dc306406e1831c370c18c1b860c50dc30620701830c370c1841b860c10dc306006e182fc3d0c1621e860960f43040078181a83d0c0ae1e860460f4301d078180bc3d0c04e1e8601e0f0300c07a1804c3b0bc201d85e0c0d82f050761a8203a0b80e1b05c05 (by decide +kernel))
  · exact certify 49 1173 (by decide +kernel)
      (piece 49 1173 588000000 53 0x1f86301100317f88018bf4400c5f620062f9100317b88018bd4400c5e620062f1100317788018bb4400c5d620062e9100317388018b94400c5c620062e1100316f88018b74400c5b620062d9100316b88018b54400c5a620062d1100316788018b34400c59620062c9100316388018b14410c58620062c1100315f88418ab0420c51a210626f108312b08418908410c4682086228108310f07a188603e0c4261e060100f0300606e180283d0bc101e076050cc2f0386e17814390b8081f06602 (by decide +kernel))
  · exact certify 50 1058 (by decide +kernel)
      (piece 50 1058 600000000 52 0x1043280882193fc410c9fa20864fb104327c882193dc410c9ea20864f31043278882193bc410c9da20864eb10432748821939c410c9ca20864e310432708821937c410c9ba21064db108326c8821935c410c9aa21064d310832688841933c420c99a21064cb10832648841931c420c98a21064c31083260884192fc430c95a210648e10c323908619164430c88a2106437108321488619080420c8302106212108340706c188343a0c4162006408100300287417810330bc061e05c02 (by decide +kernel))
  · exact certify 51 1813 (by decide +kernel)
      (piece 51 1813 612000000 50 0x420ce0221866ff10c337e88619bec430cdf221866f710c337a88619bcc430cde221866ef10c337688619bac430cdd221866e710c337288619b8c430cdc221866df10c336e88619b6c430cdb221866d710c336a88619b4c430cda221866cf10c336688619b2c430cd9221866c710c336288619b0c430cd8221866bf110335708819a38440cce6218665a10c3323084198e0440cc58218662210c330d08419854420c8201f0640c0e4320507e1a8203d0c40c1b86205 (by decide +kernel))
  · exact certify 52 1850 (by decide +kernel)
      (piece 52 1850 624000000 49 0x2186901110347f8881a3f4440d1f622068f9110347b8881a3d4440d1e622068f111034778881a3b4440d1d622068e911034738881a394440d1c622068e1110346f8881a374440d1b622068d9110346b8881a354440d1a622068d111034678881a334440d19622068c911034638881a314450d18622068c1110345f8921a29c490d108248686212434250901a0e0480d052240681f10c340c08a19848440cc1c1c0660c0e4330586a19828460c80e1d86405 (by decide +kernel))
  · exact certify 53 1887 (by decide +kernel)
      (piece 53 1887 636000000 94 0x3c0d6041e86b010f4358007a1abfc3d0d5fc1e86afd0f4357e07a1abec3d0d5f41e86af90f4357c07a1abdc3d0d5ec1e86af50f4357a07a1abcc3d0d5e41e86af10f4357807a1abbc3d0d5dc1e86aed0f4357607a1abac3d0d5d41e86ae90f4357407a1ab9c3d0d5cc1e86ae50f4357207a1ab8c3d0d5c41e86ae10f4357007a1ab7c3d0d5bc1e86add0f4356e07a1ab6c3d0d5b41e86ad90f4356c07a1ab5c3d0d5ac1e86ad50f4356a07a1ab4c3d0d5a41e86ad10f4356807a1ab3c3d0d59c1e86acd0f4356607a1ab2c3d0d5941e86ac90f4356407a1ab1c3d0d58c1e86ac50f4356207a1ab0c3d0d5841e86ac10f4356007a1aafc3f0d5761f86aa70fc354a07e1aa103f0d4e81f86a620fc352b87e1a9283f0d4821f06a380f8351887e1a8a43e0d4481f86a1f0fc350d8761a8603c0d42e1f068120f4340807a1a034380d0181d0680b0f03304874198203b0cc0c1c86605 (by decide +kernel))
  · exact certify 54 1924 (by decide +kernel)
      (piece 54 1924 648000000 91 0x7a1b4083e0da021f06d000f8367f87c1b3f83e0d9fa1f06cfc0f8367d87c1b3e83e0d9f21f06cf80f8367b87c1b3d83e0d9ea1f06cf40f8367987c1b3c83e0d9e21f06cf00f8367787c1b3b83e0d9da1f06cec0f8367587c1b3a83e0d9d21f06ce80f8367387c1b3983e0d9ca1f06ce40f8367187c1b3883e0d9c21f06ce00f8366f87c1b3783e0d9ba1f06cdc0f8366d87c1b3683e0d9b21f06cd80f8366b87c1b3583e0d9aa1f06cd40f8366987c1b3483e0d9a21f06cd00f8366787c1b3383e0d99a1f06ccc0f8366587c1b3283e0d9921f06cc80f8366387c1b3183e0d98a1f06cc40f8366187c1b3083e0d9821f06cc00f8365f8841b2dc410d9422086c8e108363d8841b19c420d8b02086c49108361f0801b0dc420d85c2106c27108360f8821b068420d82e1f86a120f8350807c1a834390d4181d86a0b0f438048801a0203c0d00c1d06805 (by decide +kernel))
  · exact certify 55 1924 (by decide +kernel)
      (piece 55 1924 660000000 49 0x2386f01120377f8901bbf4480ddf62406ef9120377b8901bbd4480dde62406ef112037778901bbb4480ddd62406ee912037738901bb94480ddc62406ee1120376f8901bb74480ddb62406ed9120376b8901bb54480dda62406ed112037678901bb34480dd962406ec912037638901bb14480dd862406ec1120375f8941bab04a0dd1a2506e6f128372b0941b908490dc682486e28128370f0881b860490d8242186c0f100360608a1a824420d40e1f06805 (by decide +kernel))
  · exact certify 56 1961 (by decide +kernel)
      (piece 56 1961 672000000 52 0x12038808921c3fc490e1fa24870fb124387c8921c3dc490e1ea24870f312438788921c3bc490e1da24870eb12438748921c39c490e1ca24870e312438708921c37c490e1ba24870db124386c8921c35c490e1aa24870d312438688921c33c490e19a24870cb12438648941c31c490e18a25070c312438608921c2fc4b0e15a250708e12c38398941c1684a0e08c248703812838160921c0884a0e0342386e1612437080821b8343b0dc1823082090e437058801c024490d80c1e06a05 (by decide +kernel))
  · exact certify 57 1998 (by decide +kernel)
      (piece 57 1998 684000000 50 0x4a0e60225872ff12c397e8961cbec4b0e5f225872f712c397a8961cbcc4b0e5e225872ef12c39768961cbac4b0e5d225872e712c39728961cb8c4b0e5c225872df12c396e8961cb6c4b0e5b225872d712c396a8961cb4c4b0e5a225872cf12c39668961cb2c4b0e59225872c712c39628961cb0c4b0e58225872bf13039570981ca384c0e4e6258725a12c39230941c8e04c0e4582507223130390d0921c054490e020210700d0f0380608e1d824490dc0e2006c05 (by decide +kernel))
  · exact certify 58 1566 (by decide +kernel)
      (piece 58 1566 696000000 51 0x961d4044c0e9fe26074fd1303a7d8981d3e44c0e9ee26074f51303a798981d3c44c0e9de26074ed1303a758981d3a44c0e9ce26074e51303a718981d3844c0e9be26074dd1303a6d8981d3644c0e9ae26074d51303a698981d3444c0e99e26074cd1303a658981d3244c0e98e26074c51303a618981d3044c0e97e27074ad1343a4709c1d1c84e0e8b227074441383a1b09c1d0a04c0e83e2587418130390908c1c83c400e41a1e8720c124380488c1c01c420dc0a2386c03 (by decide +kernel))
  · exact certify 59 2072 (by decide +kernel)
      (piece 59 2072 708000000 94 0x430ee0422077011103b800881dbfc440edfc22076fd1103b7e0881dbec440edf422076f91103b7c0881dbdc440edec22076f51103b7a0881dbcc440ede422076f11103b780881dbbc440eddc22076ed1103b760881dbac440edd422076e91103b740881db9c440edcc22076e51103b720881db8c440edc422076e11103b700881db7c440edbc22076dd1103b6e0881db6c440edb422076d91103b6c0881db5c440edac22076d51103b6a0881db4c440eda422076d11103b680881db3c440ed9c22076cd1103b660881db2c440ed9422076c91103b640881db1c440ed8c22076c51103b620881db0c440ed8422076c11103b600881dafc460ed7623076a71183b4a08c1da10460ecea23076631183b2c08a1d92c460ec8423076391183b1888c1d8a4450ec48230761f1183b0d8821d860450e82c21074121103a080841d038400e818210720a10039048821c820420e40c2007005 (by decide +kernel))
  · exact certify 60 1624 (by decide +kernel)
      (piece 60 1624 720000000 51 0x9c1e4044e0f1fe27078fd1383c7d89c1e3e44e0f1ee27078f51383c7989c1e3c44e0f1de27078ed1383c7589c1e3a44e0f1ce27078e51383c7189c1e3844e0f1be27078dd13c3c6d89e1e3644e0f1ae27078d513c3c6989e1e3444f0f19e27878cd13c3c6589e1e3244f0f18e27878c513c3c6189e1e3044f0f17e28078ae1403c470a01e1cc4f0f0b427878461383c1c0a01e0b04f0f044270781b1383b0a89a1d840450ec1a2387c0a1383a040861d018410e40a2487003 (by decide +kernel))
  · exact certify 61 2146 (by decide +kernel)
      (piece 61 2146 732000000 95 0x8a1ec08460f6022307b001183d7f88c1ebf8460f5fa2307afc1183d7d88c1ebe8460f5f22307af81183d7b88c1ebd8460f5ea2307af41183d7988c1ebc8460f5e22307af01183d7788c1ebb8460f5da2307aec1183d7588c1eba8460f5d22307ae81183d7388c1eb98460f5ca2307ae41183d7188c1eb88460f5c22307ae01183d6f88c1eb78460f5ba2307adc1183d6d88c1eb68460f5b22307ad81183d6b88c1eb58460f5aa2307ad41183d6988c1eb48460f5a22307ad01183d6788c1eb38460f59a2307acc1183d6588c1eb28460f5922307ac81183d6388c1eb18460f58a2307ac41183d6188c1eb08460f5822307ac01183d5f8901eaec480f5522407a9611c3d448901e9e0480f4d02407a5b1203d278901e914470f4782407a351203d1688c1e8a0480f4442307a1e1183d0d0841e860450f02e23078121083c088881e03c430f01a230760b1103b048861d820440e80c2087405 (by decide +kernel))
  · exact certify 62 1682 (by decide +kernel)
      (piece 62 1682 744000000 92 0x1183e8108e1f404470fa002387cff11c3e7f08e1f3f4470f9f82387cfb11c3e7d08e1f3e4470f9f02387cf711c3e7b08e1f3d4470f9e82387cf311c3e7908e1f3c4470f9e02387cef11c3e7708e1f3b4470f9d82387ceb11c3e7508e1f3a4470f9d02387ce711c3e7308e1f394470f9c82387ce311c3e7108e1f384470f9c02387cdf11c3e6f08e1f374470f9b82387cdb11c3e6d08e1f364470f9b02387cd711c3e6b08e1f354470f9a82387cd311c3e6908e1f344470f9a02387ccf11c3e6708e1f334470f9982387ccb11c3e6508e1f324470f9902387cc711c3e6308e1f314470f9882407cc311c3e6108e1f304470f9802387cbf1303e5b0981f27c4c0f9162607c771303e310981f1504b0f88c2587c3c1303e198981f0a4490f8482607c1e12c3e0c8961e8584b0f4222287a0f10c3d070922002c4a0f01222078081143b030841d814470e8081f07403 (by decide +kernel))
  · exact certify 63 1827 (by decide +kernel)
      (piece 63 1827 756000000 92 0x11c3f810901fc04480fe002407eff1203f7f0901fbf4480fdf82407efb1203f7d0901fbe4480fdf02407ef71203f7b0901fbd4480fde82407ef31203f790901fbc4480fde02407eef1203f770901fbb4480fdd82407eeb1203f750901fba4480fdd02407ee71203f730901fb94480fdc82407ee31203f710901fb84480fdc02407edf1203f6f0901fb74480fdb82407edb1203f6d0901fb64480fdb02407ed71203f6b0901fb54480fda82407ed31203f690901fb44480fda02407ecf1203f670901fb34480fd982407ecb1203f650901fb24490fd902407ec71203f630901fb14480fd882487ec3120446109c1fb04480fd802407ebf13c3f5909e1fa684f0fd082787e6f1343f2e09e1f9304f0fc7c2787e341343f158981f8904d0fc3c2707c181383e098981f040470f81c2587a0b11c3d0488a1e820460f00c218780512043020902100c3e0ec082007e03 (by decide +kernel))
  · exact certify 64 1740 (by decide +kernel)
      (piece 64 1740 768000000 95 0x922040849102022488100124407f892203f849101fa24880fc124407d892203e849101f224880f8124407b892203d849101ea24880f41244079892203c849101e224880f01244077892203b849101da24880ec1244075892203a849101d224880e812440738922039849101ca24880e412440718922038849101c224880e0124406f8922037849101ba24880dc124406d8922036849101b224880d8124406b8922035849101aa24880d412440698922034849101a224880d0128406789220338491019a24880cc1284065894203284a1019225080c81284063894203184a1018a25080c41284061892203084a1018225080c0128405f898202ec4c1014e2688093134404109a201c44d100be2608054134402389a200f44d1006a260802d134401389a200804d100362387e1812c3f0a8981f844470fc1e2287e0e1043f068942002c4a0f8122307c081203d030881e814490f0082087803 (by decide +kernel))
  · exact certify 65 1827 (by decide +kernel)
      (piece 65 1827 780000000 55 0xa820c0455105fe2a882fd154417d8aa20be455105ee2a882f515441798aa20bc455105de2a882ed15441758aa20ba455105ce2a882e515441718aa20b8455105be2a882dd154416d8aa20b6455105ae2a882d515441698aa20b44551059e2a882cd15441658aa20b24551058e2a882c515841618aa20b04551057e2b882ae15c41470ae209cc56104b42a88247154411c0ac208b054104462b0821a150400a89a20044491001e298940b1344b050a81f8244e1040e2287c0614843020902180c3f0f4082107e03 (by decide +kernel))
  · exact certify 66 1885 (by decide +kernel)
      (piece 66 1885 792000000 92 0x12c4281098214044c10a0026084ff130427f098213f44c109f826084fb130427d098213e44c109f026084f7130427b098213d44c109e826084f31304279098213c44c109e026084ef1304277098213b44c109d826084eb1304275098213a44c109d026084e71304273098213944c109c826084e31304271098213844c109c026084df130426f098213744c109b826084db130426d098213644c109b026084d7130426b098213544c109a826084d31304269098213444c109a026084cf1304267098213344c1099826084cb1304265098213244c1099026084c71304263098213144c1098826084c31304261098213044c1098026084bf144425b0a22127c5010916288847714442310a221150501088c280843c14442198a2210a44e10848288841e140410c8a0208544f10422250820f11c410709c2002c4a1001224880081283f0308c1f8144c0f8082188203 (by decide +kernel))
  · exact certify 67 1827 (by decide +kernel)
      (piece 67 1827 804000000 51 0xae21c045810dfe2c086fd160437d8b021be45810dee2c086f516043798b021bc45810dde2c086ed16043758b021ba45810dce2c086e516043718b021b845810dbe2c086dd160436d8b021b645810dae2c086d516043698b021b445810d9e2c086cd16043658b021b245810d8e2c086c516043618b021b045810d7e2d086ad16443470b4219c85a10cb22d08644168431b0b4218a05710c3e2a0841915842098a221040521041829882091444003888200185510c082407e03 (by decide +kernel))
  · exact certify 68 1856 (by decide +kernel)
      (piece 68 1856 816000000 51 0xb02240459111fe2c888fd164447d8b2223e459111ee2c888f516444798b2223c459111de2c888ed16444758b2223a459111ce2c888e516444718b22238459111be2c888dd164446d8b22236459111ae2c888d516444698b222344591119e2c888cd16444658b222324591118e2c888c516444618b222304591117e2d888ae16c44470b6221cc5a110b42d08846160441c0b4220b059110442c8861a154430b0a62184459118182c88409148410388a2081856128082808003 (by decide +kernel))
  · exact certify 69 2706 (by decide +kernel)
      (piece 69 2706 828000000 94 0x4e116042788b0113c458009e22bfc4f115fc2788afd13c457e09e22bec4f115f42788af913c457c09e22bdc4f115ec2788af513c457a09e22bcc4f115e42788af113c457809e22bbc4f115dc2788aed13c457609e22bac4f115d42788ae913c457409e22b9c4f115cc2788ae513c457209e22b8c4f115c42788ae113c457009e22b7c4f115bc2788add13c456e09e22b6c4f115b42788ad913c456c09e22b5c4f115ac2788ad513c456a09e22b4c4f115a42788ad113c456809e22b3c4f1159c2788acd13c456609e22b2c4f115942788ac913c456409e22b1c4f1158c2788ac513c45620a022b0c4f115842788ac113c456009e22afc51115762908aa714c45498a622a0853114e22988a5f148452a0a62291c531147a2988a3514845168a62289c53114402708a1c13c440c8a4220584d11024280881012044078a226830471101c258860c1344305096218244c10c102688406 (by decide +kernel))
  · exact certify 70 1748 (by decide +kernel)
      (piece 70 1748 840000000 52 0x16846808b6233fc5b119fa2d88cfb16c467c8b6233dc5b119ea2d88cf316c46788b6233bc5b119da2d88ceb16c46748b62339c5b119ca2d88ce316c46708b62337c5b119ba2e08cdb170466c8b62335c5b119aa2e08cd317046688b82333c5c1199a2e08ccb17046648b82331c5c1198a2e08cc317046608b8232fc621194e3188c8418846310c62312460118703088c29180460f8b4228605b114242888a1017844058b2218204d10c0c2f8bc0316045020ba2b00845108062a09802 (by decide +kernel))
  · exact certify 71 2788 (by decide +kernel)
      (piece 71 2788 852000000 93 0x2808f0214447808a223c005111dfe2888efe144477e8a223bf05111df62888efa144477c8a223be05111dee2888ef6144477a8a223bd05111de62888ef214447788a223bc05111dde2888eee14447768a223bb05111dd62888eea14447748a223ba05111dce2888ee614447728a223b905111dc62888ee214447708a223b805111dbe2888ede144476e8a223b705111db62888eda144476c8a223b605111dae2888ed6144476a8a223b505111da62888ed214447688a223b405111d9e2888ece14447668a223b305211d962908eca14847648a423b205211d8e2908ec614847628a423b105211d862888ec214847608a423b005211d7e2a08ebb15047538a823a545411d0c2a08e7515047318a8239605311c962a08e42150471c8a8238c45411c522988e24150470f89c2387051118322908c17148460909a230444c118202908a0d14445058a0228244e110102708806 (by decide +kernel))
  · exact certify 72 2829 (by decide +kernel)
      (piece 72 2829 864000000 96 0x14848810a624404531220029890ff14c487f0a6243f453121f829890fb14c487d0a6243e453121f029890f714c487b0a6243d453121e829890f314c48790a6243c453121e029890ef14c48770a6243b453121d829890eb14c48750a6243a453121d029890e714c48730a62439453121c829890e314c48710a62438453121c029890df14c486f0a62437453121b829890db14c486d0a62436453121b029890d714c486b0a62435453121a829890d314c48690a62434453121a029890cf14c48670a624334531219829890cb14c48650a624324531219029890c714c48630a624314531218829890c314c48610a624304531218029890bf154485d8aa242a0551212a2a89087154483b0aa2419454120b42a8904e15448220a6240f0551206a2a8902d14848140aa24088531203c2988e1a134470c0a6238585011c242708e1113447080a6250344f118182808c0a138460489e228204c1140e2488a06 (by decide +kernel))
  · exact certify 73 2870 (by decide +kernel)
      (piece 73 2870 876000000 96 0x14c49810a824c0454126002a092ff150497f0a824bf454125f82a092fb150497d0a824be454125f02a092f7150497b0a824bd454125e82a092f315049790a824bc454125e02a092ef15049770a824bb454125d82a092eb15049750a824ba454125d02a092e715049730a824b9454125c82a092e315049710a824b8454125c02a092df150496f0a824b7454125b82a092db150496d0a824b6454125b02a092d7150496b0a824b5454125a82a092d315049690a824b4454125a02a092cf15049670a824b3454125982a092cb15049650a824b2454125902a092c715049630a824b1454125882a092c315049610a824b0454125802a092bf158495d8ac24aa4561252c2a89289158493c0ac249a454124b82b0925115449230ac248f4541246e2b0922f14c49148ac24890561243e280921c150480c8a82405c5412024278901113848080a4238384e11c182888e0a14047048a2230204d1180e2508c06 (by decide +kernel))
  · exact certify 74 2001 (by decide +kernel)
      (piece 74 2001 888000000 95 0xa8254085512a022a895001544a7f8aa253f855129fa2a894fc1544a7d8aa253e855129f22a894f81544a7b8aa253d855129ea2a894f41544a798aa253c855129e22a894f01544a778aa253b855129da2a894ec1544a758aa253a855129d22a894e81544a738aa2539855129ca2a894e41544a718aa2538855129c22a894e01544a6f8aa2537855129ba2a894dc1544a6d8aa2536855129b22a894d81544a6b8aa2535855129aa2a894d41544a698aa2534855129a22a894d01544a678aa25338551299a2a894cc1544a658aa2532855129922a894c81544a638aa25318551298a2a894c41544a618aa2530855129822a894c01544a5f8ae252ec581294e2c894931644a410b2251c459128be2b894541644a238b2250f4591286c2c0942d1644a138b22508053124382b0921815c490a8a224848501242227892101584a068ae2402c53120122908e0813847038a62301454118082588a03 (by decide +kernel))
  · exact certify 75 2030 (by decide +kernel)
      (piece 75 2030 900000000 51 0xc225c046212dfe31096fd1884b7d8c425be46212dee31096f51884b798c425bc46212dde31096ed1884b758c425ba46212dce31096e51884b718c425b846212dbe31096dd1884b6d8c425b646212dae31096d51884b698c425b446212d9e31096cd1884b658c425b246212d8e31096c518c4b618c425b046212d7e34896a71a84b420d2259886a12c9233896381a04b148ce2587c61128302f0941319c49070ca2482453120102e09e05194620189a238145511c082608c03 (by decide +kernel))
  · exact certify 76 2356 (by decide +kernel)
      (piece 76 2356 912000000 95 0xac2640857132022b8990015c4c7f8ae263f857131fa2b898fc15c4c7d8ae263e857131f22b898f815c4c7b8ae263d857131ea2b898f415c4c798ae263c857131e22b898f015c4c778ae263b857131da2b898ec15c4c758ae263a857131d22b898e815c4c738ae2639857131ca2b898e415c4c718ae2638857131c22b898e015c4c6f8ae2637857131ba2b898dc15c4c6d8ae2636857131b22b898d815c4c6b8ae2635857131aa2b898d415c4c698ae2634857131a22b898d015c4c678ae26338571319a2b898cc15c4c658ae2632857131922b898c815c4c638ae26318571318a2b898c41604c618ae2630857131822b898c015c4c5f8b4262ec5a1314e2d8989316c4c410b6261c85b130c02d898541684c240b4260f85b1306e2c8982f16c4c140b426088571303c2c0961a1444b0c0b4258545312c2429096111444b080b02503457134162c8940915049040a02481c551200a2b09804 (by decide +kernel))
  · exact certify 77 2923 (by decide +kernel)
      (piece 77 2923 924000000 88 0x15c4d810b026c0458136002c09aff1604d7f0b026bf458135f82c09afb1604d7d0b026be458135f02c09af71604d7b0b026bd458135e82c09af31604d790b026bc458135e02c09aef1604d770b026bb458135d82c09aeb1604d750b026ba458135d02c09ae71604d730b026b9458135c82c09ae31604d710b026b8458135c02c09adf1604d6f0b026b7458135b82c09adb1604d6d0b026b6458135b02c09ad71604d6b0b026b5458135a82c09ad31604d690b026b4458135a02c09acf1604d670b026b3458135982c09acb1604d650b026b2459135902c09ac71604d630b026b1458135882c89ac31604d610b026b0458135802c09abf1844d590c226a6861135043089a6c1804d2d0c026924601347a3089a321744d148c0268885d130382d098181804c098ae260445d13c1c2f8960b15c4b048aa25020511280e2b09e05 (by decide +kernel))
  · exact certify 78 2738 (by decide +kernel)
      (piece 78 2738 936000000 91 0xb0274085913a022c89d001644e7f8b2273f859139fa2c89cfc1644e7d8b2273e859139f22c89cf81644e7b8b2273d859139ea2c89cf41644e798b2273c859139e22c89cf01644e778b2273b859139da2c89cec1644e758b2273a859139d22c89ce81644e738b22739859139ca2c89ce41644e718b22738859139c22c89ce01644e6f8b22737859139ba2c89cdc1644e6d8b22736859139b22c89cd81644e6b8b22735859139aa2c89cd41644e698b22734859139a22c89cd01644e678b227338591399a2c89ccc1684e658b2273285a139922d09cc81684e638b4273185a1398a2c89cc41684e618b2273085a139822d09cc01684e5f8c0272d4601393c3009c8a17c4e3b0c0271845e138a82f89c461784e1e0c0270c85f138522e09c2417c4d0f0ba268645f1342a2a89a121504d088bc2883859130182b8980a1544c048ac258205212c0e2c09405 (by decide +kernel))
  · exact certify 79 3948 (by decide +kernel)
      (piece 79 3948 948000000 93 0x2c89f0216c4f808b627c005b13dfe2d89efe16c4f7e8b627bf05b13df62d89efa16c4f7c8b627be05b13dee2d89ef616c4f7a8b627bd05b13de62d89ef216c4f788b627bc05b13dde2d89eee16c4f768b627bb05b13dd62d89eea16c4f748b627ba05b13dce2d89ee616c4f728b627b905b13dc62d89ee216c4f708b627b805b13dbe2d89ede16c4f6e8b627b705b13db62d89eda16c4f6c8b627b605b13dae2d89ed616c4f6a8b627b505b13da62d89ed216c4f688b627b405b13d9e2d89ece16c4f668b627b305b13d962d89eca16c4f648b627b205b13d8e2d89ec616c4f628b627b105b13d862d89ec216c4f608b627b005b13d7e2e89ebb1744f548ba27a585c13d122e89e781744f348b6279705d13ca22e09e4616c4f1f0b4278e05d13c622e09e2a1744f128b82788059138382e09c1816c4e0b0b02704856138222c09a0f16c4d060aa2682c59130122b0a808 (by decide +kernel))
  · exact certify 80 4452 (by decide +kernel)
      (piece 80 4452 960000000 93 0x2d8a10217050808b8284005c141fe2e0a0fe170507e8b8283f05c141f62e0a0fa170507c8b8283e05c141ee2e0a0f6170507a8b8283d05c141e62e0a0f217050788b8283c05c141de2e0a0ee17050768b8283b05c141d62e0a0ea17050748b8283a05c141ce2e0a0e617050728b8283905c141c62e0a0e217050708b8283805c141be2e0a0de170506e8b8283705c141b62e0a0da170506c8b8283605c141ae2e0a0d6170506a8b8283505c141a62e0a0d217050688b8283405c1419e2e0a0ce17050668b8283305c141962e0a0ca17050648b8283205c1418e2e0a0c617050628b8283105c141862e0a0c217050608b8283005c1417e2f0a0bb17850548bc282585d141122f0a07817850348b8281705e140a22e8a046170501f0b6280e05e140622e8a02a17450130b8280845d13c382d09e191704f0b8ba278485713c222c8a40f1704e068b62702c51138142b8a809 (by decide +kernel))
  · exact certify 81 4293 (by decide +kernel)
      (piece 81 4293 972000000 86 0x5c146042e8a30117451800ba28bfc5d145fc2e8a2fd174517e0ba28bec5d145f42e8a2f9174517c0ba28bdc5d145ec2e8a2f5174517a0ba28bcc5d145e42e8a2f117451780ba28bbc5d145dc2e8a2ed17451760ba28bac5d145d42e8a2e917451740ba28b9c5d145cc2e8a2e517451720ba28b8c5d145c42e8a2e117451700ba28b7c5d145bc2e8a2dd174516e0ba28b6c5d145b42e8a2d9174516c0ba28b5c5d145ac2e8a2d5174516a0ba28b4c5d145a42e8a2d117451680ba28b3c5d1459c2e8a2cd17451660ba28b2c5d145942e8a2c917451640ba28b1c5d1458c2e8a2c517451620ba28b0c5d145842e8a2c117451600ba28afc6614564330a29a19851418cc289b465144b4328a249194511e8ca288cc6314452328a222188500e0bc2806063140282a8a01218c57078c2278346013c142c0a209 (by decide +kernel))
  · exact certify 82 2997 (by decide +kernel)
      (piece 82 2997 984000000 50 0x6a14a02358a4ff1ac527e8d6293ec6b149f2358a4f71ac527a8d6293cc6b149e2358a4ef1ac52768d6293ac6b149d2358a4e71ac52728d62938c6b149c2358a4df1ac526e8d62936c6b149b2358a4d71ac526a8d62934c6b149a2358a4cf1ac52668d62932c6b14992358a4c71ac52628d82930c6b14982358a4bf1b852568d8292386e148e4370a4591b452228d8290dc6c14852370a4201a4510c8c8288545a14424320a40f18450060cc27824671380c2b8a205 (by decide +kernel))
  · exact certify 83 4717 (by decide +kernel)
      (piece 83 4717 996000000 92 0x17853810be29c045f14e002f8a6ff17c537f0be29bf45f14df82f8a6fb17c537d0be29be45f14df02f8a6f717c537b0be29bd45f14de82f8a6f317c53790be29bc45f14de02f8a6ef17c53770be29bb45f14dd82f8a6eb17c53750be29ba45f14dd02f8a6e717c53730be29b945f14dc82f8a6e317c53710be29b845f14dc02f8a6df17c536f0be29b745f14db82f8a6db17c536d0be29b645f14db02f8a6d717c536b0be29b545f14da82f8a6d317c53690be29b445f14da02f8a6cf17c53670be29b345f14d982f8a6cb17c53650be29b245f14d902f8a6c717c53630be29b145f14d88300a6c317c53610be29b045f14d802f8a6bf188535d8c429aa06214d2a310a687188533b0c4299946014cb6310a64e18853220c0298f06214c6a310a62d17c53140c4298885f1483c2f0a41a164520c0c0290585d14824300a21017451070b2288305c144142d8b209 (by decide +kernel))
  · exact certify 84 2960 (by decide +kernel)
      (piece 84 2960 1008000000 51 0xd82a4046e151fe370a8fd1b8547d8dc2a3e46e151ee370a8f51b854798dc2a3c46e151de370a8ed1b854758dc2a3a46e151ce370a8e51b854718dc2a3846e151be370a8dd1b8546d8dc2a3646e151ae370a8d51b854698dc2a3446e1519e370a8cd1b854658dc2a3246e1758e358a8c61b854620dc2a3086e15180380a8bd1c0544e0de2a2006f150c8370a8511c0541f0de2a0c46915050368a61f1ac530c0c6298546b15820358a40c17852050b828824691780c348a005 (by decide +kernel))
  · exact certify 85 2997 (by decide +kernel)
      (piece 85 2997 1020000000 50 0x6e15602378aaff1bc557e8de2abec6f155f2378aaf71bc557a8de2abcc6f155e2378aaef1bc55768de2abac6f155d2378aae71bc55728de2ab8c6f155c2378aadf1bc556e8de2ab6c6f155b2378aad71bc556a8de2ab4c6f155a2378aacf1bc55668de2ab2c6f15592378aac71bc55628e02ab0c6f15582378aabf1c855568e02aa3872154e4390aa591c455228e02a8dc6e15454380aa211c4540c8ce2a0546d14c20310a60d19053050ba290246a1640c318a205 (by decide +kernel))
  · exact certify 86 3034 (by decide +kernel)
      (piece 86 3034 1032000000 88 0x18456810c62b4046315a00318acff18c567f0c62b3f463159f8318acfb18c567d0c62b3e463159f0318acf718c567b0c62b3d463159e8318acf318c56790c62b3c463159e0318acef18c56770c62b3b463159d8318aceb18c56750c62b3a463159d0318ace718c56730c62b39463159c8318ace318c56710c62b38463159c0318acdf18c566f0c62b37463159b8318acdb18c566d0c62b36463159b0318acd718c566b0c62b35463159a8318acd318c56690c62b34463159a0318accf18c56670c62b3346315998318accb18c56650c62b3246315990318acc718c56630c62b3146315988318acc318c56610c62b3046315980318acbf1b056590d82b2686b15908360ac6f1a4562e0d82b12c6b1587c360ac341ac56148d82b0886815438308aa191a4550a8bc2a848691501e2f0a80d19854050bc29824671480e300a405 (by decide +kernel))
  · exact certify 87 4929 (by decide +kernel)
      (piece 87 4929 1044000000 92 0x18c57810c82bc046415e00320aeff190577f0c82bbf46415df8320aefb190577d0c82bbe46415df0320aef7190577b0c82bbd46415de8320aef319057790c82bbc46415de0320aeef19057770c82bbb46415dd8320aeeb19057750c82bba46415dd0320aee719057730c82bb946415dc8320aee319057710c82bb846415dc0320aedf190576f0c82bb746415db8320aedb190576d0c82bb646415db0320aed7190576b0c82bb546415da8320aed319057690c82bb446415da0320aecf19057670c82bb346415d98320aecb19057650c82bb246415d90320aec719057630c82bb146415d88320aec319057610c82bb046415d80320aebf19c575d8ce2ba9c6815d26340ae821a057390d02b9806815ca8340ae471a0571e8d02b8d86815c5a318ae2819c57110c82b07863158342e8ac18194560b0ba2b04c5a15824328b21017855078ca2a8305e15416310ba09 (by decide +kernel))
  · exact certify 88 3108 (by decide +kernel)
      (piece 88 3108 1056000000 88 0x19058810ca2c4046516200328b0ff194587f0ca2c3f465161f8328b0fb194587d0ca2c3e465161f0328b0f7194587b0ca2c3d465161e8328b0f319458790ca2c3c465161e0328b0ef19458770ca2c3b465161d8328b0eb19458750ca2c3a465161d0328b0e719458730ca2c39465161c8328b0e319458710ca2c38465161c0328b0df194586f0ca2c37465161b8328b0db194586d0ca2c36465161b0328b0d7194586b0ca2c35465161a8328b0d319458690ca2c34465161a0328b0cf19458670ca2c3346516198328b0cb19458650ca2c3246516190328b0c719458630ca2c3146516188328b0c319458610ca2c3046516180328b0bf1bc58590de2c2646f16104378b06c1b4582d0dc2c1246e1607a378b0321ac58148dc2c0886a15c38338ae181a0570a8ba2b84c6a15820358ac0c18855050be2a824691500e310a805 (by decide +kernel))
  · exact certify 89 3330 (by decide +kernel)
      (piece 89 3330 1068000000 87 0xca2cc086616602330b300198597f8cc2cbf866165fa330b2fc198597d8cc2cbe866165f2330b2f8198597b8cc2cbd866165ea330b2f419859798cc2cbc866165e2330b2f019859778cc2cbb866165da330b2ec19859758cc2cba866165d2330b2e819859738cc2cb9866165ca330b2e419859718cc2cb8866165c2330b2e0198596f8cc2cb7866165ba330b2dc198596d8cc2cb6866165b2330b2d8198596b8cc2cb5866165aa330b2d419859698cc2cb4866165a2330b2d019859678cc2cb38661659a330b2cc19859658cc2cb286616592330b2c819859638cc2cb18661658a330b2c419c59618cc2cb086616582330b2c0198595f8e02cac87016534380b2831c059368de2c9686f16492378b23d1c059190d82c8a46f16044348b01d1a4580c0ce2c0586c15c22370ae0d1a456050c02b0246a16c0e350b405 (by decide +kernel))
  · exact certify 90 3526 (by decide +kernel)
      (piece 90 3526 1080000000 90 0x6616a04338b50119c5a800ce2d3fc67169fc338b4fd19c5a7e0ce2d3ec67169f4338b4f919c5a7c0ce2d3dc67169ec338b4f519c5a7a0ce2d3cc67169e4338b4f119c5a780ce2d3bc67169dc338b4ed19c5a760ce2d3ac67169d4338b4e919c5a740ce2d39c67169cc338b4e519c5a720ce2d38c67169c4338b4e119c5a700ce2d37c67169bc338b4dd19c5a6e0ce2d36c67169b4338b4d919c5a6c0ce2d35c67169ac338b4d519c5a6a0ce2d34c67169a4338b4d119c5a680ce2d33c671699c338b4cd19c5a660ce2d32c6716994338b4c919c5a640ce2d31c671698c338b4c519c5a620d02d30c6716984338b4c119c5a600ce2d2fc7116964388b49a1c05a420e22d1bc6e168b8388b44b1c05a1f0e02d0d47016854358b4241b8590f0de2c860681642c368b8111a058078d02c0306415c14308ae091b05e038c62f8186a1800a2b8ac06 (by decide +kernel))
  · exact certify 91 3219 (by decide +kernel)
      (piece 91 3219 1092000000 52 0x1d45b808ee2dbfc7716dfa3b8b6fb1dc5b7c8ee2dbdc7716dea3b8b6f31dc5b788ee2dbbc7716dda3b8b6eb1dc5b748ee2db9c7716dca3b8b6e31dc5b708ee2db7c7716dba3b8b6db1dc5b6c8ee2db5c7716daa3b8b6d31dc5b688ee2db3c7716d9a3b8b6cb1dc5b648ee2db1c7716d8a3c0b6c31dc5b608ee2dafc7f16d4e400b6842005b311002d9247d16c703f0b6291f45a0f8e82d060691682c3b8b2101bc59060c42c02c66184123c0d0071b857030c22f014781c4062c8ae05 (by decide +kernel))
  · exact certify 92 3219 (by decide +kernel)
      (piece 92 3219 1104000000 88 0x1a05c810d22e4046917200348b8ff1a45c7f0d22e3f469171f8348b8fb1a45c7d0d22e3e469171f0348b8f71a45c7b0d22e3d469171e8348b8f31a45c790d22e3c469171e0348b8ef1a45c770d22e3b469171d8348b8eb1a45c750d22e3a469171d0348b8e71a45c730d22e39469171c8348b8e31a45c710d22e38469171c0348b8df1a45c6f0d22e37469171b8348b8db1a45c6d0d22e36469171b0348b8d71a45c6b0d22e35469171a8348b8d31a45c690d22e34469171a0348b8cf1a45c670d22e3346917198350b8cb1a45c650d42e3246a17190348b8c71a45c630d42e3146917188350b8c31a45c610d42e3046a17180350b8bf1d05c590e82e26474171043a0b86c1c85c2d0e62e124731707a3a0b8321bc5c148e62d8886e16c38358b6181ac5b0b0e02e044711681c360b20b17459050c82c8246e1600e338ae05 (by decide +kernel))
  · exact certify 93 2523 (by decide +kernel)
      (piece 93 2523 1116000000 91 0xd22ec086b17602358bb001ac5d7f8d62ebf86b175fa358bafc1ac5d7d8d62ebe86b175f2358baf81ac5d7b8d62ebd86b175ea358baf41ac5d798d62ebc86b175e2358baf01ac5d778d62ebb86b175da358baec1ac5d758d62eba86b175d2358bae81ac5d738d62eb986b175ca358bae41ac5d718d62eb886b175c2358bae01ac5d6f8d62eb786b175ba358badc1ac5d6d8d62eb686b175b2358bad81ac5d6b8d62eb586b175aa358bad41ac5d698d62eb486b175a2358bad01ac5d678d62eb386b1759a358bacc1ac5d658d62eb286b17592358bac81ac5d638d62eb186b1758a358bac41ac5d618d62eb086b17582358bac01ac5d5f8ea2eac875175343a8ba831d45d368e82e96874174923a0ba3d1d45d190e22e8a47417044378b81c1b05c0c0d02e05c6517028398b6101ac5b068dc2d0286516812378b60718059030c62c0146a15c082e8ae03 (by decide +kernel))
  · exact certify 94 2726 (by decide +kernel)
      (piece 94 2726 1128000000 99 0xd42f4086c17a02360bd001b05e7f8d82f3f86c179fa360bcfc1b05e7d8d82f3e86c179f2360bcf81b05e7b8d82f3d86c179ea360bcf41b05e798d82f3c86c179e2360bcf01b05e778d82f3b86c179da360bcec1b05e758d82f3a86c179d2360bce81b05e738d82f3986c179ca360bce41b05e718d82f3886c179c2360bce01b05e6f8d82f3786c179ba360bcdc1b05e6d8d82f3686c179b2360bcd81b05e6b8d82f3586c179aa360bcd41b05e698d82f3486c179a2360bcd01b05e678d82f3386c1799a360bccc1b05e658d82f3286c17992360bcc81b05e638d82f3186c1798a360bcc41b05e618d82f3086c17982360bcc01b05e5f8e62f2dc7317940398bc8b1cc5e3b8e42f18c73178aa398bc471c85e1e0e62f0cc7317852370bc241bc5d0f8de2e8686517430348ba1718c5d0a8c62e84c6a17022388b80e1bc5b058be2d8286616c12338b40818c5d038c42f8185b1680e348ca051705a030c82c8146b19008358bc03 (by decide +kernel))
  · exact certify 95 2507 (by decide +kernel)
      (piece 95 2507 1140000000 51 0xf62fc047c17dfe3e0befd1f05f7d8f82fbe47c17dee3e0bef51f05f798f82fbc47c17dde3e0beed1f05f758f82fba47c17dce3e0bee51f05f718f82fb847c17dbe3e0bedd1f05f6d8f82fb647c17dae3e0bed51f05f698f82fb447c17d9e3e0becd1f05f658f82fb247c17d8e3e0bec51f45f618f82fb047c17d7e420bea72185f4210a2f9888617c92410be382005f158fc2f0847d17832368bc172005d080da2e83470170143a0c6081c85b030ca3101475170083e0da02 (by decide +kernel))
  · exact certify 96 2726 (by decide +kernel)
      (piece 96 2726 1152000000 93 0x368c1021b860808dc304006e181fe370c0fe1b8607e8dc303f06e181f6370c0fa1b8607c8dc303e06e181ee370c0f61b8607a8dc303d06e181e6370c0f21b860788dc303c06e181de370c0ee1b860768dc303b06e181d6370c0ea1b860748dc303a06e181ce370c0e61b860728dc303906e181c6370c0e21b860708dc303806e181be370c0de1b8606e8dc303706e181b6370c0da1b8606c8dc303606e181ae370c0d61b8606a8dc303506e181a6370c0d21b860688dc303406e1819e370c0ce1b860668dc303306e18196370c0ca1b860648dc303206e1818e370c0c61b860628dc303106f18186370c0c21b860608dc303006e1817e3c8c0b21e4604d0f23020879180d83b8c05a1e060248e8300f879180683c0c0291dc5f118e82f8707017c30358be171945f0a8e6330446e19c203b0bc0e19c5e060d62e8287517010328b8071845c030cc2d8146d19008358bc03 (by decide +kernel))
  · exact certify 97 2553 (by decide +kernel)
      (piece 97 2553 1164000000 51 0xfa30c047f185fe3f8c2fd1fc617d8fe30be47f185ee3f8c2f51fc61798fe30bc47f185de3f8c2ed1fc61758fe30ba47f185ce3f8c2e51fc61718fe30b847f185be3f8c2dd1fc616d8fe30b647f185ae3f8c2d51fc61698fe30b447f1859e3f8c2cd1fc61658fe30b247f1858e3f8c2c51fc61618fe30b047f1857e438c2a7220614210e3098c8618496438c239220611490a3007c7c180303f0be121fc5f070e42f02c7a18c10368ba0720479020cc2e0146e16c083d8de02 (by decide +kernel))
  · exact certify 98 2576 (by decide +kernel)
      (piece 98 2576 1176000000 55 0xfc3140480189fe400c4fd200627d900313e480189ee400c4f52006279900313c480189de400c4ed2006275900313a480189ce400c4e520062719003138480189be400c4dd200626d9003136480189ae400c4d5200626990031344801899e400c4cd200626590031324801898e400c4c5204626190031304801897e418c4ae2086247106311cc81188b4408c4461fc621c104310b080184443e8c21b1ac610c0fe320487b1801e390c00c1b85f050f02f020671780e318bc061a462028ea320106b178063b8e002 (by decide +kernel))
  · exact certify 99 2599 (by decide +kernel)
      (piece 99 2599 1188000000 56 0x200638090231bfc8118dfa408c6fb204637c90231bdc8118dea408c6f3204637890231bbc8118dda408c6eb204637490231b9c8118dca408c6e3204637090231b7c8118dba408c6db204636c90231b5c8118daa408c6d3204636890231b3c8118d9a408c6cb204636490431b1c8118d8a410c6c3204636090431afc8418d5c420c68e2106339904319688218c8c408c63820c6316102310888118834350c4182046109102308386a18418378c00a1e469040e63401c6e17c0c3f0f6041a05e028e2318106a174063b0e202 (by decide +kernel))
  · exact certify 100 5687 (by decide +kernel)
      (piece 100 5687 1200000000 49 0x408c901208647f904323f482191f6410c8f9208647b904323d482191e6410c8f12086477904323b482191d6410c8e920864739043239482191c6410c8e1208646f9043237483191b6418c8d9208646b9043235483191a6418c8d120c6467906323348319196418c8c920c6463906323148319186418c8c120c645f90c322b4841911c430c872218642c90a32114831906e420c82920463108fc318686b18c30410c8121ec62078e8308306f184143d0f208 (by decide +kernel))
  · exact certify 101 2645 (by decide +kernel)
      (piece 101 2645 1212000000 56 0x208658090832bfc84195fa420cafb210657c90832bdc84195ea420caf3210657890832bbc84195da420caeb210657490832b9c84195ca420cae3210657090832b7c84195ba420cadb210656c90832b5c84195aa420cad3210656890832b3c841959a420cacb210656490832b1c841958a428cac3210656090832afc871955c430ca8e21c653990a32968851948c418ca382186516108320888319034360c8181f863098fe3183c7518818360c40b20063040da3081c661840c408fa041a460028e63101069178063b8e602 (by decide +kernel))
  · exact certify 102 5781 (by decide +kernel)
      (piece 102 5781 1224000000 49 0x418cd01214667f90a333f485199f6428ccf9214667b90a333d485199e6428ccf1214667790a333b485199d6428cce9214667390a3339485199c6428cce1214666f90a3337485199b6428ccd9214666b90a3335485199a6428ccd1214666790a333348519996428ccc9218666390a333148619986428ccc1214665f910332b8881991c440cc73218662d10c331188319872428cc2d21c651190c328686d19430428c81221469070e6318307118c143e8f608 (by decide +kernel))
  · exact certify 103 4257 (by decide +kernel)
      (piece 103 4257 1236000000 50 0x8519e02430ceff218677e90c33bec8619df2430cef7218677a90c33bcc8619de2430ceef218677690c33bac8619dd2430cee7218677290c33b8c8619dc2430cedf218676e90c33b6c8619db2430ced7218676a90c33b4c8619da2430cecf218676690e33b2c8719d92438cec721c676290e33b0c8719d82438cebf224675711233a388919ce6440ce5a220672310c338e08819c58438cc22218660d0de330608619424438ca0e1bc64060e4320287e1b4103c0c607 (by decide +kernel))
  · exact certify 104 5959 (by decide +kernel)
      (piece 104 5959 1248000000 86 0x761a2043b8d1011dc68800ee343fc771a1fc3b8d0fd1dc687e0ee343ec771a1f43b8d0f91dc687c0ee343dc771a1ec3b8d0f51dc687a0ee343cc771a1e43b8d0f11dc68780ee343bc771a1dc3b8d0ed1dc68760ee343ac771a1d43b8d0e91dc68740ee3439c771a1cc3b8d0e51dc68720ee3438c771a1c43b8d0e11dc68700ee3437c771a1bc3b8d0dd1dc686e0ee3436c771a1b43b8d0d91dc686c0ee3435c771a1ac3b8d0d51dc686a0ee3434c771a1a43b8d0d11dc68680ee3433c771a19c3b8d0cd1dc68660ee3432c771a1943b8d0c91dc68640ee3431c771a18c3b8d0c51dc68620f03430c771a1843b8d0c11dc68600ee342fc831a164418d09a20c6841106341b0811a0b4410d049208681e906340c87e1a052408ce231f8670e0f2338607f1a828388cc121f866078f2328306f19416348ca0a (by decide +kernel))
  · exact certify 105 4305 (by decide +kernel)
      (piece 105 4305 1260000000 50 0x871a602448d2ff224697e91234bec891a5f2448d2f7224697a91234bcc891a5e2448d2ef224697691234bac891a5d2448d2e7224697291234b8c891a5c2448d2df224696e91234b6c891a5b2448d2d7224696a91234b4c891a5a2448d2cf224696691234b2c891a592448d2c7224696291434b0c891a582448d2bf230695711834a388c1a4e6450d25a2286923110348e08b1a458448d022218680d8e4340608919c243c8ce1020066060e23302c85194103a0d206 (by decide +kernel))
  · exact certify 106 4141 (by decide +kernel)
      (piece 106 4141 1272000000 89 0x3c0d5021e46a808f235400791a9fe3c8d4fe1e46a7e8f2353f0791a9f63c8d4fa1e46a7c8f2353e0791a9ee3c8d4f61e46a7a8f2353d0791a9e63c8d4f21e46a788f2353c0791a9de3c8d4ee1e46a768f2353b0791a9d63c8d4ea1e46a748f2353a0791a9ce3c8d4e61e46a728f235390791a9c63c8d4e21e46a708f235380791a9be3c8d4de1e46a6e8f235370791a9b63c8d4da1e46a6c8f235360791a9ae3c8d4d61e46a6a8f235350791a9a63c8d4d21e46a688f235340791a99e3c8d4ce1e46a668f235330791a9963c8d4ca1e86a648f435320791a98e3c8d4c61e86a628f2353107a1a9863c8d4c21e86a608f4353007a1a97e420d4b42106a4e10a35214851a8de410d45c2146a2610a350f8851a868420d42920c691190034870781a432368d2182086a0a0f634044761a01e3d8ce0c1c867058ee3302474198103a8ca06 (by decide +kernel))
  · exact certify 107 5883 (by decide +kernel)
      (piece 107 5883 1284000000 93 0x3c8d7021e86b808f435c007a1adfe3d0d6fe1e86b7e8f435bf07a1adf63d0d6fa1e86b7c8f435be07a1adee3d0d6f61e86b7a8f435bd07a1ade63d0d6f21e86b788f435bc07a1adde3d0d6ee1e86b768f435bb07a1add63d0d6ea1e86b748f435ba07a1adce3d0d6e61e86b728f435b907a1adc63d0d6e21e86b708f435b807a1adbe3d0d6de1e86b6e8f435b707b1adb63d8d6da1e86b6c8f435b607a1adae3d0d6d61ec6b6a8f635b507b1ada63d0d6d21ec6b688f635b407b1ad9e3d0d6ce1ec6b668f635b307b1ad963d8d6ca1ec6b648f635b207b1ad8e3d8d6c61ec6b628f635b107b1ad863d8d6c21ec6b608f635b007b1ad7e3f0d6bb1fc6b5390035a4c801ad04400d6722006b3010035950801ac8e400d63d2006b1b0fe358b47a1a8503e8d4221f86a0e8f6350646e1a8303f0d2151c069098f034844771a41e3e0e40c1b068068de34030731a0163c0de09 (by decide +kernel))
  · exact certify 108 4216 (by decide +kernel)
      (piece 108 4216 1296000000 52 0x22c6c8091a363fc8d1b1fa468d8fb2346c7c91a363dc8d1b1ea468d8f32346c7891a363bc8d1b1da468d8eb2346c7491a3639c8d1b1ca468d8e32346c7091a3637c8d1b1ba468d8db2346c6c91a3635c8d1b1aa468d8d32346c6891a3633c8d1b19a468d8cb2346c6491a3631c8d1b18a470d8c32346c6091a362fc901b15c480d88e2406c3991c361688e1b08c460d83823c6c1611a35888811ac383d0d6192246a0a1163503c7d1a418428d0091d868040e43381c6d19c0c4491004 (by decide +kernel))
  · exact certify 109 4092 (by decide +kernel)
      (piece 109 4092 1308000000 53 0x460db012386d7f91c36bf48e1b5f6470daf92386d7b91c36bd48e1b5e6470daf12386d7791c36bb48e1b5d6470dae92386d7391c36b948e1b5c6470dae12386d6f91c36b748e1b5b6470dad92386d6b91c36b548e1b5a6470dad12386d6791c36b348e1b596470dac923c6d6391e36b148f1b586470e4c120c6d6012236af4911b53a480da802446d319203693c8e1b47c480da312206c141183607c811b034458d6152286b080f435038741b818460de091f869040e63401c6e1a00c4510804 (by decide +kernel))
  · exact certify 110 4305 (by decide +kernel)
      (piece 110 4305 1320000000 96 0x1f06e810fc374047e1ba003f0dcff1f86e7f0fc373f47e1b9f83f0dcfb1f86e7d0fc373e47e1b9f03f0dcf71f86e7b0fc373d47e1b9e83f0dcf31f86e790fc373c47e1b9e03f0dcef1f86e770fc373b47e1b9d83f0dceb1f86e750fc373a47e1b9d03f0dce71f86e730fc373947e1b9c83f0dce31f86e710fc373847e1b9c03f0dcdf1f86e6f0fc373747e1b9b83f0dcdb1f86e6d0fc373647e1b9b03f0dcd71f86e6b0fc373547e1b9a83f0dcd31f86e690fc373447e1b9a03f0dccf1f86e670fc373347e1b9983f0dccb1f86e650fc373247e1b9903f0dcc71f86e630fc373147e1b9883f8dcc31f86e610fc373047e1b9803f0dcbf2046e5e102372a8801b930408dc8a2046e3d102371a8811b8b8408dc522046e230fc370f87d1b870408dc312006e150fe368987d1b4423f8da1c1f06d0c8e2368607f1c02c3f0d8121fc6c080f635838751ac183b0d60b1f06a048f035020741a40e378d206 (by decide +kernel))
  · exact certify 111 7236 (by decide +kernel)
      (piece 111 7236 1332000000 89 0x3f0df021fc6f808fe37c007f1bdfe3f8defe1fc6f7e8fe37bf07f1bdf63f8defa1fc6f7c8fe37be07f1bdee3f8def61fc6f7a8fe37bd07f1bde63f8def21fc6f788fe37bc07f1bdde3f8deee1fc6f768fe37bb07f1bdd63f8deea1fc6f748fe37ba07f1bdce3f8dee61fc6f728fe37b907f1bdc63f8dee21fc6f708fe37b807f1bdbe3f8dede1fc6f6e8fe37b707f1bdb63f8deda1fc6f6c8fe37b607f1bdae3f8ded61fc6f6a8fe37b507f1bda63f8ded21fc6f688fe37b407f1bd9e3f8dece1fc6f668fe37b307f1bd963f8deca1fc6f648fe37b207f1bd8e3f8dec61fc6f628fe37b10801bd863f8dec21fc6f608fe37b007f1bd7e418debb2106f5390a37a4c851bd04428de722146f3010837950851bc8e428de3d2146f1b108378b47e1b850410dc221f86e0f0fe37068771b830408da161ec6d0910036840801b01a398d80c (by decide +kernel))
  · exact certify 112 3857 (by decide +kernel)
      (piece 112 3857 1344000000 53 0x480e101248707f924383f4921c1f6490e0f9248707b924383d4921c1e6490e0f12487077924383b4921c1d6490e0e9248707392438394921c1c6490e0e1248706f92438374921c1b6490e0d9248706b92438354921c1a6490e0d1248706792438334921c196490e0c924c706392438314931c186490e0c1248705f92a382b8951c11c4a8e07324c702d12638118911c0704a0e02c2486f1110c378707f1bc32480dc132346e07904368308a1b0123d0d808228760291a43810721a80a4410a03 (by decide +kernel))
  · exact certify 113 3886 (by decide +kernel)
      (piece 113 3886 1356000000 52 0x248718092638bfc931c5fa498e2fb24c717c92638bdc931c5ea498e2f324c717892638bbc931c5da498e2eb24c717492638b9c931c5ca498e2e324c717092638b7c931c5ba498e2db24c716c92638b5c931c5aa498e2d324c716892838b3c931c59a4a0e2cb250716492838b1c941c58a4a0e2c3250716092838afc9d1c54e4f8e28427c713113e389249b1c4704c8e02a270700f9083806c9b1bc26470de0f1f06e06928378247e1d8104b11e051c46d040f03a01c871ac0a4490c03 (by decide +kernel))
  · exact certify 114 7839 (by decide +kernel)
      (piece 114 7839 1368000000 92 0x204728110439404821ca00410e4ff208727f104393f4821c9f8410e4fb208727d104393e4821c9f0410e4f7208727b104393d4821c9e8410e4f32087279104393c4821c9e0410e4ef2087277104393b4821c9d8410e4eb2087275104393a4821c9d0410e4e7208727310439394821c9c8410e4e3208727110439384821c9c0410e4df208726f10439374821c9b8418e4db20c726d10439364821c9b0410e4d7208726b10439354831c9a8410e4d3208726910439344831c9a0418e4cf208726710439334831c998418e4cb20c726510639324831c990418e4c720c726310639314831c988418e4c320c726110639304831c980418e4bf218725d90c392a4861c92c428e489218723c10c391a4821c8ba430e4532147223908390f8811c870430e431214711510a38894831c4403f8e21c1ec710d0f4388607f1d02e410e01320070088fe3803c7d1bc1a3b0ea0c (by decide +kernel))
  · exact certify 115 4033 (by decide +kernel)
      (chain (piece 115 4033 638559150 51 0x12c39bec961cdf24b0e6f7258737a92c39bcc961cde24b0e6ef258737692c39bac961cdd24b0e6e7258737292c39b8c961cdc24b0e6df258736e92c39b6c961cdb24b0e6d7258736a92c39b4c961cda24b0e6cf258736692c39b2c961cd924b8e6c7258736292e39b0c961cd824b0e6bf280735394439a10a11ccc4510e649274731c13e390a49c1c83e430e41b268710a11a38840851c01a4b8fa0926c98038f8378247e1bc104690e051d471039083b8148f228083a0da05 (by decide +kernel))
      (piece 115 638559150 1380000000 3 0x12839c04961cdfe4b0e6fd (by decide +kernel)))
  · exact certify 116 2944 (by decide +kernel)
      (piece 116 2944 1392000000 56 0x254748092e3a3fc971d1fa4b8e8fb25c747c92e3a3dc971d1ea4b8e8f325c747892e3a3bc971d1da4b8e8eb25c747492e3a39c971d1ca4b8e8e325c747092e3a37c971d1ba4b8e8db25c746c92e3a35c971d1aa4b8e8d325c746892e3a33c971d19a4c0e8cb26074649303a31c981d18a4c0e8c326074609303a2fc9b1d15c4d0e88e26c74399323a168991d08c4b8e838264731612a3988c8c1cc384c0e81725072089163c8387d1c41a3c0e20c23c70048fe380207b1bc0e408f0052408b020ea370148d1b0064490002 (by decide +kernel))
  · exact certify 117 3973 (by decide +kernel)
      (piece 117 3973 1404000000 53 0x4b8eb01264757f9323abf4991d5f64c8eaf9264757b9323abd4991d5e64c8eaf126475779323abb4991d5d64c8eae926475739323ab94991d5c64c8eae1264756f9323ab74991d5b64c8ead9264756b9323ab54991d5a64c8ead126475679323ab34991d5964c8eac926475639323ab149a1d5864c8eac1264755f9383aab89b1d51e4d8ea74270752d1343a918981d4704d8e82c25c74111183a070992002e4b0e612238730790039034791c818488e20920070040f63801c831bc0a4711203 (by decide +kernel))
  · exact certify 118 5311 (by decide +kernel)
      (piece 118 5311 1416000000 94 0x851da04438ed0121c768010e3b3fc871d9fc438ecfd21c767e10e3b3ec871d9f4438ecf921c767c10e3b3dc871d9ec438ecf521c767a10e3b3cc871d9e4438ecf121c767810e3b3bc871d9dc438eced21c767610e3b3ac871d9d4438ece921c767410e3b39c871d9cc438ece521c767210e3b38c871d9c4438ece121c767010e3b37c871d9bc438ecdd21c766e10e3b36c871d9b4438ecd921c766c10e3b35c871d9ac438ecd521c766a10e3b34c871d9a4438ecd121c766810e3b33c871d99c438eccd21c766610e3b32c871d994438ecc921c766410e3b31c871d98c438ecc521c76621103b30c871d984438ecc121c766010e3b2fc8b1d976460eca7234764991a3b20c8d1d8e6460ec61230762a91a3b1208c1d87c460ec37228761790a3a8a4891d448450ea1f1fc750e9023a8687b1d4324410417228740a9003a048881d020440e60d1e87806112390287f1c812408e208 (by decide +kernel))
  · exact certify 119 5358 (by decide +kernel)
      (piece 119 5358 1428000000 94 0x871de04440ef0122077801103bbfc881ddfc440eefd220777e1103bbec881ddf4440eef9220777c1103bbdc881ddec440eef5220777a1103bbcc881dde4440eef122077781103bbbc881dddc440eeed22077761103bbac881ddd4440eee922077741103bb9c881ddcc440eee522077721103bb8c881ddc4440eee122077701103bb7c881ddbc440eedd220776e1103bb6c881ddb4440eed9220776c1103bb5c881ddac440eed5220776a1103bb4c881dda4440eed122077681103bb3c881dd9c440eecd22077661103bb2c881dd94440eec922477641103bb1c881dd8c440eec522077621123bb0c881dd84440eec122077601103bafc8c1dd76468eea7238774991c3ba0c8e1dce6468ee61234772a91c3b9208d1dc7c468ee3722c77179083b0a88d1d848458ec1f208760e0fe3b06c7e1d832448ea1722475091003a844841d01e410e80d1ec74061083d828891cc12410e408 (by decide +kernel))
  · exact certify 120 5922 (by decide +kernel)
      (piece 120 5922 1440000000 95 0x1103c408891e202448f100224787f9123c3f8891e1fa448f0fc224787d9123c3e8891e1f2448f0f8224787b9123c3d8891e1ea448f0f422478799123c3c8891e1e2448f0f022478779123c3b8891e1da448f0ec22478759123c3a8891e1d2448f0e822478739123c398891e1ca448f0e422478719123c388891e1c2448f0e0224786f9123c378891e1ba448f0dc224786d9123c368891e1b2448f0d8224786b9123c358891e1aa448f0d422478699123c348891e1a2448f0d022478679123c338891e19a448f0cc22478659123c328891e192450f0c822478639123c318891e18a448f0c422878619123c3088a1e182448f0c0224785f91a3c2ec8d1e152468f096230784491a3c1e08d1e0d2450f05c23478289183c1188a1e07c440f03823478189183b8a88c1dc4a450ee20218770e1043b8687d1dc323d8ee1822c760b10a3b0488a1d820450ea0d1f0750610a3a028821d012418fc08 (by decide +kernel))
  · exact certify 121 5452 (by decide +kernel)
      (piece 121 5452 1452000000 94 0x891e604450f30122879801143cbfc8a1e5fc450f2fd228797e1143cbec8a1e5f4450f2f9228797c1143cbdc8a1e5ec450f2f5228797a1143cbcc8a1e5e4450f2f122879781143cbbc8a1e5dc450f2ed22879761143cbac8a1e5d4450f2e922879741143cb9c8a1e5cc450f2e522879721143cb8c8a1e5c4450f2e122879701143cb7c8a1e5bc450f2dd228796e1143cb6c8a1e5b4450f2d9228796c1143cb5c8a1e5ac450f2d5228796a1143cb4c8a1e5a4450f2d122879681163cb3c8a1e59c450f2cd22c79661163cb2c8b1e594458f2c922c79641163cb1c8b1e58c458f2c522c79621163cb0c8b1e584458f2c122c79601163cafc8e1e576470f2a9238794b91c3ca248e1e4f0460f26a238792e11c3c9448d1e48c458f23e224791c11c3c8c48d1e054458f02622478109183c070831e0343f0f019230770b9163b8488c1dc20440ec0e204760610c3d828891d412420e808 (by decide +kernel))
  · exact certify 122 5499 (by decide +kernel)
      (piece 122 5499 1464000000 94 0x8a1ea04460f5012307a801183d3fc8c1e9fc460f4fd2307a7e1183d3ec8c1e9f4460f4f92307a7c1183d3dc8c1e9ec460f4f52307a7a1183d3cc8c1e9e4460f4f12307a781183d3bc8c1e9dc460f4ed2307a761183d3ac8c1e9d4460f4e92307a741183d39c8c1e9cc460f4e52307a721183d38c8c1e9c4460f4e12307a701183d37c8c1e9bc460f4dd2307a6e1183d36c8c1e9b4460f4d92307a6c1183d35c8c1e9ac460f4d52307a6a1183d34c8c1e9a4460f4d12307a681183d33c8c1e99c460f4cd2307a661183d32c8c1e994460f4c92307a641183d31c8c1e98c460f4c52307a621183d30c8c1e984460f4c12307a601183d2fc8f1e978478f4aa2387a4c11e3d2288f1e8f4478f46a23c7a2e11e3d1488f1e88c460f43e2287a1c11e3d0c48e1e454460f226228791091a3c870841e4343f8f219234780b9183c0488d1e020448ee0e20877061103b028841d812430ea08 (by decide +kernel))
  · exact certify 123 4329 (by decide +kernel)
      (piece 123 4329 1476000000 98 0x8b1ee04468f7012347b8011a3dbfc8d1edfc468f6fd2347b7e11a3dbec8d1edf4468f6f92347b7c11a3dbdc8d1edec468f6f52347b7a11a3dbcc8d1ede4468f6f12347b7811a3dbbc8d1eddc468f6ed2347b7611a3dbac8d1edd4468f6e92347b7411a3db9c8d1edcc468f6e52347b7211a3db8c8d1edc4468f6e12347b7011a3db7c8d1edbc468f6dd2347b6e11a3db6c8d1edb4468f6d92347b6c11a3db5c8d1edac468f6d52347b6a11a3db4c8d1eda4468f6d12347b6811a3db3c8d1ed9c468f6cd2347b6611a3db2c8d1ed94468f6c92347b6411a3db1c8d1ed8c468f6c52347b6211c3db0c8d1ed84468f6c12347b6011a3dafc901ed78480f6aa23c7b4c1203da28901ecf4470f66b2387b2f1203d9508d1ec92480f6412407b1c1203d8c48f1e854468f42622c7a1091c3d070851e834400f419238790b9103c84c8a1e422448f00f20878070f83c0348c1fc16420f60a224770490e3b020881d40c410ea05 (by decide +kernel))
  · exact certify 124 6360 (by decide +kernel)
      (piece 124 6360 1488000000 95 0x1183e4088e1f202470f9002387c7f91c3e3f88e1f1fa470f8fc2387c7d91c3e3e88e1f1f2470f8f82387c7b91c3e3d88e1f1ea470f8f42387c7991c3e3c88e1f1e2470f8f02387c7791c3e3b88e1f1da470f8ec2387c7591c3e3a88e1f1d2470f8e82387c7391c3e3988e1f1ca470f8e42387c7191c3e3888e1f1c2470f8e02387c6f91c3e3788e1f1ba470f8dc2387c6d91c3e3688e1f1b2470f8d82387c6b91c3e3588e1f1aa470f8d42387c6991c3e3488e1f1a2470f8d02387c6791c3e3388e1f19a470f8cc2387c6591c3e3288e1f192470f8c82387c6391c3e3188e1f18a470f8c423c7c6191c3e3088e1f182470f8c02387c5f9243e2ec921f152490f8962447c449243e1e0921f0d2470f85c2447c291223e1188e1f07c468f8382447c1891e3d8ac8f1ec4c468f6212347b0e90c3d86c7d1ec34408f61923c7a0b91e3d048851e822450f20f21c79069023c8308a1e014430f009 (by decide +kernel))
  · exact certify 125 4123 (by decide +kernel)
      (chain (piece 125 4123 144013271 46 0xa31f5de518faed28c7d759463eba4a31f5ce518fae528c7d719463eb84a31f5be518fadd28c7d6d9463eb64a31f5ae518fad528c7d699463eb44a31f59e518facd28c7d659463eb24a41f58e518fac523c7d621483eb08a31f580538fabc2987d4e94a3ea00a61f4c6530fa4f29c7d1e9483e8c0a21f04e4c0f81f2207c0e1483d85c9d1ec22420f41022c7a0712e3d828891e4124e8ee062107f02930498109e244064410a04 (by decide +kernel))
      (piece 125 144013271 1500000000 9 0x508fb0128c7d7f9463ebf4a31f5f6518faf928c7d7b9463ebd4a31f5e6518faf1 (by decide +kernel)))
  · exact certify 126 6466 (by decide +kernel)
      (piece 126 6466 1512000000 89 0x470fd022407e809203f400901f9fe480fcfe2407e7e9203f3f0901f9f6480fcfa2407e7c9203f3e0901f9ee480fcf62407e7a9203f3d0901f9e6480fcf22407e789203f3c0901f9de480fcee2407e769203f3b0901f9d6480fcea2407e749203f3a0901f9ce480fce62407e729203f390901f9c6480fce22407e709203f380901f9be480fcde2407e6e9203f370901f9b6480fcda2407e6c9203f360901f9ae480fcd62407e6a9203f350901f9a6480fcd22407e689203f340901f99e480fcce2407e669203f330901f996480fcca2407e649223f320901f98e480fcc62407e629203f310911f986480fcc22407e609203f300901f97e4d0fcb725c7e511303f2389a1f8f64c8fc672687e2c1303f124991f87c4b0fc372507d1792a3e8a0941f4444a8fa1d2207d0d8fe3e868981f02e488f8122447b081183d838941e816468f409 (by decide +kernel))
  · exact certify 127 6519 (by decide +kernel)
      (piece 127 6519 1524000000 94 0x901fe04488ff012447f801223fbfc911fdfc488fefd2447f7e1223fbec911fdf4488fef92447f7c1223fbdc911fdec488fef52447f7a1223fbcc911fde4488fef12447f781223fbbc911fddc488feed2447f761223fbac911fdd4488fee92447f741223fb9c911fdcc488fee52447f721223fb8c911fdc4488fee12447f701223fb7c911fdbc488fedd2447f6e1223fb6c911fdb4488fed92447f6c1223fb5c911fdac488fed52447f6a1223fb4c911fda4488fed12447f681223fb3c911fd9c488fecd2447f661223fb2c911fd94488fec92487f641223fb1c911fd8c488fec52447f621243fb0c911fd84490fec12447f601223fafc951fd784a8feaa2507f4c12a3fa28951fcf44a8fe6a2547f2e12a3f948931fc8e498fe3e2407f1c12a3f8c4941f854490fc262407e109263f070881f836450fa182487d0b10e3e84c8e1f422468f80f2287c069223f82c841ec14448f609 (by decide +kernel))
  · exact certify 128 6731 (by decide +kernel)
      (piece 128 6731 1536000000 91 0x1224040892202024910100248807f924403f892201fa49100fc248807d924403e892201f249100f8248807b924403d892201ea49100f42488079924403c892201e249100f02488077924403b892201da49100ec2488075924403a892201d249100e824880739244039892201ca49100e424880719244038892201c249100e0248806f9244037892201ba49100dc248806d9244036892201b249100d8248806b9244035892201aa49100d424880699244034892201a249100d024c806792440338922019a49100cc24c806592640328932019249900c824c806392640318932018a49900c424c806192440308932018249900c024c805f93a402d89d2013e4e1008b274803b93a401889b200aa4e10047270801e13a400cc981fc564c8fe242547f0f9163f87095208304c0fc1626c7e0891c3e83c881f41c4b1220b258920511c3e02c811f014458fe09 (by decide +kernel))
  · exact certify 129 4123 (by decide +kernel)
      (piece 129 4123 1548000000 90 0x92206044a10301250818012840bfc94205fc4a102fd250817e12840bec94205f44a102f9250817c12840bdc94205ec4a102f5250817a12840bcc94205e44a102f1250817812840bbc94205dc4a102ed250817612840bac94205d44a102e9250817412840b9c94205cc4a102e5250817212840b8c94205c44a102e1250817012840b7c94205bc4a102dd250816e12840b6c94205b44a102d9250816c12840b5c94205ac4a102d5250816a12840b4c94205a44a102d1250816812840b3c942059c4a102cd250816612840b2c94205944a102c9250816412840b1c942058c4a102c5250816212840b0c94205844a102c1250816012840afca220564511029a2848142142409bc9e204b8511024b284811f144408d0a1200525010022248800f13e3f860a01fc264d8fc102147e079123f0389c1f414460fa0926c7b039023d818891e80a4910a04 (by decide +kernel))
  · exact certify 130 5330 (by decide +kernel)
      (piece 130 5330 1560000000 91 0x126414089520a024a90500254827f92a413f895209fa4a904fc254827d92a413e895209f24a904f8254827b92a413d895209ea4a904f4254827992a413c895209e24a904f0254827792a413b895209da4a904ec254827592a413a895209d24a904e8254827392a4139895209ca4a904e4254827192a4138895209c24a904e0254826f92a4137895209ba4a904dc254826d92a4136895209b24a904d8254826b92a4135895209aa4a904d4254826992a4134895209a24a904d0254826792a41338952099a4a904cc254826592a4132895209924a904c8254826392a41318952098a4a904c4258826192a4130895209824a904c0254825f946412c8a3209345110484288823793e41170a320898519043e28c821a144408a4a1204444a1021e220810e13041060a1200284f8fe102187f079143f83898204164a9220920c7e0511a3f0249c2200e4790406 (by decide +kernel))
  · exact certify 131 5248 (by decide +kernel)
      (piece 131 5248 1572000000 92 0x250838112c41c049620e004b106ff258837f12c41bf49620df84b106fb258837d12c41be49620df04b106f7258837b12c41bd49620de84b106f3258837912c41bc49620de04b106ef258837712c41bb49620dd84b106eb258837512c41ba49620dd04b106e7258837312c41b949620dc84b106e3258837112c41b849620dc04b106df258836f12c41b749620db84b106db258836d12c41b649620db04b106d7258836b12c41b549620da84b106d3258836912c41b449620da04b106cf258836712c41b349620d984b106cb258836512c41b249620d904b106c7258836312c41b149620d884b906c3258836112c41b049620d804b106bf290835914841a6ca320d08521066f280832e14841930a420c7c5090636288821593841090992083e5110219278810a91e408489720020439000f22c800713e4b028921fc16498fe09274940393847018881f40e4210006 (by decide +kernel))
  · exact certify 132 5330 (by decide +kernel)
      (piece 132 5330 1584000000 90 0x95212044b9090125c848012e423fc97211fc4b908fd25c847e12e423ec97211f44b908f925c847c12e423dc97211ec4b908f525c847a12e423cc97211e44b908f125c847812e423bc97211dc4b908ed25c847612e423ac97211d44b908e925c847412e4239c97211cc4b908e525c847212e4238c97211c44b908e125c847012e4237c97211bc4b908dd25c846e12e4236c97211b44b908d925c846c12e4235c97211ac4b908d525c846a12e4234c97211a44b908d125c846812e4233c972119c4b908cd25c846612e4232c97211944b908c925c846412e4231c972118c4b908c525c84621304230c97211844b908c125c846012e422fca621164531089a298844194c421b4a4210b4529084927c841f948420d4a420c545290623260830f14441060a4208264f902102208107918408389b200164a0fe09274880391e46818871f80e4290406 (by decide +kernel))
  · exact certify 133 5207 (by decide +kernel)
      (piece 133 5207 1596000000 88 0x258858113042c0498216004c10aff260857f13042bf498215f84c10afb260857d13042be498215f04c10af7260857b13042bd498215e84c10af3260857913042bc498215e04c10aef260857713042bb498215d84c10aeb260857513042ba498215d04c10ae7260857313042b9498215c84c10ae3260857113042b8498215c04c10adf260856f13042b7498215b84c10adb260856d13042b6498215b04c10ad7260856b13042b5498215a84c10ad3260856913042b4498215a04c10acf260856713042b3498215984c10acb260856513042b2499215904c10ac7260856313042b1498215884c90ac3260856113042b0498215804c10abf29c855914e42a68a6215085310a6f28c852e14e4292ca62147c5390a34298841494a42088972103c5210618294830992a41044932081e4690a0e280810592a400249e1fc0e430fe06 (by decide +kernel))
  · exact certify 134 5330 (by decide +kernel)
      (piece 134 5330 1608000000 90 0x9721a044c90d012648680132433fc99219fc4c90cfd264867e132433ec99219f44c90cf9264867c132433dc99219ec4c90cf5264867a132433cc99219e44c90cf12648678132433bc99219dc4c90ced2648676132433ac99219d44c90ce926486741324339c99219cc4c90ce526486721324338c99219c44c90ce126486701324337c99219bc4c90cdd264866e1324336c99219b44c90cd9264866c1324335c99219ac4c90cd5264866a1324334c99219a44c90cd126486681324333c992199c4c90ccd26486661324332c99219944c90cc926886641324331c992198c4c90cc526486621344330c99219844d10cc12648660132432fca8219645410c9a29c864214e431bca4218b85410c4c29c861f94e430d4a6214545390a23268850f14a42060a321028469081226c970811a418449420c1e4d9040c2508205122408249f2200e4790406 (by decide +kernel))
  · exact certify 135 5289 (by decide +kernel)
      (piece 135 5289 1620000000 88 0x264878113443c049a21e004d10eff268877f13443bf49a21df84d10efb268877d13443be49a21df04d10ef7268877b13443bd49a21de84d10ef3268877913443bc49a21de04d10eef268877713443bb49a21dd84d10eeb268877513443ba49a21dd04d10ee7268877313443b949a21dc84d10ee3268877113443b849a21dc04d10edf268876f13443b749a21db84d10edb268876d13443b649a21db04d10ed7268876b13443b549a21da84d10ed3268876913443b449a21da04d10ecf268876713443b349a21d984d90ecb26c876513643b249b21d904d90ec726c876313643b149b21d884d90ec3268876113643b049b21d804d90ebf2a4875915243a6ca821d085410e70294872e15243930a921c7c5390e352a0861513c430949f2183e5391219294850b14642044952101e4e1160c264830592e41024a123c0e4b10206 (by decide +kernel))
  · exact certify 136 6943 (by decide +kernel)
      (piece 136 6943 1632000000 92 0x2688881138444049c222004e110ff270887f138443f49c221f84e110fb270887d138443e49c221f04e110f7270887b138443d49c221e84e110f32708879138443c49c221e04e110ef2708877138443b49c221d84e110eb2708875138443a49c221d04e110e72708873138443949c221c84e110e32708871138443849c221c04e110df270886f138443749c221b84e110db270886d138443649c221b04e110d7270886b138443549c221a84e110d32708869138443449c221a04e110cf2708867138443349c221984e110cb2708865138443249c221904e110c72708863138443149c221884e110c32708861138443049c221804e110bf280885d9424429ca2221265091084288883a14244188a0220ae5111049288882013a440e09f21c625010e292788712136438809021c3c4790e1c268860c9384305c9d218244e90a10230850793a4203096210144990609 (by decide +kernel))
  · exact certify 137 5270 (by decide +kernel)
      (chain (piece 137 5270 11494843 34 0xb3225b659912d92cc896b96644b54b3225a659912d12cc896796644b34b32259659912c92cc896396644b14b42258659938c12cc896016e44af0b6225385b9127f2d4893116c44938b52247a5a110302d8881293044084b421c325810e1326886089644583099214164510a0a25484049464301c8d20c0c5715404 (by decide +kernel))
      (piece 137 11494843 1644000000 19 0x16044c04b3225fe59912fd2cc897d96644be4b3225ee59912f52cc897996644bc4b3225de59912ed2cc897596644ba4b3225ce59912e52cc897196644b84b3225be59912dd (by decide +kernel)))
  · exact certify 138 6665 (by decide +kernel)
      (piece 138 6665 1656000000 87 0x138454089e22a024f115002788a7f93c453f89e229fa4f114fc2788a7d93c453e89e229f24f114f82788a7b93c453d89e229ea4f114f42788a7993c453c89e229e24f114f02788a7793c453b89e229da4f114ec2788a7593c453a89e229d24f114e82788a7393c453989e229ca4f114e42788a7193c453889e229c24f114e02788a6f93c453789e229ba4f114dc2788a6d93c453689e229b24f114d82788a6b93c453589e229aa4f114d42788a6993c453489e229a24f114d02788a6793c453389e2299a4f114cc2788a6593c453289e229924f114c82788a6393c453189e2298a4f114c427c8a6193c453089e229824f114c02788a5f95a452c8ad2293456114842b08a3795245170ad22898569143e2ac8a1a956448a8ac224464c9121f2ac880c94e44054a4250224f90e102a08d061424302896214125213607 (by decide +kernel))
  · exact certify 139 7102 (by decide +kernel)
      (piece 139 7102 1668000000 92 0x2748b8113e45c049f22e004f916ff27c8b7f13e45bf49f22df84f916fb27c8b7d13e45be49f22df04f916f727c8b7b13e45bd49f22de84f916f327c8b7913e45bc49f22de04f916ef27c8b7713e45bb49f22dd84f916eb27c8b7513e45ba49f22dd04f916e727c8b7313e45b949f22dc84f916e327c8b7113e45b849f22dc04f916df27c8b6f13e45b749f22db84f916db27c8b6d13e45b649f22db04f916d727c8b6b13e45b549f22da84f916d327c8b6913e45b449f22da04f916cf27c8b6713e45b349f22d984f916cb27c8b6513e45b249f22d904f916c727c8b6313e45b149f22d8850116c327c8b6113e45b049f22d804f916bf2908b5d94a45a9ca622d2653116832988b3994a45984a522caa53116482908b1f14a458dca32285e529142828c8a1112845080932283c4f9121a250890c1464485498224244b110112688807942458309e21c144b90c09 (by decide +kernel))
  · exact certify 140 7155 (by decide +kernel)
      (piece 140 7155 1680000000 91 0x13c46408a02320250119002808c7f940463f8a0231fa50118fc2808c7d940463e8a0231f250118f82808c7b940463d8a0231ea50118f42808c79940463c8a0231e250118f02808c77940463b8a0231da50118ec2808c75940463a8a0231d250118e82808c7394046398a0231ca50118e42808c7194046388a0231c250118e02808c6f94046378a0231ba50118dc2808c6d94046368a0231b250118d82808c6b94046358a0231aa50118d42808c6994046348a0231a250118d02808c6794046338a02319a50118cc2808c6594046328a02319250918c82808c6394046318a02318a50118c42848c6194046308a02318250118c02808c5f94a462eca62314e539189329c8c4194e461cca6230c2531185529c8c2414c460f8a62306e521162f2988b14148458889922c3e5191c1b2708a0c142450589c2282451122102648907944440309b220144c10e09 (by decide +kernel))
  · exact certify 141 5535 (by decide +kernel)
      (piece 141 5535 1692000000 95 0x13e46c08a1236025091b002848d7f94246bf8a1235fa5091afc2848d7d94246be8a1235f25091af82848d7b94246bd8a1235ea5091af42848d7994246bc8a1235e25091af02848d7794246bb8a1235da5091aec2848d7594246ba8a1235d25091ae82848d7394246b98a1235ca5091ae42848d7194246b88a1235c25091ae02848d6f94246b78a1235ba5091adc2848d6d94246b68a1235b25091ad82848d6b94246b58a1235aa5091ad42848d6994246b48a1235a25091ad02848d6794246b38a12359a5091acc2848d6594246b28a1235925111ac82848d6394246b18a12358a5091ac42888d6194246b08a2235825091ac02848d5f94c46aeca72354e5411a9329c8d42150469d0a6234c45311a572a08d2495046900a32347052918312988c1494846090a1230404a9181e27c8b0d93245860a522c2a4d116122608a0892845040912281e519160c2788905132440249a21c104d90e06 (by decide +kernel))
  · exact certify 142 5576 (by decide +kernel)
      (chain (piece 142 5576 9137335 33 0x5c91cd92e48e6b97247354b9239a65c91cd12e48e6797247334b9239965c91cc92e88e6397247314ba239865c91cc12e88e5f97a472b8bd2391c5e91c732ec8e2d17647118b8238705e11a2c2b48d1214446880ba230305c118122648b0895e45034a723414589540825c89049364a020a22200e4791006 (by decide +kernel))
      (piece 142 9137335 1704000000 20 0x2dc8e80972473fcb9239fa5c91cfb2e48e7c972473dcb9239ea5c91cf32e48e78972473bcb9239da5c91ceb2e48e749724739cb9239ca5c91ce32e48e709724737cb9239ba5c91cdb (by decide +kernel)))
  · exact certify 143 5576 (by decide +kernel)
      (chain (piece 143 5576 7067442 33 0x5d11ed72e88f6a97447b4cba23da25d91ecf2e88f6697647b2cbb23d925d91ec72ec8f6297847b0cbb23d825d91ebf2fc8f5717c47a38be23ce65e11e5a2f08f23172478e0bd238585611c252948e1016c46864b72342650918112e8990612245834a822c1457956082608a04938448209624c0e4d91006 (by decide +kernel))
      (piece 143 7067442 1716000000 21 0x5c11f012e88f7f97447bf4ba23df65d11ef92e88f7b97447bd4ba23de65d11ef12e88f7797447bb4ba23dd65d11ee92e88f7397447b94ba23dc65d11ee12e88f6f97447b74ba23db65d11ed9 (by decide +kernel)))
  · exact certify 144 8260 (by decide +kernel)
      (piece 144 8260 1728000000 95 0x14648408a5242025292100294907f94a483f8a5241fa52920fc294907d94a483e8a5241f252920f8294907b94a483d8a5241ea52920f4294907994a483c8a5241e252920f0294907794a483b8a5241da52920ec294907594a483a8a5241d252920e8294907394a48398a5241ca52920e4294907194a48388a5241c252920e0294906f94a48378a5241ba52920dc294906d94a48368a5241b252920d8294906b94a48358a5241aa52920d4294906994a48348a5241a252920d0294906794a48338a52419a52920cc294906594a48328a52419252920c8294906394a48318a52418a52920c4298906194a48308a52418252920c0294905f952482eca92415254920962a09044952481e0a6240d4541205c2a4902895048118a52407c51920382948f19150478aca723c4c5191e212608f0f92a47878a4238344d11c182988e0b140470489b234224c11a102548d0793a46034a3264164f9180a (by decide +kernel))
  · exact certify 145 8319 (by decide +kernel)
      (piece 145 8319 1740000000 94 0xa4246045312301298918014c48bfca6245fc53122fd298917e14c48beca6245f453122f9298917c14c48bdca6245ec53122f5298917a14c48bcca6245e453122f1298917814c48bbca6245dc53122ed298917614c48baca6245d453122e9298917414c48b9ca6245cc53122e5298917214c48b8ca6245c453122e1298917014c48b7ca6245bc53122dd298916e14c48b6ca6245b453122d9298916c14c48b5ca6245ac53122d5298916a14c48b4ca6245a453122d1298916814c48b3ca62459c53122cd298916614c48b2ca62459453122c9298916414c48b1ca62458c53122c5298916214e48b0ca62458453122c1298916014c48afcaa2457855122aa2a4914c15448a28aa244f4551226a2a0912e9544894ca92448e541223e290911c14c480c8a7240585492027298901092c480809a2403c5311e1a26c8f0c14e478589b23c265191c112648e0814c498349c234185091a0a (by decide +kernel))
  · exact certify 146 8378 (by decide +kernel)
      (piece 146 8378 1752000000 94 0xa524a04539250129c928014e493fca7249fc53924fd29c927e14e493eca7249f453924f929c927c14e493dca7249ec53924f529c927a14e493cca7249e453924f129c927814e493bca7249dc53924ed29c927614e493aca7249d453924e929c927414e4939ca7249cc53924e529c927214e4938ca7249c453924e129c927014e4937ca7249bc53924dd29c926e14e4936ca7249b453924d929c926c14e4935ca7249ac53924d529c926a14e4934ca7249a453924d129c926814e4933ca72499c53924cd29c926614e4932ca72499453924c929c926414e4931ca72498c53924c529c92621504930ca72498453924c129c926014e492fcab2497855924aa2a8924c15649228ab248f4559246a2ac922e15649148ab2488c541243e28c921c952488c8a8244585512c2729c91111404887c972443c539201a270900c15048058a223c244e124112748f08146470389b238185111c0a (by decide +kernel))
  · exact certify 147 7379 (by decide +kernel)
      (chain (piece 147 7379 1507776 25 0x60126cb300936498049b1cc024d8a60926c3300936098049afccc24d4e671268533493319964992ccc24c72651242a2b892121924886cbd2442a5012012314b10695a4b8389c24c1a4e11e0c28c8e051865b81c95238125093a08 (by decide +kernel))
      (chain (piece 147 1507776 817355712 24 0x300937d98049be4c024dee60126f5300937998049bc4c024dde60126ed300937598049ba4c024dce60126e5300937198049b84c024dbe60126dd300936d98049b64c024dae60126d5300936998049b44c024d9e60126cd (by decide +kernel))
      (piece 147 817355712 1764000000 3 0x17a49c04c024dfe60126fd (by decide +kernel))))
  · exact certify 148 5180 (by decide +kernel)
      (piece 148 5180 1776000000 93 0x53929022a494809524a400a9251fe54928fe2a4947e9524a3f0a9251f654928fa2a4947c9524a3e0a9251ee54928f62a4947a9524a3d0a9251e654928f22a494789524a3c0a9251de54928ee2a494769524a3b0a9251d654928ea2a494749524a3a0a9251ce54928e62a494729524a390a9251c654928e22a494709524a380a9251be54928de2a4946e9524a370a9251b654928da2a4946c9524a360a9251ae54928d62a4946a9524a350a9251a654928d22a494689524a340a92519e54928ce2a494669524a330a92519654928ca2a494649544a320a92518e54928c62a494629524a310aa2518654928c22a894609524a300a92517e5d128b22e8944d1744a20cba250da5c1285a2e494249724a0f4b924c6659926292b0931214649884b7248365a124172ac910913e48844b62401a541200b2548f051684a020a22780e4891c082708e0394c49814b02a4084711805 (by decide +kernel))
  · exact certify 149 7632 (by decide +kernel)
      (piece 149 7632 1788000000 88 0x2a095811544ac04aa256005512aff2a8957f1544abf4aa255f85512afb2a8957d1544abe4aa255f05512af72a8957b1544abd4aa255e85512af32a895791544abc4aa255e05512aef2a895771544abb4aa255d85512aeb2a895751544aba4aa255d05512ae72a895731544ab94aa255c85512ae32a895711544ab84aa255c05512adf2a8956f1544ab74aa255b85512adb2a8956d1544ab64aa255b05512ad72a8956b1544ab54aa255a85512ad32a895691544ab44aa255a05512acf2a895671544ab34aa255985592acb2a895651564ab24ab255905592ac72ac95631564ab14aa255885592ac32a895611564ab04ab255805592abf2ec95591764aa68b9255085d12a6f2d8952e1764a930ba2547c5c128352e094151604a0909e25044591261c2b4930c1724984ca7248225912e0e294910614a48028b528c104892009 (by decide +kernel))
  · exact certify 150 4959 (by decide +kernel)
      (chain (piece 150 4959 695212 25 0x6212cc531496619884b304c42597e6892ca734c96421a44b188d3258926692c3832c95151644a890d0250345f12815290930918849038a024818531220a31cb9039544a020a22740e5b964052688f0392c478189f2380a5b15603 (by decide +kernel))
      (chain (piece 150 695212 290996355 23 0x1864b3ccc3259e26192cef30c96769864b3acc3259d26192ce730c96729864b38cc3259c26192cdf30c966e9884b36cc4259b26192cd730c966a9884b34cc4259a26212ccf31096669884b32cc4259926212cc7 (by decide +kernel))
      (piece 150 290996355 1800000000 7 0x1824b404c3259fe6192cfd30c967d9864b3e4c3259ee6192cf5 (by decide +kernel))))
  · exact certify 151 8614 (by decide +kernel)
      (piece 151 8614 1812000000 94 0xab25e045692f012b4978015a4bbfcad25dfc5692efd2b4977e15a4bbecad25df45692ef92b4977c15a4bbdcad25dec5692ef52b4977a15a4bbccad25de45692ef12b4977815a4bbbcad25ddc5692eed2b4977615a4bbacad25dd45692ee92b4977415a4bb9cad25dcc5692ee52b4977215a4bb8cad25dc45692ee12b4977015a4bb7cad25dbc5692edd2b4976e15a4bb6cad25db45692ed92b4976c15a4bb5cad25dac5692ed52b4976a15a4bb4cad25da45692ed12b4976815a4bb3cad25d9c5692ecd2b4976615a4bb2cad25d945692ec92b4976415a4bb1cad25d8c5692ec52b4976215c4bb0cad25d845692ec12b4976015a4bafcb125d785892eaa2c0974c1624ba28b125cf45892e6a2c4972e1624b948b125c8c5692e3e2ac971c15a4b0c8a92585a5512c282bc96119464b080a9254385792a182b8950b1504a048a2250224f928102a4970713849834ac24c164c1240a (by decide +kernel))
  · exact certify 152 8673 (by decide +kernel)
      (piece 152 8673 1824000000 94 0xac2620457131012b8988015c4c3fcae261fc57130fd2b8987e15c4c3ecae261f457130f92b8987c15c4c3dcae261ec57130f52b8987a15c4c3ccae261e457130f12b8987815c4c3bcae261dc57130ed2b8987615c4c3acae261d457130e92b8987415c4c39cae261cc57130e52b8987215c4c38cae261c457130e12b8987015c4c37cae261bc57130dd2b8986e15c4c36cae261b457130d92b8986c15c4c35cae261ac57130d52b8986a15c4c34cae261a457130d12b8986815c4c33cae2619c57130cd2b8986615c4c32cae2619457130c92b8986415c4c31cae2618c57130c52b8986215e4c30cae2618457130c12b8986015c4c2fcb22617859130aa2c4984c1644c228b2260f4581306b2bc982f1624c150ae2609257130422c0981d95c4b8d0b025c5a5612e282c497119484b880aa260385692c192b8960b9504a84caa254225012a102a8a90715c4a0349d25018549260a (by decide +kernel))
  · exact certify 153 8732 (by decide +kernel)
      (piece 153 8732 1836000000 93 0x56933022bc998095e4cc00af265fe57932fe2bc997e95e4cbf0af265f657932fa2bc997c95e4cbe0af265ee57932f62bc997a95e4cbd0af265e657932f22bc997895e4cbc0af265de57932ee2bc997695e4cbb0af265d657932ea2bc997495e4cba0af265ce57932e62bc997295e4cb90af265c657932e22bc997095e4cb80af265be57932de2bc996e95e4cb70af265b657932da2bc996c95e4cb60af265ae57932d62bc996a95e4cb50af265a657932d22bc996895e4cb40af2659e57932ce2bc996695e4cb30af2659657932ca2bc996495e4cb20af2658e57932c62bc996295e4cb10b02658657932c22bc996095e4cb00af2657e5a132bb2d099549684ca58b2265125a132782d099349604c970b4264a259132462c0991f15a4c0e0b226062589302a2c098131504c088a3260405492e1d2bc970c9604b85cb0270245592c1128496081604a834ae250164d1280a (by decide +kernel))
  · exact certify 154 8791 (by decide +kernel)
      (piece 154 8791 1848000000 93 0x57135022c09a809604d400b0269fe58134fe2c09a7e9604d3f0b0269f658134fa2c09a7c9604d3e0b0269ee58134f62c09a7a9604d3d0b0269e658134f22c09a789604d3c0b0269de58134ee2c09a769604d3b0b0269d658134ea2c09a749604d3a0b0269ce58134e62c09a729604d390b0269c658134e22c09a709604d380b0269be58134de2c09a6e9604d370b0269b658134da2c09a6c9604d360b0269ae58134d62c09a6a9604d350b0269a658134d22c09a689604d340b02699e58134ce2c09a669604d330b02699658134ca2c09a649624d320b02698e58134c62c09a629604d310b12698658134c22c09a609604d300b02697e5a934bb2d49a5496a4d258b3269125a934782d49a349624d170b5268a259934462c49a1f15e4c8e0b326462591322a2d0991294a4c888a426440561301c2cc980c1644c058ab25c245292e1128897081624b034af284165392a0a (by decide +kernel))
  · exact certify 155 8850 (by decide +kernel)
      (piece 155 8850 1860000000 89 0x57937022c49b809624dc00b126dfe58936fe2c49b7e9624dbf0b126df658936fa2c49b7c9624dbe0b126dee58936f62c49b7a9624dbd0b126de658936f22c49b789624dbc0b126dde58936ee2c49b769624dbb0b126dd658936ea2c49b749624dba0b126dce58936e62c49b729624db90b126dc658936e22c49b709624db80b126dbe58936de2c49b6e9624db70b126db658936da2c49b6c9624db60b126dae58936d62c49b6a9624db50b126da658936d22c49b689624db40b126d9e58936ce2c49b669624db30b126d9658936ca2c49b649644db20b126d8e58936c62c49b629624db10b226d8658936c22c89b609624db00b12957e5e936be2f49b5397c4da48be26cfc5e9366a2f09b2d1784d92cbe26c805d934372f49a169764d098aa268445d1321c2d0990c16c4c854a92602453130112e8970714a4b830a6258164e12c0a (by decide +kernel))
  · exact certify 156 8909 (by decide +kernel)
      (chain (piece 156 8909 2075269 23 0x1964e334cc2719666138c93309c639984e314cd2718666138c13309c5f9a04e2b8cf2711c68138733349c2d19a4e118ca26c70669362c2f09b129924d070cc2682e5a13212330a3071644c030a725c164e92e0a (by decide +kernel))
      (chain (piece 156 2075269 511657643 21 0x65938f732c9c7a9964e3cccb271e265938ef32c9c769964e3accb271d265938e732c9c729964e38ccb271c265938df32c9c6e9964e36ccb271b265938d732c9c6a9964e34ccb271a265938cf (by decide +kernel))
      (piece 156 511657643 1872000000 5 0x649390132c9c7f9964e3f4cb271f665938f9 (by decide +kernel))))
  · exact certify 157 8968 (by decide +kernel)
      (chain (piece 157 8968 727135 18 0xcd2758a6713ac33349d6099a4eafcda2754e6e13a853689d319b24e92cda270726d138292dc9c121b44d868c726c2a5293413358990714e4c830a9260164f1300a (by decide +kernel))
      (chain (piece 157 727135 139364945 20 0x3349d7699a4ebaccd275d26693ae73349d7299a4eb8ccd275c26693adf3349d6e99a4eb6ccd275b26693ad73349d6a99a4eb4ccd275a26693acf3349d6699a4eb2ccd275926693ac7 (by decide +kernel))
      (piece 157 139364945 1884000000 10 0xca276026693aff3349d7e99a4ebeccd275f26693af73349d7a99a4ebcccd275e26693aef (by decide +kernel))))
  · exact certify 158 9027 (by decide +kernel)
      (piece 158 9027 1896000000 94 0xb227a045a93d012d49e8016a4f3fcb5279fc5a93cfd2d49e7e16a4f3ecb5279f45a93cf92d49e7c16a4f3dcb5279ec5a93cf52d49e7a16a4f3ccb5279e45a93cf12d49e7816a4f3bcb5279dc5a93ced2d49e7616a4f3acb5279d45a93ce92d49e7416a4f39cb5279cc5a93ce52d49e7216a4f38cb5279c45a93ce12d49e7016a4f37cb5279bc5a93cdd2d49e6e16a4f36cb5279b45a93cd92d49e6c16a4f35cb5279ac5a93cd52d49e6a16a4f34cb5279a45a93cd12d49e6816a4f33cb52799c5a93ccd2d49e6616a4f32cb5279945a93cc92d49e6416a4f31cb52798c5a93cc52d49e6216c4f30cb5279845a93cc12d49e6016a4f2fcb9279785c93caa2e09e4c1724f228b9278f45b93c6b2d89e2f1704f150b5278925c93c412dc9d1c96c4e8c8b6274585c13a272bc9d1116650078b52703655938182c09c0b96c4f848ae26c22579340f2b09a069484d030aa264164f9320a (by decide +kernel))
  · exact certify 159 7191 (by decide +kernel)
      (chain (piece 159 7191 679635502 83 0x16c4fbe8b627df25b13ef82d89f7b96c4fbd8b627dea5b13ef42d89f7996c4fbc8b627de25b13ef02d89f7796c4fbb8b627dda5b13eec2d89f7596c4fba8b627dd25b13ee82d89f7396c4fb98b627dca5b13ee42d89f7196c4fb88b627dc25b13ee02d89f6f96c4fb78b627dba5b13edc2d89f6d96c4fb68b627db25b13ed82d89f6b96c4fb58b627daa5b13ed42d89f6996c4fb48b627da25b13ed02d89f6796c4fb38b627d9a5b13ecc2d89f6596c4fb28b627d925b13ec82d89f6396c4fb18b627d8a5b13ec42dc9f6196c4fb08b627d825b13ec02d89f5f9824fae0c127d425f93e8e3049f3e1844f9a0c127cb26113e493009f1f17a4f0dcc12785c6013c272c09e1117c4e870b9274305b93a162c49c091564f844b42b81e5e9360e2a49b061564d02cb2264125693208 (by decide +kernel))
      (piece 159 679635502 1908000000 8 0x2d09f8116c4fc04b627e005b13eff2d89f7f16c4fbf4b627df85b13efb (by decide +kernel)))
  · exact certify 160 8798 (by decide +kernel)
      (piece 160 8798 1920000000 94 0xb5282045b941012dca08016e503fcb7281fc5b940fd2dca07e16e503ecb7281f45b940f92dca07c16e503dcb7281ec5b940f52dca07a16e503ccb7281e45b940f12dca07816e503bcb7281dc5b940ed2dca07616e503acb7281d45b940e92dca07416e5039cb7281cc5b940e52dca07216e5038cb7281c45b940e12dca07016e5037cb7281bc5b940dd2dca06e16e5036cb7281b45b940d92dca06c16e5035cb7281ac5b940d52dca06a16e5034cb7281a45b940d12dca06816e5033cb72819c5b940cd2dca06616e5032cb7281945b940c92dca06416e5031cb72818c5b940c52dca0621705030cb7281845b940c12dca06016e502fcbc281765e140a92f0a04b17450224bc280f05e140692e0a02e17850144b82808e5c9403e2d49f1c1744f8c4b927c545c13e262bc9f1116c50078b8278345593c182e49e0b1644e848ac27422589380f2e09c061585002ca6278145814c09 (by decide +kernel))
  · exact certify 161 7285 (by decide +kernel)
      (chain (piece 161 7285 463768504 80 0x2e0a17b97050bd8b8285ea5c142f42e0a17997050bc8b8285e25c142f02e0a17797050bb8b8285da5c142ec2e0a17597050ba8b8285d25c142e82e0a17397050b98b8285ca5c142e42e0a17197050b88b8285c25c142e02e0a16f97050b78b8285ba5c142dc2e0a16d97050b68b8285b25c142d82e0a16b97050b58b8285aa5c142d42e0a16997050b48b8285a25c142d02e0a16797050b38b82859a5c142cc2e0a16597050b28b8285925c942c82e0a16397050b18b82858a5c142c42e4a16197050b08b8285825c142c02e0a15f98a50adcc528540621428c310a13c18850990c2284ae6294248310a11e988500d0c4280545e940252b4a0111824f870b527c326013e162cc9e0915a55044c028c1e6093a0c2b49c059444e028ae26c125793608 (by decide +kernel))
      (piece 161 463768504 1932000000 11 0x16c50c08b8286025c143002e0a17f97050bf8b8285fa5c142fc2e0a17d97050be8b8285f25c142f8 (by decide +kernel)))
  · exact certify 162 8798 (by decide +kernel)
      (piece 162 8798 1944000000 94 0xb728a045c945012e4a280172513fcb9289fc5c944fd2e4a27e172513ecb9289f45c944f92e4a27c172513dcb9289ec5c944f52e4a27a172513ccb9289e45c944f12e4a278172513bcb9289dc5c944ed2e4a276172513acb9289d45c944e92e4a2741725139cb9289cc5c944e52e4a2721725138cb9289c45c944e12e4a2701725137cb9289bc5c944dd2e4a26e1725136cb9289b45c944d92e4a26c1725135cb9289ac5c944d52e4a26a1725134cb9289a45c944d12e4a2681725133cb92899c5c944cd2e4a2661725132cb9289945c944c92e8a2641725131cb92898c5c944c52e4a2621745130cb9289845d144c12e4a260172512fcbe289785f144aa2f4a24c17c51228be288f45f1446a2f4a22e17c51148bd2888c5d1443e2d4a11c976508c8ba284585e942272c8a11197450078b82803456940182eca00b1684f848ae27c225a13c0f2c09e069504f030ae274165a94c09 (by decide +kernel))
  · exact certify 163 8904 (by decide +kernel)
      (chain (piece 163 8904 144151302 68 0x2e8a37717451bb4ba28dd85d146eb2e8a37517451ba4ba28dd05d146e72e8a37317451b94ba28dc85d146e32e8a37117451b84ba28dc05d146df2e8a36f17451b74ba28db85d146db2e8a36d17451b64ba28db05d146d72e8a36b17451b54ba28da85d146d32e8a36917451b44ba28da05d146cf2e8a36717451b34ba28d985d946cb2e8a36517651b24bb28d905d146c72eca36317651b14ba28d885d946c32e8a36117651b04bb28d805d946bf330a35919851a6ccb28d08661466f31ca32e19851930cc28c7c6514435324a21517e51094c82843c6414c18318a00a9545004ca728024629460f3049f0615e4f02ca4278145815009 (by decide +kernel))
      (piece 163 144151302 1956000000 20 0x2e0a38117451c04ba28e005d146ff2e8a37f17451bf4ba28df85d146fb2e8a37d17451be4ba28df05d146f72e8a37b17451bd4ba28de85d146f32e8a37917451bc4ba28de05d146ef (by decide +kernel)))
  · exact certify 164 8798 (by decide +kernel)
      (chain (piece 164 8798 127128023 65 0x5d948ed2eca476176523acbb291d45d948e92eca4741765239cbb291cc5d948e52eca4721765238cbb291c45d948e12eca4701765237cbb291bc5d948dd2eca46e1785236cbc291b45d948d92eca46c1765235cbb291ac5d948d52f0a46a1765234cbb291a45e148d12f0a4681785233cbb2919c5e148cd2f0a4661785232cbc291945e148c92f0a4641785231cbc2918c5e148c52f0a46217a5230cbc291845e148c12f0a460178522fcce29164671489a330a44219a521bcc8290b8671484b330a41f196518d4c928c565f14626314a60f9865106cc82882e5e94212318a00797a50030b027c165b94c09 (by decide +kernel))
      (piece 164 127128023 1968000000 21 0x5c949022eca48097652400bb291fe5d948fe2eca47e976523f0bb291f65d948fa2eca47c976523e0bb291ee5d948f62eca47a976523d0bb291e65d948f22eca478976523c0bb291de5d948ee (by decide +kernel)))
  · exact certify 165 7093 (by decide +kernel)
      (chain (piece 165 7093 58527063 63 0x17a52b9cbd295cc5e94ae52f4a57217a52b8cbd295c45e94ae12f4a57017a52b7cbd295bc5e94add2f4a56e17a52b6cbd295b45e94ad92f4a56c17a52b5cbd295ac5e94ad52f4a56a17a52b4cbd295a45e94ad12f4a56817a52b3cbd2959c5e94acd2f4a56617a52b2cbd295945e94ac92f4a56417a52b1cbd2958c5e94ac52f4a56217c52b0cbd295845e94ac12f4a56017a52afccf295646794a9a334a54219c529bcc9294b86794a4c338a51f198520d4cc290545e9482631ca30f98451868c628c2e5f1441231cc40795c51044b728c1e609420c2c4a0059724f824b4278105b15a06 (by decide +kernel))
      (piece 165 58527063 1980000000 27 0x17452c08bd296025e94b002f4a57f97a52bf8bd295fa5e94afc2f4a57d97a52be8bd295f25e94af82f4a57b97a52bd8bd295ea5e94af42f4a57997a52bc8bd295e25e94af02f4a57797a52bb8bd295da5e94aec2f4a57597a52ba8bd295d25e94ae8 (by decide +kernel)))

set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 50000 in
lemma batch166 (s : ℕ) (hl : 166 ≤ s) (hu : s < 215) : Good s := by
  interval_cases s
  · exact certify 166 10854 (by decide +kernel)
      (chain (piece 166 10854 709509590 85 0x5f14cfa2f8a67c97c533e0be299ee5f14cf62f8a67a97c533d0be299e65f14cf22f8a67897c533c0be299de5f14cee2f8a67697c533b0be299d65f14cea2f8a67497c533a0be299ce5f14ce62f8a67297c53390be299c65f14ce22f8a67097c53380be299be5f14cde2f8a66e97c53370be299b65f14cda2f8a66c97c53360be299ae5f14cd62f8a66a97c53350be299a65f14cd22f8a66897c53340be2999e5f14cce2f8a66697c53330be299965f14cca2f8a66497c53320be2998e5f14cc62f8a66297c53310bf299865f14cc22f8a66097c53300be2997e6194cbb30ca65498653258c1299126114c79304a63518453170c3298a26094c462f8a61f178528e0c1294625f14a2b300a51315652890b1294445e9481e2f0a40d16253860bc2bc2e60146142b8a30917e51040be2881a561440c (by decide +kernel))
      (piece 166 709509590 1992000000 8 0x2eca68117c53404be29a005f14cff2f8a67f17c533f4be299f85f14cfb (by decide +kernel)))
  · exact certify 167 10854 (by decide +kernel)
      (chain (piece 167 10854 625649341 83 0x17e53be4bf29df05f94ef72fca77b17e53bd4bf29de85f94ef32fca77917e53bc4bf29de05f94eef2fca77717e53bb4bf29dd85f94eeb2fca77517e53ba4bf29dd05f94ee72fca77317e53b94bf29dc85f94ee32fca77117e53b84bf29dc05f94edf2fca76f17e53b74bf29db85f94edb2fca76d17e53b64bf29db05f94ed72fca76b17e53b54bf29da85f94ed32fca76917e53b44bf29da05f94ecf2fca76717e53b34bf29d985f94ecb2fca76517e53b24bf29d905f94ec72fca76317e53b14bf29d886014ec32fca76117e53b04bf29d805f94ebf310a75d98853aa4c429d2c6194e89310a73c182539a8c329cb86214e51300a723982538f8bd298706114c31304a61518053098ac298485f14a202e4a50e18452860c12902c5c94812300ab081685183cb628c1a569440c (by decide +kernel))
      (piece 167 625649341 2004000000 9 0x5e94f022fca78097e53c00bf29dfe5f94efe2fca77e97e53bf0bf29df65f94efa (by decide +kernel)))
  · exact certify 168 10921 (by decide +kernel)
      (chain (piece 168 10921 551685696 82 0xc02a1f060150f7300a87b180543d4c02a1e860150f3300a879180543c4c02a1e060150ef300a877180543b4c02a1d860150eb300a875180543a4c02a1d060150e7300a87318054394c02a1c860150e3300a87118054384c02a1c060150df300a86f18054374c02a1b860150db300a86d18054364c02a1b060150d7300a86b18054354c02a1a860150d3300a86918054344c02a1a060150cf300a86718054334c02a19860150cb300a86518054324c12a19060150c7300a86318054314c02a18860950c3300a86118054304c02a18060150bf314a85e18a542a8c32a130629508a314a83d18a541a8c42a0b86295052310a823182540f8bc29c726114e32304a7161885389cae29c485f954202f4a60e98053064c12982e5d14a132b0a50918252040c02901a571460c (by decide +kernel))
      (piece 168 551685696 2016000000 10 0xbe2a2046015101300a880180543fcc02a1fc60150fd300a87e180543ecc02a1f460150f9 (by decide +kernel)))
  · exact certify 169 10988 (by decide +kernel)
      (chain (piece 169 10988 554559059 83 0x18254be0c12a5ee60952f6304a97a98254bd0c12a5e660952f2304a97898254bc0c12a5de60952ee304a97698254bb0c12a5d660952ea304a97498254ba0c12a5ce60952e6304a97298254b90c12a5c660952e2304a97098254b80c12a5be60952de304a96e98254b70c12a5b660952da304a96c98254b60c12a5ae60952d6304a96a98254b50c12a5a660952d2304a96898254b40c12a59e60952ce304a96698254b30c12a59660952ca304a96498454b20c12a58e60952c6304a96298254b10c22a58660952c2308a96098254b00c12a57e63152bc318a95518a54a60c62a514631527a318a93518c54970c42a4a66295247310a91f180540e0c02a064611502c314a81396054090c129c405e14e1c310a70c1785305cb7298285894c12308ab081685283cb82941a579480c (by decide +kernel))
      (piece 169 554559059 2028000000 10 0xbf2a6046095301304a98018254bfcc12a5fc60952fd304a97e18254becc12a5f460952f9 (by decide +kernel)))
  · exact certify 170 11993 (by decide +kernel)
      (chain (piece 170 11993 222760306 72 0x308aa78984553c0c22a9de61154ee308aa76984553b0c22a9d661154ea308aa74984553a0c22a9ce61154e6308aa7298455390c22a9c661154e2308aa7098455380c22a9be61154de308aa6e98455370c22a9b661154da308aa6c98455360c22a9ae61154d6308aa6a98455350c22a9a661154d2308aa6898455340c22a99e61154ce308aa6698455330c32a99661154ca30caa6498655320c22a98e61954c630caa6298455310c32a98661154c230caa6098655300c32a97e64154bb328aa539965524ccb2a9066515473328aa3099455154cb2a890649543e328a91b98c548bcca2a4505d95224308b01018c54070c62a0306414e152e4a70918853040c32a41a5a1660c (by decide +kernel))
      (piece 170 222760306 2040000000 17 0x6015502308aa8098455400c22a9fe61154fe308aa7e984553f0c22a9f661154fa308aa7c984553e0c22a9ee61154f6308aa7a984553d0c22a9e661154f2 (by decide +kernel)))
  · exact certify 171 11122 (by decide +kernel)
      (chain (piece 171 11122 331740435 78 0xc32ade861956f330cab7918655bc4c32ade061956ef30cab7718655bb4c32add861956eb30cab7518655ba4c32add061956e730cab7318655b94c32adc861956e330cab7118655b84c32adc061956df30cab6f18655b74c32adb862156db310ab6d18655b64c32adb061956d730cab6b18655b54c42ada861956d330cab6918655b44c42ada062156cf30cab6718655b34c42ad9862156cb310ab6518855b24c42ad9062156c7310ab6318855b14c42ad8862956c3310ab6118855b04c42ad8062156bf324ab5d99255aa4c92ad2c6395689324ab3c192559a4c42acb8649565131cab23188558f8c22a8706395431314aa151845509cb22a8486195a20308a90e18e54860c52a02c5b150132bca80918a55840c329c1c5b14c0c (by decide +kernel))
      (piece 171 331740435 2052000000 14 0xc12ae04619570130cab8018655bfcc32adfc61956fd30cab7e18655becc32adf461956f930cab7c18655bdcc32adec61956f5 (by decide +kernel)))
  · exact certify 172 11189 (by decide +kernel)
      (chain (piece 172 11189 226205053 75 0x18a563c4c52b1e062958ef314ac7718a563b4c52b1d862958eb314ac7518a563a4c52b1d062958e7314ac7318a56394c52b1c862958e3314ac7118a56384c52b1c062958df314ac6f18a56374c52b1b862958db314ac6d18a56364c52b1b062958d7314ac6b18a56354c52b1a862958d3314ac6918a56344c52b1a062958cf314ac6718a56334c52b19862958cb314ac6518a56324c52b19062958c7314ac6318a56314c52b18863158c3314ac6118a56304c52b18062958bf328ac5d994562a4ca2b12c6415889328ac3c18e561a8c92b0b8649585231cac2398e560f8c32ac70641563131cab151885589cb32ac486216220310aa0e98855064c62a42e5f152132c0a90918c54040c02a01c5c14e0c (by decide +kernel))
      (piece 172 226205053 2064000000 17 0x6115902314ac8098a56400c52b1fe62958fe314ac7e98a563f0c52b1f662958fa314ac7c98a563e0c52b1ee62958f6314ac7a98a563d0c52b1e662958f2 (by decide +kernel)))
  · exact certify 173 11256 (by decide +kernel)
      (chain (piece 173 11256 174936366 72 0x318ad7798c56bb8c62b5da6315aec318ad7598c56ba8c62b5d26315ae8318ad7398c56b98c62b5ca6315ae4318ad7198c56b88c62b5c26315ae0318ad6f98c56b78c62b5ba6315adc318ad6d98c56b68c62b5b26315ad8318ad6b98c56b58c62b5aa6315ad4318ad6998c56b48c62b5a26315ad0318ad6798c56b38c62b59a6315acc318ad6598c56b28c62b5926315ac8318ad6398c56b18c62b58a6315ac431cad6198c56b08c62b5826315ac0318ad5f99656aeccb2b5526515a9732cad44996569e0c82b4d46515a5c32cad2919456918c62b07c6195838324ac18990560a8c52b04e631562131cab0e19255860c82a82c5c154132c8aa0918e55840c32c81c611500c (by decide +kernel))
      (piece 173 174936366 2076000000 19 0x18656c08c62b6026315b00318ad7f98c56bf8c62b5fa6315afc318ad7d98c56be8c62b5f26315af8318ad7b98c56bd8c62b5ea6315af4318ad7998c56bc8c62b5e26315af0 (by decide +kernel)))
  · exact certify 174 11323 (by decide +kernel)
      (chain (piece 174 11323 175819883 74 0xc72b9de6395cee31cae7698e573b0c72b9d66395cea31cae7498e573a0c72b9ce6395ce631cae7298e57390c72b9c66395ce231cae7098e57380c72b9be6395cde31cae6e98e57370c72b9b66395cda31cae6c98e57360c72b9ae6395cd631cae6a98e57350c72b9a66395cd231cae6898e57340c72b99e6395cce31cae6698e57330c72b9966395cca31cae6498e57320c72b98e6395cc631cae6298e57310c82b9866395cc231cae6098e57300c72b97e6615cbc330ae5519457260cc2b9146615c7a330ae3519657170cc2b8a46595c46320ad1f188568e0ca2b4626495a2a2ecad1417c56894c82b040609581c328ac0c19255858b92ac265995612320b30817a5a03cc32a81c5d1520c (by decide +kernel))
      (piece 174 175819883 2088000000 19 0x18a57408c72ba026395d0031cae7f98e573f8c72b9fa6395cfc31cae7d98e573e8c72b9f26395cf831cae7b98e573d8c72b9ea6395cf431cae7998e573c8c72b9e26395cf0 (by decide +kernel)))
  · exact certify 175 11390 (by decide +kernel)
      (chain (piece 175 11390 104618600 67 0x19057bacc82bdd46415ee9320af7419057b9cc82bdcc6415ee5320af7219057b8cc82bdc46415ee1320af7019057b7cc82bdbc6415edd320af6e19057b6cc82bdb46415ed9320af6c19057b5cc82bdac6415ed5320af6a19057b4cc82bda46415ed1320af6819057b3cc82bd9c6415ecd320af6619057b2cc82bd946415ec9324af6419057b1cc82bd8c6415ec5320af6219257b0cc82bd846415ec1320af601905b2fcd02bd7c6815eab344af4b19e57a20d02bcec6815e64344af2c19a5792cce2bc846795c39338ae1899c570a4c32b84e6495a21324ad0e19656860ca2b02c5d158132d0ac0919455840c82ac1a5b1540c (by decide +kernel))
      (piece 175 104618600 2100000000 23 0x18c57c08c82be026415f00320af7f99057bf8c82bdfa6415efc320af7d99057be8c82bdf26415ef8320af7b99057bd8c82bdea6415ef4320af7999057bc8c82bde26415ef0320af7799057bb8c82bdda6415eec (by decide +kernel)))
  · exact certify 176 11457 (by decide +kernel)
      (chain (piece 176 11457 92228649 67 0x192583a8c92c1d264960e8324b07399258398c92c1ca64960e4324b07199258388c92c1c264960e0324b06f99258378c92c1ba64960dc324b06d99258368c92c1b264960d8324b06b99258358c92c1aa64960d4324b06999258348c92c1a264960d0324b06799258338c92c19a64960cc324b06599258328c92c19265160c8324b06399258318c92c18a64960c4328b06199258308ca2c18264960c0324b05f99e582ecd12c14e6916093348b0419a2581ccd12c0c26896055348b02419e578fcd12bc6e6695e2f344af1417857898cf2b8406215c1c334ae0c19e56854b82b4265a95a1232cb7081825603cbb2b01c5e1560c (by decide +kernel))
      (piece 176 92228649 2112000000 24 0x31cb08119258404c92c20064960ff324b07f192583f4c92c1f864960fb324b07d192583e4c92c1f064960f7324b07b192583d4c92c1e864960f3324b079192583c4c92c1e064960ef324b077192583b4c92c1d864960eb (by decide +kernel)))
  · exact certify 177 9063 (by decide +kernel)
      (chain (piece 177 9063 92687498 73 0x65162ea328b17499458ba0ca2c5ce65162e6328b17299458b90ca2c5c665162e2328b17099458b80ca2c5be65162de328b16e99458b70ca2c5b665162da328b16c99458b60ca2c5ae65162d6328b16a99458b50ca2c5a665162d2328b16899458b40ca2c59e65162ce328b16699458b30cb2c59665162ca32cb16499658b20ca2c58e65962c632cb16299458b10cb2c58665162c232cb16099658b00cb2c57e68162bb340b15499e58a5ccf2c5126716279338b13519e58970d02c4a2671624632cb01f18e580e0c92c064661602c30cb0141765809ccb2cc426715e1d328af0c9966305cb12bc306615c162f0ae0996c57048cc2d0205f15a0f304ac0696e56030c42ac145f95609 (by decide +kernel))
      (piece 177 92687498 2124000000 24 0x320b18119458c04ca2c60065162ff328b17f19458bf4ca2c5f865162fb328b17d19458be4ca2c5f065162f7328b17b19458bd4ca2c5e865162f3328b17919458bc4ca2c5e065162ef328b17719458bb4ca2c5d865162eb (by decide +kernel)))
  · exact certify 178 9752 (by decide +kernel)
      (chain (piece 178 9752 55138657 68 0x32cb27319659394cb2c9c865964e332cb27119659384cb2c9c065964df32cb26f19659374cb2c9b866164db32cb26d19659364cb2c9b065964d732cb26b19659354cb2c9a865964d332cb26919659344cc2c9a066164cf32cb26719659334cc2c99866164cb330b26519859324cc2c99066164c7330b26319859314cc2c98866964c3330b26119859304cc2c98066164bf344b25d9a65929cd42c9266916484350b23a1a459188d22c8ae6a16449340b2209a2588e0cf2c46268962292f0b11417c58898ca2e842669601e328b00d17c58060d12bc2a5d15e1331cae0898a5703cc22b41a5c15a0c314b80519a61824b02b0146017009 (by decide +kernel))
      (piece 178 55138657 2136000000 28 0x324b28119659404cb2ca0065964ff32cb27f196593f4cb2c9f865964fb32cb27d196593e4cb2c9f065964f732cb27b196593d4cb2c9e865964f332cb279196593c4cb2c9e065964ef32cb277196593b4cb2c9d865964eb32cb275196593a4cb2c9d065964e7 (by decide +kernel)))
  · exact certify 179 10915 (by decide +kernel)
      (chain (piece 179 10915 72369305 67 0x19a59ba0cd2cdce66966e6334b37299a59b90cd2cdc666966e2334b37099a59b80cd2cdbe66966de334b36e99a59b70cd2cdb666966da334b36c99a59b60cd2cdae66966d6334b36a99a59b50cd2cda666966d2334b36899a59b40cd2cd9e66966ce334b36699a59b30cd2cd9666966ca334b36499a59b20cd2cd8e66966c6334b36299a59b10ce2cd8666966c2334b36099a59b00cd2cd7e69166bc344b3551a059a60d22cd14691667a348b3351a259970d02cca6689664733cb21f194590e0d02c862679642a300b21417e59098cb2c442671621c340b10c19e58058be2c0266416e11314af0818e57838bf2b818631720a (by decide +kernel))
      (piece 179 72369305 2148000000 26 0xca2ce046696701334b38019a59bfccd2cdfc66966fd334b37e19a59beccd2cdf466966f9334b37c19a59bdccd2cdec66966f5334b37a19a59bcccd2cde466966f1334b37819a59bbccd2cddc66966ed334b37619a59baccd2cdd466966e9 (by decide +kernel)))
  · exact certify 180 11210 (by decide +kernel)
      (chain (piece 180 11210 33122534 61 0x67168e2338b47099c5a380ce2d1be67168de338b46e99c5a370ce2d1b667168da338b46c99c5a360ce2d1ae67168d6338b46a99c5a350ce2d1a667168d2338b46899c5a340ce2d19e67168ce338b46699c5a330ce2d19667168ca338b46499c5a320ce2d18e67168c6338b46299c5a310cf2d18667168c2338b46099c5a300ce2d17e6a168bb354b4539ae5a24cd72d1066b16873358b4309ac5a154d72d0906a9663e350b31b9a2598bcca2cc525f1662834cb6111a059078cc2c8346096418324b10b98658850cd300226718610334b00798857834ba2dc186817c0a (by decide +kernel))
      (piece 180 33122534 2160000000 32 0x32cb48119c5a404ce2d20067168ff338b47f19c5a3f4ce2d1f867168fb338b47d19c5a3e4ce2d1f067168f7338b47b19c5a3d4ce2d1e867168f3338b47919c5a3c4ce2d1e067168ef338b47719c5a3b4ce2d1d867168eb338b47519c5a3a4ce2d1d067168e7338b47319c5a394ce2d1c867168e3 (by decide +kernel)))
  · exact certify 181 9275 (by decide +kernel)
      (chain (piece 181 9275 56225133 66 0xcf2d5cc6796ae533cb57219e5ab8ccf2d5c46796ae133cb57019e5ab7ccf2d5bc6796add33cb56e19e5ab6ccf2d5b46796ad933cb56c19e5ab5ccf2d5ac6796ad533cb56a19e5ab4ccf2d5a46796ad133cb56819e5ab3ccf2d59c6796acd33cb56619e5ab2ccf2d5946796ac933cb56419e5ab1ccf2d58c6796ac533cb5621a05ab0ccf2d5846796ac133cb56019e5aafcd42d5786a16aaa34cb54c1a25aa2cd42d4f86a16a6c33cb52f9a45a954d32d4926796a42348b41d99c5a0d0d12d05a6616828348b31199e59878cb2cc366216618328b20b98859050ce2dc22679620f314b30697c58030c82bc146195e09 (by decide +kernel))
      (piece 181 56225133 2172000000 28 0x330b58119e5ac04cf2d6006796aff33cb57f19e5abf4cf2d5f86796afb33cb57d19e5abe4cf2d5f06796af733cb57b19e5abd4cf2d5e86796af333cb57919e5abc4cf2d5e06796aef33cb57719e5abb4cf2d5d86796aeb33cb57519e5aba4cf2d5d06796ae7 (by decide +kernel)))
  · exact certify 182 11210 (by decide +kernel)
      (chain (piece 182 11210 64410736 67 0x1a05b39cd02d9cc6816ce5340b6721a05b38cd02d9c46816ce1340b6701a05b37cd02d9bc6816cdd340b66e1a05b36cd02d9b46816cd9340b66c1a05b35cd02d9ac6816cd5340b66a1a05b34cd02d9a46816cd1340b6681a05b33cd02d99c6816ccd340b6661a05b32cd02d9946816cc9344b6641a05b31cd02d98c6816cc5340b6621a25b30cd02d9846816cc1340b6601a05b2fcd52d9786a96caa350b64c1aa5b228d52d8f46916c6b348b62f1a85b150d12d8926816c4234cb51d9a85c0ccd12d45a6716a2834cb81199a5a07cc52d0386696819344b30b97c59854be2cc266616411324b20798e58834bc2c4186497c0a (by decide +kernel))
      (piece 182 64410736 2184000000 27 0x19c5b408d02da026816d00340b67f9a05b3f8d02d9fa6816cfc340b67d9a05b3e8d02d9f26816cf8340b67b9a05b3d8d02d9ea6816cf4340b6799a05b3c8d02d9e26816cf0340b6779a05b3b8d02d9da6816cec340b6759a05b3a8d02d9d26816ce8 (by decide +kernel)))
  · exact certify 183 10441 (by decide +kernel)
      (chain (piece 183 10441 38309909 62 0xd12ddc66896ee2344b7709a25bb80d12ddbe6896ede344b76e9a25bb70d12ddb66896eda344b76c9a25bb60d12ddae6896ed6344b76a9a25bb50d12dda66896ed2344b7689a25bb40d12dd9e6896ece344b7669a25bb30d12dd966896eca344b7649a45bb20d12dd8e6896ec6344b7629a25bb10d22dd866896ec2348b7609a25bb00d12dd7e6b96ebb35cb7549ae5ba58d52dd126b96e7834cb7351ac5b970d72dca26a96e46348b61f19c5b0e0d52d8626996c2a310b6141aa5a88cd12d43c6816a1a310b50c1a65a058c32d0266697411348b30799059034d02c4166618a09 (by decide +kernel))
      (piece 183 38309909 2196000000 31 0x19e5bc08d12de026896f00344b77f9a25bbf8d12ddfa6896efc344b77d9a25bbe8d12ddf26896ef8344b77b9a25bbd8d12ddea6896ef4344b7799a25bbc8d12dde26896ef0344b7779a25bbb8d12ddda6896eec344b7759a25bba8d12ddd26896ee8344b7739a25bb98d12ddca6896ee4 (by decide +kernel)))
  · exact certify 184 9434 (by decide +kernel)
      (chain (piece 184 9434 33765690 62 0xd22e1c469170e1348b8701a45c37cd22e1bc69170dd348b86e1a45c36cd22e1b469170d9348b86c1a45c35cd22e1ac69170d5348b86a1a45c34cd22e1a469170d1348b8681a45c33cd22e19c69170cd348b8661a65c32cd22e19469970c934cb8641a45c31cd22e18c69970c5348b8621a85c30cd22e18469970c134cb8601a65c2fcd82e1766c170a9360b84b1ac5c224d82e0f06a1706a35cb82e1b05c144d62e08c6996e3e33cb71c1ac5b8c4d52dc546296e28358b81199a5b07cd62d8366416c18354b50b1805a850d22d022659680f324b3069a25f02cc52e0146696409 (by decide +kernel))
      (piece 184 33765690 2208000000 32 0x340b8811a45c404d22e20069170ff348b87f1a45c3f4d22e1f869170fb348b87d1a45c3e4d22e1f069170f7348b87b1a45c3d4d22e1e869170f3348b8791a45c3c4d22e1e069170ef348b8771a45c3b4d22e1d869170eb348b8751a45c3a4d22e1d069170e7348b8731a45c394d22e1c869170e3 (by decide +kernel)))
  · exact certify 185 9434 (by decide +kernel)
      (chain (piece 185 9434 26104709 62 0xd32e5c069972df34cb96f1a65cb74d32e5b869972db34cb96d1a65cb64d32e5b069972d734cb96b1a65cb54d32e5a869972d334cb9691a65cb44d32e5a06a172cf34cb9671a65cb34d42e5986a172cb350b9651a85cb24d42e5906a172c7350b9631a85cb14d42e5886a972c334cb9611a85cb04d42e5806a172bf364b95e1b05caa8d72e5306c9728a364b93d1b25c9a8d62e4ba6c97253360b9239ac5c0f8d02e0706b97031358b8151785c0a4c32e0506b97623340b70f9ae5b86cc32dc326a98e1733cb60b18a5b04ccf2e8226916a0f328b4069a45982cba2d8146596409 (by decide +kernel))
      (piece 185 26104709 2220000000 34 0xd12e604699730134cb9801a65cbfcd32e5fc69972fd34cb97e1a65cbecd32e5f469972f934cb97c1a65cbdcd32e5ec69972f534cb97a1a65cbccd32e5e469972f134cb9781a65cbbcd32e5dc69972ed34cb9761a65cbacd32e5d469972e934cb9741a65cb9cd32e5cc69972e534cb9721a65cb8cd32e5c469972e1 (by decide +kernel)))
  · exact certify 186 10856 (by decide +kernel)
      (chain (piece 186 10856 26352147 61 0x6a974e0354ba6f9aa5d378d52e9ba6a974dc354ba6d9aa5d368d52e9b26a974d8354ba6b9aa5d358d52e9aa6a974d4354ba699aa5d348d52e9a26a974d0354ba679aa5d338d52e99a6a974cc354ba659aa5d328d52e9926a974c8354ba639aa5d318d52e98a6a974c4358ba619aa5d308d52e9826a974c0354ba5f9b45d2f0da2e9546c17498368ba451b45d1e8da2e8d46c9745c368ba291b25d118d52e47c6917238360b9189ae5c8a8c82e4506c17023354b80f1a65c068c72e0306796e17324b70a1a85c844d12d81e6596a0d34cbe0598a5e028b62d0165d9700a (by decide +kernel))
      (piece 186 26352147 2232000000 34 0xd22ea046a97501354ba801aa5d3fcd52e9fc6a974fd354ba7e1aa5d3ecd52e9f46a974f9354ba7c1aa5d3dcd52e9ec6a974f5354ba7a1aa5d3ccd52e9e46a974f1354ba781aa5d3bcd52e9dc6a974ed354ba761aa5d3acd52e9d46a974e9354ba741aa5d39cd52e9cc6a974e5354ba721aa5d38cd52e9c46a974e1 (by decide +kernel)))
  · exact certify 187 10123 (by decide +kernel)
      (chain (piece 187 10123 23222638 60 0x358bb6f9ac5db78d62edba6b176dc358bb6d9ac5db68d62edb26b176d8358bb6b9ac5db58d62edaa6b176d4358bb699ac5db48d62eda26b176d0358bb679ac5db38d62ed9a6b176cc358bb659ac5db28d62ed926b176c8358bb639ac5db18d62ed8a6b176c435cbb619ac5db08d62ed826b176c0358bb5f9b65daf0db2ed546d1769836cbb451b65d9e8d72ecd86c1765e368bb2a1ac5d924d62e8846c1743b368ba199b25d0b0ce2e8506c97223358b90f1aa5c868c82e4306817017328b80a1aa62044d32dc206896c0e2f0b6069a85a82cbc2d4146517e09 (by decide +kernel))
      (piece 187 23222638 2244000000 35 0x1a65dc08d62ee026b17700358bb7f9ac5dbf8d62edfa6b176fc358bb7d9ac5dbe8d62edf26b176f8358bb7b9ac5dbd8d62edea6b176f4358bb799ac5dbc8d62ede26b176f0358bb779ac5dbb8d62edda6b176ec358bb759ac5dba8d62edd26b176e8358bb739ac5db98d62edca6b176e4358bb719ac5db88d62edc26b176e0 (by decide +kernel)))
  · exact certify 188 10856 (by decide +kernel)
      (chain (piece 188 10856 30323815 62 0xd72f1c26b978e035cbc6f9ae5e378d72f1ba6b978dc35cbc6d9ae5e368d72f1b26b978d835cbc6b9ae5e358d72f1aa6b978d435cbc699ae5e348d72f1a26b978d035cbc679ae5e338d72f19a6b978cc35cbc659ae5e328d72f1926b978c835cbc639ae5e318d72f18a6b978c4360bc619ae5e308d72f1826b978c035cbc5f9b85e2f0da2f1566e17899368bc459b85e1f0dc2f0d86d1785e36cbc2a1ae5e124d72ec846c9763b36cbb199b45d8b0cf2ec506d1742333cba0f9985d070cb2e8346497418348b90b9885c854c42e4266917011340b80799a5b834d52f816629700a (by decide +kernel))
      (piece 188 30323815 2256000000 33 0x6a1790235cbc809ae5e400d72f1fe6b978fe35cbc7e9ae5e3f0d72f1f66b978fa35cbc7c9ae5e3e0d72f1ee6b978f635cbc7a9ae5e3d0d72f1e66b978f235cbc789ae5e3c0d72f1de6b978ee35cbc769ae5e3b0d72f1d66b978ea35cbc749ae5e3a0d72f1ce6b978e635cbc729ae5e390d72f1c66b978e2 (by decide +kernel)))
  · exact certify 189 7363 (by decide +kernel)
      (chain (piece 189 7363 1486728 38 0xd82f5946c17ac9364bd641b05eb1cd82f58c6c17ac5360bd621b25eb0cd82f5846c17ac1360bd601b05eafced2f5647697a9a3acbd421d85e9bce72f4b87697a4c3acbc1f9d45e0d4de2f05a65178293acbb111c25d870dc2ec306997417314ba0a98c5d04ce32e420619720f338b8069bc5b828cc2d8126718a08388df031865a820c62d40e6998e05 (by decide +kernel))
      (piece 189 1486728 2268000000 56 0x354bd811b05ec04d82f6006c17aff360bd7f1b05ebf4d82f5f86c17afb360bd7d1b05ebe4d82f5f06c17af7360bd7b1b05ebd4d82f5e86c17af3360bd791b05ebc4d82f5e06c17aef360bd771b05ebb4d82f5d86c17aeb360bd751b05eba4d82f5d06c17ae7360bd731b05eb94d82f5c86c17ae3360bd711b05eb84d82f5c06c17adf360bd6f1b05eb74d82f5b86c17adb360bd6d1b05eb64d82f5b06c17ad7360bd6b1b05eb54d82f5a86c17ad3360bd691b05eb44d82f5a06c17acf360bd671b05eb34d82f5986c17acb (by decide +kernel)))
  · exact certify 190 11590 (by decide +kernel)
      (chain (piece 190 11590 18118849 58 0xd92f9ba6c97cdc364be6d9b25f368d92f9b26c97cd8364be6b9b25f358d92f9aa6c97cd4364be699b25f348d92f9a26c97cd0364be679b25f338d92f99a6c97ccc364be659b25f328d92f9926d17cc8364be639b25f318d92f98a6c97cc4368be619b25f308da2f9826c97cc0364be5f9be5f2ecdf2f9526f97c96374be449be5f1e0db2f8d46e17c5d37cbe299bc5f11cdc2f47c6b17a38374bd189b65e8a8cc2f4506e97823364bc0f1b05e068cb2ec306997617318bb0a9865d850d92e822691740f33cb9069b06582cd2314145f97c0b (by decide +kernel))
      (piece 190 18118849 2280000000 37 0x6b97d02364be809b25f400d92f9fe6c97cfe364be7e9b25f3f0d92f9f66c97cfa364be7c9b25f3e0d92f9ee6c97cf6364be7a9b25f3d0d92f9e66c97cf2364be789b25f3c0d92f9de6c97cee364be769b25f3b0d92f9d66c97cea364be749b25f3a0d92f9ce6c97ce6364be729b25f390d92f9c66c97ce2364be709b25f380d92f9be6c97cde (by decide +kernel)))
  · exact certify 191 10915 (by decide +kernel)
      (chain (piece 191 10915 18202346 58 0xda2fdba6d17edc368bf6d9b45fb68da2fdb26d17ed8368bf6b9b45fb58da2fdaa6d17ed4368bf699b45fb48da2fda26d17ed0368bf679b45fb38da2fd9a6d17ecc368bf659b45fb28db2fd926d97ec8368bf639b45fb18db2fd8a6d17ec4370bf619b45fb08db2fd826d97ec036cbf5f9c05faf0df2fd546f17e98380bf451c05f9e8e02fcd46f97e5c380bf291be5f918db2f87c6b97c38378be189ba5f0a8cd2f8506f17a23368bd0f1b25e868c62f4326e1781731cbc0a9885e050da2ec22699760f32cba071805d034d92f016619720a (by decide +kernel))
      (piece 191 18202346 2292000000 37 0x6c17f02368bf809b45fc00da2fdfe6d17efe368bf7e9b45fbf0da2fdf66d17efa368bf7c9b45fbe0da2fdee6d17ef6368bf7a9b45fbd0da2fde66d17ef2368bf789b45fbc0da2fdde6d17eee368bf769b45fbb0da2fdd66d17eea368bf749b45fba0da2fdce6d17ee6368bf729b45fb90da2fdc66d17ee2368bf709b45fb80da2fdbe6d17ede (by decide +kernel)))
  · exact certify 192 10974 (by decide +kernel)
      (chain (piece 192 10974 12332109 58 0xdb301b46d980d936cc06c1b66035cdb301ac6d980d536cc06a1b66034cdb301a46d980d136cc0681b86033cdb3019c6d980cd36cc0661b86032cdc301946e180c9370c0641b86031cdc3018c6e180c5370c0621ba6030cdb301846e180c1370c0601b8602fce13017870980aa37cc04c1c260228e1300f4709806a380c02e1c260148e03008c6d97e3f368bf1c1be5f8c4de2fc546717e2837cbe119a65f07cdf2f8366818618370bd0b9885e858c92f4286d99c11374d8081945e044ca2f020631780f330bb071825d834da2f816629740a (by decide +kernel))
      (piece 192 12332109 2304000000 40 0x364c0811b660404db302006d980ff36cc07f1b6603f4db301f86d980fb36cc07d1b6603e4db301f06d980f736cc07b1b6603d4db301e86d980f336cc0791b6603c4db301e06d980ef36cc0771b6603b4db301d86d980eb36cc0751b6603a4db301d06d980e736cc0731b660394db301c86d980e336cc0711b660384db301c06d980df36cc06f1b660374db301b86d980db (by decide +kernel)))
  · exact certify 193 10857 (by decide +kernel)
      (chain (piece 193 10857 175531 14 0x101304e67f1825a3f8c1231f4600e0eb3005e7e97e243d4bf0e1c25f060d62f82e7917a11354c3079a862838ec2ec16799ce08 (by decide +kernel))
      (chain (piece 193 175531 2565973 10 0xfb3059a7e182cb3f0c1649f860b1cfc3058a7e982c33f0c1609f860afd013055c801828e (by decide +kernel))
      (chain (piece 193 2565973 46008551 11 0x1f660b8cfb305c27d982df3ecc16e9f660b6cfb305b27d982d73ecc16a9f660b4cfb305a27e182cf (by decide +kernel))
      (chain (piece 193 46008551 822188401 11 0x1f660be4fb305ee7d982f53ecc1799f660bc4fb305de7d982ed3ecc1759f660ba4fb305ce7d982e5 (by decide +kernel))
      (piece 193 822188401 2316000000 4 0x3e0c1809f660bfcfb305fa7d982fb (by decide +kernel))))))
  · exact certify 194 11092 (by decide +kernel)
      (chain (piece 194 11092 12501042 55 0x1bc61368de309b26f184d8378c26b9bc61358de309aa6f184d4378c2699bc61348de309a26f184d0378c2679bc61338de3099a6f184cc378c2659bc61328de309926f184c8378c2639bc61318de3098a6f184c437cc2619bc61308de309826f184c0378c25f9c6612f0e330954711849838cc2451c6611e8e0308d6701845e388c22a1bc61124de30484701823b388c1199c2608b0ca304526f9882536cc0109be60070db300326397e1835cbf0b9be5f048df2f8206417c0f338bd071865e834dc2f816629780a (by decide +kernel))
      (piece 194 12501042 2328000000 40 0x36cc2811bc61404de30a006f184ff378c27f1bc613f4de309f86f184fb378c27d1bc613e4de309f06f184f7378c27b1bc613d4de309e86f184f3378c2791bc613c4de309e06f184ef378c2771bc613b4de309d86f184eb378c2751bc613a4de309d06f184e7378c2731bc61394de309c86f184e3378c2711bc61384de309c06f184df378c26f1bc61374de309b86f184db (by decide +kernel)))
  · exact certify 195 11151 (by decide +kernel)
      (chain (piece 195 11151 11014193 54 0xdf30db26f986d837cc36b9be61b58df30daa6f986d437cc3699be61b48df30da26f986d037cc3679be61b38df30d9a6f986cc37cc3659be61b28df30d926f986c837cc3639be61b18df30d8a6f986c4380c3619be61b08df30d826f986c037cc35f9ca61aece530d52729869638cc3449ca619e0e130cd4721865c394c3289c661918de3087e6e9843838cc2189c2610a8d1320506d98225380c1101b260870dc304326418018360c00b9c063848d92fc226c17e0f33cbe071885f034de2f4166217a0a (by decide +kernel))
      (piece 195 11014193 2340000000 41 0x6e1870237cc3809be61c00df30dfe6f986fe37cc37e9be61bf0df30df66f986fa37cc37c9be61be0df30dee6f986f637cc37a9be61bd0df30de66f986f237cc3789be61bc0df30dde6f986ee37cc3769be61bb0df30dd66f986ea37cc3749be61ba0df30dce6f986e637cc3729be61b90df30dc66f986e237cc3709be61b80df30dbe6f986de37cc36e9be61b70df30db66f986da (by decide +kernel)))
  · exact certify 196 11210 (by decide +kernel)
      (chain (piece 196 11210 7465696 52 0x380c46b1c062354e0311a870188d3380c4691c062344e0311a070188cf380c4671c062334e03119870188cb380c4651c062324e13119070188c7380c4631c062314e03118870988c3380c4611c062304e03118070188bf398c45d9cc622a4e53112e7318889398c43c1c4621a8e5310b87318852394c4231c2618f8dd30c707218631380c315992618a4e430848721841f390c20d9aa60860d93042e7098012384c9081a86003cd02fc1c6297e0d37cd2059b46a828cf2f8166297c0a (by decide +kernel))
      (piece 196 7465696 2352000000 44 0x374c4811c062404e03120070188ff380c47f1c0623f4e0311f870188fb380c47d1c0623e4e0311f070188f7380c47b1c0623d4e0311e870188f3380c4791c0623c4e0311e070188ef380c4771c0623b4e0311d870188eb380c4751c0623a4e0311d070188e7380c4731c062394e0311c870188e3380c4711c062384e0311c070188df380c46f1c062374e0311b870188db380c46d1c062364e0311b070188d7 (by decide +kernel)))
  · exact certify 197 11269 (by decide +kernel)
      (chain (piece 197 11269 1766925 37 0x7098acb384c5651c262b24e2315907098ac7384c5631c262b14e1315887118ac3384c5611c462b04e1315807098abf3c4c55b9e262a80f1315167718a783bcc5329dc6295cf131490781883d3bcc41a1c4620b8d13105474986243b8c30f1d461064c9308306d98417388c7091d273840c6304247119410354c0079a060038e6358166f17e0a (by decide +kernel))
      (chain (piece 197 1766925 2102442975 54 0xe1316027098b00384c57f9c262bf8e1315fa7098afc384c57d9c262be8e1315f27098af8384c57b9c262bd8e1315ea7098af4384c5799c262bc8e1315e27098af0384c5779c262bb8e1315da7098aec384c5759c262ba8e1315d27098ae8384c5739c262b98e1315ca7098ae4384c5719c262b88e1315c27098ae0384c56f9c262b78e1315ba7098adc384c56d9c262b68e1315b27098ad8384c56b9c262b58e1315aa7098ad4384c5699c262b48e1315a27098ad0384c5679c262b38e13159a7098acc (by decide +kernel))
      (piece 197 2102442975 2364000000 1 0x6f18b02 (by decide +kernel))))
  · exact certify 198 11564 (by decide +kernel)
      (chain (piece 198 11564 6606206 49 0x7118cd5388c66a1c46334ce2319a47118cd1388c6681c46333ce23199c7118ccd388c6661c46332ce2319947198cc938cc6641c46331ce23198c7198cc5388c6621c86330ce2319847198cc138cc6601c6632fce8319787418caa398c64c1d063228e8318f47418c6a39cc62e1d063148e73148c7118a3e37cc51c1cc628c4e3314567299e26390c4111c062078e1310346a18618370c30b9c861048e331420679820f344c10718e60834e1344166c9880a (by decide +kernel))
      (piece 198 6606206 2376000000 45 0x7018d02388c6809c463400e2319fe7118cfe388c67e9c4633f0e2319f67118cfa388c67c9c4633e0e2319ee7118cf6388c67a9c4633d0e2319e67118cf2388c6789c4633c0e2319de7118cee388c6769c4633b0e2319d67118cea388c6749c4633a0e2319ce7118ce6388c6729c463390e2319c67118ce2388c6709c463380e2319be7118cde388c66e9c463370e2319b67118cda388c66c9c463360e2319ae7118cd6 (by decide +kernel)))
  · exact certify 199 14819 (by decide +kernel)
      (chain (piece 199 14819 11211757 53 0x7198ed938cc76c1c663b5ce331dac7198ed538cc76a1c663b4ce331da47198ed138cc7681c663b3ce331d9c7198ecd38cc7661c863b2ce431d947218ec9390c7641c863b1ce431d8c7218ec5390c7621ca63b0ce331d847218ec1390c7601c863afce931d787498eaa39cc74c1d263a28e931cf47318e6b398c72f1d063950e431c927218c42398c61d9d0630cce7318586798c29394c5129c862880dd31438709881932cc40c1ba6585cd33102c6e98e12364c3089a461840cd3081e691960e (by decide +kernel))
      (piece 199 11211757 2388000000 41 0x7098f0238cc7809c663c00e331dfe7198efe38cc77e9c663bf0e331df67198efa38cc77c9c663be0e331dee7198ef638cc77a9c663bd0e331de67198ef238cc7789c663bc0e331dde7198eee38cc7769c663bb0e331dd67198eea38cc7749c663ba0e331dce7198ee638cc7729c663b90e331dc67198ee238cc7709c663b80e331dbe7198ede38cc76e9c663b70e331db67198eda (by decide +kernel)))
  · exact certify 200 11446 (by decide +kernel)
      (chain (piece 200 11446 6693899 50 0xe5321aa72990d4394c8699ca64348e5321a272990d0394c8679ca64338e53219a72990cc394c8659ca64328e53219272990c8394c8639ca64318e53218a72990c4398c8619ca64308e53218272990c0394c85f9d6642eceb3215275990963a4c8449d6641e0eb320d2729905c3acc8289d263918e431c7c7098e383a4c7189c2638b0e93284e7498c21398c60e1b063068d6314306f18a17344c50a9b462048e631020671860f350c30719261834e330816649840a (by decide +kernel))
      (piece 200 6693899 2400000000 45 0x7119102394c8809ca64400e5321fe72990fe394c87e9ca643f0e5321f672990fa394c87c9ca643e0e5321ee72990f6394c87a9ca643d0e5321e672990f2394c8789ca643c0e5321de72990ee394c8769ca643b0e5321d672990ea394c8749ca643a0e5321ce72990e6394c8729ca64390e5321c672990e2394c8709ca64380e5321be72990de394c86e9ca64370e5321b672990da394c86c9ca64360e5321ae72990d6 (by decide +kernel)))
  · exact certify 201 11233 (by decide +kernel)
      (chain (piece 201 11233 137544 12 0x420c92d21064118fe320747a19030414cb1321263874ed318308218e123a4c5081ea61830de30c147a9de08 (by decide +kernel))
      (chain (piece 201 137544 1579598 9 0x83192c941cc963a0c64b15073258683192c1418c95fa1864ab90b3251c8599273 (by decide +kernel))
      (chain (piece 201 1579598 16824854 9 0x83192db418c96ca0c64b5d06325aa83192d3418c968a0c64b3d063259a83192cb (by decide +kernel))
      (chain (piece 201 16824854 178115198 9 0x83192ed418c975a0c64ba506325ce83192e5418c971a0c64b8506325be83192dd (by decide +kernel))
      (chain (piece 201 178115198 1883790218 9 0x83192ff418c97ea0c64bed06325f283192f7418c97aa0c64bcd06325e283192ef (by decide +kernel))
      (piece 201 1883790218 2412000000 1 0x8199301 (by decide +kernel)))))))
  · exact certify 202 11468 (by decide +kernel)
      (chain (piece 202 11468 138065 14 0x109328b48519246410c91c1ec648bd0932048809901c3acc70c1f66304ce1318227018a0f3a4e10619e62838ec310167f9e808 (by decide +kernel))
      (chain (piece 202 138065 1219944 8 0x420ca63a1065315093298684194c1420ca5fa1a652b90c3291c8699473 (by decide +kernel))
      (chain (piece 202 1219944 12989833 9 0x83994d941cca6ba0e6535507329a683994d141cca67a0e65335073299684194c9 (by decide +kernel))
      (chain (piece 202 12989833 137573459 9 0x83994eb41cca74a0e6539d07329ca83994e341cca70a0e6537d07329ba83994db (by decide +kernel))
      (chain (piece 202 137573459 1455044081 9 0x83994fd41cca7da0e653e507329ee83994f541cca79a0e653c507329de83994ed (by decide +kernel))
      (piece 202 1455044081 2424000000 2 0x10432a0283994ff (by decide +kernel)))))))
  · exact certify 203 11327 (by decide +kernel)
      (chain (piece 203 11327 139107 13 0x859965a42cca2320c650e0f232860829a227400c90f9f6640650433c267598e11384cc079e262830e0314147c1e208 (by decide +kernel))
      (chain (piece 203 139107 1224565 8 0x424cb63a1265b150a32d8684996c1424cb5fa1c65ab90d32d1c8719673 (by decide +kernel))
      (chain (piece 203 1224565 13039224 9 0x84196d9420cb6ba1065b550832da684196d1424cb67a1065b350932d9684996c9 (by decide +kernel))
      (chain (piece 203 13039224 138096552 9 0x84196eb420cb74a1065b9d0832dca84196e3420cb70a1065b7d0832dba84196db (by decide +kernel))
      (chain (piece 203 138096552 1460576568 9 0x84196fd420cb7da1065be50832dee84196f5420cb79a1065bc50832dde84196ed (by decide +kernel))
      (piece 203 1460576568 2436000000 2 0x10532e0284196ff (by decide +kernel)))))))
  · exact certify 204 11468 (by decide +kernel)
      (chain (piece 204 11468 106396 17 0x861964641ccb1c1f2658bd0b32848819941c398c90c9a064861083202475190103e0e3061a263838d9340187299c0b354d00520c80020cc318147c9e808 (by decide +kernel))
      (chain (piece 204 106396 943502 8 0x428cc62a166630d0a3318285198bf440cc5721e662390f330e6861985a (by decide +kernel))
      (chain (piece 204 943502 10107202 9 0x85198d7428cc6aa146634d0a331a285198cf428cc66a146632d0a3319285998c7 (by decide +kernel))
      (chain (piece 204 10107202 107061542 9 0x85198e9428cc73a14663950a331c685198e1428cc6fa14663750a331b685198d9 (by decide +kernel))
      (chain (piece 204 107061542 1132378226 9 0x85198fb428cc7ca14663dd0a331ea85198f3428cc78a14663bd0a331da85198eb (by decide +kernel))
      (piece 204 1132378226 2448000000 3 0x20c664050a331fe85198fd (by decide +kernel)))))))
  · exact certify 205 11421 (by decide +kernel)
      (chain (piece 205 11421 140149 13 0x8699a5a42ccc23a16660e0f4330608599626434cb0e1de6506109324246e19211360c9081f267030e331c16819e608 (by decide +kernel))
      (chain (piece 205 140149 1238428 8 0x430cd63a1866b150d335868619ac1430cd5fa2266ab9103351c8899a73 (by decide +kernel))
      (chain (piece 205 1238428 13187397 9 0x8599ad942ccd6ba1666b550b335a68599ad142ccd67a1666b350b335968619ac9 (by decide +kernel))
      (chain (piece 205 13187397 139665831 9 0x8599aeb42ccd74a1666b9d0b335ca8599ae342ccd70a1666b7d0b335ba8599adb (by decide +kernel))
      (chain (piece 205 139665831 1477174029 9 0x8599afd42ccd7da1666be50b335ee8599af542ccd79a1666bc50b335de8599aed (by decide +kernel))
      (piece 205 1477174029 2460000000 2 0x108336028599aff (by decide +kernel)))))))
  · exact certify 206 11468 (by decide +kernel)
      (chain (piece 206 11468 376892 23 0x1d8672fd02339648119c9b404ce42202671bcfb338b88119c4c400cd1f9fe668d4e63345e7099a2b3d0cc129f666078f532c3269196183ecca0a1d46d844eb328206a9920f3b4d0061ca6402ccf31c147d1e808 (by decide +kernel))
      (chain (piece 206 376892 182126645 47 0x1d6673b8eb339da7599cec3acce759d6673a8eb339d27599ce83acce739d667398eb339ca7599ce43acce719d667388eb339c27599ce03acce6f9d667378eb339ba7599cdc3acce6d9d667368eb339b27599cd83acce6b9d667358eb339aa7599cd43acce699d667348eb339a27599cd03acce679d667338eb3399a7599ccc3b0ce659d867328ec339927619cc83b0ce639d867318ec3398a7619cc43b4ce619d667308ec339827619cc0 (by decide +kernel))
      (piece 206 182126645 2472000000 20 0x3a4ce811d667404eb33a007599cff3acce7f1d6673f4eb339f87599cfb3acce7d1d6673e4eb339f07599cf73acce7b1d6673d4eb339e87599cf33acce791d6673c4eb339e07599cef (by decide +kernel))))
  · exact certify 207 11800 (by decide +kernel)
      (chain (piece 207 11800 432051 24 0x3b4cf601da67afd0333d648199e9b404cf429fc679c50233cb88199e4c404ce1f9fe670d8e93385e6f19c2c3e4cd129fa66878f63303269998183f0d30a1ea65844da328207d9c80c348ca071ba64830dd32416681900a (by decide +kernel))
      (chain (piece 207 432051 182901652 46 0xec33ddc7619eed3b0cf761d867bacec33dd47619ee93b4cf741d867b9cec33dcc7619ee53b0cf721da67b8cec33dc47619ee13b0cf701d867b7cec33dbc7619edd3b0cf6e1da67b6ced33db47699ed93b4cf6c1d867b5cec33dac7699ed53b4cf6a1da67b4ced33da47699ed13b4cf681da67b3ced33d9c7699ecd3b4cf661da67b2ced33d947699ec93b4cf641da67b1ced33d8c7699ec53b4cf621dc67b0ced33d847699ec1 (by decide +kernel))
      (piece 207 182901652 2484000000 20 0x3a8cf811d867c04ec33e007619eff3b0cf7f1d867bf4ec33df87619efb3b0cf7d1d867be4ec33df07619ef73b0cf7b1d867bd4ec33de87619ef33b0cf791d867bc4ec33de07619eef (by decide +kernel))))
  · exact certify 208 15745 (by decide +kernel)
      (chain (piece 208 15745 565726 24 0x3b8d0611dc68304ee34180771a0bf414d05920a682690334108821a06f3f8d02e208681310333c7e8019e363a8cf179c6678acf9338487d99c1e3dccd0c9a866860fd38828781981237ccc089b665840d632c1e781d60c (by decide +kernel))
      (chain (piece 208 565726 184451666 44 0x3b8d0771dc683b4ee341d8771a0eb3b8d0751dc683a4ee341d0771a0e73b8d0731dc68394ee341c8771a0e33b8d0711dc68384ee341c0771a0df3b8d06f1dc68374ee341b8771a0db3b8d06d1dc68364ee341b0771a0d73b8d06b1dc68354ee341a8771a0d33b8d0691dc68344ee341a0771a0cf3b8d0671dc68334ee34198771a0cb3b8d0651dc68324ee34190771a0c73b8d0631dc68314ee34188779a0c3 (by decide +kernel))
      (piece 208 184451666 2496000000 20 0x3acd0811dc68404ee34200771a0ff3b8d07f1dc683f4ee341f8771a0fb3b8d07d1dc683e4ee341f0771a0f73b8d07b1dc683d4ee341e8771a0f33b8d0791dc683c4ee341e0771a0ef (by decide +kernel))))
  · exact certify 209 11609 (by decide +kernel)
      (chain (piece 209 11609 266978 20 0x418d14d20868a1105344de7f9a25c418d12620a680f90534068731a02f384d0161f867894ff33c3c7719c1a37cce0c1fc69850e13342478198103f4ce061c66582cd2328147f1ee08 (by decide +kernel))
      (chain (piece 209 266978 64916941 41 0x779a2e63bcd1729de68b90ef345c6779a2e23bcd1709de68b80ef345be779a2de3bcd16e9de68b70ef345b6779a2da3bcd16c9de68b60ef345ae779a2d63bcd16a9de68b50ef345a6779a2d23bcd1689de68b40ef3619e7b9a2ce3bcd1669de68b30ef34596779a2ca3bcd1649de68b20ef3458e779a2c63bcd1629de68b10f034586779a2c23bcd1609de68b00ef3457e831a2b2 (by decide +kernel))
      (piece 209 64916941 2508000000 28 0x3b0d1811de68c04ef34600779a2ff3bcd17f1de68bf4ef345f8779a2fb3bcd17d1de68be4ef345f0779a2f73bcd17b1de68bd4ef345e8779a2f33bcd1791de68bc4ef345e0779a2ef3bcd1771de68bb4ef345d8779a2eb3bcd1751de68ba4ef345d0779a2e7 (by decide +kernel))))
  · exact certify 210 11656 (by decide +kernel)
      (chain (piece 210 11656 109473 13 0x889a247444d11c1f4688c10e3404e899a01d3c0cf0ca1a6884cee338226e9aa10380d6079fa68030e533016849f008 (by decide +kernel))
      (chain (piece 210 109473 745525 7 0x2266930d1234982891a4bf460d25722e6923917348e68a1a45a (by decide +kernel))
      (chain (piece 210 745525 6159794 8 0x448d269a2469345123499e891a4cd448d265a2469325123498e891a4c5 (by decide +kernel))
      (chain (piece 210 6159794 50041173 8 0x444d271a226938511349be889a4dd448d26da246936511349ae889a4d5 (by decide +kernel))
      (chain (piece 210 50041173 407394897 8 0x444d279a22693c511349de889a4ed444d275a22693a511349ce889a4e5 (by decide +kernel))
      (piece 210 407394897 2520000000 7 0x21c6940511349fe889a4fd444d27da22693e511349ee889a4f5 (by decide +kernel)))))))
  · exact certify 211 15038 (by decide +kernel)
      (chain (piece 211 15038 384877 19 0x1e269afd0834d64841a69b41cd34220e699bcfa34cbc831a64f3f8d221a00690e0fb34860801a2283fcd110a0a6806ce434030809b0143e8cf089bc6704100384186799c0e (by decide +kernel))
      (chain (piece 211 384877 110582609 43 0x1e269ba8f134dd2789a6e83c4d3739e269b98f134dca789a6e43c4d3719e269b88f134dc2789a6e03c4d36f9e269b78f134dba789a6dc3c4d36d9e269b68f134db2789a6d83c4d36b9e269b58f134daa789a6d43c4d3699e269b48f134da2789a6d03c4d3679e269b38f134d9a789a6cc3c4d3659e269b28f134d92791a6c83c4d3639e269b18f134d8a789a6c43c8d3619e269b08f234d82789a6c0 (by decide +kernel))
      (piece 211 110582609 2532000000 24 0x3b8d3811e269c04f134e00789a6ff3c4d37f1e269bf4f134df8789a6fb3c4d37d1e269be4f134df0789a6f73c4d37b1e269bd4f134de8789a6f33c4d3791e269bc4f134de0789a6ef3c4d3771e269bb4f134dd8789a6eb (by decide +kernel))))
  · exact certify 212 10812 (by decide +kernel)
      (chain (piece 212 10812 271054 18 0x10a35134841a884424d437a066a1710935098849a63e424d31a1d2698bcfb35850831a421418d10d9ca688610234028789a61138ccf0820268030e5348167919809 (by decide +kernel))
      (chain (piece 212 271054 57659162 40 0x3c8d4729e46a390f2351c6791a8e23c8d4709e46a380f2351be791a8de3c8d46e9e46a370f2351b6791a8da3c8d46c9e46a360f2351ae791a8d63c8d46a9e46a350f2351a6791a8d23c8d4689e46a340f23519e791a8ce3c8d4669e46a330f235196791a8ca3ccd4649e66a320f23518e791a8c63ccd4629e46a310f435186791a8c23ccd4609e66a300f33517e851a8b2 (by decide +kernel))
      (piece 212 57659162 2544000000 29 0x779a9023c8d4809e46a400f2351fe791a8fe3c8d47e9e46a3f0f2351f6791a8fa3c8d47c9e46a3e0f2351ee791a8f63c8d47a9e46a3d0f2351e6791a8f23c8d4789e46a3c0f2351de791a8ee3c8d4769e46a3b0f2351d6791a8ea3c8d4749e46a3a0f2351ce791a8e6 (by decide +kernel))))
  · exact certify 213 9553 (by decide +kernel)
      (chain (piece 213 9553 40424 15 0x1f06987cfc348348e9ae133d0d108a0c6783516404127019c0b3b8dd04a3c8d818db3341284a0206384d9041f279818d433010751d206 (by decide +kernel))
      (chain (piece 213 40424 174926 5 0x951aa624a4d4252466a0e0f835062921a624 (by decide +kernel))
      (chain (piece 213 174926 986066 6 0x1163558a8b9aac3458d560a2c6aafd283554e959aa84 (by decide +kernel))
      (chain (piece 213 986066 8096987 8 0x454d56aa2a6ab4d15355a28b1aacf454d566a2c6ab2d16355928b1aac7 (by decide +kernel))
      (chain (piece 213 8096987 65998297 8 0x454d572a2a6ab8d15355c28a9aadf454d56ea2a6ab6d15355b28a9aad7 (by decide +kernel))
      (chain (piece 213 65998297 537216293 8 0x454d57aa2a6abcd15355e28a9aaef454d576a2a6abad15355d28a9aae7 (by decide +kernel))
      (piece 213 537216293 2556000000 6 0x112356028a9aaff454d57ea2a6abed15355f28a9aaf7 (by decide +kernel))))))))
  · exact certify 214 10918 (by decide +kernel)
      (chain (piece 214 10918 1291885 35 0x1ea6b320f53598e7a9acc63d4d6629ea6b310f6359867a9acc23d4d6609ea6b300f53597e7e1acbb3f8d6539fe6b24cfd359087f9ac743f0d6311f86b15cfe354947d1aa413e8d51c1f26a8c4eb3545a791ac283f4d4111e46a078f334c34721a6183ecd20a9d069048e534822711a2103d4e0069dc68030e533c167799c09 (by decide +kernel))
      (chain (piece 214 1291885 319399172 42 0xf4359e47a1acf13d0d6781e86b3bcf4359dc7a1aced3d0d6761e86b3acf4359d47a1ace93d0d6741e86b39cf4359cc7a1ace53d0d6721e86b38cf4359c47a1ace13d0d6701e86b37cf4359bc7a1acdd3d0d66e1ea6b36cf5359b47a1acd93d0d66c1e86b35cf4359ac7a9acd53d4d66a1ea6b34cf4359a47a9acd13d4d6681ea6b33cf43599c7a9accd3d4d6661ea6b32cf5359947a9acc9 (by decide +kernel))
      (piece 214 319399172 2568000000 16 0x3c8d6811e86b404f435a007a1acff3d0d67f1e86b3f4f4359f87a1acfb3d0d67d1e86b3e4f4359f07a1acf73d0d67b1e86b3d4f4359e87a1acf3 (by decide +kernel))))

set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 50000 in
lemma batch215 (s : ℕ) (hl : 215 ≤ s) (hu : s < 245) : Good s := by
  interval_cases s
  · exact certify 215 14539 (by decide +kernel)
      (chain (piece 215 14539 1297158 33 0x7b1aec83d8d7639ec6bb18f635d8a7b1aec43dcd7619ec6bb08f635d827b1aec03d8d75f9fa6baecff35d4e801ae933f8d7422006b9d0fe35cc47e9ae573fcd6251ec6b108fd358727f1ac313b0d6169e66c8a0fd354467b1aa1e3d4d40d1ca6a060fc3782a761a6133c0d3089c669040f63781a761b20c (by decide +kernel))
      (chain (piece 215 1297158 247778826 40 0x3d8d7781ec6bbbcf635ddc7b1aeed3d8d7761ec6bbacf635dd47b1aee93d8d7741ec6bb9cf635dcc7b1aee53d8d7721ec6bb8cf635dc47b1aee13d8d7701ec6bb7cf635dbc7b1aedd3d8d76e1ec6bb6cf635db47b1aed93d8d76c1ec6bb5cf635dac7b1aed53d8d76a1ec6bb4cf635da47b1aed13d8d7681ec6bb3cf635d9c7b1aecd3d8d7661ec6bb2cf635d947b1aec9 (by decide +kernel))
      (piece 215 247778826 2580000000 18 0xf335e047b1af013d8d7801ec6bbfcf635dfc7b1aefd3d8d77e1ec6bbecf635df47b1aef93d8d77c1ec6bbdcf635dec7b1aef53d8d77a1ec6bbccf635de47b1aef1 (by decide +kernel))))
  · exact certify 216 12331 (by decide +kernel)
      (chain (piece 216 12331 1302431 35 0x1ee6c320f73618e7b9b0c63dcd8629ee6c310f8361867b9b0c23dcd8609ee6c300f73617e7f1b0bb400d853a046c24d0236106809b073400d830a006c154fc35c92801ae403e0d71c1f66b8c4ed35c5a7a1ac283f4d6111fc6b074f7354326e1aa183f4d40a9d46a048e835022721a6103dcdc069d469030e7344166c9a20a (by decide +kernel))
      (chain (piece 216 1302431 248786057 40 0x3dcd8781ee6c3bcf7361dc7b9b0ed3dcd8761ee6c3acf7361d47b9b0e93dcd8741ee6c39cf7361cc7b9b0e53dcd8721ee6c38cf7361c47b9b0e13dcd8701ee6c37cf7361bc7b9b0dd3dcd86e1ee6c36cf7361b47b9b0d93dcd86c1ee6c35cf7361ac7b9b0d53dcd86a1ee6c34cf7361a47b9b0d13dcd8681ee6c33cf73619c7b9b0cd3dcd8661ee6c32cf7361947b9b0c9 (by decide +kernel))
      (piece 216 248786057 2592000000 18 0xf4362047b9b1013dcd8801ee6c3fcf7361fc7b9b0fd3dcd87e1ee6c3ecf7361f47b9b0f93dcd87c1ee6c3dcf7361ec7b9b0f53dcd87a1ee6c3ccf7361e47b9b0f1 (by decide +kernel))))
  · exact certify 217 11713 (by decide +kernel)
      (chain (piece 217 11713 1146008 35 0x1f06cb1cf83658c7c1b2c53e0d9621f26f30cfe365847c1b2c13e0d9601f06cafcfe36578811b2a740cd949a066ca0d02364e6809b261400d92b1fe6c124fd360827e9b0383f4d8189d86c0b8f735c507f1ae223fcd70e9da6b068e7358307f1b6153c8d5091d26a844e5350207c1a60d380d3061d06902cda34814751ba09 (by decide +kernel))
      (chain (piece 217 1146008 219112216 40 0x3e0d9779f06cbb8f8365da7c1b2ec3e0d9759f06cba8f8365d27c1b2e83e0d9739f06cb98f8365ca7c1b2e43e0d9719f06cb88f8365c27c1b2e03e0d96f9f06cb78f8365ba7c1b2dc3e0d96d9f06cb68f8365b27c1b2d83e0d96b9f06cb58f8365aa7c1b2d43e0d9699f06cb48f8365a27c1b2d03e0d9679f06cb38f83659a7c1b2cc3e0d9659f06cb28f8365927c9b2c8 (by decide +kernel))
      (piece 217 219112216 2604000000 19 0x1ea6cc08f8366027c1b3003e0d97f9f06cbf8f8365fa7c1b2fc3e0d97d9f06cbe8f8365f27c1b2f83e0d97b9f06cbd8f8365ea7c1b2f43e0d9799f06cbc8f8365e27c1b2f0 (by decide +kernel))))
  · exact certify 218 9718 (by decide +kernel)
      (chain (piece 218 9718 143861 20 0x41cda2ea206d1351036480879b2363d4d917a066c0a10836042869ae1b3b0d70c2146b050f835822731aa103e4f106a006a030e9360167c9a40940cfa03a0e7c018d934410729c407 (by decide +kernel))
      (chain (piece 218 143861 10786431 30 0xf9369b07c9b4d73e4da6b1f26d354f9369a87c9b4d33e4da691f26d344f9369a07c9b4cf3e4da671f26d334f9369987c9b4cb3e4da651f26d324fa369907c9b4c73e4da631f26d314f9369887d9b4c33e4da611f46d304f9369807c9b4bf444da592226d26d1036908881b46f (by decide +kernel))
      (chain (piece 218 10786431 1790319711 39 0x1f26d3fcf9369fc7c9b4fd3e4da7e1f26d3ecf9369f47c9b4f93e4da7c1f26d3dcf9369ec7c9b4f53e4da7a1f26d3ccf9369e47c9b4f13e4da781f26d3bcf9369dc7c9b4ed3e4da761f26d3acf9369d47c9b4e93e4da741f26d39cf9369cc7c9b4e53e4da721f26d38cf9369c47c9b4e13e4da701f26d37cf9369bc7c9b4dd3e4da6e1f26d36cf9369b47c9b4d9 (by decide +kernel))
      (piece 218 1790319711 2616000000 3 0x1ec6d408f936a027c9b500 (by decide +kernel)))))
  · exact certify 219 14740 (by decide +kernel)
      (chain (piece 219 14740 1513279 36 0x3ecdb649f66db20fa36d8e7d1b6c63e8db629f46db10fc36d867d1b6c23ecdb609f46db00fa36d7e809b6bb404db54a006da5d0036d12809b6783f4db352006d9710036ca4801b4463e8da1f1ee6d0e0ff36862771b42e3e4d9141fa6c88cf13643e759b21d3ecd80c9be6c060fc3b02c7d1ae143e4d7089ce6b040fb3541a711b80c (by decide +kernel))
      (chain (piece 219 1513279 251807750 39 0x1f46dbc0fa36dde7d1b6ee3e8db769f46dbb0fa36dd67d1b6ea3e8db749f46dba0fa36dce7d1b6e63e8db729f46db90fa36dc67d1b6e23e8db709f46db80fa36dbe7d1b6de3e8db6e9f46db70fa36db67d1b6da3e8db6c9f46db60fa36dae7d1b6d63e8db6a9f46db50fa36da67d1b6d23e8db689f46db40fa36d9e7d1b6ce3e8db669f46db30fa36d967d1b6ca (by decide +kernel))
      (piece 219 251807750 2628000000 18 0xf736e047d1b7013e8db801f46dbfcfa36dfc7d1b6fd3e8db7e1f46dbecfa36df47d1b6f93e8db7c1f46dbdcfa36dec7d1b6f53e8db7a1f46dbccfa36de47d1b6f1 (by decide +kernel))))
  · exact certify 220 13603 (by decide +kernel)
      (chain (piece 220 13603 1020348 36 0x3f0dc631f86e314fb371887e9b8c33ecdc611f86e304fc371807e1b8bf40cdc5da0a6e29d0637126821b884418dc3a2066e18903370ae7f9b64b3e8db221f66d8f10236c6a7b1b62f398db169f26d0a10136844819b41d3c4d90d1d66c860fd3602c799bc123c8d8089d06f040fd3bc1c7b1b80d3a8e5061b26b034e335818761be0b (by decide +kernel))
      (chain (piece 220 1020348 170637079 39 0x1f66e3b4fb371d87d9b8eb3ecdc751f66e3a4fb371d07d9b8e73ecdc731f66e394fb371c87d9b8e33ecdc711f66e384fb371c07d9b8df3ecdc6f1f66e374fb371b87d9b8db3ecdc6d1f66e364fb371b07d9b8d73ecdc6b1f66e354fb371a87d9b8d33ecdc691f66e344fb371a07d9b8cf3ecdc671f66e334fb371987e1b8cb3f0dc651f86e324fc371907e1b8c7 (by decide +kernel))
      (piece 220 170637079 2640000000 21 0x7c1b9023ecdc809f66e400fb371fe7d9b8fe3ecdc7e9f66e3f0fb371f67d9b8fa3ecdc7c9f66e3e0fb371ee7d9b8f63ecdc7a9f66e3d0fb371e67d9b8f23ecdc789f66e3c0fb371de7d9b8ee (by decide +kernel))))
  · exact certify 221 14405 (by decide +kernel)
      (chain (piece 221 14405 1334069 36 0x3f4dd641fa6eb1cfd3758c7e9bac53f4dd621fc6eb0cfd375847e9bac13f4dd601fa6eafd0337578811baaa404dd4c2066ea2901374f6809ba6b40cdd2ea066e94cf7370927e1b842408dc1d2006e0c8ec3705e741b82d3e8db142006d88cfd36c3c7c1b41b3bcda0c1fc7a858fa36c2a791c0123d4d9089d26c040fd3681a741ae0c (by decide +kernel))
      (chain (piece 221 1334069 195301764 38 0xfc375dc7e1baed3f0dd761f86ebacfc375d47e1bae93f0dd741f86eb9cfc375cc7e1bae53f0dd721f86eb8cfc375c47e1bae13f0dd701f86eb7cfc375bc7e1badd3f0dd6e1fa6eb6cfd375b47e1bad93f0dd6c1f86eb5cfc375ac7e1bad53f4dd6a1f86eb4cfc375a47e9bad13f4dd681fa6eb3cfc3759c7e9bacd3f4dd661fa6eb2cfd375947e9bac9 (by decide +kernel))
      (piece 221 195301764 2652000000 20 0x3e4dd811f86ec04fc376007e1baff3f0dd7f1f86ebf4fc375f87e1bafb3f0dd7d1f86ebe4fc375f07e1baf73f0dd7b1f86ebd4fc375e87e1baf33f0dd791f86ebc4fc375e07e1baef (by decide +kernel))))
  · exact certify 222 15075 (by decide +kernel)
      (chain (piece 222 15075 1531366 36 0x3f8de649fc6f320fe3798e7f1bcc63f8de629fc6f310ff379867f1bcc23f8de609fc6f300fe3797e821bcbc410de552046f2610437914821bc7a410de352066f17104378a4819ba463f0dd1f9f26e8e50037464769ba2f3a4dd169f66e0a101370467f1b81e3f4db0d1da6d861003682c7a9b4123b8d9089d26c840fe3701a751c20c (by decide +kernel))
      (chain (piece 222 1531366 172676566 36 0x3f8de769fc6f3b0fe379d67f1bcea3f8de749fc6f3a0fe379ce7f1bce63f8de729fc6f390fe379c67f1bce23f8de709fc6f380fe379be7f1bcde3f8de6e9fc6f370fe379b67f1bcda3f8de6c9fc6f360fe379ae7f1bcd63f8de6a9fc6f350fe379a67f1bcd23f8de689fc6f340fe3799e7f1bcce3f8de669fc6f330fe379967f1bcca (by decide +kernel))
      (piece 222 172676566 2664000000 21 0x7d9bd023f8de809fc6f400fe379fe7f1bcfe3f8de7e9fc6f3f0fe379f67f1bcfa3f8de7c9fc6f3e0fe379ee7f1bcf63f8de7a9fc6f3d0fe379e67f1bcf23f8de789fc6f3c0fe379de7f1bcee (by decide +kernel))))
  · exact certify 223 14539 (by decide +kernel)
      (chain (piece 223 14539 1178355 34 0xff37d8e7f9bec63fcdf629fe6fb110037d867f9bec23fcdf609fe6fb00ff37d7e829bebc414df552066fa610537d14829be7a408df35a026f9790437ca87f9bc49410de20a086f0e10437862749bc2f3e8dd14a066e891033a43e7f9b81c3ecdc0c9c66e0610137c2c789b6133e4da089d46d040ff3641a731b20c (by decide +kernel))
      (chain (piece 223 1178355 133388715 36 0x3fcdf759fe6fba8ff37dd27f9bee83fcdf739fe6fb98ff37dca7f9bee43fcdf719fe6fb88ff37dc27f9bee03fcdf6f9fe6fb78ff37dba7f9bedc3fcdf6d9fe6fb68ff37db27f9bed83fcdf6b9fe6fb58ff37daa7f9bed43fcdf699fe6fb48ff37da27f9bed03fcdf679fe6fb38ff37d9a7f9becc3fcdf659fe6fb28ff37d927f9bec8 (by decide +kernel))
      (piece 223 133388715 2676000000 23 0x1f86fc08ff37e027f9bf003fcdf7f9fe6fbf8ff37dfa7f9befc3fcdf7d9fe6fbe8ff37df27f9bef83fcdf7b9fe6fbd8ff37dea7f9bef43fcdf799fe6fbc8ff37de27f9bef03fcdf779fe6fbb8ff37dda7f9beec (by decide +kernel))))
  · exact certify 224 14606 (by decide +kernel)
      (chain (piece 224 14606 292906 20 0x448e0502247022d12380ee881c063444e02aa226f91d0f37c78859be343dcdf179f6710a50837848829bc1f424dd0d1de6e861073702a799b8123c0db08a16810390a3b41a7e1b40c (by decide +kernel))
      (chain (piece 224 292906 27780352 34 0x100381be801c0de400e06ea007037100381b6801c0da400e06ca007036100381ae801c0d6400e06aa007035100381a6801c0d2400e068a0070341003819e801c0ce400e066a00703310038196801c0ca400e064a0270321003818e801c0c6400e062a00703110138186801c0c2400e060a0070301003817e891c0b7 (by decide +kernel))
      (piece 224 27780352 2688000000 35 0x1fa704090038202801c100400e07fa00703f900381fa801c0fc400e07da00703e900381f2801c0f8400e07ba00703d900381ea801c0f4400e079a00703c900381e2801c0f0400e077a00703b900381da801c0ec400e075a00703a900381d2801c0e8400e073a007039900381ca801c0e4400e071a007038900381c2801c0e0 (by decide +kernel))))
  · exact certify 225 14673 (by decide +kernel)
      (chain (piece 225 14673 1187597 34 0x1013858e809c2c6404e162a0270b110338586809c2c2408e160a0270b01013857e839c2bc41ce15520c70a610838514839c27a420e13520e7097107384a4839c046404e01f1fc700e10038064789c02f3f4df14a0a6f8910637c3e7a1bc1c3f4de0c9ca6f0610337c2c7d9ba123c4dc089d86e0410236c1a749b60c (by decide +kernel))
      (chain (piece 225 1187597 134434901 36 0x404e175a0270ba901385d2809c2e8404e173a0270b9901385ca809c2e4404e171a0270b8901385c2809c2e0404e16fa0270b7901385ba809c2dc404e16da0270b6901385b2809c2d8404e16ba0270b5901385aa809c2d4404e169a0270b4901385a2809c2d0404e167a0270b39013859a809c2cc404e165a0270b290138592811c2c8 (by decide +kernel))
      (piece 225 134434901 2700000000 23 0x1fc70c090138602809c300404e17fa0270bf901385fa809c2fc404e17da0270be901385f2809c2f8404e17ba0270bd901385ea809c2f4404e179a0270bc901385e2809c2f0404e177a0270bb901385da809c2ec (by decide +kernel))))
  · exact certify 226 15544 (by decide +kernel)
      (chain (piece 226 15544 1192218 34 0x1023898e811c4c6408e262a04713110438986811c4c240ce260a0471301023897e849c4bc420e25520e712610938914841c47a424e2352107117109388a4829c247414e11f1f8708e50538464791c22f3f8ed149f6700a10638046819c01e404df0d1e26f861043842c7e9bc123c8dd089da6e841033701a751d00c (by decide +kernel))
      (chain (piece 226 1192218 134957994 36 0x408e275a04713a902389d2811c4e8408e273a047139902389ca811c4e4408e271a047138902389c2811c4e0408e26fa047137902389ba811c4dc408e26da047136902389b2811c4d8408e26ba047135902389aa811c4d4408e269a047134902389a2811c4d0408e267a0471339023899a811c4cc408e265a04713290338992819c4c8 (by decide +kernel))
      (piece 226 134957994 2712000000 23 0x1fe714090238a02811c500408e27fa04713f902389fa811c4fc408e27da04713e902389f2811c4f8408e27ba04713d902389ea811c4f4408e279a04713c902389e2811c4f0408e277a04713b902389da811c4ec (by decide +kernel))))
  · exact certify 227 11567 (by decide +kernel)
      (chain (piece 227 11567 47596 13 0x921c21f430e00d2546f850ed37c247a1e4114a125071e26f0450f3801c7a9ba0c4610f049d86e02cfe3741288a1a07 (by decide +kernel))
      (chain (piece 227 47596 275700 7 0x25871a412e38ce8961c65b4a4e223a50710e10238864909c228 (by decide +kernel))
      (chain (piece 227 275700 1372437 6 0x12938d8e941c6c54a8e361a5071b052838d7e959c6af (by decide +kernel))
      (chain (piece 227 1372437 6654376 6 0x12838da6941c6d14a0e367a5071b352838d96941c6c9 (by decide +kernel))
      (chain (piece 227 6654376 32121032 6 0x12838dbe941c6dd4a0e36da5071b652838dae941c6d5 (by decide +kernel))
      (chain (piece 227 32121032 154835528 6 0x12838dd6941c6e94a0e373a5071b952838dc6941c6e1 (by decide +kernel))
      (chain (piece 227 154835528 746062376 6 0x12838dee941c6f54a0e379a5071bc52838dde941c6ed (by decide +kernel))
      (piece 227 746062376 2724000000 5 0x921c7014a0e37fa5071bf52838df6941c6f9 (by decide +kernel)))))))))
  · exact certify 228 14874 (by decide +kernel)
      (chain (piece 228 14874 1056789 33 0x829c8c6414e462a0a723110639186829c8c2414e460a0a72301053917e859c8bc42ce455212722610b39114859c87a41ce435a0e721790a390a8829c649424e320a14718e10438c647a1ce2f414e214a1071091093883e7c1c21c3d4e10d1e670861073802c791c0133fcdf089e06f840fe3881c7b9bc0c (by decide +kernel))
      (chain (piece 228 1056789 104646620 35 0x208723a504391d0821c8e7410e4732087239504391c8821c8e3410e4712087238504391c0821c8df410e46f2087237504391b8829c8db414e46d2087236504391b0821c8d7410e46b2087235505391a8821c8d3410e4692087234505391a0829c8cf410e467208723350539198829c8cb414e46520a723250539190829c8c7 (by decide +kernel))
      (piece 228 104646620 2736000000 25 0x809c902410e480a087240104391fe821c8fe410e47ea08723f104391f6821c8fa410e47ca08723e104391ee821c8f6410e47aa08723d104391e6821c8f2410e478a08723c104391de821c8ee410e476a08723b104391d6821c8ea (by decide +kernel))))
  · exact certify 229 14941 (by decide +kernel)
      (chain (piece 229 14941 929314 32 0x418e562a0c72b110739586831cac2418e560a0c72b01063957e861cabc430e55521472a610c39514861ca7a424e535a10729790b394a8831c84942ce420a16720e105390647a9c82f404e314a0e718950738c407e1c41d3e8e20d1e871061083b42c801c213400e0089e2700410637c1a769be0c (by decide +kernel))
      (chain (piece 229 929314 71164178 33 0x831cae6418e572a0c72b9106395c6831cae2418e570a0c72b8106395be831cade418e56ea0c72b7106395b6831cada418e56ca0c72b6106395ae831cad6418e56aa0c72b5106395a6831cad2418e568a0c72b41063959e831cace418e566a0c72b310639596831caca418e564a0c72b21063958e831cac6 (by decide +kernel))
      (piece 229 71164178 2748000000 28 0x408e58120c72c050639600831caff418e57f20c72bf506395f8831cafb418e57d20c72be506395f0831caf7418e57b20c72bd506395e8831caf3418e57920c72bc506395e0831caef418e57720c72bb506395d8831caeb418e57520c72ba506395d0831cae7 (by decide +kernel))))
  · exact certify 230 15008 (by decide +kernel)
      (chain (piece 230 15008 304360 20 0x460e650a287323919398f68b9cc67464e62c22a72925153947c881ca37400e918a1c730a912390488b1c81e418e30d1ea718610e3882a7d1de12414e1089e478041113881c7b9c00c (by decide +kernel))
      (chain (piece 230 304360 16889071 30 0x107399b6839ccda41ce66ca0e7336107399ae839ccd641ce66aa0e7335107399a6839ccd241ce668a0e73341073999e839ccce41ce666a0e733310739996839ccca41ce664a0e78b21143998e839ccc641ce662a0e733110839986839ccc241ce660a0e73301073997e8b9ccb8 (by decide +kernel))
      (chain (piece 230 16889071 1276352939 33 0x839ccfc41ce67da0e733e907399f2839ccf841ce67ba0e733d907399ea839ccf441ce679a0e733c907399e2839ccf041ce677a0e733b907399da839ccec41ce675a0e733a907399d2839cce841ce673a0e7339907399ca839cce441ce671a0e7338907399c2839cce041ce66fa0e7337907399ba839ccdc (by decide +kernel))
      (piece 230 1276352939 2760000000 6 0x10439a04839cd0141ce68020e733fd07399fc839ccfd (by decide +kernel)))))
  · exact certify 231 15075 (by decide +kernel)
      (chain (piece 231 15075 936408 32 0x420e762a1073b110939d86841cec2420e760a1073b010839d7e871cebc438e75521a73a610f39d14871ce7a43ce73521c739710e398a4869cc46420e61f208730e105398667c9cc2f40ce514a18728910d3943e7d9c81c3e0e40d1ec720610a3b42c859c6123e0e2089e671041093841a779c20c (by decide +kernel))
      (chain (piece 231 936408 71707416 33 0x841cee6420e772a1073b910839dc6841cee2420e770a1073b810839dbe841cede420e76ea1073b710839db6841ceda420e76ca1073b610839dae841ced6420e76aa1073b510839da6841ced2420e768a1073b410839d9e841cece420e766a1073b310839d96841ceca420e764a1273b210839d8e841cec6 (by decide +kernel))
      (piece 231 71707416 2772000000 28 0x414e78121073c050839e00841ceff420e77f21073bf50839df8841cefb420e77d21073be50839df0841cef7420e77b21073bd50839de8841cef3420e77921073bc50839de0841ceef420e77721073bb50839dd8841ceeb420e77521073ba50839dd0841cee7 (by decide +kernel))))
  · exact certify 232 21004 (by decide +kernel)
      (chain (piece 232 21004 1224565 31 0x2127431d093a18c849d0c5424e8622167430d093a184849d0c1424e860212742fd103a178879d0aa438e84c220742290f3a0f4881d06a43ce82e21a7414d0f39c8e859ce3e418e71c210738c8f839c5e829cc29434e61221c7307cfc394387d1ca1a3e0e50c2167205901390247c9d811 (by decide +kernel))
      (chain (piece 232 1224565 93550565 33 0x849d0e8424e873a1274399093a1ca849d0e4424e871a1274389093a1c2849d0e0424e86fa1274379093a1ba849d0dc424e86da1274369093a1b2849d0d8424e86ba1274359093a1aa849d0d4424e869a1274349093a1a2849d0d0424e867a1274339093a19a849d0cc424e865a1274329093a192851d0c8 (by decide +kernel))
      (piece 232 93550565 2784000000 26 0x1063a204849d101424e880212743fd093a1fc849d0fd424e87e212743ed093a1f4849d0f9424e87c212743dd093a1ec849d0f5424e87a212743cd093a1e4849d0f1424e878212743bd093a1dc849d0ed424e876212743ad093a1d4849d0e9 (by decide +kernel))))
  · exact certify 233 15209 (by decide +kernel)
      (chain (piece 233 15209 204915 16 0x474e93ba367498d1c3a4aa8b1d048468e81ea2e740d51839c588d1ce24468e70f212730691739c2e871ca123e8e408a2c79838fa38c1a789c60c (by decide +kernel))
      (chain (piece 233 204915 8865514 27 0x21474b590a3a5aa851d2d4428e969a1474b490a3a5a2851d2d0428e967a1474b390a3a59a851d2cc428e965a1474b290b3a592859d2c8428e963a1474b190a3a58a851d2c4430e961a1474b090b3a582851d2c0428e95fa3a74add1d3a5408e9d28b (by decide +kernel))
      (chain (piece 233 8865514 670447946 33 0x851d2f7428e97b21474bd50a3a5e8851d2f3428e97921474bc50a3a5e0851d2ef428e97721474bb50a3a5d8851d2eb428e97521474ba50a3a5d0851d2e7428e97321474b950a3a5c8851d2e3428e97121474b850a3a5c0851d2df428e96f21474b750a3a5b8851d2db428e96d21474b650a3a5b0851d2d7 (by decide +kernel))
      (piece 233 670447946 2796000000 11 0x20e74c090a3a602851d300428e97fa1474bf90a3a5fa851d2fc428e97da1474be90a3a5f2851d2f8 (by decide +kernel)))))
  · exact certify 234 15209 (by decide +kernel)
      (chain (piece 234 15209 254867 18 0x1193a91c8f1d47b470ea33a3c75161193a4928d1d23e450e91ba08748c5133a052879d02446ce80f21473869193a42e881cc123ece508a3080839093901a791c60c (by decide +kernel))
      (chain (piece 234 254867 13187397 29 0x859d4d942cea6c2167535d0b3a9ac859d4d542cea6a2167534d0b3a9a4859d4d142cea682167533d0b3a99c859d4cd42cea662187532d0b3a994861d4c9430ea642187531d0c3a98c861d4c542cea6221a7530d0b3a984861d4c1430ea60218752fd1e3a96e8d1d4a1 (by decide +kernel))
      (chain (piece 234 13187397 874598817 32 0x42cea7ca16753e10b3a9ee859d4f642cea7aa16753d10b3a9e6859d4f242cea78a16753c10b3a9de859d4ee42cea76a16753b10b3a9d6859d4ea42cea74a16753a10b3a9ce859d4e642cea72a16753910b3a9c6859d4e242cea70a16753810b3a9be859d4de42cea6ea16753710b3a9b6859d4da (by decide +kernel))
      (piece 234 874598817 2808000000 9 0x841d50242cea80a16754010b3a9fe859d4fe42cea7ea16753f10b3a9f6859d4fa (by decide +kernel)))))
  · exact certify 235 16080 (by decide +kernel)
      (chain (piece 235 16080 255774 18 0x11a3ad1c8f9d67b474eb33a3e759611b3a8928d9d43e458ea1ba0a750c5143a452889d224470e80f20e7406cf73b8328a1ce17438e7091f873045193941c7d1e00c (by decide +kernel))
      (chain (piece 235 255774 11609492 28 0x430eb6c21875b5d0c3adac861d6d5430eb6a21875b4d0c3ada4861d6d1434eb6821a75b3d0c3ad9c861d6cd434eb6621a75b2d0d3ad94869d6c9434eb6421a75b1d0d3ad8c869d6c5434eb6221c75b0d0d3ad84869d6c1434eb6021a75afd1d3ad708f1d6a1 (by decide +kernel))
      (chain (piece 235 11609492 770061284 32 0x430eb7c21875bdd0c3adec861d6f5430eb7a21875bcd0c3ade4861d6f1430eb7821875bbd0c3addc861d6ed430eb7621875bad0c3add4861d6e9430eb7421875b9d0c3adcc861d6e5430eb7221875b8d0c3adc4861d6e1430eb7021875b7d0c3adbc861d6dd430eb6e21a75b6d0c3adb4861d6d9 (by decide +kernel))
      (piece 235 770061284 2820000000 10 0x1093ae04861d701430eb8021875bfd0c3adfc861d6fd430eb7e21875bed0c3adf4861d6f9 (by decide +kernel)))))
  · exact certify 236 22339 (by decide +kernel)
      (chain (piece 236 22339 1093230 32 0x438ec6321c763150e3b188879d8c3438ec6121c763050e3b180871d8bf454ec5da2a762a5153b12c899d889454ec3c220761a9143b0b88a1d65244ceb23218758fd0c3ac70859d633448ec1620a750a1113a846821d41f400e90e1fc74868f43c0327c1d218418e80ba087404cf23a0247e9f611 (by decide +kernel))
      (chain (piece 236 1093230 56427570 30 0x10e3b1c8871d8e3438ec7121c763850e3b1c0871d8df438ec6f21c763750e3b1b8871d8db438ec6d21c763650e3b1b0871d8d7438ec6b21c763550e3b1a8871d8d3438ec6921c763450e3b1a0871d8cf438ec6721c763350e3b198871d8cb438ec6521c763250e3b190871d8c7 (by decide +kernel))
      (piece 236 56427570 2832000000 30 0x10a3b204871d901438ec8021c763fd0e3b1fc871d8fd438ec7e21c763ed0e3b1f4871d8f9438ec7c21c763dd0e3b1ec871d8f5438ec7a21c763cd0e3b1e4871d8f1438ec7821c763bd0e3b1dc871d8ed438ec7621c763ad0e3b1d4871d8e9438ec7421c7639d0e3b1cc871d8e5 (by decide +kernel))))
  · exact certify 237 14455 (by decide +kernel)
      (chain (piece 237 14455 644167 30 0x10f3b584879dac143ced6021e76afd153b5788a9daaa450ed4c22c76a29153b4f48b1da6a454ed2e22a76149143b08c851d840440ec1c218760cd133bc58841d628410eb122287587d023a8387f9d41a3d4ea0ca207485d103a4247f1d011418e707a0473834f539818831ea0a (by decide +kernel))
      (chain (piece 237 644167 33527849 30 0x10f3b5c0879dadf43ced6f21e76b750f3b5b8879dadb43ced6d21e76b650f3b5b0879dad743ced6b21e76b550f3b5a8879dad343ced6921e76b450f3b5a0879dacf43ced6721e76b350f3b598879dacb43ced6521e76b250f3b590879dac743ced6321e76b150f3b588881dac3 (by decide +kernel))
      (chain (piece 237 33527849 1709207569 30 0x10f3b5fc879dafd43ced7e21e76bed0f3b5f4879daf943ced7c21e76bdd0f3b5ec879daf543ced7a21e76bcd0f3b5e4879daf143ced7821e76bbd0f3b5dc879daed43ced7621e76bad0f3b5d4879dae943ced7421e76b9d0f3b5cc879dae543ced7221e76b8d0f3b5c4879dae1 (by decide +kernel))
      (piece 237 1709207569 2844000000 4 0x42ced8121e76c050f3b600879daff (by decide +kernel)))))
  · exact certify 238 13570 (by decide +kernel)
      (chain (piece 238 13570 566032 29 0x881dcc1440ee60220772fd173b9788b1dcaa454ee4c22e77229163b8f48b9dc6a458ee2e2287694d153b48e891da3e424ed1ca16768d0fa3b462899d82a440ec1321a76085133ac38801d61a3d8eb0ca227505d113a824801d21141cf407a1274038fd39c18839cc0a (by decide +kernel))
      (chain (piece 238 566032 29516624 30 0x1103b9be881dcde440ee6ea2077371103b9b6881dcda440ee6ca2077361103b9ae881dcd6440ee6aa2077351103b9a6881dcd2440ee68a2077341103b99e881dcce440ee66a2077331103b996881dcca440ee64a2277321103b98e881dcc6440ee62a2077311113b986881dcc2 (by decide +kernel))
      (chain (piece 238 29516624 1504836464 30 0x1103b9fa881dcfc440ee7da20773e9103b9f2881dcf8440ee7ba20773d9103b9ea881dcf4440ee79a20773c9103b9e2881dcf0440ee77a20773b9103b9da881dcec440ee75a20773a9103b9d2881dce8440ee73a2077399103b9ca881dce4440ee71a2077389103b9c2881dce0 (by decide +kernel))
      (piece 238 1504836464 2856000000 5 0x869dd02440ee80a2077401103b9fe881dcfe (by decide +kernel)))))
  · exact certify 239 12879 (by decide +kernel)
      (chain (piece 239 12879 25220 12 0x410eb092428b03d364bc1a889d20f3f4e9071fc7403126468127f1ea0a4d125041d4738292245c107c1e609 (by decide +kernel))
      (chain (piece 239 25220 124658 7 0x27477119303b8729b1da2d4a4ed12242760790b3b036999d615 (by decide +kernel))
      (chain (piece 239 124658 498264 5 0x9c1debf4f8ef5727a77a393e3bce69d1de5a (by decide +kernel))
      (chain (piece 239 498264 1881048 5 0x9c1dec94e0ef63a7077b15393bd869c1dec1 (by decide +kernel))
      (chain (piece 239 1881048 6991591 5 0x9b9ded34dcef68a6e77b3d373bd9a9c1decb (by decide +kernel))
      (chain (piece 239 6991591 25967567 5 0x9b9dedd4dcef6da6e77b65373bdae9b9ded5 (by decide +kernel))
      (chain (piece 239 25967567 96306437 5 0x9b9dee74dcef72a6e77b8d373bdc29b9dedf (by decide +kernel))
      (chain (piece 239 96306437 357105439 5 0x9b9def14dcef77a6e77bb5373bdd69b9dee9 (by decide +kernel))
      (chain (piece 239 357105439 1323945971 5 0x9b9defb4dcef7ca6e77bdd373bdea9b9def3 (by decide +kernel))
      (piece 239 1323945971 2868000000 3 0x26677c05373bdfe9b9defd (by decide +kernel)))))))))))
  · exact certify 240 13688 (by decide +kernel)
      (chain (piece 240 13688 217699 21 0x929e07b48cf033a4a781611f3bc94911de3e470ef1ba0a778c9213b852899dc25450ee1021676871023b434901d81744cec0920475845093d01e881e60d408f70623279028eb3a416789d00a (by decide +kernel))
      (chain (piece 240 217699 7023442 25 0x891e0d4448f069a2478349123c1a2891e0d0448f067a2478339123c19a891e0cc448f065a2478329123c192899e0c8448f063a2478319123c18a891e0c4450f061a2478309133c182891e0c0448f05fa46782e1243c142901e08e (by decide +kernel))
      (chain (piece 240 7023442 358669562 30 0x1123c1e4891e0f1448f078224783bd123c1dc891e0ed448f076224783ad123c1d4891e0e9448f0742247839d123c1cc891e0e5448f0722247838d123c1c4891e0e1448f0702247837d123c1bc891e0dd448f06e2247836d123c1b4891e0d9448f06c2247835d123c1ac891e0d5 (by decide +kernel))
      (piece 240 358669562 2880000000 16 0x43cf08122478405123c200891e0ff448f07f224783f5123c1f8891e0fb448f07d224783e5123c1f0891e0f7448f07b224783d5123c1e8891e0f3 (by decide +kernel)))))
  · exact certify 241 14455 (by decide +kernel)
      (chain (piece 241 14455 146706 16 0x498f12ba4078125223c07c8e9e037490ef1724a778991a3bc40861dc1c40cee0d2427685d153b424819fa11478fe079e476041143ac1a8d9ea0a (by decide +kernel))
      (chain (piece 241 146706 3655025 22 0x1133c59e899e2ce44cf166a2678b31143c596899e2ca450f164a2878b21143c58e8a1e2c6450f162a2678b11153c586899e2c2450f160a2878b01143c57e939e2b7488f150a4278a39273c4f6939e266 (by decide +kernel))
      (chain (piece 241 3655025 186952975 30 0x1133c5da899e2ec44cf175a2678ba9133c5d2899e2e844cf173a2678b99133c5ca899e2e444cf171a2678b89133c5c2899e2e044cf16fa2678b79133c5ba899e2dc44cf16da2678b69133c5b2899e2d844cf16ba2678b59133c5aa899e2d444cf169a2678b49133c5a2899e2d0 (by decide +kernel))
      (piece 241 186952975 2892000000 21 0x881e30244cf180a2678c01133c5fe899e2fe44cf17ea2678bf1133c5f6899e2fa44cf17ca2678be1133c5ee899e2f644cf17aa2678bd1133c5e6899e2f244cf178a2678bc1133c5de899e2ee (by decide +kernel)))))
  · exact certify 242 13806 (by decide +kernel)
      (chain (piece 242 13806 278677 24 0x47cf24a23e79211203c8e88e9e462474f22ba3e789291b3c4828b9e23943cf11a230790b5133c0508d9e022448ef0f21c7e06d003bc347d1de19458fd0ba387704cf83b424819da1142cf407a2076034fb3d4188b9d40a (by decide +kernel))
      (chain (piece 242 278677 10487172 27 0x2287935d143c9ac8a1e4d5450f26a2287934d143c9a48a1e4d1450f26822a7933d143c99c8a1e4cd454f26622a7932d153c9948a9e4c9454f26422a7931d153c98c8a9e4c5454f26222c7930d153c9848a9e4c1454f26022a792fd1c3c9768f9e4a7 (by decide +kernel))
      (chain (piece 242 10487172 535276884 30 0x1143c9ea8a1e4f4450f279a28793c9143c9e28a1e4f0450f277a28793b9143c9da8a1e4ec450f275a28793a9143c9d28a1e4e8450f273a2879399143c9ca8a1e4e4450f271a2879389143c9c28a1e4e0450f26fa2879379143c9ba8a1e4dc450f26da2879369143c9b28a1e4d8 (by decide +kernel))
      (piece 242 535276884 2904000000 13 0x889e502450f280a2879401143c9fe8a1e4fe450f27ea28793f1143c9f68a1e4fa450f27ca28793e1143c9ee8a1e4f6 (by decide +kernel)))))
  · exact certify 243 13865 (by decide +kernel)
      (chain (piece 243 13865 131700 17 0x961e44d4b4f22022e790e10d3c868969e2294a4f111a4a78071023c036941de1745cee0924a8803cf23b822869da0f420ed06a3c7a828ed3ac16799d60a (by decide +kernel))
      (chain (piece 243 131700 1913474 17 0x8b1e6ca458f364a2c79b21163cd8e8b1e6c6458f362a2c79b11173cd868b1e6c2458f360a2c79b01163cd7e981e6b24c0f34da5e79a112f3ccde949e65c (by decide +kernel))
      (chain (piece 243 1913474 75510082 28 0x458f37322c79b95163cdc88b1e6e3458f37122c79b85163cdc08b1e6df458f36f22c79b75163cdb88b1e6db458f36d22c79b65163cdb08b1e6d7458f36b22c79b55163cda88b1e6d3458f36922c79b45163cda08b1e6cf458f36722c79b35163cd988b1e6cb (by decide +kernel))
      (piece 243 75510082 2916000000 28 0x448f38122c79c05163ce008b1e6ff458f37f22c79bf5163cdf88b1e6fb458f37d22c79be5163cdf08b1e6f7458f37b22c79bd5163cde88b1e6f3458f37922c79bc5163cde08b1e6ef458f37722c79bb5163cdd88b1e6eb458f37522c79ba5163cdd08b1e6e7 (by decide +kernel)))))
  · exact certify 244 13924 (by decide +kernel)
      (chain (piece 244 13924 132065 16 0x4c4f32625679901143cc72889e6344b8f214a567908d263c438839e21a495110ba4278054ff3c0267d1e4124a8f407a2077035163b0167a1d80a (by decide +kernel))
      (chain (piece 244 132065 1920357 17 0x8b9e8ca45cf464a2e7a321173d18e8b9e8c645cf462a2e7a311183d1868b9e8c245cf460a2e7a301173d17e991e8b24c8f44d25e7a211303d0de951e85c (by decide +kernel))
      (chain (piece 244 1920357 75781701 28 0x45cf47322e7a395173d1c88b9e8e345cf47122e7a385173d1c08b9e8df45cf46f22e7a375173d1b88b9e8db45cf46d22e7a365173d1b08b9e8d745cf46b22e7a355173d1a88b9e8d345cf46922e7a345173d1a08b9e8cf45cf46722e7a335173d1988b9e8cb (by decide +kernel))
      (piece 244 75781701 2928000000 28 0x44cf48122e7a405173d2008b9e8ff45cf47f22e7a3f5173d1f88b9e8fb45cf47d22e7a3e5173d1f08b9e8f745cf47b22e7a3d5173d1e88b9e8f345cf47922e7a3c5173d1e08b9e8ef45cf47722e7a3b5173d1d88b9e8eb45cf47522e7a3a5173d1d08b9e8e7 (by decide +kernel)))))

set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 50000 in
lemma batch245 (s : ℕ) (hl : 245 ≤ s) (hu : s < 266) : Good s := by
  interval_cases s
  · exact certify 245 14455 (by decide +kernel)
      (chain (piece 245 14455 161759 16 0x4acf52e25c7a135303d0808c9e83843cf41a254798a9313cc46921e41d42cf20d24c7885d0e3c4267d9e01249cf207a1c77835173f416831ea0a (by decide +kernel))
      (chain (piece 245 161759 2509640 18 0x1183d5988c1eacb460f5652307ab25193d5908c1eac7460f5632307ab15183d5888c9eac3460f5612307ab05183d5808c1eabf4ccf5592667aa6d313d508991ea6f (by decide +kernel))
      (chain (piece 245 2509640 86706760 27 0x2307ab9d183d5cc8c1eae5460f5722307ab8d183d5c48c1eae1460f5702307ab7d183d5bc8c1eadd460f56e2307ab6d183d5b48c1ead9460f56c2307ab5d183d5ac8c1ead5460f56a2307ab4d183d5a48c1ead1460f5682307ab3d183d59c8c1eacd (by decide +kernel))
      (piece 245 86706760 2940000000 27 0x2287ac09183d6028c1eb00460f57fa307abf9183d5fa8c1eafc460f57da307abe9183d5f28c1eaf8460f57ba307abd9183d5ea8c1eaf4460f579a307abc9183d5e28c1eaf0460f577a307abb9183d5da8c1eaec460f575a307aba9183d5d28c1eae8 (by decide +kernel)))))
  · exact certify 246 14042 (by decide +kernel)
      (chain (piece 246 14042 133456 18 0x1303d49a989ea40468f51c2207a8d1313d052981e822488f30ea1879868ff3cc32951e415404f2099f8788492841c1e8ea280e400f407a2078035183d8167f9dc0a (by decide +kernel))
      (chain (piece 246 133456 1694149 16 0x464f664a347b321193d98e8c9ecc6464f662a327b3111b3d9868c9ecc2464f660a327b301193d97e9a1ecb24d0f64da647b211333d8de961ec5c (by decide +kernel))
      (chain (piece 246 1694149 58726471 27 0x2327b391193d9c68c9ece2464f670a327b381193d9be8c9ecde464f66ea327b371193d9b68c9ecda464f66ca327b361193d9ae8c9ecd6464f66aa327b351193d9a68c9ecd2464f668a327b341193d99e8c9ecce464f666a327b331193d9968c9ecca (by decide +kernel))
      (chain (piece 246 58726471 2020400959 27 0x2327b3fd193d9fc8c9ecfd464f67e2327b3ed193d9f48c9ecf9464f67c2327b3dd193d9ec8c9ecf5464f67a2327b3cd193d9e48c9ecf1464f6782327b3bd193d9dc8c9eced464f6762327b3ad193d9d48c9ece9464f6742327b39d193d9cc8c9ece5 (by decide +kernel))
      (piece 246 2020400959 2952000000 3 0x22c7b409193da028c9ed00 (by decide +kernel))))))
  · exact certify 247 14455 (by decide +kernel)
      (chain (piece 247 14455 133895 15 0x2627b135323d8808d9ec38444f61a2647a8a5323d444919e81d434f40d2508c85d243cc2c891e4124a8f107a1a78835003c018889ea0a (by decide +kernel))
      (chain (piece 247 133895 1700178 16 0x468f764a367bb211a3dd8e8d1eec6468f762a347bb111c3dd868d1eec246cf760a347bb011a3dd7e9a9eeb24d4f74da687ba11343dcde969ee5c (by decide +kernel))
      (chain (piece 247 1700178 58935462 27 0x2347bb911a3ddc68d1eee2468f770a347bb811a3ddbe8d1eede468f76ea347bb711a3ddb68d1eeda468f76ca347bb611a3ddae8d1eed6468f76aa347bb511a3dda68d1eed2468f768a347bb411a3dd9e8d1eece468f766a347bb311a3dd968d1eeca (by decide +kernel))
      (chain (piece 247 58935462 2027590998 27 0x2347bbfd1a3ddfc8d1eefd468f77e2347bbed1a3ddf48d1eef9468f77c2347bbdd1a3ddec8d1eef5468f77a2347bbcd1a3dde48d1eef1468f7782347bbbd1a3dddc8d1eeed468f7762347bbad1a3ddd48d1eee9468f7742347bb9d1a3ddcc8d1eee5 (by decide +kernel))
      (piece 247 2027590998 2964000000 3 0x22e7bc091a3de028d1ef00 (by decide +kernel))))))
  · exact certify 248 10086 (by decide +kernel)
      (chain (piece 248 10086 24174 12 0x4c8fc07a2279038f93c41a8c9ec0b3fcf00525c910214d4f00c7a9de09438f6042348a018f13b810889ec06 (by decide +kernel))
      (chain (piece 248 24174 54943 5 0xa49ec20444f50ea907a05d1d3f024a7a960e (by decide +kernel))
      (chain (piece 248 54943 145678 4 0x548f725a667b8f9183dc70aa9ec29 (by decide +kernel))
      (chain (piece 248 145678 285708 2 0x15c3e108ad9f062 (by decide +kernel))
      (chain (piece 248 285708 881075 4 0x514f861a887c305443e17eac9f0a7 (by decide +kernel))
      (chain (piece 248 881075 3302029 5 0xa19f0cd50cf865a887c325443e18ea21f0c5 (by decide +kernel))
      (chain (piece 248 3302029 12273031 5 0xa19f0d750cf86aa867c34d433e1a2a19f0cf (by decide +kernel))
      (chain (piece 248 12273031 45556243 5 0xa19f0e150cf86fa867c375433e1b6a19f0d9 (by decide +kernel))
      (chain (piece 248 45556243 168959039 5 0xa19f0eb50cf874a867c39d433e1caa19f0e3 (by decide +kernel))
      (chain (piece 248 168959039 626429107 5 0xa19f0f550cf879a867c3c5433e1dea19f0ed (by decide +kernel))
      (chain (piece 248 626429107 2322382597 5 0xa19f0ff50cf87ea867c3ed433e1f2a19f0f7 (by decide +kernel))
      (piece 248 2322382597 2976000000 1 0x9f9f101 (by decide +kernel)))))))))))))
  · exact certify 249 14455 (by decide +kernel)
      (chain (piece 249 14455 341309 26 0x1213e556921f298490f9452467c9e9243e4d4919f25c48cf8292447c1191b3e07e8d1f03844cf81a2407b8b5183dc50901ee23474f60f2087b0710c3d834811ec19478f50ba267a84d003d0248f1e610454f8071fe790351a41c16881ea0a (by decide +kernel))
      (chain (piece 249 341309 10791148 26 0x11c3e5ae8e1f2d6470f96aa387cb511c3e5a68e1f2d2470f968a387cb411d3e59e8e1f2ce470f966a3a7cb311d3e5968e9f2ca474f964a3a7cb211d3e58e8e9f2c6474f962a3a7cb111e3e5868e1f2c2474f960a3a7cb011d3e57e919f2bc (by decide +kernel))
      (chain (piece 249 10791148 371759692 27 0x2387cbc91c3e5e28e1f2f0470f977a387cbb91c3e5da8e1f2ec470f975a387cba91c3e5d28e1f2e8470f973a387cb991c3e5ca8e1f2e4470f971a387cb891c3e5c28e1f2e0470f96fa387cb791c3e5ba8e1f2dc470f96da387cb691c3e5b28e1f2d8 (by decide +kernel))
      (piece 249 371759692 2988000000 16 0x464f9812387cc051c3e6008e1f2ff470f97f2387cbf51c3e5f88e1f2fb470f97d2387cbe51c3e5f08e1f2f7470f97b2387cbd51c3e5e88e1f2f3 (by decide +kernel)))))
  · exact certify 250 15250 (by decide +kernel)
      (chain (piece 250 15250 85653 12 0x45cf91c2927c0b1433e044932021d414f70e21a7b8692c3d82e8a1ec134b1160824a7a03d093d01c921f40b (by decide +kernel))
      (chain (piece 250 85653 258136 4 0x520fa402987d18d4b3e49ea61fc3d (by decide +kernel))
      (chain (piece 250 258136 777279 4 0x51cfa6128c7d3014c3e97aa69f49c (by decide +kernel))
      (chain (piece 250 777279 2921938 5 0xa31f4cc518fa6528e7d321463e98ca31f4c4 (by decide +kernel))
      (chain (piece 250 2921938 9500075 5 0xa29f4d5518fa69a8c7d3451e3e9a0a31f4ce (by decide +kernel))
      (chain (piece 250 9500075 35268025 5 0xa29f4df514fa6ea8c7d36d463e9b2a29f4d7 (by decide +kernel))
      (chain (piece 250 35268025 130808275 5 0xa29f4e9514fa73a8a7d395453e9c6a29f4e1 (by decide +kernel))
      (chain (piece 250 130808275 484993925 5 0xa29f4f3514fa78a8a7d3bd453e9daa29f4eb (by decide +kernel))
      (chain (piece 250 484993925 1798058275 5 0xa29f4fd514fa7da8a7d3e5453e9eea29f4f5 (by decide +kernel))
      (piece 250 1798058275 3000000000 2 0x1423ea02a29f4ff (by decide +kernel)))))))))))
  · exact certify 251 14455 (by decide +kernel)
      (chain (piece 251 14455 180865 18 0x1313ecc6981f4564b4fa242607d0f5133e870881f4364a4f916a5e7c8992d3e03e881f01c438f80d25a7b85d153dc26969ea10408f507a227a0351c3f416831ea0a (by decide +kernel))
      (chain (piece 251 180865 2934001 19 0x23e7db351f3ed988f9f6cb47cfb6523e7db251f3ed908f9f6c747cfb6323e7db151f3ed88901f6c347cfb6123e7db051f3ed808f9f6bf4ccfb5ba667da81323ed16999f677 (by decide +kernel))
      (chain (piece 251 2934001 77954653 25 0x8f9f6e647cfb72a3e7db911f3edc68f9f6e247cfb70a3e7db811f3edbe8f9f6de47cfb6ea3e7db711f3edb68f9f6da47cfb6ca3e7db611f3edae8f9f6d647cfb6aa3e7db511f3eda68f9f6d247cfb68a3e7db411f3ed9e8f9f6ce (by decide +kernel))
      (chain (piece 251 77954653 2063541193 25 0x8f9f6ff47cfb7f23e7dbf51f3edf88f9f6fb47cfb7d23e7dbe51f3edf08f9f6f747cfb7b23e7dbd51f3ede88f9f6f347cfb7923e7dbc51f3ede08f9f6ef47cfb7723e7dbb51f3edd88f9f6eb47cfb7523e7dba51f3edd08f9f6e7 (by decide +kernel))
      (piece 251 2063541193 3012000000 3 0x2367dc091f3ee028f9f700 (by decide +kernel))))))
  · exact certify 252 14396 (by decide +kernel)
      (chain (piece 252 14396 154736 20 0x4c0fc2ca627d929313ec7c8e1f63844cfb1aa5e7d0b1283e84c979f21f444f90e2167c86cfd3e434971f017458f709a5a800410d3d81e891ea0d4791105a3683828ff3d0167e9e80a (by decide +kernel))
      (chain (piece 252 154736 2261664 18 0x1203f196901f8ca480fc64a427e321203f18e901f8c6480fc62a407e311213f186901f8c2480fc60a407e301203f17e9a1f8b74c0fc50a5e7e239343f0f6991f867 (by decide +kernel))
      (chain (piece 252 2261664 60189408 25 0x901f8e4480fc71a407e389203f1c2901f8e0480fc6fa407e379203f1ba901f8dc480fc6da407e369203f1b2901f8d8480fc6ba407e359203f1aa901f8d4480fc69a407e349203f1a2901f8d0480fc67a407e339203f19a901f8cc (by decide +kernel))
      (chain (piece 252 60189408 1593356256 25 0x901f8fd480fc7e2407e3ed203f1f4901f8f9480fc7c2407e3dd203f1ec901f8f5480fc7a2407e3cd203f1e4901f8f1480fc782407e3bd203f1dc901f8ed480fc762407e3ad203f1d4901f8e9480fc742407e39d203f1cc901f8e5 (by decide +kernel))
      (piece 252 1593356256 3024000000 5 0x8e1f902480fc80a407e401203f1fe901f8fe (by decide +kernel))))))
  · exact certify 253 14455 (by decide +kernel)
      (chain (piece 253 14455 131886 17 0x991f84b4bcfc20a4e7e0e1143f06a981f62c4ccfb122647d079083e838861f41b3f8fa0d2607e85d1c3e0269723a104b0f707a267b0351f3f416831ea0a (by decide +kernel))
      (chain (piece 253 131886 1742381 17 0x909fac9488fd642427eb1d213f58c909fac5484fd622467eb0d213f584909fac1484fd602427eafd333f570999faa14b8fd47a627e9f5303f4d4999fa5a (by decide +kernel))
      (chain (piece 253 1742381 46468021 25 0x909fae2484fd70a427eb81213f5be909fade484fd6ea427eb71213f5b6909fada484fd6ca427eb61213f5ae909fad6484fd6aa427eb51213f5a6909fad2484fd68a427eb41213f59e909face484fd66a427eb31213f596909faca (by decide +kernel))
      (chain (piece 253 46468021 1230290629 25 0x909fafb484fd7d2427ebe5213f5f0909faf7484fd7b2427ebd5213f5e8909faf3484fd792427ebc5213f5e0909faef484fd772427ebb5213f5d8909faeb484fd752427eba5213f5d0909fae7484fd732427eb95213f5c8909fae3 (by decide +kernel))
      (piece 253 1230290629 3036000000 7 0x23c7ec09213f602909fb00484fd7fa427ebf9213f5fa909fafc (by decide +kernel))))))
  · exact certify 254 14514 (by decide +kernel)
      (chain (piece 254 14514 297655 25 0x939fc984a4fe452527f1e92a3f8d4949fc5c49cfd29a4e7e91d253f47c8f1fa38454fd1aa4e7e0b9203f050931f82348cfb0f2127d8710e3ec36899f418490fa0b2327c8492340020869f00f434f8071fe7b8352042016889ec0a (by decide +kernel))
      (chain (piece 254 297655 7433570 24 0x488fe6a2447f34d223f9a4911fcd1488fe682447f33d223f99c911fccd488fe662447f32d223f994911fcc948cfe642447f31d223f98c911fcc5488fe622487f30d223f984919fcc1488fe602447f2fd293f978949fcaa (by decide +kernel))
      (chain (piece 254 7433570 197150410 25 0x911fced488fe762447f3ad223f9d4911fce9488fe742447f39d223f9cc911fce5488fe722447f38d223f9c4911fce1488fe702447f37d223f9bc911fcdd488fe6e2447f36d223f9b4911fcd9488fe6c2447f35d223f9ac911fcd5 (by decide +kernel))
      (piece 254 197150410 3048000000 21 0x8f9fd02488fe80a447f401223f9fe911fcfe488fe7ea447f3f1223f9f6911fcfa488fe7ca447f3e1223f9ee911fcf6488fe7aa447f3d1223f9e6911fcf2488fe78a447f3c1223f9de911fcee (by decide +kernel)))))
  · exact certify 255 20221 (by decide +kernel)
      (chain (piece 255 20221 151457 14 0x1373f8aa9a9fc474d0fe1e23e7f0dd353f45c9b1fa264c9000fa327e0712840c309a1f615414fb0a216818492f3e4208e22a0e (by decide +kernel))
      (chain (piece 255 151457 1760468 16 0x490ff64a487fb21233fd8e921fec6490ff62a467fb11253fd86919fec2490ff60a487fb01243fd7e9c1feb74e0ff5026e7fa2d383fcee9b1fe63 (by decide +kernel))
      (chain (piece 255 1760468 46789599 25 0x919fee248cff70a467fb81233fdbe919fede48cff6ea467fb71233fdb6919feda48cff6ca467fb61233fdae919fed648cff6aa467fb51233fda6919fed248cff68a467fb41233fd9e919fece48cff66a467fb31243fd96919feca (by decide +kernel))
      (chain (piece 255 46789599 1238804751 25 0x919fefb48cff7d2467fbe5233fdf0919fef748cff7b2467fbd5233fde8919fef348cff792467fbc5233fde0919feef48cff772467fbb5233fdd8919feeb48cff752467fba5233fdd0919fee748cff732467fb95233fdc8919fee3 (by decide +kernel))
      (piece 255 1238804751 3060000000 7 0x2407fc09233fe02919ff0048cff7fa467fbf9233fdfa919fefc (by decide +kernel))))))
  · exact certify 256 21248 (by decide +kernel)
      (chain (piece 256 21248 410100 22 0x12c4017895a00aa4a9004c258802292b400f4962006a4ad002e2527f94d293fc8e939fe3e474ff1ca327f8d9203f85e8f1fc294a4fe122467e8811c3f438881fa1b454fc0c24c7e0591c3ec249320010 (by decide +kernel))
      (chain (piece 256 410100 9732068 24 0x491006b2488035524401a892200d349100692488034524401a092a00cf491006724880335244019892a00cb495006524a80325254019092a00c7495006324a80315254018893200c3491006124a80305254018092a00bf (by decide +kernel))
      (chain (piece 256 9732068 257986964 25 0x92200ef4910077248803b524401d892200eb4910075248803a524401d092200e749100732488039524401c892200e349100712488038524401c092200df491006f2488037524401b892200db491006d2488036524401b092200d7 (by decide +kernel))
      (piece 256 257986964 3072000000 19 0x2428040924402029220100491007fa48803f924401fa92200fc491007da48803e924401f292200f8491007ba48803d924401ea92200f44910079a48803c924401e292200f0 (by decide +kernel)))))
  · exact certify 257 18176 (by decide +kernel)
      (chain (piece 257 18176 211446 19 0x264809d12f404c497a00574c50024a608010127400708b200364c0ff16a427f8a12d3fc44919fc1e430fe0e254818612e3f42c8e9f81249d1c082567d83d103e81c812000d (by decide +kernel))
      (chain (piece 257 211446 3907554 21 0x93202cf499016724c80b35264059893202cb499016524c80b25264059093202c7499016324c80b15264058893a02c3499016124c80b05264058093202bf4b9015da6080a9d324052697a0284 (by decide +kernel))
      (chain (piece 257 3907554 90732431 24 0x4950173a4c80b9925405ca92a02e44990171a4a80b8925405c292a02e0499016fa4a80b7925405ba93202dc499016da4c80b6926405b293202d8495016ba4a80b5926405aa93202d44990169a4c80b4926405a293202d0 (by decide +kernel))
      (chain (piece 257 90732431 2401618157 25 0x92a0300495017fa4a80bf925405fa92a02fc495017da4a80be925405f292a02f8495017ba4a80bd925405ea92a02f44950179a4a80bc925405e292a02f04950177a4a80bb925405da92a02ec4950175a4a80ba925405d293202e8 (by decide +kernel))
      (piece 257 2401618157 3084000000 2 0x1224060492a0301 (by decide +kernel))))))
  · exact certify 258 19908 (by decide +kernel)
      (chain (piece 258 19908 354300 23 0x258812ad2e40930972048a4b1023da58811ad29408bc96a02544b501242548090128404708ba02364890017a42800a5284004a941fe20478ff0e2247f86d183f830941fc1644cfd09a107e8492840020869f80f (by decide +kernel))
      (chain (piece 258 354300 7561735 23 0x24e8135127409a693a04d249d0268a4e81341274099e93a04ce49d0266a4e81331274099693a04ca49d0264a4e81321274098e93a04c649d0262a4e81311284098693a04c249d0260a4e81301274097e96a04bd (by decide +kernel))
      (chain (piece 258 7561735 154312435 23 0x24e813ad27409d493a04e949d027424e8139d27409cc93a04e549d027224e8138d27409c493a04e149d027024e8137d27409bc93a04dd49d026e24e8136d27409b493a04d949d026c24e8135d27409ac93a04d5 (by decide +kernel))
      (piece 258 154312435 3096000000 23 0x246814092740a0293a050049d027fa4e813f927409fa93a04fc49d027da4e813e927409f293a04f849d027ba4e813d927409ea93a04f449d0279a4e813c927409e293a04f049d0277a4e813b927409da93a04ec (by decide +kernel)))))
  · exact certify 259 14809 (by decide +kernel)
      (chain (piece 259 14809 210364 22 0x13440ce699a06614c5022b25a81129344088094a0438461021b264808b5244045097a0222499000f21c800712d40c30921fe17478fe09a127f049293f420852080f468fc072087e035263f416831f60a (by decide +kernel))
      (chain (piece 259 210364 3450472 20 0x4a1036725081b352840d9894206cb4a1036525081b252940d9094206c74a1036325081b152840d8895206c34a1036125081b052840d8094206bf4c1035da6681a9d3540d269aa0683 (by decide +kernel))
      (chain (piece 259 3450472 70525256 23 0x25081b952840dc894206e34a1037125081b852840dc094206df4a1036f25081b752840db894206db4a1036d25081b652840db094206d74a1036b25081b552840da894206d34a1036925081b452840da094206cf (by decide +kernel))
      (chain (piece 259 70525256 1436503688 23 0x25081bf12840df694206fa4a1037ca5081be12840dee94206f64a1037aa5081bd12840de694206f24a10378a5081bc12840dde94206ee4a10376a5081bb12840dd694206ea4a10374a5081ba12840dce94206e6 (by decide +kernel))
      (piece 259 1436503688 3108000000 6 0x12440e0494207014a1038025081bfd2840dfc94206fd (by decide +kernel))))))
  · exact certify 260 14868 (by decide +kernel)
      (chain (piece 260 14868 213519 22 0x135410e899a08624c9032ba6a819253440c809520638465031b266810b5254085096a04234a9010f21e808712e4003095a0016454ff09a147f8492b40020869fc0f44cfd0720a7e8352741416871f80a (by decide +kernel))
      (chain (piece 260 213519 3462129 20 0x4a5046725282335294119894a08cb4a50465252823252a4119094a08c74a5046325282315294118895a08c34a5046125282305294118094a08bf4c9045da688229d364112699a0884 (by decide +kernel))
      (chain (piece 260 3462129 70763517 23 0x2528239529411c894a08e34a504712528238529411c094a08df4a5046f2528237529411b894a08db4a5046d2528236529411b094a08d74a5046b2528235529411a894a08d34a504692528234529411a094a08cf (by decide +kernel))
      (chain (piece 260 70763517 1441356741 23 0x252823f129411f694a08fa4a5047ca52823e129411ee94a08f64a5047aa52823d129411e694a08f24a50478a52823c129411de94a08ee4a50476a52823b129411d694a08ea4a50474a52823a129411ce94a08e6 (by decide +kernel))
      (piece 260 1441356741 3120000000 6 0x1254120494a09014a50480252823fd29411fc94a08fd (by decide +kernel))))))
  · exact certify 261 17446 (by decide +kernel)
      (chain (piece 261 17446 180796 20 0x4d105312688215d36410929aa08404ad041c222820dd3040c5e9aa06284c9031123a8287d1a4083a99a06184b9160b24e800511040024961fe10430ff07a287f039063f81a9423c0b (by decide +kernel))
      (chain (piece 261 180796 2670974 19 0x25482b312a415969520aca4a90564a5682b212a4158e9520ac64a90562a5482b112c415869520ac24ad0560a5482b012a4157e99a0abb4d50553a6e82a4d34415089ba0a74 (by decide +kernel))
      (chain (piece 261 2670974 54623698 23 0x25482b8d2a415c49520ae14a9057025482b7d2a415bc9520add4a9056e25482b6d2a415b49520ad94a9056c25482b5d2a415ac9520ad54a9056a25482b4d2a415a49520ad14a9056825482b3d2a4159c9520acd (by decide +kernel))
      (chain (piece 261 54623698 1112809778 23 0x25482be92a415f29520af84a9057ba5482bd92a415ea9520af44a90579a5482bc92a415e29520af04a90577a5482bb92a415da9520aec4a90575a5482ba92a415d29520ae84a90573a5482b992a415ca9520ae4 (by decide +kernel))
      (piece 261 1112809778 3132000000 8 0x49d058125482c052a416009520aff4a9057f25482bf52a415f89520afb (by decide +kernel))))))
  · exact certify 262 18105 (by decide +kernel)
      (chain (piece 262 18105 133242 14 0x13e414929e20a3e4a1051c270820c13d4105098208234b1030f26e810653c4082a8ea10124d5000821a8003d163fc1c839fe0d (by decide +kernel))
      (chain (piece 262 133242 1214700 14 0x12c4198c9620cc54ad066225a8330d2b419849620cc14b10660258832fd3e419709f20ca14e90647280831ed3e418ce9e20a59 (by decide +kernel))
      (chain (piece 262 1214700 24965603 23 0x256833752b419b895a0cdb4ad066d256833652b419b095a0cd74ad066b256833552b419a895a0cd34ad0669256833452b419a095a0ccf4ad0667256833352b419989620ccb4ad0665258833252c4199095a0cc7 (by decide +kernel))
      (chain (piece 262 24965603 508668667 23 0x256833d12b419e695a0cf24ad0678a56833c12b419de95a0cee4ad0676a56833b12b419d695a0cea4ad0674a56833a12b419ce95a0ce64ad0672a56833912b419c695a0ce24ad0670a56833812b419be95a0cde (by decide +kernel))
      (piece 262 508668667 3144000000 14 0x12841a0495a0d014ad0680256833fd2b419fc95a0cfd4ad067e256833ed2b419f495a0cf94ad067c256833dd2b419ec95a0cf5 (by decide +kernel))))))
  · exact certify 263 21093 (by decide +kernel)
      (chain (piece 263 21093 265804 23 0x26883a293441cf49820e6b4bd072f2648315133418909820c404b9061c264828c52f4145496a26264bd05112548207912410389422c19429040d23281861244742e96a061544d0209a1a810492e4042087a160f (by decide +kernel))
      (chain (piece 263 265804 4548300 21 0x9620ed04b50767a5883b392c41d9a9620ecc4b50765a5a83b292d41d9296a0ec84b50763a5a83b192d41d8a96a0ec44b90761a5883b092d41d8296a0ec04b5075fa6883af13441d549920e98 (by decide +kernel))
      (chain (piece 263 4548300 92900100 23 0x25883b9d2c41dcc9620ee54b1077225883b8d2c41dc49620ee14b1077025883b7d2c41dbc9620edd4b1076e25883b6d2c41db49620ed94b1076c25883b5d2c41dac9620ed54b1076a25883b4d2c41da49620ed1 (by decide +kernel))
      (chain (piece 263 92900100 1892111700 23 0x25883bf92c41dfa9620efc4b1077da5883be92c41df29620ef84b1077ba5883bd92c41dea9620ef44b10779a5883bc92c41de29620ef04b10777a5883bb92c41dda9620eec4b10775a5883ba92c41dd29620ee8 (by decide +kernel))
      (piece 263 1892111700 3156000000 4 0x4a5078125883c052c41e009620eff (by decide +kernel))))))
  · exact certify 264 18247 (by decide +kernel)
      (chain (piece 264 18247 309763 24 0x4cd084c26a8422933420f699a106b4c1082f266839512c41c949720e424c5071da3a838dd2c418609720c294c9061225882881254143894a0819435040c25e820591940c2687206124bd02082208103d184041c84a020d (by decide +kernel))
      (chain (piece 264 309763 5221882 21 0x97210d14b9086825c8433d2e4219c97210cd4b9086625c8432d2e4219497210c94b9086425c8431d2e4218c97210c54b9086225e8430d2e4218497210c14b9086025c842fd35421789aa10aa (by decide +kernel))
      (chain (piece 264 5221882 93209767 22 0x12d421ce96a10e64b50872a5a843912e421c696a10e24b50870a5a843812d421be96a10de4b5086ea5a843712e421b697210da4b5086ca5c843612d421ae96a10d64b9086aa5c843512e421a697210d2 (by decide +kernel))
      (chain (piece 264 93209767 1898418739 23 0x25a843f92d421fa96a10fc4b5087da5a843e92d421f296a10f84b5087ba5a843d92d421ea96a10f44b50879a5a843c92d421e296a10f04b50877a5a843b92d421da96a10ec4b50875a5a843a92d421d296a10e8 (by decide +kernel))
      (piece 264 1898418739 3168000000 4 0x4a9088125a844052d4220096a10ff (by decide +kernel))))))
  · exact certify 265 18318 (by decide +kernel)
      (chain (piece 265 18318 226097 25 0x9ba12784c9093526c8497136420a49a210464bd081f256840e13541c6298a0e2a4c1071325883085174183e8fa0c1c4a9110ca34828613145c2c94220144590409a1e82049304802097a4a0f45d03082228183d194081c852040d (by decide +kernel))
      (chain (piece 265 226097 3532071 20 0x4bd096725e84b352f4259897a12cb4bd096525e84b252f4259097a12c74bd096325e84b152f4258898212c34bd096125e84b052f4258097a12bf4dd095da6e84aa5374252c9a21289 (by decide +kernel))
      (chain (piece 265 3532071 55540203 21 0x97a12e34bd097125e84b852f425c097a12df4bd096f25e84b752f425b897a12db4bd096d25e84b652f425b097a12d74bd096b25e84b552f425a897a12d34bd096925e84b452f425a097a12cf (by decide +kernel))
      (chain (piece 265 55540203 870628989 21 0x97a12f84bd097ba5e84bd92f425ea97a12f44bd0979a5e84bc92f425e297a12f04bd0977a5e84bb92f425da97a12ec4bd0975a5e84ba92f425d297a12e84bd0973a5e84b992f425ca97a12e4 (by decide +kernel))
      (piece 265 870628989 3180000000 10 0x12b4260497a13014bd098025e84bfd2f425fc97a12fd4bd097e25e84bed2f425f497a12f9 (by decide +kernel))))))

set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 50000 in
lemma batch266 (s : ℕ) (hl : 266 ≤ s) (hu : s < 285) : Good s := by
  interval_cases s
  · exact certify 266 20540 (by decide +kernel)
      (chain (piece 266 20540 184318 16 0x4e90a312728495d3c424929da12404c5091c26c850c53a420529aa10244d9070fa408387135418309ba0c154590509a20828493241020892080f (by decide +kernel))
      (chain (piece 266 184318 2092432 17 0x98214ca4c10a64a6285321304298e98214c64c10a62a6085311324298698214c24c10a60a6085301304297e9ca14bb4ed0a53a7a8524d3a429089ea1474 (by decide +kernel))
      (chain (piece 266 2092432 32989168 21 0x98214df4c10a6f2608ab753c429b898214db4c10a6d2608536530429b098214d74c10a6b2608535530429a898214d34c10a692608534530429a098214cf4c10a6726085335304299898214cb (by decide +kernel))
      (chain (piece 266 32989168 517174832 21 0x98214f44c10a79a60853c930429e298214f04c10a77a60853b930429da98214ec4c10a75a60853a930429d298214e84c10a73a608539930429ca98214e44c10a71a608538930429c298214e0 (by decide +kernel))
      (piece 266 517174832 3192000000 14 0x12c42a0498215014c10a80260853fd30429fc98214fd4c10a7e260853ed30429f498214f94c10a7c260853dd30429ec98214f5 (by decide +kernel))))))
  · exact certify 267 18460 (by decide +kernel)
      (chain (piece 267 18460 270119 22 0x13942d149c2167a4e50b352708597138428a49ba14464bd0a1fa5e850e137434629aa122b4d5091325c84085234203c8ba101c4b50b0ca28838613341c2c8e20c134a90508a4e8283d1b4101c862080d (by decide +kernel))
      (chain (piece 267 270119 4053755 20 0x4c50b67a6285b393142d9a98a16cc4c50b65a6285b293142d9299216c84c50b63a6285b193142d8a98a16c44cd0b61a6285b093142d8298a16c04c50b5fa7085af13842d549b21698 (by decide +kernel))
      (chain (piece 267 4053755 63742255 21 0x98a16e44c50b71a6285b893142dc298a16e04c50b6fa6285b793142dba98a16dc4c50b6da6285b693142db298a16d84c50b6ba6285b593142daa98a16d44c50b69a6285b493142da298a16d0 (by decide +kernel))
      (chain (piece 267 63742255 999073555 21 0x98a16f94c50b7c26285bdd3142dec98a16f54c50b7a26285bcd3142de498a16f14c50b7826285bbd3142ddc98a16ed4c50b7626285bad3142dd498a16e94c50b7426285b9d3142dcc98a16e5 (by decide +kernel))
      (piece 267 999073555 3204000000 9 0x96a17024c50b80a6285c013142dfe98a16fe4c50b7ea6285bf13142df698a16fa (by decide +kernel))))))
  · exact certify 268 13502 (by decide +kernel)
      (chain (piece 268 13502 56206 13 0x9d212224bd090f29084061344202ca2224114d50607a6a820311e448168e2060a4851404a70978210d408129f27407 (by decide +kernel))
      (chain (piece 268 56206 273393 8 0x5350c4229c861bd47430b8a5a164d5350b2025c858e94d4285e9ea1428 (by decide +kernel))
      (chain (piece 268 273393 2106198 14 0x1324319499218c94cd0c642648631d324318c99218c54c90c622688630d324318499a42c15290c60264862fd5043164a82189a (by decide +kernel))
      (chain (piece 268 2106198 33206202 21 0x99218df4c90c6f2648637532431b899218db4c90c6d2648636532431b099218d74c90c6b2648635532431a899218d34c90c692648634532431a099218cf4c90c6726486335324319899218cb (by decide +kernel))
      (chain (piece 268 33206202 520577298 21 0x99218f44c90c79a64863c932431e299218f04c90c77a64863b932431da99218ec4c90c75a64863a932431d299218e84c90c73a648639932431ca99218e44c90c71a648638932431c299218e0 (by decide +kernel))
      (piece 268 520577298 3216000000 14 0x12e4320499219014c90c80264863fd32431fc99218fd4c90c7e264863ed32431f499218f94c90c7c264863dd32431ec99218f5 (by decide +kernel)))))))
  · exact certify 269 18559 (by decide +kernel)
      (chain (piece 269 18559 94855 10 0x13143072a6a162f4f90b1428c85085264283c9fa1619505090b28a87845324481ea222a0c (by decide +kernel))
      (chain (piece 269 94855 344077 6 0x15143536a7a1a845410d37a8a86975504309aa721840 (by decide +kernel))
      (chain (piece 269 344077 4080337 18 0x1334359e99a1ace4cd0d66a6686b31344359699a1aca4d10d64a6886b21334358e9a21ac64d10d62a6686b11354358699a1ac24d10d60a6886b01344357ea8a1ab2 (by decide +kernel))
      (chain (piece 269 4080337 64160237 21 0x99a1ae44cd0d71a6686b8933435c299a1ae04cd0d6fa6686b7933435ba99a1adc4cd0d6da6686b6933435b299a1ad84cd0d6ba6686b5933435aa99a1ad44cd0d69a6686b4933435a299a1ad0 (by decide +kernel))
      (chain (piece 269 64160237 1005624857 21 0x99a1af94cd0d7c26686bdd33435ec99a1af54cd0d7a26686bcd33435e499a1af14cd0d7826686bbd33435dc99a1aed4cd0d7626686bad33435d499a1ae94cd0d7426686b9d33435cc99a1ae5 (by decide +kernel))
      (piece 269 1005624857 3228000000 9 0x9821b024cd0d80a6686c0133435fe99a1afe4cd0d7ea6686bf133435f699a1afa (by decide +kernel)))))))
  · exact certify 270 13780 (by decide +kernel)
      (chain (piece 270 13780 93635 16 0x4c50d1c284860c147468509c218244ed0b0fa4a858713a428309b214164810909a8684041164201e9c20c0c4810605a5c8a025384c41087a0809 (by decide +kernel))
      (chain (piece 270 93635 563307 10 0x135439809aa1cbf51d0e5c29087285444391ca521c7b5210e33a8c869654743492a2a1a3e (by decide +kernel))
      (chain (piece 270 563307 7894964 20 0x4d10e6a2688734d34439a49a21cd14d10e682688733d344399c9a21ccd4d10e6626a8732d35439949aa1cc94d50e6426a8731d354398c9aa1cc54d50e6226c8730d34439849aa1cc1 (by decide +kernel))
      (chain (piece 270 7894964 123965996 21 0x9a21ce94d10e742688739d34439cc9a21ce54d10e722688738d34439c49a21ce14d10e702688737d34439bc9a21cdd4d10e6e2688736d34439b49a21cd94d10e6c2688735d34439ac9a21cd5 (by decide +kernel))
      (chain (piece 270 123965996 1942568012 21 0x9a21cfe4d10e7ea68873f134439f69a21cfa4d10e7ca68873e134439ee9a21cf64d10e7aa68873d134439e69a21cf24d10e78a68873c134439de9a21cee4d10e76a68873b134439d69a21cea (by decide +kernel))
      (piece 270 1942568012 3240000000 4 0x4c50e81268874053443a009a21cff (by decide +kernel)))))))
  · exact certify 271 18559 (by decide +kernel)
      (chain (piece 271 18559 118608 13 0xa821c404cd0e1ca8e868c13743452a6218234d50c0f284858653642c2e92a14144d10908a3a84841174241e9ca2a0c (by decide +kernel))
      (chain (piece 271 118608 495070 7 0x26c87afd5343d64a9a1e9b5450f42aa6879bd4b438b8a6a1c4d (by decide +kernel))
      (chain (piece 271 495070 5360210 18 0x13643da29b21ed04d90f67a6a87b393643d9a9b21ecc4d90f65a6c87b293643d929b21ec84d90f63a6c87b193643d8a9b21ec44dd0f61a6c87b093649582a7a1ec0 (by decide +kernel))
      (chain (piece 271 5360210 83930271 21 0x9aa1ee64d50f72a6a87b913543dc69aa1ee24d50f70a6a87b813543dbe9aa1ede4d50f6ea6a87b713643db69b21eda4d50f6ca6a87b613543dae9aa1ed64d50f6aa6c87b513543da69aa1ed2 (by decide +kernel))
      (chain (piece 271 83930271 1315431849 21 0x9aa1efb4d50f7d26a87be53543df09aa1ef74d50f7b26a87bd53543de89aa1ef34d50f7926a87bc53543de09aa1eef4d50f7726a87bb53543dd89aa1eeb4d50f7526a87ba53543dd09aa1ee7 (by decide +kernel))
      (piece 271 1315431849 3252000000 7 0x26487c093543e029aa1f004d50f7fa6a87bf93543dfa9aa1efc (by decide +kernel)))))))
  · exact certify 272 13886 (by decide +kernel)
      (chain (piece 272 13886 113666 19 0x284879013443c729d220325010e15a828709539434409521a1d5010c0c272858592142c2697a36114c10a082308503d3a42018912100b445070524a8a025384cc1088a0c09 (by decide +kernel))
      (chain (piece 272 113666 966899 14 0x137441889c220c34dd106126e8830537441809ba20bf501105da84882a14344128a122084511103a282881894043caea1a1e49 (by decide +kernel))
      (chain (piece 272 966899 13472209 20 0x4dd106c26e8835d37441ac9ba20d54dd106a26e8834d37441a49ba20d14dd106826e8833d374419c9ba20cd4dd106626e8832d37441949ba20c94dd106426e8831d374418c9ba20c5 (by decide +kernel))
      (chain (piece 272 13472209 185462051 20 0x4dd107626e883ad37441d49ba20e94dd107426e8839d37441cc9ba20e54dd107226e8838d37441c49ba20e14dd107026e8837d37441bc9ba20dd4dd106e26e8836d37441b49ba20d9 (by decide +kernel))
      (chain (piece 272 185462051 2549157839 20 0x4dd108026e883fd37441fc9ba20fd4dd107e26e883ed37441f49ba20f94dd107c26e883dd37441ec9ba20f54dd107a26e883cd37441e49ba20f14dd107826e883bd37441dc9ba20ed (by decide +kernel))
      (piece 272 2549157839 3264000000 2 0x133442049ba2101 (by decide +kernel)))))))
  · exact certify 273 18559 (by decide +kernel)
      (chain (piece 273 18559 160678 15 0x2848815d4444092a1a20404d5101ca84878c54043c529ea1e244f90e0fa488707538434329c21a174a10c0a26e858452d42c1e9da2a0c (by decide +kernel))
      (chain (piece 273 160678 1441752 15 0x27088b1d384458c9c222c54e1116227488b0d38445849c222c14e1116027088afd4144576a1a22a75151149a8488a1145444e8a122262 (by decide +kernel))
      (chain (piece 273 1441752 20035704 20 0x4e1116da7088b6938445b29c222d84e1116ba7088b5938445aa9c222d44e11169a7088b4938445a29c222d04e11167a7088b39384459a9c222cc4e11165a7088b2938445929ca22c8 (by decide +kernel))
      (chain (piece 273 20035704 275657304 20 0x4e11177a7088bb938445da9c222ec4e11175a7088ba938445d29c222e84e11173a7088b9938445ca9c222e44e11171a7088b8938445c29c222e04e1116fa7088b7938445ba9c222dc (by decide +kernel))
      (piece 273 275657304 3276000000 19 0x26888c0938446029c223004e1117fa7088bf938445fa9c222fc4e1117da7088be938445f29c222f84e1117ba7088bd938445ea9c222f44e11179a7088bc938445e29c222f0 (by decide +kernel))))))
  · exact certify 274 18957 (by decide +kernel)
      (chain (piece 274 18957 133334 16 0x519142428c888f93144472a1a20315051014a7c880913f43c3ea1a1c1a4910e0c27686859234342699224114d50c07a78950311242c1c89a160d (by decide +kernel))
      (chain (piece 274 133334 1110211 14 0x1394498a9ca24c44ed1261a728930939449829ca24c04e5125fa84892ed444494ea3a249351d1241a8c891cd45448c2a2a2255 (by decide +kernel))
      (chain (piece 274 1110211 15459383 20 0x4e5126ca728936139449ae9ca24d64e5126aa728935139449a69ca24d24e51268a7289341394499e9ca24ce4e51266a728933139449969ca24ca4e51264a7489321394498e9ca24c6 (by decide +kernel))
      (chain (piece 274 15459383 212786477 20 0x4e51276a72893b139449d69ca24ea4e51274a72893a139449ce9ca24e64e51272a728939139449c69ca24e24e51270a728938139449be9ca24de4e5126ea728937139449b69ca24da (by decide +kernel))
      (chain (piece 274 212786477 2924731783 20 0x4e51280a728940139449fe9ca24fe4e5127ea72893f139449f69ca24fa4e5127ca72893e139449ee9ca24f64e5127aa72893d139449e69ca24f24e51278a72893c139449de9ca24ee (by decide +kernel))
      (piece 274 2924731783 3288000000 1 0x9aa2502 (by decide +kernel)))))))
  · exact certify 275 18559 (by decide +kernel)
      (chain (piece 275 18559 161676 17 0xa22245751d1224a8c8910136448749fa22325111115284888953c44040912201e4e1170d25a878613c4382c9221c134cd1008a48868411b4341e9f22a0c (by decide +kernel))
      (chain (piece 275 161676 1450994 15 0x27489b1d3a44d8c9d226c54e9136227889b0d3a44d849da26c14e9136027489afd4344d76a3226a7519134a28c89a114744ce8a222662 (by decide +kernel))
      (chain (piece 275 1450994 17681654 19 0x27489b693a44db29d226d84e9136ba7489b593a44daa9d226d44e91369a7489b493a44da29d226d04e91367a7489b393a44d9a9d226cc4e91365a7489b293a44d929da26c8 (by decide +kernel))
      (chain (piece 275 17681654 243352198 20 0x4e9137727489bb53a44dd89d226eb4e9137527489ba53a44dd09d226e74e9137327489b953a44dc89d226e34e9137127489b853a44dc09d226df4e9136f27489b753a44db89d226db (by decide +kernel))
      (piece 275 243352198 3300000000 20 0x4d9138127489c053a44e009d226ff4e9137f27489bf53a44df89d226fb4e9137d27489be53a44df09d226f74e9137b27489bd53a44de89d226f34e9137927489bc53a44de09d226ef (by decide +kernel))))))
  · exact certify 276 18492 (by decide +kernel)
      (chain (piece 276 18492 105589 14 0x13f44c78a9a2432515121528c89091424443ea2a201a499100c27a878594c4d8228ea1e124a11208a4c870411c4341e9f2280c (by decide +kernel))
      (chain (piece 276 105589 386482 6 0x15a45148aa2288e559143cab28a1895344ca8ac22645 (by decide +kernel))
      (chain (piece 276 386482 3671955 17 0x9da28ce4ed1466a768a3313c451969da28ca4f11464a788a3213b4518e9da28c64f11462a768a3113d451869da28c24f11460a788a3013c4b17eaba28be (by decide +kernel))
      (chain (piece 276 3671955 44427915 19 0x2768a3853b451c09da28df4ed146f2768a3753b451b89da28db4ed146d2768a3653b451b09da28d74ed146b2768a3553b451a89da28d34ed14692768a3453b451a09da28cf (by decide +kernel))
      (chain (piece 276 44427915 535888395 19 0x2768a3d13b451e69da28f24ed1478a768a3c13b451de9da28ee4ed1476a768a3b13b451d69da28ea4ed1474a768a3a13b451ce9da28e64ed1472a768a3913b451c69da28e2 (by decide +kernel))
      (piece 276 535888395 3312000000 14 0x137452049da29014ed14802768a3fd3b451fc9da28fd4ed147e2768a3ed3b451f49da28f94ed147c2768a3dd3b451ec9da28f5 (by decide +kernel)))))))
  · exact certify 277 20837 (by decide +kernel)
      (chain (piece 277 20837 162674 16 0x519142ba928a12548450809a2283b519131927c898b14644c4ca2a2420491120f2748b8692d4443099a22174b1100a27687845324381e9fa6e0c (by decide +kernel))
      (chain (piece 277 162674 1283533 14 0x13d4558c9ea2ac54f5156227c8ab0d3c455849ea2ac14f5156027a8aafd4645576a422aa751d154aa948aa114a454e8a3a2a62 (by decide +kernel))
      (chain (piece 277 1283533 15607556 19 0x2788ab653c455b09e22ad74f1156b2788ab553c455a89e22ad34f115692788ab453c455a09e22acf4f115672788ab353c455989ea2acb4f5156527a8ab253d455909ea2ac7 (by decide +kernel))
      (chain (piece 277 15607556 188443756 19 0x2788abb13c455d69e22aea4f11574a788aba13c455ce9e22ae64f11572a788ab913c455c69e22ae24f11570a788ab813c455be9e22ade4f1156ea788ab713c455b69e22ada (by decide +kernel))
      (chain (piece 277 188443756 2272052324 19 0x2788abfd3c455fc9e22afd4f1157e2788abed3c455f49e22af94f1157c2788abdd3c455ec9e22af54f1157a2788abcd3c455e49e22af14f115782788abbd3c455dc9e22aed (by decide +kernel))
      (piece 277 2272052324 3324000000 3 0x2728ac093c456029e22b00 (by decide +kernel)))))))
  · exact certify 278 22278 (by decide +kernel)
      (chain (piece 278 22278 205706 18 0x146458d4a0a2a5d5151529a868a91d414547c9a22a3a50d141927e8a0b1444504e9f226214c1130f278890692844830a022216485110a2788904526440208f2340f (by decide +kernel))
      (chain (piece 278 205706 1917222 16 0x4f91664a7c8b3213e4598e9f22cc64f91662a7c8b3113f459869f22cc24f91660a7c8b3013e4597ea2a2cbc51516552868b2614645914a2a2c7a (by decide +kernel))
      (chain (piece 278 1917222 23216129 19 0x27a8b3713e459b69f22cda4f5166ca7a8b3613d459ae9ea2cd64f5166aa7c8b3513d459a69ea2cd24f91668a7c8b3413e4599e9ea2cce4f51666a7c8b3313e459969f22cca (by decide +kernel))
      (chain (piece 278 23216129 280074889 19 0x27a8b3bd3d459dc9ea2ced4f5167627a8b3ad3d459d49ea2ce94f5167427a8b39d3d459cc9ea2ce54f5167227a8b38d3d459c49ea2ce14f5167027a8b37d3d459bc9ea2cdd (by decide +kernel))
      (piece 278 280074889 3336000000 19 0x2748b4093d45a029ea2d004f5167fa7a8b3f93d459fa9ea2cfc4f5167da7a8b3e93d459f29ea2cf84f5167ba7a8b3d93d459ea9ea2cf44f51679a7a8b3c93d459e29ea2cf0 (by decide +kernel))))))
  · exact certify 279 18559 (by decide +kernel)
      (chain (piece 279 18559 163978 19 0x28c8b1614345898a422c424d51a1e2628b0e13e45464a4a2a2a529151227a8a081264503c9ea2e1a4b5130c2828905928448269ba22114d11007a829a8311c4501c96a2a0c (by decide +kernel))
      (chain (piece 279 163978 1291631 14 0x13f45d8c9fa2ec54fd17622808bb0d3f45d849fa2ec14fd176027e8bafd4845d76a522ea75351749a928ba114c45ce8a4a2e62 (by decide +kernel))
      (chain (piece 279 1291631 13818761 18 0x13f45db09fa2ed74fd176b27e8bb553f45da89fa2ed34fd176927e8bb453f45da09fa2ecf4fd176727e8bb353f45d989fa2ecb4fd176527e8bb254045d909fa2ec7 (by decide +kernel))
      (chain (piece 279 13818761 146372831 18 0x13f45dd49fa2ee94fd177427e8bb9d3f45dcc9fa2ee54fd177227e8bb8d3f45dc49fa2ee14fd177027e8bb7d3f45dbc9fa2edd4fd176e27e8bb6d3f45db49fa2ed9 (by decide +kernel))
      (chain (piece 279 146372831 1548123907 18 0x13f45df89fa2efb4fd177d27e8bbe53f45df09fa2ef74fd177b27e8bbd53f45de89fa2ef34fd177927e8bbc53f45de09fa2eef4fd177727e8bbb53f45dd89fa2eeb (by decide +kernel))
      (piece 279 1548123907 3348000000 6 0x13b45e049fa2f014fd178027e8bbfd3f45dfc9fa2efd (by decide +kernel)))))))
  · exact certify 280 21038 (by decide +kernel)
      (chain (piece 280 21038 161684 19 0x2988b9554545c92a622e404a9171e25a8b8e14645862a422c29515161227c8a881274543c9f2281a4a9140c26e9485d3444c2c94a26134e51208a4c89041204441ea12740c (by decide +kernel))
      (chain (piece 280 161684 1135040 13 0xa0230c550118622848c30d4046184a0230c150118602808c2fd4946176a6230a75391849a9c8c20d4d460e6a623061 (by decide +kernel))
      (chain (piece 280 1135040 10665280 17 0xa0230d6501186aa808c35140461a6a0230d25011868a808c341404619ea0230ce5011866a808c3314046196a0230ca5012264a988c321404618ea0230c6 (by decide +kernel))
      (chain (piece 280 10665280 112966720 18 0x140461d0a0230e750118732808c39540461c8a0230e350118712808c38540461c0a0230df501186f2808c37540461b8a0230db501186d2808c36540461b0a0230d7 (by decide +kernel))
      (chain (piece 280 112966720 1194963520 18 0x140461f4a0230f9501187c2808c3dd40461eca0230f5501187a2808c3cd40461e4a0230f150118782808c3bd40461dca0230ed50118762808c3ad40461d4a0230e9 (by decide +kernel))
      (piece 280 1194963520 3360000000 8 0x4f118812808c4054046200a0230ff501187f2808c3f540461f8a0230fb (by decide +kernel)))))))
  · exact certify 281 21239 (by decide +kernel)
      (chain (piece 281 21239 165169 19 0x2968c15d4e46092a3a30414c1181e2948b8d54945c5a9ea2e285191611a6a8e07d274583c9fa2e1a4b5150c2708a85d254502a92a28134e91308a4e89841214481ea227a0c (by decide +kernel))
      (chain (piece 281 165169 1299729 14 0x1414658ca0a32c550519622868cb0d4146584a0a32c150519602828cafd4a46576a6a32a7539194a2988ca154f464e8a5a3262 (by decide +kernel))
      (chain (piece 281 1299729 13905399 18 0x141465b0a0a32d7505196b2828cb5541465a8a0a32d350519692828cb4541465a0a0a32cf50519672828cb354146598a0a32cb50519652828cb254246590a0a32c7 (by decide +kernel))
      (chain (piece 281 13905399 147290529 18 0x141465d4a0a32e950519742828cb9d41465cca0a32e550519722828cb8d41465c4a0a32e150519702828cb7d41465bca0a32dd505196e2828cb6d41465b4a0a32d9 (by decide +kernel))
      (chain (piece 281 147290529 1557830013 18 0x141465f8a0a32fb505197d2828cbe541465f0a0a32f7505197b2828cbd541465e8a0a32f350519792828cbc541465e0a0a32ef50519772828cbb541465d8a0a32eb (by decide +kernel))
      (piece 281 1557830013 3372000000 6 0x13d46604a0a330150519802828cbfd41465fca0a32fd (by decide +kernel)))))))
  · exact certify 282 22041 (by decide +kernel)
      (chain (piece 282 22041 243870 22 0x14a468f4a32346b515192f28e8c9514246492a4232414c5191e25e8c8e14146064a22302c5211813a868b8852945c3e9122e1e501190d2608b061394542e92a2a15481150a2828a04528450209122e0f (by decide +kernel))
      (chain (piece 282 243870 2216326 16 0x5091a652848d3254346990a1234c75091a632848d3154246988a2234c35091a612868d3054246980a1234bf5291a5e2948d2a94846930a52348a (by decide +kernel))
      (chain (piece 282 2216326 23582314 18 0x142469b8a1234db5091a6d2848d36542469b0a1234d75091a6b2848d35542469a8a1234d35091a692848d34542469a0a1234cf5091a672848d3354246998a1234cb (by decide +kernel))
      (chain (piece 282 23582314 249552254 18 0x142469dca1234ed5091a762848d3ad42469d4a1234e95091a742848d39d42469cca1234e55091a722848d38d42469c4a1234e15091a702848d37d42469bca1234dd (by decide +kernel))
      (chain (piece 282 249552254 2639320978 18 0x14246a00a1234ff5091a7f2848d3f542469f8a1234fb5091a7d2848d3e542469f0a1234f75091a7b2848d3d542469e8a1234f35091a792848d3c542469e0a1234ef (by decide +kernel))
      (piece 282 2639320978 3384000000 2 0x13e46a04a123501 (by decide +kernel)))))))
  · exact certify 283 18559 (by decide +kernel)
      (chain (piece 283 18559 99616 12 0x581191b2be8c8a94e46448a123020559170d25a8b8613a4942e9b22c1553d1508a548a841244501ea322a0c (by decide +kernel))
      (chain (piece 283 99616 288992 5 0xb0236845851b37ab28d1715c4689aafa3440 (by decide +kernel))
      (chain (piece 283 288992 1612729 11 0x2ba8db1d4346d8ca2236c550d1b6228a8db0d4346d84a2236c15111b602888dafd6246d64b12369b (by decide +kernel))
      (chain (piece 283 1612729 15953293 18 0x14346db2a1a36d850d1b6ba868db594346daaa1a36d450d1b69a868db494346da2a1a36d050d1b67a868db394346d9aa1a36cc5111b65a868db294446d92a2262c8 (by decide +kernel))
      (chain (piece 283 15953293 168959039 18 0x14346dd6a1a36ea50d1b74a868dba14346dcea1a36e650d1b72a868db914346dc6a1a36e250d1b70a868db814346dbea1a36de50d1b6ea868db714346db6a1a36da (by decide +kernel))
      (chain (piece 283 168959039 1786993301 18 0x14346dfaa1a36fc50d1b7da868dbe94346df2a1a36f850d1b7ba868dbd94346deaa1a36f450d1b79a868dbc94346de2a1a36f050d1b77a868dbb94346ddaa1a36ec (by decide +kernel))
      (piece 283 1786993301 3396000000 5 0x9fa370250d1b80a868dc014346dfea1a36fe (by decide +kernel))))))))
  · exact certify 284 18492 (by decide +kernel)
      (chain (piece 284 18492 210123 21 0xa6a386a5311b2e2968d9494b46c8ca22363e4d91b1da888d0d1474685aa0234285251911a728c87d244643c9f2301b4cd180c2768b85d2745c2a9422e134f51608a568b041454501a92a280c (by decide +kernel))
      (chain (piece 284 210123 1713725 15 0x28a8e321454718ea2a38c65151c62a8a8e3114647186a2238c25151c60a8a8e301454717ea6238bc5311c552948e2614d47114a62387a (by decide +kernel))
      (chain (piece 284 1713725 18244764 18 0x144471b4a2238d95111c6c2888e35d44471aca2238d55111c6a2888e34d44471a4a2238d15111c682888e33d444719ca2238cd5111c6628a8e32d4547194a2a38c9 (by decide +kernel))
      (chain (piece 284 18244764 193214484 18 0x144471d8a2238eb5111c752888e3a544471d0a2238e75111c732888e39544471c8a2238e35111c712888e38544471c0a2238df5111c6f2888e37544471b8a2238db (by decide +kernel))
      (chain (piece 284 193214484 2043480636 18 0x144471fca2238fd5111c7e2888e3ed44471f4a2238f95111c7c2888e3dd44471eca2238f55111c7a2888e3cd44471e4a2238f15111c782888e3bd44471dca2238ed (by decide +kernel))
      (piece 284 2043480636 3408000000 4 0x5011c812888e4054447200a2238ff (by decide +kernel)))))))

set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 50000 in
lemma batch285 (s : ℕ) (hl : 285 ≤ s) (hu : s < 300) : Good s := by
  interval_cases s
  · exact certify 285 12654 (by decide +kernel)
      (chain (piece 285 12654 17446 9 0x8f22e0b5ad3f0423689825374d410b1ac0064d127042869d01d2044410adaac05 (by decide +kernel))
      (chain (piece 285 17446 28124 6 0x13c45c22b9aae0c5112506aaca802d3245418afa9209 (by decide +kernel))
      (chain (piece 285 28124 76804 8 0x5b11b1429c8d089714643498232184f1270ba708c0552946026b32c80f (by decide +kernel))
      (chain (piece 285 76804 169273 3 0x2f28e13d6447082bca3633 (by decide +kernel))
      (chain (piece 285 169273 294338 2 0x17647500bda3a63 (by decide +kernel))
      (chain (piece 285 294338 520367 2 0x17b4757abe23a9c (by decide +kernel))
      (chain (piece 285 520367 1319484 4 0x5d11d62aea8eb0d4647584ba23ac0 (by decide +kernel))
      (chain (piece 285 1319484 2921316 3 0x2e88eb2d7447592ba23ac7 (by decide +kernel))
      (chain (piece 285 2921316 6414961 3 0x2e68eb45734759eb9a3acd (by decide +kernel))
      (chain (piece 285 6414961 14096887 3 0x2e68eb5d73475aab9a3ad3 (by decide +kernel))
      (chain (piece 285 14096887 30977387 3 0x2e68eb7573475b6b9a3ad9 (by decide +kernel))
      (chain (piece 285 30977387 68004671 3 0x2e68eb8d73475c2b9a3adf (by decide +kernel))
      (chain (piece 285 68004671 149322677 3 0x2e68eba573475ceb9a3ae5 (by decide +kernel))
      (chain (piece 285 149322677 327784807 3 0x2e68ebbd73475dab9a3aeb (by decide +kernel))
      (chain (piece 285 327784807 719520739 3 0x2e68ebd573475e6b9a3af1 (by decide +kernel))
      (chain (piece 285 719520739 1579369631 3 0x2e68ebed73475f2b9a3af7 (by decide +kernel))
      (piece 285 1579369631 3420000000 3 0x2de8ec0573475feb9a3afd (by decide +kernel))))))))))))))))))
  · exact certify 286 18626 (by decide +kernel)
      (chain (piece 286 18626 180694 21 0xa723a5c5391d2929a911194c4747c9c23a3b51d1c1a28e8e0b945470509d236245111b1025c8d879454683498a34184f5190ba528c8552446428a3230114b5180824e8b83d3748c1a9aa2c0c (by decide +kernel))
      (chain (piece 286 180694 1324023 14 0x1474798ca3a3cc551d1e622908f30d4747984a3a3cc151d1e6028e8f2fd4f47978a723caa5311e4c29e8f2294e478f4a7a3c6a (by decide +kernel))
      (chain (piece 286 1324023 12425019 17 0xa3a3cd751d1e6b28e8f35547479a8a3a3cd351d1e6928e8f34547479a0a3a3ccf51d1e6728e8f3354747998a3a3ccb51d1e6528e8f3254847990a3a3cc7 (by decide +kernel))
      (chain (piece 286 12425019 115437867 17 0xa3a3ce851d1e73a8e8f39947479caa3a3ce451d1e71a8e8f38947479c2a3a3ce051d1e6fa8e8f37947479baa3a3cdc51d1e6da8e8f36947479b2a3a3cd8 (by decide +kernel))
      (chain (piece 286 115437867 1071137877 17 0xa3a3cf951d1e7c28e8f3dd47479eca3a3cf551d1e7a28e8f3cd47479e4a3a3cf151d1e7828e8f3bd47479dca3a3ced51d1e7628e8f3ad47479d4a3a3ce9 (by decide +kernel))
      (piece 286 1071137877 3432000000 9 0xa1a3d0251d1e80a8e8f40147479fea3a3cfe51d1e7ea8e8f3f147479f6a3a3cfa (by decide +kernel)))))))
  · exact certify 287 18693 (by decide +kernel)
      (chain (piece 287 18693 216048 24 0x5411f362988f1794d478a8a7a3c485311e202648f0f12f47874a6a3a325051d16a868e8a13b470489d238214b91c0fa4e8e0794646c3499236184fd1d0ba5a8d0552546828a3a32114b919082508c03d384941a9ba2e0c (by decide +kernel))
      (chain (piece 287 216048 1734817 15 0x2928fb214847d8ea423ec65211f62a908fb114a47d86a423ec25211f60a908fb014847d7ea823ebc5411f552988fa654c47d16a823e7c (by decide +kernel))
      (chain (piece 287 1734817 16200248 17 0xa423ed95211f6c2908fb5d4847daca423ed55211f6a2908fb4d4847da4a423ed15211f682908fb3d4847d9ca423ecd5211f662908fb2d4847d94a423ec9 (by decide +kernel))
      (chain (piece 287 16200248 150502472 17 0xa423eea5211f74a908fba14847dcea423ee65211f72a908fb914847dc6a423ee25211f70a908fb814847dbea423ede5211f6ea908fb714847db6a423eda (by decide +kernel))
      (chain (piece 287 150502472 1396316008 17 0xa423efb5211f7d2908fbe54847df0a423ef75211f7b2908fbd54847de8a423ef35211f792908fbc54847de0a423eef5211f772908fbb54847dd8a423eeb (by decide +kernel))
      (piece 287 1396316008 3444000000 7 0x2888fc094847e02a423f005211f7fa908fbf94847dfaa423efc (by decide +kernel)))))))
  · exact certify 288 18760 (by decide +kernel)
      (chain (piece 288 18760 213453 23 0x29a901ad4c47cbca723e545251f24a9e8f9053847c789923e395291e19a8a8f0b54447850a723a234f51d0fa508e879474703499a38185011b0ba568d8552646c28a4234114bd1a082528c83d394601a94a300c (by decide +kernel))
      (chain (piece 288 213453 1520309 14 0x1494818ea4a40c65252062a92903114b48186a4a40c25252060a9290301494817ea8a40bc545205529e902615148114a8a407a (by decide +kernel))
      (chain (piece 288 1520309 14251951 17 0xa4a40d8525206ba929035949481aaa4a40d45252069a929034949481a2a4a40d05252067a9290339494819aa4a40cc5252065a92903294948192a5240c8 (by decide +kernel))
      (chain (piece 288 14251951 132418223 17 0xa4a40e952520742929039d49481cca4a40e552520722929038d49481c4a4a40e152520702929037d49481bca4a40dd525206e2929036d49481b4a4a40d9 (by decide +kernel))
      (chain (piece 288 132418223 1228571869 17 0xa4a40fa525207ca92903e149481eea4a40f6525207aa92903d149481e6a4a40f25252078a92903c149481dea4a40ee5252076a92903b149481d6a4a40ea (by decide +kernel))
      (piece 288 1228571869 3456000000 8 0x5152081292904054948200a4a40ff525207f292903f549481f8a4a40fb (by decide +kernel)))))))
  · exact certify 289 18827 (by decide +kernel)
      (chain (piece 289 18827 80851 14 0x15b47c58aa23e2651d1e10a608f07d554b4349da3a1952d1c0ba588e05556494229da3c1053d2506a6e960315554814952320c (by decide +kernel))
      (chain (piece 289 80851 314729 8 0x56d21472c2909ed5f484ceaea40595792024ab4900fd3048078aa23e35 (by decide +kernel))
      (chain (piece 289 314729 1989570 13 0xa5242c952d216429490b1d4a4858ca5242c5529216229897b0d5a48584a5a42c1529216029490afd5e48570afa42a1 (by decide +kernel))
      (chain (piece 289 1989570 18582630 17 0xa5242da529216ca9490b614a485aea5242d6529216aa9490b514a485a6a5242d25292168a9490b414a4859ea5242ce5292166a9490b314a48596a5242ca (by decide +kernel))
      (chain (piece 289 18582630 172620690 17 0xa5242eb529217529490ba54a485d0a5242e7529217329490b954a485c8a5242e3529217129490b854a485c0a5242df529216f29490b754a485b8a5242db (by decide +kernel))
      (chain (piece 289 172620690 1601507490 17 0xa5242fc529217da9490be94a485f2a5242f8529217ba9490bd94a485eaa5242f45292179a9490bc94a485e2a5242f05292177a9490bb94a485daa5242ec (by decide +kernel))
      (piece 289 1601507490 3468000000 6 0x14648604a524301529218029490bfd4a485fca5242fd (by decide +kernel))))))))
  · exact certify 290 19564 (by decide +kernel)
      (chain (piece 290 19564 103934 13 0x9d2423c569201a2ba900ad5a47c48a4a3e205651e0da748f061424742e96a3a1555d2c08a848d8414b4681a95a480c (by decide +kernel))
      (chain (piece 290 103934 383711 7 0x2c2912855c4891cafa447c58522342b0909695e48496ada4241 (by decide +kernel))
      (chain (piece 290 383711 2278273 13 0xa5a44ca5312264a98913214b4898ea5a44c65312262a96913114d48986a5a44c25312260a989b301624897eafa44b9 (by decide +kernel))
      (chain (piece 290 2278273 21255827 17 0xa5a44db52d226d296913654b489b0a5a44d752d226b296913554b489a8a5a44d352d2269296913454b489a0a5a44cf52d2267296913354b48998a5a44cb (by decide +kernel))
      (chain (piece 290 21255827 197388871 17 0xa5a44ec52d2275a96913a94b489d2a5a44e852d2273a96913994b489caa5a44e452d2271a96913894b489c2a5a44e052d226fa96913794b489baa5a44dc (by decide +kernel))
      (chain (piece 290 197388871 1831253197 17 0xa5a44fd52d227e296913ed4b489f4a5a44f952d227c296913dd4b489eca5a44f552d227a296913cd4b489e4a5a44f152d2278296913bd4b489dca5a44ed (by decide +kernel))
      (piece 290 1831253197 3480000000 5 0xa3a450252d2280a96914014b489fea5a44fe (by decide +kernel))))))))
  · exact certify 291 17202 (by decide +kernel)
      (chain (piece 291 17202 51569 10 0x17347c369da3e185e11d0926e8e845324702095a380f4f12506a6e8d831665301290a340b (by decide +kernel))
      (chain (piece 291 51569 115204 4 0x531221f2fe908c5824844c9fa4022 (by decide +kernel))
      (chain (piece 291 115204 201106 2 0x182488b4bea4446 (by decide +kernel))
      (chain (piece 291 201106 349824 2 0x18048d1ec024674 (by decide +kernel))
      (chain (piece 291 349824 790780 3 0x2f891b057c48d7ec1a46ae (by decide +kernel))
      (chain (piece 291 790780 1755980 3 0x2f891b1d7c48d8abea46c3 (by decide +kernel))
      (chain (piece 291 1755980 3874517 3 0x2f691b357b48d96be246c9 (by decide +kernel))
      (chain (piece 291 3874517 8520299 3 0x2f691b4d7b48da2bda46cf (by decide +kernel))
      (chain (piece 291 8520299 18719189 3 0x2f691b657b48daebda46d5 (by decide +kernel))
      (chain (piece 291 18719189 41127943 3 0x2f691b7d7b48dbabda46db (by decide +kernel))
      (chain (piece 291 41127943 90300919 3 0x2f691b957b48dc6bda46e1 (by decide +kernel))
      (chain (piece 291 90300919 198252247 3 0x2f691bad7b48dd2bda46e7 (by decide +kernel))
      (chain (piece 291 198252247 435186371 3 0x2f691bc57b48ddebda46ed (by decide +kernel))
      (chain (piece 291 435186371 955262299 3 0x2f691bdd7b48deabda46f3 (by decide +kernel))
      (chain (piece 291 955262299 2096812573 3 0x2f691bf57b48df6bda46f9 (by decide +kernel))
      (piece 291 2096812573 3492000000 2 0x17648e02bda46ff (by decide +kernel)))))))))))))))))
  · exact certify 292 19028 (by decide +kernel)
      (chain (piece 292 19028 162381 19 0x2a6919514d48c92aa246414f1231e268918e95348864a7a442c5512213a9c90885334843e96a421e51d200da78900614447c2ea7a54125151e08a668e8414547c1c9ca380c (by decide +kernel))
      (chain (piece 292 162381 1038406 13 0xa7248c453d2461a9c923094e49182a7248c0539245faac922f15549154a9a489855924452a8921ed53490d6a8a465e (by decide +kernel))
      (chain (piece 292 1038406 8535789 16 0x535246a29a9234d4d491a4a6a48d1539246829c9233d4d4919ca6a48cd539246629c9232d4e49194a7248c9539246429c9231d4e4918ca7248c5 (by decide +kernel))
      (chain (piece 292 8535789 79340913 17 0xa6a48e5535247229a9238d4d491c4a6a48e1535247029a9237d4d491bca6a48dd535246e29c9236d4d491b4a6a48d9535246c29a9235d4d491aca6a48d5 (by decide +kernel))
      (chain (piece 292 79340913 736242687 17 0xa6a48f6535247aa9a923d14d491e6a6a48f25352478a9a923c14d491dea6a48ee5352476a9a923b14d491d6a6a48ea5352474a9a923a14d491cea6a48e6 (by decide +kernel))
      (piece 292 736242687 3504000000 12 0x525248129a924054d49200a6a48ff535247f29a923f54d491f8a6a48fb535247d29a923e54d491f0a6a48f7 (by decide +kernel)))))))
  · exact certify 293 19631 (by decide +kernel)
      (chain (piece 293 19631 162860 20 0x551242a2ac9212153490809c2483c529231baa8918bd4848c52aa244245052210a689107d2e4883ca6a421a4bd210ca5690861454802ea823e124e52408a748f0414f4941a9ba4a0c (by decide +kernel))
      (chain (piece 293 162860 1041515 13 0xa7a4ac45452561a9e92b094f49582a7a4ac053d255faae92af15749554aaa4a9855d25452ae929e952494d6a92485e (by decide +kernel))
      (chain (piece 293 1041515 8587055 16 0x53d256a29e92b4d4f495a4a7a4ad153d256829e92b3d4f4959ca7a4acd53d256629e92b2d4f49594a7a4ac9541256429e92b1d4f4958ca7a4ac5 (by decide +kernel))
      (chain (piece 293 8587055 70011985 16 0x53d257229e92b8d4f495c4a7a4ae153d257029e92b7d4f495bca7a4add53d256e29e92b6d4f495b4a7a4ad953d256c29e92b5d4f495aca7a4ad5 (by decide +kernel))
      (chain (piece 293 70011985 569913055 16 0x53d257a29e92bcd4f495e4a7a4af153d257829e92bbd4f495dca7a4aed53d257629e92bad4f495d4a7a4ae953d257429e92b9d4f495cca7a4ae5 (by decide +kernel))
      (piece 293 569913055 3516000000 14 0x14b49604a7a4b0153d258029e92bfd4f495fca7a4afd53d257e29e92bed4f495f4a7a4af953d257c29e92bdd4f495eca7a4af5 (by decide +kernel)))))))
  · exact certify 294 19363 (by decide +kernel)
      (chain (piece 294 19363 34444 7 0x278938594c4f024aca60115f96c06a708f841504781a982420c (by decide +kernel))
      (chain (piece 294 34444 57609 4 0x5352310b02910652c48830be2c612 (by decide +kernel))
      (chain (piece 294 57609 116592 3 0x2a0928f98349062c324826 (by decide +kernel))
      (chain (piece 294 116592 203190 2 0x186494b4c0a4a46 (by decide +kernel))
      (chain (piece 294 203190 353468 2 0x1844991ec224c74 (by decide +kernel))
      (chain (piece 294 353468 613248 2 0x1804997ec3a4cae (by decide +kernel))
      (chain (piece 294 613248 1362048 3 0x300933158149986c024cc1 (by decide +kernel))
      (chain (piece 294 1362048 3007699 3 0x2fe9332d7f49992c024cc7 (by decide +kernel))
      (chain (piece 294 3007699 6622453 3 0x2fe933457f4999ebfa4ccd (by decide +kernel))
      (chain (piece 294 6622453 14552851 3 0x2fe9335d7f499aabfa4cd3 (by decide +kernel))
      (chain (piece 294 14552851 31979351 3 0x2fe933757f499b6bfa4cd9 (by decide +kernel))
      (chain (piece 294 31979351 70204283 3 0x2fe9338d7f499c2bfa4cdf (by decide +kernel))
      (chain (piece 294 70204283 154152521 3 0x2fe933a57f499cebfa4ce5 (by decide +kernel))
      (chain (piece 294 154152521 338387011 3 0x2fe933bd7f499dabfa4ceb (by decide +kernel))
      (chain (piece 294 338387011 742793647 3 0x2fe933d57f499e6bfa4cf1 (by decide +kernel))
      (chain (piece 294 742793647 1630454363 3 0x2fe933ed7f499f2bfa4cf7 (by decide +kernel))
      (piece 294 1630454363 3528000000 3 0x2f4934057f499febfa4cfd (by decide +kernel))))))))))))))))))
  · exact certify 295 13161 (by decide +kernel)
      (chain (piece 295 13161 22010 6 0x1364941ab0a3a0a59949042f4b48193b49c10a9a8206 (by decide +kernel))
      (chain (piece 295 22010 58463 6 0x14349046c12461a4e9230c2fa908493b48422b0a5a0e (by decide +kernel))
      (chain (piece 295 58463 116939 3 0x2a2930f98449462c224a27 (by decide +kernel))
      (chain (piece 295 116939 204232 2 0x188498b4c124c46 (by decide +kernel))
      (chain (piece 295 204232 358023 2 0x18949d1ec2a4e74 (by decide +kernel))
      (chain (piece 295 358023 614845 2 0x18149d7ec2a4eaf (by decide +kernel))
      (chain (piece 295 614845 1365595 3 0x30293b158249d86c0a4ec1 (by decide +kernel))
      (chain (piece 295 1365595 3023405 3 0x30293b2d8149d92c0a4ec7 (by decide +kernel))
      (chain (piece 295 3023405 6639744 3 0x30093b458049d9ec024ecd (by decide +kernel))
      (chain (piece 295 6639744 14590848 3 0x30093b5d8049daac024ed3 (by decide +kernel))
      (chain (piece 295 14590848 32062848 3 0x30093b758049db6c024ed9 (by decide +kernel))
      (chain (piece 295 32062848 70387584 3 0x30093b8d8049dc2c024edf (by decide +kernel))
      (chain (piece 295 70387584 154555008 3 0x30093ba58049dcec024ee5 (by decide +kernel))
      (chain (piece 295 154555008 339270528 3 0x30093bbd8049ddac024eeb (by decide +kernel))
      (chain (piece 295 339270528 744733056 3 0x30093bd58049de6c024ef1 (by decide +kernel))
      (chain (piece 295 744733056 1634711424 3 0x30093bed8049df2c024ef7 (by decide +kernel))
      (piece 295 1634711424 3540000000 3 0x2f693c058049dfec024efd (by decide +kernel))))))))))))))))))
  · exact certify 296 16874 (by decide +kernel)
      (chain (piece 296 16874 103272 18 0x13849c78ae24c355692616a9c930a15b49444a124a1f575240d276920614948c2e9a246154bd230a2a2910453748420a4a460e4f9200629099029555441297a3c0a (by decide +kernel))
      (chain (piece 296 103272 404001 8 0x57d2853ac29424d614a106b02507357d2730abc939556049c90ad24e3f (by decide +kernel))
      (chain (piece 296 404001 3029494 15 0x2a494331524a196a9250ca5492864aa694321524a18ea9250c65492862aa494311544a186a9250c254d2860aa494301524a17eae250bb (by decide +kernel))
      (chain (piece 296 3029494 24754106 16 0x549286e2a49436d524a1b4a9250d9549286c2a49435d524a1aca9250d5549286a2a49434d524a1a4a9250d154928682a49433d524a19ca9250cd (by decide +kernel))
      (chain (piece 296 24754106 201563258 16 0x54928762a4943ad524a1d4a9250e954928742a49439d524a1cca9250e554928722a49438d524a1c4a9250e154928702a49437d524a1bca9250dd (by decide +kernel))
      (chain (piece 296 201563258 1640331914 16 0x549287e2a4943ed524a1f4a9250f9549287c2a4943dd524a1eca9250f5549287a2a4943cd524a1e4a9250f154928782a4943bd524a1dca9250ed (by decide +kernel))
      (piece 296 1640331914 3552000000 6 0x14e4a204a92510154928802a4943fd524a1fca9250fd (by decide +kernel))))))))
  · exact certify 297 16826 (by decide +kernel)
      (chain (piece 297 16826 30349 6 0x15548c22b1a5a0e5d56d05284908314947c14b4acc08 (by decide +kernel))
      (chain (piece 297 30349 58820 6 0x154498429ca4c1f5b9300ca74928614a5082ebc27012 (by decide +kernel))
      (chain (piece 297 58820 117633 3 0x2a6940f98749c62c324e27 (by decide +kernel))
      (chain (piece 297 117633 205274 2 0x18a4a0b4c2a5046 (by decide +kernel))
      (chain (piece 297 205274 360756 2 0x18c4a51ec425274 (by decide +kernel))
      (chain (piece 297 360756 619636 2 0x1844a57ec4252af (by decide +kernel))
      (chain (piece 297 619636 1372689 3 0x30694b15854a586c1a52c1 (by decide +kernel))
      (chain (piece 297 1372689 3039111 3 0x30694b2d834a592c2252c7 (by decide +kernel))
      (chain (piece 297 3039111 6691617 3 0x30694b45834a59ec1a52cd (by decide +kernel))
      (chain (piece 297 6691617 14704839 3 0x30694b5d834a5aac1a52d3 (by decide +kernel))
      (chain (piece 297 14704839 32229842 3 0x30494b75834a5b6c1a52d9 (by decide +kernel))
      (chain (piece 297 32229842 70937487 3 0x30694b8d824a5c2c1a52df (by decide +kernel))
      (chain (piece 297 70937487 155359982 3 0x30494ba5834a5cec1a52e5 (by decide +kernel))
      (chain (piece 297 155359982 341037562 3 0x30494bbd824a5dac1252eb (by decide +kernel))
      (chain (piece 297 341037562 748611874 3 0x30494bd5824a5e6c1252f1 (by decide +kernel))
      (chain (piece 297 748611874 1643225546 3 0x30494bed824a5f2c1252f7 (by decide +kernel))
      (piece 297 1643225546 3564000000 3 0x2fc94c05824a5fec1252fd (by decide +kernel))))))))))))))))))
  · exact certify 298 15129 (by decide +kernel)
      (chain (piece 298 15129 27323 9 0x99a48115912207278910314a4c814aaaa6094c520052d4ab0213047c12b9ae206 (by decide +kernel))
      (chain (piece 298 27323 52882 6 0x182498349f24c1852d250baac95049454fc22c2aec0e (by decide +kernel))
      (chain (piece 298 52882 117980 4 0x551291f300940c97a4a050aea4e22 (by decide +kernel))
      (chain (piece 298 117980 203711 2 0x1874a4b4c325246 (by decide +kernel))
      (chain (piece 298 203711 358265 2 0x18b4a91cc625473 (by decide +kernel))
      (chain (piece 298 358265 621233 2 0x1854a97ec6a54ae (by decide +kernel))
      (chain (piece 298 621233 1057290 2 0x1864a986c2a54c1 (by decide +kernel))
      (chain (piece 298 1057290 1797569 2 0x1854a98ec2a54c5 (by decide +kernel))
      (chain (piece 298 1797569 3966524 3 0x30895335844a996c2a54c9 (by decide +kernel))
      (chain (piece 298 3966524 8722628 3 0x3089534d844a9a2c2254cf (by decide +kernel))
      (chain (piece 298 8722628 19163708 3 0x30895365844a9aec2254d5 (by decide +kernel))
      (chain (piece 298 19163708 42104596 3 0x3089537d844a9bac2254db (by decide +kernel))
      (chain (piece 298 42104596 92445268 3 0x30895395844a9c6c2254e1 (by decide +kernel))
      (chain (piece 298 92445268 202960084 3 0x308953ad844a9d2c2254e7 (by decide +kernel))
      (chain (piece 298 202960084 445520612 3 0x308953c5844a9dec2254ed (by decide +kernel))
      (chain (piece 298 445520612 977946628 3 0x308953dd844a9eac2254f3 (by decide +kernel))
      (chain (piece 298 977946628 2146604956 3 0x308953f5844a9f6c2254f9 (by decide +kernel))
      (piece 298 2146604956 3576000000 2 0x17f4aa02c2254ff (by decide +kernel)))))))))))))))))))
  · exact certify 299 17051 (by decide +kernel)
      (chain (piece 299 17051 87097 17 0xada522f58929142be940893e4a040982501f5112f0e2b2938653149c30a624c1755d2809286928453b49020ab24a0d4dd23062969a0295755012992420a (by decide +kernel))
      (chain (piece 299 87097 407454 10 0x1624ad4eb2256935852b422c8959d15d4a8c6b1a545758d2a24aaa95109454a87aaba5237 (by decide +kernel))
      (chain (piece 299 407454 2685726 14 0x1564ad96ab256ca5592b64aac95b21564ad8eab256c65592b62aac95b11574ad86ab256c25592b60aac95b01564ad7eafa56bb (by decide +kernel))
      (chain (piece 299 2685726 19202051 15 0x2aa95b69554adb2aaa56d85552b6baaa95b59554adaaaaa56d45552b69aaa95b49554ada2ab256d05592b67aaa95b39554ad9aab256cc (by decide +kernel))
      (chain (piece 299 19202051 137248067 15 0x2aa95ba5554add0aaa56e75552b732aa95b95554adc8aaa56e35552b712aa95b85554adc0aaa56df5552b6f2aa95b75554adb8aaa56db (by decide +kernel))
      (chain (piece 299 137248067 979816783 15 0x2aa95be1554adeeaaa56f65552b7aaaa95bd1554ade6aaa56f25552b78aaa95bc1554addeaaa56ee5552b76aaa95bb1554add6aaa56ea (by decide +kernel))
      (piece 299 979816783 3588000000 10 0x1514ae04aaa57015552b802aa95bfd554adfcaaa56fd5552b7e2aa95bed554adf4aaa56f9 (by decide +kernel))))))))

lemma allGood (s : ℕ) (hl : 9 ≤ s) (hu : s < 300) : Good s := by
  by_cases h9 : s < 166
  · exact batch9 s (by omega) h9
  by_cases h166 : s < 215
  · exact batch166 s (by omega) h166
  by_cases h215 : s < 245
  · exact batch215 s (by omega) h215
  by_cases h245 : s < 266
  · exact batch245 s (by omega) h245
  by_cases h266 : s < 285
  · exact batch266 s (by omega) h266
  exact batch285 s (by omega) hu

end Wide

theorem OMA.solution : OMA.R_oeis_a290268_R2_H1_R1_H3_R1.H1 := by
  intro d q hd hl hq ht
  apply Wide.transfer d q (by omega)
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  exact Wide.allGood s (by omega) (by omega) q hq ht
