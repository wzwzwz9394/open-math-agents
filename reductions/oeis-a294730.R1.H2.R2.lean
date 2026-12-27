import OMAReductions.R_oeis_a294730_R1
import Mathlib

/-!
# Simultaneous trace tests for the two exponential midpoints

OEIS A294730, A181490. Step of the reduction in PR #119577.

Replace both twin-prime predicates by backward iteration problems in
finite rings. The maps are normalized Chebyshev polynomials at degrees
two and three, coming from z + z⁻¹. Only one witness per pair is needed.
Both directions are proved, including the composite-modulus obstruction.

For n = k+2 with n prime and n = 1 mod 6, the input is a single
k-fold preimage of -1 under t ↦ t³-3t modulo the product of the
neighbors of 2·3^(k+1). For the output we can sharpen the binary test.

* At 3·2^(k+1)-1, the fixed seed 110 works. In the prime case the
  Frobenius signs of √7 and √3 are opposite, and the cube of the
  trace-5 element has trace 110.
* At Q = 3·2^(k+1)+1, one may take a prime witness r satisfying
  (r-1)² < Q. Quadratic reciprocity excludes every r with r-1 ∣ k+1.

The two transfers remain open. Theorem equivalence proves that neither
specialization adds a new assumption to the original statement.
For background on higher-degree Lucas–Lehmer recurrences see
https://arxiv.org/abs/2010.02677. The arguments here are self-contained.
-/

namespace OMA.R_oeis_a294730_R1_H2_R2
open OMA.S_oeis_a294730


lemma map_iter {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (p k : ℕ) (x : R) :
    f ((fun t : R => if p = 2 then t^2 - 2 else t^3 - 3*t)^[k] x) =
      (fun t : S => if p = 2 then t^2 - 2 else t^3 - 3*t)^[k] (f x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    rw [apply_ite f,map_sub,map_sub,map_pow,map_pow,map_mul,ih,map_ofNat,map_ofNat]

section
variable {K : Type} [Field K]

lemma trace_pow {p : ℕ} (hp : p = 2 ∨ p = 3) {z : K} (hz : z ≠ 0) (k : ℕ) :
    (fun t : K => if p = 2 then t^2 - 2 else t^3 - 3*t)^[k] (z+z⁻¹) =
      z^(p^k) + (z^(p^k))⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih,pow_succ p k,pow_mul]
    generalize he : z^(p^k) = y
    have yn : y ≠ 0 := he ▸ pow_ne_zero _ hz
    rcases hp with rfl|rfl <;> norm_num <;> field_simp <;> ring

lemma trace_fiber {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    x+x⁻¹ = y+y⁻¹ ↔ x = y ∨ x = y⁻¹ := by
  constructor
  · intro e
    have h : (x-y)*(x*y-1) = 0 := by
      field_simp at e
      linear_combination e
    rcases mul_eq_zero.mp h with h|h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (eq_inv_of_mul_eq_one_left (sub_eq_zero.mp h))
  · rintro (rfl|rfl) <;> simp [add_comm]

lemma end_trace {p : ℕ} (hp : p = 2 ∨ p = 3) (nc : (p : K) ≠ 0)
    {y : K} (hy : y ≠ 0) :
    y+y⁻¹ = (if p = 2 then -2 else -1) ↔ y^p = 1 ∧ y ≠ 1 := by
  rcases hp with rfl|rfl
  · have h : (-1 : K) ≠ 1 := by
      intro e
      norm_num at nc
      exact nc (by linear_combination -e)
    rw [if_pos rfl, show (-2 : K) = -1 + (-1)⁻¹ by simp;ring,trace_fiber hy (by simp)]
    simp only [inv_neg,inv_one,or_self]
    constructor
    · rintro rfl
      exact ⟨by norm_num,h⟩
    · rintro ⟨e,ne⟩
      exact (sq_eq_one_iff.mp e).resolve_left ne
  · rw [if_neg (by decide : (3 : ℕ) ≠ 2)]
    have eq : y+y⁻¹ = -1 ↔ y^2+y+1 = 0 := by
      field_simp
      constructor <;> intro e <;> linear_combination e
    rw [eq]
    constructor
    · intro e
      refine ⟨by linear_combination (y-1)*e,?_⟩
      rintro rfl
      norm_num at nc
      exact nc (by linear_combination e)
    · rintro ⟨e,ne⟩
      exact (mul_eq_zero.mp (show (y-1)*(y^2+y+1) = 0 by linear_combination e)).resolve_left
        (sub_ne_zero.mpr ne)

lemma exact_order {p : ℕ} (pp : p.Prime) (k : ℕ) (z : K) :
    (z^(p^k))^p = 1 ∧ z^(p^k) ≠ 1 ↔ IsPrimitiveRoot z (p^(k+1)) := by
  rw [← pow_mul,← pow_succ]
  constructor
  · rintro ⟨h,ne⟩
    obtain ⟨j,le,ej⟩ := (Nat.dvd_prime_pow pp).mp (orderOf_dvd_of_pow_eq_one h)
    rw [IsPrimitiveRoot.iff_orderOf,ej]
    by_cases hj : j = k+1
    · rw [hj]
    exact (ne (orderOf_dvd_iff_pow_eq_one.mp (ej.symm ▸
      (pow_dvd_pow p (by omega : j ≤ k))))).elim
  · intro h
    exact ⟨h.pow_eq_one,h.pow_ne_one_of_pos_of_lt (pow_ne_zero _ pp.ne_zero)
      (pow_lt_pow_right₀ pp.one_lt (Nat.lt_succ_self _))⟩
end


section
variable {q : ℕ} {K : Type} [Field K] [CharP K q]

lemma small_cast (hq : 3 < q) {a : ℕ} (pos : 0 < a) (ha : a ≤ 3) :
    (a : K) ≠ 0 := fun h =>
  (by omega : a < q).not_ge (Nat.le_of_dvd pos ((CharP.cast_eq_zero_iff K q a).mp h))

lemma lift_trace [IsAlgClosed K] (hq : 3 < q) (x : K) :
    ∃ z : K, z ≠ 0 ∧ z + z⁻¹ = x := by
  have two : (2:K) ≠ 0 := by simpa using (small_cast (K := K) hq (a := 2) (by decide) (by decide))
  obtain ⟨d,hd⟩ := IsAlgClosed.exists_pow_nat_eq (x^2-4) (by decide : 0 < 2)
  let z := (x+d)/2
  have e : z * (x-z) = 1 := by
    unfold z
    field_simp
    linear_combination -hd
  have nz := left_ne_zero_of_mul_eq_one e
  exact ⟨z,nz,by rw [← eq_inv_of_mul_eq_one_right e];ring⟩

variable [Fact q.Prime]

lemma frobenius_trace {z : K} (nz : z ≠ 0) {d : ℕ} (prim : IsPrimitiveRoot z d) :
    (z + z⁻¹)^q = z + z⁻¹ ↔ d ∣ q-1 ∨ d ∣ q+1 := by
  rw [add_pow_char,inv_pow,trace_fiber (pow_ne_zero _ nz) nz,
    ← prim.pow_eq_one_iff_dvd,← prim.pow_eq_one_iff_dvd]
  have hq := (Fact.out : Nat.Prime q).one_lt
  have e : z^q = z ↔ z^(q-1) = 1 := by
    conv_rhs => rw [← mul_left_inj' nz,← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ q),one_mul]
  rw [e,pow_succ,mul_eq_one_iff_eq_inv₀ nz]

lemma test_field (hq : 3 < q) {p : ℕ} (hp : p = 2 ∨ p = 3) (k : ℕ) :
    (∃ x : ZMod q, (fun t : ZMod q => if p = 2 then t^2 - 2 else t^3 - 3*t)^[k] x =
      (if p = 2 then -2 else -1)) ↔ p^(k+1) ∣ q-1 ∨ p^(k+1) ∣ q+1 := by
  let F := AlgebraicClosure (ZMod q)
  let f := algebraMap (ZMod q) F
  have pp : p.Prime := by rcases hp with rfl|rfl <;> decide
  have pc : (p : F) ≠ 0 := small_cast hq pp.pos (by omega)
  have test (x : ZMod q) (z : F) (nz : z ≠ 0) (e : f x = z + z⁻¹) :
      (fun t : ZMod q => if p = 2 then t^2 - 2 else t^3 - 3*t)^[k] x =
        (if p = 2 then -2 else -1) ↔ IsPrimitiveRoot z (p^(k+1)) := by
    rw [← f.injective.eq_iff,map_iter,e,trace_pow hp nz]
    rw [apply_ite f,map_neg,map_neg,map_ofNat,map_one,
      end_trace hp pc (pow_ne_zero _ nz),exact_order pp]
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨z,nz,hz⟩ := lift_trace hq (f x)
    apply (frobenius_trace nz ((test x z nz hz.symm).mp hx)).mp
    rw [hz,← map_pow,ZMod.pow_card]
  · intro hd
    have : NeZero (p : F) := ⟨pc⟩
    obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot F (p^(k+1))
    have nz := hz.ne_zero (pow_ne_zero _ pp.ne_zero)
    have mem := (Subfield.mem_bot_iff_pow_eq_self F q).mpr ((frobenius_trace nz hz).mpr hd)
    obtain ⟨a,ha⟩ := (mem_bot_iff_intCast q F).mp mem
    exact ⟨a,(test a z nz (by rw [map_intCast,ha])).mpr hz⟩
end


lemma map_test {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {p k : ℕ} {x : R}
    (h : (fun t : R => if p = 2 then t^2 - 2 else t^3 - 3*t)^[k] x =
       (if p = 2 then -2 else -1)) :
    (fun t : S => if p = 2 then t^2 - 2 else t^3 - 3*t)^[k] (f x) =
       (if p = 2 then -2 else -1) := by
  rw [← map_iter,h,apply_ite f,map_neg,map_neg,map_ofNat,map_one]

lemma combine {a b : ℕ} (co : a.Coprime b) (p k : ℕ)
    (ha : ∃ x : ZMod a, (fun t : ZMod a => if p = 2 then t^2 - 2 else t^3 - 3*t)^[k] x =
       (if p = 2 then -2 else -1))
    (hb : ∃ x : ZMod b, (fun t : ZMod b => if p = 2 then t^2 - 2 else t^3 - 3*t)^[k] x =
       (if p = 2 then -2 else -1)) :
    ∃ x : ZMod (a*b), (fun t : ZMod (a*b) => if p = 2 then t^2 - 2 else t^3 - 3*t)^[k] x =
       (if p = 2 then -2 else -1) := by
  obtain ⟨x,hx⟩ := ha
  obtain ⟨y,hy⟩ := hb
  let e := ZMod.chineseRemainder co
  let f := (RingHom.fst (ZMod a) (ZMod b)).comp e.toRingHom
  let g := (RingHom.snd (ZMod a) (ZMod b)).comp e.toRingHom
  let z := e.symm (x,y)
  have fx : f z = x := by simp [f,z]
  have gy : g z = y := by simp [g,z]
  refine ⟨z,e.injective (Prod.ext ?_ ?_)⟩
  · change f _ = f _
    rw [map_iter,fx,hx,apply_ite f,map_neg,map_neg,map_ofNat,map_one]
  · change g _ = g _
    rw [map_iter,gy,hy,apply_ite g,map_neg,map_neg,map_ofNat,map_one]

lemma large_divisor {N p k : ℕ} (hp : p = 2 ∨ p = 3)
    (big : 6 ≤ p^(k+1)) (small : N ≤ 3*p^(k+1)+1)
    (hn : 1 < N) (cop : N.Coprime 6)
    (test : ∃ x : ZMod N, (fun t : ZMod N => if p = 2 then t^2 - 2 else t^3 - 3*t)^[k] x =
       (if p = 2 then -2 else -1)) : N.Prime := by
  by_contra bad
  let q := N.minFac
  have prime : q.Prime := Nat.minFac_prime (by omega)
  have : Fact q.Prime := ⟨prime⟩
  have qn : q ∣ N := Nat.minFac_dvd N
  have gt : 3 < q := by
    have h : ¬q ∣ 6 := fun h6 => prime.ne_one (Nat.eq_one_of_dvd_one
      (by simpa [cop.gcd_eq_one] using Nat.dvd_gcd qn h6))
    have := prime.two_le
    by_contra! le
    interval_cases q <;> exact h (by decide)
  obtain ⟨x,hx⟩ := test
  have r := (test_field gt hp k).mp ⟨_,map_test (ZMod.castHom qn (ZMod q)) hx⟩
  have lower : p^(k+1) ≤ q+1 := by
    rcases r with r|r
    · exact (Nat.le_of_dvd (by omega) r).trans (by omega)
    · exact Nat.le_of_dvd (by omega) r
  have sq : q^2 ≤ N := Nat.minFac_sq_le_self (by omega) bad
  have ge : 5 ≤ q := by omega
  nlinarith [Nat.mul_le_mul ge ge]


lemma midpoint_test {p k M : ℕ} (hp : p = 2 ∨ p = 3)
    (big : 6 ≤ p^(k+1)) (small : M ≤ 3*p^(k+1)) (size : 6 ≤ M)
    (six : 6 ∣ M) (div : p^(k+1) ∣ M) :
    twavg M ↔ ∃ x : ZMod ((M-1)*(M+1)),
      (fun t : ZMod ((M-1)*(M+1)) => if p = 2 then t^2 - 2 else t^3 - 3*t)^[k] x =
        (if p = 2 then -2 else -1) := by
  have lo : (M-1).Coprime 6 := Nat.Coprime.of_dvd_right six
    ((Nat.coprime_self_sub_left (by omega : 1 ≤ M)).mpr (by simp))
  have hi : (M+1).Coprime 6 := Nat.Coprime.of_dvd_right six
    (show (M+1).Coprime M by rw [add_comm,Nat.coprime_add_self_left];simp)
  have co : (M-1).Coprime (M+1) := by
    rw [show M+1 = 2+(M-1) by omega,Nat.coprime_add_self_right]
    exact Nat.Coprime.of_dvd_right (by decide : 2 ∣ 6) lo
  constructor
  · rintro ⟨l,h⟩
    have : Fact (M-1).Prime := ⟨l⟩
    have : Fact (M+1).Prime := ⟨h⟩
    exact combine co p k
      ((test_field (by omega : 3 < M-1) hp k).mpr (Or.inr (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ M)])))
      ((test_field (by omega : 3 < M+1) hp k).mpr (Or.inl (by simpa)))
  · rintro ⟨x,h⟩
    exact ⟨large_divisor hp big (by omega) (by omega) lo
      ⟨_,map_test (ZMod.castHom (dvd_mul_right _ _) (ZMod (M-1))) h⟩,
      large_divisor hp big (by omega) (by omega) hi
      ⟨_,map_test (ZMod.castHom (dvd_mul_left _ _) (ZMod (M+1))) h⟩⟩

lemma lower_char {q : ℕ} [Fact q.Prime] (a : q%12 = 11) (b : q%28 = 23) :
    (3 : ZMod q)^(q/2) = 1 ∧ (7 : ZMod q)^(q/2) = -1 := by
  have odd : Odd q := Nat.odd_iff.mpr (by omega)
  have e : legendreSym q 3 = 1 := by
    rw [jacobiSym.legendreSym.to_jacobiSym,jacobiSym.mod_right 3 odd]
    change jacobiSym 3 (q % 12) = 1
    rw [a]
    norm_num
  have f : legendreSym q 7 = -1 := by
    rw [jacobiSym.legendreSym.to_jacobiSym,jacobiSym.mod_right 7 odd]
    change jacobiSym 7 (q % 28) = -1
    rw [b]
    norm_num
  have x := legendreSym.eq_pow q 3
  have y := legendreSym.eq_pow q 7
  rw [e] at x
  rw [f] at y
  exact ⟨by simpa using x.symm,by simpa using y.symm⟩

lemma fixed_seed {q k : ℕ} [Fact q.Prime]
    (a : q%12 = 11) (b : q%28 = 23) (eq : q + 1 = 3*2^(k+1)) :
    (fun t : ZMod q => t^2 - 2)^[k] 110 = -2 := by
  let K := AlgebraicClosure (ZMod q)
  let f := algebraMap (ZMod q) K
  obtain ⟨c3,c7⟩ := lower_char a b
  have p3 : (3:K)^(q/2) = 1 := by simpa only [map_pow,map_ofNat,map_neg,map_one] using congrArg f c3
  have p7 : (7:K)^(q/2) = -1 := by simpa only [map_pow,map_ofNat,map_neg,map_one] using congrArg f c7
  have two : (2:K) ≠ 0 := by
    simpa using (small_cast (K := K) (by omega : 3 < q) (a := 2) (by decide) (by decide))
  have frob2 : (2 : K)^q = 2 := by simpa only [map_pow,map_ofNat,map_neg,map_one] using congrArg f (ZMod.pow_card (2 : ZMod q))
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (7:K) (by decide : 0 < 2)
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (3:K) (by decide : 0 < 2)
  have fx : x^q = -x := by
    calc
      x^q = x^(2*(q/2)+1) := congrArg (x^·) (by omega)
      _ = -x := by rw [pow_succ,pow_mul,hx,p7,neg_one_mul]
  have fy : y^q = y := by
    calc
      y^q = y^(2*(q/2)+1) := congrArg (y^·) (by omega)
      _ = y := by rw [pow_succ,pow_mul,hy,p3,one_mul]
  let w := (x+y)/2
  have mul : w*((x-y)/2) = 1 := by
    unfold w
    rw [div_mul_div_comm,div_eq_iff (mul_ne_zero two two)]
    linear_combination hx - hy
  have wn := left_ne_zero_of_mul_eq_one mul
  have wi := eq_inv_of_mul_eq_one_right mul
  have wf : w^q = -w⁻¹ := by
    unfold w at *
    rw [div_pow,add_pow_char,fx,fy,frob2,← wi]
    ring
  have val : w^2 + (w^2)⁻¹ = 5 := by
    rw [← inv_pow,← wi]
    unfold w
    rw [div_pow,div_pow,← add_div,div_eq_iff (pow_ne_zero 2 two)]
    linear_combination 2*hx + 2*hy
  have tr : (w^2)^3 + ((w^2)^3)⁻¹ = 110 := by
    have h := trace_pow (p := 3) (Or.inr rfl) (pow_ne_zero 2 wn) 1
    rw [val] at h
    norm_num at h
    exact h.symm
  have wt : ((w^2)^3)^(2^k) = -1 := by
    rw [← pow_mul,← pow_mul,show 2*(3*2^k) = q+1 by rw [eq,pow_succ];ring,
      pow_succ,wf,neg_mul,inv_mul_cancel₀ wn]
  apply f.injective
  have h := trace_pow (p := 2) (Or.inl rfl) (pow_ne_zero 3 (pow_ne_zero 2 wn)) k
  rw [tr,wt] at h
  simpa using (show f ((fun t : ZMod q => if (2:ℕ) = 2 then t^2 - 2 else t^3 - 3*t)^[k] 110) =
    f (-2) by rw [map_iter,map_ofNat,h,map_neg,map_ofNat];norm_num)


lemma power_trace {R : Type} [CommRing R] {x y : R} (e : x*y = 1) (k : ℕ) :
    (fun t : R => t^2-2)^[k] (x+y) = x^(2^k) + y^(2^k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have eq : x^(2^k)*y^(2^k) = 1 := by rw [← mul_pow,e,one_pow]
    rw [Function.iterate_succ_apply',ih,pow_succ 2 k,pow_mul,pow_mul]
    linear_combination 2 * eq

lemma upper_witness {q k : ℕ} [Fact q.Prime] (gt : 3 < q) (div : 2^(k+1) ∣ q-1) :
    ∃ y : ZMod q, y^(2^k) = -1 := by
  let K := AlgebraicClosure (ZMod q)
  have c : (↑(2:ℕ) : K) ≠ 0 := small_cast gt (by decide) (by decide)
  have : NeZero (↑(2:ℕ) : K) := ⟨c⟩
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K (2^(k+1))
  have eq : z^q = z := by
    calc
      z^q = z^(q-1+1) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ q)]
      _ = z := by rw [pow_succ,(hz.pow_eq_one_iff_dvd _).mpr div,one_mul]
  have h := (exact_order Nat.prime_two k z).mpr hz
  have r := (sq_eq_one_iff.mp h.1).resolve_left h.2
  obtain ⟨a,ha⟩ := (mem_bot_iff_intCast q K).mp ((Subfield.mem_bot_iff_pow_eq_self K q).mpr eq)
  refine ⟨a,(algebraMap (ZMod q) K).injective ?_⟩
  rw [map_pow,map_intCast,ha,r,map_neg,map_one]

lemma upper_test (k : ℕ) (big : 6 ≤ 2^(k+1)) :
    (3*2^(k+1)+1).Prime ↔ ∃ y : ZMod (3*2^(k+1)+1), y^(2^k) = -1 := by
  let q := 3*2^(k+1)+1
  constructor
  · intro hq
    have : Fact q.Prime := ⟨hq⟩
    exact upper_witness (q := q) (by unfold q;omega) (by unfold q;simp)
  · rintro ⟨x,hx⟩
    have six : 6 ∣ 3*2^(k+1) := by
      exact ⟨2^k,by rw [pow_succ];ring⟩
    have co : q.Coprime 6 := Nat.Coprime.of_dvd_right six
      (show (3*2^(k+1)+1).Coprime (3*2^(k+1)) by
        rw [add_comm,Nat.coprime_add_self_left];simp)
    let y := -(x^(2^k-1))
    have e : x*y = 1 := by
      unfold y
      rw [mul_neg,← pow_succ',Nat.sub_add_cancel (by exact Nat.succ_le_of_lt (by positivity : 0 < 2^k)),hx,neg_neg]
    have vy : y^(2^k) = -1 := by
      have h := congrArg (fun t => t^(2^k)) e
      simp only [mul_pow,hx,one_pow,neg_one_mul,neg_eq_iff_eq_neg] at h
      exact h
    refine large_divisor (Or.inl rfl) big le_rfl (by omega) co ⟨x+y,?_⟩
    simp only [if_true,power_trace e,hx,vy]
    ring

lemma binary_test (k : ℕ) (big : 6 ≤ 2^(k+1)) (h6 : 6 ∣ k+1) :
    twavg (3*2^(k+1)) ↔
    ((fun t : ZMod (3*2^(k+1)-1) => t^2-2)^[k] 110 = -2) ∧
    ∃ y : ZMod (3*2^(k+1)+1), y^(2^k) = -1 := by
  have four : 4 ∣ 2^(k+1) := pow_dvd_pow 2 (by omega : 2 ≤ k+1)
  have s : 6 ∣ 3*2^(k+1) := by omega
  have a : (3*2^(k+1)-1)%12 = 11 := by omega
  have b : (3*2^(k+1)-1)%28 = 23 := by
    have h : 2^(k+1) ≡ 1 [MOD 7] := by
      obtain ⟨u,hu⟩ := h6
      rw [hu,pow_mul]
      simpa using (show 2^6 ≡ 1 [MOD 7] by decide).pow u
    change 2^(k+1)%7 = 1 at h
    omega
  unfold twavg
  rw [upper_test k big]
  apply and_congr_left'
  constructor
  · intro h
    have : Fact (3*2^(k+1)-1).Prime := ⟨h⟩
    exact fixed_seed a b (by omega)
  · intro h
    have cop := Nat.Coprime.of_dvd_right s ((Nat.coprime_self_sub_left
      (by omega : 1 ≤ 3*2^(k+1))).mpr (by simp))
    exact large_divisor (Or.inl rfl) big (by omega) (by omega) cop ⟨110,by simpa using h⟩

lemma ternary_test (k : ℕ) (big : 6 ≤ 3^(k+1)) :
    twavg (2*3^(k+1)) ↔
    ∃ x : ZMod ((2*3^(k+1)-1)*(2*3^(k+1)+1)),
      (fun t => t^3-3*t)^[k] x = -1 := by
  have six : 6 ∣ 2*3^(k+1) := ⟨3^k,by rw [pow_succ];ring⟩
  simpa using midpoint_test (Or.inr rfl) big (by omega) (by omega) six (dvd_mul_left _ _)


lemma short_witness {q k : ℕ} [Fact q.Prime] (gt : 3 < q) (eq : q = 3*2^(k+1)+1) :
    ∃ r : ℕ, r.Prime ∧ (r-1)^2 < q ∧ (r : ZMod q)^(3*2^k) = -1 := by
  classical
  let h := 3*2^k
  have he : q = h*2+1 := by unfold h;rw [eq,pow_succ];ring
  have hp : 0 < h := by omega
  have nq : (-1 : ZMod q) ≠ 1 := by
    intro e
    have e' : (2 : ZMod q) = 0 := by linear_combination -e
    exact small_cast gt (a := 2) (by decide) (by decide) (by simpa)
  obtain ⟨y,hy⟩ := upper_witness (k := k) gt (by rw [eq];simp)
  have yy : (y.val : ZMod q)^h = -1 := by
    unfold h
    rw [ZMod.natCast_zmod_val,mul_comm,pow_mul,hy]
    norm_num
  have yp : 0 < y.val := by
    by_contra! bad
    rw [show y.val = 0 by omega,Nat.cast_zero,zero_pow hp.ne'] at yy
    exact (neg_ne_zero.mpr one_ne_zero) yy.symm
  let P (x : ℕ) := 0 < x ∧ (x : ZMod q)^h ≠ 1
  have ex : ∃ x, P x := ⟨y.val,yp,by rw [yy];exact nq⟩
  let r := Nat.find ex
  have hr : P r := Nat.find_spec ex
  have lt : r < q := (Nat.find_min' ex (show P y.val from ⟨yp,by rw [yy];exact nq⟩)).trans_lt y.val_lt
  have rp : 1 < r := by
    have pos := hr.1
    by_contra! le
    exact hr.2 (by rw [show r = 1 by omega];simp)
  have small (a : ℕ) (pos : 0 < a) (al : a < r) : (a : ZMod q)^h = 1 :=
    Classical.byContradiction fun no => Nat.find_min ex al ⟨pos,no⟩
  have prime : r.Prime := by
    by_contra no
    obtain ⟨a,ha,low,al⟩ := (Nat.not_prime_iff_exists_dvd_lt rp).mp no
    have ra : r/a < r := Nat.div_lt_self (by omega) low
    have apos : 0 < r/a := Nat.div_pos al.le (by omega)
    have v := congrArg (fun t : ℕ => (t : ZMod q)^h) (Nat.mul_div_cancel' ha)
    simp only [Nat.cast_mul,mul_pow,small a (by omega) al,small _ apos ra,one_mul] at v
    exact hr.2 v.symm
  have nonzero : (r : ZMod q) ≠ 0 :=
    fun e => lt.not_ge (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).mp e))
  have sign : (r : ZMod q)^h = -1 := by
    apply (sq_eq_one_iff.mp ?_).resolve_left hr.2
    apply mul_right_cancel₀ nonzero
    rw [← pow_mul,← pow_succ,← he,ZMod.pow_card,one_mul]
  refine ⟨r,prime,?_,sign⟩
  by_contra! bad
  let a := q/r+1
  let b := r-q%r
  have al : a < r := by
    have hh : q < (r-1)*r := by
      nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ r)]
    have := (Nat.div_lt_iff_lt_mul (by omega : 0 < r)).mpr hh
    unfold a
    omega
  have rem : q%r ≠ 0 := by
    intro z
    rcases (Nat.dvd_prime (Fact.out : Nat.Prime q)).mp (Nat.dvd_of_mod_eq_zero z) with h|h <;> omega
  have bp : 0 < b := Nat.sub_pos_of_lt (Nat.mod_lt _ (by omega))
  have bl : b < r := Nat.sub_lt (by omega) (Nat.pos_of_ne_zero rem)
  have e : r*a = q+b := by
    unfold a b
    rw [mul_add,mul_one]
    have := Nat.div_add_mod q r
    have := Nat.mod_lt q (by omega : 0 < r)
    omega
  have e' := congrArg (fun t : ℕ => (t : ZMod q)^h) e
  simp only [Nat.cast_mul,Nat.cast_add,ZMod.natCast_self,zero_add,mul_pow,
    small _ bp bl,small _ (show 0 < a from Nat.succ_pos _) al,mul_one] at e'
  exact hr.2 e'

lemma witness_exclusion {q k r : ℕ} [Fact q.Prime] (hk : 2 ≤ k)
    (eq : q = 3*2^(k+1)+1) (pr : r.Prime)
    (hw : (r : ZMod q)^(3*2^k) = -1) : ¬ r-1 ∣ k+1 := by
  have gt : 3 < q := by have := Nat.lt_two_pow_self (n := k+1);omega
  have eight : 8 ∣ 2^(k+1) := pow_dvd_pow 2 (by omega : 3 ≤ k+1)
  have e8 : q % 8 = 1 := by omega
  have e4 : q % 4 = 1 := by omega
  have hq : q / 2 = 3*2^k := by rw [pow_succ] at eq;omega
  have hn : legendreSym q r ≠ 1 := by
    intro h
    have t := legendreSym.eq_pow q r
    rw [h,hq,Int.cast_one,Int.cast_natCast,hw] at t
    have e : (2:ZMod q) = 0 := by linear_combination t
    exact small_cast gt (a := 2) (by decide) (by decide) (by simpa)
  intro div
  apply hn
  by_cases r2 : r = 2
  · rw [r2,jacobiSym.legendreSym.to_jacobiSym]
    norm_num only [Nat.cast_ofNat]
    rw [jacobiSym.mod_right 2 (show Odd q from Nat.odd_iff.mpr (by omega))]
    change jacobiSym 2 (q % 8) = 1
    rw [e8]
    norm_num
  have : Fact r.Prime := ⟨pr⟩
  have two : (2 : ZMod r) ≠ 0 := by
    have ge : 2 < r := by have := pr.two_le;omega
    have h : (↑(2:ℕ) : ZMod r) ≠ 0 := fun z =>
      ge.not_ge (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff _ _).mp z))
    simpa
  have qr : (q : ZMod r) = 2*2 := by
    obtain ⟨u,h⟩ := div
    rw [eq,h]
    push_cast
    rw [pow_mul,ZMod.pow_card_sub_one_eq_one two,one_pow]
    ring
  rw [← legendreSym.quadratic_reciprocity_one_mod_four e4 r2]
  exact (legendreSym.eq_one_iff' r (show (q : ZMod r) ≠ 0 by rw [qr];exact mul_ne_zero two two)).mpr
    ⟨2,qr⟩


/-- Transfer to the fixed lower residue. -/
def H1 : Prop := ∀ k : ℕ, (k+2).Prime → (k+2)%6 = 1 →
    ∀ x : ZMod ((2*3^(k+1)-1)*(2*3^(k+1)+1)),
      (fun t => t^3-3*t)^[k] x = -1 →
      (fun t : ZMod (3*2^(k+1)-1) => t^2-2)^[k] 110 = -2

/-- Transfer to a short prime witness for the upper residue. -/
def H2 : Prop := ∀ k : ℕ, (k+2).Prime → (k+2)%6 = 1 →
    ∀ x : ZMod ((2*3^(k+1)-1)*(2*3^(k+1)+1)),
      (fun t => t^3-3*t)^[k] x = -1 →
      ∃ r : ℕ, r.Prime ∧ (r-1)^2 < 3*2^(k+1)+1 ∧ ¬ r-1 ∣ k+1 ∧
        (r : ZMod (3*2^(k+1)+1))^(3*2^k) = -1

lemma range_bounds {k : ℕ} (h6 : (k+2)%6 = 1) :
    6 ≤ 3^(k+1) ∧ 6 ≤ 2^(k+1) ∧ 6 ∣ k+1 := by
  have h : 3 ≤ k+1 := by omega
  exact ⟨le_trans (by decide : 6 ≤ 3^3) (Nat.pow_le_pow_right (by decide) h),
    le_trans (by decide : 6 ≤ 2^3) (Nat.pow_le_pow_right (by decide) h),by omega⟩

theorem main : H1 → H2 → OMA.R_oeis_a294730_R1.H2 := by
  intro lo hi n hp h6 input
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hp.two_le
  rw [add_comm 2] at hp h6 input ⊢
  rw [show k+2-1 = k+1 by omega] at input ⊢
  obtain ⟨a,b,h⟩ := range_bounds h6
  obtain ⟨x,hx⟩ := (ternary_test k a).mp input
  obtain ⟨r,_,_,_,hr⟩ := hi k hp h6 x hx
  refine (binary_test k b h).mpr ⟨lo k hp h6 x hx, (r : ZMod (3*2^(k+1)+1))^3,?_⟩
  rwa [← pow_mul]

theorem equivalence : OMA.R_oeis_a294730_R1.H2 ↔ H1 ∧ H2 := by
  refine ⟨fun h => ?_,fun h => main h.1 h.2⟩
  have both (k : ℕ) (hp : (k+2).Prime) (h6 : (k+2)%6 = 1)
      (x : ZMod ((2*3^(k+1)-1)*(2*3^(k+1)+1))) (hx : (fun t => t^3-3*t)^[k] x = -1) :
      twavg (3*2^(k+1)) := by
    have ht := h (k+2) hp h6
    rw [show k+2-1 = k+1 by omega] at ht
    exact ht ((ternary_test _ (range_bounds h6).1).mpr ⟨x,hx⟩)
  constructor
  · intro k hp h6 x hx
    obtain ⟨_,b,d⟩ := range_bounds h6
    exact ((binary_test k b d).mp (both k hp h6 x hx)).1
  · intro k hp h6 x hx
    have : Fact (3*2^(k+1)+1).Prime := ⟨(both k hp h6 x hx).2⟩
    have big := (range_bounds h6).2.1
    obtain ⟨r,pr,s,hr⟩ := short_witness (q := 3*2^(k+1)+1) (k := k) (by omega) rfl
    exact ⟨r,pr,s,witness_exclusion (k := k) (by omega) rfl pr hr,hr⟩

end OMA.R_oeis_a294730_R1_H2_R2
