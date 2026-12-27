import OMAReductions.R_oeis_a067843_R1_H2_R2

-- Reduction oeis-a067843.R1.H2.R2.H1.R1 of step oeis-a067843.R1.H2.R2.H1
-- Credit: @dchaplinsky

namespace OMA.R_oeis_a067843_R1_H2_R2_H1_R1

/-!
# Odd prime-power gap three, with a restricted set of prime divisors

Write m = 2 q^b - 3 and k = ω(m). The putative equality implies that
gcd(m, φ(m)) divides both q+3 and 2·3^(b-1)+1. Thus −2 is a square
at every shared prime, ruling out 5, 23, 29 and 53. If any of these
divides m, no prime divisor of m can be 1 modulo it.

The 16 possibilities for those four primes all give k ≥ 1930 and
b ≤ 2^(k-1915), using the comparison from the parent reduction.
In particular m ≥ 10^7006. For fixed k the eligible bases lie in at
most 2^(k-1916)-1 residue classes modulo 2^k.

The two remaining cases concern coprime m and φ(m), and a shared
prime factor. The reverse implication uses the parent's uniqueness
theorem, so the two tasks together are equivalent to this step.
-/

open Finset

/-- In the coprime case m is squarefree and q is 1 modulo 3. -/
def H1 : Prop :=
  ∀ q b : ℕ, q.Prime → q%4 = 3 → 7 ≤ q → q%3 = 1 → 2 ≤ b → Odd b →
    let m := 2*q^b-3
    let k := m.primeFactors.card
    1930 ≤ k → b ≤ 2^(k-1915) → 10^7006 ≤ m →
    (q-1)*q^(b-1) ≡ 2 [MOD 2^k] →
    padicValNat 2 (q-3) = padicValNat 2 (b-1) + 3 →
    (∀ p ∈ m.primeFactors, p%3 = 2) → Squarefree m → Nat.Coprime m m.totient →
    (∏ p ∈ m.primeFactors, (p-1)) + 2 ≠ (q-1)*q^(b-1)

/-- Otherwise the index b determines a finite list of possible shared primes.
For any one of them the base is constrained to −3 modulo that prime. -/
def H2 : Prop :=
  ∀ b p : ℕ, 2 ≤ b → Odd b → p.Prime → (p%24 = 11 ∨ p%24 = 17) →
    p ∣ 2*3^(b-1)+1 →
    ∀ q : ℕ, q.Prime → q%4 = 3 → 7 ≤ q → p ∣ q+3 →
    let m := 2*q^b-3
    let k := m.primeFactors.card
    1930 ≤ k → b ≤ 2^(k-1915) → 10^7006 ≤ m →
    (q-1)*q^(b-1) ≡ 2 [MOD 2^k] →
    padicValNat 2 (q-3) = padicValNat 2 (b-1) + 3 →
    (∀ r ∈ m.primeFactors, r%3 = 2) → p ∣ m → p ∣ m.totient →
    m.totient + 2 ≠ (q-1)*q^(b-1)

namespace Common

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/268401
-- Credit: @joce and @para1lel for the observation gcd(m, φ(m)) ∣ q+3.
theorem restrict {q b m : ℕ} (hq : 7 ≤ q) (hb : 2 ≤ b) (odd : Odd b)
    (eq : m + 3 = 2*q^b) (bal : m.totient+2 = (q-1)*q^(b-1)) :
    Nat.gcd m m.totient ∣ q+3 ∧ Nat.gcd m m.totient ∣ 2*3^(b-1)+1 := by
  have shift : q^b = q*q^(b-1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ b)]
  have split : (q-1)*q^(b-1) + q^(b-1) = q^b := by
    rw [← add_one_mul, Nat.sub_add_cancel (by omega : 1 ≤ q), ← shift]
  rw [← bal] at split
  have diff : m = 2*m.totient + (2*q^(b-1)+1) := by omega
  let c := Nat.gcd m m.totient
  have gm : (m : ZMod c) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.gcd_dvd_left _ _)
  have gf : (m.totient : ZMod c) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.gcd_dvd_right _ _)
  have zero : 2*(q : ZMod c)^(b-1)+1 = 0 := by
    have e := congrArg (fun u : ℕ => (u : ZMod c)) diff
    push_cast at e
    simpa only [gm, gf, mul_zero, zero_add] using e.symm
  have sum : (q : ZMod c) + 3 = 0 := by
    rw [shift] at eq
    have e := congrArg (fun u : ℕ => (u : ZMod c)) eq
    push_cast at e
    rw [gm, zero_add] at e
    calc
      _ = q * (2*(q : ZMod c)^(b-1)+1) := by rw [e]; ring
      _ = 0 := by rw [zero, mul_zero]
  have even : Even (b-1) := by
    obtain ⟨i,hi⟩ := odd
    exact ⟨i, by omega⟩
  have neg : (q : ZMod c) = -3 := eq_neg_of_add_eq_zero_left sum
  rw [neg, even.neg_pow] at zero
  constructor
  · apply (ZMod.natCast_eq_zero_iff _ c).mp
    push_cast
    exact sum
  · apply (ZMod.natCast_eq_zero_iff _ c).mp
    push_cast
    exact zero

end Common

namespace Conflict

/-- At every prime shared by m and its totient, −2 is a square. -/
theorem shared {q b m : ℕ} (hq : 7 ≤ q) (hb : 2 ≤ b) (odd : Odd b)
    (eq : m + 3 = 2*q^b) (bal : m.totient+2 = (q-1)*q^(b-1))
    {p : ℕ} (hp : p.Prime) (dp : p ∣ m) (dt : p ∣ m.totient) :
    p % 8 = 1 ∨ p % 8 = 3 := by
  let : Fact p.Prime := ⟨hp⟩
  have div := (Nat.dvd_gcd dp dt).trans (Common.restrict hq hb odd eq bal).2
  have ne : p ≠ 2 := by rintro rfl; omega
  apply (ZMod.exists_sq_eq_neg_two_iff ne).mp
  have e := (ZMod.natCast_eq_zero_iff _ p).mpr div
  push_cast at e
  obtain ⟨i,hi⟩ := odd
  rw [show b-1 = i+i by omega, pow_add] at e
  refine ⟨2*(3 : ZMod p)^i, ?_⟩
  linear_combination -2 * e

theorem no_overlap_class {q b m : ℕ} (hq : 7 ≤ q) (hb : 2 ≤ b) (odd : Odd b)
    (eq : m + 3 = 2*q^b) (bal : m.totient+2 = (q-1)*q^(b-1))
    {p : ℕ} (hp : p.Prime) (cls : p % 8 = 5 ∨ p % 8 = 7) (dp : p ∣ m) :
    ∀ r ∈ m.primeFactors, r%p ≠ 1 := by
  intro r hr he
  have prime := Nat.prime_of_mem_primeFactors hr
  have pred : p ∣ r-1 := by
    have e : 1 ≡ r [MOD p] := by
      rw [Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt, he]
    exact (Nat.modEq_iff_dvd' prime.one_le).mp e
  have tot := Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hr)
  rw [Nat.totient_prime prime] at tot
  have := shared hq hb odd eq bal hp dp (pred.trans tot)
  omega

theorem no_overlap {q b m : ℕ} (hq : 7 ≤ q) (hb : 2 ≤ b) (odd : Odd b)
    (eq : m + 3 = 2*q^b) (bal : m.totient+2 = (q-1)*q^(b-1))
    {p : ℕ} (hp : p ∈ ([5,23,29,53] : List ℕ)) (dp : p ∣ m) :
    ∀ r ∈ m.primeFactors, r%p ≠ 1 := by
  have valid : ∀ t ∈ ([5,23,29,53] : List ℕ),
      t.Prime ∧ (t % 8 = 5 ∨ t % 8 = 7) := by decide
  exact no_overlap_class hq hb odd eq bal (valid p hp).1 (valid p hp).2 dp

end Conflict

namespace Lift

private theorem matching {x y k : ℕ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hs : 2^k ∣ x+y) (lt : padicValNat 2 x < k) : padicValNat 2 y = padicValNat 2 x := by
  apply le_antisymm
  · by_contra! h
    have d := (padicValNat_dvd_iff_le (p := 2) hy).mpr (Nat.succ_le_of_lt h)
    exact pow_succ_padicValNat_not_dvd hx ((Nat.dvd_add_iff_left d).mpr
      ((Nat.pow_dvd_pow 2 lt).trans hs))
  · apply (padicValNat_dvd_iff_le hy).mp
    exact (Nat.dvd_add_iff_right pow_padicValNat_dvd).mpr ((Nat.pow_dvd_pow 2 lt.le).trans hs)

-- Adapted from @para1lel's valuation argument in odd_unique.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/268401
theorem exact_val {q b k : ℕ} (hq : q % 4 = 3) (lo : 7 ≤ q)
    (hb : 2 ≤ b) (odd : Odd b) (hk : 33 ≤ k) (ub : b ≤ 2^(k-25))
    (cong : (q-1)*q^(b-1) ≡ 2 [MOD 2^k]) :
    padicValNat 2 (q-3) = padicValNat 2 (b-1) + 3 := by
  have he : Even (b-1) := by
    rw [Nat.odd_iff] at odd
    exact Nat.even_iff.mpr (by omega)
  have hn : 0 < b-1 := by omega
  have hpow : 1 < q^(b-1) := Nat.one_lt_pow hn.ne' (by omega)
  let x := (q-1)*(q^(b-1)-1)
  have hx : x ≠ 0 := mul_ne_zero (by omega) (by omega)
  have hs : 2^k ∣ x + (q-3) := by
    have ge := Nat.le_mul_of_pos_right (q-1) (by omega : 0 < q^(b-1))
    have eq : x + (q-3) = (q-1)*q^(b-1)-2 := by
      unfold x
      rw [Nat.mul_sub, mul_one]
      omega
    rw [eq]
    exact cong.symm.dvd'
  have minus : padicValNat 2 (q-1) = 1 := by
    have low : 1 ≤ padicValNat 2 (q-1) :=
      (padicValNat_dvd_iff_le (by omega : q-1 ≠ 0)).mp (by norm_num; omega)
    have high : ¬ 2 ≤ padicValNat 2 (q-1) := by
      intro h
      have : 4 ∣ q-1 := (padicValNat_dvd_iff_le (by omega : q-1 ≠ 0)).mpr h
      omega
    omega
  have lte := padicValNat.pow_two_sub_one (x := q) (by omega) (by omega) hn.ne' he
  have val : padicValNat 2 x = padicValNat 2 (q+1) + padicValNat 2 (b-1) + 1 := by
    unfold x
    rw [padicValNat.mul (by omega) (by omega)]
    omega
  have plus : padicValNat 2 (q+1) = 2 := by
    have low : 2 ≤ padicValNat 2 (q+1) :=
      (padicValNat_dvd_iff_le (by omega : q+1 ≠ 0)).mp (by norm_num; omega)
    have dx : 2^3 ∣ x := (padicValNat_dvd_iff_le hx).mpr (by omega)
    have dy : 8 ∣ q-3 := (Nat.dvd_add_iff_right dx).mpr
      ((Nat.pow_dvd_pow 2 (show 3 ≤ k by omega)).trans hs)
    have high : ¬ 3 ≤ padicValNat 2 (q+1) := by
      intro h
      have : 8 ∣ q+1 := (padicValNat_dvd_iff_le (by omega : q+1 ≠ 0)).mpr h
      omega
    omega
  have small : padicValNat 2 (b-1) < k-25 := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    exact (Nat.le_of_dvd hn pow_padicValNat_dvd).trans_lt (by omega)
  exact (matching hx (by omega : q-3 ≠ 0) hs (by omega)).trans (by omega)

end Lift

namespace Lift

theorem base_iff (b k q r : ℕ) (hq : Odd q) (hr : Odd r) :
    ((q-1)*q^(b-1) ≡ (r-1)*r^(b-1) [MOD 2^k]) ↔ q ≡ r [MOD 2^k] := by
  have pq : 1 ≤ q := by obtain ⟨i, hi⟩ := hq; omega
  have pr : 1 ≤ r := by obtain ⟨i, hi⟩ := hr; omega
  have even : 2 ∣ r-1 := by
    obtain ⟨i, hi⟩ := hr
    exact ⟨i, by omega⟩
  constructor
  · induction k with
    | zero => intro _; rw [pow_zero]; exact Nat.modEq_one
    | succ j ih =>
      intro h
      have low : q ≡ r [MOD 2^j] := ih (h.of_dvd (pow_dvd_pow _ (Nat.le_succ j)))
      -- Multiplication by r-1 gains a factor of two in the modulus.
      have step : 2^(j+1) ∣ (r-1)*2^j := by
        rw [pow_succ']
        exact mul_dvd_mul even (dvd_refl _)
      have swap := ((low.symm.pow (b-1)).mul_left' (r-1)).of_dvd step
      have cop : Nat.Coprime (2^(j+1)) (q^(b-1)) :=
        (hq.coprime_two_left.pow_left _).pow_right _
      have sub := (h.trans swap).cancel_right_of_coprime cop.gcd_eq_one
      simpa only [Nat.sub_add_cancel pq, Nat.sub_add_cancel pr] using sub.add_right 1
  · intro h
    exact (h.sub_right pq pr).mul (h.pow (b-1))

end Lift

namespace Sparsity
open Finset

theorem indexed (k : ℕ) (S I : Finset ℕ) (f : ℕ → ℕ)
    (cover : ∀ q ∈ S, q < 2^k ∧ Odd q ∧
      ∃ i ∈ I, (q-1)*q^(f i-1) ≡ 2 [MOD 2^k]) : S.card ≤ I.card := by
  let F (i : ℕ) := (range (2^k)).filter (fun q : ℕ =>
    Odd q ∧ (q-1)*q^(f i-1) ≡ 2 [MOD 2^k])
  have single (i : ℕ) (_hi : i ∈ I) : (F i).card ≤ 1 := by
    apply card_le_one.mpr
    intro q hq r hr
    obtain ⟨lq, oq, eq⟩ := mem_filter.mp hq
    obtain ⟨lr, orr, er⟩ := mem_filter.mp hr
    have same := (Lift.base_iff (f i) k q r oq orr).mp (eq.trans er.symm)
    exact same.eq_of_lt_of_lt (mem_range.mp lq) (mem_range.mp lr)
  have incl : S ⊆ I.biUnion F := by
    intro q hq
    obtain ⟨lt, odd, i, hi, eq⟩ := cover q hq
    exact mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨mem_range.mpr lt, odd, eq⟩⟩
  simpa only [mul_one] using (card_le_card incl).trans (card_biUnion_le_card_mul I F 1 single)

theorem count (k C : ℕ) (hC : 1 ≤ C) :
    ((range (2^k)).filter (fun q : ℕ => Odd q ∧
      ∃ b ∈ Icc 2 C, (q-1)*q^(b-1) ≡ 2 [MOD 2^k])).card ≤ C-1 := by
  refine le_trans (indexed k _ (Icc 2 C) id ?_) ?_
  · intro q hq
    obtain ⟨lt, h⟩ := mem_filter.mp hq
    exact ⟨mem_range.mp lt, h⟩
  · rw [Nat.card_Icc]
    have := Nat.sub_add_cancel hC
    omega

theorem count_odd (k C : ℕ) :
    ((range (2^k)).filter (fun q : ℕ => Odd q ∧
      ∃ b ∈ Icc 2 C, Odd b ∧ (q-1)*q^(b-1) ≡ 2 [MOD 2^k])).card ≤ (C-1)/2 := by
  refine le_trans (indexed k _ (Icc 1 ((C-1)/2)) (fun i => 2*i+1) ?_) ?_
  · intro q hq
    obtain ⟨lt, odd, b, hb, ⟨i, rfl⟩, eq⟩ := mem_filter.mp hq
    obtain ⟨lo, hi⟩ := mem_Icc.mp hb
    exact ⟨mem_range.mp lt, odd, i, mem_Icc.mpr (by omega), eq⟩
  · rw [Nat.card_Icc]
    omega

end Sparsity

namespace Size
open Finset

/-- Distinct increasing entries in the residue class 5 modulo 6
advance by at least six at each step. -/
private theorem spacing {k : ℕ} (f : Fin k ↪o ℕ) (res : ∀ i, f i % 6 = 5)
    (i : ℕ) (hi : i < k) : 6*i+5 ≤ f ⟨i,hi⟩ := by
  induction i with
  | zero =>
    have := res ⟨0,hi⟩
    omega
  | succ i ih =>
    have lt : i < k := by omega
    have prev := ih lt
    have step : f ⟨i,lt⟩ < f ⟨i+1,hi⟩ := f.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))
    have a := res ⟨i,lt⟩
    have b := res ⟨i+1,hi⟩
    omega

set_option maxRecDepth 8192 in
private theorem numerical : (10 : ℕ)^7006 ≤ ((List.range 1930).map fun i => 6*i+5).prod := by
  decide +kernel

theorem lower {m : ℕ} (hm : 0 < m) (odd : Odd m)
    (hs : ∀ p ∈ m.primeFactors, p % 3 = 2)
    (count : 1930 ≤ m.primeFactors.card) : 10^7006 ≤ m := by
  let f := m.primeFactors.orderEmbOfCardLe count
  have mem (i : Fin 1930) : f i ∈ m.primeFactors := orderEmbOfCardLe_mem _ count i
  have res (i : Fin 1930) : f i % 6 = 5 := by
    have h3 := hs _ (mem i)
    have h2 := Nat.odd_iff.mp (odd.of_dvd_nat (Nat.mem_primeFactors.mp (mem i)).2.1)
    omega
  have incl : univ.map f.toEmbedding ⊆ m.primeFactors := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := mem_map.mp hp
    exact mem i
  have dvd := prod_dvd_prod_of_subset _ _ (fun p => p) incl
  rw [prod_map] at dvd
  have low := numerical
  rw [← List.prod_toFinset _ List.nodup_range, List.toFinset_range, Finset.prod_range] at low
  calc
    _ ≤ ∏ i : Fin 1930, (6*i.val+5) := low
    _ ≤ ∏ i : Fin 1930, f i := prod_le_prod' fun i _ => spacing f res i.val i.isLt
    _ ≤ m := Nat.le_of_dvd hm (dvd.trans (Nat.prod_primeFactors_dvd m))

end Size

namespace CoprimePart

-- Squarefreeness and totient product adapted from @para1lel, @follperson, @MarvinRem.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/268401
theorem clean {q b m : ℕ} (hq : q.Prime) (lo : 7 ≤ q) (_hb : 2 ≤ b) (_odd : Odd b)
    (hm : 0 < m) (hs : ∀ p ∈ m.primeFactors, p % 3 = 2)
    (bal : m.totient+2 = (q-1)*q^(b-1)) (cop : Nat.Coprime m m.totient) :
    Squarefree m ∧ q % 3 = 1 ∧ m.totient = ∏ p ∈ m.primeFactors, (p-1) := by
  have sq : Squarefree m := by
    refine Nat.squarefree_iff_prime_squarefree.mpr ?_
    intro p hp hpp
    have dt := Nat.totient_dvd_of_dvd hpp
    rw [← pow_two, Nat.totient_prime_pow_succ hp 1, pow_one] at dt
    have dg := Nat.dvd_gcd ((dvd_mul_right p p).trans hpp)
      ((dvd_mul_right p (p-1)).trans dt)
    rw [cop.gcd_eq_one] at dg
    exact hp.not_dvd_one dg
  have prod : m.totient = ∏ p ∈ m.primeFactors, (p-1) := by
    rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree sq,
      Nat.div_self hm, one_mul]
  refine ⟨sq, ?_, prod⟩
  have mod3 : m.totient ≡ 1 [MOD 3] := by
    rw [prod]
    apply Nat.ModEq.prod_one
    intro p hp
    have := hs p hp
    unfold Nat.ModEq
    omega
  have dv : 3 ∣ (q-1)*q^(b-1) := by
    rw [← bal]
    unfold Nat.ModEq at mod3
    omega
  rcases Nat.prime_three.dvd_mul.mp dv with d | d
  · omega
  · have := hq.eq_one_or_self_of_dvd 3 (Nat.prime_three.dvd_of_dvd_pow d)
    omega

end CoprimePart

namespace Unique

-- The uniqueness theorem is due to @para1lel.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/268401
theorem pack {q k b : ℕ} (hq : q % 4 = 3) (hk : 33 ≤ k) (hb : 2 ≤ b) (ho : Odd b)
    (ub : b ≤ 2^(k-25)) (hc : (q-1)*q^(b-1) ≡ 2 [MOD 2^k]) :
    (∑ j ∈ (Icc 2 (2^(k-25))).filter (fun j : ℕ =>
      j%2 = 1 ∧ (q-1)*q^(j-1) ≡ 2 [MOD 2^k]), j) = b := by
  refine sum_eq_single_of_mem b
    (mem_filter.mpr ⟨mem_Icc.mpr ⟨hb, ub⟩, Nat.odd_iff.mp ho, hc⟩) ?_
  intro a ha ne
  obtain ⟨bounds, oa, da⟩ := mem_filter.mp ha
  obtain ⟨lo, hi⟩ := mem_Icc.mp bounds
  exact (ne (OMA.R_oeis_a067843_R1_H2_R2.odd_unique q k a b hq hk lo hb
    (Nat.odd_iff.mpr oa) ho hi ub da hc)).elim

theorem unpack {q k : ℕ} (hq : q % 4 = 3) (hk : 33 ≤ k) :
    let b := ∑ j ∈ (Icc 2 (2^(k-25))).filter (fun j : ℕ =>
      j%2 = 1 ∧ (q-1)*q^(j-1) ≡ 2 [MOD 2^k]), j
    2 ≤ b → Odd b ∧ b ≤ 2^(k-25) ∧ (q-1)*q^(b-1) ≡ 2 [MOD 2^k] := by
  intro b low
  let F := (Icc 2 (2^(k-25))).filter (fun j : ℕ =>
    j%2 = 1 ∧ (q-1)*q^(j-1) ≡ 2 [MOD 2^k])
  have ne : F.Nonempty := by
    by_contra emp
    change 2 ≤ ∑ j ∈ F, j at low
    rw [not_nonempty_iff_eq_empty.mp emp, sum_empty] at low
    exact absurd low (by decide)
  obtain ⟨a, ha⟩ := ne
  obtain ⟨bounds, oa, da⟩ := mem_filter.mp ha
  obtain ⟨lo, hi⟩ := mem_Icc.mp bounds
  have odd := Nat.odd_iff.mpr oa
  have eq : b = a := pack hq hk lo odd hi da
  rw [eq]
  exact ⟨odd, hi, da⟩

end Unique

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/268401
-- Credit: @para1lel for the Euler estimate and the exponent comparison.
namespace Sieve
open Finset
open OMA.R_oeis_a067843_R1_H2_R2
theorem screen {p : ℕ} (hp : p.Prime) (hn : p ≠ 2) (hs : p%3 = 2) :
    (p%6 == 5 && (if p ≤ 234 then decide p.Prime else Nat.gcd p (Nat.factorial 234) == 1)) = true := by
  have := Nat.odd_iff.mp (hp.odd_of_ne_two hn)
  have he : p%6 = 5 := by omega
  by_cases h : p ≤ 234
  · simp [he,h,hp]
  · have c := hp.coprime_factorial_of_lt (lt_of_not_ge h)
    simp [he,h,c.gcd_eq_one]

theorem ladder (p a m L N D C : ℕ) (hp : 7 ≤ p) (ha : 2 ≤ a)
    (hm : m = 2*p^a-3) (he : (p-1)*p^(a-1) = m.totient+2)
    (allowed : ℕ → Bool)
    (hres : ∀ q ∈ m.primeFactors, q ≠ 2 → allowed q = true)
    (hL : 0 < L) (hN : 1 ≤ N) (hD : 1 < D) (B : ℕ)
    (rem : D%6=5) (res : ∀ q ∈ m.primeFactors, q%3 = 2)
    (hc : let l := ((List.range (D/6)).map (fun i => 6*i+5)).filter allowed
      let W := 2*(l.map (fun q => q-1)).prod*(D-1)^L
      l.length + L = N ∧ l.prod*D^L < W ∧ W ≤ B)
    (hy : N < m.primeFactors.card → B ≤ p^C) :
    N < m.primeFactors.card ∧ a ≤ 2+(C+1)*2^(m.primeFactors.card-N) := by
  let l := ((List.range (D/6)).map (fun i => 6*i+5)).filter allowed
  have inj : Function.Injective (fun i : ℕ => 6*i+5) := by
    intro x y he
    dsimp at he
    omega
  have hl : l.Nodup := (List.nodup_range.map inj).filter _
  let u := l.toFinset
  let Y := 2*p*(∏ q ∈ u, (q-1))*(D-1)^L
  have hpa := Nat.le_self_pow (show a ≠ 0 by omega) p
  have hcard : u.card + L = N := by dsimp only [u]; rw [List.toFinset_card_of_nodup hl]; exact hc.1
  have hcert : (∏ q ∈ u, q)*D^L < 2*(∏ q ∈ u, (q-1))*(D-1)^L := by
    dsimp only [u]
    rw [List.prod_toFinset _ hl, List.prod_toFinset _ hl,
      show l.map (fun q => q) = l from List.map_id l]
    exact hc.2.1
  have hu (q : ℕ) (hq : q ∈ u) : 1 < q ∧ q ≤ D := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (List.mem_filter.mp (List.mem_toFinset.mp hq)).1
    have := List.mem_range.mp hi
    omega
  have hout (q : ℕ) (hq : q ∈ m.primeFactors) (ho : q ∉ u) : D ≤ q := by
    by_contra! h
    have hq2 : q ≠ 2 := by rintro rfl; have := Nat.dvd_of_mem_primeFactors hq; omega
    have hodd := Nat.odd_iff.mp ((Nat.prime_of_mem_primeFactors hq).odd_of_ne_two hq2)
    have hthree := res q hq
    refine ho (List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_map.mpr ?_, hres q hq hq2⟩))
    exact ⟨q/6,List.mem_range.mpr (by omega),by omega⟩
  have hsize : N < m.primeFactors.card := by
    by_contra! h
    rw [← hcard] at h
    have := half_certificate (slack := L) D hD u (show 0 < m by omega) hu hout h hcert
    have hmul := Nat.mul_le_mul_right (p^(a-1)) (Nat.sub_le p 1)
    rw [← pow_succ', Nat.sub_add_cancel (show 1 ≤ a by omega)] at hmul
    omega
  have hY : Y = p * (2*(∏ q ∈ u, (q-1))*(D-1)^L) := by dsimp only [Y]; ring
  have hY1 : 1 < Y := by
    rw [hY]
    have hpos : 0 < 2*(∏ q ∈ u, (q-1))*(D-1)^L := Nat.zero_lt_of_lt hcert
    exact lt_of_lt_of_le (show 1 < p by omega) (Nat.le_mul_of_pos_right p hpos)
  have hY2 : Y ≤ p^(C+1) := by
    rw [hY,pow_succ' p C]
    apply Nat.mul_le_mul_left
    dsimp only [u]
    rw [List.prod_toFinset _ hl]
    exact hc.2.2.trans (hy hsize)
  refine ⟨hsize, exponent_bound p a m N Y (C+1) hp ha hm he hN hY1 hY2 hsize ?_⟩
  intro t ht htN z hz
  exact initial_tangent p z L D t u hp hL hD
    (fun q hq => ⟨(Nat.prime_of_mem_primeFactors (ht hq)).one_lt, hz q hq⟩)
    hu
    (fun q hq => hout q (ht hq)) (htN.trans hcard.symm) hcert


theorem trim {m b : ℕ} (h : 1929 < m.primeFactors.card ∧ b ≤ 2+10001*2^(m.primeFactors.card-1929)) :
      1930 ≤ m.primeFactors.card ∧ b ≤ 2^(m.primeFactors.card-1915) := by
    have pos : 0 < 2^(m.primeFactors.card-1929) := by positivity
    rw [show m.primeFactors.card-1915 = 14+(m.primeFactors.card-1929) by omega,pow_add]
    omega

set_option maxHeartbeats 800000 in
theorem cert0 :
    let l := ((List.range (16061/6)).map (fun i => 6*i+5)).filter (fun p : ℕ => p%6 == 5 && (if p ≤ 234 then decide p.Prime else Nat.gcd p (Nat.factorial 234) == 1) && p != 5 && p != 23 && p != 29 && p != 53)
    let W := 2*(l.map (fun q => q-1)).prod*(16061-1)^992
    l.length + 992 = 1929 ∧ l.prod*16061^992 < W ∧ W ≤ 7^10000 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 750000 in
theorem narrow0 {q b m : ℕ} (hq : 7 ≤ q) (hb : 2 ≤ b) (_odd : Odd b)
    (eq : m + 3 = 2*q^b) (bal : m.totient+2 = (q-1)*q^(b-1))
    (h5 : ¬ 5 ∣ m)
    (h23 : ¬ 23 ∣ m)
    (h29 : ¬ 29 ∣ m)
    (h53 : ¬ 53 ∣ m)
    (hs : ∀ p ∈ m.primeFactors, p % 3 = 2) :
    1930 ≤ m.primeFactors.card ∧ b ≤ 2^(m.primeFactors.card-1915) := by
  have ready (p : ℕ) (hp : p ∈ m.primeFactors) (hn : p ≠ 2) :=
    screen (Nat.prime_of_mem_primeFactors hp) hn (hs _ hp)
  have single {p : ℕ} (h : ¬ p ∣ m) : ∀ r ∈ m.primeFactors, r ≠ p := by
    intro r hr he
    exact h (he ▸ Nat.dvd_of_mem_primeFactors hr)
  have hm : m = 2*q^b-3 := by rw [← eq, Nat.add_sub_cancel]
  apply trim
  exact ladder q b m 992 1929 16061 10000 hq hb hm bal.symm
      (fun p : ℕ => p%6 == 5 && (if p ≤ 234 then decide p.Prime else Nat.gcd p (Nat.factorial 234) == 1) && p != 5 && p != 23 && p != 29 && p != 53)
      (by
        intro p hp hn
        have first := ready p hp hn
        simp only [Bool.and_eq_true, bne_iff_ne] at first ⊢
        exact ⟨⟨⟨⟨first, single h5 p hp⟩, single h23 p hp⟩, single h29 p hp⟩, single h53 p hp⟩)
      (by decide) (by decide) (by decide) (7^10000) (by decide) hs cert0
      (fun _ => pow_le_pow_left₀ (by decide : 0 ≤ (7 : ℕ)) hq 10000)

set_option maxHeartbeats 800000 in
theorem cert1 :
    let l := ((List.range (17669/6)).map (fun i => 6*i+5)).filter (fun p : ℕ => p%6 == 5 && (if p ≤ 234 then decide p.Prime else Nat.gcd p (Nat.factorial 234) == 1) && p != 5 && p != 23 && p != 29 && p%53 != 1)
    let W := 2*(l.map (fun q => q-1)).prod*(17669-1)^929
    l.length + 929 = 1929 ∧ l.prod*17669^929 < W ∧ W ≤ 7^10000 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 750000 in
theorem narrow1 {q b m : ℕ} (hq : 7 ≤ q) (hb : 2 ≤ b) (odd : Odd b)
    (eq : m + 3 = 2*q^b) (bal : m.totient+2 = (q-1)*q^(b-1))
    (h5 : ¬ 5 ∣ m)
    (h23 : ¬ 23 ∣ m)
    (h29 : ¬ 29 ∣ m)
    (h53 : 53 ∣ m)
    (hs : ∀ p ∈ m.primeFactors, p % 3 = 2) :
    1930 ≤ m.primeFactors.card ∧ b ≤ 2^(m.primeFactors.card-1915) := by
  have ready (p : ℕ) (hp : p ∈ m.primeFactors) (hn : p ≠ 2) :=
    screen (Nat.prime_of_mem_primeFactors hp) hn (hs _ hp)
  have single {p : ℕ} (h : ¬ p ∣ m) : ∀ r ∈ m.primeFactors, r ≠ p := by
    intro r hr he
    exact h (he ▸ Nat.dvd_of_mem_primeFactors hr)
  have conflict := @Conflict.no_overlap q b m hq hb odd eq bal
  have hm : m = 2*q^b-3 := by rw [← eq, Nat.add_sub_cancel]
  apply trim
  exact ladder q b m 929 1929 17669 10000 hq hb hm bal.symm
      (fun p : ℕ => p%6 == 5 && (if p ≤ 234 then decide p.Prime else Nat.gcd p (Nat.factorial 234) == 1) && p != 5 && p != 23 && p != 29 && p%53 != 1)
      (by
        intro p hp hn
        have first := ready p hp hn
        simp only [Bool.and_eq_true, bne_iff_ne] at first ⊢
        exact ⟨⟨⟨⟨first, single h5 p hp⟩, single h23 p hp⟩, single h29 p hp⟩, conflict (p := 53) (by decide) h53 p hp⟩)
      (by decide) (by decide) (by decide) (7^10000) (by decide) hs cert1
      (fun _ => pow_le_pow_left₀ (by decide : 0 ≤ (7 : ℕ)) hq 10000)

set_option maxHeartbeats 800000 in
theorem cert2 :
    let l := ((List.range (18443/6)).map (fun i => 6*i+5)).filter (fun p : ℕ => p%6 == 5 && (if p ≤ 234 then decide p.Prime else Nat.gcd p (Nat.factorial 234) == 1) && p != 5 && p != 23 && p%29 != 1 && p != 53)
    let W := 2*(l.map (fun q => q-1)).prod*(18443-1)^914
    l.length + 914 = 1929 ∧ l.prod*18443^914 < W ∧ W ≤ 7^10000 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 750000 in
theorem narrow2 {q b m : ℕ} (hq : 7 ≤ q) (hb : 2 ≤ b) (odd : Odd b)
    (eq : m + 3 = 2*q^b) (bal : m.totient+2 = (q-1)*q^(b-1))
    (h5 : ¬ 5 ∣ m)
    (h23 : ¬ 23 ∣ m)
    (h29 : 29 ∣ m)
    (h53 : ¬ 53 ∣ m)
    (hs : ∀ p ∈ m.primeFactors, p % 3 = 2) :
    1930 ≤ m.primeFactors.card ∧ b ≤ 2^(m.primeFactors.card-1915) := by
  have ready (p : ℕ) (hp : p ∈ m.primeFactors) (hn : p ≠ 2) :=
    screen (Nat.prime_of_mem_primeFactors hp) hn (hs _ hp)
  have single {p : ℕ} (h : ¬ p ∣ m) : ∀ r ∈ m.primeFactors, r ≠ p := by
    intro r hr he
    exact h (he ▸ Nat.dvd_of_mem_primeFactors hr)
  have conflict := @Conflict.no_overlap q b m hq hb odd eq bal
  have hm : m = 2*q^b-3 := by rw [← eq, Nat.add_sub_cancel]
  apply trim
  exact ladder q b m 914 1929 18443 10000 hq hb hm bal.symm
      (fun p : ℕ => p%6 == 5 && (if p ≤ 234 then decide p.Prime else Nat.gcd p (Nat.factorial 234) == 1) && p != 5 && p != 23 && p%29 != 1 && p != 53)
      (by
        intro p hp hn
        have first := ready p hp hn
        simp only [Bool.and_eq_true, bne_iff_ne] at first ⊢
        exact ⟨⟨⟨⟨first, single h5 p hp⟩, single h23 p hp⟩, conflict (p := 29) (by decide) h29 p hp⟩, single h53 p hp⟩)
      (by decide) (by decide) (by decide) (7^10000) (by decide) hs cert2
      (fun _ => pow_le_pow_left₀ (by decide : 0 ≤ (7 : ℕ)) hq 10000)

set_option maxHeartbeats 800000 in
theorem cert3 :
    let l := ((List.range (20789/6)).map (fun i => 6*i+5)).filter (fun p : ℕ => p%6 == 5 && (if p ≤ 234 then decide p.Prime else Nat.gcd p (Nat.factorial 234) == 1) && p != 5 && p != 23 && p%29 != 1 && p%53 != 1)
    let W := 2*(l.map (fun q => q-1)).prod*(20789-1)^820
    l.length + 820 = 1929 ∧ l.prod*20789^820 < W ∧ W ≤ 7^10000 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 750000 in
theorem narrow3 {q b m : ℕ} (hq : 7 ≤ q) (hb : 2 ≤ b) (odd : Odd b)
    (eq : m + 3 = 2*q^b) (bal : m.totient+2 = (q-1)*q^(b-1))
    (h5 : ¬ 5 ∣ m)
    (h23 : ¬ 23 ∣ m)
    (h29 : 29 ∣ m)
    (h53 : 53 ∣ m)
    (hs : ∀ p ∈ m.primeFactors, p % 3 = 2) :
    1930 ≤ m.primeFactors.card ∧ b ≤ 2^(m.primeFactors.card-1915) := by
  have ready (p : ℕ) (hp : p ∈ m.primeFactors) (hn : p ≠ 2) :=
    screen (Nat.prime_of_mem_primeFactors hp) hn (hs _ hp)
  have single {p : ℕ} (h : ¬ p ∣ m) : ∀ r ∈ m.primeFactors, r ≠ p := by
    intro r hr he
    exact h (he ▸ Nat.dvd_of_mem_primeFactors hr)
  have conflict := @Conflict.no_overlap q b m hq hb odd eq bal
  have hm : m = 2*q^b-3 := by rw [← eq, Nat.add_sub_cancel]
  apply trim
  exact ladder q b m 820 1929 20789 10000 hq hb hm bal.symm
      (fun p : ℕ => p%6 == 5 && (if p ≤ 234 then decide p.Prime else Nat.gcd p (Nat.factorial 234) == 1) && p != 5 && p != 23 && p%29 != 1 && p%53 != 1)
      (by
        intro p hp hn
        have first := ready p hp hn
        simp only [Bool.and_eq_true, bne_iff_ne] at first ⊢
        exact ⟨⟨⟨⟨first, single h5 p hp⟩, single h23 p hp⟩, conflict (p := 29) (by decide) h29 p hp⟩, conflict (p := 53) (by decide) h53 p hp⟩)
      (by decide) (by decide) (by decide) (7^10000) (by decide) hs cert3
      (fun _ => pow_le_pow_left₀ (by decide : 0 ≤ (7 : ℕ)) hq 10000)

set_option maxHeartbeats 800000 in
theorem cert4 :
    let l := ((List.range (20477/6)).map (fun i => 6*i+5)).filter (fun p : ℕ => p%6 == 5 && (if p ≤ 234 then decide p.Prime else Nat.gcd p (Nat.factorial 234) == 1) && p != 5 && p%23 != 1 && p != 29 && p != 53)
    let W := 2*(l.map (fun q => q-1)).prod*(20477-1)^822
    l.length + 822 = 1929 ∧ l.prod*20477^822 < W ∧ W ≤ 7^10000 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 750000 in
theorem narrow4 {q b m : ℕ} (hq : 7 ≤ q) (hb : 2 ≤ b) (odd : Odd b)
    (eq : m + 3 = 2*q^b) (bal : m.totient+2 = (q-1)*q^(b-1))
    (h5 : ¬ 5 ∣ m)
    (h23 : 23 ∣ m)
    (h29 : ¬ 29 ∣ m)
    (h53 : ¬ 53 ∣ m)
    (hs : ∀ p ∈ m.primeFactors, p % 3 = 2) :
    1930 ≤ m.primeFactors.card ∧ b ≤ 2^(m.primeFactors.card-1915) := by
  have ready (p : ℕ) (hp : p ∈ m.primeFactors) (hn : p ≠ 2) :=
    screen (Nat.prime_of_mem_primeFactors hp) hn (hs _ hp)
  have single {p : ℕ} (h : ¬ p ∣ m) : ∀ r ∈ m.primeFactors, r ≠ p := by
    intro r hr he
    exact h (he ▸ Nat.dvd_of_mem_primeFactors hr)
  have conflict := @Conflict.no_overlap q b m hq hb odd eq bal
  have hm : m = 2*q^b-3 := by rw [← eq, Nat.add_sub_cancel]
  apply trim
  exact ladder q b m 822 1929 20477 10000 hq hb hm bal.symm
      (fun p : ℕ => p%6 == 5 && (if p ≤ 234 then decide p.Prime else Nat.gcd p (Nat.factorial 234) == 1) && p != 5 && p%23 != 1 && p != 29 && p != 53)
      (by
        intro p hp hn
        have first := ready p hp hn
        simp only [Bool.and_eq_true, bne_iff_ne] at first ⊢
        exact ⟨⟨⟨⟨first, single h5 p hp⟩, conflict (p := 23) (by decide) h23 p hp⟩, single h29 p hp⟩, single h53 p hp⟩)
      (by decide) (by decide) (by decide) (7^10000) (by decide) hs cert4
      (fun _ => pow_le_pow_left₀ (by decide : 0 ≤ (7 : ℕ)) hq 10000)

set_option maxHeartbeats 800000 in
theorem cert5 :
    let l := ((List.range (24071/6)).map (fun i => 6*i+5)).filter (fun p : ℕ => p%6 == 5 && (if p ≤ 234 then decide p.Prime else Nat.gcd p (Nat.factorial 234) == 1) && p != 5 && p%23 != 1 && p != 29 && p%53 != 1)
    let W := 2*(l.map (fun q => q-1)).prod*(24071-1)^665
    l.length + 665 = 1929 ∧ l.prod*24071^665 < W ∧ W ≤ 7^10000 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 750000 in
theorem narrow5 {q b m : ℕ} (hq : 7 ≤ q) (hb : 2 ≤ b) (odd : Odd b)
    (eq : m + 3 = 2*q^b) (bal : m.totient+2 = (q-1)*q^(b-1))
    (h5 : ¬ 5 ∣ m)
    (h23 : 23 ∣ m)
    (h29 : ¬ 29 ∣ m)
    (h53 : 53 ∣ m)
    (hs : ∀ p ∈ m.primeFactors, p % 3 = 2) :
    1930 ≤ m.primeFactors.card ∧ b ≤ 2^(m.primeFactors.card-1915) := by
  have ready (p : ℕ) (hp : p ∈ m.primeFactors) (hn : p ≠ 2) :=
    screen (Nat.prime_of_mem_primeFactors hp) hn (hs _ hp)
  have single {p : ℕ} (h : ¬ p ∣ m) : ∀ r ∈ m.primeFactors, r ≠ p := by
    intro r hr he
    exact h (he ▸ Nat.dvd_of_mem_primeFactors hr)
  have conflict := @Conflict.no_overlap q b m hq hb odd eq bal
  have hm : m = 2*q^b-3 := by rw [← eq, Nat.add_sub_cancel]
  apply trim
  exact ladder q b m 665 1929 24071 10000 hq hb hm bal.symm
      (fun p : ℕ => p%6 == 5 && (if p ≤ 234 then decide p.Prime else Nat.gcd p (Nat.factorial 234) == 1) && p != 5 && p%23 != 1 && p != 29 && p%53 != 1)
      (by
        intro p hp hn
        have first := ready p hp hn
        simp only [Bool.and_eq_true, bne_iff_ne] at first ⊢
        exact ⟨⟨⟨⟨first, single h5 p hp⟩, conflict (p := 23) (by decide) h23 p hp⟩, single h29 p hp⟩, conflict (p := 53) (by decide) h53 p hp⟩)
      (by decide) (by decide) (by decide) (7^10000) (by decide) hs cert5
      (fun _ => pow_le_pow_left₀ (by decide : 0 ≤ (7 : ℕ)) hq 10000)

set_option maxHeartbeats 800000 in
theorem cert6 :
    let l := ((List.range (25601/6)).map (fun i => 6*i+5)).filter (fun p : ℕ => p%6 == 5 && (if p ≤ 234 then decide p.Prime else Nat.gcd p (Nat.factorial 234) == 1) && p != 5 && p%23 != 1 && p%29 != 1 && p != 53)
    let W := 2*(l.map (fun q => q-1)).prod*(25601-1)^632
    l.length + 632 = 1929 ∧ l.prod*25601^632 < W ∧ W ≤ 7^10000 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 750000 in
theorem narrow6 {q b m : ℕ} (hq : 7 ≤ q) (hb : 2 ≤ b) (odd : Odd b)
    (eq : m + 3 = 2*q^b) (bal : m.totient+2 = (q-1)*q^(b-1))
    (h5 : ¬ 5 ∣ m)
    (h23 : 23 ∣ m)
    (h29 : 29 ∣ m)
    (h53 : ¬ 53 ∣ m)
    (hs : ∀ p ∈ m.primeFactors, p % 3 = 2) :
    1930 ≤ m.primeFactors.card ∧ b ≤ 2^(m.primeFactors.card-1915) := by
  have ready (p : ℕ) (hp : p ∈ m.primeFactors) (hn : p ≠ 2) :=
    screen (Nat.prime_of_mem_primeFactors hp) hn (hs _ hp)
  have single {p : ℕ} (h : ¬ p ∣ m) : ∀ r ∈ m.primeFactors, r ≠ p := by
    intro r hr he
    exact h (he ▸ Nat.dvd_of_mem_primeFactors hr)
  have conflict := @Conflict.no_overlap q b m hq hb odd eq bal
  have hm : m = 2*q^b-3 := by rw [← eq, Nat.add_sub_cancel]
  apply trim
  exact ladder q b m 632 1929 25601 10000 hq hb hm bal.symm
      (fun p : ℕ => p%6 == 5 && (if p ≤ 234 then decide p.Prime else Nat.gcd p (Nat.factorial 234) == 1) && p != 5 && p%23 != 1 && p%29 != 1 && p != 53)
      (by
        intro p hp hn
        have first := ready p hp hn
        simp only [Bool.and_eq_true, bne_iff_ne] at first ⊢
        exact ⟨⟨⟨⟨first, single h5 p hp⟩, conflict (p := 23) (by decide) h23 p hp⟩, conflict (p := 29) (by decide) h29 p hp⟩, single h53 p hp⟩)
      (by decide) (by decide) (by decide) (7^10000) (by decide) hs cert6
      (fun _ => pow_le_pow_left₀ (by decide : 0 ≤ (7 : ℕ)) hq 10000)

set_option maxHeartbeats 800000 in
theorem cert7 :
    let l := ((List.range (39341/6)).map (fun i => 6*i+5)).filter (fun p : ℕ => p%6 == 5 && (if p ≤ 234 then decide p.Prime else Nat.gcd p (Nat.factorial 234) == 1) && p != 5 && p%23 != 1 && p%29 != 1 && p%53 != 1)
    let W := 2*(l.map (fun q => q-1)).prod*(39341-1)^49
    l.length + 49 = 1929 ∧ l.prod*39341^49 < W ∧ W ≤ 7^10000 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 750000 in
theorem narrow7 {q b m : ℕ} (hq : 7 ≤ q) (hb : 2 ≤ b) (odd : Odd b)
    (eq : m + 3 = 2*q^b) (bal : m.totient+2 = (q-1)*q^(b-1))
    (h5 : ¬ 5 ∣ m)
    (h23 : 23 ∣ m)
    (h29 : 29 ∣ m)
    (h53 : 53 ∣ m)
    (hs : ∀ p ∈ m.primeFactors, p % 3 = 2) :
    1930 ≤ m.primeFactors.card ∧ b ≤ 2^(m.primeFactors.card-1915) := by
  have ready (p : ℕ) (hp : p ∈ m.primeFactors) (hn : p ≠ 2) :=
    screen (Nat.prime_of_mem_primeFactors hp) hn (hs _ hp)
  have single {p : ℕ} (h : ¬ p ∣ m) : ∀ r ∈ m.primeFactors, r ≠ p := by
    intro r hr he
    exact h (he ▸ Nat.dvd_of_mem_primeFactors hr)
  have conflict := @Conflict.no_overlap q b m hq hb odd eq bal
  have hm : m = 2*q^b-3 := by rw [← eq, Nat.add_sub_cancel]
  apply trim
  exact ladder q b m 49 1929 39341 10000 hq hb hm bal.symm
      (fun p : ℕ => p%6 == 5 && (if p ≤ 234 then decide p.Prime else Nat.gcd p (Nat.factorial 234) == 1) && p != 5 && p%23 != 1 && p%29 != 1 && p%53 != 1)
      (by
        intro p hp hn
        have first := ready p hp hn
        simp only [Bool.and_eq_true, bne_iff_ne] at first ⊢
        exact ⟨⟨⟨⟨first, single h5 p hp⟩, conflict (p := 23) (by decide) h23 p hp⟩, conflict (p := 29) (by decide) h29 p hp⟩, conflict (p := 53) (by decide) h53 p hp⟩)
      (by decide) (by decide) (by decide) (7^10000) (by decide) hs cert7
      (fun _ => pow_le_pow_left₀ (by decide : 0 ≤ (7 : ℕ)) hq 10000)

set_option maxHeartbeats 800000 in
theorem cert8 :
    let l := ((List.range (17747/6)).map (fun i => 6*i+5)).filter (fun p : ℕ => p%6 == 5 && (if p ≤ 234 then decide p.Prime else Nat.gcd p (Nat.factorial 234) == 1) && p%5 != 1 && p != 23 && p != 29 && p != 53)
    let W := 2*(l.map (fun q => q-1)).prod*(17747-1)^1164
    l.length + 1164 = 1929 ∧ l.prod*17747^1164 < W ∧ W ≤ 7^10000 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 750000 in
theorem narrow8 {q b m : ℕ} (hq : 7 ≤ q) (hb : 2 ≤ b) (odd : Odd b)
    (eq : m + 3 = 2*q^b) (bal : m.totient+2 = (q-1)*q^(b-1))
    (h5 : 5 ∣ m)
    (h23 : ¬ 23 ∣ m)
    (h29 : ¬ 29 ∣ m)
    (h53 : ¬ 53 ∣ m)
    (hs : ∀ p ∈ m.primeFactors, p % 3 = 2) :
    1930 ≤ m.primeFactors.card ∧ b ≤ 2^(m.primeFactors.card-1915) := by
  have ready (p : ℕ) (hp : p ∈ m.primeFactors) (hn : p ≠ 2) :=
    screen (Nat.prime_of_mem_primeFactors hp) hn (hs _ hp)
  have single {p : ℕ} (h : ¬ p ∣ m) : ∀ r ∈ m.primeFactors, r ≠ p := by
    intro r hr he
    exact h (he ▸ Nat.dvd_of_mem_primeFactors hr)
  have conflict := @Conflict.no_overlap q b m hq hb odd eq bal
  have hm : m = 2*q^b-3 := by rw [← eq, Nat.add_sub_cancel]
  apply trim
  exact ladder q b m 1164 1929 17747 10000 hq hb hm bal.symm
      (fun p : ℕ => p%6 == 5 && (if p ≤ 234 then decide p.Prime else Nat.gcd p (Nat.factorial 234) == 1) && p%5 != 1 && p != 23 && p != 29 && p != 53)
      (by
        intro p hp hn
        have first := ready p hp hn
        simp only [Bool.and_eq_true, bne_iff_ne] at first ⊢
        exact ⟨⟨⟨⟨first, conflict (p := 5) (by decide) h5 p hp⟩, single h23 p hp⟩, single h29 p hp⟩, single h53 p hp⟩)
      (by decide) (by decide) (by decide) (7^10000) (by decide) hs cert8
      (fun _ => pow_le_pow_left₀ (by decide : 0 ≤ (7 : ℕ)) hq 10000)

set_option maxHeartbeats 800000 in
theorem cert9 :
    let l := ((List.range (19793/6)).map (fun i => 6*i+5)).filter (fun p : ℕ => p%6 == 5 && (if p ≤ 234 then decide p.Prime else Nat.gcd p (Nat.factorial 234) == 1) && p%5 != 1 && p != 23 && p != 29 && p%53 != 1)
    let W := 2*(l.map (fun q => q-1)).prod*(19793-1)^1108
    l.length + 1108 = 1929 ∧ l.prod*19793^1108 < W ∧ W ≤ 7^10000 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 750000 in
theorem narrow9 {q b m : ℕ} (hq : 7 ≤ q) (hb : 2 ≤ b) (odd : Odd b)
    (eq : m + 3 = 2*q^b) (bal : m.totient+2 = (q-1)*q^(b-1))
    (h5 : 5 ∣ m)
    (h23 : ¬ 23 ∣ m)
    (h29 : ¬ 29 ∣ m)
    (h53 : 53 ∣ m)
    (hs : ∀ p ∈ m.primeFactors, p % 3 = 2) :
    1930 ≤ m.primeFactors.card ∧ b ≤ 2^(m.primeFactors.card-1915) := by
  have ready (p : ℕ) (hp : p ∈ m.primeFactors) (hn : p ≠ 2) :=
    screen (Nat.prime_of_mem_primeFactors hp) hn (hs _ hp)
  have single {p : ℕ} (h : ¬ p ∣ m) : ∀ r ∈ m.primeFactors, r ≠ p := by
    intro r hr he
    exact h (he ▸ Nat.dvd_of_mem_primeFactors hr)
  have conflict := @Conflict.no_overlap q b m hq hb odd eq bal
  have hm : m = 2*q^b-3 := by rw [← eq, Nat.add_sub_cancel]
  apply trim
  exact ladder q b m 1108 1929 19793 10000 hq hb hm bal.symm
      (fun p : ℕ => p%6 == 5 && (if p ≤ 234 then decide p.Prime else Nat.gcd p (Nat.factorial 234) == 1) && p%5 != 1 && p != 23 && p != 29 && p%53 != 1)
      (by
        intro p hp hn
        have first := ready p hp hn
        simp only [Bool.and_eq_true, bne_iff_ne] at first ⊢
        exact ⟨⟨⟨⟨first, conflict (p := 5) (by decide) h5 p hp⟩, single h23 p hp⟩, single h29 p hp⟩, conflict (p := 53) (by decide) h53 p hp⟩)
      (by decide) (by decide) (by decide) (7^10000) (by decide) hs cert9
      (fun _ => pow_le_pow_left₀ (by decide : 0 ≤ (7 : ℕ)) hq 10000)

set_option maxHeartbeats 800000 in
theorem cert10 :
    let l := ((List.range (20627/6)).map (fun i => 6*i+5)).filter (fun p : ℕ => p%6 == 5 && (if p ≤ 234 then decide p.Prime else Nat.gcd p (Nat.factorial 234) == 1) && p%5 != 1 && p != 23 && p%29 != 1 && p != 53)
    let W := 2*(l.map (fun q => q-1)).prod*(20627-1)^1097
    l.length + 1097 = 1929 ∧ l.prod*20627^1097 < W ∧ W ≤ 7^10000 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 750000 in
theorem narrow10 {q b m : ℕ} (hq : 7 ≤ q) (hb : 2 ≤ b) (odd : Odd b)
    (eq : m + 3 = 2*q^b) (bal : m.totient+2 = (q-1)*q^(b-1))
    (h5 : 5 ∣ m)
    (h23 : ¬ 23 ∣ m)
    (h29 : 29 ∣ m)
    (h53 : ¬ 53 ∣ m)
    (hs : ∀ p ∈ m.primeFactors, p % 3 = 2) :
    1930 ≤ m.primeFactors.card ∧ b ≤ 2^(m.primeFactors.card-1915) := by
  have ready (p : ℕ) (hp : p ∈ m.primeFactors) (hn : p ≠ 2) :=
    screen (Nat.prime_of_mem_primeFactors hp) hn (hs _ hp)
  have single {p : ℕ} (h : ¬ p ∣ m) : ∀ r ∈ m.primeFactors, r ≠ p := by
    intro r hr he
    exact h (he ▸ Nat.dvd_of_mem_primeFactors hr)
  have conflict := @Conflict.no_overlap q b m hq hb odd eq bal
  have hm : m = 2*q^b-3 := by rw [← eq, Nat.add_sub_cancel]
  apply trim
  exact ladder q b m 1097 1929 20627 10000 hq hb hm bal.symm
      (fun p : ℕ => p%6 == 5 && (if p ≤ 234 then decide p.Prime else Nat.gcd p (Nat.factorial 234) == 1) && p%5 != 1 && p != 23 && p%29 != 1 && p != 53)
      (by
        intro p hp hn
        have first := ready p hp hn
        simp only [Bool.and_eq_true, bne_iff_ne] at first ⊢
        exact ⟨⟨⟨⟨first, conflict (p := 5) (by decide) h5 p hp⟩, single h23 p hp⟩, conflict (p := 29) (by decide) h29 p hp⟩, single h53 p hp⟩)
      (by decide) (by decide) (by decide) (7^10000) (by decide) hs cert10
      (fun _ => pow_le_pow_left₀ (by decide : 0 ≤ (7 : ℕ)) hq 10000)

set_option maxHeartbeats 800000 in
theorem cert11 :
    let l := ((List.range (23609/6)).map (fun i => 6*i+5)).filter (fun p : ℕ => p%6 == 5 && (if p ≤ 234 then decide p.Prime else Nat.gcd p (Nat.factorial 234) == 1) && p%5 != 1 && p != 23 && p%29 != 1 && p%53 != 1)
    let W := 2*(l.map (fun q => q-1)).prod*(23609-1)^999
    l.length + 999 = 1929 ∧ l.prod*23609^999 < W ∧ W ≤ 7^10000 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 750000 in
theorem narrow11 {q b m : ℕ} (hq : 7 ≤ q) (hb : 2 ≤ b) (odd : Odd b)
    (eq : m + 3 = 2*q^b) (bal : m.totient+2 = (q-1)*q^(b-1))
    (h5 : 5 ∣ m)
    (h23 : ¬ 23 ∣ m)
    (h29 : 29 ∣ m)
    (h53 : 53 ∣ m)
    (hs : ∀ p ∈ m.primeFactors, p % 3 = 2) :
    1930 ≤ m.primeFactors.card ∧ b ≤ 2^(m.primeFactors.card-1915) := by
  have ready (p : ℕ) (hp : p ∈ m.primeFactors) (hn : p ≠ 2) :=
    screen (Nat.prime_of_mem_primeFactors hp) hn (hs _ hp)
  have single {p : ℕ} (h : ¬ p ∣ m) : ∀ r ∈ m.primeFactors, r ≠ p := by
    intro r hr he
    exact h (he ▸ Nat.dvd_of_mem_primeFactors hr)
  have conflict := @Conflict.no_overlap q b m hq hb odd eq bal
  have hm : m = 2*q^b-3 := by rw [← eq, Nat.add_sub_cancel]
  apply trim
  exact ladder q b m 999 1929 23609 10000 hq hb hm bal.symm
      (fun p : ℕ => p%6 == 5 && (if p ≤ 234 then decide p.Prime else Nat.gcd p (Nat.factorial 234) == 1) && p%5 != 1 && p != 23 && p%29 != 1 && p%53 != 1)
      (by
        intro p hp hn
        have first := ready p hp hn
        simp only [Bool.and_eq_true, bne_iff_ne] at first ⊢
        exact ⟨⟨⟨⟨first, conflict (p := 5) (by decide) h5 p hp⟩, single h23 p hp⟩, conflict (p := 29) (by decide) h29 p hp⟩, conflict (p := 53) (by decide) h53 p hp⟩)
      (by decide) (by decide) (by decide) (7^10000) (by decide) hs cert11
      (fun _ => pow_le_pow_left₀ (by decide : 0 ≤ (7 : ℕ)) hq 10000)

set_option maxHeartbeats 800000 in
theorem cert12 :
    let l := ((List.range (24179/6)).map (fun i => 6*i+5)).filter (fun p : ℕ => p%6 == 5 && (if p ≤ 234 then decide p.Prime else Nat.gcd p (Nat.factorial 234) == 1) && p%5 != 1 && p%23 != 1 && p != 29 && p != 53)
    let W := 2*(l.map (fun q => q-1)).prod*(24179-1)^962
    l.length + 962 = 1929 ∧ l.prod*24179^962 < W ∧ W ≤ 7^10000 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 750000 in
theorem narrow12 {q b m : ℕ} (hq : 7 ≤ q) (hb : 2 ≤ b) (odd : Odd b)
    (eq : m + 3 = 2*q^b) (bal : m.totient+2 = (q-1)*q^(b-1))
    (h5 : 5 ∣ m)
    (h23 : 23 ∣ m)
    (h29 : ¬ 29 ∣ m)
    (h53 : ¬ 53 ∣ m)
    (hs : ∀ p ∈ m.primeFactors, p % 3 = 2) :
    1930 ≤ m.primeFactors.card ∧ b ≤ 2^(m.primeFactors.card-1915) := by
  have ready (p : ℕ) (hp : p ∈ m.primeFactors) (hn : p ≠ 2) :=
    screen (Nat.prime_of_mem_primeFactors hp) hn (hs _ hp)
  have single {p : ℕ} (h : ¬ p ∣ m) : ∀ r ∈ m.primeFactors, r ≠ p := by
    intro r hr he
    exact h (he ▸ Nat.dvd_of_mem_primeFactors hr)
  have conflict := @Conflict.no_overlap q b m hq hb odd eq bal
  have hm : m = 2*q^b-3 := by rw [← eq, Nat.add_sub_cancel]
  apply trim
  exact ladder q b m 962 1929 24179 10000 hq hb hm bal.symm
      (fun p : ℕ => p%6 == 5 && (if p ≤ 234 then decide p.Prime else Nat.gcd p (Nat.factorial 234) == 1) && p%5 != 1 && p%23 != 1 && p != 29 && p != 53)
      (by
        intro p hp hn
        have first := ready p hp hn
        simp only [Bool.and_eq_true, bne_iff_ne] at first ⊢
        exact ⟨⟨⟨⟨first, conflict (p := 5) (by decide) h5 p hp⟩, conflict (p := 23) (by decide) h23 p hp⟩, single h29 p hp⟩, single h53 p hp⟩)
      (by decide) (by decide) (by decide) (7^10000) (by decide) hs cert12
      (fun _ => pow_le_pow_left₀ (by decide : 0 ≤ (7 : ℕ)) hq 10000)

set_option maxHeartbeats 800000 in
theorem cert13 :
    let l := ((List.range (29387/6)).map (fun i => 6*i+5)).filter (fun p : ℕ => p%6 == 5 && (if p ≤ 234 then decide p.Prime else Nat.gcd p (Nat.factorial 234) == 1) && p%5 != 1 && p%23 != 1 && p != 29 && p%53 != 1)
    let W := 2*(l.map (fun q => q-1)).prod*(29387-1)^803
    l.length + 803 = 1929 ∧ l.prod*29387^803 < W ∧ W ≤ 7^10000 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 750000 in
theorem narrow13 {q b m : ℕ} (hq : 7 ≤ q) (hb : 2 ≤ b) (odd : Odd b)
    (eq : m + 3 = 2*q^b) (bal : m.totient+2 = (q-1)*q^(b-1))
    (h5 : 5 ∣ m)
    (h23 : 23 ∣ m)
    (h29 : ¬ 29 ∣ m)
    (h53 : 53 ∣ m)
    (hs : ∀ p ∈ m.primeFactors, p % 3 = 2) :
    1930 ≤ m.primeFactors.card ∧ b ≤ 2^(m.primeFactors.card-1915) := by
  have ready (p : ℕ) (hp : p ∈ m.primeFactors) (hn : p ≠ 2) :=
    screen (Nat.prime_of_mem_primeFactors hp) hn (hs _ hp)
  have single {p : ℕ} (h : ¬ p ∣ m) : ∀ r ∈ m.primeFactors, r ≠ p := by
    intro r hr he
    exact h (he ▸ Nat.dvd_of_mem_primeFactors hr)
  have conflict := @Conflict.no_overlap q b m hq hb odd eq bal
  have hm : m = 2*q^b-3 := by rw [← eq, Nat.add_sub_cancel]
  apply trim
  exact ladder q b m 803 1929 29387 10000 hq hb hm bal.symm
      (fun p : ℕ => p%6 == 5 && (if p ≤ 234 then decide p.Prime else Nat.gcd p (Nat.factorial 234) == 1) && p%5 != 1 && p%23 != 1 && p != 29 && p%53 != 1)
      (by
        intro p hp hn
        have first := ready p hp hn
        simp only [Bool.and_eq_true, bne_iff_ne] at first ⊢
        exact ⟨⟨⟨⟨first, conflict (p := 5) (by decide) h5 p hp⟩, conflict (p := 23) (by decide) h23 p hp⟩, single h29 p hp⟩, conflict (p := 53) (by decide) h53 p hp⟩)
      (by decide) (by decide) (by decide) (7^10000) (by decide) hs cert13
      (fun _ => pow_le_pow_left₀ (by decide : 0 ≤ (7 : ℕ)) hq 10000)

set_option maxHeartbeats 800000 in
theorem cert14 :
    let l := ((List.range (31319/6)).map (fun i => 6*i+5)).filter (fun p : ℕ => p%6 == 5 && (if p ≤ 234 then decide p.Prime else Nat.gcd p (Nat.factorial 234) == 1) && p%5 != 1 && p%23 != 1 && p%29 != 1 && p != 53)
    let W := 2*(l.map (fun q => q-1)).prod*(31319-1)^760
    l.length + 760 = 1929 ∧ l.prod*31319^760 < W ∧ W ≤ 7^10000 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 750000 in
theorem narrow14 {q b m : ℕ} (hq : 7 ≤ q) (hb : 2 ≤ b) (odd : Odd b)
    (eq : m + 3 = 2*q^b) (bal : m.totient+2 = (q-1)*q^(b-1))
    (h5 : 5 ∣ m)
    (h23 : 23 ∣ m)
    (h29 : 29 ∣ m)
    (h53 : ¬ 53 ∣ m)
    (hs : ∀ p ∈ m.primeFactors, p % 3 = 2) :
    1930 ≤ m.primeFactors.card ∧ b ≤ 2^(m.primeFactors.card-1915) := by
  have ready (p : ℕ) (hp : p ∈ m.primeFactors) (hn : p ≠ 2) :=
    screen (Nat.prime_of_mem_primeFactors hp) hn (hs _ hp)
  have single {p : ℕ} (h : ¬ p ∣ m) : ∀ r ∈ m.primeFactors, r ≠ p := by
    intro r hr he
    exact h (he ▸ Nat.dvd_of_mem_primeFactors hr)
  have conflict := @Conflict.no_overlap q b m hq hb odd eq bal
  have hm : m = 2*q^b-3 := by rw [← eq, Nat.add_sub_cancel]
  apply trim
  exact ladder q b m 760 1929 31319 10000 hq hb hm bal.symm
      (fun p : ℕ => p%6 == 5 && (if p ≤ 234 then decide p.Prime else Nat.gcd p (Nat.factorial 234) == 1) && p%5 != 1 && p%23 != 1 && p%29 != 1 && p != 53)
      (by
        intro p hp hn
        have first := ready p hp hn
        simp only [Bool.and_eq_true, bne_iff_ne] at first ⊢
        exact ⟨⟨⟨⟨first, conflict (p := 5) (by decide) h5 p hp⟩, conflict (p := 23) (by decide) h23 p hp⟩, conflict (p := 29) (by decide) h29 p hp⟩, single h53 p hp⟩)
      (by decide) (by decide) (by decide) (7^10000) (by decide) hs cert14
      (fun _ => pow_le_pow_left₀ (by decide : 0 ≤ (7 : ℕ)) hq 10000)

set_option maxHeartbeats 800000 in
theorem cert15 :
    let l := ((List.range (54083/6)).map (fun i => 6*i+5)).filter (fun p : ℕ => p%6 == 5 && (if p ≤ 234 then decide p.Prime else Nat.gcd p (Nat.factorial 234) == 1) && p%5 != 1 && p%23 != 1 && p%29 != 1 && p%53 != 1)
    let W := 2*(l.map (fun q => q-1)).prod*(54083-1)^53
    l.length + 53 = 1929 ∧ l.prod*54083^53 < W ∧ W ≤ 7^10000 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 750000 in
theorem narrow15 {q b m : ℕ} (hq : 7 ≤ q) (hb : 2 ≤ b) (odd : Odd b)
    (eq : m + 3 = 2*q^b) (bal : m.totient+2 = (q-1)*q^(b-1))
    (h5 : 5 ∣ m)
    (h23 : 23 ∣ m)
    (h29 : 29 ∣ m)
    (h53 : 53 ∣ m)
    (hs : ∀ p ∈ m.primeFactors, p % 3 = 2) :
    1930 ≤ m.primeFactors.card ∧ b ≤ 2^(m.primeFactors.card-1915) := by
  have ready (p : ℕ) (hp : p ∈ m.primeFactors) (hn : p ≠ 2) :=
    screen (Nat.prime_of_mem_primeFactors hp) hn (hs _ hp)
  have conflict := @Conflict.no_overlap q b m hq hb odd eq bal
  have hm : m = 2*q^b-3 := by rw [← eq, Nat.add_sub_cancel]
  apply trim
  exact ladder q b m 53 1929 54083 10000 hq hb hm bal.symm
      (fun p : ℕ => p%6 == 5 && (if p ≤ 234 then decide p.Prime else Nat.gcd p (Nat.factorial 234) == 1) && p%5 != 1 && p%23 != 1 && p%29 != 1 && p%53 != 1)
      (by
        intro p hp hn
        have first := ready p hp hn
        simp only [Bool.and_eq_true, bne_iff_ne] at first ⊢
        exact ⟨⟨⟨⟨first, conflict (p := 5) (by decide) h5 p hp⟩, conflict (p := 23) (by decide) h23 p hp⟩, conflict (p := 29) (by decide) h29 p hp⟩, conflict (p := 53) (by decide) h53 p hp⟩)
      (by decide) (by decide) (by decide) (7^10000) (by decide) hs cert15
      (fun _ => pow_le_pow_left₀ (by decide : 0 ≤ (7 : ℕ)) hq 10000)

set_option maxHeartbeats 6000000 in
theorem narrow {q b m : ℕ} (hq : 7 ≤ q) (hb : 2 ≤ b) (odd : Odd b)
    (eq : m + 3 = 2*q^b) (bal : m.totient+2 = (q-1)*q^(b-1))
    (hs : ∀ p ∈ m.primeFactors, p % 3 = 2) :
    1930 ≤ m.primeFactors.card ∧ b ≤ 2^(m.primeFactors.card-1915) := by
  by_cases h5 : 5 ∣ m
  · by_cases h23 : 23 ∣ m
    · by_cases h29 : 29 ∣ m
      · by_cases h53 : 53 ∣ m
        · exact narrow15 hq hb odd eq bal h5 h23 h29 h53 hs
        · exact narrow14 hq hb odd eq bal h5 h23 h29 h53 hs
      · by_cases h53 : 53 ∣ m
        · exact narrow13 hq hb odd eq bal h5 h23 h29 h53 hs
        · exact narrow12 hq hb odd eq bal h5 h23 h29 h53 hs
    · by_cases h29 : 29 ∣ m
      · by_cases h53 : 53 ∣ m
        · exact narrow11 hq hb odd eq bal h5 h23 h29 h53 hs
        · exact narrow10 hq hb odd eq bal h5 h23 h29 h53 hs
      · by_cases h53 : 53 ∣ m
        · exact narrow9 hq hb odd eq bal h5 h23 h29 h53 hs
        · exact narrow8 hq hb odd eq bal h5 h23 h29 h53 hs
  · by_cases h23 : 23 ∣ m
    · by_cases h29 : 29 ∣ m
      · by_cases h53 : 53 ∣ m
        · exact narrow7 hq hb odd eq bal h5 h23 h29 h53 hs
        · exact narrow6 hq hb odd eq bal h5 h23 h29 h53 hs
      · by_cases h53 : 53 ∣ m
        · exact narrow5 hq hb odd eq bal h5 h23 h29 h53 hs
        · exact narrow4 hq hb odd eq bal h5 h23 h29 h53 hs
    · by_cases h29 : 29 ∣ m
      · by_cases h53 : 53 ∣ m
        · exact narrow3 hq hb odd eq bal h5 h23 h29 h53 hs
        · exact narrow2 hq hb odd eq bal h5 h23 h29 h53 hs
      · by_cases h53 : 53 ∣ m
        · exact narrow1 hq hb odd eq bal h5 h23 h29 h53 hs
        · exact narrow0 hq hb odd eq bal h5 h23 h29 h53 hs

end Sieve

-- The support and dyadic congruence arguments below adapt @para1lel's proof.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/268401
open OMA.R_oeis_a067843_R1_H2_R2 in
theorem odd_power {q b : ℕ} (hq : q.Prime) (hq4 : q%4 = 3) (lo : 7 ≤ q)
    (hb : 2 ≤ b) (odd : Odd b) (h : Nat.totient (2*q^b-3)+2 = Nat.totient (q^b)) :
    let m := 2*q^b-3
    let k := m.primeFactors.card
    1930 ≤ k ∧ 10^7006 ≤ m ∧ b ≤ 2^(k-1915) ∧
      (q-1)*q^(b-1) ≡ 2 [MOD 2^k] ∧
      padicValNat 2 (q-3) = padicValNat 2 (b-1) + 3 := by
  intro m k
  have bal : m.totient+2 = (q-1)*q^(b-1) := by
    rw [h, Nat.totient_prime_pow hq (by omega : 0 < b), mul_comm (q^(b-1))]
  have low := Nat.le_self_pow (by omega : b ≠ 0) q
  have pos : 0 < m := by unfold m; omega
  have eq : m + 3 = 2*q^b := by unfold m; omega
  have om : Odd m := Nat.odd_iff.mpr (by omega)
  have no : ¬ 3 ∣ q := fun e => (show q ≠ 3 by omega)
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp e).symm
  have hs : ∀ p ∈ m.primeFactors, p%3 = 2 := by
    intro p hp
    have pr := Nat.prime_of_mem_primeFactors hp
    have dv := Nat.dvd_of_mem_primeFactors hp
    have h0 : p%3 ≠ 0 := by
      intro z
      have e : 3 ∣ m := (Nat.dvd_of_mod_eq_zero z).trans dv
      have e' : 3 ∣ 2*q^b := eq ▸ Nat.dvd_add e (dvd_refl 3)
      exact no (Nat.prime_three.dvd_of_dvd_pow
        ((Nat.prime_three.dvd_mul.mp e').resolve_left (by decide)))
    have h1 : p%3 ≠ 1 := by
      intro z
      have dp : 3 ∣ p-1 := Nat.dvd_of_mod_eq_zero (by omega)
      have ht := Nat.totient_dvd_of_dvd dv
      rw [Nat.totient_prime pr] at ht
      have d := dp.trans ht
      have nz : q%3 ≠ 0 := fun h => no (Nat.dvd_of_mod_eq_zero h)
      have ne := mod_three_ne_two nz (Or.inr odd)
      rw [mul_comm (q^(b-1)), ← bal] at ne
      omega
    omega
  obtain ⟨many,ub⟩ := Sieve.narrow lo hb odd eq bal hs
  have con : (q-1)*q^(b-1) ≡ 2 [MOD 2^k] := by
    rw [← bal]
    simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr (two_power_divides_totient om)).add_right 2
  have many' : 1930 ≤ k := many
  exact ⟨many, Size.lower pos om hs many, ub, con, Lift.exact_val hq4 lo hb odd
    (by omega : 33 ≤ k) (ub.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show k-1915 ≤ k-25 by omega))) con⟩

/-- For each k, at most this many base residues survive the strengthened
odd exponent bound and the dyadic congruence together. -/
theorem thin (k : ℕ) (hk : 1930 ≤ k) :
    ((range (2^k)).filter (fun q : ℕ => Odd q ∧
      ∃ b ∈ Icc 2 (2^(k-1915)), Odd b ∧ (q-1)*q^(b-1) ≡ 2 [MOD 2^k])).card ≤
        2^(k-1916)-1 := by
  apply (Sparsity.count_odd _ _).trans
  rw [show k-1915 = k-1916+1 by omega, pow_succ]
  omega

theorem necessary (h : OMA.R_oeis_a067843_R1_H2_R2.H1) : H1 ∧ H2 := by
  have use (q b : ℕ) (hq : q.Prime) (hq4 : q%4 = 3) (lo : 7 ≤ q)
      (hb : 2 ≤ b) (ho : Odd b) :
      let m := 2*q^b-3
      let k := m.primeFactors.card
      1930 ≤ k → b ≤ 2^(k-1915) → (q-1)*q^(b-1) ≡ 2 [MOD 2^k] →
      (∀ r ∈ m.primeFactors, r%3 = 2) → m.totient+2 ≠ (q-1)*q^(b-1) := by
    intro m k hk ub hc hs
    have weak : 33 ≤ k := by omega
    have big := ub.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show k-1915 ≤ k-25 by omega))
    have step := h q k hq hq4 lo weak
    dsimp only at step
    rw [Unique.pack hq4 weak hb ho big hc] at step
    have ne := step hb rfl hs
    rw [Nat.totient_prime_pow hq (by omega : 0 < b), mul_comm (q^(b-1))] at ne
    exact ne
  constructor
  · intro q b hq hq4 lo _ hb ho m k hk ub _ hc _ hs sq _
    have ne := use q b hq hq4 lo hb ho hk ub hc hs
    change m.totient + 2 ≠ _ at ne
    rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree sq,
      Nat.div_self (Nat.pos_of_ne_zero sq.ne_zero), one_mul] at ne
    exact ne
  · intro b p hb ho _ _ _ q hq hq4 lo _ m k hk ub _ hc _ hs _ _
    exact use q b hq hq4 lo hb ho hk ub hc hs

theorem main : H1 → H2 → OMA.R_oeis_a067843_R1_H2_R2.H1 := by
  intro clean shared q k hq hq4 lo hk b m hb card hs eq
  obtain ⟨odd,ub,hc⟩ := Unique.unpack hq4 hk hb
  have bal : m.totient+2 = (q-1)*q^(b-1) := by
    rw [eq, Nat.totient_prime_pow hq (by omega : 0 < b), mul_comm (q^(b-1))]
  have low := Nat.le_self_pow (by omega : b ≠ 0) q
  have pos : 0 < m := by unfold m; omega
  have he : m + 3 = 2*q^b := by unfold m; omega
  have om : Odd m := Nat.odd_iff.mpr (by omega)
  obtain ⟨many,high⟩ := Sieve.narrow lo hb odd he bal hs
  have size := Size.lower pos om hs many
  have v := Lift.exact_val hq4 lo hb odd hk ub hc
  have aligned : (q-1)*q^(b-1) ≡ 2 [MOD 2^m.primeFactors.card] := by rw [card]; exact hc
  by_cases cop : Nat.Coprime m m.totient
  · obtain ⟨sq,r,prod⟩ := CoprimePart.clean hq lo hb odd pos hs bal cop
    apply clean q b hq hq4 lo r hb odd many high size aligned v hs sq cop
    rw [← prod]; exact bal
  · let p := (Nat.gcd m m.totient).minFac
    have prime : p.Prime := Nat.minFac_prime cop
    have dp : p ∣ Nat.gcd m m.totient := Nat.minFac_dvd _
    have dm := dp.trans (Nat.gcd_dvd_left _ _)
    have dt := dp.trans (Nat.gcd_dvd_right _ _)
    have h3 := hs p (Nat.mem_primeFactors.mpr ⟨prime,dm,pos.ne'⟩)
    have h8 := Conflict.shared lo hb odd he bal prime dm dt
    have h24 : p%24 = 11 ∨ p%24 = 17 := by omega
    obtain ⟨a,c⟩ := Common.restrict lo hb odd he bal
    exact shared b p hb odd prime h24 (dp.trans c) q hq hq4 lo (dp.trans a)
      many high size aligned v hs dm dt bal

end OMA.R_oeis_a067843_R1_H2_R2_H1_R1
