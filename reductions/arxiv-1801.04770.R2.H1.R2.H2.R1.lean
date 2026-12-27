import OMAReductions.R_arxiv_1801_04770_R2_H1_R2
import Mathlib

/-!
# Local multiplicities in a ramified Chebyshev chain

For an odd index n and an odd prime q away from the seed and index,
the q-order of 1 - T_n(z), when positive, is exactly twice the q-order
of T_q(z) - z. The latter test has no n in its exponent.

We use this to give the exponent-ten part of the parent step an
equivalent local obstruction. For exponents eight and twelve the
second level is sufficient, using an existing quartic theorem as
a separate formalization target.
-/

-- Credit: @Antimony67
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f62666c86b860088eee602054349baf4c5c55af1/reductions/arxiv-1801.04770.R2.H1.R2.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/447152b4aa91eab81d9c0c4500b5966fdbc4d8f8/reductions/arxiv-1801.04770.R2.lean (common_twist and odd_trace_identities by @yuka30240)

namespace OMA.R_arxiv_1801_04770_R2_H1_R2_H2_R1

open Polynomial Polynomial.Chebyshev
open OMA.R_arxiv_1801_04770_R2 OMA.R_arxiv_1801_04770_R2_H1_R2

/-- The one-coefficient, odd squarefree case of Yuan and Li,
Acta Arith. 139 (2009), Theorem 1.4, https://doi.org/10.4064/aa139-3-6.
All solutions here have both coordinates positive. -/
def H1 : Prop :=
  ∀ d X Y u v : ℕ, Squarefree d → Odd d → 2 < X → 2 < Y →
    d*u^2+2 = X^4 → d*v^2+2 = Y^4 → X = Y

/-- One exceptional multiplicity suffices. Only primes larger than p
and prime to g are tested. The converse is proved below as well. -/
def H2 : Prop :=
  ∀ g p : ℕ, 3 ≤ g → p.Prime → Odd p → p ∣ g →
    let z : ℤ := 1 - ((g^10:ℕ):ℤ)
    ∃ q : ℕ, q.Prime ∧ p < q ∧ ¬ q ∣ g ∧
      (q:ℤ) ∣ 1 - (T ℤ ((p^5:ℕ):ℤ)).eval z ∧
      ¬ 5 ∣ ((T ℤ (q:ℤ)).eval z - z).natAbs.factorization q

section Multiplicity

lemma discard_unit {b : ℤ} {q : ℕ} (a : ℤ) (hb : ¬ (q:ℤ) ∣ b) :
    (a*b).natAbs.factorization q = a.natAbs.factorization q := by
  have hu : ¬ q ∣ b.natAbs := fun h =>
    hb (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h))
  have hb0 : b.natAbs ≠ 0 := fun h => hu (by rw [h]; exact dvd_zero _)
  by_cases ha : a.natAbs = 0
  · simp [Int.natAbs_mul,ha]
  rw [Int.natAbs_mul,Nat.factorization_mul ha hb0,Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hu,add_zero]

/-- Once the trace is 1 mod q, multiplying its index by a number
prime to q leaves its distance from 1 unchanged in q-adic order. -/
lemma preserve (z : ℤ) (n m q : ℕ) (hq : q.Prime) (hm : ¬ q ∣ m)
    (hn : (q:ℤ) ∣ 1 - (T ℤ (n:ℤ)).eval z) :
    (1 - (T ℤ ((n*m:ℕ):ℤ)).eval z).natAbs.factorization q =
    (1 - (T ℤ (n:ℤ)).eval z).natAbs.factorization q := by
  rw [trace_mult]
  let a := (T ℤ (n:ℤ)).eval z
  obtain ⟨u,hu⟩ := linear_term a m
  change (1 - (T ℤ (m:ℤ)).eval a).natAbs.factorization q = _
  rw [hu,show 1 - (1 + (m:ℤ)^2 * (a-1) + (a-1)^2 * u) =
    (1-a)*((m:ℤ)^2 - (1-a)*u) by ring]
  apply discard_unit
  intro h
  have hq2 : (q:ℤ) ∣ (m:ℤ)^2 := by
    have hd : (q:ℤ) ∣ (1-a)*u := dvd_mul_of_dvd_left hn u
    simpa only [sub_add_cancel] using dvd_add h hd
  exact hm (hq.dvd_of_dvd_pow (show q ∣ m^2 by exact_mod_cast hq2))

lemma compare_orders (z : ℤ) (n m q : ℕ) (hq : q.Prime) (hn : ¬ q ∣ n) (hm : ¬ q ∣ m)
    (hn' : (q:ℤ) ∣ 1 - (T ℤ (n:ℤ)).eval z)
    (hm' : (q:ℤ) ∣ 1 - (T ℤ (m:ℤ)).eval z) :
    (1 - (T ℤ (n:ℤ)).eval z).natAbs.factorization q =
    (1 - (T ℤ (m:ℤ)).eval z).natAbs.factorization q := by
  rw [← preserve z n m q hq hm hn',← preserve z m n q hq hn hm',Nat.mul_comm n m]

lemma adjacent_product (z : ℤ) (q : ℕ) (hq : 1 ≤ q) :
    (1 - (T ℤ ((q+1:ℕ):ℤ)).eval z) * (1 - (T ℤ ((q-1:ℕ):ℤ)).eval z) =
    ((T ℤ (q:ℤ)).eval z - z)^2 := by
  have h := (trace_pair z q 1).1
  rw [T_one,eval_X] at h
  rw [Nat.cast_add,Nat.cast_sub hq,Nat.cast_one,← h]
  ring


/-- For an odd n, both neighbors cannot contribute unless q divides
the seed. No restriction on the size of n relative to q is needed. -/
theorem local_order (z : ℤ) {n q : ℕ} (hn : Odd n) (hq : q.Prime) (ho : Odd q)
    (hqn : ¬ q ∣ n) (hz : ¬ (q:ℤ) ∣ 1-z)
    (hd : (q:ℤ) ∣ 1 - (T ℤ (n:ℤ)).eval z) :
    (1 - (T ℤ (n:ℤ)).eval z).natAbs.factorization q =
      2 * ((T ℤ (q:ℤ)).eval z - z).natAbs.factorization q := by
  have hq2 := hq.two_le
  have hm : ¬ q ∣ q-1 := fun h => by
    have := Nat.le_of_dvd (show 0 < q-1 by omega) h
    omega
  have hp : ¬ q ∣ q+1 := fun h =>
    hq.not_dvd_one ((Nat.dvd_add_right (dvd_refl q)).mp h)
  have disj (hplus : (q:ℤ) ∣ 1 - (T ℤ ((q+1:ℕ):ℤ)).eval z)
      (hminus : (q:ℤ) ∣ 1 - (T ℤ ((q-1:ℕ):ℤ)).eval z) : False := by
    have h₂ := trace_sub (show q-1 ≤ q+1 by omega) hplus hminus
    rw [show q+1-(q-1)=2 by omega] at h₂
    have h := trace_gcd n 2 hd h₂
    rw [hn.coprime_two_right.gcd_eq_one,Nat.cast_one,T_one,eval_X] at h
    exact hz h
  have pair := congrArg (fun a : ℤ => a.natAbs.factorization q)
    (adjacent_product z q (by omega))
  rw [Int.natAbs_pow,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at pair
  obtain ⟨m,hm',h⟩ := neighbor_one z hq ho
  rcases hm' with rfl|rfl
  · rw [mul_comm (1 - (T ℤ ((q+1:ℕ):ℤ)).eval z),
      discard_unit _ (fun h' => disj h' h)] at pair
    exact (compare_orders z n (q-1) q hq hqn hm hd h).trans pair
  · rw [discard_unit _ (disj h)] at pair
    exact (compare_orders z n (q+1) q hq hqn hp hd h).trans pair

/-- A common test for every odd multiplier of the seed. -/
lemma local_value (V : ℕ → ℕ → ℕ)
    (hv : ∀ x n : ℕ, 3 ≤ x → (V x n : ℤ) = (T ℤ (n:ℤ)).eval ((x:ℤ)-1) + 1)
    {x n q : ℕ} (hx : 3 ≤ x) (hn : Odd n) (hq : q.Prime) (ho : Odd q)
    (hqn : ¬ q ∣ n) (hz : ¬ q ∣ x) (hd : q ∣ V x n) :
    let z : ℤ := 1-x
    (V x n).factorization q = 2 * ((T ℤ (q:ℤ)).eval z - z).natAbs.factorization q := by
  let z : ℤ := 1-x
  have he : (V x n : ℤ) = 1 - (T ℤ (n:ℤ)).eval z := odd_value V hv hx hn
  have hqz : ¬ (q:ℤ) ∣ 1-z := by
    simp only [z,sub_sub_cancel]
    exact fun h => hz (by exact_mod_cast h)
  have hd' : (q:ℤ) ∣ 1 - (T ℤ (n:ℤ)).eval z := by rw [← he]; exact_mod_cast hd
  have hh := local_order z hn hq ho hqn hqz hd'
  rw [← he,Int.natAbs_natCast] at hh
  exact hh

end Multiplicity

section Quartics

/-- The companion quotient is integral: a polynomial difference has a factor r-1. -/
lemma companion (A : ℤ) (ha : 3 ≤ A) {n : ℕ} (hn : Odd n) :
    ∃ y : ℤ, (T ℤ (n:ℤ)).eval (A-1) + 1 - (A-2)*y^2 = 2 := by
  obtain ⟨i,hi⟩ := hn
  have hi' : (n:ℤ) = 2*(i:ℤ)+1 := by exact_mod_cast hi
  have h := (odd_trace_identities (A-1) i).2
  have h₁ := Polynomial.sub_dvd_eval_sub (A-1) 1 (T ℤ ((i:ℤ)+1))
  have h₂ := Polynomial.sub_dvd_eval_sub (A-1) 1 (T ℤ (i:ℤ))
  rw [T_eval_one] at h₁ h₂
  obtain ⟨y,hy⟩ := dvd_sub h₁ h₂
  rw [sub_sub_sub_cancel_right] at hy
  rw [hy,mul_pow] at h
  have he := mul_left_cancel₀ (show A-1-1 ≠ 0 by omega)
    (show (A-1-1)*((T ℤ (2*(i:ℤ)+1)).eval (A-1)-1) = (A-1-1)*((A-1-1)*y^2) by
      rw [h]; ring)
  refine ⟨y,?_⟩
  rw [hi']
  linarith only [he]


/-- A consequence for all positive multiples of four. Either base
being odd suffices, and no coprimality of the bases is required. -/
theorem odd_multiple_four (h : H1) {a b e : ℕ} (ha : 2 < a) (hb : 2 < b)
    (ho : Odd a ∨ Odd b) (he : 0 < e) (h4 : 4 ∣ e)
    (hs : IsSquare (((a:ℤ)^e-2)*((b:ℤ)^e-2))) : a = b := by
  obtain ⟨z,hz⟩ := hs
  have ha' := ha.trans_le (Nat.le_self_pow he.ne' a)
  have hb' := hb.trans_le (Nat.le_self_pow he.ne' b)
  have hs' : (a^e-2)*(b^e-2) = z.natAbs^2 := by
    zify [ha'.le,hb'.le]
    rw [sq_abs,sq,hz]
  obtain ⟨d,u,v,hd,hu,hv⟩ := common_twist (by omega) hs'
  have hod : Odd d := by
    rcases ho with ho|ho
    · have hodd : Odd (a^e) := ho.pow
      have h₀ : Odd (a^e-2) := by rw [Nat.odd_iff] at hodd ⊢; omega
      exact Odd.of_dvd_nat h₀ ⟨u^2,hu.symm⟩
    · have hodd : Odd (b^e) := ho.pow
      have h₀ : Odd (b^e-2) := by rw [Nat.odd_iff] at hodd ⊢; omega
      exact Odd.of_dvd_nat h₀ ⟨v^2,hv.symm⟩
  obtain ⟨k,rfl⟩ := h4
  have hk : k ≠ 0 := by omega
  apply Nat.pow_left_injective hk
  apply h d (a^k) (b^k) u v hd hod (ha.trans_le (Nat.le_self_pow hk a))
    (hb.trans_le (Nat.le_self_pow hk b))
  · rw [← pow_mul,Nat.mul_comm k 4]; omega
  · rw [← pow_mul,Nat.mul_comm k 4]; omega

/-- The second level alone yields the quartic contradiction. -/
lemma quartic_bridge (h : H1) {g p e t : ℕ} (hg : 3 ≤ g) (hog : Odd g)
    (hp : p.Prime) (ho : Odd p) (he : 0 < e) (hd : 4 ∣ e)
    (ht : (T ℤ ((p^2:ℕ):ℤ)).eval ((g:ℤ)^e-1) + 1 =
      (p:ℤ)^4*((g*t:ℕ):ℤ)^e) : False := by
  have hA : 3 ≤ (g:ℤ)^e := by
    exact_mod_cast (hg.trans (Nat.le_self_pow he.ne' g))
  have ht0 : t ≠ 0 := by
    intro h0
    rw [h0,mul_zero,Nat.cast_zero,zero_pow he.ne',mul_zero] at ht
    have := (increasing ((g:ℤ)^e-1) (by omega) (p^2)).1
    omega
  obtain ⟨y,hy⟩ := companion _ hA (show Odd (p^2) from ho.pow)
  rw [ht,Nat.cast_mul,mul_pow] at hy
  obtain ⟨k,rfl⟩ := hd
  have hk : 1 ≤ t^k := pow_pos (show 0 < t by omega) k
  have hga : 2 < g^k := hg.trans (Nat.le_self_pow (by omega : k ≠ 0) _)
  have hpb : 1 < p*t^k := hp.one_lt.trans_le (Nat.le_mul_of_pos_right _ hk)
  have hlt := lt_mul_of_one_lt_right (show 0 < g^k by omega) hpb
  apply hlt.ne
  apply odd_multiple_four h hga (hga.trans hlt) (Or.inl hog.pow)
    (by decide : 0 < 4) (dvd_refl _)
  have hh : ((↑(g^k*(p*t^k)) : ℤ)^4 - 2) = ((g:ℤ)^(4*k)-2)*y^2 := by
    push_cast
    rw [mul_pow,mul_pow,← pow_mul,← pow_mul,Nat.mul_comm k 4]
    linarith only [hy]
  refine ⟨((g:ℤ)^(4*k)-2)*y,?_⟩
  rw [hh,Nat.cast_pow,← pow_mul,Nat.mul_comm k 4]
  ring

end Quartics

section PowerTest

lemma reconstruct {u e : ℕ} (hu : 0 < u)
    (h : ∀ q : ℕ, q.Prime → q ∣ u → e ∣ u.factorization q) :
    ∃ t : ℕ, u = t^e := by
  refine ⟨∏ q ∈ u.primeFactors, q^(u.factorization q / e),?_⟩
  rw [← Finset.prod_pow]
  refine (Nat.prod_primeFactors_pow_factorization hu.ne').trans ?_
  apply Finset.prod_congr rfl
  intro q hq
  rw [← pow_mul,Nat.div_mul_cancel (h q (Nat.prime_of_mem_primeFactors hq)
    (Nat.dvd_of_mem_primeFactors hq))]

lemma drop_factor {q a b : ℕ} (ha : ¬ q ∣ a) :
    (a*b).factorization q = b.factorization q := by
  have ha₀ : a ≠ 0 := by rintro rfl; exact ha (dvd_zero _)
  by_cases hb : b = 0
  · simp [hb]
  rw [Nat.factorization_mul ha₀ hb,Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd ha,zero_add]

variable (V : ℕ → ℕ → ℕ)
variable (hv : ∀ x n : ℕ, 3 ≤ x → (V x n : ℤ) = (T ℤ (n:ℤ)).eval ((x:ℤ)-1) + 1)
include hv

/-- Strip exactly two copies of p at every level. No power assumption. -/
lemma strip_p {x p : ℕ} (hx : 3 ≤ x) (hp : p.Prime) (ho : Odd p)
    (hd : p^3 ∣ x) (j : ℕ) :
    ∃ u : ℕ, V x (p^j) = x*(p^(2*j)*u) ∧
      ∀ q : ℕ, q.Prime → q ≤ p → ¬ q ∣ u := by
  induction j with
  | zero =>
    refine ⟨1,by simp [first_value V hv hx],fun _ hq _ => hq.not_dvd_one⟩
  | succ j ih =>
    obtain ⟨u,hu,hclean⟩ := ih
    have hy := hx.trans (le_value V hv hx (pow_pos hp.pos j))
    have hdy : p^3 ∣ V x (p^j) := by rw [hu]; exact dvd_mul_of_dvd_left hd _
    obtain ⟨v,hv',hclean'⟩ := ramified_multiplier V hv hy hp ho hdy
    refine ⟨u*v,?_,?_⟩
    · rw [pow_succ,compose_value V hv hx (pow_pos hp.pos _),hv',hu,
        show 2*(j+1)=2*j+2 by omega,pow_add]
      ring
    intro q hq hle hquv
    exact (hq.dvd_mul.mp hquv).elim (hclean q hq hle) (hclean' q hq hle)


/-- Exact criterion at any level j and any even exponent 2*b.
At the last level j=b, the extra p^(2*j) is itself a full power. -/
theorem power_iff {x p : ℕ} (hx : 3 ≤ x) (hp : p.Prime) (ho : Odd p)
    (hd : p^3 ∣ x) (j b : ℕ) :
    (∃ t : ℕ, V x (p^j) = x*(p^(2*j)*t^(2*b))) ↔
    ∀ q : ℕ, q.Prime → p < q → ¬q ∣ x → q ∣ V x (p^j) →
      b ∣ ((T ℤ (q:ℤ)).eval (1-(x:ℤ)) - (1-x)).natAbs.factorization q := by
  have haux (q : ℕ) (hq : q.Prime) (hlt : p < q) (hqx : ¬ q ∣ x)
      (hqd : q ∣ V x (p^j)) :
      (V x (p^j)).factorization q =
        2 * ((T ℤ (q:ℤ)).eval (1-(x:ℤ)) - (1-x)).natAbs.factorization q := by
    have hqn : ¬ q ∣ p^j := fun h =>
      hlt.not_ge (Nat.le_of_dvd hp.pos (hq.dvd_of_dvd_pow h))
    have hqo : Odd q := hq.odd_of_ne_two (by have := hp.two_le; omega)
    exact local_value V hv hx ho.pow hq hqo hqn hqx hqd
  constructor
  · rintro ⟨t,ht⟩ q hq hlt hqx hqd
    have hpq : ¬ q ∣ p^(2*j) := fun h =>
      hlt.not_ge (Nat.le_of_dvd hp.pos (hq.dvd_of_dvd_pow h))
    have hh := haux q hq hlt hqx hqd
    rw [ht,drop_factor hqx,drop_factor hpq,Nat.factorization_pow,
      Finsupp.smul_apply,smul_eq_mul,mul_assoc] at hh
    exact ⟨t.factorization q,Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hh.symm⟩
  intro h
  obtain ⟨u,hu,hclean⟩ := strip_p V hv hx hp ho hd j
  have hu0 : 0 < u := by
    have hle := le_value V hv hx (pow_pos hp.pos j)
    by_contra! hh
    rw [hu,show u=0 by omega,mul_zero,mul_zero] at hle
    omega
  have hpow : ∀ q : ℕ, q.Prime → q ∣ u → 2*b ∣ u.factorization q := by
    intro q hq hqu
    have hlt : p < q := lt_of_not_ge fun hle => hclean q hq hle hqu
    have hpq : ¬ q ∣ p^(2*j) := fun h =>
      hlt.not_ge (Nat.le_of_dvd hp.pos (hq.dvd_of_dvd_pow h))
    have hqu' : q ∣ p^(2*j)*u := dvd_mul_of_dvd_right hqu _
    have hqd : q ∣ V x (p^j) := by rw [hu]; exact dvd_mul_of_dvd_right hqu' _
    have hqx : ¬ q ∣ x := by
      intro hq'
      obtain ⟨w,hw,hm⟩ := quotient_value V hv hx (show Odd (p^j) from ho.pow)
      have he := Nat.eq_of_mul_eq_mul_left (by omega : 0 < x) (hw.symm.trans hu)
      rw [he] at hm
      have hd' := divides_index hq hqu' hq' hm
      exact hlt.not_ge (Nat.le_of_dvd hp.pos (hq.dvd_of_dvd_pow hd'))
    have hh := haux q hq hlt hqx hqd
    rw [hu,drop_factor hqx,drop_factor hpq] at hh
    rw [hh]
    exact mul_dvd_mul (dvd_refl 2) (h q hq hlt hqx hqd)
  obtain ⟨t,ht⟩ := reconstruct hu0 hpow
  exact ⟨t,by rw [hu,ht]⟩

end PowerTest


section Assembly

/-- If the local test never fires then we recover every intermediate
power, along with a prime new to that level as required by the parent. -/
theorem necessary (h : OMA.R_arxiv_1801_04770_R2_H1_R2.H2) : H2 := by
  intro g p hg hp ho hd
  let x := g^10
  let z := 1-(x:ℤ)
  obtain ⟨V,hv⟩ := realize
  have hg' : 2 ≤ g := by omega
  have hx : 3 ≤ x := large_seed hg' (by decide : 3 ≤ 10)
  have hp3 : p^3 ∣ x :=
    dvd_trans (pow_dvd_pow p (by decide : 3 ≤ 10)) (pow_dvd_pow_of_dvd hd 10)
  by_contra hnone
  have hall : ∀ q : ℕ, q.Prime → p < q → ¬q ∣ x → q ∣ V x (p^5) →
      5 ∣ ((T ℤ (q:ℤ)).eval z - z).natAbs.factorization q := by
    intro q hq hlt hqx hqd
    by_contra he
    have hqg : ¬ q ∣ g := fun hqg => hqx (dvd_pow hqg (by decide : 10 ≠ 0))
    refine hnone ⟨q,hq,hlt,hqg,?_,he⟩
    change (q:ℤ) ∣ 1 - (T ℤ ((p^5:ℕ):ℤ)).eval (1-(x:ℤ))
    rw [← odd_value V hv hx (show Odd (p^5) from ho.pow)]
    exact_mod_cast hqd
  obtain ⟨t,ht⟩ := (power_iff V hv hx hp ho hp3 5 5).mpr hall
  have hbig : 1 < p^5 := hp.one_lt.trans_le (Nat.le_self_pow (by decide : 5 ≠ 0) p)
  have htop : V (g^10) (p^5) = g^10*(p*t)^10 := by
    rw [mul_pow]
    exact ht
  obtain ⟨r,hr,_,hrp,hcases⟩ :=
    prime_descent V hv hg' (by decide : 3 ≤ 10) ho.pow hbig htop
  have heq : r = p := (Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow hrp)
  subst r
  obtain ⟨_,hdata⟩ := hcases.resolve_left (fun h' => h'.1 hd)
  apply h g 10 p hg (by omega) hp ho hd (Or.inr rfl)
  intro j hj hj'
  obtain ⟨_,w,hw,hrough⟩ := hdata j hj'
  obtain ⟨q,hq,hqw,hprev,hord⟩ := level_factor V hv hg' (by decide : 3 ≤ 10) hp ho hd hj hw
  refine ⟨w,?_,hrough,q,hq,hqw,?_,hord⟩
  · have hh := hv _ (p^j) hx
    change (V (g^10) (p^j) : ℤ) = _ at hh
    rw [hw] at hh
    simpa only [x,Nat.cast_mul,Nat.cast_pow] using hh.symm
  · intro h'
    apply hprev
    have hh := hv _ (p^(j-1)) hx
    change (V (g^10) (p^(j-1)) : ℤ) =
      (T ℤ ((p^(j-1):ℕ):ℤ)).eval (((g^10:ℕ):ℤ)-1)+1 at hh
    rw [Nat.cast_pow g] at hh
    rw [← hh] at h'
    exact_mod_cast h'

/-- A witness in H2 rules out the last level without assumptions
about any of the earlier levels. -/
theorem local_obstruction (h : H2) {g p t : ℕ} (hg : 3 ≤ g)
    (hp : p.Prime) (ho : Odd p) (hd : p ∣ g)
    (ht : (T ℤ ((p^5:ℕ):ℤ)).eval ((g:ℤ)^10-1) + 1 =
      (p:ℤ)^10*((g*t:ℕ):ℤ)^10) : False := by
  obtain ⟨V,hv⟩ := realize
  have hx : 3 ≤ g^10 := large_seed (by omega : 2 ≤ g) (by decide)
  have hp3 : p^3 ∣ g^10 :=
    dvd_trans (pow_dvd_pow p (by decide : 3 ≤ 10)) (pow_dvd_pow_of_dvd hd 10)
  have ht' : V (g^10) (p^5) = p^10*(g*t)^10 := by
    have hh := hv _ (p^5) hx
    rw [Nat.cast_pow g,ht] at hh
    exact_mod_cast hh
  have hm : V (g^10) (p^5) = g^10*(p^(2*5)*t^(2*5)) := by
    rw [ht',mul_pow]
    ring
  obtain ⟨q,hq,hlt,hqg,hqd,hfail⟩ := h g p hg hp ho hd
  have hqx : ¬ q ∣ g^10 := fun h' => hqg (hq.dvd_of_dvd_pow h')
  have hqv : q ∣ V (g^10) (p^5) := by
    rw [← odd_value V hv hx (show Odd (p^5) from ho.pow)] at hqd
    exact_mod_cast hqd
  exact hfail ((power_iff V hv hx hp ho hp3 5 5).mp ⟨t,hm⟩ q hq hlt hqx hqv)

theorem main : H1 → H2 → OMA.R_arxiv_1801_04770_R2_H1_R2.H2 := by
  intro h₁ h₂ g e p hg he hp ho hd hge hchain
  by_cases h : e = 10
  · subst e
    obtain ⟨t,ht,_⟩ := hchain 5 (by decide) (by decide)
    exact local_obstruction h₂ hg hp ho hd ht
  have hog := hge.resolve_right h
  obtain ⟨t,ht,_⟩ := hchain 2 (by decide) (by omega)
  have hd4 : 4 ∣ e := by omega
  exact quartic_bridge h₁ hg hog hp ho (by omega : 0 < e) hd4 ht

theorem characterization (h₁ : H1) : OMA.R_arxiv_1801_04770_R2_H1_R2.H2 ↔ H2 :=
  ⟨necessary,main h₁⟩

end Assembly
end OMA.R_arxiv_1801_04770_R2_H1_R2_H2_R1

