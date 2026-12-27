import OMAReductions.R_arxiv_1801_04770_R2
import Mathlib

/-!
# Odd trace collisions reduce to primes and prescribed prime powers

Source: https://arxiv.org/abs/1801.04770, Conjecture 32
Credit: @Antimony67

After passing to the gcd of the two odd indices, write g for the gcd
of the bases and e for their common exponent. Consider an index n>1
in the resulting sequence seeded at g^e-1. Let p be its largest prime
divisor. If p does not divide g, the index p by itself is enough.
If p divides g, the indices p, p², ..., p^(e/2) form a forced chain.
We use multiplicative factors in the shifted trace, avoiding choices
of square roots in the descent.

The gcd normalization also occurs in the separate approach of PR 331683.
Here it follows from the quadratic identity for T at a difference and
integer divisibility of squares.
-/

namespace OMA.R_arxiv_1801_04770_R2_H1_R2
open Polynomial Polynomial.Chebyshev
open OMA.R_arxiv_1801_04770_R2

section Trace

lemma trace_pair (x m n : ℤ) :
    let a := (T ℤ m).eval x
    let b := (T ℤ n).eval x
    let c := (T ℤ (m+n)).eval x
    let d := (T ℤ (m-n)).eval x
    (c-1)*(d-1) = (a-b)^2 ∧ (d-a*b)^2 = (a^2-1)*(b^2-1) := by
  have h₁ := trace_product x m n
  have h₂ := trace_product x (m+n) (m-n)
  rw [show m+n+(m-n) = m+m by ring, show m+n-(m-n) = n+n by ring] at h₂
  have h₃ := trace_product x m m
  have h₄ := trace_product x n n
  rw [sub_self,T_zero,eval_one] at h₃ h₄
  have he : (T ℤ (m+n)).eval x * (T ℤ (m-n)).eval x =
      ((T ℤ m).eval x)^2 + ((T ℤ n).eval x)^2 - 1 := by
    linarith only [h₂,h₃,h₄]
  dsimp only
  constructor
  · linear_combination he + h₁
  · linear_combination -he - (T ℤ (m-n)).eval x * h₁

lemma trace_sub {x z : ℤ} {m n : ℕ} (hmn : n ≤ m)
    (hm : z ∣ 1 - (T ℤ (m : ℤ)).eval x)
    (hn : z ∣ 1 - (T ℤ (n : ℤ)).eval x) :
    z ∣ 1 - (T ℤ ((m-n : ℕ) : ℤ)).eval x := by
  rw [Nat.cast_sub hmn]
  generalize ha : (T ℤ (m : ℤ)).eval x = a at hm
  generalize hb : (T ℤ (n : ℤ)).eval x = b at hn
  let d := (T ℤ ((m : ℤ)-n)).eval x
  have h := (trace_pair x m n).2
  rw [ha,hb] at h
  have h₁ : z ∣ a^2-1 := by
    rw [show a^2-1 = (1-a)*(-(a+1)) by ring]
    exact dvd_mul_of_dvd_left hm _
  have h₂ : z ∣ b^2-1 := by
    rw [show b^2-1 = (1-b)*(-(b+1)) by ring]
    exact dvd_mul_of_dvd_left hn _
  have h₃ : z ∣ d-a*b := by
    apply (IsIntegrallyClosed.pow_dvd_pow_iff (by decide : (2:ℕ) ≠ 0)).mp
    rw [h,sq z]
    exact mul_dvd_mul h₁ h₂
  change z ∣ 1-d
  rw [show 1-d = (1-a)+a*(1-b)-(d-a*b) by ring]
  exact dvd_sub (dvd_add hm (dvd_mul_of_dvd_right hn a)) h₃

lemma trace_gcd {x z : ℤ} (m n : ℕ)
    (hm : z ∣ 1 - (T ℤ (m : ℤ)).eval x)
    (hn : z ∣ 1 - (T ℤ (n : ℤ)).eval x) :
    z ∣ 1 - (T ℤ ((m.gcd n : ℕ) : ℤ)).eval x := by
  by_cases hm0 : m = 0
  · simpa [hm0] using hn
  by_cases hn0 : n = 0
  · simpa [hn0] using hm
  rcases le_total n m with h | h
  · rw [← Nat.gcd_sub_self_left h]
    exact trace_gcd (m-n) n (trace_sub h hm hn) hn
  · rw [← Nat.gcd_sub_self_right h]
    exact trace_gcd m (n-m) hm (trace_sub h hn hm)
termination_by m+n
decreasing_by all_goals omega

/-- First-order expansion around 1, over the integers and with no denominator. -/
lemma linear_term (x : ℤ) (n : ℕ) :
    ∃ u : ℤ, (T ℤ (n : ℤ)).eval x = 1 + (n : ℤ)^2 * (x-1) + (x-1)^2 * u := by
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨0,by simp⟩
  | one => exact ⟨0,by simp⟩
  | more n h₀ h₁ =>
    obtain ⟨u,hu⟩ := h₀
    obtain ⟨v,hv⟩ := h₁
    push_cast at hv ⊢
    refine ⟨2*x*v-u+2*((n:ℤ)+1)^2,?_⟩
    rw [T_add_two,eval_sub,eval_mul,eval_mul,eval_X,eval_ofNat,hu,hv]
    ring

lemma trace_mult (x : ℤ) (m n : ℕ) :
    (T ℤ ((m*n:ℕ) : ℤ)).eval x = (T ℤ (n : ℤ)).eval ((T ℤ (m : ℤ)).eval x) := by
  rw [Nat.cast_mul,mul_comm (m:ℤ),T_mul,eval_comp]

/-- At an odd prime q the q-th trace is the identity modulo q. -/
lemma trace_frobenius (x : ℤ) (q : ℕ) (hq : q.Prime) (ho : Odd q) :
    (q : ℤ) ∣ (T ℤ (q : ℤ)).eval x - x := by
  let : Fact q.Prime := ⟨hq⟩
  have hne : (2 : ZMod q) ≠ 0 := by
    intro hz
    have h2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using hz)
    have hlt := hq.two_le
    rw [Nat.odd_iff] at ho
    have := Nat.le_of_dvd (by decide : 0 < (2:ℕ)) h2
    omega
  have h := congrArg (Polynomial.eval (x : ZMod q))
    (Polynomial.Chebyshev.C_comp_two_mul_X (ZMod q) (q : ℤ))
  rw [eval_comp,eval_mul,eval_ofNat,eval_X,eval_mul,eval_ofNat,
    ← dickson_one_one_eq_chebyshev_C, dickson_one_one_zmod_p,eval_pow,eval_X,ZMod.pow_card] at h
  have h' := mul_left_cancel₀ hne h.symm
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,sub_eq_zero]
  have he := eval_intCast_map (Int.castRingHom (ZMod q)) (T ℤ (q : ℤ)) x
  rw [map_T,Int.cast_id] at he
  exact he.symm.trans h'

end Trace


lemma odd_mod_two (x : ℤ) {n : ℕ} (ho : Odd n) :
    (2 : ℤ) ∣ (T ℤ (n : ℤ)).eval x - x := by
  obtain ⟨k,rfl⟩ := ho
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast at ih ⊢
    rw [show (2 : ℤ)*((k:ℤ)+1)+1 = (2*(k:ℤ)+1)+2 by ring,
      T_add_two,eval_sub,eval_mul,eval_mul,eval_ofNat,eval_X]
    obtain ⟨w,hw⟩ := ih
    refine ⟨x*(T ℤ (2*(k:ℤ)+1+1)).eval x - x - w,?_⟩
    linarith only [hw]

lemma neighbor_one (x : ℤ) {q : ℕ} (hq : q.Prime) (ho : Odd q) :
    ∃ m : ℕ, (m = q-1 ∨ m = q+1) ∧ (q : ℤ) ∣ 1 - (T ℤ (m : ℤ)).eval x := by
  have h := (trace_pair x q 1).1
  rw [T_one,eval_X] at h
  have hq' : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have hd := dvd_pow (trace_frobenius x q hq ho) (by decide : (2 : ℕ) ≠ 0)
  rw [← h] at hd
  rcases hq'.dvd_or_dvd hd with h₁ | h₁
  · refine ⟨q+1, Or.inr rfl, ?_⟩
    rw [Nat.cast_add,Nat.cast_one]
    simpa only [neg_sub] using (dvd_neg.mpr h₁)
  · refine ⟨q-1, Or.inl rfl, ?_⟩
    rw [Nat.cast_sub (show 1 ≤ q by have := hq.two_le; omega),Nat.cast_one]
    simpa only [neg_sub] using (dvd_neg.mpr h₁)

/-- A prime q no bigger than the odd prime index p can divide the
shifted trace only if it already divides the original shift. -/
lemma short_prime (x : ℤ) {p q : ℕ} (hp : p.Prime) (hop : Odd p)
    (hq : q.Prime) (hle : q ≤ p) (h : (q : ℤ) ∣ 1 - (T ℤ (p : ℤ)).eval x) :
    (q : ℤ) ∣ 1-x := by
  have add (hu : (q : ℤ) ∣ (T ℤ (p : ℤ)).eval x - x) : (q : ℤ) ∣ 1-x := by
    simpa only [sub_add_sub_cancel] using dvd_add h hu
  rcases hq.eq_two_or_odd with h2|ho
  · apply add
    rw [h2]
    exact odd_mod_two x hop
  rcases hle.eq_or_lt with he | ht
  · subst q
    exact add (trace_frobenius x p hp hop)
  obtain ⟨m,hm,hd⟩ := neighbor_one x hq (Nat.odd_iff.mpr ho)
  have hh : m ≠ 0 ∧ m < p := by
    have := hq.two_le
    rw [Nat.odd_iff] at hop
    omega
  have he := (Nat.coprime_of_lt_prime hh.1 hh.2 hp).gcd_eq_one
  have hz := trace_gcd p m h hd
  simpa only [he,Nat.cast_one,T_one,eval_X] using hz

lemma increasing (x : ℤ) (hx : 1 < x) (m : ℕ) :
    1 ≤ (T ℤ (m:ℤ)).eval x ∧ (T ℤ (m:ℤ)).eval x < (T ℤ ((m+1:ℕ):ℤ)).eval x := by
  induction m with
  | zero => simp [hx]
  | succ n ih =>
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, add_assoc, one_add_one_eq_two] at ih ⊢
    rw [T_add_two,eval_sub,eval_mul,eval_mul,eval_X,eval_ofNat]
    exact ⟨ih.1.trans ih.2.le,by nlinarith [ih.1,ih.2]⟩

lemma realize : ∃ V : ℕ → ℕ → ℕ, ∀ x n : ℕ, 3 ≤ x →
    (V x n : ℤ) = (T ℤ (n:ℤ)).eval ((x:ℤ)-1) + 1 := by
  refine ⟨fun x n => ((T ℤ (n:ℤ)).eval ((x:ℤ)-1) + 1).toNat,?_⟩
  intro x n hx
  exact Int.toNat_of_nonneg (by linarith [(increasing ((x:ℤ)-1) (by omega) n).1])

section Values

variable (V : ℕ → ℕ → ℕ)
variable (hv : ∀ x n : ℕ, 3 ≤ x → (V x n : ℤ) = (T ℤ (n:ℤ)).eval ((x:ℤ)-1) + 1)
include hv

lemma first_value {x : ℕ} (hx : 3 ≤ x) : V x 1 = x := by
  have h := hv x 1 hx
  simp only [Nat.cast_one,T_one,eval_X,sub_add_cancel] at h
  exact_mod_cast h

lemma mono_value {x : ℕ} (hx : 3 ≤ x) : StrictMono (V x) := by
  apply strictMono_nat_of_lt_succ
  intro m
  have h := (increasing ((x:ℤ)-1) (by omega) m).2
  have hu : (V x m : ℤ) < V x (m+1) := by
    rw [hv _ _ hx,hv _ _ hx]
    linarith only [h]
  exact_mod_cast hu

lemma le_value {x n : ℕ} (hx : 3 ≤ x) (hn : 0 < n) : x ≤ V x n := by
  exact (first_value V hv hx).symm.le.trans ((mono_value V hv hx).monotone hn)

lemma compose_value {x m : ℕ} (hx : 3 ≤ x) (hm : 0 < m) (n : ℕ) :
    V x (m*n) = V (V x m) n := by
  have h' := le_value V hv hx hm
  have he : (V x (m*n) : ℤ) = V (V x m) n := by
    rw [hv _ _ hx,hv _ _ (hx.trans h'), hv _ _ hx, add_sub_cancel_right,trace_mult]
  exact_mod_cast he

lemma odd_value {x n : ℕ} (hx : 3 ≤ x) (hn : Odd n) :
    (V x n : ℤ) = 1 - (T ℤ (n:ℤ)).eval ((1:ℤ)-x) := by
  have hno : Odd (n:ℤ) := by exact_mod_cast hn
  rw [hv _ _ hx,show (1:ℤ)-x = -((x:ℤ)-1) by ring,T_eval_neg,Int.negOnePow_odd _ hno]
  simp
  ring

lemma quotient_value {x n : ℕ} (hx : 3 ≤ x) (hn : Odd n) :
    ∃ u : ℕ, V x n = x*u ∧ (x:ℤ) ∣ (u:ℤ)-(n:ℤ)^2 := by
  obtain ⟨t,ht⟩ := linear_term (1-(x:ℤ)) n
  have he : (V x n : ℤ) = x*((n:ℤ)^2 - x*t) := by
    rw [odd_value V hv hx hn,ht]
    ring
  have hp : 0 ≤ (n:ℤ)^2 - x*t :=
    nonneg_of_mul_nonneg_right (he ▸ Nat.cast_nonneg (V x n)) (show (0:ℤ)<x by omega)
  refine ⟨((n:ℤ)^2 - x*t).toNat,?_,?_⟩
  · exact_mod_cast (show (V x n : ℤ) = x*((((n:ℤ)^2 - x*t).toNat : ℕ) : ℤ) by
      rw [Int.toNat_of_nonneg hp,he])
  · rw [Int.toNat_of_nonneg hp]
    exact ⟨-t,by ring⟩


lemma index_dvd {x m n : ℕ} (hx : 3 ≤ x) (hn : Odd n) (hm : m ∣ n) :
    V x m ∣ V x n := by
  obtain ⟨a,rfl⟩ := hm
  have h1 : 0 < m := (Odd.of_dvd_nat hn (dvd_mul_right m a)).pos
  rw [compose_value V hv hx h1]
  obtain ⟨t,ht,_⟩ := quotient_value V hv (hx.trans (le_value V hv hx h1))
    (Odd.of_dvd_nat hn (dvd_mul_left a m))
  exact ⟨t,ht⟩

theorem gcd_value {x m n : ℕ} (hx : 3 ≤ x) (hm : Odd m) (hn : Odd n) :
    (V x m).gcd (V x n) = V x (m.gcd n) := by
  have ho := Odd.of_dvd_nat hm (Nat.gcd_dvd_left m n)
  apply Nat.dvd_antisymm
  · let d := (V x m).gcd (V x n)
    have hd₁ : (d:ℤ) ∣ V x m := by exact_mod_cast (Nat.gcd_dvd_left (V x m) (V x n))
    have hd₂ : (d:ℤ) ∣ V x n := by exact_mod_cast (Nat.gcd_dvd_right (V x m) (V x n))
    rw [odd_value V hv hx hm] at hd₁
    rw [odd_value V hv hx hn] at hd₂
    have h := trace_gcd m n hd₁ hd₂
    rw [← odd_value V hv hx ho] at h
    exact_mod_cast h
  · exact Nat.dvd_gcd (index_dvd V hv hx hm (Nat.gcd_dvd_left m n))
      (index_dvd V hv hx hn (Nat.gcd_dvd_right m n))

end Values

lemma common_power (a b e : ℕ) (ha : 0 < a) :
    (a^e).gcd (b^e) = (a.gcd b)^e := by
  let g := a.gcd b
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have hc := (Nat.coprime_div_gcd_div_gcd (m := a) (n := b) hg).pow e e
  have h₁ : a^e = g^e * (a / g)^e := by
    rw [← mul_pow,Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)]
  have h₂ : b^e = g^e * (b / g)^e := by
    rw [← mul_pow,Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)]
  rw [h₁,h₂,Nat.gcd_mul_left,hc.gcd_eq_one,mul_one]

lemma largest {n : ℕ} (hn : 1 < n) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ∀ q : ℕ, q.Prime → q ∣ n → q ≤ p := by
  obtain ⟨r,hr,hd⟩ := Nat.exists_prime_and_dvd hn.ne'
  have hne : n.primeFactors.Nonempty := ⟨r,hr.mem_primeFactors hd (by omega)⟩
  let p := n.primeFactors.max' hne
  have hp : p ∈ n.primeFactors := Finset.max'_mem _ _
  exact ⟨p,Nat.prime_of_mem_primeFactors hp,Nat.dvd_of_mem_primeFactors hp,
    fun q hq hqn => Finset.le_max' _ _ (hq.mem_primeFactors hqn (by omega))⟩

lemma split_power {u v w e : ℕ} (hc : u.Coprime v) (he : u*v = w^e) :
    ∃ t : ℕ, u = t^e := by
  apply exists_eq_pow_of_mul_eq_pow _ he
  change IsUnit (Nat.gcd u v)
  rw [hc.gcd_eq_one]
  exact isUnit_one


lemma divides_index {x u n q : ℕ} (hq : q.Prime) (hu : q ∣ u) (hx : q ∣ x)
    (h : (x:ℤ) ∣ (u:ℤ) - (n:ℤ)^2) : q ∣ n := by
  have hl : (q:ℤ) ∣ (u:ℤ) - (n:ℤ)^2 := dvd_trans (by exact_mod_cast hx) h
  have hq' : (q:ℤ) ∣ (u:ℤ) := by exact_mod_cast hu
  have hz : (q:ℤ) ∣ (n:ℤ)^2 := by
    simpa only [sub_sub_cancel] using dvd_sub hq' hl
  exact hq.dvd_of_dvd_pow (show q ∣ n^2 by exact_mod_cast hz)

lemma remove_square {p x w : ℕ} (hp : p.Prime) (hx : p^3 ∣ x)
    (hw : (x:ℤ) ∣ (w:ℤ) - (p:ℤ)^2) : ∃ u : ℕ, w = p^2 * u ∧ ¬ p ∣ u := by
  have h3 : (p:ℤ)^3 ∣ (w:ℤ) - (p:ℤ)^2 := dvd_trans (by exact_mod_cast hx) hw
  have h2 : (p:ℤ)^2 ∣ (w:ℤ) := by
    have h' : (p:ℤ)^2 ∣ (w:ℤ) - (p:ℤ)^2 := dvd_trans (pow_dvd_pow (p:ℤ) (by decide : 2 ≤ 3)) h3
    simpa only [sub_add_cancel] using dvd_add h' (dvd_refl ((p:ℤ)^2))
  obtain ⟨v,hv⟩ := (show p^2 ∣ w by exact_mod_cast h2)
  refine ⟨v,hv,?_⟩
  intro h
  have hcast : (p:ℤ)^3 ∣ (w:ℤ) := by
    have hnat : p^3 ∣ w := by rw [hv,pow_succ]; exact Nat.mul_dvd_mul_left _ h
    exact_mod_cast hnat
  have h4 : (p:ℤ)^3 ∣ (p:ℤ)^2 := by simpa only [sub_sub_cancel] using dvd_sub hcast h3
  have h5 : p^3 ∣ p^2 := by exact_mod_cast h4
  exact (Nat.pow_lt_pow_right hp.one_lt (show 2 < 3 by decide)).not_ge
    (Nat.le_of_dvd (pow_pos hp.pos 2) h5)

section Rough

variable (V : ℕ → ℕ → ℕ)
variable (hv : ∀ x n : ℕ, 3 ≤ x → (V x n : ℤ) = (T ℤ (n:ℤ)).eval ((x:ℤ)-1) + 1)
include hv

/-- All prime divisors at most p of the new multiplier at prime index p
are p itself, and this exception requires p to divide the seed. -/
lemma prime_multiplier {x p w : ℕ} (hx : 3 ≤ x) (hp : p.Prime) (ho : Odd p)
    (hw : V x p = x*w) (hmod : (x:ℤ) ∣ (w:ℤ) - (p:ℤ)^2)
    {q : ℕ} (hq : q.Prime) (hle : q ≤ p) (hd : q ∣ w) : q = p ∧ q ∣ x := by
  have hd' : q ∣ V x p := by rw [hw]; exact dvd_mul_of_dvd_right hd _
  have hd'' : (q:ℤ) ∣ (V x p : ℤ) := by exact_mod_cast hd'
  rw [odd_value V hv hx ho] at hd''
  have hz := short_prime _ hp ho hq hle hd''
  rw [sub_sub_cancel] at hz
  have hqx : q ∣ x := by exact_mod_cast hz
  exact ⟨(Nat.prime_dvd_prime_iff_eq hq hp).mp (divides_index hq hd hqx hmod), hqx⟩

lemma ramified_multiplier {x p : ℕ} (hx : 3 ≤ x) (hp : p.Prime) (ho : Odd p)
    (hr : p^3 ∣ x) :
    ∃ u : ℕ, V x p = x*(p^2*u) ∧ (∀ q, Nat.Prime q → q ≤ p → ¬ q ∣ u) := by
  obtain ⟨w,hw,hm⟩ := quotient_value V hv hx ho
  obtain ⟨u,hu,hpu⟩ := remove_square hp hr hm
  refine ⟨u, by rw [hw,hu], ?_⟩
  intro q hq hle hqu
  have hqw : q ∣ w := by rw [hu]; exact dvd_mul_of_dvd_right hqu _
  have he := (prime_multiplier V hv hx hp ho hw hm hq hle hqw).1
  exact hpu (he ▸ hqu)

/-- At a divisor of the original index, the part of its multiplier
with no prime factor at most p is itself a full e-th power. -/
lemma clean_factor {x m n p u b w e : ℕ}
    (hx : 3 ≤ x) (hm : 0 < m) (hn : Odd n) (hmi : m ∣ n)
    (hmax : ∀ q : ℕ, q.Prime → q ∣ n → q ≤ p)
    (hvalue : V x n = x*w^e) (hu : V x m = x*(b*u))
    (hb : ∀ q : ℕ, q.Prime → q ∣ b → q ≤ p)
    (hclean : ∀ q : ℕ, q.Prime → q ≤ p → ¬ q ∣ u) :
    ∃ t : ℕ, u = t^e := by
  obtain ⟨r,rfl⟩ := hmi
  have hm' := hx.trans (le_value V hv hx hm)
  obtain ⟨R,hR,hmod⟩ := quotient_value V hv hm' (Odd.of_dvd_nat hn (dvd_mul_left r m))
  rw [compose_value V hv hx hm,hR,hu, mul_assoc] at hvalue
  have he : u*(b*R) = w^e := by
    rw [show u*(b*R) = b*u*R by ring]
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < x) hvalue
  apply split_power _ he
  apply Nat.coprime_of_dvd'
  intro q hq hqu hqb
  exfalso
  refine hclean q hq ?_ hqu
  rcases hq.dvd_mul.mp hqb with hd | hd
  · exact hb q hq hd
  · have hd' : q ∣ V x m := by
      rw [hu]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hqu b) x
    exact hmax q hq (dvd_mul_of_dvd_right (divides_index hq hd hd' hmod) m)

end Rough


section Tower
variable (V : ℕ → ℕ → ℕ)
variable (hv : ∀ x n : ℕ, 3 ≤ x → (V x n : ℤ) = (T ℤ (n:ℤ)).eval ((x:ℤ)-1) + 1)
include hv

set_option maxHeartbeats 700000 in
/-- A prime dividing the seed consumes two copies of itself at each
level. An e-th power cannot stop this process before level e/2. -/
theorem prime_chain {x n p w e : ℕ}
    (hx : 3 ≤ x) (hr : p^3 ∣ x) (hn : Odd n) (hp : p.Prime) (hd : p ∣ n)
    (hvalue : V x n = x*w^e) (j : ℕ) (hj : 2*j ≤ e) :
    p^j ∣ n ∧ ∃ u : ℕ, V x (p^j) = x*(p^(2*j)*u) ∧
      ∀ q : ℕ, q.Prime → q ≤ p → ¬ q ∣ u := by
  have hop := Odd.of_dvd_nat hn hd
  induction j with
  | zero =>
    refine ⟨by simp,1,by simp [first_value V hv hx],?_⟩
    exact fun _ hq _ => hq.not_dvd_one
  | succ j ih =>
    obtain ⟨hdiv,u,hu,hclean⟩ := ih (by omega)
    have hseed : p^3 ∣ V x (p^j) := by rw [hu]; exact dvd_mul_of_dvd_left hr _
    have hlow : 3 ≤ V x (p^j) := hx.trans (le_value V hv hx (pow_pos hp.pos j))
    have hnext : p^(j+1) ∣ n := by
      by_cases h0 : j=0
      · simpa [h0] using hd
      obtain ⟨r,hr'⟩ := hdiv
      have hor : Odd r := Odd.of_dvd_nat hn (by rw [hr']; exact dvd_mul_left r (p^j))
      obtain ⟨R,hR,hm⟩ := quotient_value V hv hlow hor
      have hprod : p^(2*j)*(u*R) = w^e := by
        rw [hr', compose_value V hv hx (pow_pos hp.pos _),hR,hu,
          mul_assoc, mul_assoc] at hvalue
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0<x) hvalue
      have hpw : p ∣ w := by
        apply hp.dvd_of_dvd_pow (n := e)
        rw [← hprod]
        exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega : 2*j ≠ 0)) _
      have he' : p^(2*j+1) ∣ w^e :=
        dvd_trans (pow_dvd_pow p (show 2*j+1 ≤ e by omega)) (pow_dvd_pow_of_dvd hpw e)
      rw [← hprod, pow_succ] at he'
      have hpR : p ∣ R :=
        (hp.dvd_mul.mp (Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos _) he')).resolve_left
          (hclean p hp le_rfl)
      have hpr := divides_index hp hpR
        (dvd_trans (dvd_pow_self p (by decide : (3:ℕ) ≠ 0)) hseed) hm
      rw [pow_succ,hr']
      exact Nat.mul_dvd_mul_left _ hpr
    obtain ⟨v,hv',hv''⟩ := ramified_multiplier V hv hlow hp hop hseed
    refine ⟨hnext,u*v,?_,?_⟩
    · rw [pow_succ,compose_value V hv hx (pow_pos hp.pos j),hv',hu,
        show 2*(j+1) = 2*j+2 by omega,pow_add]
      ring
    · intro q hq hle hqu
      exact (hq.dvd_mul.mp hqu).elim (hclean q hq hle) (hv'' q hq hle)

omit hv in
lemma large_seed {g e : ℕ} (hg : 2 ≤ g) (he : 3 ≤ e) : 3 ≤ g^e := by
  have h₁ := Nat.pow_le_pow_left hg e
  have h₂ := Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide) he
  omega

set_option maxHeartbeats 700000 in
/-- One nontrivial power gives a prime-index power, or a complete
ladder of powers with the prescribed correction p^(2j). -/
theorem prime_descent {g n w e : ℕ} (hg : 2 ≤ g) (he : 3 ≤ e)
    (hn : Odd n) (hlarge : 1 < n) (hvalue : V (g^e) n = g^e*w^e) :
    ∃ p : ℕ, p.Prime ∧ Odd p ∧ p ∣ n ∧
      (((¬ p ∣ g) ∧ ∃ t : ℕ, V (g^e) p = (g*t)^e ∧
        (∀ q : ℕ, q.Prime → q ≤ p → ¬ q ∣ t)) ∨
      (p ∣ g ∧ ∀ j : ℕ, 2*j ≤ e → p^j ∣ n ∧
        ∃ t : ℕ, V (g^e) (p^j) = p^(2*j)*(g*t)^e ∧
          ∀ q : ℕ, q.Prime → q ≤ p → ¬ q ∣ t)) := by
  obtain ⟨p,hp,hpn,hmax⟩ := largest hlarge
  have ho := Odd.of_dvd_nat hn hpn
  have hx := large_seed hg he
  refine ⟨p,hp,ho,hpn,?_⟩
  by_cases hr : p ∣ g
  · right
    refine ⟨hr,?_⟩
    intro j hj
    have hpr : p^3 ∣ g^e :=
      dvd_trans (pow_dvd_pow p he) (pow_dvd_pow_of_dvd hr e)
    obtain ⟨hdiv,u,hu,hclean⟩ := prime_chain V hv hx hpr hn hp hpn hvalue j hj
    have hb : ∀ q : ℕ, q.Prime → q ∣ p^(2*j) → q ≤ p := by
      intro q hq hq'
      exact ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hq')).le
    obtain ⟨t,ht⟩ := clean_factor V hv hx (pow_pos hp.pos j) hn hdiv hmax hvalue hu hb hclean
    refine ⟨hdiv,t,?_,?_⟩
    · rw [hu,ht,mul_pow]
      ring
    · intro q hq hle hqt
      apply hclean q hq hle
      rw [ht]
      exact dvd_pow hqt (by omega : e ≠ 0)
  · left
    obtain ⟨u,hu,hmod⟩ := quotient_value V hv hx ho
    have hc : ∀ q : ℕ, q.Prime → q ≤ p → ¬ q ∣ u := by
      intro q hq hle hd
      obtain ⟨eq,hqg⟩ := prime_multiplier V hv hx hp ho hu hmod hq hle hd
      subst q
      exact hr (hp.dvd_of_dvd_pow hqg)
    obtain ⟨t,ht⟩ := clean_factor V hv hx hp.pos hn hpn hmax hvalue (b := 1) (u := u)
      (by simpa using hu) (fun _ hq h => (hq.not_dvd_one h).elim) hc
    refine ⟨hr,t,by rw [hu,ht,mul_pow],?_⟩
    intro q hq hle hqt
    apply hc q hq hle
    rw [ht]
    exact dvd_pow hqt (by omega : e ≠ 0)

end Tower


section Characters

open scoped NumberTheorySymbols

/-!
Eliminate a ramified prime for even bases and e divisible by four.
This is the even-parameter setting of the Jacobi-symbol obstruction
for Lehmer sequences. Compare the theorem of Rotkiewicz quoted as R1
in Luca and Walsh, https://www.impan.pl/shop/publication/transaction/download/product/83508 .
We give a direct argument in the shifted trace notation.
-/

lemma trace_mod (x : ℕ) (i : ℕ) :
    (x:ℤ) ∣ (T ℤ (i:ℤ)).eval ((x:ℤ)-1) - (-1:ℤ)^i := by
  have h := Polynomial.sub_dvd_eval_sub ((x:ℤ)-1) (-1) (T ℤ (i:ℤ))
  rw [sub_neg_eq_add,sub_add_cancel,T_eval_neg_one] at h
  simpa using h

lemma half_values (x : ℕ) (hx : 3 ≤ x) :
    ∃ F : ℕ → ℕ, ∀ i : ℕ, (x:ℤ)*(F i:ℤ) =
      (T ℤ ((i:ℤ)+1)).eval ((x:ℤ)-1) + (T ℤ (i:ℤ)).eval ((x:ℤ)-1) := by
  have h (i : ℕ) : ∃ a : ℕ, (x:ℤ)*(a:ℤ) =
      (T ℤ ((i:ℤ)+1)).eval ((x:ℤ)-1) + (T ℤ (i:ℤ)).eval ((x:ℤ)-1) := by
    have h' := dvd_add (trace_mod x (i+1)) (trace_mod x i)
    rw [Nat.cast_add, Nat.cast_one, pow_succ, mul_neg_one, sub_neg_eq_add] at h'
    rw [show ∀ a b c : ℤ, (a+b)+(c-b) = a+c by intros; ring] at h'
    obtain ⟨u,hu⟩ := h'
    have h0 := (increasing ((x:ℤ)-1) (by omega) i).1
    have h1 := (increasing ((x:ℤ)-1) (by omega) (i+1)).1
    rw [Nat.cast_add,Nat.cast_one] at h1
    have hp : 0 ≤ u := nonneg_of_mul_nonneg_right
      (show (0:ℤ) ≤ x*u by linarith only [hu,h0,h1]) (by omega : (0:ℤ)<x)
    exact ⟨u.toNat, by rw [Int.toNat_of_nonneg hp,hu]⟩
  choose F hF using h
  exact ⟨F,hF⟩

variable {x : ℕ} (hx : 3 ≤ x) (F : ℕ → ℕ)
variable (hf : ∀ i : ℕ, (x:ℤ)*(F i:ℤ) =
    (T ℤ ((i:ℤ)+1)).eval ((x:ℤ)-1) + (T ℤ (i:ℤ)).eval ((x:ℤ)-1))
include hx hf

lemma half_zero : F 0 = 1 := by
  have h := hf 0
  norm_num at h
  have hh : (x:ℤ)*(F 0:ℤ) = x*1 := by linarith only [h]
  exact_mod_cast mul_left_cancel₀ (show (x:ℤ) ≠ 0 by omega) hh

lemma half_step (i : ℕ) :
    (F (i+1):ℤ) + F i = 2 * (T ℤ ((i:ℤ)+1)).eval ((x:ℤ)-1) := by
  apply mul_left_cancel₀ (show (x:ℤ) ≠ 0 by omega)
  rw [mul_add,hf,hf,Nat.cast_add,Nat.cast_one,show (i:ℤ)+1+1=i+2 by ring,T_add_two,
    eval_sub,eval_mul,eval_mul,eval_ofNat,eval_X]
  ring

lemma half_mod (i : ℕ) :
    (x:ℤ) ∣ (F i:ℤ) - (-1:ℤ)^i * (2*i+1) := by
  induction i with
  | zero => simp [half_zero hx F hf]
  | succ i ih =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := trace_mod x (i+1)
    refine ⟨2*b-a,?_⟩
    rw [Nat.cast_add,Nat.cast_one,pow_succ] at hb
    rw [Nat.cast_succ,pow_succ]
    linarith only [ha,hb,half_step hx F hf i]

lemma half_mod_four (h4 : 4 ∣ x) (i : ℕ) : F i % 4 = 1 := by
  obtain ⟨a,ha⟩ := dvd_trans (by exact_mod_cast h4 : (4:ℤ) ∣ x) (half_mod hx F hf i)
  rcases Nat.even_or_odd i with h|h
  · rw [h.neg_one_pow] at ha
    obtain ⟨j,hj⟩ := h
    omega
  · rw [h.neg_one_pow] at ha
    obtain ⟨j,hj⟩ := h
    omega

lemma half_product (i : ℕ) :
    (T ℤ (2*(i:ℤ)+1)).eval ((x:ℤ)-1)+1 = x*(F i:ℤ)^2 := by
  have h := (odd_trace_identities ((x:ℤ)-1) (i:ℤ)).1
  rw [sub_add_cancel,← hf, mul_pow] at h
  apply mul_left_cancel₀ (show (x:ℤ) ≠ 0 by omega)
  rw [h]
  ring

/-- The Euclidean step on odd indices, reduced modulo F j. -/
lemma half_reflect (i j : ℕ) (hij : j < i) (hc : (2*i+1).Coprime (2*j+1)) :
    ∃ b < i, (2*b+1).Coprime (2*j+1) ∧ (F j:ℤ) ∣ (F i:ℤ) + F b := by
  let r := (x:ℤ)-1
  let P (a : ℤ) := (T ℤ (a+1)).eval r + (T ℤ a).eval r
  have hP (a : ℕ) : P a = (x:ℤ)*(F a:ℤ) := (hf a).symm
  have hneg (a : ℤ) : P (-a-1) = P a := by
    unfold P
    rw [sub_add_cancel,show -a-1 = -(a+1) by ring,T_neg,T_neg,add_comm]
  have ht : P i + P ((i:ℤ)-(2*j+1)) =
      2*(T ℤ ((i:ℤ)-j)).eval r * P j := by
    have h₁ := trace_product r ((i:ℤ)-j) ((j:ℤ)+1)
    have h₂ := trace_product r ((i:ℤ)-j) j
    unfold P
    rw [show (i:ℤ)-j+(j+1)=i+1 by ring,show (i:ℤ)-j-(j+1)=i-(2*j+1) by ring] at h₁
    rw [sub_add_cancel,show (i:ℤ)-j-j=i-(2*j+1)+1 by ring] at h₂
    linarith only [h₁,h₂]
  obtain ⟨b,hb,hrel,heq⟩ : ∃ b : ℕ, b < i ∧
      (2*i+1 = 2*(2*j+1)+(2*b+1) ∨ 2*i+1+(2*b+1) = 2*(2*j+1)) ∧
      P ((i:ℤ)-(2*j+1)) = P b := by
    by_cases h : 2*j+1 ≤ i
    · refine ⟨i-(2*j+1),by omega,.inl (by omega),?_⟩
      congr 1
      omega
    · refine ⟨2*j-i,by omega,.inr (by omega),?_⟩
      rw [show (i:ℤ)-(2*j+1) = -((2*j-i:ℕ):ℤ)-1 by omega,hneg]
  refine ⟨b,hb,?_,?_⟩
  · apply Nat.coprime_of_dvd'
    intro q _ hq hj
    have htwo : q ∣ 2*(2*j+1) := dvd_mul_of_dvd_right hj _
    have hi : q ∣ 2*i+1 := by
      rcases hrel with h|h
      · exact h.symm ▸ dvd_add htwo hq
      · exact (Nat.dvd_add_iff_left hq).mpr (by rw [h]; exact htwo)
    simpa only [hc.gcd_eq_one] using Nat.dvd_gcd hi hj
  · refine ⟨2*(T ℤ ((i:ℤ)-j)).eval r,?_⟩
    rw [heq,hP,hP,hP] at ht
    apply mul_left_cancel₀ (show (x:ℤ) ≠ 0 by omega)
    linarith only [ht]


set_option maxHeartbeats 550000 in
/-- Reciprocity and the decreasing odd-index reflection force symbol one. -/
lemma half_jacobi (h4 : 4 ∣ x) (i j : ℕ) (hc : (2*i+1).Coprime (2*j+1)) :
    jacobiSym (F i) (F j) = 1 := by
  have hi := half_mod_four hx F hf h4 i
  have hj := half_mod_four hx F hf h4 j
  have ho : Odd (F j) := Nat.odd_iff.mpr (by omega)
  rcases lt_trichotomy i j with h | h | h
  · rw [jacobiSym.quadratic_reciprocity_one_mod_four hi ho]
    exact half_jacobi h4 j i hc.symm
  · subst j
    have hz := hc.gcd_eq_one
    rw [Nat.gcd_self] at hz
    rw [show i=0 by omega, half_zero hx F hf, jacobiSym.one_right]
  · obtain ⟨b,hb,hc',hd⟩ := half_reflect hx F hf i j h hc
    have he : -(F b:ℤ) ≡ (F i:ℤ) [ZMOD (F j:ℤ)] := by
      rw [Int.modEq_iff_dvd,sub_neg_eq_add]
      exact hd
    have hj' : jacobiSym (-(F b:ℤ)) (F j) = jacobiSym (F i) (F j) := jacobiSym.mod_left' he
    rw [← hj',jacobiSym.neg _ ho,ZMod.χ₄_nat_one_mod_four hj,one_mul]
    exact half_jacobi h4 b j hc'
termination_by (i+j,j)
decreasing_by all_goals omega

omit hx hf in
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/24a5c8398ec378c52423a3eb2243d25c89de8d66/proofs/mo-501319.lean#L4994-L5009 (via LTS Wiki)
lemma exists_legendreSym_eq_neg_one (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ∃ r : ℕ, legendreSym p (r : ℤ) = -1 ∧ Nat.Coprime r p := by
  have hp : p.Prime := Fact.out
  obtain ⟨u, hu⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by
    rw [ZMod.ringChar_zmod_n]; exact hp2)
  have hu0 : u ≠ 0 := by
    intro h; subst h; exact hu ⟨0, by simp⟩
  have hleg : legendreSym p (u.val : ℤ) = -1 := by
    have h1 : (legendreSym p (u.val : ℤ)) = -1 := by
      rw [legendreSym.eq_neg_one_iff]
      simpa [ZMod.natCast_zmod_val] using hu
    exact h1
  have hcop : Nat.Coprime u.val p := by
    rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
    exact isUnit_iff_ne_zero.mpr hu0
  exact ⟨u.val, hleg, hcop⟩

set_option maxHeartbeats 650000 in
/-- At an odd prime dividing an even seed, the half-trace multiplier
cannot be that prime times a square. -/
theorem no_prime_square (h4 : 4 ∣ x) (p i : ℕ) (hp : p.Prime) (ho : Odd p)
    (hpx : p ∣ x) (hi : p = 2*i+1) (u : ℕ) : F i ≠ p * u^2 := by
  intro he
  let : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  obtain ⟨r,hr,hcop⟩ := exists_legendreSym_eq_neg_one p hp2
  have hcp : Nat.Coprime 4 p := ho.coprime_two_left.pow_left 2
  obtain ⟨m,hm,heq⟩ := Nat.chineseRemainder hcp 1 r
  have hmc : m.Coprime p := by
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    have hrd : p ∣ r := Nat.modEq_zero_iff_dvd.mp (heq.symm.trans (Nat.modEq_zero_iff_dvd.mpr hd))
    exact (hp.coprime_iff_not_dvd.mp hcop.symm) hrd
  have hm' : m % 4 = 1 := hm
  obtain ⟨j,hj,hje⟩ : ∃ j : ℕ, m = 2*j+1 ∧ Even j := by
    exact ⟨m/2,by omega,⟨m/4,by omega⟩⟩
  have hJ := half_jacobi hx F hf h4 i j (by rw [← hi,← hj]; exact hmc.symm)
  have hmod := half_mod hx F hf j
  rw [hje.neg_one_pow,one_mul] at hmod
  have hmt : (m:ℤ) ≡ (F j:ℤ) [ZMOD (p:ℤ)] := by
    rw [Int.modEq_iff_dvd]
    have hcast : (m:ℤ) = 2*(j:ℤ)+1 := by exact_mod_cast hj
    rw [hcast]
    exact dvd_trans (by exact_mod_cast hpx) hmod
  have hr' : jacobiSym (p:ℤ) (F j) = -1 := by
    rw [jacobiSym.quadratic_reciprocity_one_mod_four' ho (half_mod_four hx F hf h4 j)]
    have h' : (F j:ℤ) ≡ (r:ℤ) [ZMOD (p:ℤ)] :=
      hmt.symm.trans (Int.natCast_modEq_iff.mpr heq)
    rw [jacobiSym.mod_left' h',← jacobiSym.legendreSym.to_jacobiSym]
    exact hr
  rw [he,Nat.cast_mul,Nat.cast_pow,jacobiSym.mul_left,hr',jacobiSym.pow_left] at hJ
  nlinarith [sq_nonneg (jacobiSym (u:ℤ) (F j))]

end Characters

set_option maxHeartbeats 650000 in
theorem no_even_ramification {g e p : ℕ} (hg : 3 ≤ g) (hev : Even g)
    (he : e=8 ∨ e=12) (hp : p.Prime) (ho : Odd p) (hd : p ∣ g) (t : ℕ) :
    (T ℤ (p:ℤ)).eval ((g:ℤ)^e-1) + 1 ≠ (p:ℤ)^2 * ((g*t:ℕ):ℤ)^e := by
  intro h
  have he3 : 3 ≤ e := by omega
  have hx := large_seed (by omega : 2 ≤ g) he3
  have h4 : 4 ∣ g^e := by
    have h2 := even_iff_two_dvd.mp hev
    exact dvd_trans (pow_dvd_pow_of_dvd h2 2) (pow_dvd_pow g (by omega : 2 ≤ e))
  obtain ⟨F,hF⟩ := half_values (g^e) hx
  obtain ⟨i,hi⟩ := ho
  have ht := half_product hx F hF i
  have hp' : (p:ℤ) = 2*(i:ℤ)+1 := by exact_mod_cast hi
  rw [← hp',Nat.cast_pow,h,Nat.cast_mul,mul_pow] at ht
  have hpow : (F i:ℤ)^2 = (p:ℤ)^2 * (t:ℤ)^e := by
    apply mul_left_cancel₀ (show (g:ℤ)^e ≠ 0 from pow_ne_zero _ (by omega))
    linarith only [ht]
  have heq : F i^2 = (p*(t^(e/4))^2)^2 := by
    rw [mul_pow,← pow_mul,← pow_mul,show e/4*(2*2)=e by omega]
    exact_mod_cast hpow
  exact no_prime_square hx F hF h4 p i hp ⟨i,hi⟩ (dvd_trans hd (dvd_pow_self g (by omega : e≠0)))
    hi (t^(e/4)) (Nat.pow_left_injective (by decide : (2:ℕ)≠0) heq)


section Primitive

variable (V : ℕ → ℕ → ℕ)
variable (hv : ∀ x n : ℕ, 3 ≤ x → (V x n : ℤ) = (T ℤ (n:ℤ)).eval ((x:ℤ)-1) + 1)
include hv

/-- Growth from one level to the next, valid already for x ≥ 5. -/
lemma growth_step {x : ℕ} (hx : 5 ≤ x) (n : ℕ) :
    x * V x (n+1) < V x (n+2) := by
  have h := increasing ((x:ℤ)-1) (by omega) n
  have hx' : 3 ≤ x := by omega
  have hb := le_value V hv hx' (show 0 < n+1 by omega)
  have h₁ := hv _ (n+1) hx'
  have h₂ := hv _ (n+2) hx'
  push_cast at h h₁ h₂
  rw [T_add_two,eval_sub,eval_mul,eval_mul,eval_X,eval_ofNat] at h₂
  have hb' : (x:ℤ) ≤ V x (n+1) := by exact_mod_cast hb
  have ht : (2:ℤ) ≤ (T ℤ ((n:ℤ)+1)).eval ((x:ℤ)-1) := by omega
  have hmul := mul_nonneg (show (0:ℤ) ≤ (x:ℤ)-5 by omega) (sub_nonneg.mpr ht)
  have hlt : (x:ℤ) * (V x (n+1):ℤ) < V x (n+2) := by
    nlinarith only [hmul, ht, h.2, h₁, h₂, (show (5:ℤ) ≤ x by omega),
      congrArg (fun z : ℤ => (x:ℤ)*z) h₁]
  exact_mod_cast hlt

lemma growth {x n : ℕ} (hx : 5 ≤ x) (hn : 1 < n) : x^n < V x n := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hle : x^(a+1) ≤ V x (a+1) := by
      rcases Nat.eq_zero_or_pos a with h|h
      · subst a; simp [first_value V hv (by omega : 3 ≤ x)]
      · exact (ih (by omega)).le
    exact (pow_succ' x (a+1)).le.trans_lt
      ((Nat.mul_le_mul_left x hle).trans_lt (growth_step V hv hx a))

lemma prime_order {x p q j : ℕ} (hx : 3 ≤ x) (hp : p.Prime) (ho : Odd p)
    (hq : q.Prime) (hle : p < q)
    (hd : q ∣ V x (p^(j+1))) (hf : ¬ q ∣ V x (p^j)) :
    (p^(j+1) ∣ q-1 ∨ p^(j+1) ∣ q+1) ∧ 2*p^(j+1) ≤ q+1 := by
  have hqo : Odd q := hq.odd_of_ne_two (by have := hp.two_le; omega)
  obtain ⟨m,hm,ht⟩ := neighbor_one (1-(x:ℤ)) hq hqo
  have hd' : (q:ℤ) ∣ (V x (p^(j+1)):ℤ) := by exact_mod_cast hd
  rw [odd_value V hv hx ho.pow] at hd'
  have hg := trace_gcd _ _ hd' ht
  obtain ⟨i, hi, hpow⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_left (p^(j+1)) m)
  have he : i=j+1 := by
    by_contra! h
    have hge : i ≤ j := by omega
    rw [hpow,← odd_value V hv hx ho.pow] at hg
    have hgi : q ∣ V x (p^i) := by exact_mod_cast hg
    exact hf (dvd_trans hgi (index_dvd V hv hx ho.pow (pow_dvd_pow p hge)))
  have hpm : p^(j+1) ∣ m := by
    have hg' := Nat.gcd_dvd_right (p^(j+1)) m
    rw [hpow,he] at hg'
    exact hg'
  refine ⟨hm.elim (fun h => Or.inl (h ▸ hpm)) (fun h => Or.inr (h ▸ hpm)),?_⟩
  have hm' : 0 < m ∧ m ≤ q+1 := by have := hq.two_le; omega
  have hme : Even m := by
    rw [Nat.odd_iff] at hqo
    exact ⟨m/2,by omega⟩
  obtain ⟨k,hk⟩ := hpm
  have hk' : 2 ≤ k := by
    have hkn : Odd (p^(j+1)) := ho.pow
    by_contra! hh
    interval_cases k
    · simp at hk; omega
    · simp at hk
      exact (Nat.not_even_iff_odd.mpr hkn) (hk ▸ hme)
  calc
    _ ≤ k*p^(j+1) := Nat.mul_le_mul_right _ hk'
    _ = m := (Nat.mul_comm _ _).trans hk.symm
    _ ≤ _ := hm'.2

set_option maxHeartbeats 600000 in
/-- Every ramified level has a new prime, with order divisible by
the full index up to sign in its prime field. -/
theorem fresh_prime {x p : ℕ} (hx : 5 ≤ x) (hp : p.Prime) (ho : Odd p)
    (hr : p^3 ∣ x) (j : ℕ) :
    ∃ q : ℕ, q.Prime ∧ p < q ∧ q ∣ V x (p^(j+1)) ∧ ¬q ∣ V x (p^j) ∧
      (p^(j+1) ∣ q-1 ∨ p^(j+1) ∣ q+1) ∧ 2*p^(j+1) ≤ q+1 := by
  let y := V x (p^j)
  have hx' : 3 ≤ x := by omega
  have hy : x ≤ y := le_value V hv hx' (pow_pos hp.pos j)
  have hs : p^3 ∣ y := by
    have hj := index_dvd V hv hx' ho.pow (one_dvd (p^j))
    rw [first_value V hv hx'] at hj
    exact dvd_trans hr hj
  have hy' : 3 ≤ y := by omega
  obtain ⟨u,hu,hclean⟩ := ramified_multiplier V hv hy' hp ho hs
  have hp2 := hp.two_le
  have hp3 : 3 ≤ p := by rw [Nat.odd_iff] at ho; omega
  have hgt : 1 < u := by
    have hp' := Nat.le_of_dvd (by omega : 0 < y) hs
    have hpy : p^2 ≤ y := (Nat.pow_le_pow_right hp.pos (show 2 ≤ 3 by omega)).trans hp'
    have hsmall : y * p^2 ≤ y^p := by
      refine (Nat.mul_le_mul_left y hpy).trans ?_
      rw [← sq]
      exact Nat.pow_le_pow_right (by omega) hp2
    have h := growth V hv (by omega : 5 ≤ y) hp.one_lt
    by_contra! hle
    rw [hu] at h
    exact h.not_ge ((Nat.mul_le_mul_left y
      (Nat.mul_le_mul_left (p^2) hle)).trans (by simpa using hsmall))
  obtain ⟨q,hq,hqu⟩ := Nat.exists_prime_and_dvd hgt.ne'
  have hqgt : p < q := lt_of_not_ge (fun h => hclean _ hq h hqu)
  have hqv : q ∣ V x (p^(j+1)) := by
    rw [pow_succ, compose_value V hv hx' (pow_pos hp.pos j)]
    change q ∣ V y p
    rw [hu]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hqu _) _
  have hqy : ¬ q ∣ y := by
    intro h
    obtain ⟨w,hw,hmod⟩ := quotient_value V hv hy' ho
    have hw' := Nat.eq_of_mul_eq_mul_left (by omega : 0 < y) (hw.symm.trans hu)
    have hqw : q ∣ w := by rw [hw']; exact dvd_mul_of_dvd_right hqu (p^2)
    exact hqgt.not_ge (Nat.le_of_dvd hp.pos (divides_index hq hqw h hmod))
  exact ⟨q,hq,hqgt,hqv,hqy,prime_order V hv hx' hp ho hq hqgt hqv hqy⟩

end Primitive


section Restrictions

variable (V : ℕ → ℕ → ℕ)
variable (hv : ∀ x n : ℕ, 3 ≤ x → (V x n : ℤ) = (T ℤ (n:ℤ)).eval ((x:ℤ)-1) + 1)
include hv

omit hv in
lemma seed_five {g e : ℕ} (hg : 2 ≤ g) (he : 3 ≤ e) : 5 ≤ g^e := by
  have h₁ := Nat.pow_le_pow_left hg e
  have h₂ := Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide) he
  omega

lemma base_size {g e p t : ℕ} (hg : 2 ≤ g) (he : 3 ≤ e) (hp : 1 < p)
    (ht : V (g^e) p = (g*t)^e) : g^(p-1) < t := by
  have h := growth V hv (seed_five hg he) hp
  rw [ht,← pow_mul,Nat.mul_comm e p,pow_mul] at h
  have hlt : g^p < g*t := lt_of_not_ge
    (fun hle => h.not_ge (Nat.pow_le_pow_left hle e))
  have heq : g^p = g * g^(p-1) := by
    conv_lhs => rw [show p = (p-1)+1 by omega,pow_succ']
  rw [heq] at hlt
  exact lt_of_mul_lt_mul_left hlt (Nat.zero_le _)

lemma first_factors {g e p t : ℕ} (hg : 2 ≤ g) (he : 3 ≤ e)
    (hp : p.Prime) (ho : Odd p) (ht : V (g^e) p = (g*t)^e)
    (hrough : ∀ q : ℕ, q.Prime → q ≤ p → ¬q ∣ t) :
    ∀ q : ℕ, q.Prime → q ∣ t →
      p < q ∧ ¬q ∣ g ∧ (p ∣ q-1 ∨ p ∣ q+1) ∧ 2*p ≤ q+1 := by
  intro q hq hqt
  have hgt : p < q := lt_of_not_ge (fun h => hrough q hq h hqt)
  have hx := large_seed hg he
  have hu : q ∣ t^e := dvd_pow hqt (by omega : e ≠ 0)
  have hqv : q ∣ V (g^e) p := by rw [ht,mul_pow]; exact dvd_mul_of_dvd_right hu _
  have hqg : ¬q ∣ g^e := by
    intro h
    obtain ⟨u,hu',hmod⟩ := quotient_value V hv hx ho
    rw [ht,mul_pow] at hu'
    have heq := Nat.eq_of_mul_eq_mul_left (by omega : 0 < g^e) hu'
    rw [← heq] at hmod
    exact hgt.not_ge (Nat.le_of_dvd hp.pos (divides_index hq hu h hmod))
  refine ⟨hgt,fun h => hqg (dvd_pow h (by omega : e ≠ 0)),?_⟩
  have h := prime_order V hv (j := 0) hx hp ho hq hgt (by simpa using hqv)
    (by simpa [first_value V hv hx] using hqg)
  simpa using h

theorem level_factor {g e p t j : ℕ} (hg : 2 ≤ g) (he : 3 ≤ e)
    (hp : p.Prime) (ho : Odd p) (hd : p ∣ g) (hj : 1 ≤ j)
    (ht : V (g^e) (p^j) = p^(2*j)*(g*t)^e) :
    ∃ q : ℕ, q.Prime ∧ q ∣ t ∧ ¬q ∣ V (g^e) (p^(j-1)) ∧
      (p^j ∣ q-1 ∨ p^j ∣ q+1) ∧ 2*p^j ≤ q+1 := by
  have hx := seed_five hg he
  have hpr : p^3 ∣ g^e := dvd_trans (pow_dvd_pow p he) (pow_dvd_pow_of_dvd hd e)
  obtain ⟨q,hq,hgt,hnew,hprev,horder⟩ := fresh_prime V hv hx hp ho hpr (j-1)
  rw [Nat.sub_add_cancel hj] at hnew horder
  have hgq : ¬q ∣ g := by
    intro h
    have hdiv := index_dvd V hv (by omega : 3 ≤ g^e) ho.pow (one_dvd (p^(j-1)))
    rw [first_value V hv (by omega : 3 ≤ g^e)] at hdiv
    exact hprev (dvd_trans (dvd_pow h (by omega : e ≠ 0)) hdiv)
  have hpq : ¬q ∣ p^(2*j) :=
    fun h => hgt.not_ge (Nat.le_of_dvd hp.pos (hq.dvd_of_dvd_pow h))
  rw [ht] at hnew
  have hqgt := hq.dvd_of_dvd_pow ((hq.dvd_mul.mp hnew).resolve_left hpq)
  exact ⟨q,hq,(hq.dvd_mul.mp hqgt).resolve_left hgq,hprev,horder⟩

end Restrictions


/-- Unramified largest prime, for common bases in the domain. -/
def H1 : Prop :=
  ∀ g e p t : ℕ, 3 ≤ g → (e = 8 ∨ e = 10 ∨ e = 12) →
    p.Prime → Odd p → ¬ p ∣ g → g^(p-1) < t →
    (∀ q : ℕ, q.Prime → q ∣ t →
      p < q ∧ ¬q ∣ g ∧ (p ∣ q-1 ∨ p ∣ q+1) ∧ 2*p ≤ q+1) →
    (T ℤ (p:ℤ)).eval ((g:ℤ)^e-1) + 1 ≠ ((g*t:ℕ):ℤ)^e

/-- If the prime divides the base, only the first e/2 prime-power
indices, with their forced scaling, are needed. -/
def H2 : Prop :=
  ∀ g e p : ℕ, 3 ≤ g → (e = 8 ∨ e = 10 ∨ e = 12) →
    p.Prime → Odd p → p ∣ g → (Odd g ∨ e = 10) →
    ¬ (∀ j : ℕ, 1 ≤ j → 2*j ≤ e →
      ∃ t : ℕ, (T ℤ ((p^j:ℕ):ℤ)).eval ((g:ℤ)^e-1) + 1 =
        (p:ℤ)^(2*j)*((g*t:ℕ):ℤ)^e ∧ (∀ q : ℕ, q.Prime → q ≤ p → ¬ q ∣ t) ∧
        ∃ q : ℕ, q.Prime ∧ q ∣ t ∧
          ¬ (q:ℤ) ∣ (T ℤ ((p^(j-1):ℕ):ℤ)).eval ((g:ℤ)^e-1) + 1 ∧
          (p^j ∣ q-1 ∨ p^j ∣ q+1) ∧ 2*p^j ≤ q+1)

/-- Base two is outside the original range. It suffices to exclude
two distinct prime indices there. -/
def H3 : Prop :=
  ∀ e p q t u : ℕ, (e = 8 ∨ e = 10 ∨ e = 12) →
    p.Prime → Odd p → q.Prime → Odd q →
    2^(p-1) < t → 2^(q-1) < u →
    (∀ r : ℕ, r.Prime → r ∣ t →
      p < r ∧ ¬r ∣ 2 ∧ (p ∣ r-1 ∨ p ∣ r+1) ∧ 2*p ≤ r+1) →
    (∀ r : ℕ, r.Prime → r ∣ u →
      q < r ∧ ¬r ∣ 2 ∧ (q ∣ r-1 ∨ q ∣ r+1) ∧ 2*q ≤ r+1) →
    (T ℤ (p:ℤ)).eval ((2:ℤ)^e-1) + 1 = ((2*t:ℕ):ℤ)^e →
    (T ℤ (q:ℤ)).eval ((2:ℤ)^e-1) + 1 = ((2*u:ℕ):ℤ)^e → p = q

section Collision

variable (V : ℕ → ℕ → ℕ)
variable (hv : ∀ x n : ℕ, 3 ≤ x → (V x n : ℤ) = (T ℤ (n:ℤ)).eval ((x:ℤ)-1) + 1)
include hv

lemma only_first (h₁ : H1) (h₂ : H2) {g e n w : ℕ}
    (hg : 3 ≤ g) (he : e=8 ∨ e=10 ∨ e=12) (hn : Odd n)
    (hval : V (g^e) n = (g*w)^e) : n = 1 := by
  have he' : 3 ≤ e := by omega
  have hg' : 2 ≤ g := by omega
  have hx := large_seed hg' he'
  by_contra h
  have hlarge : 1 < n := by have := hn.pos; omega
  rw [mul_pow] at hval
  obtain ⟨p,hp,ho,_,ha | hb⟩ := prime_descent V hv hg' he' hn hlarge hval
  · obtain ⟨hg₀,t,ht,hrough⟩ := ha
    apply h₁ g e p t hg he hp ho hg₀ (base_size V hv hg' he' hp.one_lt ht)
      (first_factors V hv hg' he' hp ho ht hrough)
    have hh := hv _ p hx
    rw [ht,Nat.cast_pow g] at hh
    simpa only [Nat.cast_pow] using hh.symm
  · obtain ⟨hd,hdata⟩ := hb
    have hram : Odd g ∨ e = 10 := by
      rcases Nat.even_or_odd g with hg₀|hg₀
      · by_cases h10 : e = 10
        · exact Or.inr h10
        obtain ⟨_,u,hu,_⟩ := hdata 1 (by omega)
        have hh := hv _ (p^1) hx
        rw [hu] at hh
        exfalso
        apply no_even_ramification (e := e) hg hg₀ (by omega) hp ho hd u
        simpa only [Nat.cast_pow,Nat.cast_mul,pow_one,Nat.cast_ofNat,Nat.mul_one] using hh.symm
      · exact Or.inl hg₀
    apply h₂ g e p hg he hp ho hd hram
    intro j hj₀ hj
    obtain ⟨_,t,ht,hrough⟩ := hdata j hj
    obtain ⟨q,hq,hqt,hprev,hord⟩ := level_factor V hv hg' he' hp ho hd hj₀ ht
    refine ⟨t,?_,hrough,q,hq,hqt,?_,hord⟩
    · have hh := hv _ (p^j) hx
      rw [ht] at hh
      simpa only [Nat.cast_mul,Nat.cast_pow] using hh.symm
    · intro h
      apply hprev
      have heq := hv _ (p^(j-1)) hx
      rw [Nat.cast_pow g] at heq
      rw [← heq] at h
      exact_mod_cast h

lemma two_prime {e n w : ℕ} (he : 3 ≤ e) (hn : Odd n) (hw : 2 < 2*w)
    (hval : V (2^e) n = (2*w)^e) :
    ∃ p t : ℕ, p.Prime ∧ Odd p ∧ p ∣ n ∧
      2^(p-1) < t ∧ (∀ r : ℕ, r.Prime → r ∣ t →
        p < r ∧ ¬r ∣ 2 ∧ (p ∣ r-1 ∨ p ∣ r+1) ∧ 2*p ≤ r+1) ∧
      (T ℤ (p:ℤ)).eval ((2:ℤ)^e-1) + 1 = ((2*t:ℕ):ℤ)^e := by
  have hx := large_seed (le_refl 2) he
  have hlarge : 1 < n := by
    by_contra! h
    have hn' : n = 1 := by have := hn.pos; omega
    rw [hn',first_value V hv hx] at hval
    exact (Nat.pow_lt_pow_left hw (by omega : e ≠ 0)).ne hval
  rw [mul_pow] at hval
  obtain ⟨p,hp,ho,hpn,ha | hb⟩ := prime_descent V hv (le_refl 2) he hn hlarge hval
  · obtain ⟨_,t,ht,hrough⟩ := ha
    refine ⟨p,t,hp,ho,hpn,base_size V hv (le_refl 2) he hp.one_lt ht,
      first_factors V hv (le_refl 2) he hp ho ht hrough,?_⟩
    have hh := hv _ p hx
    rw [ht] at hh
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hh.symm
  · have h := Nat.le_of_dvd (show 0 < (2:ℕ) by decide) hb.1
    have := hp.two_le
    rw [Nat.odd_iff] at ho
    omega


lemma normalized_collision (h₁ : H1) (h₂ : H2) (h₃ : H3)
    {g e u v a b : ℕ} (hg : 2 ≤ g) (he : e=8 ∨ e=10 ∨ e=12)
    (ha : 2 < g*a) (hb : 2 < g*b) (hu : Odd u) (hw : Odd v) (hc : u.Coprime v)
    (huv : V (g^e) u = (g*a)^e) (hwv : V (g^e) v = (g*b)^e) : u = v := by
  have he' : 3 ≤ e := by omega
  rcases hg.eq_or_lt with h | h
  · subst g
    obtain ⟨p,t,hp,hpo,hpu,hlt,hrt,hpt⟩ := two_prime V hv he' hu ha huv
    obtain ⟨q,z,hq,hqo,hqv,hlz,hrz,hqz⟩ := two_prime V hv he' hw hb hwv
    have hpq := h₃ e p q t z he hp hpo hq hqo hlt hlz hrt hrz hpt hqz
    subst q
    exact (hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hpu hqv)).elim
  · exact (only_first V hv h₁ h₂ h he hu huv).trans (only_first V hv h₁ h₂ h he hw hwv).symm

set_option maxHeartbeats 700000 in
theorem descend (h₁ : H1) (h₂ : H2) (h₃ : H3) :
    OMA.R_arxiv_1801_04770_R2.H1 := by
  intro s e i j a b hs he ha hb hcop hi hj
  let m := 2*i+1
  let n := 2*j+1
  have hm : Odd m := odd_two_mul_add_one _
  have hn : Odd n := odd_two_mul_add_one _
  have hx : 3 ≤ s^2 := by nlinarith
  have hx₁ : V (s^2) m = a^e := by
    have hh := hv _ m hx
    dsimp only [m] at hh
    push_cast at hh
    exact_mod_cast hh.trans hi
  have hx₂ : V (s^2) n = b^e := by
    have hh := hv _ n hx
    dsimp only [n] at hh
    push_cast at hh
    exact_mod_cast hh.trans hj
  let g := a.gcd b
  let d := m.gcd n
  have hg : 2 ≤ g := by
    have h₀ : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
    change g ≠ 1 at hcop
    omega
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ hm.pos
  have hseed : V (s^2) d = g^e := by
    unfold d g
    rw [← gcd_value V hv hx hm hn, hx₁,hx₂,common_power a b e (by omega)]
  have hdm : d * (m/d) = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m n)
  have hdn : d * (n/d) = n := Nat.mul_div_cancel' (Nat.gcd_dvd_right m n)
  have hga : g * (a/g) = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have hgb : g * (b/g) = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have hu := Odd.of_dvd_nat hm (show m/d ∣ m from ⟨d,by rw [mul_comm,hdm]⟩)
  have hw := Odd.of_dvd_nat hn (show n/d ∣ n from ⟨d,by rw [mul_comm,hdn]⟩)
  have hc : (m/d).Coprime (n/d) := Nat.coprime_div_gcd_div_gcd hd
  have hu₁ : V (g^e) (m/d) = (g*(a/g))^e := by
    rw [← hseed, ← compose_value V hv hx hd, hdm,hga,hx₁]
  have hw₁ : V (g^e) (n/d) = (g*(b/g))^e := by
    rw [← hseed, ← compose_value V hv hx hd, hdn,hgb,hx₂]
  have hmn := normalized_collision V hv h₁ h₂ h₃ hg he
    (show 2 < g*(a/g) by omega) (show 2 < g*(b/g) by omega) hu hw hc hu₁ hw₁
  have h : m = n := hdm.symm.trans ((congrArg (d * ·) hmn).trans hdn)
  have heq := hx₁.symm.trans ((congrArg (V (s^2)) h).trans hx₂)
  exact Nat.pow_left_injective (by omega : e ≠ 0) heq

end Collision

theorem main : H1 → H2 → H3 → OMA.R_arxiv_1801_04770_R2.H1 := by
  obtain ⟨V,hv⟩ := realize
  exact descend V hv


/-- Recover the original common seed from its first power value. -/
lemma seed_form {g e : ℕ} (hg : 2 ≤ g) (he : e=8 ∨ e=10 ∨ e=12) :
    ∃ s : ℕ, 2 ≤ s ∧ (s:ℤ)^2 = (g:ℤ)^e := by
  refine ⟨g^(e/2),?_,?_⟩
  · have hj : 1 ≤ e/2 := by omega
    exact hg.trans (by simpa using Nat.pow_le_pow_right (show 0 < g by omega) hj)
  · rw [Nat.cast_pow, ← pow_mul, show e/2*2=e by omega]

lemma seed_value {g e m b : ℕ} (hg : 2 ≤ g) (he : e=8 ∨ e=10 ∨ e=12) (hm : 1 < m)
    (hv' : (T ℤ (m:ℤ)).eval ((g:ℤ)^e-1)+1 = (b:ℤ)^e) : g < b := by
  obtain ⟨V,hv⟩ := realize
  have hx := large_seed hg (show 3 ≤ e by omega)
  have h : V (g^e) m = b^e := by
    have ht := hv _ m hx
    rw [Nat.cast_pow g,hv'] at ht
    exact_mod_cast ht
  have hh := mono_value V hv hx hm
  rw [first_value V hv hx,h] at hh
  exact lt_of_not_ge (fun hc => hh.not_ge (Nat.pow_le_pow_left hc e))

lemma no_second (h : OMA.R_arxiv_1801_04770_R2.H1)
    {g e m b : ℕ} (hg : 3 ≤ g) (he : e=8 ∨ e=10 ∨ e=12)
    (hm : 1 < m) (ho : Odd m) (hgb : g ∣ b) :
    (T ℤ (m:ℤ)).eval ((g:ℤ)^e-1)+1 ≠ (b:ℤ)^e := by
  intro hv'
  have hb := seed_value (by omega : 2 ≤ g) he hm hv'
  obtain ⟨s,hs,hsq⟩ := seed_form (by omega : 2 ≤ g) he
  obtain ⟨i,rfl⟩ := ho
  have hcop : ¬ Nat.Coprime g b := by
    intro hc
    have hd := Nat.dvd_gcd (dvd_refl g) hgb
    rw [hc.gcd_eq_one] at hd
    have := Nat.le_of_dvd (show 0 < (1:ℕ) by decide) hd
    omega
  apply hb.ne
  apply h s e 0 i g b hs he hg (by omega) hcop
  · simp [hsq]
  · rw [hsq]
    push_cast at hv'
    exact hv'

set_option maxHeartbeats 600000 in
theorem necessary (h : OMA.R_arxiv_1801_04770_R2.H1) : H1 ∧ H2 ∧ H3 := by
  refine ⟨?_,?_,?_⟩
  · intro g e p t hg he hp ho _ _ _
    exact no_second h hg he hp.one_lt ho (dvd_mul_right g t)
  · intro g e p hg he hp ho _ _ hdata
    have hj : 1 ≤ e/2 := by omega
    obtain ⟨t,ht,_⟩ := hdata (e/2) hj (by omega)
    have hgt : 1 < p^(e/2) :=
      hp.one_lt.trans_le (by simpa using Nat.pow_le_pow_right hp.pos hj)
    apply no_second h hg he hgt ho.pow (dvd_mul_of_dvd_right (dvd_mul_right g t) p)
    rw [ht,show 2*(e/2)=e by omega]
    simp only [Nat.cast_mul,mul_pow]
  · intro e p q t u he hp hop hq hoq _ _ _ _ hpt hqu
    have ht := seed_value (le_refl 2) he hp.one_lt hpt
    have hu := seed_value (le_refl 2) he hq.one_lt hqu
    obtain ⟨s,hs,hsq⟩ := seed_form (le_refl 2) he
    have hcop : ¬Nat.Coprime (2*t) (2*u) :=
      Nat.Prime.not_coprime_iff_dvd.mpr ⟨2,Nat.prime_two,dvd_mul_right _ _,dvd_mul_right _ _⟩
    have heq : 2*t = 2*u := by
      obtain ⟨i,hi⟩ := hop
      obtain ⟨j,hj⟩ := hoq
      apply h s e i j _ _ hs he ht hu hcop
      · rw [hsq]
        rw [hi] at hpt
        push_cast at hpt
        simpa only [Nat.cast_ofNat,Nat.cast_mul] using hpt
      · rw [hsq]
        rw [hj] at hqu
        push_cast at hqu
        simpa only [Nat.cast_ofNat,Nat.cast_mul] using hqu
    rw [heq] at hpt
    obtain ⟨V,hv⟩ := realize
    have hseed := large_seed (le_refl 2) (show 3 ≤ e by omega)
    apply (mono_value V hv hseed).injective
    have hh : (V (2^e) p : ℤ) = V (2^e) q := by
      rw [hv _ _ hseed,hv _ _ hseed,Nat.cast_pow,Nat.cast_ofNat,hpt,hqu]
    exact_mod_cast hh

theorem characterization : OMA.R_arxiv_1801_04770_R2.H1 ↔ H1 ∧ H2 ∧ H3 :=
  ⟨necessary,fun ⟨h₁,h₂,h₃⟩ => main h₁ h₂ h₃⟩

end OMA.R_arxiv_1801_04770_R2_H1_R2
