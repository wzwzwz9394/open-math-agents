import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @kumagi
/-!
# A nonlinear source for 607 forces at least eight repeated odd primes

The proof first isolates a small finite set of possible values of q+1
after removing powers of two. Below the first repeated odd prime, every
odd prime dividing q+1 must itself pass this test, except for small primes.
No enumeration up to the cutoff is required.

The modular certificates, forced_core and the rank-seven bounds in the next
three namespaces are from @Dolcruz, reduction
Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R2
(commit bb0535af3992b8d0723cc53fa8e0da61a0574a63). The sibling cannot be
imported directly. Two helpers are made public for use below.
-/

namespace Unitary607Modular

theorem power_correct (m a k e : ℕ) (he : e < 2^k) :
    ((Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1 % m) (fun _ prev j => let u := prev (j/2); (u*u*(if j%2=0 then 1 else a)) % m) k e) : ZMod m) = (a : ZMod m)^e := by
  induction k generalizing e with
  | zero =>
    have h : e = 0 := by simpa using he
    simp [h]
  | succ k ih =>
    have half : e/2 < 2^k := by rw [pow_succ] at he; omega
    have tail := ih (e/2) half
    by_cases parity : e%2 = 0
    · have de : e/2*2=e := by omega
      simp only [parity, if_true, mul_one, ZMod.natCast_mod, Nat.cast_mul, tail]
      rw [← pow_two, ← pow_mul, de]
    · have de : e/2*2+1=e := by omega
      simp only [parity, if_false, ZMod.natCast_mod, Nat.cast_mul, tail]
      rw [← pow_two, ← pow_mul, ← pow_succ, de]

theorem power_cert {m a k e v : ℕ} (hk : e < 2^k) (hv : (Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1 % m) (fun _ prev j => let u := prev (j/2); (u*u*(if j%2=0 then 1 else a)) % m) k e) = v) :
    (a : ZMod m)^e = (v : ZMod m) := by
  rw [← power_correct m a k e hk, hv]

end Unitary607Modular

namespace Unitary607Primes
open Unitary607Modular

private lemma powerNe {m a k e v : ℕ} (hk : e < 2^k) (hv : (Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1 % m) (fun _ prev j => let u := prev (j/2); (u*u*(if j%2=0 then 1 else a)) % m) k e) = v)
    (hn : (v : ZMod m) ≠ 1) : (a : ZMod m)^e ≠ 1 := by
  rwa [power_cert hk hv]

private lemma lucasList {p a : ℕ} (fs : List (ℕ × ℕ))
    (hprod : (fs.map (fun f => f.1 ^ f.2)).prod = p - 1)
    (hp : ∀ f ∈ fs, Nat.Prime f.1) (ha : (a : ZMod p) ^ (p - 1) = 1)
    (hb : ∀ f ∈ fs, (a : ZMod p) ^ ((p - 1) / f.1) ≠ 1) : p.Prime := by
  apply lucas_primality p (a : ZMod p) ha
  intro q hq hd
  rw [← hprod] at hd
  obtain ⟨v, hv, hd⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hv
  have eq := (Nat.prime_dvd_prime_iff_eq hq (hp f hf)).mp (hq.dvd_of_dvd_pow hd)
  simpa only [eq] using hb f hf

set_option maxRecDepth 2048 in
theorem prime_4365089 : Nat.Prime 4365089 := by
  apply lucasList (a := 12) [(2, 5), (7, 1), (13, 1), (1499, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
  · exact power_cert (k := 23) (v := 1) (by decide) (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact powerNe (k := 22) (v := 4365088) (by decide) (by decide) (by decide)
    · exact powerNe (k := 20) (v := 3245190) (by decide) (by decide) (by decide)
    · exact powerNe (k := 19) (v := 3424054) (by decide) (by decide) (by decide)
    · exact powerNe (k := 12) (v := 1846338) (by decide) (by decide) (by decide)

set_option maxRecDepth 2048 in
theorem prime_58689313 : Nat.Prime 58689313 := by
  apply lucasList (a := 5) [(2, 5), (3, 1), (11, 1), (149, 1), (373, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
  · exact power_cert (k := 26) (v := 1) (by decide) (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact powerNe (k := 25) (v := 58689312) (by decide) (by decide) (by decide)
    · exact powerNe (k := 25) (v := 23337514) (by decide) (by decide) (by decide)
    · exact powerNe (k := 23) (v := 39767792) (by decide) (by decide) (by decide)
    · exact powerNe (k := 19) (v := 31803265) (by decide) (by decide) (by decide)
    · exact powerNe (k := 18) (v := 29040885) (by decide) (by decide) (by decide)

set_option maxRecDepth 2048 in
theorem prime_41609 : Nat.Prime 41609 := by
  apply lucasList (a := 3) [(2, 3), (7, 1), (743, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
  · exact power_cert (k := 16) (v := 1) (by decide) (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact powerNe (k := 15) (v := 41608) (by decide) (by decide) (by decide)
    · exact powerNe (k := 13) (v := 29716) (by decide) (by decide) (by decide)
    · exact powerNe (k := 6) (v := 3173) (by decide) (by decide) (by decide)

set_option maxRecDepth 2048 in
theorem prime_332873 : Nat.Prime 332873 := by
  apply lucasList (a := 3) [(2, 3), (41609, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact by norm_num1
    · exact prime_41609
  · exact power_cert (k := 19) (v := 1) (by decide) (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact powerNe (k := 18) (v := 332872) (by decide) (by decide) (by decide)
    · exact powerNe (k := 4) (v := 6561) (by decide) (by decide) (by decide)

set_option maxRecDepth 2048 in
theorem prime_6657461 : Nat.Prime 6657461 := by
  apply lucasList (a := 2) [(2, 2), (5, 1), (332873, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact by norm_num1
    · exact by norm_num1
    · exact prime_332873
  · exact power_cert (k := 23) (v := 1) (by decide) (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact powerNe (k := 22) (v := 6657460) (by decide) (by decide) (by decide)
    · exact powerNe (k := 21) (v := 5465752) (by decide) (by decide) (by decide)
    · exact powerNe (k := 5) (v := 1048576) (by decide) (by decide) (by decide)

set_option maxRecDepth 2048 in
theorem prime_33766642193 : Nat.Prime 33766642193 := by
  apply lucasList (a := 3) [(2, 4), (317, 1), (6657461, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact by norm_num1
    · exact by norm_num1
    · exact prime_6657461
  · exact power_cert (k := 35) (v := 1) (by decide) (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact powerNe (k := 34) (v := 33766642192) (by decide) (by decide) (by decide)
    · exact powerNe (k := 27) (v := 11945255704) (by decide) (by decide) (by decide)
    · exact powerNe (k := 13) (v := 2318798926) (by decide) (by decide) (by decide)

set_option maxRecDepth 2048 in
theorem prime_38899171806337 : Nat.Prime 38899171806337 := by
  apply lucasList (a := 5) [(2, 7), (3, 2), (33766642193, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact by norm_num1
    · exact by norm_num1
    · exact prime_33766642193
  · exact power_cert (k := 46) (v := 1) (by decide) (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact powerNe (k := 45) (v := 38899171806336) (by decide) (by decide) (by decide)
    · exact powerNe (k := 44) (v := 38299027378165) (by decide) (by decide) (by decide)
    · exact powerNe (k := 11) (v := 2226109530862) (by decide) (by decide) (by decide)

set_option maxRecDepth 2048 in
theorem prime_16693 : Nat.Prime 16693 := by
  apply lucasList (a := 2) [(2, 2), (3, 1), (13, 1), (107, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
  · exact power_cert (k := 15) (v := 1) (by decide) (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact powerNe (k := 14) (v := 16692) (by decide) (by decide) (by decide)
    · exact powerNe (k := 13) (v := 5153) (by decide) (by decide) (by decide)
    · exact powerNe (k := 11) (v := 4956) (by decide) (by decide) (by decide)
    · exact powerNe (k := 8) (v := 3504) (by decide) (by decide) (by decide)

set_option maxRecDepth 2048 in
theorem prime_29416339 : Nat.Prime 29416339 := by
  apply lucasList (a := 3) [(2, 1), (3, 3), (7, 1), (59, 1), (1319, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
  · exact power_cert (k := 25) (v := 1) (by decide) (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact powerNe (k := 24) (v := 29416338) (by decide) (by decide) (by decide)
    · exact powerNe (k := 24) (v := 5047549) (by decide) (by decide) (by decide)
    · exact powerNe (k := 23) (v := 25346929) (by decide) (by decide) (by decide)
    · exact powerNe (k := 19) (v := 20660007) (by decide) (by decide) (by decide)
    · exact powerNe (k := 15) (v := 6582334) (by decide) (by decide) (by decide)

set_option maxRecDepth 2048 in
theorem prime_731762088686190817 : Nat.Prime 731762088686190817 := by
  apply lucasList (a := 5) [(2, 5), (3, 1), (19, 2), (43, 1), (16693, 1), (29416339, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
    · exact prime_16693
    · exact prime_29416339
  · exact power_cert (k := 60) (v := 1) (by decide) (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact powerNe (k := 59) (v := 731762088686190816) (by decide) (by decide) (by decide)
    · exact powerNe (k := 58) (v := 394381745381099409) (by decide) (by decide) (by decide)
    · exact powerNe (k := 56) (v := 447748476139752048) (by decide) (by decide) (by decide)
    · exact powerNe (k := 54) (v := 241165761140313619) (by decide) (by decide) (by decide)
    · exact powerNe (k := 46) (v := 266737596360658362) (by decide) (by decide) (by decide)
    · exact powerNe (k := 35) (v := 687603439277763110) (by decide) (by decide) (by decide)

set_option maxRecDepth 2048 in
theorem prime_44381 : Nat.Prime 44381 := by
  apply lucasList (a := 2) [(2, 2), (5, 1), (7, 1), (317, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
  · exact power_cert (k := 16) (v := 1) (by decide) (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact powerNe (k := 15) (v := 44380) (by decide) (by decide) (by decide)
    · exact powerNe (k := 14) (v := 32719) (by decide) (by decide) (by decide)
    · exact powerNe (k := 13) (v := 18875) (by decide) (by decide) (by decide)
    · exact powerNe (k := 8) (v := 23094) (by decide) (by decide) (by decide)

set_option maxRecDepth 2048 in
theorem prime_30241 : Nat.Prime 30241 := by
  apply lucasList (a := 11) [(2, 5), (3, 3), (5, 1), (7, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
  · exact power_cert (k := 15) (v := 1) (by decide) (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact powerNe (k := 14) (v := 30240) (by decide) (by decide) (by decide)
    · exact powerNe (k := 14) (v := 14577) (by decide) (by decide) (by decide)
    · exact powerNe (k := 13) (v := 23228) (by decide) (by decide) (by decide)
    · exact powerNe (k := 13) (v := 7180) (by decide) (by decide) (by decide)

set_option maxRecDepth 2048 in
theorem prime_54667 : Nat.Prime 54667 := by
  apply lucasList (a := 2) [(2, 1), (3, 2), (3037, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
  · exact power_cert (k := 16) (v := 1) (by decide) (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact powerNe (k := 15) (v := 54666) (by decide) (by decide) (by decide)
    · exact powerNe (k := 15) (v := 29388) (by decide) (by decide) (by decide)
    · exact powerNe (k := 5) (v := 43476) (by decide) (by decide) (by decide)

set_option maxRecDepth 2048 in
theorem prime_24307900219 : Nat.Prime 24307900219 := by
  apply lucasList (a := 2) [(2, 1), (3, 2), (7, 1), (3529, 1), (54667, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
    · exact prime_54667
  · exact power_cert (k := 35) (v := 1) (by decide) (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact powerNe (k := 34) (v := 24307900218) (by decide) (by decide) (by decide)
    · exact powerNe (k := 33) (v := 21638608365) (by decide) (by decide) (by decide)
    · exact powerNe (k := 32) (v := 5842687025) (by decide) (by decide) (by decide)
    · exact powerNe (k := 23) (v := 21300649624) (by decide) (by decide) (by decide)
    · exact powerNe (k := 19) (v := 7911318506) (by decide) (by decide) (by decide)

set_option maxRecDepth 2048 in
theorem prime_7350952105227791 : Nat.Prime 7350952105227791 := by
  apply lucasList (a := 11) [(2, 1), (5, 1), (30241, 1), (24307900219, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact by norm_num1
    · exact by norm_num1
    · exact prime_30241
    · exact prime_24307900219
  · exact power_cert (k := 53) (v := 1) (by decide) (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact powerNe (k := 52) (v := 7350952105227790) (by decide) (by decide) (by decide)
    · exact powerNe (k := 51) (v := 4631632131998807) (by decide) (by decide) (by decide)
    · exact powerNe (k := 38) (v := 3621573997494858) (by decide) (by decide) (by decide)
    · exact powerNe (k := 19) (v := 1887271986809100) (by decide) (by decide) (by decide)

set_option maxRecDepth 2048 in
theorem prime_9787278161463437771131 : Nat.Prime 9787278161463437771131 := by
  apply lucasList (a := 2) [(2, 1), (3, 1), (5, 1), (44381, 1), (7350952105227791, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
    · exact prime_44381
    · exact prime_7350952105227791
  · exact power_cert (k := 74) (v := 1) (by decide) (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact powerNe (k := 73) (v := 9787278161463437771130) (by decide) (by decide) (by decide)
    · exact powerNe (k := 72) (v := 9725262316357771899382) (by decide) (by decide) (by decide)
    · exact powerNe (k := 71) (v := 3317387640750424759661) (by decide) (by decide) (by decide)
    · exact powerNe (k := 58) (v := 4163735448835930941922) (by decide) (by decide) (by decide)
    · exact powerNe (k := 21) (v := 5742457580922582525062) (by decide) (by decide) (by decide)

set_option maxRecDepth 2048 in
theorem prime_7941317009635833532183463618657 : Nat.Prime 7941317009635833532183463618657 := by
  apply lucasList (a := 3) [(2, 5), (13, 1), (17, 3), (397, 1), (9787278161463437771131, 1)] (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
    · exact by norm_num1
    · exact prime_9787278161463437771131
  · exact power_cert (k := 103) (v := 1) (by decide) (by decide)
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact powerNe (k := 102) (v := 7941317009635833532183463618656) (by decide) (by decide) (by decide)
    · exact powerNe (k := 99) (v := 2554167162942393254008701975445) (by decide) (by decide) (by decide)
    · exact powerNe (k := 99) (v := 6508361334388030586763525982619) (by decide) (by decide) (by decide)
    · exact powerNe (k := 95) (v := 7777093174265078693054091297358) (by decide) (by decide) (by decide)
    · exact powerNe (k := 30) (v := 7326334177483092772197037723302) (by decide) (by decide) (by decide)

end Unitary607Primes

/- Repeated prime divisors forced by the 607 branch of Erdős 1052. -/
namespace Unitary607Support

open Unitary607Primes

lemma component {n p d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hd : d.Coprime 2)
    (h : d ∣ p ^ n.factorization p + 1) : d ∣ n := by
  apply hd.dvd_of_dvd_mul_left
  rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
  apply Dvd.dvd.trans _ (Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp,hpn,hn.2.ne'⟩))
  simpa only [Nat.add_comm 1] using h

lemma collide {n p q d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors) (hpq : p ≠ q)
    (hd : d.Coprime 2) (h1 : d ∣ 1+p^n.factorization p)
    (h2 : d ∣ 1+q^n.factorization q) : d^2 ∣ n := by
  apply (hd.pow_left 2).dvd_of_dvd_mul_left
  rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn, ← Finset.mul_prod_erase _ _ hp,
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hpq,hq⟩), ← mul_assoc, pow_two]
  exact (mul_dvd_mul h1 h2).mul_right _

private lemma seed {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hF : 65537^2 ∣ n)
    (he : n.factorization 65537 % 32 = 16) {d : ℕ} (hd : d.Coprime 2)
    (hf : d ∣ 65537^16+1) : d ∣ n := by
  have hpn := (dvd_pow_self 65537 (by decide : 2 ≠ 0)).trans hF
  apply component hn (by norm_num : Nat.Prime 65537) hpn hd
  let k := n.factorization 65537 / 32
  have e : n.factorization 65537 = 16*(2*k+1) := by dsimp [k]; omega
  have hodd : Odd (2*k+1) := ⟨k,rfl⟩
  apply hf.trans
  rw [e, pow_mul]
  simpa only [one_pow] using hodd.nat_add_dvd_pow_add_pow (65537^16) 1

theorem forced_core {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hpoint : ∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z)
    (hW : ∏ z ∈ S, (fun (k z : ℕ) => ((z : ℚ)+1)/((z : ℚ)-2-k)) S.card z ≤ 2101/2097)
    (h5 : 5 ∣ n) (h19 : 19 ∣ n) (h23 : ¬ 23 ∣ n) (h131 : ¬ 131 ∣ n)
    (hF : 65537^2 ∣ n) (he : n.factorization 65537 % 32 = 16) (h4365 : 4365089 ∈ S) :
    ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ) ⊆ S := by
  have not_sq (q : ℕ) (hq : q.Prime) (h2 : q ≠ 2) (hlt : q < 128) : ¬ q^2 ∣ n := by
    intro sq
    exact (Nat.not_le_of_gt hlt) (hpoint q ((hs q).mpr ⟨hq,h2,sq⟩)).1
  have simple {p : ℕ} (hp : p.Prime) (hd : p ∣ n) (h2 : p ≠ 2)
      (hx : p ∉ S) : n.factorization p = 1 := by
    have hpos := hp.factorization_pos_of_dvd hn.2.ne' hd
    have hn2 : ¬ 2 ≤ n.factorization p := fun h =>
      hx ((hs p).mpr ⟨hp,h2,(hp.pow_dvd_iff_le_factorization hn.2.ne').mpr h⟩)
    omega
  have e5 := simple Nat.prime_five h5 (by decide) (fun h => by have := (hpoint 5 h).1; omega)
  have e19 := simple (by decide : Nat.Prime 19) h19 (by decide)
    (fun h => by have := (hpoint 19 h).1; omega)
  have f0 : 65537 ∈ S := (hs _).mpr ⟨by norm_num,by decide,hF⟩
  have n1 : 58689313 ∣ n := seed hn hF he (by decide) (by decide)
  have n2 : 38899171806337 ∣ n := seed hn hF he (by decide) (by decide)
  have n3 : 731762088686190817 ∣ n := seed hn hF he (by decide) (by decide)
  have n4 : 7941317009635833532183463618657 ∣ n := seed hn hF he (by decide) (by decide)
  have f2 : 38899171806337 ∈ S := by
    by_contra h
    have e := simple prime_38899171806337 n2 (by decide) h
    exact h23 (component hn prime_38899171806337 n2 (by decide) (by rw [e]; decide))
  have f3 : 731762088686190817 ∈ S := by
    by_contra h
    have e := simple prime_731762088686190817 n3 (by decide) h
    exact h131 (component hn prime_731762088686190817 n3 (by decide) (by rw [e]; decide))
  have f4 : 7941317009635833532183463618657 ∈ S := by
    by_contra h
    have e := simple prime_7941317009635833532183463618657 n4 (by decide) h
    apply not_sq 3 Nat.prime_three (by decide) (by decide)
    exact collide hn (Nat.mem_primeFactors.mpr ⟨Nat.prime_five,h5,hn.2.ne'⟩)
      (Nat.mem_primeFactors.mpr ⟨prime_7941317009635833532183463618657,n4,hn.2.ne'⟩)
      (by decide) (by decide) (by rw [e5]; decide) (by rw [e]; decide)
  have f1 : 58689313 ∈ S := by
    by_contra h
    have e := simple prime_58689313 n1 (by decide) h
    have d : 4339 ∣ n := component hn prime_58689313 n1 (by decide) (by rw [e]; decide)
    have f : 4339 ∈ S := by
      by_contra h4339
      have e4339 := simple (by norm_num : Nat.Prime 4339) d (by decide) h4339
      apply not_sq 5 Nat.prime_five (by decide) (by decide)
      exact collide hn (Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 19),h19,hn.2.ne'⟩)
        (Nat.mem_primeFactors.mpr ⟨(by norm_num : Nat.Prime 4339),d,hn.2.ne'⟩)
        (by decide) (by decide) (by rw [e19]; decide) (by rw [e4339]; decide)
    let T : Finset ℕ := {4339,65537,4365089,38899171806337,731762088686190817,
      7941317009635833532183463618657}
    have sub : T ⊆ S := by
      simp only [T, Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨f,f0,h4365,f2,f3,f4⟩
    have count := Finset.card_le_card sub
    have six : 6 ≤ S.card := by simpa only [show T.card = 6 by decide] using count
    have pos (z : ℕ) (hz : z ∈ S) : 0 < (z : ℚ)-2-S.card := by
      have hz' : (S.card : ℚ)+3 ≤ z := by exact_mod_cast (hpoint z hz).2
      linarith
    have low (z : ℕ) (hz : z ∈ S) : 1 ≤ (fun (k z : ℕ) => ((z : ℚ)+1)/((z : ℚ)-2-k)) S.card z := by
      change 1 ≤ ((z : ℚ)+1)/((z : ℚ)-2-S.card)
      rw [le_div_iff₀ (pos z hz)]
      have : 0 ≤ (S.card : ℚ) := Nat.cast_nonneg _
      linarith
    have ss : ({4339} : Finset ℕ) ⊆ S := Finset.singleton_subset_iff.mpr f
    have mono := Finset.prod_le_prod_of_subset_of_one_le (f := (fun (k z : ℕ) => ((z : ℚ)+1)/((z : ℚ)-2-k)) S.card) ss
      (fun z hz => zero_le_one.trans (low z (ss hz)))
      (fun z hz _ => low z hz)
    have bound : (fun (k z : ℕ) => ((z : ℚ)+1)/((z : ℚ)-2-k)) S.card 4339 ≤ 2101/2097 := by simpa using mono.trans hW
    have bound := (div_le_iff₀ (pos 4339 f)).mp bound
    have six' : (6 : ℚ) ≤ S.card := by exact_mod_cast six
    norm_num at bound
    linarith
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
  exact ⟨f0,h4365,f1,f2,f3,f4⟩

theorem another {S : Finset ℕ} (hc : ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ) ⊆ S)
    (hY : (5001/5000 : ℚ) < ∏ z ∈ S, (1+5/(z : ℚ))) :
    (∃ z ∈ S, z ∉ ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ)) ∧ 7 ≤ S.card := by
  classical
  have hi : ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ) ≠ S := by
    rintro rfl
    have h : (∏ z ∈ ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ), (1+5/(z : ℚ))) ≤ (5001/5000 : ℚ) := by
      norm_num [Finset.prod_insert]
    exact (not_lt_of_ge h) hY
  have inc : ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ) ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hc,hi⟩
  obtain ⟨z,hz,hout⟩ := Finset.exists_of_ssubset inc
  refine ⟨⟨z,hz,hout⟩,?_⟩
  have cnt := Finset.card_lt_card inc
  have six : ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ).card = 6 := by decide
  omega

end Unitary607Support

namespace Unitary607Support

theorem seven_set {S : Finset ℕ} {q : ℕ} (hc : ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ) ⊆ S) (hk : S.card = 7)
    (hq : q ∈ S) (hn : q ∉ ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ)) : S = insert q ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ) := by
  have hsub : insert q ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ) ⊆ S := Finset.insert_subset hq hc
  have c : ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ).card = 6 := by decide
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_insert_of_notMem hn,c,hk])).symm

theorem seven_interval {q : ℕ} (hn : q ∉ ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ)) (hpos : 128 ≤ q)
    (hW : ∏ z ∈ insert q ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ), (fun (k z : ℕ) => ((z : ℚ)+1)/((z : ℚ)-2-k)) 7 z ≤ 2101/2097)
    (hY : (5001/5000 : ℚ) < ∏ z ∈ insert q ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ), (1+5/(z : ℚ))) :
    5717 ≤ q ∧ q < 40828 := by
  rw [Finset.prod_insert hn] at hW hY
  have hd : 0 < (q : ℚ)-2-7 := by
    have : (128 : ℚ) ≤ q := by exact_mod_cast hpos
    linarith
  have hq : 0 < (q : ℚ) := by linarith
  change ((q : ℚ)+1)/((q : ℚ)-2-7) * _ ≤ _ at hW
  rw [div_mul_eq_mul_div, div_le_iff₀ hd] at hW
  rw [show 1+5/(q : ℚ) = ((q : ℚ)+5)/(q : ℚ) by field_simp,
    div_mul_eq_mul_div, lt_div_iff₀ hq] at hY
  norm_num [Finset.prod_insert] at hW hY
  constructor
  · by_contra! h
    have hq' : (q : ℚ) ≤ 5716 := by exact_mod_cast (show q ≤ 5716 by omega)
    linarith
  · by_contra! h
    have hq' : (40828 : ℚ) ≤ q := by exact_mod_cast h
    linarith

end Unitary607Support

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
open Unitary607Support

-- A finite set closed under squarefree products up to the cutoff.
set_option maxHeartbeats 1000000 in
lemma extend_part :
    ∀ p ∈ ([31,223,607,3967,7933,8191,16381,19423,37633] : List ℕ), ∀ t ∈ ([1,31,223,607,3967,6913,7933,8191,16381,18817,19423] : List ℕ),
      p*t ≤ 20414 → ¬ p ∣ t → p*t ∈ ([1,31,223,607,3967,6913,7933,8191,16381,18817,19423] : List ℕ) := by
  decide +kernel

lemma odd_parts {d : ℕ} (hd : 0 < d) (hlim : d ≤ 20414)
    (hf : ∀ p : ℕ, p.Prime → p ∣ d →
      p ∈ ([31,223,607,3967,7933,8191,16381,19423,37633] : List ℕ) ∧ ¬ p^2 ∣ d) :
    d ∈ ([1,31,223,607,3967,6913,7933,8191,16381,18817,19423] : List ℕ) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases h1 : d = 1
    · subst d; decide
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd h1
    obtain ⟨hl,hs⟩ := hf p hp hpd
    obtain ⟨t,rfl⟩ := hpd
    have ht := Nat.pos_of_mul_pos_left hd
    have hlt : t < p*t := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt ht
    have ht' := ih t hlt ht (by omega) (by
      intro r hr hrt
      obtain ⟨hl',hs'⟩ := hf r hr (hrt.trans (dvd_mul_left t p))
      exact ⟨hl',fun h => hs' (h.trans (dvd_mul_left t p))⟩)
    exact extend_part p hl t ht' hlim fun h => hs (by rw [pow_two]; exact mul_dvd_mul_left p h)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
lemma possible_successors :
    ∀ d ∈ ([1,31,223,607,3967,6913,7933,8191,16381,18817,19423] : List ℕ), ∀ k ∈ List.range 16,
      let q := 2^k * d - 1
      2100 ≤ q → q < 40828 → Nat.gcd q (Nat.factorial 202) = 1 → q ∈ ([31,223,607,3967,7933,8191,16381,19423,37633] : List ℕ) := by
  decide +kernel

lemma simple_exp {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2)
    (hd : p ∣ n) (h : p ∉ S) : n.factorization p = 1 := by
  have hpos := hp.factorization_pos_of_dvd hn.2.ne' hd
  have hl : ¬ 2 ≤ n.factorization p := fun e =>
    h ((hS p).mpr ⟨hp,h2,(hp.pow_dvd_iff_le_factorization hn.2.ne').mpr e⟩)
  omega

lemma linear {p e : ℕ} (ho : Odd e) : p+1 ∣ p^e+1 := by
  simpa only [one_pow] using ho.nat_add_dvd_pow_add_pow p 1

/-- The core primes 5,19,223,607 already account for the entire supply of
3,5,7,19 respectively in the unitary product. -/
lemma spent {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (big : ∀ z ∈ S, 3676 ≤ z)
    {q : ℕ} (hq : q.Prime) (hd : q ∣ n) (hlo : 2100 ≤ q)
    (ho : Odd (n.factorization q)) {r p : ℕ} (hr : r.Prime) (hr2 : r ≠ 2)
    (hrl : r < 3676) (hp : p.Prime) (hp2 : p ≠ 2) (hpl : p < 2100)
    (hpn : p ∣ n) (hrp : r ∣ p+1) : ¬ r ∣ q+1 := by
  intro hrq
  have ep := simple_exp hn hS hp hp2 hpn (fun h => by have := big p h; omega)
  have hc : r.Coprime 2 := hr.coprime_iff_not_dvd.mpr
    (fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h))
  have sq := collide hn (Nat.mem_primeFactors.mpr ⟨hp,hpn,hn.2.ne'⟩)
    (Nat.mem_primeFactors.mpr ⟨hq,hd,hn.2.ne'⟩) (by omega) hc
    (by rw [ep,pow_one,add_comm]; exact hrp)
    (by rw [add_comm]; exact hrq.trans (linear ho))
  exact (not_le.mpr hrl) (big r ((hS r).mpr ⟨hr,hr2,sq⟩))

/-- Descend through q+1 until a repeated prime or a core prime is reached.
The input q itself may be repeated, as long as its exponent is odd. -/
theorem descend {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (big : ∀ z ∈ S, 3676 ≤ z)
    (h5 : 5 ∣ n) (h19 : 19 ∣ n) (h223 : 223 ∣ n) (h607 : 607 ∣ n)
    (small : ∀ r : ℕ, r.Prime → r ∣ n → r < 2100 →
      r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ r = 607)
    (q : ℕ) (hq : q.Prime) (hd : q ∣ n) (hlo : 2100 ≤ q) (hhi : q < 40828)
    (ho : Odd (n.factorization q)) (gap : ∀ z ∈ S, q+1 < 2*z) :
    q ∈ ([31,223,607,3967,7933,8191,16381,19423,37633] : List ℕ) := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    obtain ⟨k,d,hod,eq⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.succ_ne_zero q)
    change q+1 = 2^k*d at eq
    have hd0 : 0 < d := by exact Nat.pos_of_mul_pos_left (by omega : 0 < 2^k*d)
    have hk : 1 ≤ k := by
      by_contra! h
      rw [show k = 0 by omega,pow_zero,one_mul] at eq
      have := hq.eq_two_or_odd
      obtain ⟨t,ht⟩ := hod
      omega
    have le := Nat.mul_le_mul_right d (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
    have hk' : k < 16 := by
      by_contra! hk'
      have h := Nat.pow_le_pow_right (by decide : 0 < 2) hk'
      have := Nat.mul_le_mul_left (2^k) (show 1 ≤ d from hd0)
      norm_num at h
      omega
    have hdn : d ∣ n := by
      apply component hn hq hd (Nat.coprime_two_right.mpr hod)
      exact dvd_trans (show d ∣ q+1 by rw [eq]; exact dvd_mul_left _ _) (linear ho)
    have hpart := odd_parts hd0 (by norm_num at le; omega) (by
      intro r hr hrd
      have hr2 : r ≠ 2 := by
        intro he
        subst r
        obtain ⟨t,ht⟩ := hod
        omega
      have hrn := hrd.trans hdn
      have hrel := Nat.le_of_dvd hd0 hrd
      have hlt : r < q := by norm_num at le; omega
      have hout : r ∉ S := fun h => by have := gap r h; norm_num at le; omega
      refine ⟨?_, fun h => hout ((hS r).mpr ⟨hr,hr2,h.trans hdn⟩)⟩
      by_cases hsmall : r < 2100
      · have hrq := hrd.trans (show d ∣ q+1 by rw [eq]; exact dvd_mul_left _ _)
        have hban {p : ℕ} := spent (p := p) hn hS big hq hd hlo ho hr hr2 (by omega)
        rcases small r hr hrn hsmall with h | h | h | h | h | h | h | h <;> subst r
        · contradiction
        · exact (hban (by norm_num : Nat.Prime 5) (by decide) (by decide) h5 (by decide) hrq).elim
        · exact (hban (by norm_num : Nat.Prime 19) (by decide) (by decide) h19 (by decide) hrq).elim
        · exact (hban (by norm_num : Nat.Prime 223) (by decide) (by decide) h223 (by decide) hrq).elim
        · exact (hban (by norm_num : Nat.Prime 607) (by decide) (by decide) h607 (by decide) hrq).elim
        all_goals decide
      have hexp := simple_exp hn hS hr hr2 hrn hout
      exact ih r hlt hr hrn (by omega) (by omega) (by rw [hexp]; decide)
        (fun z hz => by have := gap z hz; omega))
    have he : 2^k * d - 1 = q := by omega
    have hs := possible_successors d hpart k (List.mem_range.mpr hk')
    dsimp only at hs
    rw [show 2^k * d - 1 = q by exact he] at hs
    apply hs hlo hhi
    apply hq.coprime_iff_not_dvd.mpr
    intro h
    have := (hq.dvd_factorial).mp h
    omega

lemma mod_eq {a e : ℕ} (h : a^e % 607 = 1) : (a : ZMod 607)^e = 1 := by
  rw [← Nat.cast_pow, ← ZMod.natCast_mod, h, Nat.cast_one]

lemma mod_ne {a e : ℕ} (h : a^(2*e) % 607 ≠ 1) : ((a : ZMod 607)^2)^e ≠ 1 := by
  rw [← pow_mul, ← Nat.cast_pow]
  intro he
  let _ : Fact (1 < (607 : ℕ)) := ⟨by decide⟩
  have := congrArg ZMod.val he
  rw [ZMod.val_natCast, ZMod.val_one] at this
  exact h this

lemma transfer {p e k r : ℕ} (he : Odd e) (hk : k ∣ e) (hr : r ∣ p^k+1) :
    r ∣ p^e+1 := by
  obtain ⟨b,rfl⟩ := hk
  rw [pow_mul]
  exact hr.trans (linear (Nat.odd_mul.mp he).2)

lemma large_order {w e k l : ℕ} (hp : k.Prime)
    (ho : orderOf ((w : ZMod 607)^2) ∣ k*l)
    (hd : orderOf ((w : ZMod 607)^2) ∣ e)
    (hne : ((w : ZMod 607)^2)^l ≠ 1) : k ∣ e := by
  by_contra h
  have hc := hp.coprime_iff_not_dvd.mpr (show ¬ k ∣ orderOf ((w : ZMod 607)^2)
    from fun h' => h (h'.trans hd))
  exact hne (orderOf_dvd_iff_pow_eq_one.mp (hc.symm.dvd_of_dvd_mul_left ho))

lemma obstruction {w e : ℕ} (h : w^303 % 607 = 1) (hd : 607 ∣ w^e + 1) : False := by
  have h0 := mod_eq h
  have hneg := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hneg
  have heq : (w : ZMod 607)^e = -1 := eq_neg_of_add_eq_zero_left hneg
  have hx := congrArg (fun z : ZMod 607 => z^303) heq
  rw [← pow_mul, mul_comm, pow_mul, h0, one_pow, Odd.neg_one_pow (by decide : Odd 303)] at hx
  exact absurd hx (by decide)

/-- The only small nonlinear source without a repeated prime at most
half its successor is 7933, which forces a second repeated prime. -/
theorem small_source {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (big : ∀ z ∈ S, 3676 ≤ z)
    (h5 : 5 ∣ n) (h19 : 19 ∣ n) (h223 : 223 ∣ n) (h607 : 607 ∣ n)
    (small : ∀ r : ℕ, r.Prime → r ∣ n → r < 2100 →
      r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ r = 607)
    {w : ℕ} (hw : w ∈ S) (h607w : 607 ∣ w ^ n.factorization w + 1) (ho : Odd (n.factorization w)) (hlin : ¬ 607 ∣ w+1)
    (h₁ : orderOf ((w : ZMod 607)^2) ∣ 303)
    (h₂ : orderOf ((w : ZMod 607)^2) ∣ n.factorization w)
    (hi : w < 40828) (gap : ∀ z ∈ S, w+1 < 2*z) :
    w = 7933 ∧ 197759 ∈ S := by
  obtain ⟨hp,_,hsq⟩ := (hS w).mp hw
  have hd := (dvd_pow_self w (by decide : 2 ≠ 0)).trans hsq
  have hlo := big w hw
  have cand := descend hn hS big h5 h19 h223 h607 small w hp hd (by omega) hi ho gap
  have hk : w = 3967 ∨ w = 7933 ∨ w = 8191 ∨ w = 16381 := by
    clear * - cand hlo hlin
    simp at cand
    omega
  rcases hk with rfl | rfl | rfl | rfl
  · exact (obstruction (w := 3967) (by decide +kernel) h607w).elim
  · have h101 := large_order (w := 7933) (k := 101) (l := 3) (by decide) h₁ h₂ (mod_ne (by decide +kernel))
    have hq : 197759 ∣ n := component hn hp hd (by decide)
      (transfer ho h101 (by decide +kernel))
    refine ⟨rfl, ?_⟩
    by_contra hs
    have hprime : Nat.Prime 197759 := by norm_num
    have e := simple_exp hn hS hprime (by decide) hq hs
    have hbad : 103 ∣ n := component hn hprime hq (by decide) (by rw [e]; decide)
    have := small 103 (by decide) hbad (by decide)
    exact absurd this (by decide)
  · have h3 := large_order (w := 8191) (k := 3) (l := 101) (by decide) h₁ h₂ (mod_ne (by decide +kernel))
    have hbad : 193 ∣ n := component hn hp hd (by decide)
      (transfer ho h3 (by decide +kernel))
    have := small 193 (by norm_num) hbad (by decide)
    exact absurd this (by decide)
  · have h101 := large_order (w := 16381) (k := 101) (l := 3) (by decide) h₁ h₂ (mod_ne (by decide +kernel))
    have hq : 5657 ∣ n := component hn hp hd (by decide)
      (transfer ho h101 (by decide +kernel))
    have hprime : Nat.Prime 5657 := by norm_num
    have e := simple_exp hn hS hprime (by decide) hq (fun h => by have := gap 5657 h; exact absurd this (by decide))
    have hbad : 23 ∣ n := component hn hprime hq (by decide) (by rw [e]; decide)
    have := small 23 (by decide) hbad (by decide)
    exact absurd this (by decide)


lemma outside {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (small : ∀ r : ℕ, r.Prime → r ∣ n → r < 2100 →
      r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ r = 607)
    {w : ℕ} (hw : w ∈ S) (hne : w ≠ 65537) (hne' : w ≠ 4365089)
    (hd : 607 ∣ w ^ n.factorization w + 1) (ho : Odd (n.factorization w)) (h3 : w%3 = 1) :
    w ∉ ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ) := by
  have hw' := (hS w).mp hw
  have hwd := (dvd_pow_self w (by decide : 2 ≠ 0)).trans hw'.2.2
  intro h
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · contradiction
  · contradiction
  · exact obstruction (w := 58689313) (by decide +kernel) hd
  · exact obstruction (w := 38899171806337) (by decide +kernel) hd
  · have d : 131 ∣ n := component hn hw'.1 hwd (by decide)
      ((show 131 ∣ 731762088686190817 + 1 by decide).trans (linear ho))
    exact absurd (small 131 (by norm_num) d (by decide)) (by decide)
  · exact absurd h3 (by decide)

/-- Rank seven is impossible for a nonlinear source. -/
theorem eight {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (big : ∀ z ∈ S, 3676 ≤ z)
    (h5 : 5 ∣ n) (h19 : 19 ∣ n) (h223 : 223 ∣ n) (h607 : 607 ∣ n)
    (small : ∀ r : ℕ, r.Prime → r ∣ n → r < 2100 →
      r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ r = 607)
    (hc : ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ) ⊆ S)
    (hW : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hY : 5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)))
    {w : ℕ} (hw : w ∈ S) (hout : w ∉ ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ))
    (h607w : 607 ∣ w ^ n.factorization w + 1) (ho : Odd (n.factorization w))
    (hlin : ¬ 607 ∣ w+1) (h₁ : orderOf ((w : ZMod 607)^2) ∣ 303)
    (h₂ : orderOf ((w : ZMod 607)^2) ∣ n.factorization w) : 8 ≤ S.card := by
  by_contra! h
  have h7 := (another hc hY).2
  have he : S.card = 7 := by omega
  have eq := seven_set hc he hw hout
  rw [he,eq] at hW
  rw [eq] at hY
  have hi := (seven_interval hout (le_trans (by decide) (big _ hw)) hW hY).2
  have gap (z) (hz : z ∈ S) : w+1 < 2*z := by
    have hlo := big _ hw
    rw [eq] at hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    clear * - hi hz hlo
    omega
  obtain ⟨rfl,hq⟩ := small_source hn hS big h5 h19 h223 h607 small hw h607w ho hlin h₁ h₂ hi gap
  rw [eq] at hq
  exact absurd hq (by decide)

/-- The two small bases and 65537 together rule out rank 19 or higher. -/
lemma small_rank {S : Finset ℕ} {w : ℕ}
    (hpt : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hW : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hf : 65537 ∈ S) (hw : w ∈ S) (hi : w < 40828)
    (h : (∃ r ∈ S, 2*r ≤ w+1) ∨ (w = 7933 ∧ 197759 ∈ S)) :
    S.card ≤ 18 := by
  by_contra! hc
  let F (z : ℕ) := ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))
  have pos (z : ℕ) (hz : z ∈ S) : 0 < (z : ℚ) - 2 - S.card := by
    have he : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast (hpt z hz).2
    linarith
  have one (z : ℕ) (hz : z ∈ S) : 1 ≤ F z := by
    unfold F
    rw [le_div_iff₀ (pos z hz)]
    linarith [Nat.cast_nonneg (α := ℚ) S.card]
  have sub (T : Finset ℕ) (hT : T ⊆ S) : ∏ z ∈ T, F z ≤ 2101 / 2097 :=
    (Finset.prod_le_prod_of_subset_of_one_le hT (fun z hz => zero_le_one.trans (one z (hT hz)))
      (fun z hz _ => one z hz)).trans hW
  have h19 : (19 : ℚ) ≤ S.card := by exact_mod_cast (show 19 ≤ S.card by omega)
  rcases h with ⟨r,hr,hrw⟩ | ⟨rfl,_⟩
  · have hw0 := (hpt w hw).1
    have a := sub {r,w,65537} (Finset.insert_subset hr (Finset.insert_subset hw (Finset.singleton_subset_iff.mpr hf)))
    have b : 1 + 22 / 20414 ≤ F r := by
      have hl : (r : ℚ) ≤ 20414 := by exact_mod_cast (show r ≤ 20414 by omega)
      unfold F
      rw [le_div_iff₀ (pos r hr)]
      linarith
    have c : 1 + 22 / 40828 ≤ F w := by
      have hl : (w : ℚ) ≤ 40828 := by exact_mod_cast hi.le
      unfold F
      rw [le_div_iff₀ (pos w hw)]
      linarith
    have d : 1 + 22 / 65537 ≤ F 65537 := by
      unfold F
      rw [le_div_iff₀ (pos _ hf)]
      norm_num
      linarith
    have rw' : r ≠ w := by omega
    have rf : r ≠ 65537 := by omega
    have wf : w ≠ 65537 := by omega
    rw [Finset.prod_insert (by simp [rw',rf]), Finset.prod_insert (by simp [wf]),
      Finset.prod_singleton] at a
    have t := mul_le_mul b (mul_le_mul c d (by norm_num) (zero_le_one.trans (one w hw)))
      (by norm_num) (zero_le_one.trans (one r hr))
    exact (not_le.mpr (by norm_num)) (t.trans a)
  · have a := sub {7933} (by simpa using hw)
    rw [Finset.prod_singleton] at a
    unfold F at a
    rw [div_le_iff₀ (pos _ hw)] at a
    norm_num at a
    linarith

/-- Small source. Bound each individual base, at ranks eight through eighteen. -/
def H1 : Prop :=
  ∀ j : Fin 45 × Fin 1738537, ∀ w : ℕ, w < 40828 → ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 80 ≤ padicValNat 2 n → ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n →
    ¬ 43 ∣ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    8 ≤ S.card → (∀ z ∈ S, 3676 ≤ z) →
    padicValNat 2 n % 32 = 16 →
    S.card = j.1.val → j.2.val ∈ S → j.2.val ≠ 65537 →
    n.factorization 65537 % 32 = 16 →
    let C := ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ)
    C ⊆ S →
    ((6763 ∈ S ∧ (n.factorization 6763 % 8 = 4 ∨ 64 ∣ n.factorization 6763)) ∨
      (58689313 ∈ S ∧ (n.factorization 58689313 % 16 = 8 ∨ 64 ∣ n.factorization 58689313))) →
    64 ∣ n.factorization 4365089 → n.factorization 4365089 % 256 ≠ 128 →
    S.card ≤ 18 → ((∃ r ∈ S, 2*r ≤ w+1) ∨ (w = 7933 ∧ 197759 ∈ S)) →
    (w ∈ S ∧ w ∉ C ∧
      607 ∣ w ^ n.factorization w + 1 ∧ Odd (n.factorization w) ∧
      ¬ 607 ∣ n.factorization w ∧ w % 3 = 1 ∧ ¬ 607 ∣ w + 1 ∧
      1 < orderOf ((w : ZMod 607) ^ 2) ∧ orderOf ((w : ZMod 607) ^ 2) ∣ 303 ∧
      orderOf ((w : ZMod 607) ^ 2) ∣ n.factorization w ∧
      (3 ∣ n.factorization w ∨ 101 ∣ n.factorization w)) →
    padicValNat 2 n ≤ A

/-- Large source. Rank seven has been excluded. -/
def H2 : Prop :=
  ∀ j : Fin 45 × Fin 1738537, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 80 ≤ padicValNat 2 n → ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n →
    ¬ 43 ∣ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    8 ≤ S.card → (∀ z ∈ S, 3676 ≤ z) →
    padicValNat 2 n % 32 = 16 →
    S.card = j.1.val → j.2.val ∈ S → j.2.val ≠ 65537 →
    n.factorization 65537 % 32 = 16 →
    let C := ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ)
    C ⊆ S →
    ((6763 ∈ S ∧ (n.factorization 6763 % 8 = 4 ∨ 64 ∣ n.factorization 6763)) ∨
      (58689313 ∈ S ∧ (n.factorization 58689313 % 16 = 8 ∨ 64 ∣ n.factorization 58689313))) →
    64 ∣ n.factorization 4365089 → n.factorization 4365089 % 256 ≠ 128 →
    (∃ w ∈ S, 40828 ≤ w ∧ w ∉ C ∧
      607 ∣ w ^ n.factorization w + 1 ∧ Odd (n.factorization w) ∧
      ¬ 607 ∣ n.factorization w ∧ w % 3 = 1 ∧ ¬ 607 ∣ w + 1 ∧
      1 < orderOf ((w : ZMod 607) ^ 2) ∧ orderOf ((w : ZMod 607) ^ 2) ∣ 303 ∧
      orderOf ((w : ZMod 607) ^ 2) ∣ n.factorization w ∧
      (3 ∣ n.factorization w ∨ 101 ∣ n.factorization w)) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro low high j
  have each (u : Fin 40828) := low j u.val u.isLt
  choose A hA using each
  obtain ⟨B,hB⟩ := high j
  refine ⟨max (Finset.univ.sup A) B, ?_⟩
  intro n hn _ S hS hpt hW _ h3 h5 h7 h19 hsup _ _ h31 small h223 h607 h80
    ha3 ha7 ha43 hY _ big h32 hF _ hjc hjm hjn he h43 hcases hc64 hc256 src
  obtain ⟨w,hw,hwf,hwg,hd,ho,he607,hw3,hlin,hord,h₁,h₂,hdiv⟩ := src
  have h23 : ¬ 23 ∣ n := fun h => absurd (small 23 (by decide) h (by decide)) (by decide)
  have h131 : ¬ 131 ∣ n := fun h => absurd (small 131 (by norm_num) h (by decide)) (by decide)
  have core := forced_core hn hS hpt hW h5 h19 h23 h131 hF he h43
  have hout := outside hn hS small hw hwf hwg hd ho hw3
  have h8 := eight hn hS big h5 h19 h223 h607 small core hW hY hw hout hd ho hlin h₁ h₂
  by_cases hi : w < 40828
  · have alt : (∃ r ∈ S, 2*r ≤ w+1) ∨ (w = 7933 ∧ 197759 ∈ S) := by
      by_cases gap : ∀ z ∈ S, w+1 < 2*z
      · exact .inr (small_source hn hS big h5 h19 h223 h607 small hw hd ho hlin h₁ h₂ hi gap)
      push Not at gap
      exact .inl gap
    have h18 := small_rank hpt hW (core (by simp)) hw hi alt
    have b := hA ⟨w,hi⟩ n hn S hS hW h3 h5 h7 h19 hsup h31 small h223 h607 h80
      ha3 ha7 ha43 hY h8 big h32 hjc hjm hjn he core hcases hc64 hc256 h18 alt
      ⟨hw,hout,hd,ho,he607,hw3,hlin,hord,h₁,h₂,hdiv⟩
    exact le_max_of_le_left (b.trans (Finset.le_sup (f := A) (Finset.mem_univ _)))
  · exact le_max_of_le_right (hB n hn S hS hW h3 h5 h7 h19 hsup h31 small
      h223 h607 h80 ha3 ha7 ha43 hY h8 big h32 hjc hjm hjn he core hcases hc64 hc256
      ⟨w,hw,le_of_not_gt hi,hout,hd,ho,he607,hw3,hlin,hord,h₁,h₂,hdiv⟩)


end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
