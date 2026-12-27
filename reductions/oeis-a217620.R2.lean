import OMAStatements.S_oeis_a217620

-- Reduction oeis-a217620.R2 of A217620: Primes of the form 2*n^2 + 82*n + 39.
-- Credit: @teamwong111

namespace OMA.R_oeis_a217620_R2

open OMA.S_oeis_a217620

/-!
The two open steps concern the two possible signs of the penultimate
Lucas-Lehmer residue. We first remove the initial range and all cases
having a power witness at a prime r = (4k+2)p + 1 at most p²+1, r ≡ 7 mod 8.
For k = 4 we produce such a witness explicitly on an unbounded family.
Primality of r is still required there. Neither sign is ruled out in general.

Ranbaixin's paper inspired the polynomial certificate below.
https://github.com/Ranbaixin/quadratic-mersenne-divisors/blob/main/PAPER.md
Here we use ninth powers at 18p+1. The earlier quintic works at 10p+1.
The computational checks and finite field proofs adapt techniques from
https://github.com/lefttosolve2/open-math-agents/pull/377930
-/

/-- Rule out the positive square root at the preceding iterate. -/
def H1 : Prop :=
  ∀ n p : ℕ, 230 ≤ n → p = q n → p.Prime → p % 36 = 31 →
    (∀ k r : ℕ, r = (4*k+2)*p+1 → r ≤ p^2+1 → r % 8 = 7 → r.Prime →
      ¬ ∃ x : ZMod r, x ^ (2*k+1) = 2 ^ k) →
    LucasLehmer.sZMod p (p - 3) ≠ 2 ^ (n^2 + 41*n + 20)

/-- Rule out its additive inverse at the same iterate. -/
def H2 : Prop :=
  ∀ n p : ℕ, 230 ≤ n → p = q n → p.Prime → p % 36 = 31 →
    (∀ k r : ℕ, r = (4*k+2)*p+1 → r ≤ p^2+1 → r % 8 = 7 → r.Prime →
      ¬ ∃ x : ZMod r, x ^ (2*k+1) = 2 ^ k) →
    LucasLehmer.sZMod p (p - 3) ≠ -(2 ^ (n^2 + 41*n + 20))

lemma nz {r a : ℕ} (ha : 0 < a) (hlt : a < r) : (a : ZMod r) ≠ 0 :=
  fun h => (not_le_of_gt hlt) (Nat.le_of_dvd ha ((ZMod.natCast_eq_zero_iff _ _).mp h))

/-- An odd power certificate. The two exponents obtained by Fermat differ by p. -/
lemma power_one {p k r : ℕ} (hr : r = (4*k+2)*p+1) (hp : r.Prime) (h8 : r % 8 = 7)
    (x : ZMod r) (hx : x ^ (2*k+1) = 2 ^ k) : (2 : ZMod r) ^ p = 1 := by
  let : Fact r.Prime := ⟨hp⟩
  have h2 : (2 : ZMod r) ≠ 0 := by
    simpa only [Nat.cast_ofNat] using nz (a := 2) (r := r) (by decide) (by omega)
  obtain ⟨y, hy⟩ := (ZMod.exists_sq_eq_two_iff (p := r) (by omega)).mpr (.inr h8)
  have hy0 : y ≠ 0 := fun e => h2 (by rw [hy, e, zero_mul])
  have hx0 : x ≠ 0 := by
    intro e
    rw [e, zero_pow (by omega : 2*k+1 ≠ 0)] at hx
    exact (pow_ne_zero k h2) hx.symm
  have ha : (2 : ZMod r) ^ (k * (2*p)) = 1 := by
    rw [pow_mul, ← hx, ← pow_mul, show (2*k+1) * (2*p) = r - 1 by rw [hr]; simp; ring]
    exact ZMod.pow_card_sub_one_eq_one hx0
  have hb : (2 : ZMod r) ^ ((2*k+1)*p) = 1 := by
    rw [hy, ← sq, ← pow_mul, show 2 * ((2*k+1)*p) = r - 1 by rw [hr]; simp; ring]
    exact ZMod.pow_card_sub_one_eq_one hy0
  rwa [show (2*k+1)*p = k * (2*p) + p by ring, pow_add, ha, one_mul] at hb

lemma excludes {p r : ℕ} (hr : 1 < r) (hl : r < 2 ^ p - 1)
    (he : (2 : ZMod r) ^ p = 1) : ¬ (2 ^ p - 1).Prime := by
  have hd : r ∣ 2 ^ p - 1 := by
    apply (Nat.modEq_iff_dvd' (Nat.one_le_pow p 2 (by decide))).mp
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simpa only [Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] using he.symm
  intro hm
  rcases hm.eq_one_or_self_of_dvd _ hd with h | h <;> omega

set_option maxHeartbeats 1600000 in
lemma ninth_root {n u r : ℕ} (hr : r = 18 * q n + 1) (hp : r.Prime)
    (hu : 6561 * u^9 = 5070065023135201 * (2*n+41) + 177848943533857206) :
    ∃ x : ZMod r, x^9 = 2^4 := by
  let : Fact r.Prime := ⟨hp⟩
  let y := 2*n+41
  have hid : 6561 * (y+6)^9 =
      r * (197253780009840 + 5623245611432*y + 123056834904*y^2 + 3506411844*y^3 +
          76326300*y^4 + 2113290*y^5 + 39366*y^6 + 729*y^7) + 16 * (6561*u^9) := by
    rw [hu, hr]
    unfold y q
    ring
  clear hu
  have hc := congrArg (fun z : ℕ => (z : ZMod r)) hid
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    ZMod.natCast_self, zero_mul, zero_add] at hc
  unfold q at hr
  have h3 : (3 : ZMod r) ≠ 0 := by
    simpa only [Nat.cast_ofNat] using nz (a := 3) (r := r) (by decide) (by omega)
  have ha : (6561 : ZMod r) ≠ 0 := by
    rw [show (6561 : ZMod r) = 3^8 by norm_num]
    exact pow_ne_zero _ h3
  have hb : (y : ZMod r) + 6 ≠ 0 := by
    simpa only [Nat.cast_add, Nat.cast_ofNat] using
      nz (a := y+6) (r := r) (by omega) (by unfold y; omega)
  have he : ((y : ZMod r) + 6)^9 = 2^4 * (u : ZMod r)^9 := by
    apply mul_left_cancel₀ ha
    linear_combination hc
  have hu0 : (u : ZMod r) ≠ 0 := by
    intro e
    rw [e, zero_pow (by decide : 9 ≠ 0), mul_zero] at he
    exact pow_ne_zero _ hb he
  refine ⟨((y : ZMod r)+6) / u, ?_⟩
  rw [div_pow, div_eq_iff (pow_ne_zero 9 hu0), he]

lemma bound (p : ℕ) (hp : 39 ≤ p) : p ^ 2 + 1 < 2 ^ p - 1 := by
  induction p, hp using Nat.le_induction with
  | base => decide
  | succ p hp ih =>
    rw [pow_succ 2 p]
    have h : 2*p+1 ≤ p^2 := by nlinarith
    rw [show (p+1)^2 = p^2 + (2*p+1) by ring]
    omega

set_option maxHeartbeats 1200000 in
/-- No primality assumption on the exponent is needed in this family. -/
theorem nonic {n u : ℕ}
    (hu : 6561 * u^9 = 5070065023135201 * (2*n+41) + 177848943533857206)
    (hp : (18 * q n + 1).Prime) : ¬ (2 ^ q n - 1).Prime := by
  have h8 : (18*q n + 1) % 8 = 7 := by
    clear hu hp
    have hd : 2 ∣ n * (n+41) := by
      rcases Nat.even_or_odd n with h | h
      · exact dvd_mul_of_dvd_left (even_iff_two_dvd.mp h) _
      · obtain ⟨a, ha⟩ := h
        exact dvd_mul_of_dvd_right (by omega) _
    rw [show q n = 2*(n*(n+41))+39 by unfold q; ring]
    omega
  obtain ⟨x,hx⟩ := ninth_root rfl hp hu
  have hl : 39 ≤ q n := by unfold q; omega
  have hs : 18*q n+1 ≤ (q n)^2+1 := by
    clear hu
    nlinarith
  exact excludes hp.one_lt (hs.trans_lt (bound _ hl)) (power_one (k := 4) rfl hp h8 x hx)

set_option maxHeartbeats 800000 in
/-- The polynomial identity defines an unbounded family of integral inputs.
This does not assert infinitely many prime values. -/
lemma parameters (t : ℕ) :
    ∃ n : ℕ, t ≤ n ∧ 6561 * (10140130046270402*t + 786713114305035)^9 =
      5070065023135201 * (2*n+41) + 177848943533857206 := by
  let u := 10140130046270402*t + 786713114305035
  have hu : u ≡ 786713114305035 [MOD 10140130046270402] := Nat.ModEq.modulus_mul_add
  have hbase : 385721609482400447 ≡ 6561 * 786713114305035^9 [MOD 10140130046270402] := by
    decide +kernel
  have hmod : 385721609482400447 ≡ 6561 * u^9 [MOD 10140130046270402] :=
    hbase.trans ((Nat.ModEq.refl 6561).mul (hu.pow 9)).symm
  have hpow : u ≤ u^9 := Nat.le_self_pow (by decide) u
  have hlo : 385721609482400447 ≤ 6561 * u^9 := by unfold u at *; omega
  obtain ⟨n,hn⟩ := (Nat.modEq_iff_dvd' hlo).mp hmod
  have he := Nat.sub_add_cancel hlo
  rw [hn] at he
  refine ⟨n, ?_, ?_⟩
  · unfold u at hpow he
    omega
  · change 6561 * u^9 = _
    omega

lemma shape (n : ℕ) (hp : (q n).Prime) : q n % 36 = 31 := by
  have aux : ∀ i : Fin 36, q i.val % 36 = 31 ∨ q i.val % 36 % 3 = 0 := by
    decide +kernel
  have hn := (Nat.mod_modEq n 36).symm
  have hf : q n % 36 = q (n % 36) % 36 :=
    ((Nat.ModEq.refl 2).mul (hn.pow 2) |>.add ((Nat.ModEq.refl 82).mul hn)).add
      (Nat.ModEq.refl 39)
  have ht : q (n % 36) % 36 = 31 ∨ q (n % 36) % 36 % 3 = 0 :=
    aux ⟨n % 36, Nat.mod_lt _ (by decide)⟩
  rw [← hf] at ht
  rcases ht with h | h
  · exact h
  · have hgt : 3 < q n := by unfold q; omega
    have hd : 3 ∣ q n := Nat.dvd_of_mod_eq_zero (by omega)
    rcases hp.eq_one_or_self_of_dvd 3 hd with h3 | h3 <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 50000 in
theorem special6763 : ¬ (2 ^ q 41 - 1).Prime := by
  intro hm
  have h := lucas_lehmer_necessity 6763 (by decide) hm
  norm_num at h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 50000 in
theorem special11839 : ¬ (2 ^ q 59 - 1).Prime := by
  intro hm
  have h := lucas_lehmer_necessity 11839 (by decide) hm
  norm_num at h

/- Smaller proper factors of exponents and GIMPS PrimeNet factors of Mersenne
numbers from https://www.mersenne.org/report_factors/ . Zero marks the
two Lucas-Lehmer tests above. The kernel checks all divisibilities. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma early (n : ℕ) (hn : n < 230) (hp : (q n).Prime) : ¬ (2 ^ q n - 1).Prime := by
  let ds : List ℕ :=
    [ 3, 3, 15193, 3, 3, 20959, 3, 3, 1460915248436556406607, 3,
     3, 7, 3, 3, 132272831, 3, 3, 2171881, 3, 3,
     37, 3, 3, 19, 3, 3, 13, 3, 3, 73783,
     3, 3, 7, 3, 3, 23, 3, 3, 11155520642419038056369903183, 3,
     3, 0, 3, 3, 73, 3, 3, 7460201293302505623521, 3, 3,
     13, 3, 3, 7, 3, 3, 40668191, 3, 3, 0,
     3, 3, 23, 3, 3, 13, 3, 3, 89, 3,
     3, 107, 3, 3, 7, 3, 3, 3059449, 3, 3,
     19, 3, 3, 41, 3, 3, 79, 3, 3, 13,
     3, 3, 127, 3, 3, 7, 3, 3, 7475543, 3,
     3, 6037115033, 3, 3, 13, 3, 3, 19, 3, 3,
     79, 3, 3, 65750463637921, 3, 3, 7, 3, 3, 10441861433,
     3, 3, 41, 3, 3, 415391, 3, 3, 13, 3,
     3, 23, 3, 3, 73, 3, 3, 7, 3, 3,
     67, 3, 3, 13, 3, 3, 53, 3, 3, 2159954399,
     3, 3, 3601049884575574689964727254469924804359, 3, 3, 163, 3, 3, 7, 3,
     3, 37, 3, 3, 19, 3, 3, 13, 3, 3,
     179, 3, 3, 23, 3, 3, 470307143, 3, 3, 7,
     3, 3, 13, 3, 3, 269, 3, 3, 3618007, 3,
     3, 1965616151761, 3, 3, 19, 3, 3, 66905889200339313008672463439, 3, 3,
     7, 3, 3, 274815195679, 3, 3, 13, 3, 3, 107,
     3, 3, 239, 3, 3, 10297668167, 3, 3, 83, 3,
     3, 7, 3, 3, 103, 3, 3, 2111238444888919952537, 3, 3 ]
  let ok (i d : ℕ) : Prop :=
    i = 41 ∨ i = 59 ∨ (1 < d ∧ ((d < q i ∧ q i % d = 0) ∨
      (d < 2 ^ q i - 1 ∧ (2 ^ q i - 1) % d = 0)))
  have verified : ∀ i : Fin 230, ok i.val (ds[i.val]?.getD 0) := by
    unfold ok ds
    decide +kernel
  have hv : ok n (ds[n]?.getD 0) := verified ⟨n, hn⟩
  generalize ds[n]?.getD 0 = d at hv
  rcases hv with rfl | rfl | ⟨hd, ⟨hl,h⟩ | ⟨hl,h⟩⟩
  · exact special6763
  · exact special11839
  · rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h) with e | e <;> omega
  · intro hm
    rcases hm.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h) with e | e <;> omega

lemma sparse (p : ℕ) (hp : p % 2 = 1) (h : 3 ≤ p) (hM : (mersenne p).Prime) :
    LucasLehmer.sZMod p (p - 3) = 2 ^ ((p+1)/2) ∨
    LucasLehmer.sZMod p (p - 3) = -(2 ^ ((p+1)/2)) := by
  let : Fact (2 ^ p - 1).Prime := ⟨hM⟩
  have hL := lucas_lehmer_necessity p h hM
  change LucasLehmer.sZMod p (p - 2) = 0 at hL
  rw [show p - 2 = (p - 3) + 1 by omega, LucasLehmer.sZMod, sub_eq_zero] at hL
  have he : (2 : ZMod (2 ^ p - 1)) ^ p = 1 := by
    have hc := congrArg (fun x : ℕ => (x : ZMod (2 ^ p - 1))) (succ_mersenne p)
    simp only [mersenne, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat,
      ZMod.natCast_self, zero_add] at hc
    exact hc.symm
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [hL, ← pow_mul, show (p+1)/2*2 = p+1 by omega, pow_succ, he, one_mul]

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a217620.main := by
  intro hpos hneg n hp hm
  by_cases he : n < 230
  · exact early n he hp hm
  have hlarge := Nat.le_of_not_lt he
  have hq : 39 ≤ q n := by unfold q; omega
  have h36 := shape n hp
  generalize hpn : q n = p at hp hm hq h36
  have hw : ∀ k r : ℕ, r = (4*k+2)*p+1 → r ≤ p^2+1 → r % 8 = 7 → r.Prime →
      ¬ ∃ x : ZMod r, x ^ (2*k+1) = 2 ^ k := by
    rintro k r hr hl h8 hrp ⟨x,hx⟩
    exact excludes hrp.one_lt (hl.trans_lt (bound _ hq)) (power_one hr hrp h8 x hx) hm
  have hsign := sparse p (by omega) (by omega) hm
  rw [show (p + 1) / 2 = n^2 + 41*n + 20 by rw [← hpn]; unfold q; omega] at hsign
  exact hsign.elim (hpos n p hlarge hpn.symm hp h36 hw) (hneg n p hlarge hpn.symm hp h36 hw)

end OMA.R_oeis_a217620_R2
