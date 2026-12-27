import OMAReductions.R_oeis_a242720_R1
import Mathlib.NumberTheory.LucasPrimality

-- Credit: @para1lel

/- # Covering many roughness thresholds by a single semiprime -/

namespace RoughPairWindow

def Witness (p k : ℕ) : Prop := Even k ∧ k ≤ p^4 ∧ ¬ ((k-3).Prime ∧ (k-1).Prime) ∧
  (k-3).minFac < (k-1).minFac ∧ p ≤ (k-3).minFac

theorem minFac_pair {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (hqr : q ≤ r) :
    (q*r).minFac = q := by
  have hne : q*r ≠ 1 := by have := hq.two_le; have := hr.two_le; nlinarith
  apply le_antisymm (Nat.minFac_le_of_dvd hq.two_le (dvd_mul_right _ _))
  apply (Nat.le_minFac.mpr ?_).resolve_left hne
  intro t ht hd
  rcases ht.dvd_mul.mp hd with hd | hd
  · exact ((Nat.prime_dvd_prime_iff_eq ht hq).mp hd).ge
  · exact hqr.trans ((Nat.prime_dvd_prime_iff_eq ht hr).mp hd).ge

theorem cover {p a q r : ℕ} (ha : a ≤ p) (hp : p ≤ q) (hqr : q ≤ r)
    (hq : q.Prime) (hr : r.Prime) (hnext : (q*r+2).Prime)
    (hodd : Even (q*r+3)) (hbound : q*r+3 ≤ a^4) : Witness p (q*r+3) := by
  have h₁ : q*r+3-3 = q*r := by omega
  have h₂ : q*r+3-1 = q*r+2 := by omega
  have hr1 := hr.one_lt
  have hq1 := hq.one_lt
  refine ⟨hodd, hbound.trans (Nat.pow_le_pow_left ha _), ?_, ?_, ?_⟩
  · rw [h₁]; exact fun h => Nat.not_prime_mul hq.ne_one hr.ne_one h.1
  · rw [h₁, h₂, minFac_pair hq hr hqr, hnext.minFac_eq]; nlinarith
  · rwa [h₁, minFac_pair hq hr hqr]

end RoughPairWindow

/- # Six exact quartic windows for A242720 -/

namespace RoughPairRange


-- Modular squaring, with the kernel-checkable Lucas certificate pattern from FordFinite.
private def modPow (n a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % n
  | fuel + 1, e =>
    if e = 0 then 1 % n else
      let x := modPow n a fuel (e / 2)
      (x * x * (if e % 2 = 0 then 1 else a)) % n

private theorem cast_modPow (n a : ℕ) {fuel e : ℕ} (h : e < 2^fuel) :
    (modPow n a fuel e : ZMod n) = (a : ZMod n)^e := by
  induction fuel generalizing e with
  | zero =>
    have : e = 0 := by simpa using h
    subst e
    simp [modPow, ZMod.natCast_mod]
  | succ fuel ih =>
    by_cases hz : e = 0
    · simp [hz, modPow, ZMod.natCast_mod]
    have hhalf : e / 2 < 2^fuel := by
      rw [pow_succ] at h
      omega
    have he : e / 2 + e / 2 + e % 2 = e := by omega
    have hparity : ((if e % 2 = 0 then 1 else a : ℕ) : ZMod n) =
        (a : ZMod n)^(e % 2) := by
      have hcases : e % 2 = 0 ∨ e % 2 = 1 := by omega
      rcases hcases with hp | hp <;> simp [hp]
    simp only [modPow, if_neg hz, ZMod.natCast_mod, Nat.cast_mul, ih hhalf, hparity,
      ← pow_add, he]

private def powerIsOne (n a e : ℕ) : Bool := modPow n a 160 e % n == 1 % n

private theorem powerIsOne_iff {n a e : ℕ} (he : e < 2^160) :
    powerIsOne n a e = true ↔ (a : ZMod n)^e = 1 := by
  rw [powerIsOne, beq_iff_eq, ← cast_modPow n a he]
  simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff' (modPow n a 160 e) 1 n).symm

private def check (n a : ℕ) (qs : List (ℕ × ℕ)) : Bool :=
  ((qs.map (fun t => t.1 ^ t.2)).prod == n - 1) && (n - 1 < 2^160) &&
    powerIsOne n a (n - 1) && qs.all (fun t => !powerIsOne n a ((n - 1) / t.1))

private theorem prime_of_certificate (n a : ℕ) (qs : List (ℕ × ℕ))
    (hprime : qs.Forall fun t => t.1.Prime) (h : check n a qs = true) : n.Prime := by
  simp only [check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hprod, hbound⟩, hfull⟩, hdivs⟩ := h
  apply lucas_primality n (a : ZMod n) ((powerIsOne_iff hbound).mp hfull)
  intro q hq hdiv hpow
  rw [← hprod] at hdiv
  obtain ⟨v, hv, hqv⟩ := (Prime.dvd_prod_iff hq.prime).mp hdiv
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hv
  have htprime := List.forall_iff_forall_mem.mp hprime t ht
  have heq := (Nat.prime_dvd_prime_iff_eq hq htprime).mp (hq.dvd_of_dvd_pow hqv)
  have hlt := (Nat.div_le_self (n - 1) q).trans_lt hbound
  have hfalse := List.all_eq_true.mp hdivs t ht
  rw [← heq, (powerIsOne_iff hlt).mpr hpow] at hfalse
  cases hfalse


private theorem prime_3 : Nat.Prime 3 :=
  prime_of_certificate 3 2 [(2,1)]
    Nat.prime_two (by decide +kernel)

private theorem prime_5 : Nat.Prime 5 :=
  prime_of_certificate 5 2 [(2,2)]
    Nat.prime_two (by decide +kernel)

private theorem prime_7 : Nat.Prime 7 :=
  prime_of_certificate 7 3 [(2,1), (3,1)]
    ⟨Nat.prime_two, prime_3⟩ (by decide +kernel)

private theorem prime_11 : Nat.Prime 11 :=
  prime_of_certificate 11 2 [(2,1), (5,1)]
    ⟨Nat.prime_two, prime_5⟩ (by decide +kernel)

private theorem prime_13 : Nat.Prime 13 :=
  prime_of_certificate 13 2 [(2,2), (3,1)]
    ⟨Nat.prime_two, prime_3⟩ (by decide +kernel)

private theorem prime_17 : Nat.Prime 17 :=
  prime_of_certificate 17 3 [(2,4)]
    Nat.prime_two (by decide +kernel)

private theorem prime_19 : Nat.Prime 19 :=
  prime_of_certificate 19 2 [(2,1), (3,2)]
    ⟨Nat.prime_two, prime_3⟩ (by decide +kernel)

private theorem prime_23 : Nat.Prime 23 :=
  prime_of_certificate 23 5 [(2,1), (11,1)]
    ⟨Nat.prime_two, prime_11⟩ (by decide +kernel)

private theorem prime_29 : Nat.Prime 29 :=
  prime_of_certificate 29 2 [(2,2), (7,1)]
    ⟨Nat.prime_two, prime_7⟩ (by decide +kernel)

private theorem prime_31 : Nat.Prime 31 :=
  prime_of_certificate 31 3 [(2,1), (3,1), (5,1)]
    ⟨Nat.prime_two, prime_3, prime_5⟩ (by decide +kernel)

private theorem prime_37 : Nat.Prime 37 :=
  prime_of_certificate 37 2 [(2,2), (3,2)]
    ⟨Nat.prime_two, prime_3⟩ (by decide +kernel)

private theorem prime_41 : Nat.Prime 41 :=
  prime_of_certificate 41 6 [(2,3), (5,1)]
    ⟨Nat.prime_two, prime_5⟩ (by decide +kernel)

private theorem prime_43 : Nat.Prime 43 :=
  prime_of_certificate 43 3 [(2,1), (3,1), (7,1)]
    ⟨Nat.prime_two, prime_3, prime_7⟩ (by decide +kernel)

private theorem prime_47 : Nat.Prime 47 :=
  prime_of_certificate 47 5 [(2,1), (23,1)]
    ⟨Nat.prime_two, prime_23⟩ (by decide +kernel)

private theorem prime_59 : Nat.Prime 59 :=
  prime_of_certificate 59 2 [(2,1), (29,1)]
    ⟨Nat.prime_two, prime_29⟩ (by decide +kernel)

private theorem prime_61 : Nat.Prime 61 :=
  prime_of_certificate 61 2 [(2,2), (3,1), (5,1)]
    ⟨Nat.prime_two, prime_3, prime_5⟩ (by decide +kernel)

private theorem prime_71 : Nat.Prime 71 :=
  prime_of_certificate 71 7 [(2,1), (5,1), (7,1)]
    ⟨Nat.prime_two, prime_5, prime_7⟩ (by decide +kernel)

private theorem prime_73 : Nat.Prime 73 :=
  prime_of_certificate 73 5 [(2,3), (3,2)]
    ⟨Nat.prime_two, prime_3⟩ (by decide +kernel)

private theorem prime_79 : Nat.Prime 79 :=
  prime_of_certificate 79 3 [(2,1), (3,1), (13,1)]
    ⟨Nat.prime_two, prime_3, prime_13⟩ (by decide +kernel)

private theorem prime_83 : Nat.Prime 83 :=
  prime_of_certificate 83 2 [(2,1), (41,1)]
    ⟨Nat.prime_two, prime_41⟩ (by decide +kernel)

private theorem prime_101 : Nat.Prime 101 :=
  prime_of_certificate 101 2 [(2,2), (5,2)]
    ⟨Nat.prime_two, prime_5⟩ (by decide +kernel)

private theorem prime_109 : Nat.Prime 109 :=
  prime_of_certificate 109 6 [(2,2), (3,3)]
    ⟨Nat.prime_two, prime_3⟩ (by decide +kernel)

private theorem prime_113 : Nat.Prime 113 :=
  prime_of_certificate 113 3 [(2,4), (7,1)]
    ⟨Nat.prime_two, prime_7⟩ (by decide +kernel)

private theorem prime_131 : Nat.Prime 131 :=
  prime_of_certificate 131 2 [(2,1), (5,1), (13,1)]
    ⟨Nat.prime_two, prime_5, prime_13⟩ (by decide +kernel)

private theorem prime_137 : Nat.Prime 137 :=
  prime_of_certificate 137 3 [(2,3), (17,1)]
    ⟨Nat.prime_two, prime_17⟩ (by decide +kernel)

private theorem prime_139 : Nat.Prime 139 :=
  prime_of_certificate 139 2 [(2,1), (3,1), (23,1)]
    ⟨Nat.prime_two, prime_3, prime_23⟩ (by decide +kernel)

private theorem prime_163 : Nat.Prime 163 :=
  prime_of_certificate 163 2 [(2,1), (3,4)]
    ⟨Nat.prime_two, prime_3⟩ (by decide +kernel)

private theorem prime_167 : Nat.Prime 167 :=
  prime_of_certificate 167 5 [(2,1), (83,1)]
    ⟨Nat.prime_two, prime_83⟩ (by decide +kernel)

private theorem prime_173 : Nat.Prime 173 :=
  prime_of_certificate 173 2 [(2,2), (43,1)]
    ⟨Nat.prime_two, prime_43⟩ (by decide +kernel)

private theorem prime_191 : Nat.Prime 191 :=
  prime_of_certificate 191 19 [(2,1), (5,1), (19,1)]
    ⟨Nat.prime_two, prime_5, prime_19⟩ (by decide +kernel)

private theorem prime_197 : Nat.Prime 197 :=
  prime_of_certificate 197 2 [(2,2), (7,2)]
    ⟨Nat.prime_two, prime_7⟩ (by decide +kernel)

private theorem prime_313 : Nat.Prime 313 :=
  prime_of_certificate 313 10 [(2,3), (3,1), (13,1)]
    ⟨Nat.prime_two, prime_3, prime_13⟩ (by decide +kernel)

private theorem prime_337 : Nat.Prime 337 :=
  prime_of_certificate 337 10 [(2,4), (3,1), (7,1)]
    ⟨Nat.prime_two, prime_3, prime_7⟩ (by decide +kernel)

private theorem prime_409 : Nat.Prime 409 :=
  prime_of_certificate 409 21 [(2,3), (3,1), (17,1)]
    ⟨Nat.prime_two, prime_3, prime_17⟩ (by decide +kernel)

private theorem prime_419 : Nat.Prime 419 :=
  prime_of_certificate 419 2 [(2,1), (11,1), (19,1)]
    ⟨Nat.prime_two, prime_11, prime_19⟩ (by decide +kernel)

private theorem prime_431 : Nat.Prime 431 :=
  prime_of_certificate 431 7 [(2,1), (5,1), (43,1)]
    ⟨Nat.prime_two, prime_5, prime_43⟩ (by decide +kernel)

private theorem prime_439 : Nat.Prime 439 :=
  prime_of_certificate 439 15 [(2,1), (3,1), (73,1)]
    ⟨Nat.prime_two, prime_3, prime_73⟩ (by decide +kernel)

private theorem prime_443 : Nat.Prime 443 :=
  prime_of_certificate 443 2 [(2,1), (13,1), (17,1)]
    ⟨Nat.prime_two, prime_13, prime_17⟩ (by decide +kernel)

private theorem prime_577 : Nat.Prime 577 :=
  prime_of_certificate 577 5 [(2,6), (3,2)]
    ⟨Nat.prime_two, prime_3⟩ (by decide +kernel)

private theorem prime_929 : Nat.Prime 929 :=
  prime_of_certificate 929 3 [(2,5), (29,1)]
    ⟨Nat.prime_two, prime_29⟩ (by decide +kernel)

private theorem prime_1049 : Nat.Prime 1049 :=
  prime_of_certificate 1049 3 [(2,3), (131,1)]
    ⟨Nat.prime_two, prime_131⟩ (by decide +kernel)

private theorem prime_1201 : Nat.Prime 1201 :=
  prime_of_certificate 1201 11 [(2,4), (3,1), (5,2)]
    ⟨Nat.prime_two, prime_3, prime_5⟩ (by decide +kernel)

private theorem prime_1409 : Nat.Prime 1409 :=
  prime_of_certificate 1409 3 [(2,7), (11,1)]
    ⟨Nat.prime_two, prime_11⟩ (by decide +kernel)

private theorem prime_1429 : Nat.Prime 1429 :=
  prime_of_certificate 1429 6 [(2,2), (3,1), (7,1), (17,1)]
    ⟨Nat.prime_two, prime_3, prime_7, prime_17⟩ (by decide +kernel)

private theorem prime_1873 : Nat.Prime 1873 :=
  prime_of_certificate 1873 10 [(2,4), (3,2), (13,1)]
    ⟨Nat.prime_two, prime_3, prime_13⟩ (by decide +kernel)

private theorem prime_2029 : Nat.Prime 2029 :=
  prime_of_certificate 2029 2 [(2,2), (3,1), (13,2)]
    ⟨Nat.prime_two, prime_3, prime_13⟩ (by decide +kernel)

private theorem prime_2293 : Nat.Prime 2293 :=
  prime_of_certificate 2293 2 [(2,2), (3,1), (191,1)]
    ⟨Nat.prime_two, prime_3, prime_191⟩ (by decide +kernel)

private theorem prime_2309 : Nat.Prime 2309 :=
  prime_of_certificate 2309 2 [(2,2), (577,1)]
    ⟨Nat.prime_two, prime_577⟩ (by decide +kernel)

private theorem prime_2399 : Nat.Prime 2399 :=
  prime_of_certificate 2399 11 [(2,1), (11,1), (109,1)]
    ⟨Nat.prime_two, prime_11, prime_109⟩ (by decide +kernel)

private theorem prime_2663 : Nat.Prime 2663 :=
  prime_of_certificate 2663 5 [(2,1), (11,3)]
    ⟨Nat.prime_two, prime_11⟩ (by decide +kernel)

private theorem prime_3371 : Nat.Prime 3371 :=
  prime_of_certificate 3371 2 [(2,1), (5,1), (337,1)]
    ⟨Nat.prime_two, prime_5, prime_337⟩ (by decide +kernel)

private theorem prime_3433 : Nat.Prime 3433 :=
  prime_of_certificate 3433 5 [(2,3), (3,1), (11,1), (13,1)]
    ⟨Nat.prime_two, prime_3, prime_11, prime_13⟩ (by decide +kernel)

private theorem prime_4391 : Nat.Prime 4391 :=
  prime_of_certificate 4391 14 [(2,1), (5,1), (439,1)]
    ⟨Nat.prime_two, prime_5, prime_439⟩ (by decide +kernel)

private theorem prime_8783 : Nat.Prime 8783 :=
  prime_of_certificate 8783 5 [(2,1), (4391,1)]
    ⟨Nat.prime_two, prime_4391⟩ (by decide +kernel)

private theorem prime_11149 : Nat.Prime 11149 :=
  prime_of_certificate 11149 10 [(2,2), (3,1), (929,1)]
    ⟨Nat.prime_two, prime_3, prime_929⟩ (by decide +kernel)

private theorem prime_13003 : Nat.Prime 13003 :=
  prime_of_certificate 13003 5 [(2,1), (3,1), (11,1), (197,1)]
    ⟨Nat.prime_two, prime_3, prime_11, prime_197⟩ (by decide +kernel)

private theorem prime_32321 : Nat.Prime 32321 :=
  prime_of_certificate 32321 6 [(2,6), (5,1), (101,1)]
    ⟨Nat.prime_two, prime_5, prime_101⟩ (by decide +kernel)

private theorem prime_77167 : Nat.Prime 77167 :=
  prime_of_certificate 77167 21 [(2,1), (3,3), (1429,1)]
    ⟨Nat.prime_two, prime_3, prime_1429⟩ (by decide +kernel)

private theorem prime_87359 : Nat.Prime 87359 :=
  prime_of_certificate 87359 19 [(2,1), (31,1), (1409,1)]
    ⟨Nat.prime_two, prime_31, prime_1409⟩ (by decide +kernel)

private theorem prime_98047 : Nat.Prime 98047 :=
  prime_of_certificate 98047 5 [(2,1), (3,2), (13,1), (419,1)]
    ⟨Nat.prime_two, prime_3, prime_13, prime_419⟩ (by decide +kernel)

private theorem prime_103573 : Nat.Prime 103573 :=
  prime_of_certificate 103573 5 [(2,2), (3,3), (7,1), (137,1)]
    ⟨Nat.prime_two, prime_3, prime_7, prime_137⟩ (by decide +kernel)

private theorem prime_128437 : Nat.Prime 128437 :=
  prime_of_certificate 128437 5 [(2,2), (3,1), (7,1), (11,1), (139,1)]
    ⟨Nat.prime_two, prime_3, prime_7, prime_11, prime_139⟩ (by decide +kernel)

private theorem prime_227789 : Nat.Prime 227789 :=
  prime_of_certificate 227789 2 [(2,2), (11,1), (31,1), (167,1)]
    ⟨Nat.prime_two, prime_11, prime_31, prime_167⟩ (by decide +kernel)

private theorem prime_372121 : Nat.Prime 372121 :=
  prime_of_certificate 372121 22 [(2,3), (3,1), (5,1), (7,1), (443,1)]
    ⟨Nat.prime_two, prime_3, prime_5, prime_7, prime_443⟩ (by decide +kernel)

private theorem prime_463003 : Nat.Prime 463003 :=
  prime_of_certificate 463003 3 [(2,1), (3,1), (77167,1)]
    ⟨Nat.prime_two, prime_3, prime_77167⟩ (by decide +kernel)

private theorem prime_503791 : Nat.Prime 503791 :=
  prime_of_certificate 503791 19 [(2,1), (3,1), (5,1), (7,1), (2399,1)]
    ⟨Nat.prime_two, prime_3, prime_5, prime_7, prime_2399⟩ (by decide +kernel)

private theorem prime_912631 : Nat.Prime 912631 :=
  prime_of_certificate 912631 6 [(2,1), (3,1), (5,1), (29,1), (1049,1)]
    ⟨Nat.prime_two, prime_3, prime_5, prime_29, prime_1049⟩ (by decide +kernel)

private theorem prime_932051 : Nat.Prime 932051 :=
  prime_of_certificate 932051 2 [(2,1), (5,2), (7,1), (2663,1)]
    ⟨Nat.prime_two, prime_5, prime_7, prime_2663⟩ (by decide +kernel)

private theorem prime_5262329 : Nat.Prime 5262329 :=
  prime_of_certificate 5262329 3 [(2,3), (59,1), (11149,1)]
    ⟨Nat.prime_two, prime_59, prime_11149⟩ (by decide +kernel)

private theorem prime_5262349 : Nat.Prime 5262349 :=
  prime_of_certificate 5262349 2 [(2,2), (3,1), (7,1), (13,1), (61,1), (79,1)]
    ⟨Nat.prime_two, prime_3, prime_7, prime_13, prime_61, prime_79⟩ (by decide +kernel)

private theorem prime_5294539 : Nat.Prime 5294539 :=
  prime_of_certificate 5294539 2 [(2,1), (3,3), (98047,1)]
    ⟨Nat.prime_two, prime_3, prime_98047⟩ (by decide +kernel)

private theorem prime_7605427 : Nat.Prime 7605427 :=
  prime_of_certificate 7605427 2 [(2,1), (3,1), (17,1), (173,1), (431,1)]
    ⟨Nat.prime_two, prime_3, prime_17, prime_173, prime_431⟩ (by decide +kernel)

private theorem prime_13768747 : Nat.Prime 13768747 :=
  prime_of_certificate 13768747 3 [(2,1), (3,1), (71,1), (32321,1)]
    ⟨Nat.prime_two, prime_3, prime_71, prime_32321⟩ (by decide +kernel)

private theorem prime_17297083 : Nat.Prime 17297083 :=
  prime_of_certificate 17297083 2 [(2,1), (3,2), (11,1), (87359,1)]
    ⟨Nat.prime_two, prime_3, prime_11, prime_87359⟩ (by decide +kernel)

private theorem prime_136897687 : Nat.Prime 136897687 :=
  prime_of_certificate 136897687 5 [(2,1), (3,2), (7605427,1)]
    ⟨Nat.prime_two, prime_3, prime_7605427⟩ (by decide +kernel)

private theorem prime_138900901 : Nat.Prime 138900901 :=
  prime_of_certificate 138900901 2 [(2,2), (3,1), (5,2), (463003,1)]
    ⟨Nat.prime_two, prime_3, prime_5, prime_463003⟩ (by decide +kernel)

private theorem prime_207564997 : Nat.Prime 207564997 :=
  prime_of_certificate 207564997 2 [(2,2), (3,1), (17297083,1)]
    ⟨Nat.prime_two, prime_3, prime_17297083⟩ (by decide +kernel)

private theorem prime_328471733 : Nat.Prime 328471733 :=
  prime_of_certificate 328471733 2 [(2,2), (163,1), (503791,1)]
    ⟨Nat.prime_two, prime_163, prime_503791⟩ (by decide +kernel)

private theorem prime_587865631 : Nat.Prime 587865631 :=
  prime_of_certificate 587865631 6 [(2,1), (3,1), (5,1), (11,1), (137,1), (13003,1)]
    ⟨Nat.prime_two, prime_3, prime_5, prime_11, prime_137, prime_13003⟩ (by decide +kernel)

private theorem prime_821386123 : Nat.Prime 821386123 :=
  prime_of_certificate 821386123 2 [(2,1), (3,1), (136897687,1)]
    ⟨Nat.prime_two, prime_3, prime_136897687⟩ (by decide +kernel)

private theorem prime_6443700931 : Nat.Prime 6443700931 :=
  prime_of_certificate 6443700931 3 [(2,1), (3,3), (5,1), (23,1), (43,1), (59,1), (409,1)]
    ⟨Nat.prime_two, prime_3, prime_5, prime_23, prime_43, prime_59, prime_409⟩ (by decide +kernel)

private theorem prime_19610032459 : Nat.Prime 19610032459 :=
  prime_of_certificate 19610032459 3 [(2,1), (3,1), (8783,1), (372121,1)]
    ⟨Nat.prime_two, prime_3, prime_8783, prime_372121⟩ (by decide +kernel)

private theorem prime_72920724727 : Nat.Prime 72920724727 :=
  prime_of_certificate 72920724727 3 [(2,1), (3,1), (37,1), (328471733,1)]
    ⟨Nat.prime_two, prime_3, prime_37, prime_328471733⟩ (by decide +kernel)

private theorem prime_87074891647 : Nat.Prime 87074891647 :=
  prime_of_certificate 87074891647 3 [(2,1), (3,1), (19,2), (313,1), (128437,1)]
    ⟨Nat.prime_two, prime_3, prime_19, prime_313, prime_128437⟩ (by decide +kernel)

private theorem prime_163381083893 : Nat.Prime 163381083893 :=
  prime_of_certificate 163381083893 2 [(2,2), (13,1), (3371,1), (932051,1)]
    ⟨Nat.prime_two, prime_13, prime_3371, prime_932051⟩ (by decide +kernel)

private theorem prime_27692117028767 : Nat.Prime 27692117028767 :=
  prime_of_certificate 27692117028767 5 [(2,1), (83,1), (1201,1), (138900901,1)]
    ⟨Nat.prime_two, prime_83, prime_1201, prime_138900901⟩ (by decide +kernel)

private theorem prime_27692117028811 : Nat.Prime 27692117028811 :=
  prime_of_certificate 27692117028811 2 [(2,1), (3,4), (5,1), (13,1), (191,1), (13768747,1)]
    ⟨Nat.prime_two, prime_3, prime_5, prime_13, prime_191, prime_13768747⟩ (by decide +kernel)

private theorem prime_27692211750823 : Nat.Prime 27692211750823 :=
  prime_of_certificate 27692211750823 3 [(2,1), (3,2), (1873,1), (821386123,1)]
    ⟨Nat.prime_two, prime_3, prime_1873, prime_821386123⟩ (by decide +kernel)

private theorem prime_4097597584036441 : Nat.Prime 4097597584036441 :=
  prime_of_certificate 4097597584036441 17 [(2,3), (3,1), (5,1), (11,1), (19,1), (163381083893,1)]
    ⟨Nat.prime_two, prime_3, prime_5, prime_11, prime_19, prime_163381083893⟩ (by decide +kernel)

private theorem prime_24777746966340317 : Nat.Prime 24777746966340317 :=
  prime_of_certificate 24777746966340317 2 [(2,2), (13,1), (71,2), (103573,1), (912631,1)]
    ⟨Nat.prime_two, prime_13, prime_71, prime_103573, prime_912631⟩ (by decide +kernel)

private theorem prime_1180591620717411303883 : Nat.Prime 1180591620717411303883 :=
  prime_of_certificate 1180591620717411303883 2 [(2,1), (3,1), (13,1), (207564997,1), (72920724727,1)]
    ⟨Nat.prime_two, prime_3, prime_13, prime_207564997, prime_72920724727⟩ (by decide +kernel)

private theorem prime_1180591620717411308039 : Nat.Prime 1180591620717411308039 :=
  prime_of_certificate 1180591620717411308039 7 [(2,1), (71,1), (2029,1), (4097597584036441,1)]
    ⟨Nat.prime_two, prime_71, prime_2029, prime_4097597584036441⟩ (by decide +kernel)

private theorem prime_766853345536145713454806039 : Nat.Prime 766853345536145713454806039 :=
  prime_of_certificate 766853345536145713454806039 3 [(2,1), (3,1), (227789,1), (6443700931,1), (87074891647,1)]
    ⟨Nat.prime_two, prime_3, prime_227789, prime_6443700931, prime_87074891647⟩ (by decide +kernel)

private theorem prime_1393796574908163952336304275560667549815439 : Nat.Prime 1393796574908163952336304275560667549815439 :=
  prime_of_certificate 1393796574908163952336304275560667549815439 3 [(2,1), (3,2), (113,1), (2399,1), (587865631,1), (19610032459,1), (24777746966340317,1)]
    ⟨Nat.prime_two, prime_3, prime_113, prime_2399, prime_587865631, prime_19610032459, prime_24777746966340317⟩ (by decide +kernel)

theorem covered {p : ℕ} (h₀ : 3 ≤ p) (h₁ : p ≤ 2^70) : ∃ k, RoughPairWindow.Witness p k := by
  by_cases h0 : p ≤ 7
  · exact ⟨80, RoughPairWindow.cover (a := 3) (q := 7) (r := 11)
      (by omega) h0 (by decide) prime_7 prime_11 prime_79 (by decide) (by decide)⟩
  by_cases h1 : p ≤ 47
  · exact ⟨3434, RoughPairWindow.cover (a := 8) (q := 47) (r := 73)
      (by omega) h1 (by decide) prime_47 prime_73 prime_3433 (by decide) (by decide)⟩
  by_cases h2 : p ≤ 2293
  · exact ⟨5294540, RoughPairWindow.cover (a := 48) (q := 2293) (r := 2309)
      (by omega) h2 (by decide) prime_2293 prime_2309 prime_5294539 (by decide) (by decide)⟩
  by_cases h3 : p ≤ 5262329
  · exact ⟨27692211750824, RoughPairWindow.cover (a := 2294) (q := 5262329) (r := 5262349)
      (by omega) h3 (by decide) prime_5262329 prime_5262349 prime_27692211750823 (by decide) (by decide)⟩
  by_cases h4 : p ≤ 27692117028767
  · exact ⟨766853345536145713454806040, RoughPairWindow.cover (a := 5262330) (q := 27692117028767) (r := 27692117028811)
      (by omega) h4 (by decide) prime_27692117028767 prime_27692117028811 prime_766853345536145713454806039 (by decide) (by decide)⟩
  have h5 : p ≤ 1180591620717411303883 := h₁.trans (by decide)
  exact ⟨1393796574908163952336304275560667549815440, RoughPairWindow.cover (a := 27692117028768) (q := 1180591620717411303883) (r := 1180591620717411308039)
      (by omega) h5 (by decide) prime_1180591620717411303883 prime_1180591620717411308039 prime_1393796574908163952336304275560667549815439 (by decide) (by decide)⟩

end RoughPairRange

theorem OMA.solution : OMA.R_oeis_a242720_R1.H1 := fun _ h₀ h₁ => RoughPairRange.covered h₀ h₁
