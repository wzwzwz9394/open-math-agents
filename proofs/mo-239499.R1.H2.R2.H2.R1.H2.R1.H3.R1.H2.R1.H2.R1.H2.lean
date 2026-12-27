import OMAReductions.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2

private def powModFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, b, e, m =>
    if e == 0 then 1 % m
    else
      let half := powModFuel fuel b (e / 2) m
      let sq := (half * half) % m
      if e % 2 == 1 then (sq * (b % m)) % m else sq

private theorem powModFuel_eq (fuel b e m : ℕ) (he : e < 2 ^ fuel) :
    powModFuel fuel b e m = b ^ e % m := by
  induction fuel generalizing e with
  | zero =>
    have he0 : e = 0 := by omega
    subst he0
    simp [powModFuel]
  | succ fuel ih =>
    unfold powModFuel
    by_cases h0 : e = 0
    · subst h0
      simp
    · have hbeq : (e == 0) = false := beq_false_of_ne h0
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      have hlt : e / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      rw [ih (e / 2) hlt]
      by_cases hodd : e % 2 = 1
      · have hmod1 : (e % 2 == 1) = true := beq_iff_eq.mpr hodd
        simp only [hmod1, ↓reduceIte]
        have he : e = e / 2 + e / 2 + 1 := by omega
        conv_rhs => rw [he, pow_add, pow_add, pow_one]
        simp only [Nat.mul_mod, Nat.mod_mod]
      · have hmod0 : (e % 2 == 1) = false := beq_false_of_ne hodd
        simp only [hmod0, Bool.false_eq_true, ↓reduceIte]
        have he : e = e / 2 + e / 2 := by omega
        conv_rhs => rw [he, pow_add]
        simp only [Nat.mul_mod, Nat.mod_mod]

private def powListProd (L : List (ℕ × ℕ)) : ℕ :=
  (L.map (fun x => x.1 ^ x.2)).prod

private theorem prime_mem_powList {q : ℕ} (hq : q.Prime) (L : List (ℕ × ℕ))
    (hL : ∀ x ∈ L, x.1.Prime) (hd : q ∣ powListProd L) : ∃ x ∈ L, q = x.1 := by
  induction L with
  | nil => exact (hq.not_dvd_one hd).elim
  | cons x xs ih =>
    simp only [powListProd, List.map_cons, List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with h | h
    · have hqx : q ∣ x.1 := hq.dvd_of_dvd_pow h
      have hx : x.1.Prime := hL x (by simp)
      exact ⟨x, by simp, (Nat.prime_dvd_prime_iff_eq hq hx).mp hqx⟩
    · obtain ⟨y, hy, hqy⟩ := ih (fun z hz => hL z (by simp [hz])) h
      exact ⟨y, by simp [hy], hqy⟩

private theorem coprime_powList_of_forall {L : List (ℕ × ℕ)} {t : ℕ}
    (h : ∀ x ∈ L, x.1.Prime ∧ ¬ x.1 ∣ t) :
    Nat.Coprime (powListProd L) t := by
  induction L with
  | nil => simp [powListProd]
  | cons x xs ih =>
    simp only [powListProd, List.map_cons, List.prod_cons]
    have hx := h x (by simp)
    have hxs := ih (fun y hy => h y (by simp [hy]))
    exact ((hx.1.coprime_iff_not_dvd.mpr hx.2).pow_left x.2).mul_left hxs

private theorem zmod_cast_mod_of_dvd {p N x : ℕ} (hpN : p ∣ N) :
    ((x % N : ℕ) : ZMod p) = (x : ZMod p) := by
  have hdiv : x = N * (x / N) + x % N := (Nat.div_add_mod x N).symm
  have hN0 : (N : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff N p).mpr hpN
  conv_rhs => rw [hdiv]
  push_cast
  rw [hN0, zero_mul, zero_add]

private theorem pocklington_prime (fuel N a R : ℕ) (L : List (ℕ × ℕ))
    (hN2 : 2 ≤ N)
    (hfuel : N - 1 < 2 ^ fuel)
    (hF : powListProd L * R = N - 1)
    (hsq : N < powListProd L ^ 2)
    (hL : ∀ x ∈ L, x.1.Prime)
    (hferm : powModFuel fuel a (N - 1) N = 1)
    (hgcd : L.all (fun x => Nat.gcd (powModFuel fuel a ((N - 1) / x.1) N - 1) N == 1) = true) :
    N.Prime := by
  set F := powListProd L
  by_contra hnotprime
  let p := N.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpN : p ∣ N := Nat.minFac_dvd N
  let _ : Fact p.Prime := ⟨hp⟩
  have hferm' : a ^ (N - 1) % N = 1 := by
    rw [← powModFuel_eq fuel a (N - 1) N hfuel]; exact hferm
  have haN : (a : ZMod p) ^ (N - 1) = 1 := by
    have h1 := zmod_cast_mod_of_dvd (x := a ^ (N - 1)) hpN
    rw [hferm'] at h1
    push_cast at h1
    exact h1.symm
  have ha0 : (a : ZMod p) ≠ 0 := by
    intro h
    rw [h, zero_pow (by omega : N - 1 ≠ 0)] at haN
    exact zero_ne_one haN
  let d := orderOf (a : ZMod p)
  have hdN : d ∣ N - 1 := orderOf_dvd_of_pow_eq_one haN
  have hdp : d ∣ p - 1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ha0)
  obtain ⟨t, ht⟩ := hdN
  have hnotdvd : ∀ x ∈ L, x.1.Prime ∧ ¬ x.1 ∣ t := by
    intro x hx
    refine ⟨hL x hx, ?_⟩
    intro hxt
    obtain ⟨t', ht'⟩ := hxt
    have hxpos : 0 < x.1 := (hL x hx).pos
    have hdiv_eq : (N - 1) / x.1 = d * t' := by
      have : N - 1 = x.1 * (d * t') := by rw [ht, ht']; ring
      rw [this, Nat.mul_div_cancel_left _ hxpos]
    have hpow1 : (a : ZMod p) ^ ((N - 1) / x.1) = 1 := by
      rw [hdiv_eq, pow_mul, pow_orderOf_eq_one, one_pow]
    have hqlt : (N - 1) / x.1 < 2 ^ fuel := lt_of_le_of_lt (Nat.div_le_self _ _) hfuel
    rw [List.all_eq_true] at hgcd
    have hgcdx : Nat.gcd (a ^ ((N - 1) / x.1) % N - 1) N = 1 := by
      have h1 := beq_iff_eq.mp (hgcd x hx)
      rwa [powModFuel_eq fuel a ((N - 1) / x.1) N hqlt] at h1
    set v := a ^ ((N - 1) / x.1) % N
    have hvpos : 1 ≤ v := by
      by_contra hv0
      have hvz : v = 0 := by omega
      have h0 : ((v : ℕ) : ZMod p) = (1 : ZMod p) := by
        rw [zmod_cast_mod_of_dvd hpN]
        simpa using hpow1
      rw [hvz] at h0
      simp at h0
    have hvp : p ∣ v - 1 := by
      apply (ZMod.natCast_eq_zero_iff (v - 1) p).mp
      rw [Nat.cast_sub hvpos, zmod_cast_mod_of_dvd hpN]
      push_cast
      rw [hpow1, sub_self]
    have hp1 : p ∣ 1 := hgcdx ▸ Nat.dvd_gcd hvp hpN
    exact hp.not_dvd_one hp1
  have hcop : Nat.Coprime F t := coprime_powList_of_forall hnotdvd
  have hFd : F ∣ d := by
    have hF_dt : F ∣ d * t := ⟨R, by rw [← ht, ← hF]⟩
    exact hcop.dvd_of_dvd_mul_right hF_dt
  have hFp : F ∣ p - 1 := hFd.trans hdp
  have hp_pos : 0 < p - 1 := by have := hp.two_le; omega
  have hFle : F ≤ p - 1 := Nat.le_of_dvd hp_pos hFp
  have hp_sq : p ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hnotprime
  have hFlt : F < p := by omega
  have hFsq : F ^ 2 < p ^ 2 := Nat.pow_lt_pow_left hFlt (by decide)
  omega

private theorem prime_5 : Nat.Prime 5 := by norm_num

private theorem prime_19 : Nat.Prime 19 := by norm_num

private theorem prime_97 : Nat.Prime 97 := by norm_num

private theorem prime_181 : Nat.Prime 181 := by norm_num

private theorem prime_373 : Nat.Prime 373 := by norm_num

private theorem prime_653 : Nat.Prime 653 := by norm_num

private theorem prime_1493 : Nat.Prime 1493 := by norm_num

private theorem prime_2339 : Nat.Prime 2339 := by norm_num

private theorem prime_4507 : Nat.Prime 4507 := by norm_num

private theorem prime_6491 : Nat.Prime 6491 := by norm_num

private theorem prime_9871 : Nat.Prime 9871 := by norm_num

private theorem prime_13757 :
    Nat.Prime 13757 := by
  apply pocklington_prime 14 13757 2 76 [(181, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_181
  · decide +kernel
  · decide +kernel

private theorem prime_27043 :
    Nat.Prime 27043 := by
  apply pocklington_prime 15 27043 2 6 [(4507, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_4507
  · decide +kernel
  · decide +kernel

private theorem prime_1053421 :
    Nat.Prime 1053421 := by
  apply pocklington_prime 21 1053421 2 60 [(181, 1), (97, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_181
    · exact prime_97
  · decide +kernel
  · decide +kernel

private theorem prime_3494467 :
    Nat.Prime 3494467 := by
  apply pocklington_prime 22 3494467 2 1494 [(2339, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_2339
  · decide +kernel
  · decide +kernel

private theorem prime_1265955751 :
    Nat.Prime 1265955751 := by
  apply pocklington_prime 31 1265955751 2 6750 [(9871, 1), (19, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_9871
    · exact prime_19
  · decide +kernel
  · decide +kernel

private theorem prime_2976244409 :
    Nat.Prime 2976244409 := by
  apply pocklington_prime 32 2976244409 2 8 [(27043, 1), (13757, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_27043
    · exact prime_13757
  · decide +kernel
  · decide +kernel

private theorem prime_10856405213 :
    Nat.Prime 10856405213 := by
  apply pocklington_prime 34 10856405213 3 4484 [(6491, 1), (373, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_6491
    · exact prime_373
  · decide +kernel
  · decide +kernel

private theorem prime_349411383010507 :
    Nat.Prime 349411383010507 := by
  apply pocklington_prime 49 349411383010507 2 276006 [(1265955751, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1265955751
  · decide +kernel
  · decide +kernel

private theorem prime_6996402304983061 :
    Nat.Prime 6996402304983061 := by
  apply pocklington_prime 53 6996402304983061 3 3066060 [(3494467, 1), (653, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_3494467
    · exact prime_653
  · decide +kernel
  · decide +kernel

private theorem prime_298092192941655663743 :
    Nat.Prime 298092192941655663743 := by
  apply pocklington_prime 69 298092192941655663743 2 95078 [(2976244409, 1), (1053421, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2976244409
    · exact prime_1053421
  · decide +kernel
  · decide +kernel

private theorem prime_1103959148965448509169614606248578773 :
    Nat.Prime 1103959148965448509169614606248578773 := by
  apply pocklington_prime 120 1103959148965448509169614606248578773 2 3703415168546604 [(298092192941655663743, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_298092192941655663743
  · decide +kernel
  · decide +kernel

private theorem prime_117504538593074400427737928388882587654502667373845200897650126031087933453 :
    Nat.Prime 117504538593074400427737928388882587654502667373845200897650126031087933453 := by
  apply pocklington_prime 247 117504538593074400427737928388882587654502667373845200897650126031087933453 2 304624331614411328717332 [(1103959148965448509169614606248578773, 1), (349411383010507, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_1103959148965448509169614606248578773
    · exact prime_349411383010507
  · decide +kernel
  · decide +kernel

private theorem prime_35993126664437718810407630916759088734323436637974385714486768965109218225994573424912131172711081 :
    Nat.Prime 35993126664437718810407630916759088734323436637974385714486768965109218225994573424912131172711081 := by
  apply pocklington_prime 325 35993126664437718810407630916759088734323436637974385714486768965109218225994573424912131172711081 2 306312650518838066156360 [(117504538593074400427737928388882587654502667373845200897650126031087933453, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_117504538593074400427737928388882587654502667373845200897650126031087933453
  · decide +kernel
  · decide +kernel

private theorem prime_1772157584450255523349230115817550492923148726307306855038470556766117468575068817148973690419602784117 :
    Nat.Prime 1772157584450255523349230115817550492923148726307306855038470556766117468575068817148973690419602784117 := by
  apply pocklington_prime 340 1772157584450255523349230115817550492923148726307306855038470556766117468575068817148973690419602784117 3 49236 [(35993126664437718810407630916759088734323436637974385714486768965109218225994573424912131172711081, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_35993126664437718810407630916759088734323436637974385714486768965109218225994573424912131172711081
  · decide +kernel
  · decide +kernel

private theorem dvd_residual {r B R : ℕ} (hr : r.Prime) (hr8 : r % 8 = 1)
    (L : List (ℕ × ℕ)) (hB : B = powListProd L * R)
    (hpr : ∀ x ∈ L, x.1.Prime) (hres : ∀ x ∈ L, x.1 % 8 = 5)
    (hd : r ∣ B) : r ∣ R := by
  rw [hB] at hd
  rcases hr.dvd_mul.mp hd with hd | hd
  · obtain ⟨x, hx, rfl⟩ := prime_mem_powList hr L hpr hd
    have hh := hres x hx
    omega
  · exact hd

private theorem window : OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro r hr hr8
  constructor
  · apply dvd_residual hr hr8 [(5, 1), (1493, 1), (6996402304983061, 1)]
    · decide +kernel
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact prime_5
      · exact prime_1493
      · exact prime_6996402304983061
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> decide +kernel
  · intro hd
    apply hr.not_dvd_one
    apply dvd_residual hr hr8 [(10856405213, 1), (1772157584450255523349230115817550492923148726307306855038470556766117468575068817148973690419602784117, 1)] _ _ _ hd
    · decide +kernel
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact prime_10856405213
      · exact prime_1772157584450255523349230115817550492923148726307306855038470556766117468575068817148973690419602784117
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> decide +kernel

end OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2

theorem OMA.solution : OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 :=
  OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2.window
