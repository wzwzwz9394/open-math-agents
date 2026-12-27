import OMAReductions.R_oeis_a213653_R1_H2_R1
-- Credit: @survexman, @Pampasgras, @Alienchisel
-- Source: https://github.com/ddanila/lefttosolve/blob/0d972d4b2a526e049c7d499b66571f38fb73f92d/proofs/oeis-a241100.R1.H1.R1.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1.H1.lean

/-!
For each of 272 exponents and each of the two allowed leading digits,
exclude the antecedent by a proper divisor (419 cases) or a base-two
Fermat test (118 cases), or exhibit two positions that yield three times
a prime (7 cases). The positions can coincide, as they do for k = 43.

The modular arithmetic, Pocklington tests and point-count argument
are adapted from @Pampasgras, @survexman and @Alienchisel via our
A241100 interval proof. The data are new. PARI/GP supplied primality
certificates which are checked below in homogeneous coordinates.
-/

namespace SemiprimeCert

/-- Modular exponentiation `acc * b ^ e % m` by repeated squaring, with fuel. -/
def powMod (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc % m
  | fuel + 1, b, e, acc =>
    match e == 0 with
    | true => acc % m
    | false =>
      powMod m fuel (b * b % m) (e / 2)
        (match e % 2 == 1 with | true => acc * b % m | false => acc)

theorem powMod_eq (m : ℕ) : ∀ fuel b e acc, e < 2 ^ fuel →
    powMod m fuel b e acc = acc * b ^ e % m := by
  intro fuel
  induction fuel with
  | zero =>
    intro b e acc he
    have : e = 0 := by simpa using he
    subst this; simp [powMod]
  | succ f ih =>
    intro b e acc he
    by_cases h0 : e = 0
    · subst h0; simp [powMod]
    · have hbeq0 : (e == 0) = false := beq_false_of_ne h0
      simp only [powMod, hbeq0]
      rw [ih _ _ _ (by rw [pow_succ] at he; omega)]
      have he' : b ^ e = (b * b) ^ (e / 2) * b ^ (e % 2) := by
        rw [← pow_two, ← pow_mul, ← pow_add]; congr 1; omega
      have hsq : (b * b % m) ^ (e / 2) ≡ (b * b) ^ (e / 2) [MOD m] := (Nat.mod_modEq _ _).pow _
      rw [he']
      by_cases h1 : e % 2 = 1
      · simp only [h1, pow_one, beq_self_eq_true]
        have := ((Nat.mod_modEq (acc * b) m).mul hsq)
        calc acc * b % m * (b * b % m) ^ (e / 2) % m = acc * b * (b * b) ^ (e / 2) % m := this
          _ = acc * ((b * b) ^ (e / 2) * b) % m := by ring_nf
      · have h1' : e % 2 = 0 := by omega
        simp only [h1', pow_zero, mul_one]
        exact (Nat.ModEq.refl acc).mul hsq

/-- Product of the prime powers `f ^ e` of a factor list. -/
def prodF : List (ℕ × ℕ) → ℕ
  | [] => 1
  | x :: r => x.1 ^ x.2 * prodF r

/-- Each prime power is coprime to the product of the later ones. -/
def copChain : List (ℕ × ℕ) → Bool
  | [] => true
  | x :: r => (Nat.gcd (x.1 ^ x.2) (prodF r) == 1) && copChain r

theorem pow_dvd_prodF : ∀ fs : List (ℕ × ℕ), ∀ x ∈ fs, x.1 ^ x.2 ∣ prodF fs
  | [], _, hx => absurd hx List.not_mem_nil
  | y :: r, x, hx => by
    simp only [prodF]
    rcases List.mem_cons.1 hx with rfl | h
    · exact dvd_mul_right _ _
    · exact (pow_dvd_prodF r x h).mul_left _

theorem prodF_dvd (m : ℕ) : ∀ fs : List (ℕ × ℕ), copChain fs = true →
    (∀ x ∈ fs, x.1 ^ x.2 ∣ m) → prodF fs ∣ m
  | [], _, _ => one_dvd _
  | x :: r, h, hd => by
    simp only [copChain, Bool.and_eq_true, beq_iff_eq] at h
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd h.1 (hd x List.mem_cons_self)
      (prodF_dvd m r h.2 (fun y hy => hd y (List.mem_cons_of_mem _ hy)))

/-- Pocklington's test: `F = prodF fs` divides `p - 1`, `F ^ 2 > p`, `a ^ (p - 1) ≡ 1`, and
`a ^ ((p - 1) / f) - 1` is coprime to `p` for each prime `f` of `fs`. -/
def pockOK (p a : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  let F := prodF fs
  Nat.ble 3 p && Nat.blt p (2 ^ 1024) && ((p - 1) % F == 0) &&
    Nat.blt p (F * F) && (powMod p 1024 a (p - 1) 1 == 1) && copChain fs &&
    fs.all (fun x => Nat.gcd (powMod p 1024 a ((p - 1) / x.1) 1 + p - 1) p == 1)

theorem pock_sound (p a : ℕ) (fs : List (ℕ × ℕ)) (h : pockOK p a fs = true)
    (hfs : ∀ x ∈ fs, x.1.Prime) : p.Prime := by
  simp only [pockOK, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, beq_iff_eq,
    List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h3, hbig⟩, hdiv⟩, hsq⟩, hpow⟩, hcop⟩, hall⟩ := h
  have hpm : ∀ k, k ≤ p - 1 → powMod p 1024 a k 1 = a ^ k % p := fun k hk => by
    rw [powMod_eq _ _ _ _ _ (by omega), one_mul]
  by_contra hnp
  have hq : p.minFac.Prime := Nat.minFac_prime (by omega)
  have hqp : p.minFac ∣ p := Nat.minFac_dvd p
  have hsq' : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
  have : Fact p.minFac.Prime := ⟨hq⟩
  have hmodq : ∀ k, k ≤ p - 1 → powMod p 1024 a k 1 ≡ a ^ k [MOD p.minFac] := fun k hk => by
    rw [hpm k hk]; exact (Nat.mod_modEq _ _).of_dvd hqp
  have hapow : (a : ZMod p.minFac) ^ (p - 1) = 1 := by
    have h1 : a ^ (p - 1) ≡ 1 [MOD p.minFac] := (hmodq _ le_rfl).symm.trans (by rw [hpow])
    have h2 := (ZMod.natCast_eq_natCast_iff _ _ _).2 h1
    push_cast at h2
    exact h2
  have hne : (a : ZMod p.minFac) ≠ 0 := by
    intro h0; rw [h0, zero_pow (by omega)] at hapow; exact zero_ne_one hapow
  have hoq : orderOf (a : ZMod p.minFac) ∣ p.minFac - 1 := ZMod.orderOf_dvd_card_sub_one hne
  have hop : orderOf (a : ZMod p.minFac) ∣ p - 1 := orderOf_dvd_of_pow_eq_one hapow
  have key : ∀ x ∈ fs, x.1 ^ x.2 ∣ p.minFac - 1 := by
    intro x hx
    have hg := hall x hx
    obtain ⟨t, ht⟩ := hop
    have hnd : ¬ x.1 ∣ t := by
      rintro ⟨s, rfl⟩
      have hdivk : (p - 1) / x.1 = orderOf (a : ZMod p.minFac) * s := by
        rw [ht, show orderOf (a : ZMod p.minFac) * (x.1 * s) =
          (orderOf (a : ZMod p.minFac) * s) * x.1 by ring, Nat.mul_div_cancel _ (hfs x hx).pos]
      have hone : (a : ZMod p.minFac) ^ ((p - 1) / x.1) = 1 := by
        rw [hdivk, pow_mul, pow_orderOf_eq_one, one_pow]
      have h1 : a ^ ((p - 1) / x.1) ≡ 1 [MOD p.minFac] := by
        have hone' : ((a ^ ((p - 1) / x.1) : ℕ) : ZMod p.minFac) = ((1 : ℕ) : ZMod p.minFac) := by
          push_cast; exact hone
        exact (ZMod.natCast_eq_natCast_iff _ _ _).1 hone'
      have h2 := (hmodq _ (Nat.div_le_self _ _)).trans h1
      have h3 : powMod p 1024 a ((p - 1) / x.1) 1 + p - 1 ≡ 0 [MOD p.minFac] := by
        apply Nat.ModEq.add_right_cancel' 1
        rw [show powMod p 1024 a ((p - 1) / x.1) 1 + p - 1 + 1 =
          powMod p 1024 a ((p - 1) / x.1) 1 + p by omega]
        calc powMod p 1024 a ((p - 1) / x.1) 1 + p ≡ 1 + 0 [MOD p.minFac] :=
              h2.add ((Nat.modEq_zero_iff_dvd).2 hqp)
          _ = 0 + 1 := by ring
      have h4 := Nat.dvd_gcd ((Nat.modEq_zero_iff_dvd).1 h3) hqp
      rw [hg] at h4
      exact hq.one_lt.ne' (Nat.dvd_one.1 h4)
    have hcopt : Nat.Coprime (x.1 ^ x.2) t :=
      Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd (hfs x hx)).2 hnd)
    have h1 : x.1 ^ x.2 ∣ orderOf (a : ZMod p.minFac) * t :=
      ht ▸ (pow_dvd_prodF fs x hx).trans (Nat.dvd_of_mod_eq_zero hdiv)
    exact (hcopt.dvd_of_dvd_mul_right h1).trans hoq
  have hFq : prodF fs ∣ p.minFac - 1 := prodF_dvd _ fs hcop key
  have hFle : prodF fs ≤ p.minFac - 1 := Nat.le_of_dvd (by have := hq.two_le; omega) hFq
  have hm := Nat.mul_le_mul hFle hFle
  have h2 := hq.two_le
  have : (p.minFac - 1) * (p.minFac - 1) < p.minFac ^ 2 := by
    rw [pow_two]; exact Nat.mul_lt_mul'' (by omega) (by omega)
  omega

/-- Check that `p` has no odd divisor `≥ d` up to `√p`, with fuel. -/
def oddNoDiv (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, d =>
    match Nat.blt p (d * d) with
    | true => true
    | false =>
      match p % d == 0 with
      | true => false
      | false => oddNoDiv p fuel (d + 2)

theorem oddNoDiv_sound (p : ℕ) : ∀ fuel d, oddNoDiv p fuel d = true →
    ∀ k, d ≤ k → k * k ≤ p → k % 2 = 1 → d % 2 = 1 → ¬ k ∣ p := by
  intro fuel
  induction fuel with
  | zero => intro d h; simp [oddNoDiv] at h
  | succ f ih =>
    intro d h k hdk hk2 hkodd hdodd hdvd
    simp only [oddNoDiv] at h
    by_cases hlt : p < d * d
    · have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · have hblt : Nat.blt p (d * d) = false := by
        cases hb : Nat.blt p (d * d)
        · rfl
        · rw [Nat.blt_eq] at hb; exact absurd hb hlt
      simp only [hblt] at h
      by_cases hmod : p % d = 0
      · have hbeq : (p % d == 0) = true := beq_iff_eq.2 hmod
        simp [hbeq] at h
      · have hbeq : (p % d == 0) = false := beq_false_of_ne hmod
        simp only [hbeq] at h
        have hkne : k ≠ d := by
          intro heq; subst heq
          exact hmod (Nat.mod_eq_zero_of_dvd hdvd)
        exact ih (d + 2) h k (by omega) hk2 hkodd (by omega) hdvd

/-- Small primes by short-circuiting odd trial division (covers all `p < 10 ^ 6`). -/
def smallOK (p : ℕ) : Bool :=
  (p == 2) || (Nat.ble 3 p && (p % 2 != 0) && oddNoDiv p 505 3)

theorem small_sound (p : ℕ) (h : smallOK p = true) : p.Prime := by
  simp only [smallOK, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    Nat.ble_eq, bne_iff_ne, ne_eq] at h
  rcases h with rfl | ⟨⟨h3, hodd⟩, hnd⟩
  · exact Nat.prime_two
  · by_contra hnp
    have hq : p.minFac.Prime := Nat.minFac_prime (by omega)
    have hqp : p.minFac ∣ p := Nat.minFac_dvd p
    have hsq : p.minFac * p.minFac ≤ p := by
      simpa [pow_two] using Nat.minFac_sq_le_self (by omega) hnp
    have hqne2 : p.minFac ≠ 2 := by
      intro h2; rw [h2] at hqp
      exact hodd (Nat.mod_eq_zero_of_dvd hqp)
    have hq3 : 3 ≤ p.minFac := by have := hq.two_le; omega
    have hqodd : p.minFac % 2 = 1 := by
      rcases Nat.Prime.eq_two_or_odd hq with h2 | ho
      · exact absurd h2 hqne2
      · exact ho
    exact oddNoDiv_sound p 505 3 hnd p.minFac hq3 hsq hqodd rfl hqp

/-- Entries checked in order; every factor is a small prime or an earlier entry (`acc`). -/
def seqOK : List (ℕ × ℕ × List (ℕ × ℕ)) → List ℕ → Bool
  | [], _ => true
  | x :: r, acc => pockOK x.1 x.2.1 x.2.2 && x.2.2.all (fun f => smallOK f.1 || acc.contains f.1) &&
      seqOK r (x.1 :: acc)

theorem seq_sound : ∀ (L : List (ℕ × ℕ × List (ℕ × ℕ))) (acc : List ℕ), seqOK L acc = true →
    (∀ p ∈ acc, p.Prime) → ∀ x ∈ L, x.1.Prime
  | [], _, _, _ => fun _ hx => absurd hx List.not_mem_nil
  | x :: r, acc, h, hacc => by
    simp only [seqOK, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
      List.contains_iff_mem] at h
    obtain ⟨⟨hp, hfs⟩, hr⟩ := h
    have hx : x.1.Prime := pock_sound _ _ _ hp (fun f hf => (hfs f hf).elim (small_sound _) (hacc _))
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hx
    · exact seq_sound r (x.1 :: acc) hr (fun p hp => (List.mem_cons.1 hp).elim (· ▸ hx) (hacc p)) y hy

end SemiprimeCert

namespace MO239499


open WeierstrassCurve

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private abbrev RawPoint (N : ℕ) := Option (ZMod N × ZMod N)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private def shortCurve {N : ℕ} (a b : ZMod N) : WeierstrassCurve.Affine (ZMod N) :=
  ⟨0, 0, 0, a, b⟩

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private def coordinates {p : ℕ} {W : WeierstrassCurve.Affine (ZMod p)} :
    W.Point → RawPoint p
  | .zero => none
  | .some x y _ => some (x, y)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private def reducePoint {N p : ℕ} (f : ZMod N →+* ZMod p) (P : RawPoint N) : RawPoint p :=
  P.map fun v => (f v.1, f v.2)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private def affineResult {N : ℕ} (x u y t : ZMod N) : RawPoint N :=
  let z := t ^ 2 - x - u
  some (z, -(t * (z - x) + y))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private def checkedStep {N : ℕ} (x u y num den : ZMod N) : Option (RawPoint N) :=
  if den.val.Coprime N then some (affineResult x u y (num * den⁻¹)) else none

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private def checkedAdd {N : ℕ} (a : ZMod N) :
    RawPoint N → RawPoint N → Option (RawPoint N)
  | none, Q => some Q
  | P, none => some P
  | some (x, y), some (u, v) =>
    if x = u then
      if y = -v then some none
      else if y = v then checkedStep x u y (3 * x ^ 2 + a) (2 * y)
      else none
    else checkedStep x u y (y - v) (x - u)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem inverse_reduces {N p : ℕ} [NeZero N] [Fact p.Prime]
    (f : ZMod N →+* ZMod p) {z : ZMod N} (hc : z.val.Coprime N) :
    f z ≠ 0 ∧ f z⁻¹ = (f z)⁻¹ := by
  have hmul : z * z⁻¹ = 1 := by
    rw [← ZMod.natCast_zmod_val z]
    exact ZMod.coe_mul_inv_eq_one z.val hc
  have hm : f z * f z⁻¹ = 1 := by
    simpa only [map_mul, map_one] using congrArg f hmul
  have hn : f z ≠ 0 := by
    intro h
    rw [h, zero_mul] at hm
    exact zero_ne_one hm
  exact ⟨hn, mul_left_cancel₀ hn (hm.trans (mul_inv_cancel₀ hn).symm)⟩

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem affineResult_correct {N p : ℕ} [NeZero N] [Fact p.Prime]
    (f : ZMod N →+* ZMod p) {a b x u y v num den : ZMod N}
    (hP : (shortCurve (f a) (f b)).Nonsingular (f x) (f y))
    (hQ : (shortCurve (f a) (f b)).Nonsingular (f u) (f v))
    (hc : den.val.Coprime N)
    (hxy : ¬ (f x = f u ∧ f y = (shortCurve (f a) (f b)).negY (f u) (f v)))
    (hs : (shortCurve (f a) (f b)).slope (f x) (f u) (f y) (f v) =
      f num / f den) :
    coordinates (Affine.Point.some _ _ hP + Affine.Point.some _ _ hQ) =
      reducePoint f (affineResult x u y (num * den⁻¹)) := by
  rw [Affine.Point.add_some hxy]
  simp only [coordinates, Affine.addY, Affine.negAddY, Affine.addX, Affine.negY]
  rw [hs]
  simp [reducePoint, affineResult, shortCurve, div_eq_mul_inv, (inverse_reduces f hc).2]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem checkedAdd_correct {N p : ℕ} [NeZero N] [Fact p.Prime]
    (f : ZMod N →+* ZMod p) {a b : ZMod N}
    {U V R : RawPoint N} (P Q : (shortCurve (f a) (f b)).Point)
    (hP : coordinates P = reducePoint f U) (hQ : coordinates Q = reducePoint f V)
    (hc : checkedAdd a U V = some R) :
    coordinates (P + Q) = reducePoint f R := by
  rcases U with _ | ⟨x, y⟩
  · have : P = 0 := by cases P <;> simp_all [coordinates, reducePoint, Affine.Point.zero_def]
    subst P
    simp only [checkedAdd, Option.some.injEq] at hc
    simpa [hc] using hQ
  rcases V with _ | ⟨u, v⟩
  · have : Q = 0 := by cases Q <;> simp_all [coordinates, reducePoint, Affine.Point.zero_def]
    subst Q
    simp only [checkedAdd, Option.some.injEq] at hc
    simpa [hc] using hP
  cases P with
  | zero => simp [coordinates, reducePoint] at hP
  | some x' y' hx' =>
    cases Q with
    | zero => simp [coordinates, reducePoint] at hQ
    | some u' v' hu' =>
      simp only [coordinates, reducePoint, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hP hQ
      rcases hP with ⟨rfl, rfl⟩
      rcases hQ with ⟨rfl, rfl⟩
      by_cases hx : x = u
      · subst u
        by_cases hy : y = -v
        · subst y
          simp [checkedAdd] at hc
          subst R
          rw [Affine.Point.add_of_Y_eq rfl (by simp [Affine.negY, shortCurve])]
          rfl
        · by_cases hev : y = v
          · subst v
            by_cases hden : (2 * y).val.Coprime N
            · simp only [checkedAdd, if_true, if_neg hy, checkedStep, if_pos hden,
                Option.some.injEq] at hc
              subst R
              have hd := (inverse_reduces f hden).1
              have hyy : f y ≠ (shortCurve (f a) (f b)).negY (f x) (f y) := by
                intro he
                apply hd
                simp [shortCurve, Affine.negY] at he
                rw [map_mul, map_ofNat]
                linear_combination he
              apply affineResult_correct f hx' hu' hden (fun hh => hyy hh.2)
              rw [Affine.slope_of_Y_ne rfl hyy]
              simp [shortCurve, Affine.negY, sub_eq_add_neg, two_mul, map_ofNat]
            · simp [checkedAdd, hy, checkedStep, hden] at hc
          · simp [checkedAdd, hy, hev] at hc
      · by_cases hden : (x - u).val.Coprime N
        · simp only [checkedAdd, if_neg hx, checkedStep, if_pos hden, Option.some.injEq] at hc
          subst R
          have hd := (inverse_reduces f hden).1
          have hxx : f x ≠ f u := by
            intro he
            apply hd
            rw [map_sub, he, sub_self]
          exact affineResult_correct f hx' hu' hden (fun hh => hxx hh.1)
            (by rw [Affine.slope_of_X_ne hxx, map_sub, map_sub])
        · simp [checkedAdd, hx, checkedStep, hden] at hc

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private def checkedMul {N : ℕ} (a : ZMod N) (P : RawPoint N) (n : ℕ) :
    Option (RawPoint N) :=
  Nat.binaryRec (some none) (fun bit _ R => do
    let Q ← R
    let T ← checkedAdd a Q Q
    if bit then checkedAdd a T P else some T) n

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem checkedMul_correct {N p : ℕ} [NeZero N] [Fact p.Prime]
    (f : ZMod N →+* ZMod p) {a b : ZMod N} {P : RawPoint N}
    (P' : (shortCurve (f a) (f b)).Point)
    (hP : coordinates P' = reducePoint f P) (n : ℕ) :
    ∀ {R}, checkedMul a P n = some R → coordinates (n • P') = reducePoint f R := by
  induction n using Nat.binaryRec with
  | zero =>
    intro R h
    simp only [checkedMul, Nat.binaryRec_zero, Option.some.injEq] at h
    subst R
    rw [zero_nsmul]
    rfl
  | bit bit n ih =>
    intro R h
    rw [checkedMul, Nat.binaryRec_eq bit n (Or.inl rfl)] at h
    change (do
      let Q ← checkedMul a P n
      let T ← checkedAdd a Q Q
      if bit then checkedAdd a T P else some T) = some R at h
    cases hQ : checkedMul a P n with
    | none => simp [hQ] at h
    | some Q =>
      have hQ' := ih hQ
      cases hT : checkedAdd a Q Q with
      | none => simp [hQ, hT] at h
      | some T =>
        have hT' := checkedAdd_correct f (n • P') (n • P') hQ' hQ' hT
        cases bit
        · simp [hQ, hT, Bind.bind, Option.bind] at h
          subst R
          simpa only [Nat.bit_false, two_mul, add_nsmul] using hT'
        · simp [hQ, hT, Bind.bind, Option.bind] at h
          have hR := checkedAdd_correct f (n • P' + n • P') P' hT' hP h
          simpa only [Nat.bit_true, two_mul, add_nsmul, one_nsmul] using hR

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private def pointTag {p : ℕ} (a b : ZMod p) :
    (shortCurve a b).Point → Option (ZMod p × Bool)
  | .zero => none
  | .some x y _ => some (x, decide (y.val ≤ (-y).val))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem pointTag_injective {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
    Function.Injective (pointTag a b) := by
  intro P Q h
  rcases P with _ | ⟨x, y, hy⟩ <;> rcases Q with _ | ⟨u, v, hv⟩
  · rfl
  · simp [pointTag] at h
  · simp [pointTag] at h
  simp only [pointTag, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, hb⟩ := h
  rcases Affine.Y_eq_of_X_eq hy.1 hv.1 rfl with e | e
  · subst v
    rfl
  · have hn : y = -v := by simpa [shortCurve, Affine.negY] using e
    rw [hn, neg_neg] at hb
    have hi : (-v).val ≤ v.val ↔ v.val ≤ (-v).val := by
      simpa only [decide_eq_decide] using hb
    have hvv : -v = v := ZMod.val_injective p (by omega)
    simp only [Affine.Point.some.injEq]
    exact ⟨trivial, hn.trans hvv⟩

structure Triple (N : ℕ) where
  x : ZMod N
  y : ZMod N
  z : ZMod N

variable {N : ℕ}

/-- Homogeneous coordinates for the usual affine slope formula. -/
def slopeStep (P : Triple N) (u s t : ZMod N) : Triple N :=
  let t₂ := t * t
  let w := s * s * P.z - (P.x + u) * t₂
  ⟨t * w, s * (P.x * t₂ - w) - P.y * t * t₂, P.z * t * t₂⟩

def twice (a : ZMod N) (P : Triple N) : Triple N :=
  slopeStep P P.x (3 * P.x * P.x + a * P.z * P.z) (2 * P.y * P.z)

def plusBase (v : ZMod N) (P : Triple N) : Triple N :=
  slopeStep P (v * P.z) (P.y - v * P.z) (P.x - v * P.z)

def partialPoint (a v : ZMod N) : ℕ → ℕ → Triple N
  | 0, _ => ⟨0, 0, 0⟩
  | t+1, n =>
    if n = 1 then ⟨v,v,1⟩ else
      let U := twice a (partialPoint a v t (n / 2))
      if n % 2 = 0 then U else plusBase v U

def lastTest (N q A V : ℕ) : Bool :=
  let a : ZMod N := A
  let v : ZMod N := V
  let P := twice a (partialPoint a v (q.log2 + 1) (q / 2))
  (P.z.val.gcd N == 1) && (P.x == v * P.z) && (P.y == -(v * P.z))

variable {p : ℕ} [Fact p.Prime]

private def readPoint (f : ZMod N →+* ZMod p) (P : Triple N) : RawPoint p :=
  some (f P.x / f P.z, f P.y / f P.z)

private theorem readSlope (f : ZMod N →+* ZMod p) (P : Triple N) (u s t : ZMod N)
    (hz : f P.z ≠ 0) (ht : f t ≠ 0) :
    affineResult (f P.x / f P.z) (f u / f P.z) (f P.y / f P.z) (f s / f t) =
      readPoint f (slopeStep P u s t) := by
  simp only [affineResult, readPoint, slopeStep, map_mul, map_add, map_sub,
    Option.some.injEq, Prod.mk.injEq]
  constructor <;> field_simp <;> ring

private theorem factorNZ (f : ZMod N →+* ZMod p) (P : Triple N) (u s t : ZMod N)
    (h : f (slopeStep P u s t).z ≠ 0) : f P.z ≠ 0 ∧ f t ≠ 0 := by
  simp only [slopeStep, map_mul, mul_ne_zero_iff] at h
  exact ⟨h.1.1, h.1.2⟩

private theorem nz_coprime (d : ZMod p) (hd : d ≠ 0) : d.val.Coprime p := by
  apply (ZMod.isUnit_iff_coprime _ _).mp
  rw [ZMod.natCast_zmod_val]
  exact isUnit_iff_ne_zero.mpr hd

private theorem readTwice (f : ZMod N →+* ZMod p) (a : ZMod N) (P : Triple N)
    (h : f (twice a P).z ≠ 0) :
    f P.z ≠ 0 ∧ checkedAdd (f a) (readPoint f P) (readPoint f P) =
      some (readPoint f (twice a P)) := by
  obtain ⟨hz, ht⟩ := factorNZ f P P.x (3 * P.x * P.x + a * P.z * P.z) (2 * P.y * P.z) h
  refine ⟨hz, ?_⟩
  have hn := ht
  simp only [map_mul, map_ofNat, mul_ne_zero_iff] at hn
  have hd : 2 * (f P.y / f P.z) ≠ 0 := mul_ne_zero hn.1.1 (div_ne_zero hn.1.2 hz)
  have he : f P.y / f P.z ≠ -(f P.y / f P.z) := by
    intro he
    exact hd (by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp he)
  have hs : (3 * (f P.x / f P.z)^2 + f a) * (2 * (f P.y / f P.z))⁻¹ =
      f (3 * P.x * P.x + a * P.z * P.z) / f (2 * P.y * P.z) := by
    simp only [map_add, map_mul, map_ofNat, ← div_eq_mul_inv]
    field_simp
  change checkedAdd (f a) (some _) (some _) = _
  rw [checkedAdd, if_pos rfl, if_neg he, if_pos rfl, checkedStep,
    if_pos (nz_coprime _ hd), hs, readSlope f P _ _ _ hz ht]
  rfl

private theorem readPlus (f : ZMod N →+* ZMod p) (a v : ZMod N) (P : Triple N)
    (h : f (plusBase v P).z ≠ 0) :
    f P.z ≠ 0 ∧ checkedAdd (f a) (readPoint f P) (some (f v, f v)) =
      some (readPoint f (plusBase v P)) := by
  obtain ⟨hz, ht⟩ := factorNZ f P (v * P.z) (P.y - v * P.z) (P.x - v * P.z) h
  refine ⟨hz, ?_⟩
  have hn := ht
  rw [map_sub, map_mul] at hn
  have he : f P.x / f P.z ≠ f v := fun e => hn (sub_eq_zero.mpr ((div_eq_iff hz).mp e))
  have hd := sub_ne_zero.mpr he
  have hs : (f P.y / f P.z - f v) * (f P.x / f P.z - f v)⁻¹ =
      f (P.y - v * P.z) / f (P.x - v * P.z) := by
    rw [← div_eq_mul_inv, div_eq_div_iff hd ht, map_sub, map_sub, map_mul]
    field_simp
  have hu : f (v * P.z) / f P.z = f v := by rw [map_mul, mul_div_cancel_right₀ _ hz]
  have hw := readSlope f P (v * P.z) (P.y - v * P.z) _ hz ht
  rw [hu] at hw
  change checkedAdd (f a) (some _) (some _) = _
  rw [checkedAdd, if_neg he, checkedStep, if_pos (nz_coprime _ hd), hs, hw]
  rfl

private theorem mulBit {r : ℕ} {a : ZMod r} {V Q T : RawPoint r} (n : ℕ) (b : Bool)
    (hq : checkedMul a V n = some Q) (ht : checkedAdd a Q Q = some T) :
    checkedMul a V (Nat.bit b n) = if b then checkedAdd a T V else some T := by
  rw [checkedMul, Nat.binaryRec_eq b n (Or.inl rfl)]
  change (do
    let P ← checkedMul a V n
    let S ← checkedAdd a P P
    if b then checkedAdd a S V else some S) = _
  rw [hq]
  simp [ht, Bind.bind, Option.bind]

private theorem readPartial (f : ZMod N →+* ZMod p) (a v : ZMod N) (t n : ℕ)
    (hn : 0 < n) (h : f (partialPoint a v t n).z ≠ 0) :
    checkedMul (f a) (some (f v, f v)) n = some (readPoint f (partialPoint a v t n)) := by
  induction t generalizing n with
  | zero => simp [partialPoint] at h
  | succ t ih =>
    rw [partialPoint] at h ⊢
    by_cases hn1 : n = 1
    · subst n
      have hh := mulBit (a := f a) (V := some (f v, f v)) (Q := none) (T := none)
        0 true (by simp [checkedMul]) (by rfl)
      simpa [Nat.bit_true, readPoint, checkedAdd] using hh
    rw [if_neg hn1] at h ⊢
    let P := partialPoint a v t (n / 2)
    have hpos : 0 < n / 2 := by omega
    by_cases hpar : n % 2 = 0
    · change f (if n % 2 = 0 then twice a P else plusBase v (twice a P)).z ≠ 0 at h
      rw [if_pos hpar] at h
      obtain ⟨hz, ht⟩ := readTwice f a P h
      have hm := mulBit (n / 2) false (ih (n / 2) hpos hz) ht
      rw [show Nat.bit false (n / 2) = n by change 2 * (n / 2) = n; omega] at hm
      simpa only [hpar, if_true, Bool.false_eq_true, if_false] using hm
    · change f (if n % 2 = 0 then twice a P else plusBase v (twice a P)).z ≠ 0 at h
      rw [if_neg hpar] at h
      obtain ⟨hu, ha⟩ := readPlus f a v (twice a P) h
      obtain ⟨hz, ht⟩ := readTwice f a P hu
      have hm := mulBit (n / 2) true (ih (n / 2) hpos hz) ht
      rw [show Nat.bit true (n / 2) = n by change 2 * (n / 2) + 1 = n; omega] at hm
      simpa only [hpar, if_false] using hm.trans ha

private theorem verifyTest [NeZero N] (f : ZMod N →+* ZMod p) (q A V : ℕ)
    (ho : q % 2 = 1) (hq : 2 ≤ q) (h : lastTest N q A V = true) :
    checkedMul (f A) (some (f V, f V)) q = some none := by
  let a : ZMod N := A
  let v : ZMod N := V
  let P := partialPoint a v (q.log2 + 1) (q / 2)
  let U := twice a P
  simp only [lastTest, Bool.and_eq_true, beq_iff_eq] at h
  have hz : f U.z ≠ 0 := (inverse_reduces f (z := U.z) h.1.1).1
  have hx : U.x = v * U.z := h.1.2
  have hy : U.y = -(v * U.z) := h.2
  have hu : readPoint f U = some (f v, -f v) := by
    simp [readPoint, hx, hy, mul_div_cancel_right₀ _ hz, neg_div]
  obtain ⟨hP, hd⟩ := readTwice f a P hz
  have hp := readPartial f a v (q.log2 + 1) (q / 2) (by omega) hP
  have hm := mulBit (q / 2) true hp hd
  rw [show Nat.bit true (q / 2) = q by change 2 * (q / 2) + 1 = q; omega] at hm
  change checkedMul (f a) (some (f v, f v)) q =
    if true then checkedAdd (f a) (readPoint f U) (some (f v, f v)) else some (readPoint f U) at hm
  rw [hu] at hm
  simpa [checkedAdd, a, v] using hm

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
/-- A prime-order point modulo every prime divisor gives a certificate for N
when the order exceeds the elementary point-count bound at sqrt N. -/
theorem prime_of_public_certificate {N q : ℕ}
    (hN : 1 < N) (hq : q.Prime) (hsize : N < (q / 2) ^ 2)
    (A V : ℕ) (ho : q % 2 = 1)
    (hy : (2 * (V : ZMod N)).val.Coprime N) (h : lastTest N q A V = true) :
    N.Prime := by
  let a : ZMod N := A
  let x : ZMod N := V
  let y := x
  let b := y ^ 2 - x ^ 3 - a * x
  have heq : y ^ 2 = x ^ 3 + a * x + b := by unfold b; ring
  by_contra hnot
  let p := N.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega : N ≠ 1)
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero N := ⟨by omega⟩
  let f := ZMod.castHom (Nat.minFac_dvd N) (ZMod p)
  have on : (shortCurve (f a) (f b)).Nonsingular (f x) (f y) := by
    rw [Affine.nonsingular_iff', Affine.equation_iff]
    constructor
    · simpa [shortCurve] using congrArg f heq
    · apply Or.inr
      simpa [shortCurve, y, x, map_ofNat] using (inverse_reduces f (z := 2 * y) hy).1
  let P := Affine.Point.some _ _ on
  have hzero : q • P = 0 := by
    have hcheck := verifyTest f q A V ho hq.two_le h
    have hcoords := checkedMul_correct (RingHom.id (ZMod p)) (a := f a) (b := f b)
      P (P := some (f x, f y)) rfl q hcheck
    generalize HE : q • P = Q at hcoords ⊢
    cases Q <;> simp_all [coordinates, reducePoint, Affine.Point.zero_def]
  have horder : addOrderOf P = q := by
    rcases (Nat.dvd_prime hq).mp (addOrderOf_dvd_of_nsmul_eq_zero hzero) with he | he
    · exact (Affine.Point.some_ne_zero on (AddMonoid.addOrderOf_eq_one_iff.mp he)).elim
    · exact he
  let : Fintype (shortCurve (f a) (f b)).Point :=
    Fintype.ofInjective (pointTag (f a) (f b)) (pointTag_injective _ _)
  have hcard : Fintype.card (shortCurve (f a) (f b)).Point ≤ 2 * p + 1 := by
    simpa [Fintype.card_option, Fintype.card_prod, ZMod.card, mul_comm, add_comm] using
      Fintype.card_le_of_injective (pointTag (f a) (f b)) (pointTag_injective _ _)
  have hdvd : q ∣ Fintype.card (shortCurve (f a) (f b)).Point := by
    rw [← horder]
    exact addOrderOf_dvd_card
  have hc : q ≤ 2 * p + 1 := (Nat.le_of_dvd Fintype.card_pos hdvd).trans hcard
  have hpbound : p ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hnot
  have hhalf : q / 2 ≤ p := by omega
  exact (not_le_of_gt hsize) ((Nat.pow_le_pow_left hhalf 2).trans hpbound)

end MO239499

namespace MO239499

def linkOK (N q A V : ℕ) : Bool :=
  Nat.blt 1 N && Nat.blt N ((q / 2) ^ 2) && (q % 2 == 1) &&
    ((2 * (V : ZMod N)).val.gcd N == 1) && lastTest N q A V

theorem link {N q : ℕ} (hq : q.Prime) (A V : ℕ) (h : linkOK N q A V = true) :
    N.Prime := by
  simp only [linkOK, Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hN, hs⟩, ho⟩, hy⟩, hc⟩ := h
  exact prime_of_public_certificate hN hq hs A V ho hy hc

end MO239499

namespace TwoPositions

open SemiprimeCert

/-- Composite check: `w > 0` is a proper factor, `w = 0` means base-2 Fermat failure. -/
def compOK (N w : ℕ) : Bool :=
  match w == 0 with
  | true => Nat.blt 2 N && (N % 2 == 1) && Nat.blt N (2 ^ 1024) && (powMod N 1024 2 (N - 1) 1 != 1)
  | false => Nat.blt 1 w && Nat.blt w N && (N % w == 0)

theorem comp_sound (N w : ℕ) (h : compOK N w = true) : ¬ N.Prime := by
  intro hp
  by_cases hw : w = 0
  · subst hw
    simp only [compOK, beq_self_eq_true, Bool.and_eq_true, Nat.blt_eq, beq_iff_eq,
      bne_iff_ne, ne_eq] at h
    obtain ⟨⟨⟨h2, hodd⟩, hbig⟩, hf⟩ := h
    apply hf
    rw [powMod_eq _ _ _ _ _ (by omega), one_mul]
    have hcop : Nat.Coprime 2 N := by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
      intro hd; rcases (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 hd with rfl
      omega
    have := Nat.ModEq.pow_card_sub_one_eq_one hp hcop
    unfold Nat.ModEq at this
    rw [this, Nat.one_mod_eq_one.2 (by omega)]
  · have hwf : (w == 0) = false := beq_false_of_ne hw
    simp only [compOK, hwf, Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    rcases hp.eq_one_or_self_of_dvd w (Nat.dvd_of_mod_eq_zero h3) with h | h <;> omega

-- Each row lists the small divisors for c = 5, 8, respectively.
def factors : List (ℕ × ℕ) :=
  [(73571, 7), (77513, 19441), (149, 19), (233, 13), (59, 113), (7, 46811),
   (15139, 7), (23, 193), (19, 17), (17, 13), (31, 0), (7, 0),
   (71, 7), (0, 0), (0, 0), (191, 13), (29, 499), (7, 23),
   (131, 7), (2671, 443), (1259, 19), (0, 13), (0, 0), (7, 0),
   (0, 7), (17, 3217), (19, 0), (2063, 13), (8069, 29), (7, 0),
   (0, 7), (113, 743), (251, 71), (47, 13), (0, 0), (7, 277),
   (0, 7), (0, 503), (11351, 19), (743, 13), (31, 17), (7, 661),
   (311, 7), (10337, 0), (19, 373), (0, 13), (0, 757), (7, 0),
   (0, 7), (127, 61), (569, 0), (23, 13), (0, 0), (7, 3623),
   (0, 7), (31, 59), (3221, 17), (17, 13), (0, 2741), (7, 0),
   (0, 7), (0, 23), (19, 1597), (17959, 13), (3271, 0), (7, 97),
   (0, 7), (89, 71), (0, 83), (631, 13), (31, 0), (7, 0),
   (29, 7), (17, 757), (2371, 19), (1303, 13), (179, 69233), (7, 0),
   (409, 7), (47, 479), (19, 941), (2953, 13), (71, 0), (7, 23),
   (0, 7), (31, 0), (151, 0), (0, 13), (0, 17), (7, 1801),
   (0, 7), (127, 47), (0, 19), (457, 13), (109, 0), (7, 0),
   (0, 7), (0, 179), (19, 0), (881, 13), (29, 757), (7, 0),
   (0, 7), (383, 1823), (61, 17), (17, 13), (0, 0), (7, 0),
   (0, 7), (0, 61), (191, 19), (89, 13), (0, 29), (7, 59),
   (0, 7), (31, 0), (19, 113), (23, 13), (0, 0), (7, 0),
   (59, 7), (17, 0), (401, 103), (0, 13), (0, 72019), (7, 0),
   (0, 7), (31543, 23), (29, 19), (0, 13), (31, 1321), (7, 3119),
   (251, 7), (127, 0), (19, 997), (0, 13), (0, 17), (7, 47),
   (4909, 7), (23, 0), (9479, 29), (0, 13), (6569, 727), (7, 0),
   (8039, 7), (31, 0), (0, 19), (257, 13), (131, 311), (7, 23),
   (149, 7), (2089, 0), (19, 17), (17, 13), (0, 757), (7, 0),
   (29, 7), (0, 0), (0, 0), (69761, 13), (31, 467), (7, 97),
   (2749, 7), (0, 0), (61, 19), (1039, 13), (0, 12377), (7, 0),
   (0, 7), (17, 61), (19, 0), (47, 13), (229, 71), (7, 277),
   (8641, 7), (31, 0), (4871, 379), (11887, 13), (59, 0), (7, 13883),
   (0, 7), (0, 757), (251, 19), (23, 13), (29, 17), (7, 1321),
   (0, 7), (71, 0), (19, 4423), (0, 13), (31, 103), (7, 83),
   (691, 7), (36871, 23), (991, 8011), (31327, 13), (0, 29), (7, 107),
   (181, 7), (89, 193), (0, 17), (17, 13), (109, 3049), (7, 229),
   (1609, 7), (23, 1093), (19, 0), (0, 13), (0, 757), (7, 3637),
   (0, 7), (30977, 60527), (29, 227), (1481, 13), (2711, 0), (7, 23),
   (0, 7), (17, 3853), (5711, 19), (0, 13), (31, 0), (7, 491),
   (71, 7), (0, 1103), (19, 29), (98953, 13), (28279, 5297), (7, 313),
   (359, 7), (0, 47), (2939, 373), (0, 13), (251, 17), (7, 3301),
   (941, 7), (31, 131), (59, 19), (31799, 13), (0, 367), (7, 76991),
   (29, 7), (0, 73883), (19, 71), (89, 13), (10009, 0), (7, 1607),
   (8831, 7), (0, 41149), (0, 17), (17, 13), (31, 107), (7, 4969),
   (2609, 7), (0, 0), (179, 19), (113, 13), (431, 0), (7, 97),
   (0, 7), (127, 23), (19, 0), (41969, 13), (461, 757), (7, 181),
   (2239, 7), (17, 0), (0, 11057), (10831, 13), (29, 0), (7, 0),
   (199, 7), (23, 0)]

def exceptional (k c : ℕ) : Bool :=
  ((k == 43) && (c == 8)) ||
  ((k == 53) && (c == 5)) ||
  ((k == 55) && (c == 8)) ||
  ((k == 147) && (c == 5)) ||
  ((k == 207) && (c == 8)) ||
  ((k == 236) && (c == 5)) ||
  ((k == 248) && (c == 5))

def row (k : ℕ) : Bool :=
  let w := factors.getD (k - 29) (0, 0)
  [5, 8].all fun c =>
    exceptional k c || compOK (((c+1) * 10^k - 3) / 3) (if c == 5 then w.1 else w.2)

theorem row_mem {l k : ℕ} (h : (List.range' l 16).all row = true)
    (lo : l ≤ k) (hi : k < l + 16) : row k = true := by
  apply List.all_eq_true.mp h
  exact List.mem_range'.mpr ⟨k - l, by omega, by omega⟩

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_29 : (List.range' 29 16).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_45 : (List.range' 45 16).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_61 : (List.range' 61 16).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_77 : (List.range' 77 16).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_93 : (List.range' 93 16).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_109 : (List.range' 109 16).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_125 : (List.range' 125 16).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_141 : (List.range' 141 16).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_157 : (List.range' 157 16).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_173 : (List.range' 173 16).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_189 : (List.range' 189 16).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_205 : (List.range' 205 16).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_221 : (List.range' 221 16).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_237 : (List.range' 237 16).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_253 : (List.range' 253 16).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_269 : (List.range' 269 16).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_285 : (List.range' 285 16).all row = true := by decide +kernel

theorem table (k : ℕ) (lo : 29 ≤ k) (hi : k ≤ 300) : row k = true := by
  by_cases h29 : k < 45
  · exact row_mem row_29 (by omega) h29
  by_cases h45 : k < 61
  · exact row_mem row_45 (by omega) h45
  by_cases h61 : k < 77
  · exact row_mem row_61 (by omega) h61
  by_cases h77 : k < 93
  · exact row_mem row_77 (by omega) h77
  by_cases h93 : k < 109
  · exact row_mem row_93 (by omega) h93
  by_cases h109 : k < 125
  · exact row_mem row_109 (by omega) h109
  by_cases h125 : k < 141
  · exact row_mem row_125 (by omega) h125
  by_cases h141 : k < 157
  · exact row_mem row_141 (by omega) h141
  by_cases h157 : k < 173
  · exact row_mem row_157 (by omega) h157
  by_cases h173 : k < 189
  · exact row_mem row_173 (by omega) h173
  by_cases h189 : k < 205
  · exact row_mem row_189 (by omega) h189
  by_cases h205 : k < 221
  · exact row_mem row_205 (by omega) h205
  by_cases h221 : k < 237
  · exact row_mem row_221 (by omega) h221
  by_cases h237 : k < 253
  · exact row_mem row_237 (by omega) h237
  by_cases h253 : k < 269
  · exact row_mem row_253 (by omega) h253
  by_cases h269 : k < 285
  · exact row_mem row_269 (by omega) h269
  exact row_mem row_285 (by omega) (by omega)

theorem classify (k c : ℕ) (lo : 29 ≤ k) (hi : k ≤ 300)
    (hc : c = 5 ∨ c = 8) (hp : (((c+1) * 10^k - 3) / 3).Prime) :
    (k = 43 ∧ c = 8) ∨
    (k = 53 ∧ c = 5) ∨
    (k = 55 ∧ c = 8) ∨
    (k = 147 ∧ c = 5) ∨
    (k = 207 ∧ c = 8) ∨
    (k = 236 ∧ c = 5) ∨
    (k = 248 ∧ c = 5) := by
  have hr := table k lo hi
  simp only [row, List.all_eq_true, Bool.or_eq_true] at hr
  have hcm : c ∈ [5, 8] := by
    rcases hc with rfl | rfl <;> simp
  rcases hr c hcm with he | h
  · simpa only [exceptional, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, or_assoc] using he
  · exact absurd hp (comp_sound _ _ h)

open ArithmeticFunction in
theorem twoFactors {s p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hs : s = p * q) : cardFactors s = 2 := by
  rw [hs, cardFactors_mul hp.ne_zero hq.ne_zero,
    cardFactors_apply_prime hp, cardFactors_apply_prime hq]

end TwoPositions

namespace DigitCertificates

open SemiprimeCert

theorem terminalPrime (p : ℕ) (rows : List (ℕ × ℕ × List (ℕ × ℕ)))
    (h : seqOK rows [] = true) (hp : (rows.map Prod.fst).contains p = true) : p.Prime := by
  obtain ⟨entry, he, rfl⟩ := List.mem_map.mp (List.contains_iff_mem.mp hp)
  exact seq_sound rows [] h (by simp) entry he

-- 43 decimal digits. Read the certificate from the terminal prime upwards.
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c43_0 : Nat.Prime 8453794599307 :=
  terminalPrime _ [(8453794599307, 2, [(2, 1), (3, 3), (7, 2), (47, 1), (223, 1), (304831, 1)])] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c43_1 : Nat.Prime 7910857989418662575107183 :=
  MO239499.link c43_0
    0
    7340226749003484605188132
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c43_2 : Nat.Prime 209185884934180149405999846537252631 :=
  MO239499.link c43_1
    0
    114291657210671911338328719967145350
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c43_3 : Nat.Prime 15000000000000000000003163599022531789423309 :=
  MO239499.link c43_2
    0
    9097797882751090127850795027261502200588282
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c43_4 : Nat.Prime 29999999999999999999999999999999999993333333 :=
  MO239499.link c43_3
    13145511522354807801338726505951764042492650
    16936937915350972624100644229974470220092105
    (by decide +kernel)

-- 53 decimal digits. Read the certificate from the terminal prime upwards.
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c53_0 : Nat.Prime 379746304766399017 :=
  terminalPrime _ [(21577069, 2, [(2, 2), (3, 2), (37, 1), (97, 1), (167, 1)]), (379746304766399017, 7, [(2, 3), (3, 2), (3373, 1), (72469, 1), (21577069, 1)])] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c53_1 : Nat.Prime 41977305340071691114031255968321 :=
  MO239499.link c53_0
    0
    7658783980827615702493667604034
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c53_2 : Nat.Prime 525295897405726508775846302818196766667 :=
  MO239499.link c53_1
    0
    278033028605540656452004209904053739773
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c53_3 : Nat.Prime 215749730312837108953613808577285545520029344396593 :=
  MO239499.link c53_2
    0
    141029114841063933818906085611409013578085713955225
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c53_4 : Nat.Prime 199999999999999999999999999999999999999999999663333333 :=
  MO239499.link c53_3
    0
    139847269084504785814879163136373833159524828407778302
    (by decide +kernel)

-- 55 decimal digits. Read the certificate from the terminal prime upwards.
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c55_0 : Nat.Prime 769562454076778409480325357 :=
  terminalPrime _ [(1424149, 2, [(2, 2), (3, 1), (11, 1), (10789, 1)]), (2042587, 3, [(2, 1), (3, 2), (7, 1), (13, 1), (29, 1), (43, 1)]), (110299699, 10, [(2, 1), (3, 3), (2042587, 1)]), (408256274663, 5, [(2, 1), (701, 1), (1433, 1), (203207, 1)]), (769562454076778409480325357, 2, [(2, 2), (3, 1), (1424149, 1), (110299699, 1), (408256274663, 1)])] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c55_1 : Nat.Prime 551427667781353385942103245623333 :=
  MO239499.link c55_0
    0
    229303056768280100169715220250979
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c55_2 : Nat.Prime 3161334819390498961274364625290161299 :=
  MO239499.link c55_1
    0
    784865992574269811171843880992120511
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c55_3 : Nat.Prime 33908300715394163718652629348522155636888545489 :=
  MO239499.link c55_2
    0
    20189835247080003145398543911589413783220686364
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c55_4 : Nat.Prime 29999999999999999999999999999999999999999999999966663333 :=
  MO239499.link c55_3
    18200575742159302466035414985968231543749199407240368555
    17899803580147364071470064807540781143115122112215081296
    (by decide +kernel)

-- 147 decimal digits. Read the certificate from the terminal prime upwards.
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c147_0 : Nat.Prime 10046993705953 :=
  terminalPrime _ [(52829977, 10, [(2, 3), (3, 1), (41, 1), (53, 1), (1013, 1)]), (10046993705953, 10, [(2, 5), (3, 1), (7, 1), (283, 1), (52829977, 1)])] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c147_1 : Nat.Prime 737535544225940790344713 :=
  MO239499.link c147_0
    0
    118257818883049606111521
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c147_2 : Nat.Prime 15465047176020652968796256066557472029723 :=
  MO239499.link c147_1
    0
    14723678079244715782376726035716005469864
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c147_3 : Nat.Prime 30889787938771867893945818173258242903574978095739 :=
  MO239499.link c147_2
    0
    855857470994618066987317909099410826441424520904
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c147_4 : Nat.Prime 65724193280608801355340504683770249498002291567109645852985347 :=
  MO239499.link c147_3
    0
    50568383797124504183305795425380977185827368186669859796289167
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c147_5 : Nat.Prime 52513630431206432282917063242332071065242322650344440916933860781 :=
  MO239499.link c147_4
    50164236272170941546081230125483106272636545264883338221522615944
    18573232734148157741267038326947433200606219900774346527290874968
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c147_6 : Nat.Prime 454347930490798052111798431172657043536792972800638355883844617903797 :=
  MO239499.link c147_5
    0
    232615775907325537869611722505873580222888983026202935424228786789199
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c147_7 : Nat.Prime 41030798558832499692060180923909139639375552176458586028127937616234991783 :=
  MO239499.link c147_6
    0
    31634837659842514592167248251505306706589178598198496940486757630016205555
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c147_8 : Nat.Prime 392541649812350524553939750899038738928728450976244841464306739411654000969811 :=
  MO239499.link c147_7
    60319210610533568294192371743414846702024114276598267770654773080629808947474
    212032302345352164244036717299084681677684475104209184920258894949069387469377
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c147_9 : Nat.Prime 12311665835236219706908925969070354779498432948538032545838487572517583730426763903099643 :=
  MO239499.link c147_8
    0
    12130262624156109886643553444519014545286222583279761971505527849831898900156688795863676
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c147_10 : Nat.Prime 86181660846653537948362481783492483456489030146844344133998641471981574042926033366977431 :=
  MO239499.link c147_9
    0
    10951984369516588156623223296953731014361929970834760670215036654969934593349994357166480
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c147_11 : Nat.Prime 1766696986314891678730515090742315894218219780453228645765649399167181431772369515031305439439603 :=
  MO239499.link c147_10
    305829220859640392984392319745576224187338216152300633583439574572097936331195698870355229628275
    1678125775113763064691856954494258854227432617329255407810202866885681460508086052431392874631384
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c147_12 : Nat.Prime 296404309656071337274948124243798722156478048867847719906101166542872426135731061826840456633361198123653 :=
  MO239499.link c147_11
    282810519561282803776037039137957160165256114879094564666084392897726768776400395726239915444826773898744
    139591637948886514508585716951203358280972803100441630775290985184064847506989444722117607397652439444771
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c147_13 : Nat.Prime 27763742336550763558397081976560272705534509616729212266340776189048477124832793990930259516830714645582564240563 :=
  MO239499.link c147_12
    0
    8643878596475795556472339224220727235663419740552070837722653636289417135817881711091289170142974228393236857457
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c147_14 : Nat.Prime 190403744944065136483487188195250350214555666951528937722561727162991090506875448102857217729512848552945478454632401 :=
  MO239499.link c147_13
    170932539004871580338701059150502048199198764424677049423288387919459155637115080693086303169269980988405805664406962
    24999520943564242618044629600478954999537006592270545899960454568926300176751222211087685560012523800002348201848670
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c147_15 : Nat.Prime 5572404705666424916908275847041546793235248106559071309977608096167564507751931880481869562756021828810659031367212429428489448962449 :=
  MO239499.link c147_14
    0
    4742712318338570569581000751582813651853935045650312937468368661480858181439728688488258662886254160740338255918252560052677489377342
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c147_16 : Nat.Prime 18559022037530258513536101598916353550446238229601437856520553249272284507591808621848980344744655634710903321575836118830583401164912159727 :=
  MO239499.link c147_15
    0
    7927668803088882530124220259352805126445893893077946329004271058498763564963957897703088595261318958144499232844766238644443485644370356169
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c147_17 : Nat.Prime 1999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999666633333 :=
  MO239499.link c147_16
    1192198301143117381341349183139070593024121680293818948909517298237032603444453107516074857317655650542675574961215477180498675347356501416201593966
    1764188425080346016846249081491475364121505535378553403092321038517655817314300701091930715276081259626325875667042979376995631668518694914341602306
    (by decide +kernel)

-- 207 decimal digits. Read the certificate from the terminal prime upwards.
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c207_0 : Nat.Prime 3108012771004711 :=
  terminalPrime _ [(80506619, 2, [(2, 1), (967, 1), (41627, 1)]), (353585070649, 7, [(2, 3), (3, 2), (61, 1), (80506619, 1)]), (3108012771004711, 11, [(2, 1), (3, 1), (5, 1), (293, 1), (353585070649, 1)])] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c207_1 : Nat.Prime 103328656762165051899788107471 :=
  MO239499.link c207_0
    0
    12643907769980506012327140555
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c207_2 : Nat.Prime 9551079339881773938361183693661732939896957 :=
  MO239499.link c207_1
    0
    365288340084243508977733191993208770042241
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c207_3 : Nat.Prime 456489023305662084969907875657047766532583588590721 :=
  MO239499.link c207_2
    362229913063647318207499186904375860963803123412691
    169986972437002620873294263950489011428569309150496
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c207_4 : Nat.Prime 850931156541308527362425972317441480253277754500780169919909 :=
  MO239499.link c207_3
    827368578741505296336640389372551455943862014400680791324123
    169817166934272566585350953038789742371222125325187007806732
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c207_5 : Nat.Prime 354137310507727743688843956464045490906814694872276395511765905683641 :=
  MO239499.link c207_4
    177179893229922082381665691046571664017529967873028162706624243557866
    244989964677277813912504905662016659306907181043618263351747785316627
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c207_6 : Nat.Prime 187188483038932699848074383131939309428369563588231005853063217841084762497 :=
  MO239499.link c207_5
    59052520345482627968145974983007655264635779802310633355129423330989367444
    63226765939954604486874704332187268068436556833348149297720544877299625824
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c207_7 : Nat.Prime 271423300406452414779707855541311998671899306681385755132671537005556231923637 :=
  MO239499.link c207_6
    173220983391675826488202820597955419948872846553388107279562105589869702655674
    36151284504234987862023253661841354359227638540185862472088858131577185194426
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c207_8 : Nat.Prime 8531377178375612301355777315374518742254970182491658286553047503432518319891300549 :=
  MO239499.link c207_7
    4580807510100945726507440081388899327394607810348593395095102528389959225706447472
    817070378879010594640425919423539637044385631977200925867604890849815721267656275
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c207_9 : Nat.Prime 801949454767307556327443067645204761771965814692397266523833932667479477704692812553 :=
  MO239499.link c207_8
    174129886334917217934407976269339482830881419453976880597270802320068064360388710537
    538232898821154214233460265220322204893186973513214256350050165132107989303082430857
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c207_10 : Nat.Prime 1904862520414237965469012244146978418589332678606745598872378663357154752173136863779575437 :=
  MO239499.link c207_9
    1148901981641756726114765935930324852786584066291786371611169320031437861471160498100348528
    732347317910971336278551466554872514256136678147461705949626375866407067268158408458496106
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c207_11 : Nat.Prime 11025077587404751350819477207408530509816455037198350658091463114034872325128590703242659523990117 :=
  MO239499.link c207_10
    5865259331196011997182796759978830561224859899806874900305382835107236007623706971441217301174849
    3354831492084826648371997722518561910999444255080283919226318728318083013144918866312489301973212
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c207_12 : Nat.Prime 58364809308987783010249217288555049209068075454386489305024299394955299152513886845587240062048063170903 :=
  MO239499.link c207_11
    43305598850799464719615238775691701448425079864704456766939881896543902500459722508398065386385197985295
    49652238108141182738218829254619829204031458599225876789168779598307426581852099900392791271141379313859
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c207_13 : Nat.Prime 51137976832121480843226589329251211775995445736900761749434420074328858345560096220317257197357040469604145290657 :=
  MO239499.link c207_12
    45299986142017017233954622840535991270863282387695091099060298903949545276105868728242195793286855063577820317810
    39376185899824867279089805280777854214384903824075500025837127460684958164039416245148714118071000940416008730698
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c207_14 : Nat.Prime 8693456061460651743348520185972706001919225775273129497407550251124693995811922879865735710465602773880267939061273 :=
  MO239499.link c207_13
    5659788705760507700065148178790323018822593019494350662793416600678980289288740145685300249769837374461343047617502
    4835352634029108628636605115690357717712824594532677319003722753131845985086312719718845046454092697800430414697114
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c207_15 : Nat.Prime 3152960031282672095581127998088952958188068642627609152378763373748359032459418430082871359476972031144834737027656291217 :=
  MO239499.link c207_14
    1872419480621181224433436459083885996878575029921607250848291629693195495241276402717774375575564495050922766195167190056
    301812949219231791641293279258636390139770906081862636625285900911911628228068094234498281097655085026542870955747593800
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c207_16 : Nat.Prime 154559210455595116437222999391292937394440194650620997148179470116229589976603544173825782655195736288952540144530492482495928961801 :=
  MO239499.link c207_15
    67000841676994324215843810604958153351328228162606783019906902620050468252143715976787515957646315700412196238481111099005015375709
    143145856081086943088434046131291849546772822750250415315230008913261190173829286585726799367985259314815261295338880555467145941389
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c207_17 : Nat.Prime 56454073409273932528131471658760539720519878348683971319140162690781276825322307966499653461116728340425197923182712385552424992346439288107 :=
  MO239499.link c207_16
    45132224360718379133533661498363615404863292673667925740334624317305781500384761222953229059677353332884788448742419488528596977420301517470
    919059485239625049239877921677021375410798426525031314079379617581253197061009650055780362665508386805390099100994664941778314574690121133
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c207_18 : Nat.Prime 23000880093073279994740626316583188998102502340952550260935133453499188406434845969278867986359963976176293457502842059116685165287293524650066706157621107 :=
  MO239499.link c207_17
    0
    7294463901376179808534669410275215003857656529598554870583289927439016901892307805192488004049289024459076551730978942028643949050517131299446942616384077
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c207_19 : Nat.Prime 1984101918588687278906315907321099049354318056935248890608786481965746990315882664392697803071911153249573693536786768937088529256452445880887186622087031350707 :=
  MO239499.link c207_18
    1471438462569616923664464178954977436471552185332505398884059074448087665225419848089455706675425945491251564925115124252817637198555650875194041683341832795468
    1072840965273738721552595606287812934450944629540416514261338086688953753189879598419874828308291916516295896062379023244486851051099383151313068945036970270160
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c207_20 : Nat.Prime 91268688255079614829690531736770556270298630619021448968004178170424361554530602039165842286292627936069713099971478700369914385289299860037500070459976527131663 :=
  MO239499.link c207_19
    12384498061134030093646612525716328710651986420078810978788022818049216346140867189850709050740238671622070148449765147884155897034793038184826985904195310358052
    84310659803239920313316677728923931684368612398810148969260624118762978835446061542195988424878616356729483484845856314107366958862804722799563515023478181335136
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c207_21 : Nat.Prime 1059815750034202945666574471839180907003514780991932445295872205086272673770033086632171213647035199219201932902852772034080901104026552947156717565684552702596878369539 :=
  MO239499.link c207_20
    0
    1032443381229712102838369316033772458021420762842140976091237771598225345759520567765610625720127752328352641432576250633206181905902561968209588503301590266324651486332
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c207_22 : Nat.Prime 78357477478778794787858183575429840359304865332638525342950311483053570135187396260149103355637460600096157876407387226521258739568799718247657065664525997784333139476509773 :=
  MO239499.link c207_21
    77034733415131557635755631736791388364222650624626231490895435564033225141369740860753701039232881550239267730850174447207492773162955521121201427513622517914928456798429398
    5030758241677754777074744704877974522504137364405621029855143894255356268256935350785579477996722094321647632759953669012522266501096699342317431256724650666170871814753528
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c207_23 : Nat.Prime 569502146315764280518153278226224079731427761237616802192562863858833347742541996018763725681261627386111466160717652615601967264023191334057738551446552331263037857451480711201 :=
  MO239499.link c207_22
    323479393785130159445132149652748895964683420751694808880111308001652434773793946064500185241227437099689822055678717840563982445678871298090089042118957352359577653912556815342
    212386372290197952370779093953011043198768166411930067794502060523059123299026732448509864724924427355698756667834738825689658699048762618543230937907740279863795905207308121039
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c207_24 : Nat.Prime 276274402747362801558817703330038985032115244357975756971332954481613720014132597565855984943297998020365515443478545819405825227537543920800332562123152708675143939627033597088279886017 :=
  MO239499.link c207_23
    105942250930998254929403405656540501877967817221075331767339697650842283172005769722683361052178909674902047445993851604142961455212449483783019938045978614186955088340093317637672302740
    9949027825451365014686706203876536985560268664538113335852747693090327343044478003534324211864014244768679300544247677612070611599823928219396293372006970587030621430047090976575805857
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c207_25 : Nat.Prime 29837635496715182568352311959644210383468446390661381752903959084014281761526320537112446373867115567956836881266524507552841687352111017711466023142722375008504851450763870143206126533153 :=
  MO239499.link c207_24
    6602385823197148885317599012698148735210867710943277372864205207581796320718271756631077505144773076107476010720235793785501202528297353054309834278407400799854984595660834158071799607379
    16727855807922992428891524119238373684767545292183074287913156998990456685595714280107524248079065639066708668745151878776727815765697823016135608100051157501186758093893346970276848749041
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c207_26 : Nat.Prime 119350541986860730273409247838576841533873785562645527011615836336057127046105282148449785495449597074313888693293333636020112419028784254193111328881877003787473683975676058893689539544079 :=
  MO239499.link c207_25
    8530189181842197549516928456497804382400552050215147770611250686791837250119416420303487375594993135866584523082087251680174801026334184826742960107455705976662708024866563779260833734314
    95123631682255575202279675084779542682046992628987744360533512104585644669830364150046373617655417453289105114607490961470099764715828999486470466228406611313022881037692303181616095678785
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c207_27 : Nat.Prime 48551286914872775613500515540739609739830735707984924324622591238564285228537949386960287960121908767211385547974265853485613900528587999609517762115402965917132237660923071703702431018196882153073 :=
  MO239499.link c207_26
    37287920463797922671566591594935705617010249117770090168911668177734223460186466831021284056431949817873339381821484968504626572778466655882484202047699938649440967951079283384890097548850879539026
    6643287984909848817031090181265917189873201655549682318410187053482082950851174855281538005121248582708217425378342709145179834187099745566616227836558627834680770314559708536808883872794256308194
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c207_28 : Nat.Prime 1906706139720883643893392246315925953702632652723983948076578403120896609495142348324704428769907601020405715126337868476712372165905255442888611863535069341629602223114123041494746097060416927172708589 :=
  MO239499.link c207_27
    810079123509488320223842252535825769405593024476714942983395985720202913004820013872428418056667752133101867748096654337836631580343957563624862099034567096209339666273204299521122601347775251850568586
    1864276139457732776782840076119516984105833086276608114893296893192495939905104403470479939904288714545098741207607521230443070736897982478878302470481478617586774492123711919571934772734758121441274776
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c207_29 : Nat.Prime 2999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999633 :=
  MO239499.link c207_28
    1802928972723046599405921829925617346948871680800839008832854595222162421253235532111010083245025337178866822538847185290984699901203824240427854980522241763489197982262963004360906168075479979042593111103063
    92540542255621689172196854713133427827477150691934423254310862058439708873021967297457359582348214406933560747035652156155206564880441173808741277319183633155758554448049744763399564176903873229257996288733
    (by decide +kernel)

-- 236 decimal digits. Read the certificate from the terminal prime upwards.
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c236_0 : Nat.Prime 1135399901227 :=
  terminalPrime _ [(18092869, 6, [(2, 2), (3, 1), (29, 1), (51991, 1)]), (1135399901227, 5, [(2, 1), (3, 1), (10459, 1), (18092869, 1)])] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c236_1 : Nat.Prime 5585208638028442320319 :=
  MO239499.link c236_0
    0
    5394207127458545039301
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c236_2 : Nat.Prime 150887010287962653868051911370753 :=
  MO239499.link c236_1
    0
    113528352287020779894373388853215
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c236_3 : Nat.Prime 3844738855006994309837474403473376084859391 :=
  MO239499.link c236_2
    2427354095199550167952971833199861327033498
    3566547023498532871168341208028119212290031
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c236_4 : Nat.Prime 5013379791905514746561790305224521343555379548405555267822087 :=
  MO239499.link c236_3
    3034979466029672621178641158435294706817496028120015713281217
    3032599950584274589609130602951021767888937372008835262294154
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c236_5 : Nat.Prime 10306751049721913048944009573566239509038042150810374430265459854224737 :=
  MO239499.link c236_4
    0
    10219621303401216422750900279330494309358302174738367161314638970324382
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c236_6 : Nat.Prime 2166442193096290217883141690697369324797113996445109439517153886141837757612587 :=
  MO239499.link c236_5
    949494616806681034447599011175532646662401062856671647671271431680996808469440
    1888638627308689226109704851732851161356229446085087736868900521915077213158068
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c236_7 : Nat.Prime 467542056134303488211578691411089971353788790272685887666541554139971969739281097359 :=
  MO239499.link c236_6
    0
    230692846576087714279778952347492772198844521473195242797803052078632462067055371510
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c236_8 : Nat.Prime 11084836788290055557529289876835296536154197273802621380780308109140320525615401274795630033 :=
  MO239499.link c236_7
    0
    2994887630544958842665467119555072796780450364142157397757326698173917658009127333091991425
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c236_9 : Nat.Prime 5738194136953192446488448651449854881509405420542512644006077760551278981100621337813786921656938203 :=
  MO239499.link c236_8
    5523354757558518707974524479707069824040878465818829048646305084516563666486016530420632109101979112
    1176170892473585031717577015944223642971043047428445835547016813565645107512903166076829574498962651
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c236_10 : Nat.Prime 1810020135014518026539872815228411222379301582637889739152628865532867955075501252223040376583414219567593471 :=
  MO239499.link c236_9
    938676425699908037423696103652509295238383715912852584641222798113287008758923897048706731517433092552690148
    711721992815801752679108160798856008762315509334743569015679406916127873825188129251666520662328068684631962
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c236_11 : Nat.Prime 78702854731682051657068538221178077243462947129486262809295692804917307249106145580224442379034075778569595827498605981327 :=
  MO239499.link c236_10
    38403566643809243616575062335816250866229435739873079757429117632647797808864716706482605203764064549435931720171098720401
    2661171956183369329091010470470788021241532649976496794614008560343292321983667575621691262479652354485158769601803892897
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c236_12 : Nat.Prime 22467271361757479089879846524077788821574539126271719823237555356723303482737307816774759502404700609339753185773066245820959844056017 :=
  MO239499.link c236_11
    17884172898266828960404167019839994429580927024809774889898458162836232897978804828065387024522081852971251712896174922327270406374223
    1784401645661380667783941375789611489021076531916088477308998958985209158902561166137755048772949626952526962764686829407202841144222
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c236_13 : Nat.Prime 2434619241528773574805718067900152124238120165249747904826504468303955679682520522730197639291921791840171872177157893923329105267881481860671 :=
  MO239499.link c236_12
    734181133535665664784356290425746903141763998300063472557782035619592527664686859237883538849589916758192926538430015031249780434534953689916
    2109741778603249781305342654212595985851363347200959319807063941324375628443625121606481668442923170819773281662496129884666497165068537484085
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c236_14 : Nat.Prime 138773296767140093763925929870308671081572849419235630575110754693325473463671306357748422411842531914124801368356889739106321404382824554887729 :=
  MO239499.link c236_13
    122174876244582293851985078575876199320754671146351557053112283083642610523445707535935236838796924002786697129469538541848743871176001992412340
    8005390503104205938725400388837897445559115866113341049139124006029168824274549558134057665918033333708872721420435707071247689947408765306622
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c236_15 : Nat.Prime 108634046743770127482650301777426693727565534837349514851265286386219102701911732048399745524863494850633102958218464135170855160085168354332284702310906659 :=
  MO239499.link c236_14
    86122615761889608670921748855754749716838342823790355965901979285880223148510134990695765922408796210083673224287625911663372974895075821692979769754417402
    60650821792334497065283304217559264866171754650770952861869384560297967624278785443618390108913727227463459464229976401792682567275450039304266577376540049
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c236_16 : Nat.Prime 4626506782723682189231111052097048032469560997653041138485686016616299145869016881733444680314340011862294918903490337523466317745665973274778496961549142513993 :=
  MO239499.link c236_15
    4020395157211799476945284375427723781107710084631545674663879176146771804066472244318559063832121280408917675963396109713579141013051568218912313871756050089314
    4423767509840634464938324327308030301637055713376184508889232783626570366485790782074761656202635489311646842912518485655795039238520926964844605950079525132426
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c236_17 : Nat.Prime 1994809293028239732725284221463303523420761987334847687115813919779703194065571842196061214340845208336869753650730489109286412840472951365943383030416686607663159300436537996353 :=
  MO239499.link c236_16
    476718178394920033141263440765600109049639954921957591458951909190743370855086130009994064179009176055849682888726756563160396136789347521060246087889232171575752894899385541673
    315042151998617822675562684950710924878601116412052249540995307621104494530429040273267991735761165788634030492688252114364603930192878039256385826039952307660893085982639173107
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c236_18 : Nat.Prime 40893590507078914520868326539997722230125620740364377585874185355483915478344222765019254886167590960289659576202500401099689426123499959246794759026001387917803362364188756918866321 :=
  MO239499.link c236_17
    39405511783296980302888588536414026440665007781135444715761463960459692460407065393781327901970649015737878372576457367242595582964203521759221764826135330864849342858285187506977068
    19351355886623090860734074974594454232337585664268557540418472039566511265800057508878704454472938429321631741121327794642536685209424929242524602884205366299838266067638242322714526
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c236_19 : Nat.Prime 163574362028315658083473306159990888920502482961457510343496741421935661913376891060077019529030892219926297557535052353117393630281608749477089849908924176592630642867234483662724929 :=
  MO239499.link c236_18
    149671719944821117105315427771869409026115782199247668028232154729057766996399364643395543545159984689550376210284829396602455215788317613161573356906580707127718351703719079635607738
    127656646680454896845988778268396426915511902531494382313794427481196506689399949926151845545810889795691318874503034449470064833918213593715345054725148844676501209302349211837235012
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c236_20 : Nat.Prime 127588002382086213305109178804792893357991936709936858067927458309109816292433975026860075232039263734176021739329986076286754272524396055434054210069974309312942711450217088610519550127 :=
  MO239499.link c236_19
    84949864765883670211645066999000531680262651016027160568494952765458513007822312314289000233178206339409734642704589412363213019085390494413159525650311810482518790242647526267157133484
    37496668248478839210115290132137121962541937265409833294048295115428625168980723581781898907780470666676557735868518872714199796057769952326120517158228267303113746266736488470195422421
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c236_21 : Nat.Prime 1698158853399124147163811349498206469058897491472544783941828023407621599919550544501647415542675407202881465745499812389879704140854445758465829532094157739495450756891168828779115853743849099959 :=
  MO239499.link c236_20
    1071892750033932861686430436964756603274827623746516424110892041551350643681938618936819295988698828993744447212884337325201924965517503718383041432155182219042699030369932198058074387418267480556
    408127938987180881202158436343673634388176138998242188651460273404178857750941355283136727178280245513234125638454580951485565346433583078323161257020746056893017409550641234018956076744637510699
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c236_22 : Nat.Prime 104027282250772883850223905180567098331999209420057780653401826797316308152934157746752366804680238965587678006507037574304675568528674661344431063002251914575897990226217649382947177482818140935009770069 :=
  MO239499.link c236_21
    61427983162594276414342899429232764175277240458530274721016468058627855978743935643542554502879096224616190413684379430699917346727223785082229339755159144739226584131496680034083695343990872207928707573
    41459283990566561138569626045344833711774706766639950660524432019169736109890796185283706820486224875498984428858820209084185257345076344066756187174107031728809412665666414038750802625201694978851081516
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c236_23 : Nat.Prime 3095019701524994840311861626932232309573640478665559090000011150873754800166097061281376417172846469704073246036388661928525454366392412427471361631996948613106126077537297483192742313228390474427863911721651 :=
  MO239499.link c236_22
    1549086760923408211461250242630753448637503882443311476298580720107248507049558189640190773033275437681649290121521469906241864948796476215317982848362486475098078257055599066229174023296902958979215147489487
    45353819378404764130939713193592022752681844126594635011594997467867747006608902572451628867201859494268529224669556638527706415940642368799665832831986012534388180750818190217476796042094788893915204311996
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c236_24 : Nat.Prime 12380078806099979361247446507728929238294561914662236360000044603495019200664388245125505668691385878816454503091053685470639598419126891091099702932735805774708494871598195972150721987189512036448760400898699 :=
  MO239499.link c236_23
    2425428741061933783917686373689437522695212857995330388500197976623432623781495458568429290874272987352264510995112222285048833630652465598199672602882784821976592720535652429975437288927661242373615097215687
    10069577263533815728617228155821401600598712666129442330913383123966426618753507115514490353189333196956554372467112625396357263307397821790394554470691702668850629289649824645237431909356272448744991677429306
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c236_25 : Nat.Prime 16044582132705573252176690674016692292829752241402258322560057806129544884061047165682655346624036098946118473346645249073061041217705026378113438865809330432503533154256987744831304941877115997244222049067746009 :=
  MO239499.link c236_24
    9086560012116183292718139749815959211511673239065032108431159894559746226259802978667460593226047024599899781996504877558849329690500559081016221818749144854505548053135176183617705933411925590562638807088775251
    9948241939317040162668694725160011867634053879775387727703134458690455722615601744559229325667247444393747632982356117663107581524420427302611068102472744641536879463584972142009708441624121556809289466010510183
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c236_26 : Nat.Prime 1980764544326284819989527720507754872707569596197906133891086007726833628066330700362720683778664147056193249653226214108645699537849672641079125485688100024239363259795261799993449477416655001379074126260188376336369513783 :=
  MO239499.link c236_25
    1361702762796453396907188288884784438551189645379853811679306000514465023836662426280786684545442027263948258017391148607151186003780820184813724370011898329152614485954311279841608706999037137952053912323176394944298321841
    315151300876221610956388487570713515348143220112571220135979851808427963078793137270119799987259443648024569915351571278048413514511434682491036904689883012821096517750798674005969694373309504359706353508317165732635887423
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c236_27 : Nat.Prime 1338222305489387897117469153975858469608971442336000856462275513208254155180258544549420549741723095040548135856328453179402865651581274168778921724257151859157038781109809390499276191462448791436649775809437349072313665626465079057 :=
  MO239499.link c236_26
    183337559763406940164301488214679001287925991072140946302804257233846317673038522583647470460320128867529407411012775780696302629044522200978372978417875297735518311208061622484095468416852259684844212358889729415262842972775777827
    1305812023596328894222370287632230437131780515543745484663511358162326437187340644791803627374660321799757310538492873028624845744944013633817579789292910003162647661484806317730369377220402544888294910658380862737107323605310328657
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c236_28 : Nat.Prime 199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999996666666663 :=
  MO239499.link c236_27
    0
    95109177947070554211146827334193192021681175299117052490351468801975078486820781848712488820425189961926230088208754244300620224680445879935119732568685223216857671221638081900392698464779493852607936150145879957571220543695249913883575
    (by decide +kernel)

-- 248 decimal digits. Read the certificate from the terminal prime upwards.
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c248_0 : Nat.Prime 23480864664883 :=
  terminalPrime _ [(2599243, 2, [(2, 1), (3, 1), (433207, 1)]), (3913477444147, 3, [(2, 1), (3, 1), (17, 1), (29, 1), (509, 1), (2599243, 1)]), (23480864664883, 2, [(2, 1), (3, 1), (3913477444147, 1)])] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c248_1 : Nat.Prime 886992386530627029307 :=
  MO239499.link c248_0
    0
    64906652625841707324
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c248_2 : Nat.Prime 1908803085882588827501954995095913 :=
  MO239499.link c248_1
    0
    538148755845256470770472230025392
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c248_3 : Nat.Prime 480877738894036367207045247658981890306644971 :=
  MO239499.link c248_2
    421383570636251302873766075986552847676847155
    405992234454896421211660073499974107663734223
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c248_4 : Nat.Prime 79934916018263935852916806459227573042948686374831962527 :=
  MO239499.link c248_3
    49184519897328756956062630574370495921261500190514213440
    56418106851428852309913741146814277363170137702476518232
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c248_5 : Nat.Prime 6164611098596601673272568222522030124770867086263019238967892799 :=
  MO239499.link c248_4
    4207605266867266257457049860343054304611762346345189805033975623
    3285146191978949517622025131739780217532853187848035210923923571
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c248_6 : Nat.Prime 1226757608620723732981241076281885285973095119227157076420925350161 :=
  MO239499.link c248_5
    0
    96821607998563400965540073002969374029981239595301002878942182087
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c248_7 : Nat.Prime 788893468890946052415712661406744535554439384611056305166277006386990977 :=
  MO239499.link c248_6
    0
    127387826581615406789383488895178574238466464573663536707716061151886604
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c248_8 : Nat.Prime 389764144092524916569749757062779831466118506086207576392881962830694264471479904019 :=
  MO239499.link c248_7
    0
    81024601739408875185089505376813401166399685477232934026812621171629265663446499630
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c248_9 : Nat.Prime 191010418129644578217989669025814278263661071414289417444270480001587886670699672968794965161 :=
  MO239499.link c248_8
    0
    44442739545870148044245692932987234481952678288204029711884576176414344513578854736676020376
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c248_10 : Nat.Prime 28269541883187397576262471015820513183021838568999444141211540790715822533957098077917226121991 :=
  MO239499.link c248_9
    0
    14206539478504753914245608561647985223902478686739960737956193861143091620509654458918275991560
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c248_11 : Nat.Prime 1521212318276197050976259827832317634891588155236430899757552818139940479103914543204340327205869779 :=
  MO239499.link c248_10
    0
    596973200399662110635072012557849760709197996982501303341442578548186838295255797226155256450128925
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c248_12 : Nat.Prime 6477797744960458237808133980191990449919036408853982284676361879429806155943404112920038945766208855867825307 :=
  MO239499.link c248_11
    0
    3278655402480617557090198414456179435803435154756057646003333793324825560266915148778149933499256539032170189
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c248_13 : Nat.Prime 54277467305023679574594354620028687979871606069787517563169712014772944544170141398468317280456151078483652572171 :=
  MO239499.link c248_12
    0
    39355821723937185476846655131593216231203022908747414690977136993166227797494232430778040454678894223477785126628
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c248_14 : Nat.Prime 1582928075808168798491521078890099576664327681103785145961528688600972431112107110659538506365473796694315775822823189576391 :=
  MO239499.link c248_13
    0
    294133756056489945616803299808518764960407882943524652945176806753183079941076291755862494264652147842273436425851584894549
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c248_15 : Nat.Prime 311673789342401011916585025870223936346476127426291983884387114228702735436737492600229569481463979823923472083775513601443998373 :=
  MO239499.link c248_14
    0
    160159968447156775017453364765480303749398507174452380732009819623974839058575226706813453274381225730975476488292633543415173599
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c248_16 : Nat.Prime 1246695157369604047666340103480895745385904509705167935537548456973285075083063848066315110313098490648099445878280246492618672787 :=
  MO239499.link c248_15
    0
    466766837602127055497131631901966511355424767911345901715697197512766447019598292597751323213860698123906514832612167265836631014
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c248_17 : Nat.Prime 17453732203174456667328761448732540435402663135872351097525678397395697884619673445700316534506104769050490163301418093141492997519 :=
  MO239499.link c248_16
    11066473392801137012247799851589611088276380900604554861547960326066069563306061887998726490563602910311561159889530652821841274396
    13105576455688968403208530330842487064866038503147431470244263275756687300264624132152434357960039190333367709619144975898863921066
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c248_18 : Nat.Prime 9878812426996742473708078979982617886437907334903750721199533972928872567384370751174683632810074114122985179991645826106099514537127 :=
  MO239499.link c248_17
    8025375300128134127044344112169518603391027063899630937616032780498833615503102889420150961786645389616341870692063569049114707899553
    1342664279420295658676629110846753913581003830717751199850964901624200911363919686131735793514435495575014297425263382859167497561431
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c248_19 : Nat.Prime 19757624853993484947416157959965235772875814669807501442399067945849194063204682495333612022446956278059129678073678807550571968495873 :=
  MO239499.link c248_18
    15860537159719609589019233582807887857035018817374107613240135893316577228602095579471162411205102341304643360328959053790776660306115
    13052710579520079237125872347929252145976413372367882439915421596943264528917134885969182291336272742149303435297569850958157219802734
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c248_20 : Nat.Prime 23681300806824040294532045276376057770197224832140490537373570771967745467338748718536886899890726738002445087618159694823692118303825136030608676411 :=
  MO239499.link c248_19
    5013870242239340004281539027970750309441003653834596365703253655090242417528319412661136026500616078781877197152178974851977409038557893935040998944
    15078284493738667839856532424974371818557102554539562203206351840970345208862674897059803223021845986368464653263364641532027188759464804200679146534
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c248_21 : Nat.Prime 512721002196027921386577928796597276638074891008262790664563778601100941608189129742965933622894325130823698983994489645517293524046356894467075959505888401327057 :=
  MO239499.link c248_20
    504137884909958717226580113632567921480937411221509362164381877692783498467435202880468321773613487006520027296941957806665149809315413041182559375732879788916867
    471204797678572241482004640313005698059370947668734596259743693759842000147890401626821198423243791410069230262482184688156228891266447814795632022922054917733295
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c248_22 : Nat.Prime 10254420043920558427731558575931945532761497820165255813291275572022018832163782600729497801269132788146033980942933043690149337738888820772236380032253440973150761 :=
  MO239499.link c248_21
    4028401931366994055683899201599708518721788816073826290399537412913898241859443026090353829684033016404024174851692960967059540300494644388351302400105729566355177
    5698686219319560873444658397595739315922855091608729832836048864917345989073800348760202561826597101867841848084895609661089891338082753084241346251245784373669201
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c248_23 : Nat.Prime 2228146203961054681189769207040997288254386501006799328905739856663866699118256061592519069618877264075494551644458611130639658020150624194832241026059347574064409687728392926680399 :=
  MO239499.link c248_22
    852010640383222756405429954634231385283453900863600284263755433803283338143253530243295158373533251581541681612673672229192626758309821902261751292835068850026975501093148794359468
    2050780939165661852390591078452667440451925924304997053958004207399165133990162634362204683985101656172584711073881524611479787660919510831941585299493813766930712955881789856935566
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c248_24 : Nat.Prime 1893216470497301555899128987067409311586629742672288269200706476606196130207374802269220670619385833866797572548897913674580035974491409328097988703476262445153154315337092815280420778179070277 :=
  MO239499.link c248_23
    713585662343487352286105867163469167230387252876425355642097587796033999211404979901203892368605496502359012161914146644155144611748389338106862094698947410595379435480266270307458559061089565
    325558458375370662934799219701392668809467495499177086010282948069809059749847514912883550779584810041797879754030502910616452126692781230405116990363161831555454427216423745896441820534450681
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c248_25 : Nat.Prime 2901788900820143168885030941906687602375538631794642417869231927197546632899943935243684063559534953848279601094562768664587758631700427666188422318824726658639907490139478984931611880852711776118095251 :=
  MO239499.link c248_24
    144727296862566869021104365559980547447697879312473923415381559272338616069059651108060702101865141482042388107920289880859042663982684952601218512672967194981363946880401401222754439293342683500063880
    2201566845892278068988928527243833035375728265747094085562542332130239296121142788705340975764227340272247149935238110026715909028741229329089129590094555657554889795063003639389971333231223334603520685
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c248_26 : Nat.Prime 670356762922965374159975423044573436462785057024039318164060613661541235399380548200319673943205967363209063445237858144701093641438330005586614960470063832751434518546734737910716690112309987064765919048281 :=
  MO239499.link c248_25
    44379637037373338690501328643231102945355633949064473317038431547500513352610124825461717115902406232813682184234313673757061729901078955307298474703404508933958795940492649492025572345297169957801157754412
    650731502479708120846390430265799506697426728710446872121133428591144740513034942309805853149146474355684166614150833526936242010262014048218023603832754841444445451820714229977251760174187066017910096747787
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c248_27 : Nat.Prime 50806560666459162492709030994743644555467385029947735759499834630073692622236026369125710505232433389656687945379644835010644739030341142080951027375958963398952293776676334522973619214450767016537220535785795841473217 :=
  MO239499.link c248_26
    13040497727901852120180101148883120851697561013232452413567404449777615993927108485397052236881068295996425903748583269052690802564180306938057811653543783165885116754268285776205650902699156126078335243447972347204496
    37754267615780520446814007042762480072188944291184583490842139947893085330080056698444701993480882552142294016725914365040698591275874416990600635332269020625035401399547527216601816862533354993287477050798006755653351
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c248_28 : Nat.Prime 193657017633608650715269420429216163331544240846065261876997794235155782286343159883105101767953622870212096113328374702357382071847732068329940637112691277694969442283910938621508959330515626748964114433151618497329408139367668937 :=
  MO239499.link c248_27
    97591868834039181753432323672148218888081816825381945920692121754376815127695432549811827704896207192657827683737032301269802964128335325505416950450488495245714232806378117820749790387225357708376719618309613640449284351877538649
    170669628972332978377275576696851935626339822059410061903854897230438470566224648826215494656933469678667355954659079398169599228313368029385729107281219927394080313951345061953867474177567419337193335041086390529310106753057644201
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c248_29 : Nat.Prime 145407274871369089466915119230330212650869135633724890890016118396419491263567407540966682104072348843684998404155158286724260249668544642189400035203739537419549408914676130990287740039189381066021225279495511510628133262093115846854075962373 :=
  MO239499.link c248_28
    60202497108355008792686259741275215946573180640326181764074534871111144743475836614184754742729577858603793815844075095447615696408894708615470225987852701120048625186604720982638509556128838145754217551912158629620295477804117710537965492558
    51344887792639348330922544107284990025984550399217633816672555482025433637465661448006438268050114030146940979217274186616987836502088726005864052074880519670090322224245435144698936609637129344860971991735384817759598948453796439226960597571
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c248_30 : Nat.Prime 199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999996663333 :=
  MO239499.link c248_29
    31881785758215157696518494152648893376708095300860982529893113406433308351762585863099086937192412570631530961019094664073250126475746047858623083685795567940138638866244449604534621441859212555191363450536154815913726304542431182466426015799508867
    179145543943605293451981833437922571177452475737149170541590603461290166211400033136734716243980739220004072417774036969786858411297929729649640906633018774336562443639294869236950035895747358551158985199240982196027461022601545000046040148709510545
    (by decide +kernel)

end DigitCertificates

open TwoPositions

theorem OMA.solution : OMA.R_oeis_a213653_R1_H2_R1.H1 := by
  intro k c hi lo hc hp
  rcases classify k c lo hi hc hp with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨7, 7, by decide, by decide, by decide, by decide,
      twoFactors Nat.prime_three DigitCertificates.c43_4 (by decide +kernel)⟩
  · exact ⟨9, 7, by decide, by decide, by decide, by decide,
      twoFactors Nat.prime_three DigitCertificates.c53_4 (by decide +kernel)⟩
  · exact ⟨8, 4, by decide, by decide, by decide, by decide,
      twoFactors Nat.prime_three DigitCertificates.c55_4 (by decide +kernel)⟩
  · exact ⟨9, 5, by decide, by decide, by decide, by decide,
      twoFactors Nat.prime_three DigitCertificates.c147_17 (by decide +kernel)⟩
  · exact ⟨3, 2, by decide, by decide, by decide, by decide,
      twoFactors Nat.prime_three DigitCertificates.c207_29 (by decide +kernel)⟩
  · exact ⟨10, 1, by decide, by decide, by decide, by decide,
      twoFactors Nat.prime_three DigitCertificates.c236_28 (by decide +kernel)⟩
  · exact ⟨7, 4, by decide, by decide, by decide, by decide,
      twoFactors Nat.prime_three DigitCertificates.c248_30 (by decide +kernel)⟩
