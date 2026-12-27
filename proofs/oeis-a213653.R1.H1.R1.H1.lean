import OMAReductions.R_oeis_a213653_R1_H1_R1
-- Credit: @survexman, @Pampasgras, @Alienchisel
-- Source: https://github.com/ddanila/lefttosolve/blob/0d972d4b2a526e049c7d499b66571f38fb73f92d/proofs/oeis-a241100.R1.H1.R1.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1.H1.lean

/-!
For each of 272 exponents and each of the six allowed leading digits,
exclude the antecedent by a proper divisor (1292 cases) or a base-two
Fermat test (322 cases), or exhibit a position that yields a product
of two primes (18 cases). Each smaller factor is below a million.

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

namespace OnePosition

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

-- Each row lists the small divisors for c = 3, 4, 6, 7, 9, 10, respectively.
def factors : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(34129, 73571, 7, 13, 11, 23), (19, 77513, 19441, 0, 7, 761), (7, 149, 19, 23, 11, 7), (23, 233, 13, 0, 47743, 5449), (2383, 59, 113, 17, 11, 38431), (0, 7, 46811, 31, 23, 19),
   (1783, 15139, 7, 13, 11, 31), (211, 23, 193, 163, 7, 0), (7, 19, 17, 43, 11, 7), (0, 17, 13, 47, 31, 29), (0, 31, 0, 59, 11, 0), (29, 7, 0, 69439, 47, 51031),
   (241, 71, 7, 13, 11, 17), (0, 0, 0, 0, 7, 0), (7, 0, 0, 0, 11, 7), (0, 191, 13, 67, 151, 0), (2083, 29, 499, 131, 11, 29383), (263, 7, 23, 0, 71, 61),
   (17, 131, 7, 13, 11, 127), (19, 2671, 443, 0, 7, 401), (7, 1259, 19, 17, 11, 7), (409, 0, 13, 179, 0, 31), (59, 0, 0, 547, 11, 23), (3691, 7, 0, 443, 17, 19),
   (43, 0, 7, 13, 11, 0), (23, 17, 3217, 39209, 7, 0), (7, 19, 0, 0, 11, 7), (53, 2063, 13, 0, 23, 0), (593, 8069, 29, 0, 11, 17), (47, 7, 0, 43, 0, 1381),
   (0, 0, 7, 13, 11, 12119), (1873, 113, 743, 887, 7, 0), (7, 251, 71, 1789, 11, 7), (0, 47, 13, 479, 193, 0), (17, 0, 0, 0, 11, 71), (9337, 7, 277, 31, 4297, 0),
   (61, 0, 7, 13, 11, 31), (19, 0, 503, 0, 7, 29), (7, 11351, 19, 0, 11, 7), (29, 743, 13, 0, 17, 0), (53, 31, 17, 2801, 11, 10223), (0, 7, 661, 7211, 0, 19),
   (241, 311, 7, 13, 11, 0), (191, 10337, 0, 107, 7, 179), (7, 19, 373, 5431, 11, 7), (43, 0, 13, 229, 0, 0), (307, 0, 757, 23, 11, 47), (23, 7, 0, 6449, 401, 0),
   (0, 0, 7, 13, 11, 1721), (9239, 127, 61, 0, 7, 6869), (7, 569, 0, 31, 11, 7), (0, 23, 13, 0, 0, 31), (30949, 0, 0, 17, 11, 0), (53, 7, 3623, 1237, 97, 59),
   (2393, 0, 7, 13, 11, 311), (19, 31, 59, 47, 7, 0), (7, 3221, 17, 4481, 11, 7), (1487, 17, 13, 401, 47, 0), (131, 0, 2741, 263, 11, 5471), (20879, 7, 0, 3257, 4513, 19),
   (2111, 0, 7, 13, 11, 17), (71, 0, 23, 1021, 7, 0), (7, 19, 1597, 719, 11, 7), (0, 17959, 13, 113, 44383, 109), (487, 3271, 0, 6779, 11, 0), (1439, 7, 97, 31, 1193, 29),
   (17, 0, 7, 13, 11, 23), (29, 89, 71, 0, 7, 199), (7, 0, 83, 17, 11, 7), (23, 631, 13, 379, 31, 71), (463, 31, 0, 311, 11, 0), (317, 7, 0, 43, 17, 359),
   (241, 29, 7, 13, 11, 0), (19, 17, 757, 0, 7, 0), (7, 2371, 19, 29, 11, 7), (47, 1303, 13, 0, 0, 389), (57283, 179, 69233, 1811, 11, 17), (311, 7, 0, 347, 0, 19),
   (233, 409, 7, 13, 11, 28559), (53, 47, 479, 223, 7, 269), (7, 19, 941, 31, 11, 7), (77237, 2953, 13, 67, 0, 31), (17, 71, 0, 701, 11, 0), (0, 7, 23, 3691, 1511, 541),
   (359, 0, 7, 13, 11, 839), (11971, 31, 0, 0, 7, 0), (7, 151, 0, 0, 11, 7), (43, 0, 13, 9343, 17, 149), (56333, 0, 17, 163, 11, 23), (643, 7, 1801, 181, 113, 2029),
   (617, 0, 7, 13, 11, 1823), (19, 127, 47, 5333, 7, 0), (7, 0, 19, 43, 11, 7), (0, 457, 13, 0, 23, 29), (0, 109, 0, 157, 11, 89), (29, 7, 0, 31, 367, 19),
   (61, 0, 7, 13, 11, 31), (211, 0, 179, 1579, 7, 0), (7, 19, 0, 0, 11, 7), (773, 881, 13, 293, 31, 0), (823, 29, 757, 17, 11, 0), (293, 7, 0, 47, 167, 739),
   (241, 0, 7, 13, 11, 127), (0, 383, 1823, 1747, 7, 181), (7, 61, 17, 0, 11, 7), (53, 17, 13, 4423, 0, 0), (3889, 0, 0, 449, 11, 0), (0, 7, 0, 491, 10177, 49739),
   (43, 0, 7, 13, 11, 17), (19, 0, 61, 0, 7, 251), (7, 191, 19, 31, 11, 7), (0, 89, 13, 0, 199, 31), (1151, 0, 29, 23, 11, 863), (23, 7, 59, 43, 0, 19),
   (17, 0, 7, 13, 11, 0), (0, 31, 0, 61, 7, 431), (7, 19, 113, 17, 11, 7), (0, 23, 13, 773, 1847, 0), (53, 0, 0, 827, 11, 30241), (0, 7, 0, 0, 17, 659),
   (1811, 59, 7, 13, 11, 439), (47, 17, 0, 2753, 7, 29), (7, 401, 103, 313, 11, 7), (29, 0, 13, 58309, 0, 0), (0, 0, 72019, 3079, 11, 17), (0, 7, 0, 31, 0, 571),
   (6299, 0, 7, 13, 11, 31), (19, 31543, 23, 167, 7, 0), (7, 29, 19, 619, 11, 7), (43, 0, 13, 7159, 31, 929), (17, 31, 1321, 29, 11, 5303), (53, 7, 3119, 21379, 1153, 19),
   (241, 251, 7, 13, 11, 23), (0, 127, 0, 0, 7, 0), (7, 19, 997, 23, 11, 7), (23, 0, 13, 2003, 17, 0), (419, 0, 17, 0, 11, 0), (0, 7, 47, 0, 23, 61),
   (59, 4909, 7, 13, 11, 47), (0, 23, 0, 0, 7, 71), (7, 9479, 29, 31, 11, 7), (7541, 0, 13, 1873, 4937, 31), (0, 6569, 727, 41257, 11, 1097), (0, 7, 0, 0, 0, 10889),
   (53, 8039, 7, 13, 11, 127), (19, 31, 0, 0, 7, 0), (7, 0, 19, 131, 11, 7), (163, 257, 13, 47, 9161, 48409), (0, 131, 311, 17, 11, 0), (5381, 7, 23, 107, 47, 19),
   (43, 149, 7, 13, 11, 0), (29, 2089, 0, 199, 7, 0), (7, 19, 17, 0, 11, 7), (523, 17, 13, 269, 751, 0), (0, 0, 757, 21023, 11, 23), (0, 7, 0, 31, 0, 151),
   (61, 29, 7, 13, 11, 17), (23, 0, 0, 19463, 7, 4409), (7, 0, 0, 29, 11, 7), (0, 69761, 13, 1511, 23, 251), (653, 31, 467, 24203, 11, 0), (2909, 7, 97, 193, 19031, 0),
   (17, 2749, 7, 13, 11, 0), (19, 0, 0, 5101, 7, 0), (7, 61, 19, 17, 11, 7), (197, 1039, 13, 2341, 151, 0), (71, 0, 12377, 0, 11, 199), (47, 7, 0, 0, 17, 19),
   (113, 0, 7, 13, 11, 0), (0, 17, 61, 163, 7, 59), (7, 19, 0, 31, 11, 7), (43, 47, 13, 683, 0, 31), (5237, 229, 71, 157, 11, 17), (0, 7, 277, 233, 0, 0),
   (0, 8641, 7, 13, 11, 71), (44501, 31, 0, 61, 7, 569), (7, 4871, 379, 43, 11, 7), (0, 11887, 13, 4937, 0, 29), (17, 59, 0, 23, 11, 5081), (23, 7, 13883, 3253, 0, 1171),
   (0, 0, 7, 13, 11, 0), (19, 0, 757, 0, 7, 0), (7, 251, 19, 0, 11, 7), (53, 23, 13, 0, 17, 131), (0, 29, 17, 59, 11, 47), (3023, 7, 1321, 31, 0, 19),
   (0, 0, 7, 13, 11, 31), (211, 71, 0, 569, 7, 631), (7, 19, 4423, 0, 11, 7), (193, 0, 13, 2153, 31, 1579), (3833, 31, 103, 0, 11, 0), (0, 7, 83, 0, 2297, 0),
   (43, 691, 7, 13, 11, 0), (0, 36871, 23, 47, 7, 1151), (7, 991, 8011, 0, 11, 7), (0, 31327, 13, 0, 47, 4259), (53, 0, 29, 17, 11, 0), (811, 7, 107, 43, 433, 61),
   (0, 181, 7, 13, 11, 23), (19, 89, 193, 179, 7, 0), (7, 0, 17, 23, 11, 7), (23, 17, 13, 0, 113, 31), (67003, 109, 3049, 107, 11, 3257), (2473, 7, 229, 0, 23, 19),
   (0, 1609, 7, 13, 11, 17), (0, 23, 1093, 349, 7, 29), (7, 19, 0, 971, 11, 7), (29, 0, 13, 883, 26497, 16111), (0, 0, 757, 0, 11, 0), (53, 7, 3637, 0, 1279, 71),
   (17, 0, 7, 13, 11, 223), (0, 30977, 60527, 18587, 7, 191), (7, 29, 227, 17, 11, 7), (43, 1481, 13, 67, 24097, 2381), (22013, 2711, 0, 29, 11, 0), (4871, 7, 23, 31, 17, 37649),
   (61, 0, 7, 13, 11, 31), (19, 17, 3853, 6379, 7, 0), (7, 5711, 19, 43, 11, 7), (701, 0, 13, 1297, 31, 401), (257, 31, 0, 1061, 11, 17), (21383, 7, 491, 41453, 0, 19),
   (53, 71, 7, 13, 11, 167), (23, 0, 1103, 0, 7, 0), (7, 19, 29, 0, 11, 7), (409, 98953, 13, 311, 23, 229), (17, 28279, 5297, 2659, 11, 89), (0, 7, 313, 8543, 71, 59),
   (163, 359, 7, 13, 11, 127), (317, 0, 47, 42157, 7, 0), (7, 2939, 373, 31, 11, 7), (0, 0, 13, 4973, 17, 31), (311, 251, 17, 823, 11, 0), (191, 7, 3301, 0, 7129, 29),
   (43, 941, 7, 13, 11, 10151), (19, 31, 131, 61, 7, 149), (7, 59, 19, 1423, 11, 7), (0, 31799, 13, 0, 3257, 0), (599, 0, 367, 0, 11, 21839), (0, 7, 76991, 43, 3079, 19),
   (0, 29, 7, 13, 11, 0), (461, 0, 73883, 509, 7, 0), (7, 19, 71, 29, 11, 7), (0, 89, 13, 0, 25849, 0), (4157, 10009, 0, 17, 11, 71), (23, 7, 1607, 31, 97, 0),
   (4337, 8831, 7, 13, 11, 31), (97, 0, 41149, 0, 7, 2441), (7, 0, 17, 0, 11, 7), (379, 17, 13, 0, 31, 0), (4517, 31, 107, 157, 11, 359), (6547, 7, 4969, 0, 7993, 0),
   (109, 2609, 7, 13, 11, 17), (19, 0, 0, 69877, 7, 11519), (7, 179, 19, 1187, 11, 7), (43, 113, 13, 107, 1543, 0), (42533, 431, 0, 0, 11, 0), (283, 7, 97, 401, 0, 19),
   (17, 0, 7, 13, 11, 0), (47, 127, 23, 1237, 7, 251), (7, 19, 0, 17, 11, 7), (53, 41969, 13, 7177, 449, 29), (709, 461, 757, 7529, 11, 0), (29, 7, 181, 0, 17, 0),
   (0, 2239, 7, 13, 11, 23), (0, 17, 0, 0, 7, 199), (7, 0, 11057, 23, 11, 7), (23, 10831, 13, 0, 167, 0), (1567, 29, 0, 0, 11, 17), (149, 7, 0, 181, 23, 0),
   (0, 199, 7, 13, 11, 89), (19, 23, 0, 0, 7, 409)]

def exceptional (k c : ℕ) : Bool :=
  ((k == 34) && (c == 3)) ||
  ((k == 39) && (c == 3)) ||
  ((k == 43) && (c == 6)) ||
  ((k == 53) && (c == 4)) ||
  ((k == 54) && (c == 10)) ||
  ((k == 55) && (c == 6)) ||
  ((k == 55) && (c == 7)) ||
  ((k == 57) && (c == 7)) ||
  ((k == 67) && (c == 7)) ||
  ((k == 78) && (c == 7)) ||
  ((k == 115) && (c == 7)) ||
  ((k == 147) && (c == 4)) ||
  ((k == 207) && (c == 6)) ||
  ((k == 210) && (c == 10)) ||
  ((k == 212) && (c == 7)) ||
  ((k == 236) && (c == 4)) ||
  ((k == 248) && (c == 4)) ||
  ((k == 253) && (c == 7))

def row (k : ℕ) : Bool :=
  let w := factors.getD (k - 29) (0, 0, 0, 0, 0, 0)
  [3, 4, 6, 7, 9, 10].all fun c =>
    exceptional k c || compOK ((c * 10^k - 2) / 2) (if c == 3 then w.1 else if c == 4 then w.2.1 else if c == 6 then w.2.2.1 else if c == 7 then w.2.2.2.1 else if c == 9 then w.2.2.2.2.1 else w.2.2.2.2.2)

theorem row_mem {l k : ℕ} (h : (List.range' l 8).all row = true)
    (lo : l ≤ k) (hi : k < l + 8) : row k = true := by
  apply List.all_eq_true.mp h
  exact List.mem_range'.mpr ⟨k - l, by omega, by omega⟩

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_29 : (List.range' 29 8).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_37 : (List.range' 37 8).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_45 : (List.range' 45 8).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_53 : (List.range' 53 8).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_61 : (List.range' 61 8).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_69 : (List.range' 69 8).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_77 : (List.range' 77 8).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_85 : (List.range' 85 8).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_93 : (List.range' 93 8).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_101 : (List.range' 101 8).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_109 : (List.range' 109 8).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_117 : (List.range' 117 8).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_125 : (List.range' 125 8).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_133 : (List.range' 133 8).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_141 : (List.range' 141 8).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_149 : (List.range' 149 8).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_157 : (List.range' 157 8).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_165 : (List.range' 165 8).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_173 : (List.range' 173 8).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_181 : (List.range' 181 8).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_189 : (List.range' 189 8).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_197 : (List.range' 197 8).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_205 : (List.range' 205 8).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_213 : (List.range' 213 8).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_221 : (List.range' 221 8).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_229 : (List.range' 229 8).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_237 : (List.range' 237 8).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_245 : (List.range' 245 8).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_253 : (List.range' 253 8).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_261 : (List.range' 261 8).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_269 : (List.range' 269 8).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_277 : (List.range' 277 8).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_285 : (List.range' 285 8).all row = true := by decide +kernel

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem row_293 : (List.range' 293 8).all row = true := by decide +kernel

theorem table (k : ℕ) (lo : 29 ≤ k) (hi : k ≤ 300) : row k = true := by
  by_cases h29 : k < 37
  · exact row_mem row_29 (by omega) h29
  by_cases h37 : k < 45
  · exact row_mem row_37 (by omega) h37
  by_cases h45 : k < 53
  · exact row_mem row_45 (by omega) h45
  by_cases h53 : k < 61
  · exact row_mem row_53 (by omega) h53
  by_cases h61 : k < 69
  · exact row_mem row_61 (by omega) h61
  by_cases h69 : k < 77
  · exact row_mem row_69 (by omega) h69
  by_cases h77 : k < 85
  · exact row_mem row_77 (by omega) h77
  by_cases h85 : k < 93
  · exact row_mem row_85 (by omega) h85
  by_cases h93 : k < 101
  · exact row_mem row_93 (by omega) h93
  by_cases h101 : k < 109
  · exact row_mem row_101 (by omega) h101
  by_cases h109 : k < 117
  · exact row_mem row_109 (by omega) h109
  by_cases h117 : k < 125
  · exact row_mem row_117 (by omega) h117
  by_cases h125 : k < 133
  · exact row_mem row_125 (by omega) h125
  by_cases h133 : k < 141
  · exact row_mem row_133 (by omega) h133
  by_cases h141 : k < 149
  · exact row_mem row_141 (by omega) h141
  by_cases h149 : k < 157
  · exact row_mem row_149 (by omega) h149
  by_cases h157 : k < 165
  · exact row_mem row_157 (by omega) h157
  by_cases h165 : k < 173
  · exact row_mem row_165 (by omega) h165
  by_cases h173 : k < 181
  · exact row_mem row_173 (by omega) h173
  by_cases h181 : k < 189
  · exact row_mem row_181 (by omega) h181
  by_cases h189 : k < 197
  · exact row_mem row_189 (by omega) h189
  by_cases h197 : k < 205
  · exact row_mem row_197 (by omega) h197
  by_cases h205 : k < 213
  · exact row_mem row_205 (by omega) h205
  by_cases h213 : k < 221
  · exact row_mem row_213 (by omega) h213
  by_cases h221 : k < 229
  · exact row_mem row_221 (by omega) h221
  by_cases h229 : k < 237
  · exact row_mem row_229 (by omega) h229
  by_cases h237 : k < 245
  · exact row_mem row_237 (by omega) h237
  by_cases h245 : k < 253
  · exact row_mem row_245 (by omega) h245
  by_cases h253 : k < 261
  · exact row_mem row_253 (by omega) h253
  by_cases h261 : k < 269
  · exact row_mem row_261 (by omega) h261
  by_cases h269 : k < 277
  · exact row_mem row_269 (by omega) h269
  by_cases h277 : k < 285
  · exact row_mem row_277 (by omega) h277
  by_cases h285 : k < 293
  · exact row_mem row_285 (by omega) h285
  exact row_mem row_293 (by omega) (by omega)

theorem classify (k c : ℕ) (lo : 29 ≤ k) (hi : k ≤ 300)
    (hc : c = 3 ∨ c = 4 ∨ c = 6 ∨ c = 7 ∨ c = 9 ∨ c = 10) (hp : ((c * 10^k - 2) / 2).Prime) :
    (k = 34 ∧ c = 3) ∨
    (k = 39 ∧ c = 3) ∨
    (k = 43 ∧ c = 6) ∨
    (k = 53 ∧ c = 4) ∨
    (k = 54 ∧ c = 10) ∨
    (k = 55 ∧ c = 6) ∨
    (k = 55 ∧ c = 7) ∨
    (k = 57 ∧ c = 7) ∨
    (k = 67 ∧ c = 7) ∨
    (k = 78 ∧ c = 7) ∨
    (k = 115 ∧ c = 7) ∨
    (k = 147 ∧ c = 4) ∨
    (k = 207 ∧ c = 6) ∨
    (k = 210 ∧ c = 10) ∨
    (k = 212 ∧ c = 7) ∨
    (k = 236 ∧ c = 4) ∨
    (k = 248 ∧ c = 4) ∨
    (k = 253 ∧ c = 7) := by
  have hr := table k lo hi
  simp only [row, List.all_eq_true, Bool.or_eq_true] at hr
  have hcm : c ∈ [3, 4, 6, 7, 9, 10] := by
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  rcases hr c hcm with he | h
  · simpa only [exceptional, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, or_assoc] using he
  · exact absurd hp (comp_sound _ _ h)

open ArithmeticFunction in
theorem twoFactors {s p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hs : s = p * q) : cardFactors s = 2 := by
  rw [hs, cardFactors_mul hp.ne_zero hq.ne_zero,
    cardFactors_apply_prime hp, cardFactors_apply_prime hq]

end OnePosition

namespace DigitCertificates

open SemiprimeCert

theorem terminalPrime (p : ℕ) (rows : List (ℕ × ℕ × List (ℕ × ℕ)))
    (h : seqOK rows [] = true) (hp : (rows.map Prod.fst).contains p = true) : p.Prime := by
  obtain ⟨entry, he, rfl⟩ := List.mem_map.mp (List.contains_iff_mem.mp hp)
  exact seq_sound rows [] h (by simp) entry he

-- Case 1, k = 34, c = 3, j = 10. Read the certificate from the terminal prime upwards.
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c1_0 : Nat.Prime 15364171749907 :=
  terminalPrime _ [(4302829, 6, [(2, 2), (3, 3), (39841, 1)]), (15364171749907, 2, [(2, 1), (3, 2), (7, 1), (17, 1), (1667, 1), (4302829, 1)])] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c1_1 : Nat.Prime 25593928805632787798581 :=
  MO239499.link c1_0
    0
    15266688606319388503488
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c1_2 : Nat.Prime 4285714285714285714285712857142857 :=
  MO239499.link c1_1
    0
    1069644418161970326835926010534160
    (by decide +kernel)

-- Case 2, k = 39, c = 3, j = 12. Read the certificate from the terminal prime upwards.
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c2_0 : Nat.Prime 5073765395407 :=
  terminalPrime _ [(32625779, 2, [(2, 1), (71, 1), (229759, 1)]), (5073765395407, 3, [(2, 1), (3, 1), (25919, 1), (32625779, 1)])] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c2_1 : Nat.Prime 2220545668440365066421157 :=
  MO239499.link c2_0
    0
    834585214491153441976226
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c2_2 : Nat.Prime 10718684968845070270767559839053 :=
  MO239499.link c2_1
    8631629361230240081543339150772
    7208601227675987520216226368403
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c2_3 : Nat.Prime 11952191235059760956175298800796812749 :=
  MO239499.link c2_2
    11265035020479527997838992238658505765
    2290664455405564658354353363492107108
    (by decide +kernel)

-- Case 3, k = 43, c = 6, j = 42. Read the certificate from the terminal prime upwards.
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c3_0 : Nat.Prime 8322236067793 :=
  terminalPrime _ [(8322236067793, 10, [(2, 4), (3, 1), (61, 1), (197, 1), (1399, 1), (10313, 1)])] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c3_1 : Nat.Prime 17861543176653432110317 :=
  MO239499.link c3_0
    0
    9148316363628494262916
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c3_2 : Nat.Prime 2564846153994800272006744423 :=
  MO239499.link c3_1
    0
    2558221034705334805547852857
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c3_3 : Nat.Prime 69079937195799471479938132476585999253 :=
  MO239499.link c3_2
    0
    28053206317759020842804557736100316792
    (by decide +kernel)

-- Case 4, k = 53, c = 4, j = 9. Read the certificate from the terminal prime upwards.
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c4_0 : Nat.Prime 5256809093501010631 :=
  terminalPrime _ [(1467307, 2, [(2, 1), (3, 2), (81517, 1)]), (5869229, 2, [(2, 2), (1467307, 1)]), (11456735009, 3, [(2, 5), (61, 1), (5869229, 1)]), (5256809093501010631, 3, [(2, 1), (3, 2), (5, 1), (13, 2), (97, 1), (311, 1), (11456735009, 1)])] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c4_1 : Nat.Prime 38546535322906422418374168949 :=
  MO239499.link c4_0
    0
    30813641146287549596154384145
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c4_2 : Nat.Prime 44444155227311091718219849709839 :=
  MO239499.link c4_1
    0
    37457319471463619760112687351519
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c4_3 : Nat.Prime 37441247895825269034553206449025996846921793 :=
  MO239499.link c4_2
    0
    33073669822296172111320585815078836731929388
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c4_4 : Nat.Prime 1872062394791263451727738585684100822339187657 :=
  MO239499.link c4_3
    1032603486430913619707091219184820391999224221
    1768549755605355690305039837653421874148163568
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c4_5 : Nat.Prime 667779632721202003338898163606010016694490816360601 :=
  MO239499.link c4_4
    229682339911515792092150330500390242262093633930538
    548365848880794378055633374356285702581901255048505
    (by decide +kernel)

-- Case 5, k = 54, c = 10, j = 7. Read the certificate from the terminal prime upwards.
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c5_0 : Nat.Prime 3986767388551 :=
  terminalPrime _ [(3986767388551, 17, [(2, 1), (3, 1), (5, 2), (97301, 1), (273157, 1)])] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c5_1 : Nat.Prime 2451407241085606923103 :=
  MO239499.link c5_0
    0
    2408729283033139942003
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c5_2 : Nat.Prime 1041423984008690257967779681 :=
  MO239499.link c5_1
    0
    866219904865731105250714315
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c5_3 : Nat.Prime 2857412670552442693227304239380959903186153 :=
  MO239499.link c5_2
    640558610674793218006095513827191776442200
    2365630325612953729856866834681478553474323
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c5_4 : Nat.Prime 59880239520958083832335329341317365269461077844251497 :=
  MO239499.link c5_3
    0
    5645538857497585098581064189518474296359178011045800
    (by decide +kernel)

-- Case 6, k = 55, c = 6, j = 4. Read the certificate from the terminal prime upwards.
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c6_0 : Nat.Prime 10531112713734875887 :=
  terminalPrime _ [(2706787, 3, [(2, 1), (3, 2), (150377, 1)]), (10531112713734875887, 6, [(2, 1), (3, 4), (13, 1), (25073, 1), (73681, 1), (2706787, 1)])] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c6_1 : Nat.Prime 26435788876319360010379909 :=
  MO239499.link c6_0
    0
    2943052279360223957026865
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c6_2 : Nat.Prime 2520011771577844561026259313610929 :=
  MO239499.link c6_1
    1097064078568358643130935751136388
    388951188780016409849149240494523
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c6_3 : Nat.Prime 14762228957903013446104649361192362801 :=
  MO239499.link c6_2
    11761066404364133143596524371531186718
    6999766961050766684491518169547596601
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c6_4 : Nat.Prime 26525038711681376814194401392546637730783293 :=
  MO239499.link c6_3
    8387939712626807617836801976295369280841184
    21238644256879193000696226010208079669626520
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c6_5 : Nat.Prime 1893521002303783886136270394799128980338940259412377 :=
  MO239499.link c6_4
    0
    921959352170639882037876594642682472461892375372833
    (by decide +kernel)

-- Case 7, k = 55, c = 7, j = 10. Read the certificate from the terminal prime upwards.
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c7_0 : Nat.Prime 14636705869 :=
  terminalPrime _ [(14636705869, 2, [(2, 2), (3, 2), (23, 1), (353, 1), (50077, 1)])] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c7_1 : Nat.Prime 21838654276201733023 :=
  MO239499.link c7_0
    0
    12899273468281782497
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c7_2 : Nat.Prime 150110015511939776782662868337959 :=
  MO239499.link c7_1
    0
    93280486753828793137715548473605
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c7_3 : Nat.Prime 1237129375743452228049803334555674317352941 :=
  MO239499.link c7_2
    0
    144334543481276950870653790525273450378781
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c7_4 : Nat.Prime 17619196569338246631885563875142709951455003981 :=
  MO239499.link c7_3
    2591626368412061629153955839829077023924320496
    12771957408053702317551123430072350847220576103
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c7_5 : Nat.Prime 721649484536082474226804123711340206185567010206185567 :=
  MO239499.link c7_4
    618536236573307347831876509879226817221005412942398330
    652177098186199115158044887539434955383410060546828736
    (by decide +kernel)

-- Case 8, k = 57, c = 7, j = 33. Read the certificate from the terminal prime upwards.
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c8_0 : Nat.Prime 169426459133641 :=
  terminalPrime _ [(18643943, 5, [(2, 1), (541, 1), (17231, 1)]), (169426459133641, 13, [(2, 3), (3, 2), (5, 1), (25243, 1), (18643943, 1)])] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c8_1 : Nat.Prime 192171742547350167092054437 :=
  MO239499.link c8_0
    0
    24209963864636302778419177
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c8_2 : Nat.Prime 2573889203784512941261436787148767258781 :=
  MO239499.link c8_1
    0
    1460809193416555693288564935730974926277
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c8_3 : Nat.Prime 999999999999999999999999857142857142857142857142857142857 :=
  MO239499.link c8_2
    464888794943504811952711590369649312165051692343576776400
    494224566876665995826381256393524255766649204050047331778
    (by decide +kernel)

-- Case 9, k = 67, c = 7, j = 26. Read the certificate from the terminal prime upwards.
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c9_0 : Nat.Prime 193477781217001 :=
  terminalPrime _ [(193477781217001, 11, [(2, 3), (3, 1), (5, 3), (7, 1), (26041, 1), (353797, 1)])] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c9_1 : Nat.Prime 14105297196748264746643 :=
  MO239499.link c9_0
    0
    7248067874641457624505
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c9_2 : Nat.Prime 93267441072660238647464473837 :=
  MO239499.link c9_1
    0
    9375407940338828520751762774
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c9_3 : Nat.Prime 24436447949977089783467578751500058444779171 :=
  MO239499.link c9_2
    0
    17252974095451217500000177392622395188646435
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c9_4 : Nat.Prime 21055074152783084978372018007424048122188962738254323407 :=
  MO239499.link c9_3
    0
    13942694074633972111333249071798572544791008098653888330
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c9_5 : Nat.Prime 11166055192215664380283936832030626894241489870792789918647312171 :=
  MO239499.link c9_4
    0
    9741073698911277071069585913062612346309163152306199626601177282
    (by decide +kernel)

-- Case 10, k = 78, c = 7, j = 3. Read the certificate from the terminal prime upwards.
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c10_0 : Nat.Prime 787020512715532399 :=
  terminalPrime _ [(278646397, 2, [(2, 2), (3, 1), (7, 1), (263, 1), (12613, 1)]), (787020512715532399, 6, [(2, 1), (3, 1), (223, 1), (919, 1), (2297, 1), (278646397, 1)])] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c10_1 : Nat.Prime 1714428957466139872023943 :=
  MO239499.link c10_0
    0
    982049430236710726077421
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c10_2 : Nat.Prime 235018902886233256157522823472441603 :=
  MO239499.link c10_1
    0
    228483855610866178215825562269680212
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c10_3 : Nat.Prime 493678099398056249354006180893053014841201229 :=
  MO239499.link c10_2
    0
    37300334464720196598611935898474685598338163
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c10_4 : Nat.Prime 12760902053400456548000098811830771044019185767614791546041 :=
  MO239499.link c10_3
    3953516718767727686182785064394509193097846130666967235282
    6459824620777492505688456289936928088924916480732311185613
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c10_5 : Nat.Prime 109502927177935868701385934572915579631168090269712433137759982543369 :=
  MO239499.link c10_4
    77816497733015117446488836620496209989087414394919743932108946688291
    17663844359686510814019476013296169737769041646281295442381352584777
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c10_6 : Nat.Prime 999999999999999999999999999999999999999999999999999999999999999999999999999857 :=
  MO239499.link c10_5
    395324896081791454361397843022913239416005073653827370093441511400113326638060
    134496024747580396760745729600781723855301484591727220503713444530126567916914
    (by decide +kernel)

-- Case 11, k = 115, c = 7, j = 24. Read the certificate from the terminal prime upwards.
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c11_0 : Nat.Prime 18343710908569 :=
  terminalPrime _ [(13409145401, 3, [(2, 3), (5, 2), (7, 1), (1831, 1), (5231, 1)]), (18343710908569, 13, [(2, 3), (3, 2), (19, 1), (13409145401, 1)])] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c11_1 : Nat.Prime 5881961311476183971239 :=
  MO239499.link c11_0
    0
    5214731565050057216866
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c11_2 : Nat.Prime 113601959184293223467770072994731459 :=
  MO239499.link c11_1
    0
    25061127707434762750568044835978544
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c11_3 : Nat.Prime 25186139628451525121497854651719968498615061 :=
  MO239499.link c11_2
    6230869758273210266598601922284258322736370
    23728052248140811611628810024953250703036258
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c11_4 : Nat.Prime 735016683510159669200218015057306837663723941577337 :=
  MO239499.link c11_3
    225182036722180587652553708014068205789460194438523
    97612092251392154494693562770210326019519128242623
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c11_5 : Nat.Prime 17245901632822283323006028735412301941702031595268369972311709817 :=
  MO239499.link c11_4
    7975301273520983099227165316656247484185586599268002155965318105
    3160698823263738352238001949579941068290687082683823032225551323
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c11_6 : Nat.Prime 586360655515957632982204977004017256837639740803591546406464286793 :=
  MO239499.link c11_5
    326444980846339566566412710383342608421597866584153557278418063757
    420939827972304981523965286220305626217163684023343560854165267580
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c11_7 : Nat.Prime 1440688130602707904237277628498870402921057148928750779559119195442923 :=
  MO239499.link c11_6
    0
    219951061282957846256375010025488680425200738273477641831606843239936
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c11_8 : Nat.Prime 1308912709360870020360406555652964223764245584739119554347911871266101746779 :=
  MO239499.link c11_7
    0
    161843295431735571945169080561997595275496610980000516999324462971294966205
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c11_9 : Nat.Prime 4956038164915510335391283559862349695922345044305986270342919989783544235565542080607 :=
  MO239499.link c11_8
    0
    3654256942734951259235369089808031975425806687145061778202882216062897462433761594421
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c11_10 : Nat.Prime 365603426550796437260497531182285154524606680869934069645014692108552870747041693058044858887 :=
  MO239499.link c11_9
    0
    21178212471846070666719453854339294904327278098738916193758055128412145977581758932912423727
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c11_11 : Nat.Prime 19376981607192211174806369152661113189804154085855070507074139947902534772754645957222338774009 :=
  MO239499.link c11_10
    12906386827087800259512990796462551697520366723462846745391271011039906258678641557039278012093
    15889041541143884966699927665418275168388503925163419338848888483914319230234423861772859791768
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c11_12 : Nat.Prime 1063947101282701170476443184452210275564204305044693448644877845991116986514540031015974006327236943957 :=
  MO239499.link c11_11
    0
    112022387449320057072868875246380407877150717948419779266607965752697661922349885546759377895487085733
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c11_13 : Nat.Prime 9575523911544310534287988660069892480077838745402246188192881010554480489424483111599675618325949812389 :=
  MO239499.link c11_12
    0
    8723396300358811489806571756002566931408709733634785392591497072667295408668576572467524172428237429950
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c11_14 : Nat.Prime 14161440420797086789399150313574752174792636050981185514869512441836941128869107829253489783329961561804572122193 :=
  MO239499.link c11_13
    0
    2094670717812528668948694040237931585072385417585099124788171718686402528195399250101751159170255337009744298985
    (by decide +kernel)

-- Case 12, k = 147, c = 4, j = 31. Read the certificate from the terminal prime upwards.
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c12_0 : Nat.Prime 84850833659227 :=
  terminalPrime _ [(1520543, 5, [(2, 1), (677, 1), (1123, 1)]), (9300497, 3, [(2, 4), (17, 1), (31, 1), (1103, 1)]), (84850833659227, 2, [(2, 1), (3, 1), (1520543, 1), (9300497, 1)])] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c12_1 : Nat.Prime 1814019524213799145879 :=
  MO239499.link c12_0
    0
    127851151277548448792
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c12_2 : Nat.Prime 290134732804500994938527921606524813 :=
  MO239499.link c12_1
    0
    199849737568512718242995969404701547
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c12_3 : Nat.Prime 216518038913404087794957505249722730189267395321399499061 :=
  MO239499.link c12_2
    154273114860039750113822429980427358386264100349796721705
    57459720833149514339003615417813173464220543113992911142
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c12_4 : Nat.Prime 123359204008561758384386883998473316700027093959214337890062429 :=
  MO239499.link c12_3
    26214893260151463667964680952249029128823422617528294514632310
    103834312058284363903275780616613587037999917539551964442372408
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c12_5 : Nat.Prime 53280690599357951872592461002200602710650274751658876095999120953571 :=
  MO239499.link c12_4
    52539901267500203895631280884286457720403671240497850988344432363960
    19670380814304838253817919567797980849200931927566155872391900757978
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c12_6 : Nat.Prime 4827283848992429797608749559260376802307491522668142751071657733529714211 :=
  MO239499.link c12_5
    0
    1318964581827994590094472202114839740986136466656312851120411350692286726
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c12_7 : Nat.Prime 32665177665825897597397010857287282107268425053652789776132409320526076424889722591 :=
  MO239499.link c12_6
    0
    9549535176208866979053414699313566844864363275721992251606847710249658569351068954
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c12_8 : Nat.Prime 96819586601507960478684740180999504165943611440138526894391054638054084541206180130211 :=
  MO239499.link c12_7
    0
    45507231358839021040062758441003453290868008827432995051619866606915780263269061429415
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c12_9 : Nat.Prime 3775963877458810458668704867058980662471800929475351929015135517199669442853479897679401 :=
  MO239499.link c12_8
    0
    1125065201510191653873516212703876608448617022851008017900851188821132390192615241154432
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c12_10 : Nat.Prime 13337661999623842094350183974006605857346403731623780677606200848179189227906318480747228852931971 :=
  MO239499.link c12_9
    4042560288555287924783084329975824413910745511890082802627409310963529949081180349025540153407505
    10964517294921975273565395589366997470162284216942673645580914432007573021299075435009317167568013
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c12_11 : Nat.Prime 113832557075991616031229779007618932819124488882581283111664593808274321319676433638752312347857942185273 :=
  MO239499.link c12_10
    34822306030286093399246714065322738800892213832342247244606617333473335939337482137412177352424235590056
    85396683917597778990733043314167059719056065761079646152688874197054933103928783538441334698481923744465
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c12_12 : Nat.Prime 11392362312165240932405476283082502796537978847368734820069748335949247983790869437041807120169028345795805597 :=
  MO239499.link c12_11
    8805683385274111901736235510539326436655850538426387153936127345992143459705178937849288338684821307479100105
    1916324578585531252646774840324409090427247828794332858716725064261187515600489453808786756827102588161349231
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c12_13 : Nat.Prime 677151117639289770572905029742485614993144730136658691283737091656581025123605859192383543911665163792791021115892884957 :=
  MO239499.link c12_12
    0
    334431497130061924098529833869924420076660593404761428127777379910965918617668700360546627001559338568979934155974772786
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c12_14 : Nat.Prime 43337671528914545316665921903519079359561262728746156242159179347144841808591621898196610490842896243325295596711293092781 :=
  MO239499.link c12_13
    19219262252550146009703020691891636174935672789681125095959056346890411975691163144168980233623628177067486426816694459322
    38730605774212783709554738386378815963856270645609394911128830393274333523548675723131828242196053427971957138515403334460
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c12_15 : Nat.Prime 2103513414080723663012142062433222391828675619850893406059511706923786751499668081444834414553923598954866550460540462890927205080417 :=
  MO239499.link c12_14
    732570572102536586369738555997917898770854839043567168417463464611689069981558582439518556141683577209055368310030839209243849524886
    1204578635800879198133530169780618580838507880341651152381434566386866500207855319535430491771947872823731710013149165694691713794249
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c12_16 : Nat.Prime 1724880999546193403669956491195242361299514008277732592968799599677457149526742482456068467362579741687960609737321773451263832259865517 :=
  MO239499.link c12_15
    806654489392164832649503489468338828881593694939246911871506905191175252252998598558764638682271338256425244461710401913168302941775669
    1563750826749270308229030083218967888096923770419037385256489458017421722977237915502934519188681559851975012318253739089869087690665353
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c12_17 : Nat.Prime 1379809931181979682298763345349178150709739733351730799082426395763983509555975523303355317123389734947078371534188990586309530158315099498161 :=
  MO239499.link c12_16
    857698313767617344858247927985504843221732539752415393138642345885060385733189969504090876795350755842498430231868579783684121080912588822783
    1351976301696672388693075617096614175499568934150823655157644934304512051276082498833348902411699606726322865508440188871951802876681861181182
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c12_18 : Nat.Prime 2552648372686662412252712188895979578813018506700701978302488832163369495851946394384173580089342693044033184428844920229738353541799617102744097 :=
  MO239499.link c12_17
    1022490411655299286063307406694643625004405559972975483051274258818736450383225109841420353431919338315788220097451433454855971496256200009625100
    2206845050879113878285405864325923805180185210407918858674267606841162837173838180860247930537086230119034020316558920452480632472433485836155690
    (by decide +kernel)

-- Case 13, k = 207, c = 6, j = 136. Read the certificate from the terminal prime upwards.
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c13_0 : Nat.Prime 451235706343 :=
  terminalPrime _ [(451235706343, 3, [(2, 1), (3, 1), (23, 1), (3407, 1), (959737, 1)])] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c13_1 : Nat.Prime 49227541771949907907 :=
  MO239499.link c13_0
    0
    45155955024793768528
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c13_2 : Nat.Prime 65865229703240695085783024323 :=
  MO239499.link c13_1
    0
    62350294659235930466850319534
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c13_3 : Nat.Prime 11005882287722410522437930679600501 :=
  MO239499.link c13_2
    0
    9231145846125907345454642056127332
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c13_4 : Nat.Prime 2881171934109075841284822443536785315693721 :=
  MO239499.link c13_3
    0
    2714936312114167228195182311808829630855139
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c13_5 : Nat.Prime 3293179520686673686588484502496658913143685991 :=
  MO239499.link c13_4
    0
    206662016400078747096182233473064280974240306
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c13_6 : Nat.Prime 299679336382487305479552811813572305547861003073 :=
  MO239499.link c13_5
    0
    62604272803184793165630770154978561435219148393
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c13_7 : Nat.Prime 607749694183684255512533053667811701760960614196619 :=
  MO239499.link c13_6
    0
    40974380500629864958231527721291997885628367405804
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c13_8 : Nat.Prime 145193225189564719694710684114024485068467534422486234829 :=
  MO239499.link c13_7
    0
    86802205717569850472644293047724525211034654485065001494
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c13_9 : Nat.Prime 1742318702274776636336528209448788844723965045449146261843 :=
  MO239499.link c13_8
    415760163923623957620714567902580563364074212448053577799
    859019405386951843504574377570365582202150676974434950724
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c13_10 : Nat.Prime 10553224379678322086290351364629529523576799725489143820060121 :=
  MO239499.link c13_9
    4165324215334154341063548544860604418077376603717287906480067
    2177310806754113905595584157692795477768042220409632961402209
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c13_11 : Nat.Prime 3144034956580996208491114049639993627721346529406684252450897416952788347 :=
  MO239499.link c13_10
    0
    1865452845212380270159146334121322006020961673561345030014605477845091227
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c13_12 : Nat.Prime 76453418916507185561317524010207904449346045526455836358392385895008200031562591308618259631 :=
  MO239499.link c13_11
    38937434027448824660088752623346954843828741234747533005827106432566857916863091836109966636
    71356552249562950186294928664038657033231963475634576298969429019344604762851345493675055435
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c13_13 : Nat.Prime 176200113591264622154084704084640123535456624374808780838274196985305521929280975007189054807179675743 :=
  MO239499.link c13_12
    69419174160577215605584001441064521409884026140198851367172258623576914111867203365630279697200973876
    154898106661850431828680720491185449876359773640236809119873362072176129058217468829564808110422408087
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c13_14 : Nat.Prime 1836708246047916248917121228050500736334831430693464623772640114602562717568048204210746286095144165772444719628510867013 :=
  MO239499.link c13_13
    970932357827961665340311195355425629784563526925811679301067566952007304691088174675190755675196065876831739642445596553
    1793884390914253583472050677929019861107696502461800829891239052776018463838166278500516706416195478060345683388245480928
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c13_15 : Nat.Prime 235098655494133279861391517190464094250858423128763471842897957977577768109090383490496835110798638117414432064589409038729 :=
  MO239499.link c13_14
    15265881480193595139225607740447870048655765958700212617203305271656697096588850204331376529967959032173607205715579812742
    25165970607287641878847648174946225545403732127347957567657986664747122295383960877517864942730053594042247391684665325707
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c13_16 : Nat.Prime 5531830221512244601814566655976111806506204795995756958855816444151226495870542330167757423194838039239418211370999351601797453133 :=
  MO239499.link c13_15
    3430841095499727391987809295299849695716681188873809574478370994443681891771388974684319474920423621106833237794952797848690704385
    1191789206919403875237306153581010758499512298193104268199971184691795880241774889160069537669450971837068387948000051763912675160
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c13_17 : Nat.Prime 8088325103064202613632581336366563626597921231159850213977193836006310614320841922642084650143445756566623329019538268708807862062916377746677 :=
  MO239499.link c13_16
    4675407986474398183800596003631005385231592508639186985944716187610481268408764864147043461152230874841110050757117265337389238191390710886909
    182886261795242950454266607762269404208159749175168037391620288589847134810632267852033670320575288285533033774056528819243344275815684786047
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c13_18 : Nat.Prime 19028286281114926629132692813845195658516458767419879539094615085222678111474240031939112702702950317361387332830751928776906427873148533358188087061 :=
  MO239499.link c13_17
    6553768600689168937459248387288620645020281792043379446755124887709760298429855080187117860134360042292648449017384212528273994297496867021386395193
    13018120231643785499605339653989868342926348430356894146689270173398667038251222636807474547302046038658441233316277356836159883960687639126792762306
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c13_19 : Nat.Prime 380565725622298532582653856276903913170329175348397590781892301704453562230636034915565222484794317263215770028348158000655607645734005702914234308197 :=
  MO239499.link c13_18
    86786081234673714666166185639530706447865717370056505072669678252315942750109069409317589714784410947752345267579182424896945825363027146141651649727
    310955983098108968515265117090817992785593319743669692815637457628514129595086985840063552187633259223261414856250158590426685079519258220694932083075
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c13_20 : Nat.Prime 5068323441544415838197618844760914117795943515509998123520221593206190208621640784903241454059972170745864947213015806149909947285647460084346735665376829836943 :=
  MO239499.link c13_19
    558278442342129908938048915918506960919382153000375424704735310686358237887849092817557813144083248728892723034114778577129799329728302446974459218067892103044
    1415396033897054442319077735797351975909029648548901995430228977537222354658378186558566492526959852056905060989699184720498411651976547091768708059127739036378
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c13_21 : Nat.Prime 34783903779319325897550258131594153590433560346945117121719280794174083401770320713704260383908386083180222180486566354031111699225563900868512018253608304664902787 :=
  MO239499.link c13_20
    24789177308433873421880127565404768179748575641951897617891021786873731071333808959476510823121149278408596417683079437889146791534258508854638851292527466313004850
    32779985704559227282023769592844307586921025242061143446531114760975720791355846077893077381352465764680760252491698935869123495128396015591036434374720901701190216
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c13_22 : Nat.Prime 15061430336445268113639261770980268504657731630227235713704448583877378112966548869259939990527525779054744905975622265820310949467340530264333242998889452373999140583 :=
  MO239499.link c13_21
    955308845722844406948489725355635777956120304608566179924026632533381999470160598602989022411679394970346999668551811711904795916744916356860028808158230577066476802
    14206805133331165983707126617660106736776099004447578499638305951223438685701844856280009879676182281845604428106670719349153415143130082771500194600689866444232949824
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c13_23 : Nat.Prime 3362488184246812050167320562091742231110265399943397089054236566558564390148291098072505638499103901915609433124363887866261397109361812366258477593245882440756131322733126850295891124007 :=
  MO239499.link c13_22
    900986896317974659593813588762025189218243821628910807101405562780250807845038055215993164927117717681219786821288986250969930763001651737789724555122083075498731821313348825545777999044
    1239348124937989471426230181102109813084889306036222133169275168865969004354328327931272861344859831321835322025727202995576559976817253642797038326432116787531074498348467751959123765686
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c13_24 : Nat.Prime 265266692855231002637699919143417544612288837401534596355488722735805144738798684726939969821194875464433156273691178520149028389338108902152591466711241282464928688943123153279818365256104819 :=
  MO239499.link c13_23
    133042327183645408778903509234431662086740829015863974961627180229704601156853762184101002195262182185601742344677792056463336292807872632280502094407172062435858334666347608984845094376833156
    238448866280302507163552650195008861743312174883709331440463370297805241135632923342316272245075385087318385127708988297620831811676623999930375668733616243639846627599745291707025557631979229
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c13_25 : Nat.Prime 3081214820460878499454298368007455652475647033235671559212648056531763147698726719198421389297002639693932461741152686540385161336198410291475570824081648502205289487550408042546957502358473784582841 :=
  MO239499.link c13_24
    736932601918966573358041888296029868309708046481403111943077634458444815051407759001922437680198724017296721937436777609217237485751673985666520628620989436305188350362458350165784714913404366103549
    232535283123984115754602727579619881244539539255903534988771810236145384323606038853719737525270317333231112986895169927703671928018064586878002657334027398598833836539982046532831001495308734919004
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c13_26 : Nat.Prime 24649718563687027995634386944059645219805176265885372473701184452254105181589813753587371114376021112019895652094078383206861905778914126584879178338664055970772529789961967511226608529714564546234951 :=
  MO239499.link c13_25
    7555484227549735730396862150477748065291777187765169794381592044071867955328120232296269993591122594143775683896565819527002694111318174076434646885704440171588599306717769457516870898500907522883282
    10755144915619813711037358678239267636849192949974369191078213575948539280975099031771490591125082566068939001315008652388439996962803815206691837995649040718378933409461382230680093797444960837712577
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c13_27 : Nat.Prime 139534883720930232558139534883720930232558139534883720930232558139534883488372093023255813953488372093023255813953488372093023255813953488372093023255813953488372093023255813953488372093023255813953488372093 :=
  MO239499.link c13_26
    66484492266339300860633345398860719486425144622598066175801261272837529972931039462401587366740573723877359459990312021961653918625232115648380022130934340571021179958157901328607924926051645170374981356746
    80851507245761541425886194082391543109707986143286858649706635294220134313334248274730327024396600941304671678435736237529532799866686129807380520401085850091685212511731805805253677873611169874990331629802
    (by decide +kernel)

-- Case 14, k = 210, c = 10, j = 18. Read the certificate from the terminal prime upwards.
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c14_0 : Nat.Prime 17164388390713 :=
  terminalPrime _ [(1577767, 3, [(2, 1), (3, 1), (439, 1), (599, 1)]), (416530489, 13, [(2, 3), (3, 1), (11, 1), (1577767, 1)]), (17164388390713, 10, [(2, 3), (3, 1), (17, 1), (101, 1), (416530489, 1)])] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c14_1 : Nat.Prime 35249947470459879752719 :=
  MO239499.link c14_0
    0
    19184416385743849599464
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c14_2 : Nat.Prime 134596707423725057891370978829 :=
  MO239499.link c14_1
    0
    101903291222905307733931698246
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c14_3 : Nat.Prime 8957965552080195768000461913465174223 :=
  MO239499.link c14_2
    0
    444120252665769708709118289969658046
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c14_4 : Nat.Prime 72869491966073465983276627651194229939872432153289 :=
  MO239499.link c14_3
    0
    59947551873959482728190598518926135354286279107596
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c14_5 : Nat.Prime 182352195243783203178392405766931971317414913108770832499693 :=
  MO239499.link c14_4
    0
    38673791536233214863730738551208076214130850703062094873048
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c14_6 : Nat.Prime 369080843173417203233066229272265434743344299610200155963920847 :=
  MO239499.link c14_5
    250324611262215749545839779655745551977363712882853828389101737
    260043889338333959383757522772129156006973856698122108979330182
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c14_7 : Nat.Prime 11441506138375933300225053107440184041654168890140881228207196509 :=
  MO239499.link c14_6
    0
    3865977370079664665344297813366893698527147007300468564115008882
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c14_8 : Nat.Prime 248612486880770654680590178971567727509594622389184519443038634932149 :=
  MO239499.link c14_7
    0
    154145488713933926844071450209403989759582774028754959588238576724972
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c14_9 : Nat.Prime 30330723399454019871032001834531262636955710147672083816779205418805153 :=
  MO239499.link c14_8
    21419745953513318386849914000991242923379006323500603421922950570074521
    24087233979551593075371749373428289164448498774063131193800788597070463
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c14_10 : Nat.Prime 407365879833387050083856610239222482223671292344901111110208794941320018641801 :=
  MO239499.link c14_9
    280191050815938182422687194577619290967772313026675586822434084421569622983403
    265579348599710218533978881354032003737058678749136232387298866214898258981829
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c14_11 : Nat.Prime 284341384123704160958531913946977292592156056655895475580167647106335249508917593 :=
  MO239499.link c14_10
    258773098512398257247371051347861658207302318936517488965614501058993723195308548
    61845190323226829305270925548473719079894242760822694707548897810941184602076920
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c14_12 : Nat.Prime 568682768247408321917063827893954585184349542039053963011610044373402733352543117 :=
  MO239499.link c14_11
    457242294133526603962839965774786934427561130534686318886157464080153177727151020
    394186328854185511355025574073355692471582325129836463590584554658387167947474573
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c14_13 : Nat.Prime 447604658055140446978467464867310802352942651514803261106051324986668087934553919990174976710501 :=
  MO239499.link c14_12
    309706725701910008128101822753222432175159118197724276924425925873228668939891920341796687522925
    284123831849933246531922387357494294349980127206867041606739106015058166663788071296012417575841
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c14_14 : Nat.Prime 5137106746863001016727690084647083303030555114793731808409897657116007323642107333151561265494390123298493 :=
  MO239499.link c14_13
    0
    525301475539818119346651453124255378692674152371009211791683060752101174028542350401595389397617537955697
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c14_15 : Nat.Prime 18144261029920119591082201378973498226303920665451460749999163868939557762274065561085275384327429219462445093 :=
  MO239499.link c14_14
    0
    12739372227271378266225918604857305728280174826945761008457217934651551620925646412853369801529910606833171336
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c14_16 : Nat.Prime 20941593541648228848488867941586658409422088598913118324786052400040416546617932278352661007424146931053733981225880557 :=
  MO239499.link c14_15
    9573072150689978447830511706433401557538742505927242382514598052436519576410111408128903064965706548842650046831366528
    15820555480808781341711478013295932251284020286996019897262637194764524732550826054759150140912083000250935611691036364
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c14_17 : Nat.Prime 61215712343578603233664113167600222742719910197153266614754895644123472678126776603802991498350727831398483933266899156432211 :=
  MO239499.link c14_16
    7238210815446170410500753380191444758278614334323755402622444536998589330033099311758541740159087442511581807970205323419403
    43064262315966901946542657832552897073140505464248776489318733997197838438318615833118205333632665958410168531862489374505127
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c14_18 : Nat.Prime 551431136790956057928846331413742806466420951055956625665712099939720499442743957045311870896799755196706416856592856995836086137 :=
  MO239499.link c14_17
    225500399819424880416741438403267224885830136774614417413049091438529099668793252191756076343164241338637587678778075307479730336
    279496456523001398285604905804393435171907489078549697561639600143016976576917057641880930448763179438608090001869632377491405455
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c14_19 : Nat.Prime 87212694301447237253852549237403321042309738356156932045412028590177748225354741781896595468179200440852397439059868732718939752140347 :=
  MO239499.link c14_18
    61307512803094704393724150056956649001557835825220922619294471813053756768039509338024880467325312381975466506837822354330373005143333
    21559238206539399400193580654217183172951268941607858719516822951038038728078072517071197845408549196828447539944730672747908027621510
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c14_20 : Nat.Prime 51804340415059658928788414247017572699131984583557217634974744982565633515759393586668375719243753084131661067304315654346151547636398419 :=
  MO239499.link c14_19
    45379488163033751107943341845835199627727853727238203714250333343437643630577426431209247401445988141991086812881693939108650378598423259
    20046639130498514168514941032871534555338205671717190872903155345392171397339981758599701065335916464677416844747170689113689009754668765
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c14_21 : Nat.Prime 3937129871544534078587919482773335525134030828350348540258080618674988258627302786471532062720009289788658288133251094517003911330039007851 :=
  MO239499.link c14_20
    144633127414899510244245258131913319358508285996600994936220148408122045994815335215509203765079819242208919843620857442008219339034666012
    1098968328733312134063088166924608046273261299969675755100092261376073381037510806737722529142822335191773187521383230501814206135779084947
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c14_22 : Nat.Prime 15748519486178136314351677931093342100536123313401394161032322474699946038975771708174159759974173275229690567051422912751500610628230339149 :=
  MO239499.link c14_21
    1326645695883210867774986031118041438183493200975229324453227405599176397392307944507717013577528333267473430638588122981736224335814057763
    8422122363030529155560751927911313932662509444129684308522654590673333077685960543860751837387111881769823879223916191238933181024669448169
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c14_23 : Nat.Prime 3401680209014477443899962433116161893715802635694701138782981654535188440079501072895069730547093656234966243123160879206738066485940999760829 :=
  MO239499.link c14_22
    951706427924289247915280971842349912386810479059734112251255053927368007084075758943131943242052073275201874695322297224096908529014963920270
    481598060807623860856335166560455572646178699455454597032270281542959116388767159607063208695164083602161525503815466652111575796375546841495
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c14_24 : Nat.Prime 13606720836057909775599849732464647574863210542778804555131926618140753534261926844522439338540930745709571576184996206620418106929712921746201 :=
  MO239499.link c14_23
    5823016670151753494166343260497994543571598885720353665454342523885994689918250598827243442173836471940913452424177099218286316375766225807430
    5488310548784918104596396366175892077994029216060552526963742027212404443186362405669799868885050949716632898133468686011023216933890118357954
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c14_25 : Nat.Prime 6032893457408011804666358974981245583152550837615095248436173096244774739106646784159601018408643350621670462548651211949793267385215705618492118769 :=
  MO239499.link c14_24
    2570043270664715954359877239894893563073564189955258315489936254538069131199994204916442283028894741285048902336747350800282485993427861258444829041
    4039050072862451852934483559901761215534831533255516568337094375855830837331560360157365683485189644466207644844358698404294282842082732337352093776
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c14_26 : Nat.Prime 220834584770630687568250409933211405413667703682136346757979327965480340788040448579194529716597545226220387404080041553824835995298148174759582895328388015572029 :=
  MO239499.link c14_25
    22343499526316400329803788254774972573491632672788064258859301458700414672944306674389046615398600409251987054824359053532313067603138895403139805481535300346126
    113256703355664092964387708109660595612241577838976970372842820304612182491634960838783162903366855803929141221315490085634434399176113475500083584687551659183062
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c14_27 : Nat.Prime 488376644158156259959978867242546946991388708770293629401200097572713250992487531297543791571562581907024352297610618152093705836431085867495315637941114972324420867415936757 :=
  MO239499.link c14_26
    386044540758850610317756189822888349942058521710182442924507742381789894850236252744834972928457011105210339041080897430772597025852216167738538261180688221342820979864621147
    267912955450895573854996911459088092165451994114701417685146235734971771204420591369638960208799909775075973804606668456477831501334812462422514328931353516196198292430701667
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c14_28 : Nat.Prime 3418636509107093819719852070697828628939720961392055405808400683008992756947412719082806844136340755874882917152128866110557365519341568840318835505655054584667790820980014107 :=
  MO239499.link c14_27
    0
    2364652415961249283110778077485470191899033489370412647399699323500665537627613887054128074610721797854566589648795903746043342830048012878830880417663821026119093614077419169
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c14_29 : Nat.Prime 11092046481991712679774277071248902208542497716355357912688632304878683737321950254907131602561975301688466912698342223286290550261708176739945061498509585464104329479496604586059089 :=
  MO239499.link c14_28
    6891069362830734477220519144601378711774633528822673658040600926548273601536494896462804478304809220195952176799779045355159338812104211586874458102463419288828949653491064034019685
    9603375982823121606444176991403802007628523353648127562188800634335743413372550803021475596821996214355765103929129377625441146060448509967017671718005140139855328011333675063998043
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c14_30 : Nat.Prime 4957744343480249185039649319671710130599865886500786842195812667965933205221310704217335423987148097170094817513251486203204274505217355988495164589862923627639201866260878400572612281802031 :=
  MO239499.link c14_29
    2499156625121382133391026900944595755534761756563943601439367843565777671469538066295646992700963547279319629580296534219290681204830666241647239166181854234559343240901875175357251393691785
    2561470256912058371323563075764313433638234581846028779509861707386858122025555727077273357881935158735015176746651230749364177083934745251183499909696154243785391810439138417893090893590865
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c14_31 : Nat.Prime 50304326081495221642369844850391412930807506170077115525796410544873320124758753028194669290808604816571756605589055640498591683399011920344649540417202273099678672482177754897309112231876940145727577 :=
  MO239499.link c14_30
    12102782076670505166940857175704092511865767357223336688586495476570073897614173504911471139962499693692251895807809859345748638125865227618720950335109385882939213475200931895976518453028780917545540
    25062125887417588496816482265324837042383478134442830371859573863755565511011796201091193686536334060964842899706864921242863792573477180247307609863383852348865112823663825590546835352410816020354173
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c14_32 : Nat.Prime 11497556769186547858580051739005461339465363610232825524576027594136246047714860592124173613107214716872717743111705911530759251793260173167261052608001876652337788529278228636076816899128223992499796304609 :=
  MO239499.link c14_31
    11357891476072996238683411314129134430238018097143211245862671367337273310684334164214139622419008158937413309525611205672763447498828830935060418408597133554475503927283127890715372726751581860656352079669
    2101279471613051084220089733183482454818981758105546597757077819706973102463157221112781276152328772968560118655237284090804809715962457894489414522712459252884213608134954889819828025451795610025692197007
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c14_33 : Nat.Prime 140845070422535211267605633802816901408450704225352112676056338028169014084507042253521126760563380281690140845070422535211267605633802816901408450704225352112676056338028169014084507042253521112676056338028169 :=
  MO239499.link c14_32
    1957464861236208969624557396437060356906735719020159464505403700451353232750492646639546159311842044006474733333081150160619057250906397197747883097606740919045235380634159452673202610837487184053616792431606
    75464199474575158914647592357583770073565482428099978551163693106000343475281411650964701843335757945185557856646590871991891590292123585621280643738951475674595106616893287473425991800107554131699670606690523
    (by decide +kernel)

-- Case 15, k = 212, c = 7, j = 79. Read the certificate from the terminal prime upwards.
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c15_0 : Nat.Prime 7077835042418017 :=
  terminalPrime _ [(2179301, 2, [(2, 2), (5, 2), (19, 1), (31, 1), (37, 1)]), (2279548847, 5, [(2, 1), (523, 1), (2179301, 1)]), (7077835042418017, 7, [(2, 5), (3, 2), (10781, 1), (2279548847, 1)])] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c15_1 : Nat.Prime 28044537610528850601050209 :=
  MO239499.link c15_0
    0
    1757109247283772502333624
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c15_2 : Nat.Prime 61979289789361186355725435819491868853269 :=
  MO239499.link c15_1
    0
    29584306802532680263193472433850487060180
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c15_3 : Nat.Prime 2293233722206363895159655654319684444618351 :=
  MO239499.link c15_2
    0
    662241152724940022167274484677555447573368
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c15_4 : Nat.Prime 72750120538794972045284107003536285943161346856579737 :=
  MO239499.link c15_3
    0
    53317055749200068617633175404103758605310609880048958
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c15_5 : Nat.Prime 65271710782452031265702986282062085565079767039840851897086589411 :=
  MO239499.link c15_4
    0
    1330854903096481103629922397402561326249574022636284964886873335
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c15_6 : Nat.Prime 3905635617612499652732581666390579140030476362622842015518899209199394691 :=
  MO239499.link c15_5
    0
    392960888079475828929011463294407258484441702859702391016503056168693738
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c15_7 : Nat.Prime 2093420691040299813864663773185350419057888880226167915824961669215139421037201 :=
  MO239499.link c15_6
    424089140224163085463811489846272881938309578386490094935811253641620243175617
    1678403902682437143181435681141648979501635976771048171470916755615630172143290
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c15_8 : Nat.Prime 3387992046379621218758571850523171118203285350102038671492594104306263096683683751651 :=
  MO239499.link c15_7
    3268451890072010078077811174439220268759449282904015976572748255931776677498007587536
    570777769354315679217457422221836759608388743256868006250097235989314481320755302937
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c15_9 : Nat.Prime 562192500761885714460003938799554709075497590515453070780653283017175481716694089238777501819021 :=
  MO239499.link c15_8
    327595604941205022827144523775406575737300903277193267423269037193543819074449240347083006635779
    336162774693462260384108273101908646874843958337961533690858263417783565871208635024262058828246
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c15_10 : Nat.Prime 17913356022566966557951183158048850044916316381887504961316710406970704993880682750323173524967760543255330677777829 :=
  MO239499.link c15_9
    7014558189032859373926293381309648339163065575357827651389178576032083050513438296082623706909227376814275803371213
    15922011275910545824755835204035922890114487385372715082169432603094679964520501110900794884027076176072920155176675
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c15_11 : Nat.Prime 715180789639390593523666604433292412444650033811999592949351512428173854421365416227292292759047233585077721647060589567168759 :=
  MO239499.link c15_10
    0
    169535935134857664529914868941814756933703666807529056189155972403684360698917472485833415945731626285862508870400828769613855
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c15_12 : Nat.Prime 37925322093787243783966516366493063339527346643016526414511161352533250074032039625330659108167292812023536283754282418825044600043 :=
  MO239499.link c15_11
    0
    10985947663157001724140062078654225224469441622405555379112819197246433085814900792809979805697445525700361224339228757945055400927
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c15_13 : Nat.Prime 13572865972212953954381072743306003480203404925989326539330912469489849368629763342128836239322396778082456349654164457549397452757635639 :=
  MO239499.link c15_12
    3195379576504694767320688557831578093646840423306881892145811139777003831841098478915012550697554695264131817669924895601589034041792304
    2839451614640071326340736564426274376279627162693995596204773548523078777573926694127133900538772774751472728403044342623760010917984056
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c15_14 : Nat.Prime 6148508285412468141334625952717619576532142431473164922316903348678899360779270247931927611115524747487270844743812799496579449979409639723 :=
  MO239499.link c15_13
    0
    889606793847429658780108127664076771285478975933744748910738091902030232511058126196693847847436720108851146350312655653588712160840491759
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c15_15 : Nat.Prime 385270669316871858559393817944582514595470025627181225598252220759419329474857705080268673872041322812846290122061963642990790469722070794799755587 :=
  MO239499.link c15_14
    0
    174841515360273931512770556320838736944591483054022430303056492311718032818384522076575033921018146190669262538112279721137765974473507913093486946
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c15_16 : Nat.Prime 2696894685218103009915756725612077602168290179390268579187765545315935306247200316656786396881936992022850070709404942900662038791723241459258369697 :=
  MO239499.link c15_15
    0
    831286402307649090655064610043707559356088168215457929280545807484646269265191011757272066331417823440226588109147955079233628534746767919438859346
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c15_17 : Nat.Prime 633683950396327228033885526303618650026278806870972627514590894651794687038245320739599477309262608996274387791519347600716177572065739004906006192007813 :=
  MO239499.link c15_16
    558526927852212122271344002056715385507949854466516960781809501328808763886685346024121078498168060142455321958691155921225057878104221225083719962231399
    244130499110108433011129762875938798605601600480050331162226859213964064651145951104373342237002781320626026542034283540685263481472739294217930056824484
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c15_18 : Nat.Prime 306703031991822378368400594730951426612718942525550751717061993011468628526511312497546953328522060009297366187981975121745968376222176637009712304626242577 :=
  MO239499.link c15_17
    3777707264411264694788147124405069385076015496220935711640488139915932851907633588793428053607312349306652772878813236295579780525606894717299215064550269
    104873538511904236916974290271468404403469778095048896763123358130091377826826651198172713395622481356267322877872586685703705834477024769440749881031463496
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c15_19 : Nat.Prime 163821128066925647658282592693281573171495616160600800990123580980518403272327562682262779641466914669876850800867383490575611425328274495703681000650592594237013566789 :=
  MO239499.link c15_18
    158957624024602240347677284160274628214427170266684892143562563560510414183586795738648918670507649845547103025860835691395119683706886447199129174800244960184157464624
    36920423955663073459393579409632233880022760079793260057780112283279520157936342772097063102477219005698109274018690269934449136559717674401173822391395666514090759079
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c15_20 : Nat.Prime 4467074520128928560346049737560401937240342461467262641398689806176775820429827979220045043751014511618701276399585079049413277513206516693313330629437964579288988233681901 :=
  MO239499.link c15_19
    4334309510207502421363717117817243410820385063849520846416541425508354548399195346428929298717412406161823774523812881539237284435372411374696123489356080956771774646780290
    2061197667996510952687300791864644266008317135136992096264297254480190478735695419874109101812069440215036357623243394136197318047063434257960182690067744082141667568754066
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c15_21 : Nat.Prime 8934149040257857120692099475120803874480684922934525282797379612353551640859655958440065441019871874644572530534523907946824584849194891219082568882005321710487262738266567 :=
  MO239499.link c15_20
    3310040492856048551659069825750783327293557226773764749029702272786966600895588465360034815497926200929377941883656177272477449559548515910909532161703843120779882502980768
    187831601983906731492062468860811273262609555511391884486415448275133028409012525179703230175259370348349707369526039377383667367709665981789753104563964328181155219055403
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c15_22 : Nat.Prime 44670745201289285603460497375604019372403424614672626413986898061767758204298279792200600526005173565931838211600340276937250667389929075361426685674486845431659359702115741 :=
  MO239499.link c15_21
    30737827658949473968272707305847505249514074150155754063942865515688835265127641382546733170321211953626934014605832044883018433469269678130382388536397427886624360686923877
    2113505448034830928249811278430059548300265341663157992263167233569783786038181485638955889303721589642214682105219802977389815156965953649648915952842540187144446075180352
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c15_23 : Nat.Prime 9377056542899241287510824733555267217608287607401518149719016020933116955707597666871051437431486620503006773215272052959773065288878630435984394910814494380630872873396203280220545529 :=
  MO239499.link c15_22
    6024930499164476183030240529518714132026503099634947391528886618832683952628344621839562970290448175167219922923530901434237827830302271215123293701810474998831416041071165527101684689
    8613948527154944997728029755040830569992588430086278247425038587937704852004303625475085260782659491079879867854789871409926758270094145998323165720679793567916535184499271466675933240
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c15_24 : Nat.Prime 32826730692554518937253519685993601712042212841610864662628845335281609182693372532298833319588614968529151613955498016467155455261210845768776558252116130223602604166443063450260991474738007 :=
  MO239499.link c15_23
    14550723170579542626866884915358451645994693450462899995222406709366238574831175860876526139909008281754436051405757665022687411999704999923727199910788392632843852700805455503908887339591180
    14142171757247836225847156909180461209142041209748421848874758544023863476945420766527603247709262553039528680147005971462067338343978870811525658005783255342006110618589622088380065659205809
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c15_25 : Nat.Prime 2330697879171370844544999897705545721554997111754371391046648018804994251971229449793217165690789432067135697668649197649634883416585277508923543771741312090418525066286473605151965839016725499 :=
  MO239499.link c15_24
    1578294118100806942434991784043821811772466651118421538344031022993379342462181197257898576386410854096107484247954742787513742263194889037921720755672966033960442936931845612314544527258300769
    679180773012141830747548518195836672385384530958527078038988782896828374937352436209544913639462553235302872593196007643006042883362962372262760956691928454472866097756496333322154298040384460
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c15_26 : Nat.Prime 336886063549067455983067920214052695230723947524312103976055644582130284162677418361460988780443777996216222811628428605992415644784879683721250599319474936645393125727220093253245237757975982143893 :=
  MO239499.link c15_25
    0
    194319513035634167657717676326625925968096930213450265910117183291480091811110490142698465624288341468673990238099937242971111241017431610378043608234515229831317303825059684864323923576782124868356
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c15_27 : Nat.Prime 342969132778049975502204801567858892699657030867221950024497795198432141107300342969132778049975502204801507849407780953181720882549106418499230121655156492089499246705526471979097589872263362634299290015806981 :=
  MO239499.link c15_26
    218681809271689536040747200107942917240874541844097126779451207589578967736586096524149640507745400449165735059198687917909577692716055837411768234107004091657922926810001839446945338966493110336225018406854074
    166003327238617223568455894421899882633536247917168862277631617567985123176960704469077485716412171814302336396982691937838346624819417433371682392697013175415673710932893293397925340839637552243717264172563729
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c15_28 : Nat.Prime 53846153846153846153846153846153846153846153846153846153846153846153846153846153846153846153846153846153846153846153846153846153846153076923076923076923076923076923076923076923076923076923076923076923076923076923 :=
  MO239499.link c15_27
    32499862129893732022816382108388760931637833039063619122579861076905328074956184891303212166871743716733831489354715963674096386347154296171763598854979259608489690937162651585424007878082397964843654837894862538
    18694691025792918906280029612326450084674537695896391646634875054194512500660122903077257849560522749168959408882273553645283873209032518780789299684966359434418049498205844821751239023367741198838847760163240445
    (by decide +kernel)

-- Case 16, k = 236, c = 4, j = 71. Read the certificate from the terminal prime upwards.
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c16_0 : Nat.Prime 8137730828047 :=
  terminalPrime _ [(8137730828047, 3, [(2, 1), (3, 1), (31, 1), (84067, 1), (520433, 1)])] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c16_1 : Nat.Prime 2361632936798985473760391 :=
  MO239499.link c16_0
    0
    777787872869202802098791
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c16_2 : Nat.Prime 186856012431660602354532785859517723 :=
  MO239499.link c16_1
    0
    101780946284946163409159113380722696
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c16_3 : Nat.Prime 4090419562130461352615439687057908594825251 :=
  MO239499.link c16_2
    0
    1104422504514523599375875278192003029704652
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c16_4 : Nat.Prime 2420956556946252521731701735243097119828290228041207777 :=
  MO239499.link c16_3
    0
    540975085459304137904148627632155044276525590293699447
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c16_5 : Nat.Prime 1273533493977154491926134626666159981151944339873582316200117533227 :=
  MO239499.link c16_4
    0
    681466182032649011742621093376776434119906780147816909541978050658
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c16_6 : Nat.Prime 1008638527229906357605498624319598768301701072115212736155461448712927 :=
  MO239499.link c16_5
    917430921508292340640029346156038085694190296148326201127353040583504
    307851972465213994953719453399640307087684762548234921584958116739660
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c16_7 : Nat.Prime 1345005761783571679204341291576774337699052094291853696197502789235575618315684321 :=
  MO239499.link c16_6
    0
    358192008462716301270716542059657793869611927594954207832412647231016218428458767
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c16_8 : Nat.Prime 17129720497509596286492677601436140901112270813664388265964802192146215944474208783488690651399 :=
  MO239499.link c16_7
    5145807310245565849770950062906618397931239311302702470949307392555710036680107002922493455766
    1391849815340960211399825610094493092985974703313263421976552561226698317241001214849486305188
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c16_9 : Nat.Prime 19373713882683353400023218367224275359157978290262981292817217115013318390070884056279765083539363 :=
  MO239499.link c16_8
    1092227390620647292884447697235701919391350403234049285543313274058002235802607685394004798476097
    6629189779139129788351759579830166490269833395752671861469973104118554565497672114743898201513441
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c16_10 : Nat.Prime 533203353479211252275439015902746506434745878504617915267196237823076020766665803983622278556141695403 :=
  MO239499.link c16_9
    490429847091125811269555308981218702267542375164985970778686945513115667565698284771086656520646293438
    369340816871733662400297692323073026483598264965476909891190432715235467470001851223901254978728231897
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c16_11 : Nat.Prime 2132813413916845009101756063610986025738983514018469221901404839651830312956933805888712742208021696207 :=
  MO239499.link c16_10
    425416207508375840756510697299927960441347735113055323615179413250561180491109821380973743645039221315
    860883413429646759850895129167857396397237963786723851418267192429558261064447026897516954149341702555
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c16_12 : Nat.Prime 23128228660514267278699442753797532463113537226016280546291710668148622272508603456457919227869746379923031 :=
  MO239499.link c16_11
    16226559976011501710915239938867871888606002391419154122854537421051778825589499756960022195761681295066997
    16473981020012680023084258856719621069801207103779218446275126531014354037679115594578305507826421408864874
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c16_13 : Nat.Prime 92512914642057069114797771015190129852454148904065121734802615599543374333801943656589797138700584469588861 :=
  MO239499.link c16_12
    69266913746493648173839265443345863378674150901218361509208480649527843386027752878932061544689547440211371
    33640802761076020115855163657176897774021531722685935022229214084686239418922558730063359102130340989973000
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c16_14 : Nat.Prime 185025829284114138229595542030380259704908297808130242659566030475666981512693316405798662925532018615987821 :=
  MO239499.link c16_13
    80886340859988698659842701282067410835901019524071166873933206053754218460707659319843752193242750529431336
    74545817693321173972800056746293953612190467480760598246705144668227180583322719568607217689958291590148825
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c16_15 : Nat.Prime 71732293703499642021955436498674062124476488160638397516411349650298728763344421848135817516962559726474645937593 :=
  MO239499.link c16_14
    30897898449847711467819071857295278242682204714926483220296548726897953467042080456219571958013752879866484338547
    7136452401183138812449877570811197013164421505478209281085225403153942312360334606677235641422235186139918632512
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c16_16 : Nat.Prime 11585707708525281357843403401149707615583019961091579344890211050282720575602182710577911054798669787850916957642691968569 :=
  MO239499.link c16_15
    2905286860765957205031825623203128787484619150452482757098343975711795350354728699281520398632934222610834919211350175114
    5430883098756609828912918674012591655381574868190753961767493141319566438730079328970496824177892568246594335500066408424
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c16_17 : Nat.Prime 57928538542626406789217017005748538077915099805457896724451045233767161345009719594774201832040539649535319014531083892353 :=
  MO239499.link c16_16
    352328268767995489463187853446304977144291513051981092072202175654634757994043423072424698230343007825196863651887405796
    45686113206143984093103713113114810065314329754488143740768717944268619234055277753387096028488121355517465786888284063429
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c16_18 : Nat.Prime 32324124506785534988383095489207684247476625691445506372243683037839050905432510779111306236345027325602588415407174821249197 :=
  MO239499.link c16_17
    15171229942863659199884950142185844089200363915358836963484362548014452773719448472446378710797263638346656893254364358685128
    506460841489878871015030763512257841066710091770233697296276044998477888587946081347871902522563866903405274326543796582229
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c16_19 : Nat.Prime 48508603023337766142520527096403764072917615617459265953906573595035524672868696767869603895040373560154869598561697162814550616697627 :=
  MO239499.link c16_18
    0
    38643772803701769936097972282238747579951821164376924369600892867535641248927108231164716014526850973283873862283631016241871714069906
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c16_20 : Nat.Prime 1509294835167430419860304854126680801023236339504396233686861956560384313104062813447221229060862621470091797168014173381761618349161416432108143 :=
  MO239499.link c16_19
    0
    1244564397851743783811881686430420956394148533988036941337574166595421022150979798026871801619626789693114632578394456217037334981064886284165003
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c16_21 : Nat.Prime 224638915381814841400748193573652790381895427062815822233251473028577920009144728314524022031096096739789844348438834346976084668216363523441898260991 :=
  MO239499.link c16_20
    113009252035787185810388248253469837132535439834743317921194301609022382967689089608070960038618599922498483004606357048875632852610914144644312172972
    78440555311875504269172063621261616918471116375293144270093972439151753333455640409191770920192647034773722297332055164957740335809569412691394905204
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c16_22 : Nat.Prime 2222039193946421212459006434545918235952718333916257238465719203615373467874134403176296684904928788864610951441638380529546685936662983673336985935620301669 :=
  MO239499.link c16_21
    1189843849847851698871367199675173832613678073278343519005817109141744062298939008375025222572112543496340877248259892440201927622679176613597735972255846203
    318023193427239409310372367652225595152563828426890120236662448594290890995806424121358435148878205237177287799017623465543551885300117480889435286582271767
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c16_23 : Nat.Prime 195539449067285066696392566240040804763839213384630636984983289918152865172923804504281130992843177259128115958020151860975225038891717142427954348388618975707 :=
  MO239499.link c16_22
    31867734790557100598309851825099308172566955358859432371963385076756971069181177786703284653032603947525594830210645440387759509046860996330868089479805390104
    26068632629201371471057154508790198208774319364813896009786345432877008461847378180319500218642887341814568153601289435482604631322930931811305742875099016105
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c16_24 : Nat.Prime 548097075735600041949988363170834375753041315117119675468908161640582481079705425485019026336780547307442553695086921844244880331619726149269944878527777880431969 :=
  MO239499.link c16_23
    184083847158291347932714220565527297836398386368351543225848050485620457385015115459978834781724587691723787252985676614530906046409547765892670321990703165855980
    545043401515525086466328379978375510194741476541395564577089558623022430716897820294199895556248634015807701392103875922353721529116669144123741215690954419209717
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c16_25 : Nat.Prime 1148811470741817687927175609206068851578374596485482839782831506798660880343062571813656580729181790624498027568718056765587522486876462237166199272632622492841352797 :=
  MO239499.link c16_24
    1013926784326240595632963600283298539231663175027001598898740583426337461254494548887138093117020180952770568600252524132967733763317553525887653173004083204527105804
    44736424882195752687706279221039028160717764398381307701593051697530364126236003055294043845904766711565279340886112187314588840053647726283999803319984698344516688
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c16_26 : Nat.Prime 140289284630544855792274853134579836394952168562573056731791579868896668954089801794990704094031672307871637901975371144005327076193564295464535894212655487790488748660352662922841 :=
  MO239499.link c16_25
    131319767645509698739101067135551738329729995857061429481531419074530700000847421555833950867319239570702333853378885279523509677791604162467714603652942965856242016607395450903926
    122959859727429056154892694135303380944632667739685305688297653064300740041727595797002634179008415353639380336926062110828337634623420713513116441081698821779868908153158353416273
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c16_27 : Nat.Prime 192704706005351290736175681890432444789985790792201051031034456750972118840822286200563825516911757856662762201896970462266051753059274441692105608449411310815345295768877337905049028045083 :=
  MO239499.link c16_26
    74688817180495324854242698491755665046789028498625065570146142600758519698376057513516620197128856614202208958971060580438706869549657013799197321960767191925474599766033086523131363356633
    73484557671789249782917492673268113923587462112263035536265741643374777188445867237794449869345242213344785860676694209114207538800984314201419926090068738704219169972041920067021398875494
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c16_28 : Nat.Prime 578114118016053872208527045671297334369957372376603153093103370252916356522466858601691476550773214536766232114845206761092954475455106415272570331937803918416499465470371726699897360892361 :=
  MO239499.link c16_27
    542230429262324346649963346370424704929588323702059005951641661422629967647455862149672211465263384895705356476333902283877336330758928779961125467960122222179870336746200832204917135592896
    51868802269369766278911066359940380891774547394522610514302664021598540076289254108724755083418843431002054767864744091502834367220472384333322908351053809890620177867160093790980846777947
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c16_29 : Nat.Prime 99828718727648635898436456445748477148029523673995330775768894599415194557230820587397729891288120188095005336446606879022927171892389733959525520870496008839396088793795605872362192373169531106591 :=
  MO239499.link c16_28
    0
    8612988280750042327818566916562283911589136350611026150427912288049653583224862641281863980733844845992537136480000320583309885782697884187744025010333697158438202892008144043556189180108064893294
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c16_30 : Nat.Prime 94844071144139684210755727302499364187074113497905395919473202154277195062599171253827786442356321770252098122625629132542073662923442024044929422835523027054018996739672812397165587187998891219004947147 :=
  MO239499.link c16_29
    0
    33598431068555649485723512638772864673088658650911063303689814342859138781306302378899695165599269864110999205803328193454576362156113340117358572673096909989595098617054031118423093544129711394509142237
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c16_31 : Nat.Prime 645793280420447109791035747202718170749787638807237840815693033468473421181237757067313397886004194933692378882399305212566112568828498682841844460675977057883655294383386640597677495560362212963754424618587 :=
  MO239499.link c16_30
    20140437480342139105945111599795564643986921408308657804931112175576127739162633748785961898619391527882499170400625249804867278846738981663696585834642016336318729336222826112597744336884352707747305609903
    555253801021653307224335616060711026748876724018479909656912859833095320580595633441325224258331927685338746990229787155788981760546161557942261117343067044991163616936231966322728453370202285209367187031248
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c16_32 : Nat.Prime 3253985725372284510882703042931718561120126466738859212507346746845002703189592298520868845090920549188583099627274117971300990906447112991604582549543228254939340276934351100166496299066253561601020266813522767027 :=
  MO239499.link c16_31
    323596424360271456282518136397709050983556979978858107325711650835257305131009616036810838118082096140226073350685006131799784997880439917296196686530098006051771157442320173321277055013497086930666261103054184158
    627715160567030687682642727876746285760994491160368887798467343047796755485883015915828585695175321245324579356792244069474391209027847785056439758612759492203248501111980001498839910755962672796661076730357419344
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c16_33 : Nat.Prime 284305828215991972373159079998577553119706558916047384042496876826059996792647582078831826435951305494367115423210892770318886470503434286145732519571220816976271652994295610830849530473613960309037871036313541042827963937679 :=
  MO239499.link c16_32
    174193303642662692131090637478826028781641097183180903023892379640504230722460778192221977774651244393749527331274767857025304256872483781488577529622378061509440231929639596473661254566843414240802968073076783954366188356524
    158053714943269789619845449145305185593155904189492218542505700681370657370686882171715855888877948898737156786244152917731072852350572218746754573772202434499860686446544014567790668951683376082257541734750767755287095552254
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c16_34 : Nat.Prime 202053877666479766829825172882349078381750493769163547459930190385266231240560295402769148393419105204402753994352593569735914208649736138373859143167020931073569322433518499156443182822045843478624910052948728866308110045355740527 :=
  MO239499.link c16_33
    0
    178376828549893384028332340069192464527999300351292630544244052135582089780302904243458572756087602049863428126141660817516412697010116656669941577773896537827627660392338244457297557413450597890298065826063900674390791755354451084
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c16_35 : Nat.Prime 466744457409568261376896149358226371061843640606767794632438739789964994165694282380396732788798133022170361726954492415402567094515752625437572928821470245040840139906651108518086347724620770128354725787631271878646441073512252042007 :=
  MO239499.link c16_34
    241101971781625914101777147625309664728748433784967117198429999464861702555541480984587904140025412707225819767983901306641697858267067830533814334068246151502363175524732016108005121184403653410659299154034764713234478085043536164691
    264042821716223789158890463856032418635425647128563879593746462100522780563949749827143280200892540841154673041329665521305933264267230396421903703184426753872514289738145935051143180196671399565800101062792584122627930932104771988069
    (by decide +kernel)

-- Case 17, k = 248, c = 4, j = 4. Read the certificate from the terminal prime upwards.
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c17_0 : Nat.Prime 118944642799 :=
  terminalPrime _ [(2014031, 13, [(2, 1), (5, 1), (201403, 1)]), (118944642799, 3, [(2, 1), (3, 2), (17, 1), (193, 1), (2014031, 1)])] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c17_1 : Nat.Prime 23564930590830522259 :=
  MO239499.link c17_0
    0
    10529232936659994742
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c17_2 : Nat.Prime 37525588880486927005786019221 :=
  MO239499.link c17_1
    0
    22443916939955652238440101128
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c17_3 : Nat.Prime 1024348495691748849823131820704093919 :=
  MO239499.link c17_2
    0
    60027566890766410902808370445732247
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c17_4 : Nat.Prime 94536855312434125803720590966984586535928323 :=
  MO239499.link c17_3
    0
    47898447243791050719344783074279276338329835
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c17_5 : Nat.Prime 693123742039421886905566097945688840572800829581459039147 :=
  MO239499.link c17_4
    0
    97652494800742712091306917355521485967222820705725787164
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c17_6 : Nat.Prime 110415359269321370367431575674401444148532078961617519258986939524659 :=
  MO239499.link c17_5
    0
    75701098991424292551489118546769477535482915963021377249498772135924
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c17_7 : Nat.Prime 421459790387659431350328726714787267356365498970345989860701716006195494246549 :=
  MO239499.link c17_6
    47697130874828846609949248954417172209948139190190388369982230986204677707658
    229170541345546689515072290014918345016185471530559936940078962721486183671411
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c17_8 : Nat.Prime 92260622295794035171395433602460132988319920146112202958802302527247254335074709527422742056621001 :=
  MO239499.link c17_7
    0
    48749891355544142468273054456731644411946023759004400435223708627687472380641167364482203712902765
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c17_9 : Nat.Prime 16514651390947132295679782614840363804909265706153858043863032529615941842699800422613822285746520391 :=
  MO239499.link c17_8
    8534012140323209816734392152916899968333019974105457746675515145790700710628262375848606183200091896
    4374002486938371675317934514672264371763444749557591748158543313265080681906747129532435296160093738
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c17_10 : Nat.Prime 51417310502826403434803292695534355873960180000030386833497584188736180070797480130210301235901322291817880389349251 :=
  MO239499.link c17_9
    24891190509991859981957745631489068856193799093954400816678647993533389301563783316483455375615230827848738643899314
    6239612535703798796226231783166379817413007096721407354147206080248382358221790508744959979562667106628188913567471
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c17_11 : Nat.Prime 40102519988195430747747349711540456589048250709583699967691764175784194757712414295309902508377752969501921348761257285403 :=
  MO239499.link c17_10
    2151186810687542609892611563169567900528997768206460752455552308514520376418173246499712167426444023237342546429793443780
    32483795435710803490800153653764627915192481779425757282691799714918156652676600028649871420590810062608956821489460926518
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c17_12 : Nat.Prime 280264243343977580033118363357775387261940299648423477758962726416414633649683151901832704195420641068828710886163409133512370924119883 :=
  MO239499.link c17_11
    164819960812502777577090682930186175257034974399736561977687657153812909222705676930566697815129995488073167348342935886073183701524885
    108640628097219339921700483744529558468545338043583126361319958557663192146295176628542817936794281578464046837203239853043053121930090
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c17_13 : Nat.Prime 327559394936760484618867153411126699413167249094694236477743204424637438811958165947650957287129756747077475707968595828770766959195836997513 :=
  MO239499.link c17_12
    0
    270944404381363118679716446913994651088532843125714781851532434851910027666749874184963236857571005959729423583993709252021166220120605709986
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c17_14 : Nat.Prime 1448099770315326865766606733536817910275955433275293640880253972038694350310244624360279420851099579339103236357328289422575662711698720204204560676823 :=
  MO239499.link c17_13
    417098771665085435586753085831837164309345113936468192977222144338595540819047358628302710243961607455154887480492932571241729348313406605699504384714
    1119958820215504178537109676768687171246615061870229946178890917288625275613377170716106841560978224710871148631237428804037939832725045406198145269286
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c17_15 : Nat.Prime 1088010756116935451928626782529510466150766742876330138846342268557889992242254450587550995029375781722773546598906484184829485977405507261960211594533832591499 :=
  MO239499.link c17_14
    595125728046722240794136034298659053128828295803691785105065119825481217723365961370335638099014075977522543040615727773243701223852599519895575531320590495428
    268511097788826985323768141956564824718821027196151916048580465481032126329146163580047462913282641077339496537531917667970470968953649819502772596941077232886
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c17_16 : Nat.Prime 12747724648569006101556677194950521113767464501717754551168609171863752605366211827645304424749606742420919141843224208435799614898970268539317605249214202872595594787197 :=
  MO239499.link c17_15
    0
    1918322259169423934304027446957310106377837220042650952412638541652268151642841567091314432951265582909916103390137940066441701052262463136456287056139846455752669654003
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c17_17 : Nat.Prime 30171212716435935089115531131591333767895924842949567729669454839093754756359907223976277413486630436238433843246193130266532129669670254461557159447957798756682602780625968693 :=
  MO239499.link c17_16
    6425653702167116506517147409716315336926104220418909945376018596962523326611545968881122684713986802298085481805206574801986303738779595844726784825392634159010363133370907790
    19911881980281268575409691633950769016479380383828924907175896932053147728455104994788875629518800698172839572595290608848811945980235575948126434635341296815004328564145119532
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c17_18 : Nat.Prime 1078181738800109592267049818751050892560565298483020679057602460935505523272766993327906413227822942193652223478226638273450848915211534361254022002973968697847826699853237489654152090239 :=
  MO239499.link c17_17
    555126046411670819789921959741758860484196899048062166298644771281876955144024150637002684115002606039433385302563579924463829677765285513879079134990715130562363031930515875926299365139
    869870015281127897117846825571013549674142078623907067187588557575206230770783238296929882396080424978904209288086712550368510462031976676959723175410631300825907137316646703145693442673
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c17_19 : Nat.Prime 19172494865716604302450958759180871306935759356432821389322805582936208564331075946290982415161222138423569843223953130269120342252830995132744997195068878243770903549729909848400594769877933881811 :=
  MO239499.link c17_18
    0
    7420857653734036970364056771116783007713596832031902526110788472277199602342403959513971045771699938777544144593621703056386976706904764658616456380337588266231612956519704291551168492903569056923
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c17_20 : Nat.Prime 1771335257647156959273662959607160740520432684995252110194098862699053320678905644460344128983473589201877764737314362804627083506567806477643336372686586657975383291075951408175978127482149951812965072130724439 :=
  MO239499.link c17_19
    686408863052301575677940790767245109069096352901292945981303543975171773155532270133632123670348424266993613042734129281789260805968763926253904510580235424070615584222342939475901407749112668668048952300091771
    333141527351128196923651186720592527986538637987283648054325962958160249074839704523561629578711929767289991173729085308966903256541611778249381209453946440148401198118940962882074745849742603271903233374742450
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c17_21 : Nat.Prime 234676954610570682656200460287242591013217864452780859139455033950857137118382238071831252876899895212824804262488400292436745757332952271994745834035611613628451154902497698867038356857806637431174839585144221763003944654673879 :=
  MO239499.link c17_20
    0
    50826769773581436599303294650147894726726033414972974703968087625647012688348668659121859549445670234560255344638619547304136526510674068961666276496980772350076594360581479491371046793379736337381123873608091078541905157956449
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c17_22 : Nat.Prime 834604182669215133515780692163708401709043960268412036320121324922692519019266117949708380406395279735309282579896698318586273443638399505698736651693002227755311832985237143176486556792391370669037526085983253422618605961536488859491 :=
  MO239499.link c17_21
    671890723467586968460809418535951693904000584840134838819427634084238247670257826403128689099445063713140121311243526104982375630159177549509117053464542303653431625919128462986481183743020944968349157205815023070421677167507909006233
    189400314832699913223917012912503902425563335176450610596516325000856908389616103406123468884593642305017285698605120789173987687722954735613799295794194761455330647991587203342289230286508190461247820258714483522549439297857506397384
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c17_23 : Nat.Prime 15022875288045872403284052458946751230762791284831416653762183848608465342346790123094750847315115035235567086438140576420764919166622731828949247355752396920042811037549429242128953483308025879162150680456247007081844115484073627914413 :=
  MO239499.link c17_22
    12827120079522887945317709598202107516072343877303922576875024541147872529490023224768454550106188184206458592492074061129536756829022627000978249309342661403647288000412184937779490971579331123014168863923187145747995242645020792842364
    13318206356362280912694506482798493935291195382384514038046848074576599385508263618861726847385321172654408118804238781331583498941804597057519069774158469641770939298051264067669968924279753983814863688462678909370613502786561685387057
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c17_24 : Nat.Prime 135205877592412851629556472130520761076865121563482749883859654637476188081121111107852757625836035317120103777943265176555952818742307742682493802838186419256413878278328712913668189614791521078092964768330581431608089845715235634072597 :=
  MO239499.link c17_23
    35513167598573205540492974241612325302489420340405436538257523317365841673991684820959250443625475411482154377852731143932455268415075503523290385271851810961977854742620967090727138187552012671800138162119003902606393717089712578170249
    42718811374980652951759256892864729710742163843963881787355754741556766374139632672429035596787972589396481140818166010812792041563843206815195508415952368587350103355494319925712777804332118132658901391442578531426423085537882734702415
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c17_25 : Nat.Prime 405617632777238554888669416391562283230595364690448249651578963912428564243363333323558272877508105951360311333829795559024029311546133800289559056212162947511612755690472998398037820582666643960030533024396261303341827074761515547960397 :=
  MO239499.link c17_24
    52824164702302247760728165841429719295029206294934141286268967975974766631186169880774848893063156343189520962700385192964486921872758145200854410297915275502781320596366774416882482973178145245498873655803431143096314956826835259079715
    353986949663037380836452470415655006384956401355395645524086474858219789104167001816687768399762206120694244464335340214425305368458152122741693330590480125183357313123137113867970644771222297411131008408762480501872069235251670562524625
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c17_26 : Nat.Prime 32855028254956322945982222727716544941678224539926308221777896076906713703712429999208220103078156582060185218040213440156313478752752076045983629223893782122091947876360826763830466734694187816560848222340350041990683204669810291413112653 :=
  MO239499.link c17_25
    8708875170935961507455007566087988692082120577185698439281672097269246814732323873405086627298016954376978724809025269663318462079158802340247525240224851279867016170146482001648660228834361567380584297431704162878137400697681402834099130
    7739286819161889608168669945965097589458934886199166344265424199409929051258831636619956502022233095740003495161017135431406368043369617707341006266527209563391972947569521192938539394226851721798480114459076711437716147783746730975852
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c17_27 : Nat.Prime 3548343051535282878166080054593386853701248250312041287952012776305925080000942439914487771132440910862500003548343051535309870342549057930597496119655817637698655214367899235589192384357667781304744221130594511475402601716286795228478640539 :=
  MO239499.link c17_26
    406859751833968603811902772327356584518360687215066719870409665916238426591271251501004182894703684177222013134878136844522244714026355754347645263616979405606335377314809720821424825842580450984218929597897100211026656645285539401753897435
    752810885884138884319168930690148045363554690661920459212591807975714445781110631208441444632528133876294448860580369563391782746920380513407485771813292896012640981257673440014719328278639578723497825894096417844474204234924739034307601244
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c17_28 : Nat.Prime 24142926122646064703042008691453404152583293095123128923225494929985514244326412361178174794785127957508450024142926122646054184903121275501015723802275318346657477662759510666028890012290897537727937462066623821330656420099561864926986717539941 :=
  MO239499.link c17_27
    0
    23397284820513042503674884434351808193399377303471893925824824434812674386234033654245021914194100249129894616943513950095063108464536979414617918889716868446100587796056126216580079153380925238721976137734620596013166394445353206843417952400940
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c17_29 : Nat.Prime 21052631578947368421052631578947368421052631578947368421052631578947368421052631578947368421052631578947368421052631578947368421052631578947368421052631578947368421052631578947368421052631578947368421052631578947368421052631578947368421052631578421 :=
  MO239499.link c17_28
    6978597436527273875794262054101323992693244983350588514353357047188701344707265431278497134366073180665451727323570214382383509868854984558025982500876925281011214429424748178704766654100216282061856593932633717810763133772539060849372842313089428
    12995613795971641929724231254711141279937803663814008728457950649122457109231257020528006048752181597152690938854504519212345658800134452323361416113654231785407909587346724654526039090954825825724398895382745853484097735283920681914253197244147841
    (by decide +kernel)

-- Case 18, k = 253, c = 7, j = 152. Read the certificate from the terminal prime upwards.
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c18_0 : Nat.Prime 238028797351 :=
  terminalPrime _ [(238028797351, 3, [(2, 1), (3, 2), (5, 2), (8317, 1), (63599, 1)])] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c18_1 : Nat.Prime 4750113467282478795373 :=
  MO239499.link c18_0
    0
    4604034744937538518968
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c18_2 : Nat.Prime 106766004370262295667903423735939 :=
  MO239499.link c18_1
    0
    72847557945101097724945312973812
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c18_3 : Nat.Prime 39793503249380986500316832124886264421327 :=
  MO239499.link c18_2
    26317468159329346279904168976967077794341
    25993555705783270510421341042112741884447
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c18_4 : Nat.Prime 50017045330306263020117848239536389075568350701671639 :=
  MO239499.link c18_3
    36844898186181127812722025359636107799264690923885468
    35294712087293150463159728711987687015588369418670947
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c18_5 : Nat.Prime 35011931731214384114082493758969630253401640762524629863 :=
  MO239499.link c18_4
    11788615739194503235867518394525390203887711144133012732
    358531337039340424733773552260804766137696711430837936
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c18_6 : Nat.Prime 97264198527885945523592564069519723907254983466891352783052282693 :=
  MO239499.link c18_5
    0
    16691005789130047172161240538196460129540513057676783134702379413
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c18_7 : Nat.Prime 680849389695201618665147948486638506024511761488028044514080427913 :=
  MO239499.link c18_6
    0
    800908388234138668327717016715612944653465075118291612447339572
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c18_8 : Nat.Prime 2574541478622310579170492548029291662634009910189599394491027351885654194808661 :=
  MO239499.link c18_7
    2344878880500541763333854721503322502730729907336132466500848549724114336227041
    2399817213126189849574159426571924775205701924916563360563197127779839057013823
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c18_9 : Nat.Prime 1673451961104501876460820156219039580712052628005932745814476846898880491584919529 :=
  MO239499.link c18_8
    1123591688486724046235405638262348057256770818196455378478886459464017722016578889
    1387780727623240176471439586324902065792544379729084768597566085109023657134502018
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c18_10 : Nat.Prime 757485975194944538051685949825396429228705506229149849578266970462631543080040804680657707 :=
  MO239499.link c18_9
    0
    745411680839146335875213625491468939744912866746263310472777414981613456057454119888185471
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c18_11 : Nat.Prime 1411875008018274676371598658277277819266402930740095952214488394264001845641952948016972016298664957 :=
  MO239499.link c18_10
    435365751861835593397490008238275338988871905254539797768968472167632396669914263273708235345702097
    542463219722647489417719953840780355646905953600669101535793770121135076927442284908109691804842725
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c18_12 : Nat.Prime 951338464090310498062767272290994949683315418208138609546526959272810450817950410672103650230099254075256417 :=
  MO239499.link c18_11
    551405256618184677193504138194995293066736878984077546019389391855919419793273420415814297985311427385822721
    203322079389949662072163583759481620217218337355424369026575933571357882155056197622847654132416635829697509
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c18_13 : Nat.Prime 3805353856361241992251069089163979798733261672832554440018791837752366542488416264465389552502113181199327927 :=
  MO239499.link c18_12
    0
    1735905297861418517923867365207017728194524017042105581511140296942445812800706771927450467307576427192254933
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c18_14 : Nat.Prime 17962350922520268796150845404475307220283835342084741402350575206482321919705952439757057247031214853733197907474859 :=
  MO239499.link c18_13
    0
    14449889866403538537080610756577125933143186200428293489522792690573214567528568191854259014787759614708045310747059
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c18_15 : Nat.Prime 4016205187960583480843572373286087713947953101462407421461940042265873097188641251002712132743131425229411797282077473928163801559407 :=
  MO239499.link c18_14
    0
    881583109309030691975932396259697202343519683315344832191543354107019947023557076467268721573596292657022211979031273242570931878508
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c18_16 : Nat.Prime 92956171953405754956072406590585211112014238638904753057051387677212818778773240910338124723814560036622554314045608789424183238702226876545649 :=
  MO239499.link c18_15
    76845150811698782660183398689664268686445093811888139430293495822832005006874699723600648800452505860773231409017804173905189104964300780543347
    11810105621614753730484473622454728440801508597502896173892726770236429208149992683042105250126678633097600655810608679048165856411624534085510
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c18_17 : Nat.Prime 6135107348924779827100778834978623933392939750167713701765391586696046036078363539918636698003114681727510430690268623250659970325599489706009579 :=
  MO239499.link c18_16
    2428089471438228671344842171617212659882937964356231587269404211643689289837611108013877689020817876743291080433223844005887521333606491203982195
    5353846800905474577740413737843063680110095406950637965831210029021075712426443175375281901683950872784634747764438662253070639887035554214765352
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c18_18 : Nat.Prime 3208661143487659849573707330693820317164507489337714266023299799842032076886708344488895839726459474622526335861662370963875902183279360142471483563 :=
  MO239499.link c18_17
    742484909372728336849070331837170510910845886222983246914510551230817367419164993534549080391425411211235623457341536837755760613864789459390914726
    795204449114738172214551493611833162017194948379020362854617783402997494220473775656377276963320789749477575312293115312418786541525666068997071928
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c18_19 : Nat.Prime 5385116018831987121329529218455877166339855443372857302346808327198245219435314097785573577142026826114006991189905272251904468059411282563029058242948320020582327 :=
  MO239499.link c18_18
    2303998400679306534513822083444649479474837361080544891049822874792175516194444906139071144417038027866458919351456269881907476748949167673095626126831769820980470
    217217912516352735023869253012482992891486122199904470473651965694500322145195874178558802105999457285244693625599078804812940488898978574120603102765937698553822
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c18_20 : Nat.Prime 4372714207291573542519577725386172259067962620018760129505608361684975118181475047464051903084278529255153549288144449957375439490392736799596259179118338323418259561 :=
  MO239499.link c18_19
    3040953386448407110086977886023318290278549141378172143560056669950582610923173072153902123280412749997853886245188012964645426098575062156941036195598624321958101312
    912695557401136228045675976066152314901381913019213017743358872805984937195237224893479684850403231929679458253603495053958029208811261968141930608522821876728636792
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c18_21 : Nat.Prime 19401967895218838384862302685616931669859970389580149568942753931849327122663991767593651910548508039709287750524679067459780548282072256044094479308511376915855060843529578056717577981 :=
  MO239499.link c18_20
    17305428256168547111592202644802265401551674620829680781892659103880848783524412502738666477232852042118180587174300760424741568415399503423428194556242520351973202247745346501925131040
    5316608848588226235571152324285014124467746642315648289846769854919630271280737873405336597139444891467988683242923362647144065625894456891030143479362134724357832272943155463438415590
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c18_22 : Nat.Prime 21638976950833475445787066561896254611051130975430474664912065668814548886864118328555808930423226255100650286242860625331258895808115892691492628278803130020109339123693345874481162751456813452829 :=
  MO239499.link c18_21
    11143875969668408890473997922365253505174043182946154750462503474295056370724020448668223346629948426738739577481980965189036733787792665752402986929043714069870347909756332225172686232204472771487
    19821748010503293370443916566203159012521209180765273800117188952028372697925580629980311662235920633831295105318737454841467022150490979756229318615014146898429414779863594221466136766961316227677
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c18_23 : Nat.Prime 12450180139454597599012600829986067156759767666892702472729141191143470032997252257399541670399377034853019989643034638501958827174773892436620725233524883607326022832495276042164930694938153439925892737 :=
  MO239499.link c18_22
    2327147587851749674197914564290138723833248330541040366856476077000780216307852580354057737029062949030050750090226294260636170504370672506124987776593224518775478819047419599596739509077228830934898847
    11402244369465117764878659188804286661451032796792680451944968497725939967677904663690556422790086416375136801440511639524705733244080596630357742753932204510694399617914142797232344241849920918113382024
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c18_24 : Nat.Prime 33283801127432203582698727542250722508128135730196608189792704165614115903943501297589381320437208190517277661484220154969165332316614992686586203519389704730637689373926390206851264130592991899343743492593637 :=
  MO239499.link c18_23
    5016727484611003429647093188168533531798740963151989328785722896018726106183175923637991167181980709672555715678028054125877434523884795423218482161950302208528533373964880629203959580052614471866539094583738
    4928190043671689429934552099053081893857573815565976701415057317340593619375630096727145159205836167398527555752866879346707600989638615537024775678681897879532858790552290369162971639596563682211274767828256
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c18_25 : Nat.Prime 13483727286313548745489510100600760917016209985088265611664476355978580489943450411745370296728860353200411086068540432813097431626827854481026256985373542192126533972883439371841511345702902997837902441719818717782491 :=
  MO239499.link c18_24
    11388315614785934043149794171485793350026501640712280030535789281974214482595796420045498054457293425335645518730682411549229409938267394067874944209565021447630576083253668304213927598330242082722744672775418641277034
    2905867272610803829811236205983787790826896920381391487922207772054122836885096626002595888364498481129515750220755317852074073758203459640900671929363119611728057841538819847496855219718140314229124316864277646743632
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c18_26 : Nat.Prime 21236870475943839274145978408446198444300530726514018338371550260666264271660934398498958217347955056290647460694308036616698875040469515821147900365787122094393157978078405264742848495422013693256333729301391449938568423 :=
  MO239499.link c18_25
    10583262373656992614782150614928541018449499704320467257160692192210019528811959168623117717138232452399368075850054342809385532002813248553550190047571336705042791699214290237276769863714306802583364682431531019474852352
    8147025898651877114116910818912355546080932836152060231486604990012689072998021702292573667730239181708433931999089904169320542829670894902754615419879103360484618877778915482863119685096430297571284126790642812021206166
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c18_27 : Nat.Prime 128758359931439887597093923689208188658451678675217612166868189483059915627302193803526439210326609631953112800233430843045003910273091022607832516340989130938574762908319742206238409145689118052802439617862488241839951100850387 :=
  MO239499.link c18_26
    39275048631678346527686469590787032309924330980300591941681143688195497770265108494214534736729071061578238587975866320745378518864183779889429687388881191315754955367920855838519382685015608489283620992409773398470973266978899
    12912608915863163701551981906623040538273246174878955812661537792914154433267558350456928355495177989911262720885724960038265504013795622058211469673837921935337184634072703683664633608740227048202067911727264558823105145744606
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c18_28 : Nat.Prime 257516719862879775194187847378416377316903357350435224333736378966119831254604387607052878420653219263906225600466290258409437934477423618634312312362920314954629513935903185247993616816034162290550100671703167739899377896467069 :=
  MO239499.link c18_27
    152301290827137846341925979178019551344494834566027559732281577430759423218879688738815465283930554160088208873480168000200264915208984399005232609695390238510656575314865861380712706379699318186224453847286644919214677521513887
    44230400316988891707538377236736879946015591675604052261162792956585428928376717499714175402664655532056445420110284857906967784433685661670491808120552702900831387239004018433388405043551174519537565857869388799113457787046651
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c18_29 : Nat.Prime 67952575995732164703037549114214258219237032163166582044897295871104938197441976213115028192062159549553287451617002735072711920825062630742785597485688385698516457072663016490986185492534816647835092856312015215518872437604888487450272724563 :=
  MO239499.link c18_28
    42236885592690081936962360049853726795937963729855613969518183082694973679321600307862376625932001471579281361770024297204899852276907599658102392374000584844577471680725135830383192774936628037902478643760090353043899882231789684529573635129
    7035592784597163135758607843951353306652941824447748892909893864173916991725100542417498555271908328966049717914187787216118564418290990256075634433449155564651861466368035663660222451951469665194880496040884049674738953579847625039641409346
    (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem c18_30 : Nat.Prime 64043915827996340347666971637694419030192131747483989021043000914913083257090576395242451967063129002653247941445562671546203110704483074107959743824336688014638609332113449222323879231473010064043915827996340347666971637694419030192131747483989021043 :=
  MO239499.link c18_29
    37397488900906501347378614237626397542777270596576533079653924953537531684825299521754588285174791132960253790900891002750751369304799297426760699891329040824379450478449326256548215168852555687319809078221790539930094534870060226065959177194816784560
    19376751284914383988688020965023269890682182989049515403025052446745346029074258795443594477185427652435101062148584108171096370148245460923599908316074216144039813445555362138248922112926192026022509172390718425360041637031419391289774696873523490209
    (by decide +kernel)

end DigitCertificates

open OnePosition

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a213653_R1_H1_R1.H1 := by
  intro k c hi lo cl cu hx hp
  have hc : c = 3 ∨ c = 4 ∨ c = 6 ∨ c = 7 ∨ c = 9 ∨ c = 10 := by omega
  rcases classify k c lo hi hc hp with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨10, by decide, by decide, twoFactors
      (SemiprimeCert.small_sound 7 (by decide +kernel))
      DigitCertificates.c1_2 (by decide +kernel)⟩
  · exact ⟨12, by decide, by decide, twoFactors
      (SemiprimeCert.small_sound 251 (by decide +kernel))
      DigitCertificates.c2_3 (by decide +kernel)⟩
  · exact ⟨42, by decide, by decide, twoFactors
      (SemiprimeCert.small_sound 854083 (by decide +kernel))
      DigitCertificates.c3_3 (by decide +kernel)⟩
  · exact ⟨9, by decide, by decide, twoFactors
      (SemiprimeCert.small_sound 599 (by decide +kernel))
      DigitCertificates.c4_5 (by decide +kernel)⟩
  · exact ⟨7, by decide, by decide, twoFactors
      (SemiprimeCert.small_sound 167 (by decide +kernel))
      DigitCertificates.c5_4 (by decide +kernel)⟩
  · exact ⟨4, by decide, by decide, twoFactors
      (SemiprimeCert.small_sound 31687 (by decide +kernel))
      DigitCertificates.c6_5 (by decide +kernel)⟩
  · exact ⟨10, by decide, by decide, twoFactors
      (SemiprimeCert.small_sound 97 (by decide +kernel))
      DigitCertificates.c7_5 (by decide +kernel)⟩
  · exact ⟨33, by decide, by decide, twoFactors
      (SemiprimeCert.small_sound 7 (by decide +kernel))
      DigitCertificates.c8_3 (by decide +kernel)⟩
  · exact ⟨26, by decide, by decide, twoFactors
      (SemiprimeCert.small_sound 6269 (by decide +kernel))
      DigitCertificates.c9_5 (by decide +kernel)⟩
  · exact ⟨3, by decide, by decide, twoFactors
      (SemiprimeCert.small_sound 7 (by decide +kernel))
      DigitCertificates.c10_6 (by decide +kernel)⟩
  · exact ⟨24, by decide, by decide, twoFactors
      (SemiprimeCert.small_sound 4943 (by decide +kernel))
      DigitCertificates.c11_14 (by decide +kernel)⟩
  · exact ⟨31, by decide, by decide, twoFactors
      (SemiprimeCert.small_sound 1567 (by decide +kernel))
      DigitCertificates.c12_18 (by decide +kernel)⟩
  · exact ⟨136, by decide, by decide, twoFactors
      (SemiprimeCert.small_sound 43 (by decide +kernel))
      DigitCertificates.c13_27 (by decide +kernel)⟩
  · exact ⟨18, by decide, by decide, twoFactors
      (SemiprimeCert.small_sound 71 (by decide +kernel))
      DigitCertificates.c14_33 (by decide +kernel)⟩
  · exact ⟨79, by decide, by decide, twoFactors
      (SemiprimeCert.small_sound 13 (by decide +kernel))
      DigitCertificates.c15_28 (by decide +kernel)⟩
  · exact ⟨71, by decide, by decide, twoFactors
      (SemiprimeCert.small_sound 857 (by decide +kernel))
      DigitCertificates.c16_35 (by decide +kernel)⟩
  · exact ⟨4, by decide, by decide, twoFactors
      (SemiprimeCert.small_sound 19 (by decide +kernel))
      DigitCertificates.c17_29 (by decide +kernel)⟩
  · exact ⟨152, by decide, by decide, twoFactors
      (SemiprimeCert.small_sound 1093 (by decide +kernel))
      DigitCertificates.c18_30 (by decide +kernel)⟩
