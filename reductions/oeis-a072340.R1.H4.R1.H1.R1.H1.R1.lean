import OMAReductions.R_oeis_a072340_R1_H4_R1_H1_R1
import Mathlib

/-!
Reduction oeis-a072340.R1.H4.R1.H1.R1.H1.R1 of step oeis-a072340.R1.H4.R1.H1.R1.H1.

We prove the exact 3-adic linear lifting law for the map `g x = x * (x / 3 + 1)`:
for all `j, a, x, y, c : ℕ`, if `y ≡ x + c * 3^(a + j) (mod 3^(a + j + 1))`, then
`g^[j] y ≡ g^[j] x + c * prodOrb j x * 3^a (mod 3^(a + 1))`, where
`prodOrb 0 x = 1` and `prodOrb (j + 1) x = x * prodOrb j (g x)`.

Consequently, whenever `x` survives the first `j` steps (`∀ i < j, g^[i] x % 3 ≠ 0`),
`prodOrb j x` is a unit modulo 3, so as `d` ranges over `{0, 1, 2}`, `g^[j] (x + d * 3^j) % 3`
takes each value in `{0, 1, 2}` exactly once. In particular:
- `exact_one_third_terminates`: for every surviving class mod `3^j`, exactly 1 of its 3 lifts
  mod `3^(j+1)` terminates at step `j` (eliminating 257 of 771 lifts of `L1` mod `3^14`), while
  the remaining 2 lifts hit residues 1 and 2 modulo 3.
- `exact_survivor_count`: by induction on `t`, for every surviving class `x` mod `3^j`,
  EXACTLY `2^t` of its `3^t` lifts `x + d * 3^j` (`d < 3^t`) survive `j + t` steps
  (exact `(2/3)^t` survival density at every 3-adic depth `t`, hence Haar measure 0).

The main theorem eliminates the entire `g^[13] n % 3 = 0` branch and splits the remaining
orbit into `H1` (`g^[13] n % 3 = 1`) and `H2` (`g^[13] n % 3 = 2`).
-/

namespace OMA.R_oeis_a072340_R1_H4_R1_H1_R1_H1_R1

private def g (x : ℕ) : ℕ := x * (x / 3 + 1)

private def prodOrb : ℕ → ℕ → ℕ
  | 0, _ => 1
  | j + 1, x => x * prodOrb j (g x)

private lemma iterate_f_eq_or_solves (n j : ℕ) :
    (∃ m : ℕ, (OMA.S_oeis_a072340.f^[m] ((n : ℚ) / 3)).den = 1) ∨
      OMA.S_oeis_a072340.f^[j] ((n : ℚ) / 3) = ((g^[j] n : ℕ) : ℚ) / 3 := by
  induction j with
  | zero => exact Or.inr rfl
  | succ j ih =>
    rcases ih with hsol | heq
    · exact Or.inl hsol
    · by_cases h3 : g^[j] n % 3 = 0
      · exact Or.inl ⟨j, by rw [heq]; exact OMA.R_oeis_a072340_R1.den_third (g^[j] n) h3⟩
      · refine Or.inr ?_
        rw [Function.iterate_succ_apply', heq, OMA.R_oeis_a072340_R1.f_third _ h3,
          Function.iterate_succ_apply']
        rfl

private lemma reaches_int_of_dvd (n j : ℕ) (h : g^[j] n % 3 = 0) :
    ∃ m : ℕ, (OMA.S_oeis_a072340.f^[m] ((n : ℚ) / 3)).den = 1 := by
  rcases iterate_f_eq_or_solves n j with hsol | heq
  · exact hsol
  · exact ⟨j, by rw [heq]; exact OMA.R_oeis_a072340_R1.den_third (g^[j] n) h⟩

private lemma mod_eq_of_mod_dvd {x y m d : ℕ} (hd : d ∣ m) (h : x % m = y % m) :
    x % d = y % d := by
  rw [← Nat.mod_mod_of_dvd x hd, ← Nat.mod_mod_of_dvd y hd, h]

private lemma g_shift_mod (a x y c : ℕ)
    (h : y % 3 ^ (a + 2) = (x + c * 3 ^ (a + 1)) % 3 ^ (a + 2)) :
    g y % 3 ^ (a + 1) = (g x + c * x * 3 ^ a) % 3 ^ (a + 1) := by
  have hpow1 : 3 ^ (a + 1) = 3 * 3 ^ a := by ring
  have hpow2 : 3 ^ (a + 2) = 3 * 3 ^ (a + 1) := by ring
  have hdvd : 3 ^ (a + 1) ∣ 3 ^ (a + 2) := by rw [hpow2]; exact dvd_mul_left _ _
  have hymod : y % 3 ^ (a + 1) = x % 3 ^ (a + 1) := by
    have h1 := mod_eq_of_mod_dvd hdvd h
    rw [h1, Nat.add_mul_mod_self_right]
  have hdiv_mod (t : ℕ) : t / 3 % 3 ^ (a + 1) = (t % 3 ^ (a + 2)) / 3 % 3 ^ (a + 1) := by
    have ht : t = 3 * (3 ^ (a + 1) * (t / 3 ^ (a + 2))) + t % 3 ^ (a + 2) := by
      calc t = 3 ^ (a + 2) * (t / 3 ^ (a + 2)) + t % 3 ^ (a + 2) := (Nat.div_add_mod t _).symm
        _ = 3 * (3 ^ (a + 1) * (t / 3 ^ (a + 2))) + t % 3 ^ (a + 2) := by rw [hpow2]; ring
    conv_lhs => rw [ht, Nat.mul_add_div (by decide : 0 < 3), Nat.mul_add_mod]
  have hydiv : y / 3 % 3 ^ (a + 1) = (x / 3 + c * 3 ^ a) % 3 ^ (a + 1) := by
    rw [hdiv_mod y, h, ← hdiv_mod (x + c * 3 ^ (a + 1))]
    have hadd : (x + c * 3 ^ (a + 1)) / 3 = x / 3 + c * 3 ^ a := by
      rw [hpow1, show c * (3 * 3 ^ a) = 3 * (c * 3 ^ a) by ring,
        Nat.add_mul_div_left _ _ (by decide : 0 < 3)]
    rw [hadd]
  unfold g
  calc (y * (y / 3 + 1)) % 3 ^ (a + 1)
      = ((y % 3 ^ (a + 1)) * ((y / 3 % 3 ^ (a + 1) + 1 % 3 ^ (a + 1)) % 3 ^ (a + 1))) % 3 ^ (a + 1) := by
        rw [Nat.mul_mod, Nat.add_mod (y / 3) 1]
    _ = ((x % 3 ^ (a + 1)) * (((x / 3 + c * 3 ^ a) % 3 ^ (a + 1) + 1 % 3 ^ (a + 1)) % 3 ^ (a + 1))) % 3 ^ (a + 1) := by
        rw [hymod, hydiv]
    _ = (x * (x / 3 + c * 3 ^ a + 1)) % 3 ^ (a + 1) := by
        rw [← Nat.add_mod (x / 3 + c * 3 ^ a) 1, ← Nat.mul_mod]
    _ = (x * (x / 3 + 1) + c * x * 3 ^ a) % 3 ^ (a + 1) := by
        congr 1; ring

private lemma g_iter_shift_mod :
    ∀ (j a x y c : ℕ),
      y % 3 ^ (a + j + 1) = (x + c * 3 ^ (a + j)) % 3 ^ (a + j + 1) →
      g^[j] y % 3 ^ (a + 1) = (g^[j] x + c * prodOrb j x * 3 ^ a) % 3 ^ (a + 1)
  | 0, a, x, y, c, h => by simpa [prodOrb] using h
  | j + 1, a, x, y, c, h => by
    have hstep : g y % 3 ^ ((a + j) + 1) = (g x + (c * x) * 3 ^ (a + j)) % 3 ^ ((a + j) + 1) := by
      apply g_shift_mod (a + j) x y c
      simpa [Nat.add_assoc] using h
    have hih := g_iter_shift_mod j a (g x) (g y) (c * x) hstep
    simpa [Function.iterate_succ_apply, prodOrb, mul_assoc, mul_left_comm, mul_comm] using hih

private lemma g_iter_shift_mod3 (j x d : ℕ) :
    g^[j] (x + d * 3 ^ j) % 3 = (g^[j] x + d * prodOrb j x) % 3 := by
  have h := g_iter_shift_mod j 0 x (x + d * 3 ^ j) d (by simp)
  simpa using h

private lemma g_iter_congr_mod3 (j x y : ℕ) (h : x % 3 ^ (j + 1) = y % 3 ^ (j + 1)) :
    g^[j] x % 3 = g^[j] y % 3 := by
  have haux : ∀ k a u v : ℕ, u % 3 ^ (a + k) = v % 3 ^ (a + k) →
      g^[k] u % 3 ^ a = g^[k] v % 3 ^ a := by
    intro k
    induction k with
    | zero => intro a u v huv; simpa using huv
    | succ k ih =>
      intro a u v huv
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hmid : g^[k] u % 3 ^ (a + 1) = g^[k] v % 3 ^ (a + 1) :=
        ih (a + 1) u v (by simpa [Nat.add_assoc, Nat.add_comm 1 k] using huv)
      cases a with
      | zero => simp [Nat.mod_one]
      | succ a' =>
        have h' : g^[k] v % 3 ^ (a' + 2) = (g^[k] u + 0 * 3 ^ (a' + 1)) % 3 ^ (a' + 2) := by
          simpa using hmid.symm
        have hg := g_shift_mod a' (g^[k] u) (g^[k] v) 0 h'
        simpa using hg.symm
  simpa using haux j 1 x y (by simpa [Nat.add_comm 1 j] using h)

private lemma prodOrb_mod3_ne_zero :
    ∀ (j x : ℕ), (∀ i < j, g^[i] x % 3 ≠ 0) → prodOrb j x % 3 ≠ 0
  | 0, _, _ => by simp [prodOrb]
  | j + 1, x, hsurv => by
    have hx : x % 3 ≠ 0 := by simpa using hsurv 0 (Nat.zero_lt_succ j)
    have htail : ∀ i < j, g^[i] (g x) % 3 ≠ 0 := by
      intro i hi
      simpa [Function.iterate_succ_apply] using hsurv (i + 1) (Nat.succ_lt_succ hi)
    have hp := prodOrb_mod3_ne_zero j (g x) htail
    rw [prodOrb, Nat.mul_mod]
    have hx' : x % 3 = 1 ∨ x % 3 = 2 := by omega
    have hp' : prodOrb j (g x) % 3 = 1 ∨ prodOrb j (g x) % 3 = 2 := by omega
    rcases hx' with hx1 | hx2 <;> rcases hp' with hp1 | hp2 <;> simp [*]

/-- Exact 1-of-3 termination: for any `x` surviving the first `j` steps, among the three
lifts `x + d * 3^j` (`d ∈ {0, 1, 2}`), there is a unique `d` with `g^[j] (x + d * 3^j) % 3 = 0`
(which terminates in at most `j` steps), and the other two survive step `j`. -/
private lemma exact_one_third_terminates (j x : ℕ) (hsurv : ∀ i < j, g^[i] x % 3 ≠ 0) :
    ((Finset.range 3).filter (fun d => g^[j] (x + d * 3 ^ j) % 3 = 0)).card = 1 ∧
    ((Finset.range 3).filter (fun d => g^[j] (x + d * 3 ^ j) % 3 ≠ 0)).card = 2 := by
  have hp : prodOrb j x % 3 ≠ 0 := prodOrb_mod3_ne_zero j x hsurv
  have hcard : ∀ (r u : ℕ), u % 3 ≠ 0 →
      ((Finset.range 3).filter (fun d => (r + d * u) % 3 = 0)).card = 1 ∧
      ((Finset.range 3).filter (fun d => (r + d * u) % 3 ≠ 0)).card = 2 := by
    intro r u hu
    have hr : r % 3 < 3 := Nat.mod_lt r (by decide)
    have heq0 : (Finset.range 3).filter (fun d => (r + d * u) % 3 = 0) =
        (Finset.range 3).filter (fun d => (r % 3 + d * (u % 3)) % 3 = 0) := by
      ext d; simp [Nat.add_mod, Nat.mul_mod]
    have heq1 : (Finset.range 3).filter (fun d => (r + d * u) % 3 ≠ 0) =
        (Finset.range 3).filter (fun d => (r % 3 + d * (u % 3)) % 3 ≠ 0) := by
      ext d; simp [Nat.add_mod, Nat.mul_mod]
    rw [heq0, heq1]
    have hmod_cases : ∀ (a b : Fin 3), b ≠ 0 →
        ((Finset.range 3).filter (fun d => (a.val + d * b.val) % 3 = 0)).card = 1 ∧
        ((Finset.range 3).filter (fun d => (a.val + d * b.val) % 3 ≠ 0)).card = 2 := by decide
    have := hmod_cases ⟨r % 3, hr⟩ ⟨u % 3, Nat.mod_lt u (by decide)⟩ (by intro h0; apply hu; exact congrArg Fin.val h0)
    exact this
  have h := hcard (g^[j] x) (prodOrb j x) hp
  constructor
  · convert h.1 using 2; ext d; simp [g_iter_shift_mod3]
  · convert h.2 using 2; ext d; simp [g_iter_shift_mod3]

/-- Exact `(2/3)^t` survival count: for any `x` surviving the first `j` steps and any
depth `t : ℕ`, exactly `2^t` of the `3^t` lifts `x + d * 3^j` (`d < 3^t`) survive
`j + t` steps. -/
private lemma exact_survivor_count (j x : ℕ) (hsurv : ∀ i < j, g^[i] x % 3 ≠ 0) :
    ∀ t : ℕ,
      ((Finset.range (3 ^ t)).filter (fun d => ∀ i < j + t, g^[i] (x + d * 3 ^ j) % 3 ≠ 0)).card =
        2 ^ t := by
  intro t
  induction t with
  | zero =>
    simp only [pow_zero, Nat.add_zero]
    rw [show Finset.range 1 = {0} by decide, Finset.filter_singleton]
    have hsurv' : ∀ i < j, g^[i] (x + 0 * 3 ^ j) % 3 ≠ 0 := by simpa using hsurv
    rw [if_pos hsurv']
    simp
  | succ t ih =>
    set S := (Finset.range (3 ^ t)).filter (fun d => ∀ i < j + t, g^[i] (x + d * 3 ^ j) % 3 ≠ 0)
    set T := (Finset.range (3 ^ (t + 1))).filter
      (fun d => ∀ i < j + (t + 1), g^[i] (x + d * 3 ^ j) % 3 ≠ 0)
    have hbij : T = S.biUnion (fun d =>
        ((Finset.range 3).filter (fun q => g^[j + t] ((x + d * 3 ^ j) + q * 3 ^ (j + t)) % 3 ≠ 0)).image
          (fun q => d + q * 3 ^ t)) := by
      ext e
      simp only [T, S, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨he, hse⟩
        refine ⟨e % 3 ^ t, ⟨Nat.mod_lt e (pow_pos (by decide) t), ?_⟩,
          e / 3 ^ t, ⟨?_, ?_⟩, ?_⟩
        · intro i hi
          have hcongr : (x + e % 3 ^ t * 3 ^ j) % 3 ^ (i + 1) = (x + e * 3 ^ j) % 3 ^ (i + 1) := by
            have hle : i + 1 ≤ j + t := hi
            have hdvd : 3 ^ (i + 1) ∣ 3 ^ (j + t) := Nat.pow_dvd_pow 3 hle
            have hsplit : x + e * 3 ^ j = (x + e % 3 ^ t * 3 ^ j) + (e / 3 ^ t) * 3 ^ (j + t) := by
              have hed := (Nat.div_add_mod e (3 ^ t)).symm
              calc x + e * 3 ^ j
                  = x + (3 ^ t * (e / 3 ^ t) + e % 3 ^ t) * 3 ^ j := by rw [← hed]
                _ = (x + e % 3 ^ t * 3 ^ j) + (e / 3 ^ t) * (3 ^ t * 3 ^ j) := by ring
                _ = (x + e % 3 ^ t * 3 ^ j) + (e / 3 ^ t) * 3 ^ (j + t) := by rw [pow_add]; ring
            rw [hsplit]
            obtain ⟨k, hk⟩ := hdvd
            rw [hk, show e / 3 ^ t * (3 ^ (i + 1) * k) = (e / 3 ^ t * k) * 3 ^ (i + 1) by ring,
              Nat.add_mul_mod_self_right]
          rw [g_iter_congr_mod3 i _ _ hcongr]
          exact hse i (Nat.lt_succ_of_lt hi)
        · have hpow : 3 ^ (t + 1) = 3 ^ t * 3 := by ring
          exact Nat.div_lt_of_lt_mul (by rwa [← hpow])
        · have heq : (x + e % 3 ^ t * 3 ^ j) + e / 3 ^ t * 3 ^ (j + t) = x + e * 3 ^ j := by
            have hed := (Nat.div_add_mod e (3 ^ t)).symm
            calc (x + e % 3 ^ t * 3 ^ j) + e / 3 ^ t * 3 ^ (j + t)
                = x + (e % 3 ^ t + 3 ^ t * (e / 3 ^ t)) * 3 ^ j := by rw [pow_add]; ring
              _ = x + e * 3 ^ j := by rw [add_comm (e % 3 ^ t), ← hed]
          rw [heq]
          exact hse (j + t) (Nat.lt_succ_self _)
        · rw [add_comm, mul_comm, Nat.div_add_mod]
      · rintro ⟨d, ⟨hd, hsd⟩, q, ⟨hq, hsq⟩, rfl⟩
        refine ⟨?_, ?_⟩
        · have : d + q * 3 ^ t < 3 * 3 ^ t := by nlinarith
          simpa [pow_succ, mul_comm] using this
        · intro i hi
          have heq : x + (d + q * 3 ^ t) * 3 ^ j = (x + d * 3 ^ j) + q * 3 ^ (j + t) := by
            rw [pow_add]; ring
          rw [heq]
          by_cases hlt : i < j + t
          · have hcongr : ((x + d * 3 ^ j) + q * 3 ^ (j + t)) % 3 ^ (i + 1) = (x + d * 3 ^ j) % 3 ^ (i + 1) := by
              obtain ⟨k, hk⟩ := Nat.pow_dvd_pow 3 hlt
              rw [hk, show q * (3 ^ (i + 1) * k) = (q * k) * 3 ^ (i + 1) by ring, Nat.add_mul_mod_self_right]
            rw [g_iter_congr_mod3 i _ _ hcongr]
            exact hsd i hlt
          · have hieq : i = j + t := by omega
            subst hieq
            exact hsq
    rw [hbij, Finset.card_biUnion]
    · calc ∑ d ∈ S, (((Finset.range 3).filter
              (fun q => g^[j + t] ((x + d * 3 ^ j) + q * 3 ^ (j + t)) % 3 ≠ 0)).image
              (fun q => d + q * 3 ^ t)).card
          = ∑ d ∈ S, 2 := by
            apply Finset.sum_congr rfl
            intro d hd
            have hsd : ∀ i < j + t, g^[i] (x + d * 3 ^ j) % 3 ≠ 0 := (Finset.mem_filter.mp hd).2
            rw [Finset.card_image_of_injective]
            · exact (exact_one_third_terminates (j + t) (x + d * 3 ^ j) hsd).2
            · intro q1 q2 hq
              have hpos : 0 < 3 ^ t := pow_pos (by decide) t
              nlinarith
        _ = S.card * 2 := by simp
        _ = 2 ^ (t + 1) := by rw [ih, pow_succ]
    · intro d1 hd1 d2 hd2 hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro e he1 he2
      simp only [Finset.mem_image] at he1 he2
      obtain ⟨q1, _, h1⟩ := he1
      obtain ⟨q2, _, h2⟩ := he2
      have h1lt : d1 < 3 ^ t := Finset.mem_range.mp (Finset.mem_filter.mp hd1).1
      have h2lt : d2 < 3 ^ t := Finset.mem_range.mp (Finset.mem_filter.mp hd2).1
      have hm : (d1 + q1 * 3 ^ t) % 3 ^ t = (d2 + q2 * 3 ^ t) % 3 ^ t := by rw [h1, h2]
      rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt h2lt] at hm
      exact hne hm

/-- Surviving branch of the first half of `L1` with `g^[13] n ≡ 1 (mod 3)`. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → n % 1594323 ∈ ([177881,709322,355028,1417910,650273,1181714,295979,827420,748688,1280129,394394,925835,276296,807737,453443,1516325,263174,794615,440321,1503203,322223,853664,499370,1562252,755249,1286690,400955,932396,164759,696200,341906,1404788,534362,1065803,180068,711509,121019,1183901,475313,1538195,22604,554045,376898,908339,81653,613094,435947,967388,186629,718070,363776,1426658,245678,777119,422825,1485707,107897,639338,285044,1347926,166946,698387,344093,1406975,29894,561335,384188,915629,88943,1151825,443237,1506119,285773,1348655,994361,1525802,876263,1407704,521969,1053410,548213,1079654,193919,725360,666311,1197752,1020605,1552046,213602,1276484,922190,1453631,272651,1335533,981239,1512680,12398,1075280,720986,1252427,130496,661937,484790,1016231,51764,583205,406058,937499,110813,1173695,465107,1527989,747230,1278671,392936,924377,688181,1219622,333887,865328,235472,1298354,944060,1475501,294521,1357403,1003109,1534550] : List ℕ) →
    (fun x : ℕ => x * (x / 3 + 1))^[13] n % 3 = 1 →
    ∃ m : ℕ, (OMA.S_oeis_a072340.f^[m] ((n : ℚ) / 3)).den = 1

/-- Surviving branch of the first half of `L1` with `g^[13] n ≡ 2 (mod 3)`. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → n % 1594323 ∈ ([177881,709322,355028,1417910,650273,1181714,295979,827420,748688,1280129,394394,925835,276296,807737,453443,1516325,263174,794615,440321,1503203,322223,853664,499370,1562252,755249,1286690,400955,932396,164759,696200,341906,1404788,534362,1065803,180068,711509,121019,1183901,475313,1538195,22604,554045,376898,908339,81653,613094,435947,967388,186629,718070,363776,1426658,245678,777119,422825,1485707,107897,639338,285044,1347926,166946,698387,344093,1406975,29894,561335,384188,915629,88943,1151825,443237,1506119,285773,1348655,994361,1525802,876263,1407704,521969,1053410,548213,1079654,193919,725360,666311,1197752,1020605,1552046,213602,1276484,922190,1453631,272651,1335533,981239,1512680,12398,1075280,720986,1252427,130496,661937,484790,1016231,51764,583205,406058,937499,110813,1173695,465107,1527989,747230,1278671,392936,924377,688181,1219622,333887,865328,235472,1298354,944060,1475501,294521,1357403,1003109,1534550] : List ℕ) →
    (fun x : ℕ => x * (x / 3 + 1))^[13] n % 3 = 2 →
    ∃ m : ℕ, (OMA.S_oeis_a072340.f^[m] ((n : ℚ) / 3)).den = 1

/-- Surviving branch of the second half of `L1` with `g^[13] n ≡ 1 (mod 3)`. -/
def H3 : Prop :=
  ∀ n : ℕ, 3 ≤ n → n % 1594323 ∈ ([768857,1300298,414563,946004,827906,1359347,473612,1005053,217733,749174,394880,1457762,158684,690125,335831,1398713,73391,604832,250538,1313420,132440,663881,309587,1372469,230855,762296,408002,1470884,171806,1234688,880394,1411835,720743,1252184,366449,897890,130253,661694,307400,1370282,563279,1094720,917573,1449014,90887,1153769,445181,1508063,18716,550157,373010,904451,77765,609206,432059,963500,648572,1180013,294278,825719,176180,707621,353327,1416209,533390,1064831,887684,1419125,828635,1360076,474341,1005782,730220,1261661,375926,907367,257828,1320710,966416,1497857,15071,1077953,723659,1255100,664610,1196051,1018904,1550345,34754,1097636,743342,1274783,93803,1156685,802391,1333832,82868,1145750,791456,1322897,673358,1204799,319064,850505,43502,574943,220649,1283531,161600,693041,515894,1047335,745529,1276970,391235,922676,273137,1336019,981725,1513166,647114,1178555,292820,824261,706163,1237604,351869,883310,9158] : List ℕ) →
    (fun x : ℕ => x * (x / 3 + 1))^[13] n % 3 = 1 →
    ∃ m : ℕ, (OMA.S_oeis_a072340.f^[m] ((n : ℚ) / 3)).den = 1

/-- Surviving branch of the second half of `L1` with `g^[13] n ≡ 2 (mod 3)`. -/
def H4 : Prop :=
  ∀ n : ℕ, 3 ≤ n → n % 1594323 ∈ ([768857,1300298,414563,946004,827906,1359347,473612,1005053,217733,749174,394880,1457762,158684,690125,335831,1398713,73391,604832,250538,1313420,132440,663881,309587,1372469,230855,762296,408002,1470884,171806,1234688,880394,1411835,720743,1252184,366449,897890,130253,661694,307400,1370282,563279,1094720,917573,1449014,90887,1153769,445181,1508063,18716,550157,373010,904451,77765,609206,432059,963500,648572,1180013,294278,825719,176180,707621,353327,1416209,533390,1064831,887684,1419125,828635,1360076,474341,1005782,730220,1261661,375926,907367,257828,1320710,966416,1497857,15071,1077953,723659,1255100,664610,1196051,1018904,1550345,34754,1097636,743342,1274783,93803,1156685,802391,1333832,82868,1145750,791456,1322897,673358,1204799,319064,850505,43502,574943,220649,1283531,161600,693041,515894,1047335,745529,1276970,391235,922676,273137,1336019,981725,1513166,647114,1178555,292820,824261,706163,1237604,351869,883310,9158] : List ℕ) →
    (fun x : ℕ => x * (x / 3 + 1))^[13] n % 3 = 2 →
    ∃ m : ℕ, (OMA.S_oeis_a072340.f^[m] ((n : ℚ) / 3)).den = 1

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a072340_R1_H4_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4 n hn hmem
  have hmod : g^[13] n % 3 = 0 ∨ g^[13] n % 3 = 1 ∨ g^[13] n % 3 = 2 := by omega
  have hsplit : ([177881,709322,355028,1417910,650273,1181714,295979,827420,748688,1280129,394394,925835,276296,807737,453443,1516325,263174,794615,440321,1503203,322223,853664,499370,1562252,755249,1286690,400955,932396,164759,696200,341906,1404788,534362,1065803,180068,711509,121019,1183901,475313,1538195,22604,554045,376898,908339,81653,613094,435947,967388,186629,718070,363776,1426658,245678,777119,422825,1485707,107897,639338,285044,1347926,166946,698387,344093,1406975,29894,561335,384188,915629,88943,1151825,443237,1506119,285773,1348655,994361,1525802,876263,1407704,521969,1053410,548213,1079654,193919,725360,666311,1197752,1020605,1552046,213602,1276484,922190,1453631,272651,1335533,981239,1512680,12398,1075280,720986,1252427,130496,661937,484790,1016231,51764,583205,406058,937499,110813,1173695,465107,1527989,747230,1278671,392936,924377,688181,1219622,333887,865328,235472,1298354,944060,1475501,294521,1357403,1003109,1534550,768857,1300298,414563,946004,827906,1359347,473612,1005053,217733,749174,394880,1457762,158684,690125,335831,1398713,73391,604832,250538,1313420,132440,663881,309587,1372469,230855,762296,408002,1470884,171806,1234688,880394,1411835,720743,1252184,366449,897890,130253,661694,307400,1370282,563279,1094720,917573,1449014,90887,1153769,445181,1508063,18716,550157,373010,904451,77765,609206,432059,963500,648572,1180013,294278,825719,176180,707621,353327,1416209,533390,1064831,887684,1419125,828635,1360076,474341,1005782,730220,1261661,375926,907367,257828,1320710,966416,1497857,15071,1077953,723659,1255100,664610,1196051,1018904,1550345,34754,1097636,743342,1274783,93803,1156685,802391,1333832,82868,1145750,791456,1322897,673358,1204799,319064,850505,43502,574943,220649,1283531,161600,693041,515894,1047335,745529,1276970,391235,922676,273137,1336019,981725,1513166,647114,1178555,292820,824261,706163,1237604,351869,883310,9158] : List ℕ) = [177881,709322,355028,1417910,650273,1181714,295979,827420,748688,1280129,394394,925835,276296,807737,453443,1516325,263174,794615,440321,1503203,322223,853664,499370,1562252,755249,1286690,400955,932396,164759,696200,341906,1404788,534362,1065803,180068,711509,121019,1183901,475313,1538195,22604,554045,376898,908339,81653,613094,435947,967388,186629,718070,363776,1426658,245678,777119,422825,1485707,107897,639338,285044,1347926,166946,698387,344093,1406975,29894,561335,384188,915629,88943,1151825,443237,1506119,285773,1348655,994361,1525802,876263,1407704,521969,1053410,548213,1079654,193919,725360,666311,1197752,1020605,1552046,213602,1276484,922190,1453631,272651,1335533,981239,1512680,12398,1075280,720986,1252427,130496,661937,484790,1016231,51764,583205,406058,937499,110813,1173695,465107,1527989,747230,1278671,392936,924377,688181,1219622,333887,865328,235472,1298354,944060,1475501,294521,1357403,1003109,1534550] ++ [768857,1300298,414563,946004,827906,1359347,473612,1005053,217733,749174,394880,1457762,158684,690125,335831,1398713,73391,604832,250538,1313420,132440,663881,309587,1372469,230855,762296,408002,1470884,171806,1234688,880394,1411835,720743,1252184,366449,897890,130253,661694,307400,1370282,563279,1094720,917573,1449014,90887,1153769,445181,1508063,18716,550157,373010,904451,77765,609206,432059,963500,648572,1180013,294278,825719,176180,707621,353327,1416209,533390,1064831,887684,1419125,828635,1360076,474341,1005782,730220,1261661,375926,907367,257828,1320710,966416,1497857,15071,1077953,723659,1255100,664610,1196051,1018904,1550345,34754,1097636,743342,1274783,93803,1156685,802391,1333832,82868,1145750,791456,1322897,673358,1204799,319064,850505,43502,574943,220649,1283531,161600,693041,515894,1047335,745529,1276970,391235,922676,273137,1336019,981725,1513166,647114,1178555,292820,824261,706163,1237604,351869,883310,9158] := rfl
  rcases hmod with h0 | h1' | h2'
  · exact reaches_int_of_dvd n 13 h0
  · rw [hsplit, List.mem_append] at hmem
    rcases hmem with ha | hb
    · exact h1 n hn ha h1'
    · exact h3 n hn hb h1'
  · rw [hsplit, List.mem_append] at hmem
    rcases hmem with ha | hb
    · exact h2 n hn ha h2'
    · exact h4 n hn hb h2'

end OMA.R_oeis_a072340_R1_H4_R1_H1_R1_H1_R1
