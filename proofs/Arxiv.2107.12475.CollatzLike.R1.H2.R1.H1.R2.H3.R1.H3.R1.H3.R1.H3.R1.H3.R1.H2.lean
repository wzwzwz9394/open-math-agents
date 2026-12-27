import OMAReductions.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of Arxiv.2107.12475.CollatzLike.R1.H2.R1.H1.R2.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H2.

We settle all infinite 3-adic families around 2 and 8 with v >= 9 and
59000 < w <= 177000 (w % 3 != 0):
* If (c * w) % 3 ^ 10 contains a ternary digit 2, valDigit2_le60 / valDigit8_le60
  immediately closes the goal for every v >= 9.
* Otherwise, (c * w) % 3 ^ 10 has lowest digit 1 and remaining 9 ternary digits in
  {0, 1}, so it equals 1 + 3 * binToTer 9 b for some b < 512. Inverting c modulo 3 ^ 10
  uniquely determines w % 59049, leaving at most three values of w in (59000, 177000]
  for each b < 512.
* For each surviving w, we compute the first ternary digit 2 at position p < 30 of
  c60 * w (which discharges every v >= p via valDigit2_le60 / valDigit8_le60) and
  directly check the remaining finitely many valuations 9 <= v < p modulo 3 ^ 61.
-/

namespace OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2

open OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2 (digitTwo digitModPow)
open OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
  (valDigit2_le60 valDigit8_le60)

private def C2_60 : ℕ := 31150784595343336730756329411
private def C8_60 : ℕ := 1265775166811985596566721857
private def C2_10 : ℕ := 50770
private def C8_10 : ℕ := 1585
private def INV2_10 : ℕ := 3502
private def INV8_10 : ℕ := 1900

private def M61 : ℕ := 127173474825648610542883299603
private def b9 : ℕ := 14932642193269519158080632639

private theorem M61_eq : (3 : ℕ) ^ 61 = M61 := by
  unfold M61; decide +kernel

private theorem c2_mod10 : C2_60 % 59049 = C2_10 := by
  unfold C2_60 C2_10; decide +kernel

private theorem c8_mod10 : C8_60 % 59049 = C8_10 := by
  unfold C8_60 C8_10; decide +kernel

private theorem inv2_mul : (INV2_10 * C2_10) % 59049 = 1 := by
  unfold INV2_10 C2_10; decide +kernel

private theorem inv8_mul : (INV8_10 * C8_10) % 59049 = 1 := by
  unfold INV8_10 C8_10; decide +kernel

private def hasTwo : ℕ → ℕ → Bool
  | 0, _ => false
  | k + 1, m => (m % 3 == 2) || hasTwo k (m / 3)

private theorem hasTwoSound (k m : ℕ) (h : hasTwo k m = true) :
    ∃ i < k, m / 3 ^ i % 3 = 2 := by
  induction k generalizing m with
  | zero => simp [hasTwo] at h
  | succ k ih =>
    rw [hasTwo, Bool.or_eq_true_iff] at h
    rcases h with h | h
    · exact ⟨0, by omega, by simpa using h⟩
    · obtain ⟨i, hi, hd⟩ := ih _ h
      refine ⟨i + 1, by omega, ?_⟩
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
      exact hd

private def binToTer : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, b => (b % 2) + 3 * binToTer k (b / 2)

private def terToBin : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, y => (y % 3) + 2 * terToBin k (y / 3)

private theorem binToTer_terToBin :
    ∀ (k y : ℕ), y < 3 ^ k → hasTwo k y = false →
      terToBin k y < 2 ^ k ∧ binToTer k (terToBin k y) = y
  | 0, y, hy, _ => by
    have h0 : y = 0 := by simpa using hy
    subst h0
    simp [terToBin, binToTer]
  | k + 1, y, hy, hno => by
    simp only [hasTwo, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hno
    have hd : y % 3 < 2 := by omega
    have hy' : y / 3 < 3 ^ k := by
      rw [Nat.div_lt_iff_lt_mul (by decide)]
      simpa [pow_succ] using hy
    obtain ⟨hb, hrec⟩ := binToTer_terToBin k (y / 3) hy' hno.2
    refine ⟨?_, ?_⟩
    · simp only [terToBin, pow_succ]
      omega
    · simp only [terToBin, binToTer]
      have hmod : (y % 3 + 2 * terToBin k (y / 3)) % 2 = y % 3 := by omega
      have hdiv : (y % 3 + 2 * terToBin k (y / 3)) / 2 = terToBin k (y / 3) := by omega
      rw [hmod, hdiv, hrec]
      omega

private def firstTwo : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, x => if x % 3 == 2 then 0 else 1 + firstTwo k (x / 3)

private theorem firstTwo_sound :
    ∀ (k x : ℕ), firstTwo k x < k → x / 3 ^ (firstTwo k x) % 3 = 2
  | 0, _, h => by omega
  | k + 1, x, h => by
    unfold firstTwo at h ⊢
    cases h2 : (x % 3 == 2) with
    | true =>
      simp only [h2, ↓reduceIte, pow_zero, Nat.div_one]
      exact beq_iff_eq.mp h2
    | false =>
      simp only [h2, Bool.false_eq_true, ↓reduceIte] at h ⊢
      have ih := firstTwo_sound k (x / 3) (by omega)
      rw [Nat.add_comm 1, pow_succ', ← Nat.div_div_eq_div_mul]
      exact ih

private def powMod (m b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | fuel + 1, n =>
    let t := powMod m b fuel (n / 2)
    ((t * t) % m * (if n % 2 = 0 then 1 else b % m)) % m

private theorem powMod_eq (m b fuel n : ℕ) (h : n < 2 ^ fuel) :
    powMod m b fuel n = b ^ n % m := by
  induction fuel generalizing n with
  | zero =>
    have hn : n = 0 := by simpa using h
    simp [hn, powMod]
  | succ fuel ih =>
    have hf : n / 2 < 2 ^ fuel := by rw [pow_succ] at h; omega
    rw [powMod, ih _ hf]
    have hbit : (if n % 2 = 0 then 1 else b % m) ≡ b ^ (n % 2) [MOD m] := by
      rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with hh | hh
      · simp [hh, Nat.ModEq.refl]
      · simp [hh, Nat.mod_modEq]
    have hsq : ((b ^ (n / 2) % m) * (b ^ (n / 2) % m)) % m ≡
        b ^ (n / 2) * b ^ (n / 2) [MOD m] :=
      (Nat.mod_modEq _ _).trans ((Nat.mod_modEq _ _).mul (Nat.mod_modEq _ _))
    have hmul : (((b ^ (n / 2) % m) * (b ^ (n / 2) % m)) % m *
        (if n % 2 = 0 then 1 else b % m)) ≡
        b ^ (n / 2) * b ^ (n / 2) * b ^ (n % 2) [MOD m] :=
      hsq.mul hbit
    have hexp : b ^ (n / 2) * b ^ (n / 2) * b ^ (n % 2) = b ^ n := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    rw [hexp] at hmul
    exact hmul

private def basePow (m : ℕ) : ℕ → ℕ
  | 0 => 4 % m
  | v + 1 => let t := basePow m v; ((t * t) % m * t) % m

private theorem basePow_eq (m v : ℕ) : basePow m v = 4 ^ (3 ^ v) % m := by
  induction v with
  | zero => rfl
  | succ v ih =>
    rw [basePow, ih]
    have hpow : 4 ^ (3 ^ (v + 1)) = 4 ^ (3 ^ v) * 4 ^ (3 ^ v) * 4 ^ (3 ^ v) := by
      rw [← pow_add, ← pow_add]; congr 1; rw [pow_succ]; ring
    rw [hpow]
    have h1 : ((4 ^ (3 ^ v) % m) * (4 ^ (3 ^ v) % m)) % m ≡
        4 ^ (3 ^ v) * 4 ^ (3 ^ v) [MOD m] :=
      (Nat.mod_modEq _ _).trans ((Nat.mod_modEq _ _).mul (Nat.mod_modEq _ _))
    exact h1.mul (Nat.mod_modEq _ _)

private theorem b9_eq : b9 = 4 ^ (3 ^ 9) % M61 := by
  rw [← basePow_eq M61 9]; unfold b9 M61; decide +kernel

private def checkVs (s w : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | steps + 1, base =>
    hasTwo 61 ((2 ^ s * powMod M61 base 18 w) % M61) &&
      checkVs s w steps (((base * base) % M61 * base) % M61)

private theorem checkVs_sound (s w : ℕ) (hlt : w < 2 ^ 18) :
    ∀ (steps v0 base v : ℕ),
      base = 4 ^ (3 ^ v0) % M61 →
      v0 ≤ v → v < v0 + steps →
      checkVs s w steps base = true →
      2 ∈ Nat.digits 3 (2 ^ (s + 2 * (3 ^ v * w)))
  | 0, _, _, _, _, hlo, hhi, _ => by omega
  | steps + 1, v0, base, v, hbase, hlo, hhi, hok => by
    simp only [checkVs, Bool.and_eq_true] at hok
    by_cases heq : v = v0
    · subst heq
      have hpow : 2 ^ (s + 2 * (3 ^ v * w)) = 2 ^ s * (4 ^ (3 ^ v)) ^ w := by
        rw [pow_add, pow_mul, pow_mul]; norm_num
      have hmod : (2 ^ s * powMod M61 base 18 w) % M61 =
          2 ^ (s + 2 * (3 ^ v * w)) % M61 := by
        rw [powMod_eq M61 base 18 w hlt, hbase, hpow]
        have hp : (4 ^ (3 ^ v) % M61) ^ w ≡ (4 ^ (3 ^ v)) ^ w [MOD M61] :=
          (Nat.mod_modEq _ _).pow w
        exact (Nat.ModEq.refl (2 ^ s)).mul ((Nat.mod_modEq _ _).trans hp)
      obtain ⟨i, hi, hdig⟩ := hasTwoSound 61 _ hok.1
      apply digitTwo (i := i)
      rw [digitModPow _ 61 i hi, M61_eq, ← hmod]
      exact hdig
    · have hbase' : ((base * base) % M61 * base) % M61 = 4 ^ (3 ^ (v0 + 1)) % M61 := by
        rw [hbase]
        have hpow : 4 ^ (3 ^ (v0 + 1)) = 4 ^ (3 ^ v0) * 4 ^ (3 ^ v0) * 4 ^ (3 ^ v0) := by
          rw [← pow_add, ← pow_add]; congr 1; rw [pow_succ]; ring
        rw [hpow]
        have h1 : ((4 ^ (3 ^ v0) % M61) * (4 ^ (3 ^ v0) % M61)) % M61 ≡
            4 ^ (3 ^ v0) * 4 ^ (3 ^ v0) [MOD M61] :=
          (Nat.mod_modEq _ _).trans ((Nat.mod_modEq _ _).mul (Nat.mod_modEq _ _))
        exact h1.mul (Nat.mod_modEq _ _)
      exact checkVs_sound s w hlt steps (v0 + 1) _ v hbase' (by omega) (by omega) hok.2

private def checkW (s c60 w : ℕ) : Bool :=
  if w ≤ 59000 then true
  else if 177000 < w then true
  else
    let p := firstTwo 30 (c60 * w)
    decide (p < 30) && checkVs s w (p - 9) b9

private theorem checkW_sound (s c60 v w : ℕ) (hv : 9 ≤ v) (hlo : 59000 < w) (hhi : w ≤ 177000)
    (hok : checkW s c60 w = true)
    (hval : ∀ i < min (v + 1) 60, (c60 * w) / 3 ^ i % 3 = 2 →
      2 ∈ Nat.digits 3 (2 ^ (s + 2 * (3 ^ v * w)))) :
    2 ∈ Nat.digits 3 (2 ^ (s + 2 * (3 ^ v * w))) := by
  have h1 : ¬ (w ≤ 59000) := by omega
  have h2 : ¬ (177000 < w) := by omega
  simp only [checkW, h1, h2, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hok
  set p := firstTwo 30 (c60 * w)
  rcases hok with ⟨hp, hvs⟩
  by_cases hvp : p ≤ v
  · exact hval p (by omega) (firstTwo_sound 30 (c60 * w) hp)
  · exact checkVs_sound s w (by omega) (p - 9) 9 b9 v b9_eq hv (by omega) hvs

private def checkB (s c60 inv10 b : ℕ) : Bool :=
  let r := (inv10 * (1 + 3 * binToTer 9 b)) % 59049
  checkW s c60 r && checkW s c60 (r + 59049) && checkW s c60 (r + 118098)

private def checkChunk (f : ℕ → Bool) : ℕ → ℕ → Bool
  | _, 0 => true
  | start, len + 1 => f start && checkChunk f (start + 1) len

private theorem checkChunk_sound (f : ℕ → Bool) :
    ∀ (len start b : ℕ), checkChunk f start len = true →
      start ≤ b → b < start + len → f b = true
  | 0, _, _, _, hlo, hhi => by omega
  | len + 1, start, b, h, hlo, hhi => by
    simp only [checkChunk, Bool.and_eq_true] at h
    by_cases heq : b = start
    · subst heq; exact h.1
    · exact checkChunk_sound f len (start + 1) b h.2 (by omega) (by omega)

private theorem c2_0 : checkChunk (checkB 2 C2_60 INV2_10) 0 32 = true := by decide +kernel
private theorem c2_1 : checkChunk (checkB 2 C2_60 INV2_10) 32 32 = true := by decide +kernel
private theorem c2_2 : checkChunk (checkB 2 C2_60 INV2_10) 64 32 = true := by decide +kernel
private theorem c2_3 : checkChunk (checkB 2 C2_60 INV2_10) 96 32 = true := by decide +kernel
private theorem c2_4 : checkChunk (checkB 2 C2_60 INV2_10) 128 32 = true := by decide +kernel
private theorem c2_5 : checkChunk (checkB 2 C2_60 INV2_10) 160 32 = true := by decide +kernel
private theorem c2_6 : checkChunk (checkB 2 C2_60 INV2_10) 192 32 = true := by decide +kernel
private theorem c2_7 : checkChunk (checkB 2 C2_60 INV2_10) 224 32 = true := by decide +kernel
private theorem c2_8 : checkChunk (checkB 2 C2_60 INV2_10) 256 32 = true := by decide +kernel
private theorem c2_9 : checkChunk (checkB 2 C2_60 INV2_10) 288 32 = true := by decide +kernel
private theorem c2_10 : checkChunk (checkB 2 C2_60 INV2_10) 320 32 = true := by decide +kernel
private theorem c2_11 : checkChunk (checkB 2 C2_60 INV2_10) 352 32 = true := by decide +kernel
private theorem c2_12 : checkChunk (checkB 2 C2_60 INV2_10) 384 32 = true := by decide +kernel
private theorem c2_13 : checkChunk (checkB 2 C2_60 INV2_10) 416 32 = true := by decide +kernel
private theorem c2_14 : checkChunk (checkB 2 C2_60 INV2_10) 448 32 = true := by decide +kernel
private theorem c2_15 : checkChunk (checkB 2 C2_60 INV2_10) 480 32 = true := by decide +kernel

private theorem c8_0 : checkChunk (checkB 8 C8_60 INV8_10) 0 32 = true := by decide +kernel
private theorem c8_1 : checkChunk (checkB 8 C8_60 INV8_10) 32 32 = true := by decide +kernel
private theorem c8_2 : checkChunk (checkB 8 C8_60 INV8_10) 64 32 = true := by decide +kernel
private theorem c8_3 : checkChunk (checkB 8 C8_60 INV8_10) 96 32 = true := by decide +kernel
private theorem c8_4 : checkChunk (checkB 8 C8_60 INV8_10) 128 32 = true := by decide +kernel
private theorem c8_5 : checkChunk (checkB 8 C8_60 INV8_10) 160 32 = true := by decide +kernel
private theorem c8_6 : checkChunk (checkB 8 C8_60 INV8_10) 192 32 = true := by decide +kernel
private theorem c8_7 : checkChunk (checkB 8 C8_60 INV8_10) 224 32 = true := by decide +kernel
private theorem c8_8 : checkChunk (checkB 8 C8_60 INV8_10) 256 32 = true := by decide +kernel
private theorem c8_9 : checkChunk (checkB 8 C8_60 INV8_10) 288 32 = true := by decide +kernel
private theorem c8_10 : checkChunk (checkB 8 C8_60 INV8_10) 320 32 = true := by decide +kernel
private theorem c8_11 : checkChunk (checkB 8 C8_60 INV8_10) 352 32 = true := by decide +kernel
private theorem c8_12 : checkChunk (checkB 8 C8_60 INV8_10) 384 32 = true := by decide +kernel
private theorem c8_13 : checkChunk (checkB 8 C8_60 INV8_10) 416 32 = true := by decide +kernel
private theorem c8_14 : checkChunk (checkB 8 C8_60 INV8_10) 448 32 = true := by decide +kernel
private theorem c8_15 : checkChunk (checkB 8 C8_60 INV8_10) 480 32 = true := by decide +kernel

private theorem checkB_all_2 (b : ℕ) (hb : b < 512) : checkB 2 C2_60 INV2_10 b = true := by
  by_cases h0 : b < 32
  · exact checkChunk_sound (checkB 2 C2_60 INV2_10) 32 0 b c2_0 (by omega) (by omega)
  by_cases h1 : b < 64
  · exact checkChunk_sound (checkB 2 C2_60 INV2_10) 32 32 b c2_1 (by omega) (by omega)
  by_cases h2 : b < 96
  · exact checkChunk_sound (checkB 2 C2_60 INV2_10) 32 64 b c2_2 (by omega) (by omega)
  by_cases h3 : b < 128
  · exact checkChunk_sound (checkB 2 C2_60 INV2_10) 32 96 b c2_3 (by omega) (by omega)
  by_cases h4 : b < 160
  · exact checkChunk_sound (checkB 2 C2_60 INV2_10) 32 128 b c2_4 (by omega) (by omega)
  by_cases h5 : b < 192
  · exact checkChunk_sound (checkB 2 C2_60 INV2_10) 32 160 b c2_5 (by omega) (by omega)
  by_cases h6 : b < 224
  · exact checkChunk_sound (checkB 2 C2_60 INV2_10) 32 192 b c2_6 (by omega) (by omega)
  by_cases h7 : b < 256
  · exact checkChunk_sound (checkB 2 C2_60 INV2_10) 32 224 b c2_7 (by omega) (by omega)
  by_cases h8 : b < 288
  · exact checkChunk_sound (checkB 2 C2_60 INV2_10) 32 256 b c2_8 (by omega) (by omega)
  by_cases h9 : b < 320
  · exact checkChunk_sound (checkB 2 C2_60 INV2_10) 32 288 b c2_9 (by omega) (by omega)
  by_cases h10 : b < 352
  · exact checkChunk_sound (checkB 2 C2_60 INV2_10) 32 320 b c2_10 (by omega) (by omega)
  by_cases h11 : b < 384
  · exact checkChunk_sound (checkB 2 C2_60 INV2_10) 32 352 b c2_11 (by omega) (by omega)
  by_cases h12 : b < 416
  · exact checkChunk_sound (checkB 2 C2_60 INV2_10) 32 384 b c2_12 (by omega) (by omega)
  by_cases h13 : b < 448
  · exact checkChunk_sound (checkB 2 C2_60 INV2_10) 32 416 b c2_13 (by omega) (by omega)
  by_cases h14 : b < 480
  · exact checkChunk_sound (checkB 2 C2_60 INV2_10) 32 448 b c2_14 (by omega) (by omega)
  exact checkChunk_sound (checkB 2 C2_60 INV2_10) 32 480 b c2_15 (by omega) (by omega)

private theorem checkB_all_8 (b : ℕ) (hb : b < 512) : checkB 8 C8_60 INV8_10 b = true := by
  by_cases h0 : b < 32
  · exact checkChunk_sound (checkB 8 C8_60 INV8_10) 32 0 b c8_0 (by omega) (by omega)
  by_cases h1 : b < 64
  · exact checkChunk_sound (checkB 8 C8_60 INV8_10) 32 32 b c8_1 (by omega) (by omega)
  by_cases h2 : b < 96
  · exact checkChunk_sound (checkB 8 C8_60 INV8_10) 32 64 b c8_2 (by omega) (by omega)
  by_cases h3 : b < 128
  · exact checkChunk_sound (checkB 8 C8_60 INV8_10) 32 96 b c8_3 (by omega) (by omega)
  by_cases h4 : b < 160
  · exact checkChunk_sound (checkB 8 C8_60 INV8_10) 32 128 b c8_4 (by omega) (by omega)
  by_cases h5 : b < 192
  · exact checkChunk_sound (checkB 8 C8_60 INV8_10) 32 160 b c8_5 (by omega) (by omega)
  by_cases h6 : b < 224
  · exact checkChunk_sound (checkB 8 C8_60 INV8_10) 32 192 b c8_6 (by omega) (by omega)
  by_cases h7 : b < 256
  · exact checkChunk_sound (checkB 8 C8_60 INV8_10) 32 224 b c8_7 (by omega) (by omega)
  by_cases h8 : b < 288
  · exact checkChunk_sound (checkB 8 C8_60 INV8_10) 32 256 b c8_8 (by omega) (by omega)
  by_cases h9 : b < 320
  · exact checkChunk_sound (checkB 8 C8_60 INV8_10) 32 288 b c8_9 (by omega) (by omega)
  by_cases h10 : b < 352
  · exact checkChunk_sound (checkB 8 C8_60 INV8_10) 32 320 b c8_10 (by omega) (by omega)
  by_cases h11 : b < 384
  · exact checkChunk_sound (checkB 8 C8_60 INV8_10) 32 352 b c8_11 (by omega) (by omega)
  by_cases h12 : b < 416
  · exact checkChunk_sound (checkB 8 C8_60 INV8_10) 32 384 b c8_12 (by omega) (by omega)
  by_cases h13 : b < 448
  · exact checkChunk_sound (checkB 8 C8_60 INV8_10) 32 416 b c8_13 (by omega) (by omega)
  by_cases h14 : b < 480
  · exact checkChunk_sound (checkB 8 C8_60 INV8_10) 32 448 b c8_14 (by omega) (by omega)
  exact checkChunk_sound (checkB 8 C8_60 INV8_10) 32 480 b c8_15 (by omega) (by omega)

private theorem solve_generic (s c60 c10 inv10 v w : ℕ)
    (hv : 9 ≤ v) (hlo : 59000 < w) (hhi : w ≤ 177000) (hw3 : w % 3 ≠ 0)
    (hcmod : c60 % 59049 = c10)
    (hinv : (inv10 * c10) % 59049 = 1)
    (hc3 : c10 % 3 = 1)
    (hB : ∀ b < 512, checkB s c60 inv10 b = true)
    (hval : ∀ i < min (v + 1) 60, (c60 * w) / 3 ^ i % 3 = 2 →
      2 ∈ Nat.digits 3 (2 ^ (s + 2 * (3 ^ v * w)))) :
    2 ∈ Nat.digits 3 (2 ^ (s + 2 * (3 ^ v * w))) := by
  let y := (c10 * w) % 59049
  cases hht : hasTwo 10 y with
  | true =>
    obtain ⟨i, hi, hdig⟩ := hasTwoSound 10 y hht
    have hy : y = (c60 * w) % 3 ^ 10 := by
      dsimp only [y]
      rw [← hcmod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, show (59049 : ℕ) = 3 ^ 10 by norm_num]
    rw [hy, ← digitModPow (c60 * w) 10 i hi] at hdig
    exact hval i (by omega) hdig
  | false =>
    rw [hasTwo, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hht
    have hy3 : y % 3 = 1 := by
      have hm : y % 3 = (c10 * w) % 3 := by
        dsimp only [y]
        exact Nat.mod_mod_of_dvd (c10 * w) ⟨19683, by norm_num⟩
      have hmul : (c10 * w) % 3 = (1 * (w % 3)) % 3 := by
        rw [Nat.mul_mod, hc3]
      omega
    have hy_lt : y < 3 ^ 10 := by
      dsimp only [y]
      exact Nat.mod_lt _ (by decide)
    have hyd_lt : y / 3 < 3 ^ 9 := by
      rw [Nat.div_lt_iff_lt_mul (by decide)]
      simpa [pow_succ] using hy_lt
    obtain ⟨hb_lt, hbrec⟩ := binToTer_terToBin 9 (y / 3) hyd_lt hht.2
    let b := terToBin 9 (y / 3)
    have hb512 : b < 512 := by simpa using hb_lt
    have hy_eq : 1 + 3 * binToTer 9 b = y := by
      dsimp only [b]
      rw [hbrec]
      omega
    have hr_eq : (inv10 * (1 + 3 * binToTer 9 b)) % 59049 = w % 59049 := by
      rw [hy_eq]
      dsimp only [y]
      change inv10 * ((c10 * w) % 59049) ≡ w [MOD 59049]
      have h1 : inv10 * ((c10 * w) % 59049) ≡ inv10 * (c10 * w) [MOD 59049] :=
        (Nat.ModEq.refl inv10).mul (Nat.mod_modEq _ _)
      have h2 : inv10 * c10 ≡ 1 [MOD 59049] := by
        change (inv10 * c10) % 59049 = 1 % 59049
        rw [hinv]
      have h3 : (inv10 * c10) * w ≡ 1 * w [MOD 59049] := h2.mul (Nat.ModEq.refl w)
      rw [← mul_assoc] at h1
      simpa only [one_mul] using h1.trans h3
    have hcb := hB b hb512
    simp only [checkB, hr_eq, Bool.and_eq_true] at hcb
    obtain ⟨⟨hw0, hw1⟩, hw2⟩ := hcb
    obtain ⟨q, hq_eq⟩ : ∃ q, w / 59049 = q := ⟨_, rfl⟩
    have hq : q < 3 := by omega
    interval_cases q
    · have hw_eq : w % 59049 = w := by omega
      rw [hw_eq] at hw0
      exact checkW_sound s c60 v w hv hlo hhi hw0 hval
    · have hw_eq : w % 59049 + 59049 = w := by omega
      rw [hw_eq] at hw1
      exact checkW_sound s c60 v w hv hlo hhi hw1 hval
    · have hw_eq : w % 59049 + 118098 = w := by omega
      rw [hw_eq] at hw2
      exact checkW_sound s c60 v w hv hlo hhi hw2 hval

theorem main :
    OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro v w hv hlo hhi hw3
  refine ⟨?_, ?_⟩
  · exact solve_generic 2 C2_60 C2_10 INV2_10 v w hv hlo hhi hw3
      c2_mod10 inv2_mul (by unfold C2_10; decide) checkB_all_2
      (fun i hi hdig => valDigit2_le60 v w i (by omega) hi hdig)
  · exact solve_generic 8 C8_60 C8_10 INV8_10 v w hv hlo hhi hw3
      c8_mod10 inv8_mul (by unfold C8_10; decide) checkB_all_8
      (fun i hi hdig => valDigit8_le60 v w i (by omega) hi hdig)

end OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2

theorem OMA.solution :
    OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 :=
  OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2.main
