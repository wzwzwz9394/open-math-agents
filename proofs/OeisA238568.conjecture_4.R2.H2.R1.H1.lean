import OMAReductions.R_OeisA238568_conjecture_4_R2_H2_R1
import Mathlib

/-
Sun's A238568, part (iii). Prove the reverse-index condition of
@perturbedmuffin's reduction for 5000 < n ≤ 6000. For each n the table
selects a prime p = kn − 1 and verifies that r = π(n²) − π(p) is prime.
The prime at zero-based index π(n²) − r − 1 is then p.

Credit to @RGerhardt-Pressmind for the packed sieve, population count,
and proofs through sieve_prime, adapted from the upstream file
proofs/OeisA38098.conjecture2.R2.H1.lean (blob 42e591190ee1).
Instead of counting only between squares, split at the 999 distinct
selected primes as well. This gives both the relative prime counts and
the primality checks for p in one pass, without evaluating π(4600²).
-/

namespace ReverseIndex

/-- `ones w m = 1 + 2^w + ... + 2^(w(m-1))`. -/
def ones (w m : ℕ) : ℕ := (2 ^ (w * m) - 1) / (2 ^ w - 1)

/-- Combine neighbouring fields of `h` bits into fields of `2 * h` bits, `lo + D * hi`. -/
def up1 (h m D P : ℕ) : ℕ :=
  let E := P &&& ((2 ^ h - 1) * ones (2 * h) m)
  E + D * ((P - E) >>> h)

/-- The `m` least significant base-`B` digits of `X`. -/
def chunks (B : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | m + 1, X => (X % B) :: chunks B m (X / B)

@[simp] theorem chunks_length (B m X : ℕ) : (chunks B m X).length = m := by
  induction m generalizing X with
  | zero => rfl
  | succ m ih => simp [chunks, ih]

theorem chunks_lt {B : ℕ} (hB : 0 < B) : ∀ (m X x : ℕ), x ∈ chunks B m X → x < B := by
  intro m
  induction m with
  | zero => intro X x hx; simp [chunks] at hx
  | succ m ih =>
    intro X x hx
    simp only [chunks, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Nat.mod_lt _ hB
    · exact ih _ _ hx

theorem ofDigits_chunks (B : ℕ) : ∀ (m X : ℕ), Nat.ofDigits B (chunks B m X) = X % B ^ m := by
  intro m
  induction m with
  | zero => intro X; simp [chunks, Nat.mod_one]
  | succ m ih =>
    intro X
    rw [chunks, Nat.ofDigits_cons, ih, pow_succ', Nat.mod_mul]

theorem ofDigits_chunks_of_lt {B m X : ℕ} (h : X < B ^ m) :
    Nat.ofDigits B (chunks B m X) = X := by
  rw [ofDigits_chunks, Nat.mod_eq_of_lt h]

theorem chunks_ofDigits {B : ℕ} : ∀ (l : List ℕ), (∀ x ∈ l, x < B) →
    chunks B l.length (Nat.ofDigits B l) = l := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a l ih =>
    intro h
    have ha : a < B := h a (by simp)
    have hl : ∀ x ∈ l, x < B := fun x hx => h x (by simp [hx])
    have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) ha
    simp only [List.length_cons, chunks, Nat.ofDigits_cons]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.add_mul_div_left _ _ hB,
      Nat.div_eq_of_lt ha, zero_add, ih hl]

theorem chunks_ofDigits' {B m : ℕ} (l : List ℕ) (hm : l.length = m) (h : ∀ x ∈ l, x < B) :
    chunks B m (Nat.ofDigits B l) = l := by
  subst hm; exact chunks_ofDigits l h

theorem ofDigits_map_add (B : ℕ) (f g : ℕ → ℕ) (l : List ℕ) :
    Nat.ofDigits B (l.map fun u => f u + g u) =
      Nat.ofDigits B (l.map f) + Nat.ofDigits B (l.map g) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, Nat.ofDigits_cons, ih]
    ring

theorem ofDigits_map_mul (B c : ℕ) (f : ℕ → ℕ) (l : List ℕ) :
    Nat.ofDigits B (l.map fun u => c * f u) = c * Nat.ofDigits B (l.map f) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, Nat.ofDigits_cons, ih]
    ring

theorem ofDigits_replicate_one (B m : ℕ) :
    Nat.ofDigits B (List.replicate m 1) = ∑ k ∈ Finset.range m, B ^ k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons, ih, Finset.sum_range_succ', Finset.mul_sum]
    simp [pow_succ, mul_comm, add_comm]

theorem ones_eq (w m : ℕ) (hw : 0 < w) : ones w m = Nat.ofDigits (2 ^ w) (List.replicate m 1) := by
  have h2 : 2 ≤ 2 ^ w := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  rw [ofDigits_replicate_one, Nat.geomSum_eq h2, ones, pow_mul]

theorem mul_ones_eq (w m c : ℕ) (hw : 0 < w) :
    c * ones w m = Nat.ofDigits (2 ^ w) (List.replicate m c) := by
  rw [ones_eq w m hw]
  have := ofDigits_map_mul (2 ^ w) c (fun u => u) (List.replicate m 1)
  simpa [List.map_replicate] using this.symm

theorem chunks_mul_ones (w m c : ℕ) (hw : 0 < w) (hc : c < 2 ^ w) :
    chunks (2 ^ w) m (c * ones w m) = List.replicate m c := by
  rw [mul_ones_eq w m c hw]
  exact chunks_ofDigits' _ (by simp) (by intro x hx; rw [List.eq_of_mem_replicate hx]; exact hc)

theorem chunks_and (w : ℕ) : ∀ (m X Y : ℕ), chunks (2 ^ w) m (X &&& Y) =
    List.zipWith (· &&& ·) (chunks (2 ^ w) m X) (chunks (2 ^ w) m Y) := by
  intro m
  induction m with
  | zero => intro X Y; rfl
  | succ m ih =>
    intro X Y
    simp only [chunks, List.zipWith_cons_cons, Nat.and_mod_two_pow, Nat.and_div_two_pow, ih]

theorem zipWith_replicate (f : ℕ → ℕ → ℕ) (c : ℕ) : ∀ (l : List ℕ),
    List.zipWith f l (List.replicate l.length c) = l.map (fun x => f x c) := by
  intro l
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.replicate_succ, ih]

theorem chunks_and_const (w m c X : ℕ) (hw : 0 < w) (hc : c < 2 ^ w) :
    chunks (2 ^ w) m (X &&& (c * ones w m)) = (chunks (2 ^ w) m X).map (fun x => x &&& c) := by
  rw [chunks_and, chunks_mul_ones w m c hw hc]
  have := zipWith_replicate (· &&& ·) c (chunks (2 ^ w) m X)
  simpa using this

theorem chunks_sq (b : ℕ) : ∀ (m X : ℕ), chunks b (2 * m) X =
    (chunks (b * b) m X).flatMap (fun v => [v % b, v / b]) := by
  intro m
  induction m with
  | zero => intro X; rfl
  | succ m ih =>
    intro X
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring]
    simp only [chunks, List.flatMap_cons, List.cons_append, List.nil_append]
    rw [ih, Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul]

theorem ofDigits_flatMap_pair (D : ℕ) (f g : ℕ → ℕ) (l : List ℕ) :
    Nat.ofDigits D (l.flatMap fun v => [f v, g v]) =
      Nat.ofDigits (D * D) (l.map fun v => f v + D * g v) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.map_cons,
      Nat.ofDigits_cons, ih]
    ring

/-- The combination step as a digit list. -/
theorem up1_eq (h m D P : ℕ) (hh : 0 < h) (hP : P < (2 ^ (2 * h)) ^ m) :
    up1 h m D P = Nat.ofDigits (2 ^ (2 * h))
      ((chunks (2 ^ (2 * h)) m P).map fun u => u % 2 ^ h + D * (u / 2 ^ h)) := by
  have h2 : 0 < 2 * h := by omega
  have hb : 0 < 2 ^ h := by positivity
  have hc : 2 ^ h - 1 < 2 ^ (2 * h) := by
    have : 2 ^ h ≤ 2 ^ (2 * h) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  set l := chunks (2 ^ (2 * h)) m P with hl
  have hEl : chunks (2 ^ (2 * h)) m (P &&& ((2 ^ h - 1) * ones (2 * h) m)) =
      l.map (fun x => x % 2 ^ h) := by
    rw [chunks_and_const (2 * h) m (2 ^ h - 1) P h2 hc]
    simp [hl, Nat.and_two_pow_sub_one_eq_mod]
  have hElt : P &&& ((2 ^ h - 1) * ones (2 * h) m) < (2 ^ (2 * h)) ^ m :=
    lt_of_le_of_lt Nat.and_le_left hP
  have hE : P &&& ((2 ^ h - 1) * ones (2 * h) m) =
      Nat.ofDigits (2 ^ (2 * h)) (l.map (fun x => x % 2 ^ h)) := by
    rw [← hEl, ofDigits_chunks_of_lt hElt]
  have hPl : P = Nat.ofDigits (2 ^ (2 * h)) (l.map fun u => u % 2 ^ h + 2 ^ h * (u / 2 ^ h)) := by
    have : (l.map fun u => u % 2 ^ h + 2 ^ h * (u / 2 ^ h)) = l := by
      simp [Nat.mod_add_div]
    rw [this, hl, ofDigits_chunks_of_lt hP]
  have hPE : P - (P &&& ((2 ^ h - 1) * ones (2 * h) m)) =
      2 ^ h * Nat.ofDigits (2 ^ (2 * h)) (l.map fun u => u / 2 ^ h) := by
    rw [hE]
    conv_lhs => rw [hPl]
    rw [ofDigits_map_add, ofDigits_map_mul]
    omega
  unfold up1
  simp only []
  rw [hPE, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel_left _ hb, hE, ofDigits_map_add,
    ofDigits_map_mul]

theorem up1_spec (h m D P : ℕ) (hh : 0 < h) (hD : D < 2 ^ h) (hP : P < (2 ^ (2 * h)) ^ m) :
    up1 h m D P < (2 ^ (2 * h)) ^ m ∧
    Nat.ofDigits (D * D) (chunks (2 ^ (2 * h)) m (up1 h m D P)) =
      Nat.ofDigits D (chunks (2 ^ h) (2 * m) P) := by
  have hb : 0 < 2 ^ h := by positivity
  have hBB : (2 : ℕ) ^ (2 * h) = 2 ^ h * 2 ^ h := by rw [two_mul, pow_add]
  have hB1 : 1 < 2 ^ (2 * h) := Nat.one_lt_two_pow (by omega)
  set l := chunks (2 ^ (2 * h)) m P with hl
  have hlt : ∀ x ∈ l.map (fun u => u % 2 ^ h + D * (u / 2 ^ h)), x < 2 ^ (2 * h) := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    have hu' : u < 2 ^ h * 2 ^ h := by
      rw [← hBB]; exact chunks_lt (by positivity) m P u hu
    have h1 : u % 2 ^ h < 2 ^ h := Nat.mod_lt _ hb
    have h2 : u / 2 ^ h < 2 ^ h := Nat.div_lt_of_lt_mul hu'
    rw [hBB]
    nlinarith [Nat.mul_le_mul (Nat.le_of_lt_succ (Nat.lt_succ_of_le (Nat.le_sub_one_of_lt hD)))
      (Nat.le_sub_one_of_lt h2), Nat.sub_add_cancel hb]
  have hlen : (l.map (fun u => u % 2 ^ h + D * (u / 2 ^ h))).length = m := by simp [hl]
  rw [up1_eq h m D P hh hP]
  refine ⟨?_, ?_⟩
  · have := Nat.ofDigits_lt_base_pow_length hB1 hlt
    rwa [hlen] at this
  · rw [chunks_ofDigits' _ hlen hlt, ← ofDigits_flatMap_pair, hl, hBB, ← chunks_sq]


/-- Sum of the base `2 ^ h` digits of `x`, by combining neighbouring fields `j` times. -/
def popL : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | j + 1, h, x => popL j (2 * h) (up1 h (2 ^ j) 1 x)

theorem popL_spec : ∀ (j h x : ℕ), 0 < h → x < (2 ^ h) ^ 2 ^ j →
    popL j h x = Nat.ofDigits 1 (chunks (2 ^ h) (2 ^ j) x) := by
  intro j
  induction j with
  | zero =>
    intro h x _ hx
    simp only [pow_zero, pow_one] at hx
    simp [popL, chunks, Nat.mod_eq_of_lt hx]
  | succ j ih =>
    intro h x hh hx
    have hx' : x < (2 ^ (2 * h)) ^ 2 ^ j := by
      rw [← pow_mul] at hx ⊢
      rw [show 2 * h * 2 ^ j = h * 2 ^ (j + 1) by ring]
      exact hx
    have hD : 1 < 2 ^ h := Nat.one_lt_two_pow (by omega)
    obtain ⟨h1, h2⟩ := up1_spec h (2 ^ j) 1 x hh hD hx'
    rw [popL, ih (2 * h) _ (by omega) h1]
    rw [Nat.mul_one] at h2
    rw [h2, show 2 * 2 ^ j = 2 ^ (j + 1) by ring]

theorem chunks_two_sum : ∀ (n x : ℕ), Nat.ofDigits 1 (chunks 2 n x) =
    ((Finset.range n).filter (fun i => x.testBit i = true)).card := by
  intro n
  induction n with
  | zero => intro x; simp [chunks]
  | succ n ih =>
    intro x
    rw [chunks, Nat.ofDigits_cons, ih, Finset.card_filter, Finset.card_filter,
      Finset.sum_range_succ']
    have h0 : (if x.testBit 0 = true then 1 else 0) = x % 2 := by
      rw [Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]
    rw [h0]
    simp only [Nat.testBit_succ, one_mul]
    omega

/-- The number of set bits among the lowest `2 ^ k` bits. -/
def pop (k x : ℕ) : ℕ := popL k 1 x

theorem pop_spec (k x : ℕ) (hx : x < 2 ^ 2 ^ k) :
    pop k x = ((Finset.range (2 ^ k)).filter (fun i => x.testBit i = true)).card := by
  have h := popL_spec k 1 x (by norm_num) (by simpa using hx)
  rw [pop, h, pow_one]
  exact chunks_two_sum _ _

/-- `repk d k = 1 + 2 ^ d + ... + 2 ^ (d * (2 ^ k - 1))`, by doubling. -/
def repk (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => repk d k + repk d k <<< (2 ^ k * d)

theorem gsum_dbl (d h : ℕ) : (∑ j ∈ Finset.range h, 2 ^ (d * j)) +
    (∑ j ∈ Finset.range h, 2 ^ (d * j)) <<< (h * d) = ∑ j ∈ Finset.range (h + h), 2 ^ (d * j) := by
  rw [Nat.shiftLeft_eq, Finset.sum_range_add, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [← pow_add]
  congr 1
  ring

theorem repk_spec (d : ℕ) : ∀ k, repk d k = ∑ j ∈ Finset.range (2 ^ k), 2 ^ (d * j) := by
  intro k
  induction k with
  | zero => simp [repk]
  | succ k ih => rw [repk, ih, gsum_dbl, pow_succ, mul_two]

theorem gs_lt (d : ℕ) (hd : 0 < d) : ∀ c, ∑ j ∈ Finset.range c, 2 ^ (d * j) < 2 ^ (d * c) := by
  intro c
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Finset.sum_range_succ]
    calc ∑ j ∈ Finset.range c, 2 ^ (d * j) + 2 ^ (d * c) < 2 ^ (d * c) + 2 ^ (d * c) := by omega
      _ = 2 ^ (d * c + 1) := by ring
      _ ≤ 2 ^ (d * (c + 1)) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

theorem gs_testBit (d : ℕ) (hd : 0 < d) : ∀ (c i : ℕ),
    (∑ j ∈ Finset.range c, 2 ^ (d * j)).testBit i = decide (d ∣ i ∧ i / d < c) := by
  intro c
  induction c with
  | zero => intro i; simp
  | succ c ih =>
    intro i
    rw [Finset.sum_range_succ, add_comm]
    have hlt := gs_lt d hd c
    rcases lt_trichotomy i (d * c) with h | h | h
    · rw [Nat.testBit_two_pow_add_gt h, ih]
      have h1 : i / d < c := Nat.div_lt_of_lt_mul h
      have h2 : i / d < c + 1 := by omega
      simp [h1, h2]
    · subst h
      rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hlt]
      simp [Nat.mul_div_cancel_left c hd]
    · have h1 : 2 ^ (d * c) + ∑ j ∈ Finset.range c, 2 ^ (d * j) < 2 ^ i := by
        calc 2 ^ (d * c) + ∑ j ∈ Finset.range c, 2 ^ (d * j) < 2 ^ (d * c) + 2 ^ (d * c) := by omega
          _ = 2 ^ (d * c + 1) := by ring
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) h
      rw [Nat.testBit_lt_two_pow h1]
      symm
      rw [decide_eq_false_iff_not]
      rintro ⟨⟨t, rfl⟩, hq⟩
      rw [Nat.mul_div_cancel_left t hd] at hq
      have h2 : d * t ≤ d * c := Nat.mul_le_mul_left d (Nat.lt_succ_iff.mp hq)
      omega

/-- Bit `i` is set iff `d ∣ s + i`, for `i < W`. -/
def mask (W s d : ℕ) : ℕ := repk d ((W / d).log2 + 1) <<< ((d - s % d) % d)

theorem mask_testBit (W s d i : ℕ) (hd : 0 < d) (hi : i < W) :
    (mask W s d).testBit i = decide (d ∣ s + i) := by
  have hc : W / d < 2 ^ ((W / d).log2 + 1) := Nat.lt_log2_self
  have hsa : d ∣ s + (d - s % d) % d := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mod_mod]
    rcases Nat.eq_zero_or_pos (s % d) with h0 | h0
    · rw [h0]
      simp
    · have h1 : s % d < d := Nat.mod_lt _ hd
      rw [Nat.mod_eq_of_lt (show d - s % d < d by omega), show s % d + (d - s % d) = d by omega,
        Nat.mod_self]
  have ha : (d - s % d) % d < d := Nat.mod_lt _ hd
  unfold mask
  rw [Nat.testBit_shiftLeft, repk_spec, gs_testBit d hd]
  generalize (d - s % d) % d = a at hsa ha
  by_cases hai : a ≤ i
  · have hq : (i - a) / d < 2 ^ ((W / d).log2 + 1) :=
      lt_of_le_of_lt (Nat.div_le_div_right (by omega)) hc
    have e : s + i = (s + a) + (i - a) := by omega
    have hiff : d ∣ i - a ↔ d ∣ s + i := by
      rw [e]
      exact (Nat.dvd_add_right hsa).symm
    simp [hai, hq, hiff]
  · have hnd : ¬ d ∣ s + i := by
      intro hdv
      have h1 : d ∣ (s + a) - (s + i) := Nat.dvd_sub hsa hdv
      rw [show (s + a) - (s + i) = a - i by omega] at h1
      have h2 := Nat.le_of_dvd (by omega) h1
      omega
    simp [hai, hnd]

/-- Bit `i` is set iff some `d` of the list divides `s + i`, for `i < W`. -/
def sieve (W s : ℕ) (L : List ℕ) : ℕ := L.foldl (fun acc d => acc ||| mask W s d) 0

theorem foldl_or_testBit (g : ℕ → ℕ) (i : ℕ) : ∀ (L : List ℕ) (z : ℕ),
    (L.foldl (fun acc d => acc ||| g d) z).testBit i =
      (z.testBit i || L.any (fun d => (g d).testBit i)) := by
  intro L
  induction L with
  | nil => intro z; simp
  | cons a L ih =>
    intro z
    rw [List.foldl_cons, ih, Nat.testBit_or, List.any_cons, Bool.or_assoc]

theorem sieve_testBit (W s : ℕ) (L : List ℕ) (i : ℕ) (hi : i < W) (hL : ∀ d ∈ L, 0 < d) :
    (sieve W s L).testBit i = true ↔ ∃ d ∈ L, d ∣ s + i := by
  unfold sieve
  rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_eq_true]
  constructor
  · rintro ⟨d, hd, h⟩
    rw [mask_testBit W s d i (hL d hd) hi, decide_eq_true_eq] at h
    exact ⟨d, hd, h⟩
  · rintro ⟨d, hd, h⟩
    refine ⟨d, hd, ?_⟩
    rw [mask_testBit W s d i (hL d hd) hi, decide_eq_true_eq]
    exact h

/-- A list of numbers containing all primes up to `6000`. -/
def PL : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
  101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193,
  197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307,
  311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421,
  431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547,
  557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
  661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797,
  809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929,
  937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049,
  1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163,
  1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283,
  1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423,
  1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511,
  1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619,
  1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747,
  1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877,
  1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003,
  2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129,
  2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267,
  2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377,
  2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503,
  2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657,
  2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741,
  2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861,
  2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011,
  3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167,
  3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301,
  3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413,
  3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541,
  3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671,
  3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797,
  3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923,
  3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057,
  4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211,
  4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337,
  4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481,
  4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621,
  4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751,
  4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889, 4903, 4909,
  4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011,
  5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167,
  5171, 5179, 5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309,
  5323, 5333, 5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5431, 5437, 5441, 5443,
  5449, 5471, 5477, 5479, 5483, 5501, 5503, 5507, 5519, 5521, 5527, 5531, 5557, 5563, 5569, 5573,
  5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711,
  5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849,
  5851, 5857, 5861, 5867, 5869, 5879, 5881, 5897, 5903, 5923, 5927, 5939, 5953, 5981, 5987]

/-- The list `PL` consists of numbers between `2` and `6000` and contains every prime up to `6000`
(a number that is not in the list has a divisor `e ≥ 2` with `e * e ≤ n`). -/
def plOK : Bool :=
  PL.all (fun d => decide (2 ≤ d) && decide (d ≤ 6000)) &&
  (List.range 5999).all (fun t =>
    (PL.foldl (fun acc p => acc ||| 1 <<< p) 0).testBit (t + 2) ||
    (PL.take 30).any (fun e => Nat.ble (e * e) (t + 2) && Nat.beq ((t + 2) % e) 0))

theorem plOK_true : plOK = true := by decide +kernel

theorem pl_range {d : ℕ} (hd : d ∈ PL) : 2 ≤ d ∧ d ≤ 6000 := by
  have h := plOK_true
  unfold plOK at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  have h1 := h.1 d hd
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h1
  exact h1

theorem pl_complete {p : ℕ} (hp : p.Prime) (hle : p ≤ 6000) : p ∈ PL := by
  have h := plOK_true
  unfold plOK at h
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at h
  have hp2 := hp.two_le
  have h1 := h.2 (p - 2) (List.mem_range.mpr (by omega))
  rw [show p - 2 + 2 = p by omega, Bool.or_eq_true] at h1
  rcases h1 with h1 | h1
  · rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_eq_true] at h1
    obtain ⟨q, hq, h2⟩ := h1
    rw [Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq] at h2
    rw [← h2]
    exact hq
  · exfalso
    rw [List.any_eq_true] at h1
    obtain ⟨e, he, h2⟩ := h1
    rw [Bool.and_eq_true] at h2
    have he2 := (pl_range (List.mem_of_mem_take he)).1
    have hee := Nat.le_of_ble_eq_true h2.1
    have hmod := Nat.eq_of_beq_eq_true h2.2
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hmod) with h3 | h3
    · omega
    · rw [h3] at hee he2
      have h4 : 2 * p ≤ p * p := Nat.mul_le_mul he2 (le_refl p)
      omega

/-- The sieve marks exactly the numbers that are not prime. -/
theorem sieve_prime (lo hi n : ℕ) (h2 : 2 * hi ≤ lo ^ 2 + 1) (hhi : hi ≤ 6000)
    (hn1 : lo ^ 2 + 1 ≤ n) (hn2 : n ≤ hi ^ 2) :
    (sieve (hi ^ 2 - lo ^ 2) (lo ^ 2 + 1) (PL.filter (fun d => decide (d ≤ hi)))).testBit
      (n - (lo ^ 2 + 1)) = true ↔ ¬ n.Prime := by
  have hL : ∀ d ∈ PL.filter (fun d => decide (d ≤ hi)), 0 < d := by
    intro d hd
    have := pl_range (List.mem_filter.mp hd).1
    omega
  rw [sieve_testBit _ _ _ _ (by omega) hL, show lo ^ 2 + 1 + (n - (lo ^ 2 + 1)) = n by omega]
  constructor
  · rintro ⟨d, hd, hdv⟩ hp
    rw [List.mem_filter, decide_eq_true_eq] at hd
    have hr := pl_range hd.1
    rcases (Nat.dvd_prime hp).mp hdv with h3 | h3 <;> omega
  · intro hnp
    have hn0 : 0 < n := by omega
    have hn' : n ≠ 1 := by
      rintro rfl
      have hlo0 : lo ^ 2 = 0 := by omega
      have hhi0 : hi = 0 := by omega
      subst hhi0
      norm_num at hn2
    have hpp := Nat.minFac_prime hn'
    have hsq := Nat.minFac_sq_le_self hn0 hnp
    have hle : n.minFac ≤ hi := by
      by_contra hc
      rw [not_le] at hc
      have := Nat.pow_lt_pow_left hc (by norm_num : (2 : ℕ) ≠ 0)
      omega
    exact ⟨n.minFac, List.mem_filter.mpr ⟨pl_complete hpp (by omega), by simpa using hle⟩,
      Nat.minFac_dvd n⟩

/-- Sorted endpoints. Each entry packs a 26-bit endpoint, a 20-bit prime count
relative to 4600², and a flag indicating that the endpoint itself is prime.
The entire table is checked against the sieve. -/
def events : List ℕ :=
  [0x428229746c8082de52dfbe410166a5ad4801fa314b362903e2c296238807a2652bb5840f016a5648001d7394aa4a1039d729500880717f5296fa40dedaa51bc801b5414a133903590293ddc80690d5272a440cd8ea4d3200192a94981f10313e292bb4806046524e5640bc5aa48a88016ff948f0c902cf1a919908057b8522a1040ab20a44200014dd5485fc1028aca90770804f565205d2409a62a3f988012c5147ced90246fa8f5548046b951e19c4088f2a3b120010919473e110200a28e33c803df351bd6e4077bea368c840e8ad46b49b01cd8a8d5ad20379b51a251006afaa3329080cd2d4641000189128c39c202ef6517e310059b8a2ea5480ab1545b09001447a8b18f20267a515a190048c8a2a2288088e94520400100f289f86201df951360900378aa25a0c80662d44901000bae288d8120152651120100261ca212008043c944000000768a87b80200cc150ee01001558a1ca0480223543701000331a8698320045350ca09000436a1821880000142e040,
   0x86c7aa952f210b45552124021228aa2fd4841b69543ac4082532a82bc21029054fc400200b6a9e61083f8a153a74407dfeaa704d20f9d554d76401ef66a99c5c83d6255313e4079b52a5de220f13e54b29001de64a952b883b44d5280a4075702a4b7b20e8ad548dc401cd06a9092483919551ed840711a2a391830e20154716441c00aa8d200037775517f4106dd3aa2b5080d992544d7241aed6a8888803554550ec59069a02a18f480d1215428bc419e16a83f2003330950599106549aa069c80c85854040e418c56a7f5c8030fdd4fc6e9060dfa9f44880bf9d53df68417aeca7ac8002ed494f346105c9b29e1f880b71353baca4169a6a7634802ca1d4ea1f90582ca9cfac80ae1f5396344157dea71a2002a7614e0fb1053d3a9bd6480a5835371a6414696a6d1080284ad4d7d8904f7da9ab20809cd1534d20413566a688000261cd4ceb8104b272998e08094375328a2412420a63f08023f8d4c5999046d72986a4808b7953042c4112d2a5f620021cd94bc7d1,
   0xccfdabbe7f2197c95773a4032b22aed494864d4d5d83c40c8922babcc218ee1574e40031960ae89d08629f95cee440c423ab991d21860e5728e4030772ae3f1c8606115c58e40bfadab8672217d2d57039002f5f6adf47885e3715bc3a40bb592b73cb21747d56de4402e4aeada9e485c07d5b2e840b6f6ab6128216bb456b90002d2f4ad5f60859d3d5a99840b28d2b4e892162de5693c402c122ad14ec85796d5a04a40ae182b3bee2159f0566e9002af80acca888556c1596fe40a9c6ab2957215138564964029e1aac803485336d58db440a5562b16c4214869562440028c98ac35f08510195846c40a0eb2b0435213f9055ff24027abaabebbc84eca157b26409c78aaf1aa2136bf55da1002691aaba19884c9a1571e24098102adf23212dff55b504025798ab578484a679568a04093baaacca021254b559000024654ab0d808483e555f60408f682aba21211c97556b040234e6aac38c84611d55622408b0baaa7a62113f555461002238aaa79a8843e9154ce64,
   0x112f72ce7120223a459c4aa4442b6b37662087ca566c6e110e7a2cd420021ab9599ec844312eb32aa2085955662f6910a042cc1320211be5978ee441f1eb2def2083509659811105872cae480208d259531c440d34b293520811b56500d9101242c9b6202002d592d5243fbc2b247c207eead6469c10fca92c888001f72259079043e9f4b1fc4207cae163d2c90f8402c75a201ee3358e1d643d7fab1b0d207a719633bf10f3b82c62c801e53158bc2443c5deb165720782e162a5390ef402c4ff201dc5558967a43b418b11a22075fc9620ea10eada2c3d2001d39b5870d843a2e6b0cee2073c896178290e66a2c2a5201ca9f584b3e4390c2b083b20718a560e1d10e2052c178801c1c75825ac437f26b0389206f5ad604b990dda8ac04c201b909580022436db6afed8206d2715fb5810d9332bf20001b03357daa0435be8afa28246af715f21af0d5dd2be3f121a96057be84034e48af6a4c8693e95eaf240d1642bd13621a08d579910033ccaaf1f688670bd5e1964,
   0x15519ae005422a7e45bf711054b4ab7daf48a8e196f8f90150a42ded27229efd5bd0b9053978b78e488a69a96ef64014c1a2dd9fe2295e95baa6925285cb745e48a4eb56e8359148bd2dcba2028f225b8db24519a6b708420a2a356dea4114427adb8800286145b6770650920b6c1dd8a0fa16d7784140d7adaa29227f6d5b4ac404fa4eb6826c89ebbd6cdea413c482d970e22764e5b249004e7fab6360889c71d6c45e4137bdad83f7226d3f5afe6404d638b5e9b489a3856bad44133612d70e42264695ad84024c590b5a25b8988b96b3ae112ff7ad6298825dc45abbaa44b6f0b564480964dd6aa27912b7cad4f8c8254b95a959444a4f8b518204943656a1335128262d4146224e135a79090497d4b4df0c8926b5699810123b8ad2e412245405a53012486feb4977f890bed692601120542d2000023e645a3680447862b45a0208e80d688e0911bdc2d0d020235795a108644668eb40e1208c3b567f6311176cacfa08022c9959ea944454b6b3c23208a0ad675e79,
   0x18b9baee7a82314ff5dc5a12626f8bb7e828c4aad76efc9988712eda1a6310695db244261c8abb51af8c38d576a259185edaecf748309935d953c460e8abb17200c14297607911815d2ebc1c8300775d6e8e45fc4cbac9c80bef41756ce997daeaeac9ff2fa085d5360c5f328baa3224bdeb175242b17bb52ea3f422f5305d3e4025e7e4ba71518bcbdd74d26117859ae957882ee6f5d214a45d84cba2f480ba7697437f9173c7ae822c82e5465cfab445c610b9e2200b82f1739db116f39ae6ee482dc315cd42645b3dab995084b61fd7310b996bddae607da2d7b45cc0e265ad78b979958b55ad72dd0496a482e59db32d3805caf43c5a640b95b408b43717290001673c2e4d3022cc335c90c1059400b90e448b1ec971f610162ba2e39f332c5165c7238458636b8d4920b03417182b195fd1ae2de7a2be8a5c57100578b2b89ae88ae839710f6415be02e1d1f22b5965c30a405667eb84e14cacc6d709a0b9590fae114722b0e95c1d71055d42b827b08ab125702900,
   0x1ba66afaf081374ad5f5d8646e524bea8988dc1817d2a249b7f3afa452636df85f40c646d742be6e084dacf17cd5a19b4ea2f97d2a369475f2d4266d286be5a5b8d9c397c8e041b2652f8ce03363d95f15b846c4e8be20004d87117c32db1b028af8320235e075efc8106b77ebde5848d65fd7ba4109ac98af73cd73580a5ee2c3c6ae56bdbe8ccd57e57b68ad1aa74af6ac49353875ed02046a4fabd97988d41217b08401a7032f5c2a234bd55eae99069318bd49bccd201d7a7a399a3f2af4f08e347485e9b24268ca6bd2dd1cd14897a474b1a286af48b52342c65e87b12684eabd0c8f8d019979f7e119f082f3a20033bd85e6a8846730ebcc1a20cdd79795c6999abf2f27906335025e4d64266718bc8e05cccb15790f451995daf21d733327c5e429ac660d0bc73f20cb8a578c11199635af148ee32bc05e26902656e0bc4a4d8ca5a578737119388af09948324c15e0976464510bbff880c816577d84918efaaef630831bb45de2b0663612bbbfe38c65f5776400,
   0x1db92b03d0b33b609607554676be6c0e9dfced73581d1111da71b0382213b4d4607003e76778c0d6738eca1d8199c99d8afb030bf73b11c60604e476070c0b9424ec0b58171d79d77ab02bb5e3ade46052d0475740c092000ea5cd80fcc19d39eb01ad9a3a72e6035610749dcc05724ce8ff9809e459d1a230122aa3a2b46021c4274318c03995ce8529806e0f1d03a300bfb239e1b600e2927388ac00c488e6f418011719cde830022df39aac5fff41673544bffe40ce692d7ff71d1ccba2ffd480397505ff0c4672c56bfd7ad8e54617f9be49c9dcaff06c2392d85fdd2e6722cebfadac8e42697f4d909c78e2fe6a1f38f185fcd31c71c5ebf9334ce38bd7f26679c70e2fe49ff38c745fc25ac717a0bf7fa24e2a857eeb151c4c62fdb043388335fb04a470e66bf58804e1ccd7eb0fb9c3532fd4eaa384e35fa27867063ebf362d8e0a4d7e62c41c01aafc775237df45f852426f92abefe508def057ded791bcc42fb8cc93794e5f709de6f0e2bed99f8ddcc97d9f51,
   0xa04a1b0ebf7e4082461d310080b58c39258d0122d8710b1201b0b0dfa484011b61b566680236c36ac7cfffc586c1b51ff65b0d5c213fd8061a5aa67fa74c349478ff1f98686899fde330cf2ff3fb97619d7ae7f6bcc3394d8fe8b9865f041fbe330c6f033f677618824c7eaf4c308004fd05585f70b1f99b30bd1033f216617528c7e1d2c2e0820fba258599891f611b0ae4213ec21615c7fc7d3b4c2a54ccfa4c1853f099f45830a6b9b3e883614ccec7cf2ec291924f9de98520999f33eb0a1e963e55a613eec47c626c26a200f830d84acd11ef30b090ac93dd22611c2f47b7fac22efccf6d858453e91ecccb086d203d75c6103ca67aeacc207578f545983e7c41e96930780c23d09060e640079c72c1b8d0cf38b98370f71e5ee30694883c97c60c8ba67907ac1863ecf1eb583028f1e3a1305f7203c50760b50e678a0ec16a1b8f0b2982ace49e163b05597e3c06c60a164677de0c136598ef889825e401dde13046de33bbc1608db9e773d4c10bb08ee5ad820fa4,
   0x225da31795b344a8262edb26894dcc5dae09125398ba310a24a331744974472362df9a488dd8c5bda4d114e98b5e952224bb16a7094437262cfda6886d4c59f379109718b2bc122001316080043d9f62b7104876b6c55a4250ed3d8ab383a1d97315630b43aa562aa18e873fec54ed8d0e6c18a989ba1cb2b1525df4394562a439487210c5466490db1d8a651021a2d3147ab24320b628569286406c50a93d0c40d8a05ad217d9313dbe342e22627513485a8ec4e32050b03989b23d21579b133d2342adf62675be85310c4c38b90a2558976e4213233129e72423f06249e42847dcc493b5d08df5891fffa1165312275e4219a623ffa6840cec475e6907cd988d844a0eeab1180f741d76622ea94839acc45850906a8988890020c25b10c2c3417fb621701c82bd4c41ce2104e35881229a09bdb10217f4115d61fb01c82286c3f5485044c187e98fa081e30fb3f740fe061f501681fb2c3e9d9903b6587c2f9a0718b0f6e4f40d8161eaa148194cc3cdb2102a0d8773d1,
   0x24ea2322808149cd1644e2be93860c8968d926bd191183124c4cb21e049497616436fce92eacc86db3d2599990cb5b24b173219032493d96428042924d4c84390924679907809247b0320a00948d7c640bc0491a16c81400d22f7d9013f9a45e9320265a48aa4640000091082c7ec00d21a2d8fbad1a430c31f63ba485fa63ec01090752c7c404d20ea58f8807a4141b1ee73a4815663d80408fe1cc79c0cd1fc058f373723e5731e204847a6063ba0c48f022c7602011d6998e9851a39edb1cf4c7473a3639da148e686c7383211c42d8e4879a386ab1c8b3e46ea863882428dd4cc7103f91b0fd8df8a9234fbb1ba1894698463721fe8d1b6c6de3b919e958da8e1a332eb1b26964655163604008c604c6ac90d187618d46632304d31a628845e4563425a48b7f2c670c8516ad98ccb4b22cd5b1973724575b63247928ac32c63e519153d58c6a11a29e3318abbe4528e63109028a51cc6211dd144bd8c2a912281eb1834e244dfd62fca928998ec5ee8cd131818bd643,
   0xa6ecd32b0ae64dd1b655f3269ba34cabe57d373e5957ab126d6432aa9094d9e265511149b0baca9620d36175952c3fa6bb532a377f4d71165459449ac02ca820053510194e6af269c9329b7834d2106530ad49a27cca59c25344e194b319a688f329631b4cff5652765c99de4ca45a4d33b099487efa66a8b28e1364cc856518c4299864ca2eed932871943ad9a6472b284d7b4c8c565093bc98f5eca095213158993ea712617c32784814c11064e887c98128c9cd0892f93d9371e4a5f27b26e3bf4be0864db0fe97abec9b00992f04d9349b9a5d79b266b1f4baec64cd41c97380c990c852e21d930d7b25ba4b25f2d34b60164b8ec696b2ec96eaed2d36d92d15d25a6bb25a2894b38c64aeffc964dcc95490d2c98992a865a58a2b2529cb4b12b64a4d0496024c9408052bf55927cffa5772324d98b4ade864970b495b6ec92c7092ad459230c4a551132437c64a8ff64822a494d90c8f04812919991b8792510232320c94a202646414e94172c8bd5a927ea9916851,
   0x2957b33564205288966a2626a4eb8cd3a2ad49d299a7377a9376b34dbb2526296698412a4c52cd307f948f699a3881290b3b34200152032667ed96a4024ccfccbd47ff999f85928f82b33cf0351dc96674a2ca3956ccdf82546ce599a75f28d203332d1351a406665a1ca2fb2ccb708545f61996dff28ac7b328b3351588665147ea28d8cc98ca944cd9991d2428869331e96250e776633102a1a42cc5b1c94302598a3d1a85fb33144cf50ae76623dbca1390cc3db2141d499852f9282863305521503c966052dca0588cc01149401a197d9c4a7fa732f8ae64fe3465ec5849f770cbc48013e5899760a127b8eb2e70894f5e365c90269e994cb88e093d2a5970fe9a7a1e32e11b34f37365be85c9e4aacb73c813bfd596bf39a7794b2d63c34eed565ab2de9dd26cb542793b67d9696e42759c32cdd224e8d165919009cce4cb0ef8d395199609bd2720f32beb494e40f657d04e9c5d0caefd793876995cd59a705432b71b34e07e656d9d49bef0cad2885379819593c5,
   0x2ba5cb3f3c93573e167e3c2eae616cfc0b995c9859f7584ab8eeb3edaae56ff267d3306adf90cfa4bb95b6899f2400ab6d133e47df56c5967c39b4ad664cf7da0d5a9119ee993ab4f8b3dc84a568ec67b4a12acf78cf5ea9d59cb99eb42f2b345b3d53925643167a0442ac60ecf362c9587599e58592afae33c5f4955e2f6786c44aba00cf0378d56e7d9defd92ad48b3bbc8055833676d646aae08ced08d9557a99d8ce42a9c0b3ac873553756758efeaa3f6cea5eb95441d9d3b90aa7e733a4e7354fb86749796a9ea2ce8fbf953a459d12e92a619b39d48954b3b67368d4a938ace60d0d5203d9ca3bd2a3b5b39320154604671fdeca8a46ce3830d50f959c5b212a161b388f8954172670c69ca80d0ce0f94d4ff719c158d29efe337ed2053b9466f37e6a74c2cddc6d94e4fd9ba564a9be03371762536e766df346a6dbacdbe1394d1b19b5440a997c33676a25320766caec6a63c0cd947594bed59b0324a97d633604be52d5266b6a66a5852cd6314d4acd59ab693,
   0xadd7eb48a8d75baf46915044b738cd2200056e719a43ffbadc46b4856ab5b7fe69085dcb6ecad20b80d6d895a402272da7cb47dc095b3c068f64acb6514d1e284d6c535a3b08b2d80f34738215b01068e6b2eb5ffcd1ccb596b721a373192d5bab4694495ab7568d287eb539ed196c9d6a6e1a32bb32d48b34642635a91668c84beb50e2d18b1b969a9da2f840ad2bf345c71e5a46368b3d44b43ded1533256826da28fc52cfbcb44faf359e46689a40eb3bacd130cf96743da25490ace87344a91759b0e688c91cb3558d115d4d66ab1a22b8f2cc1eb440589597f0687f4fcb2bb8d0ecf0d65545a1d1172c9b4b436200591276862086b1fe2d0b98a963aeda15f442c630b426cd358c60684d97eb1536d08c659627b5a10d902c3cbb41c9735875d68383deb0af4d060469614f5a0bbe4ac269b4169fe582dd6824c46b05b4d0497b9601f9a06a40abf57b4097c257e1168105c4af78ed00c5255ee25a01455abd5734009ef57a9e68010c4af2e8cff7ec95dc359fc710,
   0x3047bb531a83608be6a625fcc0d26d4b200581461a94afdb0262b528d1e604156a4eb06c075ed49a05d80d35a92d27b015d35246c76024b6a4723cc0340d488c217fd19a8e8492fe813517e215fbb96a2a75ebf74cd453f497ea55a895d9afc6fb50f01b5f8626a1bb7cbf084d4365217d75da843712f9b835034815f18669fdf4cbe242d3f888d7bed9a7d9bb2f75bb4f8fc85ec5569e7ae4bd418d3bac857a315a7602b2f3d1b4e98d35e79b69d2fbebcca4d39bead79941a7378d2f28034e46895e4e969c890ebc77ad38743978a11a6fa21af0bab4dce965e02f69b4402bbdaad35ca19776d9a6a7e12edafb4cfd895d9e06999404bb218d32ad4d75c2da632bb2eb5834c59215d6386988f86baaf4d30bbfd752f1a60b192ea22b4c06f25d1e66976992ba288d2e714973e31a5b151ae729b4b398e5cd106962100b9572d2af98d72561a545752e43b34a6c485c5e26943466b8b7ad28583970dc1a4e4102e080b4976125be9a6924812b7d0ad2488196f0d5a46901,
   0xb2d65b5e0bef6596f6bbba56cb2bed776e79962e9aee30432b26b5d7303656426bae35cca7a2d7480019458dae66813277135c7a0864c966b84e26c9924d709ab99290dadea10323e935b81336477a6b6e85cc8adad6cb925910edad82673217cb5adb62640846b51102c8032d69e8998f855ad1ad1b1e74b5a0bdf63cc26b40c94c776cd678b258e681accb7b31cb3b598ff3638976b2ea1cc6de2d64f4858d6e9ac89dbb1ad335910be634766b1d4a4c640ed625e258c819ac4b83b18f0b58923e62f9f6b08986c5ce2d605f098b57dabf900b1680357e6b662b076af3e84c511cd5d322589b8dab8b7db130c356fb3a6260d6adf3a4c4724d5a9c8588b3dab474fb10f93566d9a6212b6aca8e6c3e70d583dc987b35ab00e430e37b55af2361c6c6ab5d7ec34ded55b379867d9aaae40b0c4cb552db2617906aa13c4c2a38d52dd2584fddaa46fdb09f5b548c7e612c56a8c964c20b0d50488583c51a9f411306f2353bf9360dbe6a7755cc16d8d4db4258279da99eb5,
   0x355aa368d6216aaee6d18dfcd51eeda20a4da9ab1b41ba335339b682f086a40a6cfb706d44c0d9e864da8949b3cfaf350d3b6788016a1a66cf0feed42bed9df8ada803db3a907b4fbe3673ebe69f2d6ce6904d397cd9b8421a6995b346c9b4c91b666172697f86cc7442d2e06d98687da5a81b30665b4b1a365fe06695886cbcd64d25d8d964d25a4549b2aeff34833b653fe268e176c9d902d1c10d93ab49a2eb1b24c91b45d6364991e689476c88b90d0d94d8fc9cda1635b1e45d3422f3639f21684426c737fed05d4d8db8c9a0755b1a5e9b403336317c267f876c5f112cfb9ad8af5099f47db152a1b3dea36279fb67b456c4cf64cf558d8948019e129b0ff6133aefb61ab88673816c2b0a6ce48ed84b3599c489b08290b37b8b60c92666ec46c163e4cd8b0d817b259ac6db01a99334f03600ba3668896bfbc7cccee0d7ee201993cdafb2b13314035f12496605a6bd9274cc026d7afcc99765daf3610b2e2f35e41e365c1f6bc723ecb820d78d99996cd1af0c89,
   0x37f0a373f8496fe146e7f07edf9b0dcf325dbf209b9df6137ddeb73a4336f9a26e6bd54df268dcd4085be041b9926b37b73372fc136f5a66e5a36cde8fedcaa025bce45b94559378f437254026ef7d6e40000dd9fedc6b009baa45b8ac04b74b1b712d7a6e8246e20826dd040dc40f79b96c1b85810b71be37066a66e3336e0b864dc180dc02121b7945b7da31b6e8236f8a326dbd86dec100db30edbc3289b5c75b75c64b6ab0b6e7f626d4a76dcc9e4da462db84485b4799b702eb367ec36dbd536cf846db617ed9d3adb64419b35c5b6b4c4b66b836d69666cb096da2b84d9110db30805b2221b660efb6442b6cc1366c6166d8dc86d8b8edb190edb138db62231361d636c1a896c1c06d7af74d8292daf1b49afbc9b5b99035e37b6b1f736bb286d5e7eed747edab4c39ae7fdb565e4b5c1b36a8d3a6b7986d4f044d6a42da89205ad43db5113fb59fdb69fd526b2b96d3a1c4d6076da5f525abb81b4a80fb5768b694e766adc26d25366d590cda3feadab0adb47a29,
   0xba55f37e45d674a146fc5d64e8f16df76885d1e2dbeecff3a27bb7d8592742886fa6212e827edf41a19d0025be6e41b9ff0b7cd69f73e9d6f95dece7b02df22005cf571be415bb9e2837c5dbb73c206f8aecee77d4df1412dcef75be275739d8db7c3382738b06f7be10e6cc2dee2a4dcd441bdaf83399f337b3621733e66f66bfee6532dec290dcc845bd7bfd398abb7ae1b272eeb6f51a92e5ba6de9977dcb619bd2e23b965237a3e6a72c7b6f471c6e5652de82c4dcac8dbd052f39511379e480727ab6f32046e4f56de6407dc9831bcac913929bb793bc97234b6f1ef8ce45a2de39dcdc8515bc59b739033b78932071de26f07da4e36e2ddfaa25c6af1bbe90338c84b779643719086ef2c1ce2d06ddd0801c5075bb76e1b8985b76ca87712fc6ed8ec6e2576ddaf899c46b5bb4cc4b8826b76689e70f506ec8aa6e1b3edd82ef9c334dbaf8903852c3759cf2707ed6ea9192e0e92dd4cd49c15ddba7a51b8212b74c6f2702ff6e94100e0110dd1318dc01f9ba25b7,
   0x3cdacb891e48798d97119266f2ef4e2264ade5ca1c4473d3cb2e3887421795ac710b79cf27f6e207c4de4649c3e7453c8b7387ca097911570f7b0cf1dfce1dd409e31f5c39000bc59b386f54278a0170d9606f104ce1a3259e1e15c33b04bc3213864afb785f670c7fecf0a32e188449e0aadc2e610bc0b1385a19a7803b70aee66efdece1531fddf7c5c2953f3bedeb85224977d5670a29e6ef9fce142789decc9c266b13bc5e3847881777817089a64eeca6e108e89dcf41c1e764bb958b83a8b677150706f3e6ee018e0d378ddbf25c1a2d73b770b83252076c64705a0a6ed5bce0a6959da805c13dc4bb5003827b7f7688770490beed0f4e091d2dda1b5c122cbbb3fe382374e7677f7044d86ecb72e0794a9d9499c0e900bb1d93819c0a762cc702fa86ec596e05f379d8171c094443aef2380d3d375c447012faceb716e01fc81d6419c015393ab4437fd5c8753ee6ff0246ea4e2dfd360dd4845bf9f5f3a8c037f2c8074f0c6fdafc6e9b6cdfab559d3235bf41a4,
   0xbf88039491327f02a728e900fdb60e507b8dfb6adca0ec73f590393c9487e89c726e764fcc32e4c7881f8e5dc96449bf127b929d8e7e0ff724e612fbf98e491b59f7a99c90ec1bee98b91ecbe7dc107239000fb2e6e45ca0df6035c8a1233eb80b911d087d4777218f26fa5b2e423579f4855c839103e7cbb901cb37ce4671fe3f6f9b74e3f7e69f3409c7e3a4be68038fc6c77ccdb71f83aef98fce3ed979f29ddc7b8f13e3f838f1c807c55971d8e44f85b2e39c725f0645c7227d3e02fb8e1c727bdeb71b8e42f7abee36ce79eedc9c6b8e9bdd1738d450b7b98671a59ccf7204e347225ede79c67599bdb74b8cd2627b6947198e84f6846e31c805eceadc631153d8df38c1cc37b004717bf6cf5ebce2f1e21eb3ddc5b929bd566b8b28367aa727163a40f4fb0e2b1fcde9f49c563a7bd2bab8a756a7a55f714e592f482ce292069e8b55c50ed1bd14f38a16d37a187713e4b6f41ece277c89e8151c4e440bcf833899a5279dd5712e6c6f3ba6e25ccede7705c4b847,
   0x4201ab9f308083dc673db4c50768ee7a11260e7a5cf2acf41c6239e2e33838c473c5c5d06c9ae7760820cecdcec109c19d939d81df8326873aae0d0625ce74b0220babdce6b014161439c800182a6573886ff05496e71011a0a6b1ce1501c14c1b9c251e8271c737a81304e36e6f4f9e09781cdd46741250b9b7e1382453736e6bf0447ce6cac9a0887dcd9410c10fa39b213f821f3736426503f46e6b48ca074b1cd3e24c0df1b9a504a81aaa7344cc703228e67c41a0607dcce84040ac9b997aa3814607329f67026b0e64b49a04c65cc9264c0977b991f7e810957319de501c44e61e4860339dcc26ad405db398235380b9b7303e5f013c4e5f982a0248dcbe6c44034fb9777c28041472e4403005b8e5bdb2e00b59cb7af3400d1b96cc438019b72d969f00096e5a72c9ffd05cb3b443fe5eb9620d37fcab72c3bfeff688e57cab9fe871cae590bfcef395c31f7f8df72b408cfef52e55d5cdfde89caba0fbfba1395684f7f65272a9504fea30e547f21fcab5ca6511,
   0x4484a3a9fc8188f48753a22f11e46ea72ece23c79d4e531447043a9a5e288b877529e9311474ea4886a22439d47c59c43a73a8bc0e8868f751444310b94ea21e3e214c5d43a1544204ba84b93883e27508d6510328e9fd42620625d3f9f3c40693a7dbff880b974fb21710080e9f24ca1fbf5d3cf4143e2c3a7480187b0f74e39070f5fee9c696e1e825d37d9d43ce2ba6f183879c574de2ff0f0eee9b163e1dda9d34f2943ba9ba69b08874c574c89270e574e98019a1c901d2f710437d63a597b286d2174a82910d53ae93ab8e1a975d2712fc34a93a4bf5b8684e7493c550d014e92520619b61d234a1432d1ba43e2286313747cf930c60ce8f971a18211d1c8b9c2f9e3a3646685df774676410b6eae8b934e16cfdd16ea7c2d703a2d07e859087451d130af78e898cee15c6dd1268342b3f3a2384285400743c4010a2fae862f0a13c09d09ac442651ba0df5384ca3741be9f096cce82d0da128b9d04490423eaba032f28454273fb99308872e7ee29a10b09cfc351,
   0x46ca0bb3d3338d91a7679c9f1b21cecf32ae35f21d9d00d46b6dbb37c218d5dc766ae951a8deecc944a347a1d96704c68543b2a27f8d0a5765442519eaeec9dc0a33341d91000c658a3b1e6368ca47763920518fb8ec5c82631a0dd8a213462b33b11b128c2e276188431838aec27bea301a9d83699c5f8fbb041af8beda7606ea517bc0ec059262f491d7fdff45daebafbf638b9a575f02bd171d8ebda2062de65d79d3145b323af11a38b62c75e161d167acebaeb222c54dd731f9c589dbae611e8aeba75c1a4315b02eb786de2b4edd6ebef456153adb6538aadb75b146f155aaeb625fe2aae5d6c2b7c551bbad73b78a9bf75aca3f1533eeb57e3a2a679d6afc4c53e7bad20368a72275a118714e2eeb41dbe292f9d65bc14524c3acb2018a2c1758e6ad1443eeb16d0e28339d617f1c500fbac18ae89f8a7580911139f0eaeb74e273d5d5d66fc4d953ab6c1a89a88756ae4113016eac01ce25e01d576d744ac4baaa9c989589755537f12800ea9d49a24c41d52991,
   0x493cc3be66219266077c792d24a2cef83a4e49095def745c91db3bde1929228577b6e1324250ef61fea48001deafc148ec3bbd080191d22779f3fd235eeef2c20e466f9de421948c3cbbc5909917007784f9d22b9cef0064e4528dddeac1c8a29bbbcb6e913697775443226d0eeea7fa4433ddda959c8827bbb42de90e49775f6912173eeea8f8e42bfddd46f7484833ba4c81907707742a7520d10ee7d48e4160ddce8294820c3b99dc990262772c3dd2031aee519ce40049dc89c1c7ffcbb9105e8fef9771de411f8e8ee25f4e3f04ddc4557c7dd23b87bf78fb36770d7ad1f3e2ee102223dd81dbf4a1c7baebb7e90e8f4e076f24031e6d4edd766a3c9b9db9d61477fd3b6e3888ed7e76d18a71d846ed9818a3ab9ddb1a90c75573b62e168e84f76bbbe71cf68ed7262e397a1dac5c3472e33b586c98e47276ab5471c722ed4eece38dddda9c4f4719e3b52fa38e33976a5e7d1c17ced3620237941da40b1c6e643b44d0f8dc7e76886e51b776ed0a926369bdd9fd35,
   0xcb875bc8531e96e8d79000032d9cef1f0f4a5b04de3d401cb5973c786a69699178ea0132d068f1c8dee5a07de38fddcb3e9bc71666966fe78df0252c8d8f1a808658c39e33a074b0e4bc648339603178c20152be8af17c12657a59e2ec0fcae863c5a4d395ce778b3d2d2b96cf16618a568dde2a040cad07bc53b37958b578a187d2af52f13a28e55dfde271dfcaaf03c4abc69551378921912a52cf10e3ce54539e206594a805bc3e12194ea378761cf29d2ef0ebd3a535f5e1c4a9ca59c3c33e0e94ad378663132907cf0b681a520ede16ce1ca40fbc2d6ee945ac785040128676f08a90e50cc9e114a7ca0eabc1fa6f94167783d4ed28168f074a224f891e0bd6949dd2bc1232193a5b781ee3d27250f032dce4e239e05c57c9bf4bc09f83937a77812c4d26d5cf01cf264d4dde0209349a133c01c23932e777fe097264c6eff718a4c6c5dfe240c98a8bbfb85f92f5077ee69525e46efdb38a4b2a5df8aa4c9586bbedd4b92a4a77d881d25434efaf6ce4a35ddf48c9,
   0xce4b1bd43d839c8e27a8586d39046f50464e71fb5ea0507ce3d6bd401be9c5607a7721338aa6f4edc1a70b19e9b0414e026bd308019bf027a5b77d37b4ef4abe0e6f049e93bd74dd8b3d257099ba4c7a47507373aaf48a9da6e24de8ff49cdc49bd1fe8f9b74c7a3a49536c06f4698866d299e8bb4f4d9c03d14db39b3707a295f536218f43d5266bd61e85dcf4d740bd09ce39ad287a0dfa5357baf4112066af0de8205b4d4afbcfec229a6c179f279334a6af3d7b5a690c1e79db94d0cf3cee32099f0b79d15a733e16f3a2b3e67749e72f2bccedb3ce59fa99c8c79c6511333fef37690e6661de6e47fccc583cdadca9977079b0401329e8f34a70a649c1e668c4cc841bcc90b298fd6798f2a731f74f31d51a63509e610904c5513cbc8f398a1b7976eb7312acf2e712a62021e5b8644c2bf3cb18a2982ea795810130084f29a18e5fb6de519c74bee5bca104997dcb794204d2f680f26e0ca5e291e4b010cbc50bc95f9e9761f79210252e728f22c0225c441e42c01,
   0x50fb8bdfdd32a1cde7bf0841434baf7cac4a85e71ef690450a8a3de7903a150a7bcef5d424d8f788006841f1eeedb7d08283ddd5f2a0fea7bb8e0541ac2f75b82682b99ee8cc1505633dd1513a0ac57ba2a0741582f7452be825b9ee727dd04b2bdce3c3a08d67b99f4d41086f72f08681a9dee4371d034c3dc853ea059c7b8c66540622f7029228021dedd8b14fef13db58819fde27b6b0ed3f6b0f6bfe8e7e845ed6997cfcc2bdac1be9f8c17b54d913ec62f6937ca7cea9ecfa904f885bd99c529ee647b287133d94cf64178a7af65ec7561cf5e83d8e9cf9ea0e7b15af53d286f6248067a009ec32b1cf4003d8654a9e6b97b072853c844f5f822678b11ebda134f0ba3d787d39e1737af0edf3c27af5e013a77c1deb9790ceede3d7028b9dd0c7add40d3b8f6f5b59ca767d9eb3ee4cecfb3d67dbf9d8837ac954d3aef0f58948e75b35eb07974ea733d5cc819d4c87ab916d3a4d4f55cf8e743fdeaa2254e7e6bd51b499ce317a9ca4539a48f530aca72a79ea3510,
   0xd3ea83ec922ea7c537d8dc474f42afb079ba9e72df60a40d3ce53ec145fa79bd7d823ed4ee5afaeeb8e9d759f5c70753a40beb6148a71eb7d60f674e096fab35ca9bd9df55710d37b33eaae17a6e0a7d502af4dc0cfaa01ea9b335f52a4953517be9fb09a68e67d39a774d19cfa727ca99eddf4d0c1d33c03e999fea65237d290034c9aafa4f2da98a65f4774152ffd3e89508a5d587d077274b744f9ff4de96ca1f3f72d52d68be7e221a59777cf67854b0a0f9e22ca956b1f397a4d2a9d3e71ebea531c7cdabc54a122f99f20693d01f327e7526febe62322a4b547cb939149172f95c1ca918d5f28b90521c3be4bdd2a40fb7c8c91347f88f90df2a8f9f5f205a151df73e3b201a3a4b7c6f395472baf8d630a8dae5f17fc4d1ab5be2d02aa34257c54ca74643ef89831a8c611f1269051771be1f3f2a2c4b7c335934588af86669e8ac11f0b6fb514e43e141a3a29c87c2833f4508ef842f0e8a075f08323513983e0e880a24987c11ec544414f80d92688759f01813,
   0x56a66bf85ef3ad34c7f05bcf5a538fe0496ab48d1fc0264d686bbf7d6aaacf807ef5545599dafdd4206b32c1fba38bd6574bf7099aaca5d7edecc558f54fda7126b1ea5fb4e13562833f64232ac26d7ebd04358236fd6e83eb03f9fadacdd6024bf59b96abfdd7eb1c2557a80fd4d022aeaddfa6d01d5d333f4cf3bab9667e959cf572bafd2af1aae04dfa400055abdbf42602ab2dd7e798115605efcdc84aab6a5f98c10d56113f2e45baabd97e5b5f755728fcb48daaabf5f95f19554373f26449aa84a7e4bfd75507afc9789ea9f15f92793552dfbf20a63aa5be7e4145f54890fc752aaa8cd5f8d840d50ac3f16e5eaa0a17e2ad4753ea0fc4a5dea7d2df8945554f063f0fcc9a9cbc7e19f9f5395cfc339bea715df8613354dc0bf0a2f2a98e07e0924152cd0fbfbd4aa4f3df7cac4548a0bef3bc3a8ff07de1dbd51d58fbb8802a304df74421544c2bee2e89a89857dc5cfd50dbefb7534aa10c5f6bd90540c93ed2173a7fcf7d9cccd4fdd4fb31f269fba1f663a3,
   0x5902f4029c81b1f0d804db1563b9f009078ec765a011ca3d8df6c0200a6b1b3b803ce936349d007231ec66f600d91d58c4dc018cb3b181a802f4b562c11004c882c4dea006bc9588724007d09b10bb800ef5561c7f0008a0ec3369fffa1bd8668bfff2dab0b917ff9001611ccffdb60ec1e7dff9f9d58329bff1309b063a7fe203d607a8ffae24ec09ddff4407d81363fe86a7b01dc7fce4cf6030cff99abac0515ff2f1057f5abfe03b3afd5c7fbac7d5f832ff6a526beb1dfebd9bd7d623fd7adbafac17faf4df5f56aff5e46ebe6e9feac3d57cb9bfd4ee3af76d7fa117d5edb2ff3d202bd0d9fe4d11d79dc3fc88baaf1a07f87f935e038ff02f3abbbf1fdf2b957631bfb8b21aec0d7f6fd3f5d796fedd8beba9a9fda36b574e53fb30d3ae87c7f6075d5ce58feb5a22b9201fd3e21d719bbfa4f1aae1d67f444035c24afe8256ab7d01fce3e1d6f9d3f9c71eadca07f2db135b45efe4641ab6821fc89a9d6d023f912eead7697f172435ac1efe22f2eb5725fc40cf,
   0xdbd5240ed6deb797181d5d936f041039ff1addb760729d1dba8640e13aeb745381bf1036e5a903715cadc69606ceb15b78340d4249b6dab81a280f6d91d033aeaadb1a20673995b4e540c8c20b673081862256c95102f5822d888205bd81daff640b2dfeb5f7b81640016b9a702b140ad6942053504dad1540a64bfb590581479156af650283c4ed594a04f0475aa7e409b420b5260812b2676a1ff024aacad3ede047f245a68b408a363b4d1681146bf69789021d12ad2a3e042440da41cc07fb8eb47bd80fdb4568a3101e4b26d146203c95f5a148c0737f2b3ffd80dba4167a9701a094acea920313c4d9c86c05f15fb389d80bc5dd66fe9017330ecdf7602e4f759ab14057201b352880ad3ff66a41015a39ecd3ae02b0bb5995c4051742b3026809791365d470121f9ecba420242a9596bf40461d3b2cd880895bf65873010d1aecb0ce02199f59572c040721b2ac380806af6543300fb35eca5da01eb3f59426403ac72b25aa806a3936481900c6ebac8c1a017b91,
   0xde52f419c01fbc90583320df791d3066334ef1fea0cb6d35e3d94196481bc7b2832c8bf78f570658d8ef198e0c9b555e28841908e3bc3348318cb578509062b522eff960c28d9ddfb3418406ebbd6282fec437768f05eba0aeeb020bcd495dc13c173f08bb59382dc70776b1705b88beed54a0b6d65dda0a416ae62bb2ee82d1001760a1058b20eec13e0b1627dd77cc15febfbaec382befed75b550574422eabee0abac9dd52a4155efeba86982a344375051054445ae971e0a5f59dd23dc14906bba35f828d2c5746710518d22e825a0a03f1dcf85c13d3d6b9de782759017368f04d448ee66ba098bef5cc5ac12f5c8b962b82534e7729bf049b22ae4e66091f90dc8f94120546b90fc823c7a571cbf0462222e2f060896a1dc529c10fa22b8927821a40370e39042380ee1b4208416d5c34141076c2b83de8203713707bd0406d9ae04fe07e029dc08fc0fbbcfb7ff481f256f6ffcd03e444edff1e07c69ddbfc740f8686b7ea081eca416f83303c27cedeade076c89,
   0x6136f4265121c24ff84c1c9d84877097d3cb085f612cc6460f6bc253ca3c1d7584a19d58381d093820706b4212593160cbec248462c16f18485091828bb08f30cb046ce11b810e08c2c2369fec0f058462825818d108ae0270318e115b9f604d9c225c03c0965844a29d80e33088000701bf610fe1b60249c21a403c031e842e10d804230852027007fa10a2bfe005842117a6bff67841d8277fbb3082db4aff33a104810dfe4dc2089ffbfabd840962d7f457080d0cafde020fec245fa6ac1f7c62bf22683e41037e43107c7bdafbe1a0f6251df6fb41e8f6ebecd483cd1937d91507975fefae560f1d5d5f52341e0cf2be79f83b62437ce85076924af93aa0eaaa95f11cc1cf989be15b839b6fd7bf2f072770ef7dfe0e4dbfdef3641c74afbddbf838bafd7b9d90710802f690a0df321ded2141be62ebd79a83715137ac6306d727ef582e0dab975ea6fc1b2ed3bd29a835bb557a4a306b4c82f3ea20d3bb9de71d41a4342bcd11834379379561067325af297a0ce011,
   0x643574335201c854b86642759080f0cbd50f20fbe197937e4154432c6d6c814a86531118fd3f0c8ef4f1fa6e191db763df8c31df20c794b86304e78ee090c4bdcb1daca1892e463a01430c922c7144860d9018dd470c03f8f1b53e17f0c7635fd42fb348c695385ead678d16f0bd097b19a82177d10631f842e9d93c63c385d315d8c2ab0b9042317a9a16f241e2eb0c2db58bc5d5b85b69a78bab50b6d26b1703216c40062cb9c2d2b83c596085a515f8b0450b3f50b15b2a166784e2b6542ccee7c56c08599aff8aadb0b27f0b150aa163949628c0c2c1620c4ee4857736789a5b0aded3b1311615aea4624cbc2b00e3c47f7855908d88db90aa9203110fa152411e221dc2a47bec41b4853d793880610a6eeef1009a14dcff61f72c298f73c3d4f852aff5878770a4cc870e9a61479ab61cc6428d6d3c3943851983f86fbf0a2745b0dbbe143d44e1ac74284c62c342f8503c85862db09f08070bf9613c84be17f04278f8ec2eb184ecb858583709c26230a60e1356a9,
   0x67792c417f23cedd9882a06d9d8f110487233a7322062396738e4406721ce59388065f59c8eb100274f3917e20037f670d8c3fac88cdef487e9e859b8a30fbc803366821f4a61e6c21c3e6622cd6f887c6f139adeb0f8dc1b351561eed29668d943d7d21cd05f87a9c9599e1f0f47fcb331561e6164e656843c8fe2cc9a0878cb4598db90f02203310ea1dd5b1e616f43b7cbbcc2d8876f83f9853d0edcbeb306161da72465f6bc3af132cbc3a87528439786b0ea4e7f2eba21d32c565cce43a3713cb93f87453dd96dd10e768272d4961ccf0765a1b4397d02cb192872400195ddd0e30c0f2b6461c49f9e56c643892dfcad7e871227795af70e2439b2b0e61c3304e55474382ec6ca97e870122594d690deb083290361ba799e51ffc374c5fca2a786e400d942d50dbc9272808e1b61bf64f654369562c9c2086c7101932d90d76e8b25aca1abf64e4aa64354fcac93f986a43e7925670d3cd2b245721a6290e47f84349452c8ec7868d0a5918270d02e232258619d761,
   0x6992644aa200d2f798948887a5c3f128557b4b32224f34469510c4988d2d27728925641a498512335cb488562437e468fadc481222d1ca188f6901a341311d5b8b45d9a237ca4e8b0a446ca76d14b888d3765a2445118f8874488a231eff687b7445e092d0ca988b0611a140f114960b41d8222640068264c446a82d02018881a119fe8110ebe4b3f24221a910e7da3c4322d6cf9ed885e9679f3d910bd27b3dc7a214ba4e7ae44426802cf46488473c59e36910772073c1a620d69f]

def entry (i : ℕ) := events.getD (i / 64) 0 >>> (47 * (i % 64))
def edge (i : ℕ) := entry i % 2^26
def num (i : ℕ) := (entry i >>> 26) % 2^20
def flag (i : ℕ) := (entry i).testBit 46
def last : ℕ := 2399

/-- Two indices per input, one for p = kn − 1 and one for n². -/
def pairs : List ℕ :=
  [0x23e23923d20d23b1f623a21a23722a2341fc2301e022f1c922d22622b21f2292152281352272102251d92211b021e1db21d1d621c1d721b1b72191562171fa2161f32141bb2131902122072111f920f1ce20e1c520b20920a1e12082022061f720410d20316f2001d31ff1931fb1e91f81591f51ab1f219f1f11791f01571ee1d01ed14b1ea1dd1e71a01e61e31e418b1df1991de06a1dc1811da1431d81d41d51911d11cc1cf1a61cd0c81ca16c1c81891c714e1c61b51c412d1c31a81c015b,
   0x2bf20c2bc2a72bb2202b72932b628c2b42b02b32432b11692ae2582ad2622aa2a82a91ec2a62892a52952a32812a226d2a12992a015c29d27d29c25d29a24e29827529727b29428729223529111428f27028e19c28d1e828b27e28a28528827628625e2831cb28224627f01c27c22c2791ef2772362741b227324b27211d27126026922e2682482672552662592632222611c225f25725c1b825b19d25a1442561be2541e525123f2501c124f17b24d23c24c2052491aa244223241238240231,
   0x34831e3462b834432a34230d33f33933e25233a2f233831233732c33330233132e32f32232d2de32b30532830632726e32623332431b3212f632024531f2be31d2ee31c29e31a3163192e63182ac31730331424731118e31026f30c30830b29f30a2fd3092d63072ce30427a3012322fe2d22fb2f82f92da2f52962f31f42f12c12ed26a2ea2c72e82e72e52012e42db2e32df2e12cf2e02cb2dc2242d92d82d72b92d32782d124a2cd29b2c92af2c82c22c61eb2c52ba2c41fd2c32a42c01fe,
   0x3ca3b83c93b63c73bb3c63bf3c43403c32fa3c23583c03133bd35d3b93a73b73793b53b43b33ae3b03953af3aa3ab2dd3a839c3a62b23a539f3a33a23a035639d36839b31539937639739239617d3943893932e939037138f2ec38c34738a38238826b3862f038535e38136d38037737f35237c2f737a36a37836237524237235436f33436e36536c33036b2d436934d36733c36633536434936335f36034335c29035b33d3592ca3572f43552e23532bd35132534f33234e34134c32334a336,
   0x44939844842344741d4453d044443544037e43c40b43b3fc4393fe4382ff43740043642b43440243343043142042f3f742e37b42c34b42930f4273f142542442235a4213d641e3e841c40e41a39e4193a94164044153d94123c841038d40f1e240c3f240a3ad4094084063504053614032fc4013de3ff3293fd3a13fa2ab3f53e23f43913f33c53f03e03ed3873ec2b53eb3dd3e93d13e73b13e626c3e538b3e33e13df3c13dc37d3da3703d830e3d73b23d53a43d32653cf3be3ce38e3cc3cb,
   0x4c24be4c14744bf4af4bb4464b949d4b74564b54ad4b34594b24684b13bc4b04a74ae2644ac44f4aa2ef4a94974a848e4a64884a545b4a449b4a24174a149849f43e49c45d49a46c49940749649449346f4912d049043f48f44148c48148a38448945e48616e48541148225347f41447d3d247b47647a40d47739a4724574713e44701d246e45146a33b4693f846741346646346446046241b46141845f2eb45c3ea45a42a4582804553f64543fb45343a45244345041f44e3ef44d44c44b373,
   0x54444254249e53f52f53e53353b3db53951d5375225354955345295324dc53052b52d34552c4f252a4ab5274f45244c95234d85214e452050d51e4f651b51751a44a5184bc5124285104e050e2cc50c4e150b48d5095015084cb5074e95064cd5034fc5024f95004924fe3f94fd47c4fb4654fa4a34f84f34f54ea4ef4734ee4c34ed48b4eb46d4e73ba4e64a04e23834df4dd4de3ee4db4d24d93cd4d74bd4d64264d54c04d34784d147e4d04324cc4794ca42d4c846b4c74804c63004c44b6,
   0x5bf5b75be58d5bd5ba5bb5a35b95b65b85ac5b55ad5b45895b358a5b02845ae5985ab4ba5a85905a55455a458e5a25705a058459f59e59c59159a4ce59957c5974cf59453c5935315924f758f57558c58258b4b85885865855135815365803ac57e57757d51157b56057a47557952e57855b57656757421857250457153d56f4e356e54356c50a56b56a56854056451956351c5624ff56150f55f51555e54c55c5165595465564835554845534da5514e855054954e43d54d50554a4d45484f1,
   0x64561f6445cc6415cf63f5fc63b5a96396376385fd63553863461963255863161162f62b62e61a62c4f06295dc62759d6256086235286215f46205f961e61d61b5b16145d06125e960f57360d60c60a5f06092d56066026055fe6035ed6005665ff5e55fb5545fa5d55f85ea5f65d35f35955f15aa5ec53a5eb5e65e75db5e34ec5e25a15e051f5df5bc5de5d85dd5475d95af5d75255d65cd5d44c55d25835d157f5ce54b5cb5575ca59b5c95265c85c65c75c55c454f5c35695c25965c056d,
   0x6ca66b6c968c6c76b96c56976c469b6c26626c15ee6c066f6be5ef6bc6b46ba6666b66156b565c6b36a46b16986ad65f6ac6726a96426a66796a56026a36286a066069e5f269c65569a69269967b69568f69451469355269168068d68a68b6176886436856746845e468160b67f61367d67067a6076785e867766d67562a67363e67164066e60466c37466a5da66965a6675b266561c6636576615e165e62265d65165964a6584b46566466546306535c165261865060164e55a64b624647636,
   0x74355d74270a74167c73f6f473e73173d6e873c6fc73b6d37396d87366ae73570673366472d71b72a7047297267286af7277247256e172271772171872071271f5f571e6f971c70f7196ec7167147156e47136bd71070b70d6db70c6ff7095417076c87055a670364d70160e7006f16fd6e66fa6b26f86966f76f66f56ee6f36ef6f064f6ed6906eb6896e96bf6e76dc6e55656e36d76e26336e06b86df6dd6de6cd6da6ab6d964c6d66a86d56a16d46686d26836d06c36cf6a26cc6c66cb649,
   0x7b975f7b665b7b57697b374d7b27aa7ae7917ad7947ac63c7a876b7a76f27a679a7a57377a47957a063a79f77a79b76d79879279673879375278f72e78e74478d62d78c78078b78a78978678869f78777178576e78477b78374578176277e6ea77c7787796867777737766827747727706bb76f74076c5a776a72b76871a76770876672c7636d176168e76068775e61675d75c75b61075a7497597557585f77576fe7567307545877536fb75174875073a74e67e74c71174b63d74a746747702,
   0x83a8288388218378258347f88338148327af8318068307b782e80482d73482c82a8296b78277d282674f82482282380882081c81e6a781d7fe81b7e781a7a18197d58187ef8157e88137c080f80980e79c80b7dd8077f08036488027ec8007a27ff7de7fd71d7fa7df7f770e7f57e07f44877f36267f17be7ee7e27ed7907eb7b07e94e57e46b07e369d7e17997db7a37d97c77d86ce7d679d7d47bb7d37c37cf6aa7cd7cb7cc7c17ca7237c87b17c67757c47a97c27657bf77f7bc7b47ba732,
   0x8b98888b78838b689d8b584d8b48118b27648b18908af79e8ad82f8ab7ce8a98618a68588a48668a18538a072f89f83b89e87e89c81f89a7c589785b8968438947f289388b8917d788d88988c7c988a86d8877ea88587a88484f88287f88087887b81687784487580587483f87286887085f86f83986e7e586a8678698408658108647dc8627b886084585d85585c7fb85a82b85983d8577ab8567e685479785281785184985080c84e81284b83684a77d84884684280d84180183e7bd83c676,
   0x9298d992891892492092390392290e91f8cc91d8fc91b8fe91a90c9198be9149079128d69118ea91086390d90590b8c990a8ca9098ce90887990686c9048f89027f69018e29008fb8ff8928fd8e58fa8e68f987c8f78de8f68d08f48e78f38dd8f28f08f18c38ef8ae8ee8d18ec8c48eb7d18e98df8e888e8e48b38e38e18e08d38dc8718db8998da8a58d88768d78aa8d58a38d48ba8d28ac8cf89b8cd8738cb7da8c88c78c684c8c58a88c28a78c18358c07d08bf8b08bd80a8bc8b88bb7f9,
   0x95f95d95e8f595c93a95b88695a91e95991c9589259578819569509559539549389523d495194794f89894e94394d92b94c94094b91394a94594985e94893e94688f9448a294287d9418ed93f7fc93d93193c84793b91593991693786b93692e93592693493393290f93091792f92192d89592c92792a782]

def codes (n : ℕ) :=
  let j := n-5001
  pairs.getD (j / 64) 0 >>> (24 * (j % 64))
def lower (n : ℕ) := codes n % 4096
def upper (n : ℕ) := (codes n >>> 12) % 4096

def marks (lo hi : ℕ) :=
  sieve (hi ^ 2 - lo ^ 2) (lo ^ 2 + 1) (PL.filter (fun d => decide (d ≤ hi)))

def delta (S lo x len : ℕ) :=
  len - pop 14 ((S >>> (x - lo ^ 2)) % 2 ^ len)

/-- Count the primes on a subinterval (x, x + len] of a single sieve. -/
theorem delta_spec {lo hi x len : ℕ} (h2 : 2 * hi ≤ lo ^ 2 + 1) (hhi : hi ≤ 6000)
    (hx : lo ^ 2 ≤ x) (hy : x + len ≤ hi ^ 2) (hlen : len ≤ 2 ^ 14) :
    delta (marks lo hi) lo x len =
      Nat.count (fun i => Nat.Prime (x + 1 + i)) len := by
  let S := marks lo hi
  have hb : (S >>> (x - lo ^ 2)) % 2 ^ len < 2 ^ 2 ^ 14 :=
    lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by norm_num) hlen)
  unfold delta
  rw [pop_spec 14 _ hb]
  have hset : (Finset.range (2 ^ 14)).filter
      (fun i => ((S >>> (x - lo ^ 2)) % 2 ^ len).testBit i = true) =
      (Finset.range len).filter (fun i => ¬ Nat.Prime (x + 1 + i)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Nat.testBit_mod_two_pow,
      Nat.testBit_shiftRight, Bool.and_eq_true, decide_eq_true_eq]
    rw [show x - lo ^ 2 + i = x + 1 + i - (lo ^ 2 + 1) by omega]
    constructor
    · rintro ⟨-, hi1, h⟩
      exact ⟨hi1, (sieve_prime lo hi _ h2 hhi (by omega) (by omega)).mp h⟩
    · rintro ⟨hi1, hnp⟩
      exact ⟨lt_of_lt_of_le hi1 hlen, hi1,
        (sieve_prime lo hi _ h2 hhi (by omega) (by omega)).mpr hnp⟩
  rw [hset, Nat.count_eq_card_filter_range]
  have hsum := Finset.card_filter_add_card_filter_not (s := Finset.range len)
    (fun i => Nat.Prime (x + 1 + i))
  rw [Finset.card_range] at hsum
  omega

def stepOK (S lo hi i : ℕ) : Bool :=
  let x := edge i
  let y := edge (i + 1)
  decide (lo ^ 2 ≤ x) && decide (x < y) && decide (y ≤ hi ^ 2) &&
    decide (y - x ≤ 2 ^ 14) &&
    Nat.beq (num (i + 1)) (num i + delta S lo x (y - x)) &&
    (!flag (i + 1) || !S.testBit (y - (lo ^ 2 + 1)))

def Correct (i : ℕ) :=
  (edge i).primeCounting = Nat.primeCounting (4600^2) + num i ∧
  (flag i = true → (edge i).Prime)

theorem one_step {lo hi i : ℕ} (h2 : 2 * hi ≤ lo ^ 2 + 1) (hhi : hi ≤ 6000)
    (h : stepOK (marks lo hi) lo hi i = true) (hc : Correct i) : Correct (i+1) := by
  simp only [stepOK, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hx, hxy⟩, hy⟩, hlen⟩, he⟩, hp⟩ := h
  have hnum := Nat.eq_of_beq_eq_true he
  rw [delta_spec h2 hhi hx (by omega) hlen] at hnum
  constructor
  · have eq := Nat.count_add Nat.Prime (edge i + 1) (edge (i+1) - edge i)
    rw [show edge i + 1 + (edge (i+1) - edge i) = edge (i+1)+1 by omega] at eq
    change (edge (i+1)).primeCounting = (edge i).primeCounting + _ at eq
    rw [eq, hc.1, hnum, Nat.add_assoc]
  · intro hf
    by_contra hn
    have hh := (sieve_prime lo hi (edge (i+1)) h2 hhi (by omega) hy).mpr hn
    change (marks lo hi).testBit _ = true at hh
    simp [hf, hh] at hp

def batch (f : ℕ → Bool) : ℕ → ℕ → Bool
  | _, 0 => true
  | a, t + 1 => f a && batch f (a + 1) t

theorem batch_spec {f : ℕ → Bool} {a t : ℕ} (h : batch f a t = true) :
    ∀ i, a ≤ i → i < a+t → f i = true := by
  induction t generalizing a with
  | zero => intro i hi hj; omega
  | succ t ih =>
    rw [batch, Bool.and_eq_true] at h
    intro i hi hj
    rcases eq_or_lt_of_le hi with he | hl
    · exact he ▸ h.1
    · exact ih h.2 i hl (by omega)

def upTo (n : ℕ) := ∀ i ≤ n, Correct i

theorem initial : upTo 0 := by
  intro i hi
  obtain rfl : i = 0 := by omega
  constructor
  · rw [show edge 0 = 4600^2 by decide +kernel, show num 0 = 0 by decide +kernel, Nat.add_zero]
  · intro h
    rw [show flag 0 = false by decide +kernel] at h
    contradiction

def verify (lo hi a b : ℕ) :=
  decide (2 * hi ≤ lo ^ 2 + 1) && decide (hi ≤ 6000) &&
    batch (stepOK (marks lo hi) lo hi) a (b-a)

theorem certify (lo hi : ℕ) {a b : ℕ} (ha : upTo a)
    (h : verify lo hi a b = true) : upTo b := by
  rw [verify, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  intro i hi'
  induction i with
  | zero => exact initial 0 le_rfl
  | succ i ih =>
    by_cases hlt : i < a
    · exact ha _ hlt
    · exact one_step h.1.1 h.1.2 (batch_spec h.2 i (by omega) (by omega)) (ih (by omega))

def wit (n : ℕ) : Bool :=
  let i := lower n
  let j := upper n
  let p := edge i
  let r := num j - num i
  decide (i ≤ last) && decide (j ≤ last) && flag i && Nat.beq (edge j) (n^2) &&
    decide (n ≤ p+1) && decide (p+1 < n^2) && decide (n ∣ p+1) &&
    decide (2 ≤ r) && Nat.beq r.minFac r

theorem rank {n p s r : ℕ} (hp : p.Prime) (hr : r.Prime) (hs : s = p.primeCounting + r)
    (hlo : n ≤ p+1) (hhi : p+1 < n^2) (hd : n ∣ p+1) :
    ∃ r : ℕ, r.Prime ∧ r < s ∧
      let p := Nat.nth Nat.Prime (s - r - 1)
      n ≤ p + 1 ∧ p + 1 < n ^ 2 ∧ n ∣ p + 1 := by
  have hh : p.primeCounting = Nat.count Nat.Prime p + 1 :=
    Nat.count_succ_eq_succ_count hp
  refine ⟨r, hr, by omega, ?_⟩
  rw [show s - r - 1 = Nat.count Nat.Prime p by omega, Nat.nth_count hp]
  exact ⟨hlo, hhi, hd⟩

theorem wit_spec (ok : upTo last) {n : ℕ} (h : wit n = true) :
    ∃ r : ℕ, r.Prime ∧ r < Nat.primeCounting (n^2) ∧
      let p := Nat.nth Nat.Prime (Nat.primeCounting (n^2) - r - 1)
      n ≤ p + 1 ∧ p + 1 < n ^ 2 ∧ n ∣ p + 1 := by
  simp only [wit, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hi,hj⟩,hp⟩, heq⟩, hl⟩, hu⟩, hd⟩,hr⟩, hf⟩ := h
  have hrp := Nat.prime_def_minFac.mpr ⟨hr, Nat.eq_of_beq_eq_true hf⟩
  apply rank ((ok _ hi).2 hp) hrp _ hl hu hd
  rw [← Nat.eq_of_beq_eq_true heq, (ok _ hj).1, (ok _ hi).1]
  omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def upto20 : PLift (upTo 20) :=
  ⟨certify 4600 4620 initial (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def upto41 : PLift (upTo 41) :=
  ⟨certify 4620 4640 upto20.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def upto61 : PLift (upTo 61) :=
  ⟨certify 4640 4660 upto41.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def upto81 : PLift (upTo 81) :=
  ⟨certify 4660 4680 upto61.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def upto101 : PLift (upTo 101) :=
  ⟨certify 4680 4700 upto81.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def upto122 : PLift (upTo 122) :=
  ⟨certify 4700 4720 upto101.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def upto142 : PLift (upTo 142) :=
  ⟨certify 4720 4740 upto122.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def upto162 : PLift (upTo 162) :=
  ⟨certify 4740 4760 upto142.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def upto182 : PLift (upTo 182) :=
  ⟨certify 4760 4780 upto162.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def upto203 : PLift (upTo 203) :=
  ⟨certify 4780 4800 upto182.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def upto223 : PLift (upTo 223) :=
  ⟨certify 4800 4820 upto203.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def upto243 : PLift (upTo 243) :=
  ⟨certify 4820 4840 upto223.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def upto263 : PLift (upTo 263) :=
  ⟨certify 4840 4860 upto243.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def upto286 : PLift (upTo 286) :=
  ⟨certify 4860 4880 upto263.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def upto307 : PLift (upTo 307) :=
  ⟨certify 4880 4900 upto286.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def upto330 : PLift (upTo 330) :=
  ⟨certify 4900 4920 upto307.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def upto357 : PLift (upTo 357) :=
  ⟨certify 4920 4940 upto330.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def upto384 : PLift (upTo 384) :=
  ⟨certify 4940 4960 upto357.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def upto414 : PLift (upTo 414) :=
  ⟨certify 4960 4980 upto384.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def upto447 : PLift (upTo 447) :=
  ⟨certify 4980 5000 upto414.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def upto490 : PLift (upTo 490) :=
  ⟨certify 5000 5020 upto447.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def upto530 : PLift (upTo 530) :=
  ⟨certify 5020 5040 upto490.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def upto567 : PLift (upTo 567) :=
  ⟨certify 5040 5060 upto530.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def upto609 : PLift (upTo 609) :=
  ⟨certify 5060 5080 upto567.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def upto653 : PLift (upTo 653) :=
  ⟨certify 5080 5100 upto609.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def upto686 : PLift (upTo 686) :=
  ⟨certify 5100 5120 upto653.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def upto729 : PLift (upTo 729) :=
  ⟨certify 5120 5140 upto686.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def upto778 : PLift (upTo 778) :=
  ⟨certify 5140 5160 upto729.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def upto813 : PLift (upTo 813) :=
  ⟨certify 5160 5180 upto778.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def upto855 : PLift (upTo 855) :=
  ⟨certify 5180 5200 upto813.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def upto896 : PLift (upTo 896) :=
  ⟨certify 5200 5220 upto855.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def upto936 : PLift (upTo 936) :=
  ⟨certify 5220 5240 upto896.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def upto979 : PLift (upTo 979) :=
  ⟨certify 5240 5260 upto936.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def upto1021 : PLift (upTo 1021) :=
  ⟨certify 5260 5280 upto979.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def upto1061 : PLift (upTo 1061) :=
  ⟨certify 5280 5300 upto1021.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def upto1097 : PLift (upTo 1097) :=
  ⟨certify 5300 5320 upto1061.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def upto1134 : PLift (upTo 1134) :=
  ⟨certify 5320 5340 upto1097.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def upto1177 : PLift (upTo 1177) :=
  ⟨certify 5340 5360 upto1134.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def upto1209 : PLift (upTo 1209) :=
  ⟨certify 5360 5380 upto1177.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def upto1247 : PLift (upTo 1247) :=
  ⟨certify 5380 5400 upto1209.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def upto1289 : PLift (upTo 1289) :=
  ⟨certify 5400 5420 upto1247.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def upto1332 : PLift (upTo 1332) :=
  ⟨certify 5420 5440 upto1289.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def upto1374 : PLift (upTo 1374) :=
  ⟨certify 5440 5460 upto1332.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def upto1406 : PLift (upTo 1406) :=
  ⟨certify 5460 5480 upto1374.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def upto1448 : PLift (upTo 1448) :=
  ⟨certify 5480 5500 upto1406.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def upto1482 : PLift (upTo 1482) :=
  ⟨certify 5500 5520 upto1448.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def upto1526 : PLift (upTo 1526) :=
  ⟨certify 5520 5540 upto1482.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def upto1573 : PLift (upTo 1573) :=
  ⟨certify 5540 5560 upto1526.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def upto1616 : PLift (upTo 1616) :=
  ⟨certify 5560 5580 upto1573.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def upto1655 : PLift (upTo 1655) :=
  ⟨certify 5580 5600 upto1616.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def upto1699 : PLift (upTo 1699) :=
  ⟨certify 5600 5620 upto1655.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def upto1738 : PLift (upTo 1738) :=
  ⟨certify 5620 5640 upto1699.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def upto1773 : PLift (upTo 1773) :=
  ⟨certify 5640 5660 upto1738.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def upto1817 : PLift (upTo 1817) :=
  ⟨certify 5660 5680 upto1773.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def upto1854 : PLift (upTo 1854) :=
  ⟨certify 5680 5700 upto1817.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def upto1885 : PLift (upTo 1885) :=
  ⟨certify 5700 5720 upto1854.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def upto1924 : PLift (upTo 1924) :=
  ⟨certify 5720 5740 upto1885.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def upto1960 : PLift (upTo 1960) :=
  ⟨certify 5740 5760 upto1924.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def upto2003 : PLift (upTo 2003) :=
  ⟨certify 5760 5780 upto1960.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def upto2047 : PLift (upTo 2047) :=
  ⟨certify 5780 5800 upto2003.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def upto2087 : PLift (upTo 2087) :=
  ⟨certify 5800 5820 upto2047.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def upto2126 : PLift (upTo 2126) :=
  ⟨certify 5820 5840 upto2087.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def upto2162 : PLift (upTo 2162) :=
  ⟨certify 5840 5860 upto2126.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def upto2206 : PLift (upTo 2206) :=
  ⟨certify 5860 5880 upto2162.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def upto2239 : PLift (upTo 2239) :=
  ⟨certify 5880 5900 upto2206.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def upto2276 : PLift (upTo 2276) :=
  ⟨certify 5900 5920 upto2239.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def upto2308 : PLift (upTo 2308) :=
  ⟨certify 5920 5940 upto2276.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def upto2345 : PLift (upTo 2345) :=
  ⟨certify 5940 5960 upto2308.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def upto2376 : PLift (upTo 2376) :=
  ⟨certify 5960 5980 upto2345.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def upto2399 : PLift (upTo 2399) :=
  ⟨certify 5980 6000 upto2376.down (by decide +kernel)⟩

theorem counts : upTo last := upto2399.down

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem check5001 : batch wit 5001 200 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem check5201 : batch wit 5201 200 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem check5401 : batch wit 5401 200 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem check5601 : batch wit 5601 200 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem check5801 : batch wit 5801 200 = true := by decide +kernel

theorem verified {n : ℕ} (hlo : 5000 < n) (hhi : n ≤ 6000) : wit n = true := by
  by_cases h5001 : n < 5201
  · exact batch_spec check5001 n (by omega) (by omega)
  by_cases h5201 : n < 5401
  · exact batch_spec check5201 n (by omega) (by omega)
  by_cases h5401 : n < 5601
  · exact batch_spec check5401 n (by omega) (by omega)
  by_cases h5601 : n < 5801
  · exact batch_spec check5601 n (by omega) (by omega)
  exact batch_spec check5801 n (by omega) (by omega)

end ReverseIndex

theorem OMA.solution : OMA.R_OeisA238568_conjecture_4_R2_H2_R1.H1 := by
  intro n hlo hhi
  exact ReverseIndex.wit_spec ReverseIndex.counts (ReverseIndex.verified hlo hhi)
