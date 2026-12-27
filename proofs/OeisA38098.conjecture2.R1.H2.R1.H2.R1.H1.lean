import OMAReductions.R_OeisA38098_conjecture2_R1_H2_R1_H2_R1
import Mathlib

/-
The number of primes in (n², (n+1)²] is strictly less than
(2n+1) · 271/5000 for 15647 ≤ n ≤ 16646. Prove this by checking
one integer inequality per interval. As log(n²) < 39/2, the four-term
estimate in H1 is larger.

The sieve machinery through sieve_prime and the use of PLift for the
block checks follow @RGerhardt-Pressmind's A38098 proof, upstream
proofs/OeisA38098.conjecture2.R2.H1.lean (blob 42e591190ee1).
Here we enlarge the divisor list and the bit-count width and compare
each count directly with the rational bound. No prime counts are assumed.
-/

namespace PrimeWindows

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

/-- A list of numbers containing all primes up to `16647`. -/
def PL : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47,
   53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113,
   127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197,
   199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281,
   283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379,
   383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463,
   467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571,
   577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
   661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761,
   769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863,
   877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977,
   983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069,
   1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187,
   1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291,
   1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427,
   1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511,
   1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613,
   1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733,
   1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867,
   1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987,
   1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087,
   2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213,
   2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333,
   2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423,
   2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557,
   2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687,
   2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789,
   2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903,
   2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037,
   3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181,
   3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307,
   3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413,
   3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539,
   3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643,
   3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769,
   3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907,
   3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019,
   4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139,
   4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261,
   4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409,
   4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523,
   4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657,
   4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793,
   4799, 4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889, 4903, 4909, 4919, 4931, 4933, 4937,
   4943, 4951, 4957, 4967, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039,
   5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179,
   5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309, 5323,
   5333, 5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5431, 5437, 5441, 5443,
   5449, 5471, 5477, 5479, 5483, 5501, 5503, 5507, 5519, 5521, 5527, 5531, 5557, 5563, 5569,
   5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693,
   5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827,
   5839, 5843, 5849, 5851, 5857, 5861, 5867, 5869, 5879, 5881, 5897, 5903, 5923, 5927, 5939,
   5953, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091,
   6101, 6113, 6121, 6131, 6133, 6143, 6151, 6163, 6173, 6197, 6199, 6203, 6211, 6217, 6221,
   6229, 6247, 6257, 6263, 6269, 6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337,
   6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473,
   6481, 6491, 6521, 6529, 6547, 6551, 6553, 6563, 6569, 6571, 6577, 6581, 6599, 6607, 6619,
   6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719, 6733, 6737, 6761,
   6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871,
   6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997,
   7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079, 7103, 7109, 7121, 7127, 7129, 7151,
   7159, 7177, 7187, 7193, 7207, 7211, 7213, 7219, 7229, 7237, 7243, 7247, 7253, 7283, 7297,
   7307, 7309, 7321, 7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417, 7433, 7451, 7457, 7459,
   7477, 7481, 7487, 7489, 7499, 7507, 7517, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7561,
   7573, 7577, 7583, 7589, 7591, 7603, 7607, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687,
   7691, 7699, 7703, 7717, 7723, 7727, 7741, 7753, 7757, 7759, 7789, 7793, 7817, 7823, 7829,
   7841, 7853, 7867, 7873, 7877, 7879, 7883, 7901, 7907, 7919, 7927, 7933, 7937, 7949, 7951,
   7963, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8087, 8089, 8093, 8101, 8111,
   8117, 8123, 8147, 8161, 8167, 8171, 8179, 8191, 8209, 8219, 8221, 8231, 8233, 8237, 8243,
   8263, 8269, 8273, 8287, 8291, 8293, 8297, 8311, 8317, 8329, 8353, 8363, 8369, 8377, 8387,
   8389, 8419, 8423, 8429, 8431, 8443, 8447, 8461, 8467, 8501, 8513, 8521, 8527, 8537, 8539,
   8543, 8563, 8573, 8581, 8597, 8599, 8609, 8623, 8627, 8629, 8641, 8647, 8663, 8669, 8677,
   8681, 8689, 8693, 8699, 8707, 8713, 8719, 8731, 8737, 8741, 8747, 8753, 8761, 8779, 8783,
   8803, 8807, 8819, 8821, 8831, 8837, 8839, 8849, 8861, 8863, 8867, 8887, 8893, 8923, 8929,
   8933, 8941, 8951, 8963, 8969, 8971, 8999, 9001, 9007, 9011, 9013, 9029, 9041, 9043, 9049,
   9059, 9067, 9091, 9103, 9109, 9127, 9133, 9137, 9151, 9157, 9161, 9173, 9181, 9187, 9199,
   9203, 9209, 9221, 9227, 9239, 9241, 9257, 9277, 9281, 9283, 9293, 9311, 9319, 9323, 9337,
   9341, 9343, 9349, 9371, 9377, 9391, 9397, 9403, 9413, 9419, 9421, 9431, 9433, 9437, 9439,
   9461, 9463, 9467, 9473, 9479, 9491, 9497, 9511, 9521, 9533, 9539, 9547, 9551, 9587, 9601,
   9613, 9619, 9623, 9629, 9631, 9643, 9649, 9661, 9677, 9679, 9689, 9697, 9719, 9721, 9733,
   9739, 9743, 9749, 9767, 9769, 9781, 9787, 9791, 9803, 9811, 9817, 9829, 9833, 9839, 9851,
   9857, 9859, 9871, 9883, 9887, 9901, 9907, 9923, 9929, 9931, 9941, 9949, 9967, 9973, 10007,
   10009, 10037, 10039, 10061, 10067, 10069, 10079, 10091, 10093, 10099, 10103, 10111, 10133, 10139, 10141,
   10151, 10159, 10163, 10169, 10177, 10181, 10193, 10211, 10223, 10243, 10247, 10253, 10259, 10267, 10271,
   10273, 10289, 10301, 10303, 10313, 10321, 10331, 10333, 10337, 10343, 10357, 10369, 10391, 10399, 10427,
   10429, 10433, 10453, 10457, 10459, 10463, 10477, 10487, 10499, 10501, 10513, 10529, 10531, 10559, 10567,
   10589, 10597, 10601, 10607, 10613, 10627, 10631, 10639, 10651, 10657, 10663, 10667, 10687, 10691, 10709,
   10711, 10723, 10729, 10733, 10739, 10753, 10771, 10781, 10789, 10799, 10831, 10837, 10847, 10853, 10859,
   10861, 10867, 10883, 10889, 10891, 10903, 10909, 10937, 10939, 10949, 10957, 10973, 10979, 10987, 10993,
   11003, 11027, 11047, 11057, 11059, 11069, 11071, 11083, 11087, 11093, 11113, 11117, 11119, 11131, 11149,
   11159, 11161, 11171, 11173, 11177, 11197, 11213, 11239, 11243, 11251, 11257, 11261, 11273, 11279, 11287,
   11299, 11311, 11317, 11321, 11329, 11351, 11353, 11369, 11383, 11393, 11399, 11411, 11423, 11437, 11443,
   11447, 11467, 11471, 11483, 11489, 11491, 11497, 11503, 11519, 11527, 11549, 11551, 11579, 11587, 11593,
   11597, 11617, 11621, 11633, 11657, 11677, 11681, 11689, 11699, 11701, 11717, 11719, 11731, 11743, 11777,
   11779, 11783, 11789, 11801, 11807, 11813, 11821, 11827, 11831, 11833, 11839, 11863, 11867, 11887, 11897,
   11903, 11909, 11923, 11927, 11933, 11939, 11941, 11953, 11959, 11969, 11971, 11981, 11987, 12007, 12011,
   12037, 12041, 12043, 12049, 12071, 12073, 12097, 12101, 12107, 12109, 12113, 12119, 12143, 12149, 12157,
   12161, 12163, 12197, 12203, 12211, 12227, 12239, 12241, 12251, 12253, 12263, 12269, 12277, 12281, 12289,
   12301, 12323, 12329, 12343, 12347, 12373, 12377, 12379, 12391, 12401, 12409, 12413, 12421, 12433, 12437,
   12451, 12457, 12473, 12479, 12487, 12491, 12497, 12503, 12511, 12517, 12527, 12539, 12541, 12547, 12553,
   12569, 12577, 12583, 12589, 12601, 12611, 12613, 12619, 12637, 12641, 12647, 12653, 12659, 12671, 12689,
   12697, 12703, 12713, 12721, 12739, 12743, 12757, 12763, 12781, 12791, 12799, 12809, 12821, 12823, 12829,
   12841, 12853, 12889, 12893, 12899, 12907, 12911, 12917, 12919, 12923, 12941, 12953, 12959, 12967, 12973,
   12979, 12983, 13001, 13003, 13007, 13009, 13033, 13037, 13043, 13049, 13063, 13093, 13099, 13103, 13109,
   13121, 13127, 13147, 13151, 13159, 13163, 13171, 13177, 13183, 13187, 13217, 13219, 13229, 13241, 13249,
   13259, 13267, 13291, 13297, 13309, 13313, 13327, 13331, 13337, 13339, 13367, 13381, 13397, 13399, 13411,
   13417, 13421, 13441, 13451, 13457, 13463, 13469, 13477, 13487, 13499, 13513, 13523, 13537, 13553, 13567,
   13577, 13591, 13597, 13613, 13619, 13627, 13633, 13649, 13669, 13679, 13681, 13687, 13691, 13693, 13697,
   13709, 13711, 13721, 13723, 13729, 13751, 13757, 13759, 13763, 13781, 13789, 13799, 13807, 13829, 13831,
   13841, 13859, 13873, 13877, 13879, 13883, 13901, 13903, 13907, 13913, 13921, 13931, 13933, 13963, 13967,
   13997, 13999, 14009, 14011, 14029, 14033, 14051, 14057, 14071, 14081, 14083, 14087, 14107, 14143, 14149,
   14153, 14159, 14173, 14177, 14197, 14207, 14221, 14243, 14249, 14251, 14281, 14293, 14303, 14321, 14323,
   14327, 14341, 14347, 14369, 14387, 14389, 14401, 14407, 14411, 14419, 14423, 14431, 14437, 14447, 14449,
   14461, 14479, 14489, 14503, 14519, 14533, 14537, 14543, 14549, 14551, 14557, 14561, 14563, 14591, 14593,
   14621, 14627, 14629, 14633, 14639, 14653, 14657, 14669, 14683, 14699, 14713, 14717, 14723, 14731, 14737,
   14741, 14747, 14753, 14759, 14767, 14771, 14779, 14783, 14797, 14813, 14821, 14827, 14831, 14843, 14851,
   14867, 14869, 14879, 14887, 14891, 14897, 14923, 14929, 14939, 14947, 14951, 14957, 14969, 14983, 15013,
   15017, 15031, 15053, 15061, 15073, 15077, 15083, 15091, 15101, 15107, 15121, 15131, 15137, 15139, 15149,
   15161, 15173, 15187, 15193, 15199, 15217, 15227, 15233, 15241, 15259, 15263, 15269, 15271, 15277, 15287,
   15289, 15299, 15307, 15313, 15319, 15329, 15331, 15349, 15359, 15361, 15373, 15377, 15383, 15391, 15401,
   15413, 15427, 15439, 15443, 15451, 15461, 15467, 15473, 15493, 15497, 15511, 15527, 15541, 15551, 15559,
   15569, 15581, 15583, 15601, 15607, 15619, 15629, 15641, 15643, 15647, 15649, 15661, 15667, 15671, 15679,
   15683, 15727, 15731, 15733, 15737, 15739, 15749, 15761, 15767, 15773, 15787, 15791, 15797, 15803, 15809,
   15817, 15823, 15859, 15877, 15881, 15887, 15889, 15901, 15907, 15913, 15919, 15923, 15937, 15959, 15971,
   15973, 15991, 16001, 16007, 16033, 16057, 16061, 16063, 16067, 16069, 16073, 16087, 16091, 16097, 16103,
   16111, 16127, 16139, 16141, 16183, 16187, 16189, 16193, 16217, 16223, 16229, 16231, 16249, 16253, 16267,
   16273, 16301, 16319, 16333, 16339, 16349, 16361, 16363, 16369, 16381, 16411, 16417, 16421, 16427, 16433,
   16447, 16451, 16453, 16477, 16481, 16487, 16493, 16519, 16529, 16547, 16553, 16561, 16567, 16573, 16603,
   16607, 16619, 16631, 16633]

/-- The list `PL` consists of numbers between `2` and `16647` and contains every prime up to `16647`
(a number that is not in the list has a divisor `e ≥ 2` with `e * e ≤ n`). -/
def plOK : Bool :=
  PL.all (fun d => decide (2 ≤ d) && decide (d ≤ 16647)) &&
  (List.range 16646).all (fun t =>
    (PL.foldl (fun acc p => acc ||| 1 <<< p) 0).testBit (t + 2) ||
    (PL.take 32).any (fun e => Nat.ble (e * e) (t + 2) && Nat.beq ((t + 2) % e) 0))

theorem plOK_true : plOK = true := by decide +kernel

theorem pl_range {d : ℕ} (hd : d ∈ PL) : 2 ≤ d ∧ d ≤ 16647 := by
  have h := plOK_true
  unfold plOK at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  have h1 := h.1 d hd
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h1
  exact h1

theorem pl_complete {p : ℕ} (hp : p.Prime) (hle : p ≤ 16647) : p ∈ PL := by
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
theorem sieve_prime (lo hi n : ℕ) (h2 : 2 * hi ≤ lo ^ 2 + 1) (hhi : hi ≤ 16647)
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

def marks (lo hi : ℕ) :=
  sieve (hi ^ 2 - lo ^ 2) (lo ^ 2 + 1) (PL.filter (fun d => decide (d ≤ hi)))

def delta (S lo x len : ℕ) :=
  len - pop 16 ((S >>> (x - lo ^ 2)) % 2 ^ len)

/-- Count the primes on a subinterval (x, x + len] of a single sieve. -/
theorem delta_spec {lo hi x len : ℕ} (h2 : 2 * hi ≤ lo ^ 2 + 1) (hhi : hi ≤ 16647)
    (hx : lo ^ 2 ≤ x) (hy : x + len ≤ hi ^ 2) (hlen : len ≤ 2 ^ 16) :
    delta (marks lo hi) lo x len =
      Nat.count (fun i => Nat.Prime (x + 1 + i)) len := by
  let S := marks lo hi
  have hb : (S >>> (x - lo ^ 2)) % 2 ^ len < 2 ^ 2 ^ 16 :=
    lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by norm_num) hlen)
  unfold delta
  rw [pop_spec 16 _ hb]
  have hset : (Finset.range (2 ^ 16)).filter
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

def task (S lo m : ℕ) :=
  decide (5000 * delta S lo (m ^ 2) (2 * m + 1) < 271 * (2 * m + 1))

def verify (lo hi : ℕ) :=
  decide (2 * hi ≤ lo ^ 2 + 1) && decide (hi ≤ 16647) &&
    batch (task (marks lo hi) lo) lo (hi-lo)

def thru (t : ℕ) := ∀ n, 15647 ≤ n → n < t →
  5000 * (Nat.primeCounting ((n+1)^2) - Nat.primeCounting (n^2)) < 271 * (2*n+1)

theorem base : thru 15647 := fun n h k => by omega

theorem certify {lo hi : ℕ} (prev : thru lo)
    (test : verify lo hi = true) : thru hi := by
  intro n hn hnh
  by_cases h : n < lo
  · exact prev _ hn h
  rw [verify, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at test
  obtain ⟨⟨h2, hhi⟩, hloop⟩ := test
  have hc := batch_spec hloop n (by omega) (by omega)
  unfold task at hc
  have hy : n ^ 2 + (2*n+1) ≤ hi ^ 2 := by
    rw [show n ^ 2 + (2*n+1) = (n+1)^2 by ring]
    exact Nat.pow_le_pow_left hnh _
  have hx : lo ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left (by omega) _
  rw [delta_spec h2 hhi hx hy (by omega)] at hc
  have hu := of_decide_eq_true hc
  have eq := Nat.count_add Nat.Prime (n ^ 2 + 1) (2 * n + 1)
  rw [show n ^ 2 + 1 + (2 * n + 1) = (n+1)^2 + 1 by ring] at eq
  change Nat.primeCounting ((n+1)^2) = Nat.primeCounting (n^2) + _ at eq
  rw [eq, Nat.add_sub_cancel_left]
  exact hu

/-- An upper bound for L = log(n²) follows by comparing n⁴ with exp(39). -/
theorem log_upper {n : ℝ} (hn : 1 < n) (hu : n ≤ 16646) :
    Real.log (n ^ 2) < 39 / 2 := by
  have hn0 : 0 < n := by linarith
  have he : (2.718 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h : Real.log ((n ^ 2) ^ 2) < 39 := by
    apply (Real.log_lt_iff_lt_exp (by positivity)).mpr
    calc
      _ = n ^ 4 := by ring
      _ ≤ (16646 : ℝ) ^ 4 := by gcongr
      _ < (2.718 : ℝ) ^ 39 := by norm_num
      _ ≤ (Real.exp 1) ^ 39 := by gcongr
      _ = Real.exp 39 := by rw [← Real.exp_nat_mul]; norm_num
  rw [Real.log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith

theorem lower_density {L : ℝ} (hp : 0 < L) (hu : L ≤ 39 / 2) :
    271 / 5000 ≤ 1 / L + 1 / L ^ 2 + 2 / L ^ 3 + 6 / L ^ 4 := by
  calc
    _ ≤ 1 / (39/2 : ℝ) + 1 / (39/2 : ℝ)^2 + 2 / (39/2 : ℝ)^3 + 6 / (39/2 : ℝ)^4 := by
      norm_num
    _ ≤ _ := by gcongr

theorem solve (checks : thru 16647) : OMA.R_OeisA38098_conjecture2_R1_H2_R1_H2_R1.H1 := by
  intro n hn hu
  have hn' : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hu' : (n : ℝ) ≤ 16646 := by exact_mod_cast hu
  have hL : 0 < Real.log ((n : ℝ) ^ 2) :=
    Real.log_pos (by nlinarith)
  have hS := lower_density hL (log_upper hn' hu').le
  have hc := checks n hn (by omega)
  have hb : 5000 * Nat.primeCounting ((n+1)^2) <
      271 * (2*n+1) + 5000 * Nat.primeCounting (n^2) := by omega
  have hbr : (5000 : ℝ) * Nat.primeCounting ((n+1)^2) <
      271 * (2*(n : ℝ)+1) + 5000 * Nat.primeCounting (n^2) := by exact_mod_cast hb
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hS (by positivity : 0 ≤ 2*(n : ℝ)+1))
  linarith

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block15657 : PLift (thru 15657) :=
  ⟨certify base (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block15667 : PLift (thru 15667) :=
  ⟨certify block15657.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block15677 : PLift (thru 15677) :=
  ⟨certify block15667.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block15687 : PLift (thru 15687) :=
  ⟨certify block15677.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block15697 : PLift (thru 15697) :=
  ⟨certify block15687.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block15707 : PLift (thru 15707) :=
  ⟨certify block15697.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block15717 : PLift (thru 15717) :=
  ⟨certify block15707.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block15727 : PLift (thru 15727) :=
  ⟨certify block15717.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block15737 : PLift (thru 15737) :=
  ⟨certify block15727.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block15747 : PLift (thru 15747) :=
  ⟨certify block15737.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block15757 : PLift (thru 15757) :=
  ⟨certify block15747.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block15767 : PLift (thru 15767) :=
  ⟨certify block15757.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block15777 : PLift (thru 15777) :=
  ⟨certify block15767.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block15787 : PLift (thru 15787) :=
  ⟨certify block15777.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block15797 : PLift (thru 15797) :=
  ⟨certify block15787.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block15807 : PLift (thru 15807) :=
  ⟨certify block15797.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block15817 : PLift (thru 15817) :=
  ⟨certify block15807.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block15827 : PLift (thru 15827) :=
  ⟨certify block15817.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block15837 : PLift (thru 15837) :=
  ⟨certify block15827.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block15847 : PLift (thru 15847) :=
  ⟨certify block15837.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block15857 : PLift (thru 15857) :=
  ⟨certify block15847.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block15867 : PLift (thru 15867) :=
  ⟨certify block15857.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block15877 : PLift (thru 15877) :=
  ⟨certify block15867.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block15887 : PLift (thru 15887) :=
  ⟨certify block15877.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block15897 : PLift (thru 15897) :=
  ⟨certify block15887.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block15907 : PLift (thru 15907) :=
  ⟨certify block15897.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block15917 : PLift (thru 15917) :=
  ⟨certify block15907.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block15927 : PLift (thru 15927) :=
  ⟨certify block15917.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block15937 : PLift (thru 15937) :=
  ⟨certify block15927.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block15947 : PLift (thru 15947) :=
  ⟨certify block15937.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block15957 : PLift (thru 15957) :=
  ⟨certify block15947.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block15967 : PLift (thru 15967) :=
  ⟨certify block15957.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block15977 : PLift (thru 15977) :=
  ⟨certify block15967.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block15987 : PLift (thru 15987) :=
  ⟨certify block15977.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block15997 : PLift (thru 15997) :=
  ⟨certify block15987.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block16007 : PLift (thru 16007) :=
  ⟨certify block15997.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block16017 : PLift (thru 16017) :=
  ⟨certify block16007.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block16027 : PLift (thru 16027) :=
  ⟨certify block16017.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block16037 : PLift (thru 16037) :=
  ⟨certify block16027.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block16047 : PLift (thru 16047) :=
  ⟨certify block16037.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block16057 : PLift (thru 16057) :=
  ⟨certify block16047.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block16067 : PLift (thru 16067) :=
  ⟨certify block16057.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block16077 : PLift (thru 16077) :=
  ⟨certify block16067.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block16087 : PLift (thru 16087) :=
  ⟨certify block16077.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block16097 : PLift (thru 16097) :=
  ⟨certify block16087.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block16107 : PLift (thru 16107) :=
  ⟨certify block16097.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block16117 : PLift (thru 16117) :=
  ⟨certify block16107.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block16127 : PLift (thru 16127) :=
  ⟨certify block16117.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block16137 : PLift (thru 16137) :=
  ⟨certify block16127.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block16147 : PLift (thru 16147) :=
  ⟨certify block16137.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block16157 : PLift (thru 16157) :=
  ⟨certify block16147.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block16167 : PLift (thru 16167) :=
  ⟨certify block16157.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block16177 : PLift (thru 16177) :=
  ⟨certify block16167.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block16187 : PLift (thru 16187) :=
  ⟨certify block16177.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block16197 : PLift (thru 16197) :=
  ⟨certify block16187.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block16207 : PLift (thru 16207) :=
  ⟨certify block16197.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block16217 : PLift (thru 16217) :=
  ⟨certify block16207.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block16227 : PLift (thru 16227) :=
  ⟨certify block16217.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block16237 : PLift (thru 16237) :=
  ⟨certify block16227.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block16247 : PLift (thru 16247) :=
  ⟨certify block16237.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block16257 : PLift (thru 16257) :=
  ⟨certify block16247.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block16267 : PLift (thru 16267) :=
  ⟨certify block16257.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block16277 : PLift (thru 16277) :=
  ⟨certify block16267.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block16287 : PLift (thru 16287) :=
  ⟨certify block16277.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block16297 : PLift (thru 16297) :=
  ⟨certify block16287.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block16307 : PLift (thru 16307) :=
  ⟨certify block16297.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block16317 : PLift (thru 16317) :=
  ⟨certify block16307.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block16327 : PLift (thru 16327) :=
  ⟨certify block16317.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block16337 : PLift (thru 16337) :=
  ⟨certify block16327.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block16347 : PLift (thru 16347) :=
  ⟨certify block16337.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block16357 : PLift (thru 16357) :=
  ⟨certify block16347.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block16367 : PLift (thru 16367) :=
  ⟨certify block16357.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block16377 : PLift (thru 16377) :=
  ⟨certify block16367.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block16387 : PLift (thru 16387) :=
  ⟨certify block16377.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block16397 : PLift (thru 16397) :=
  ⟨certify block16387.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block16407 : PLift (thru 16407) :=
  ⟨certify block16397.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block16417 : PLift (thru 16417) :=
  ⟨certify block16407.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block16427 : PLift (thru 16427) :=
  ⟨certify block16417.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block16437 : PLift (thru 16437) :=
  ⟨certify block16427.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block16447 : PLift (thru 16447) :=
  ⟨certify block16437.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block16457 : PLift (thru 16457) :=
  ⟨certify block16447.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block16467 : PLift (thru 16467) :=
  ⟨certify block16457.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block16477 : PLift (thru 16477) :=
  ⟨certify block16467.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block16487 : PLift (thru 16487) :=
  ⟨certify block16477.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block16497 : PLift (thru 16497) :=
  ⟨certify block16487.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block16507 : PLift (thru 16507) :=
  ⟨certify block16497.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block16517 : PLift (thru 16517) :=
  ⟨certify block16507.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block16527 : PLift (thru 16527) :=
  ⟨certify block16517.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block16537 : PLift (thru 16537) :=
  ⟨certify block16527.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block16547 : PLift (thru 16547) :=
  ⟨certify block16537.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block16557 : PLift (thru 16557) :=
  ⟨certify block16547.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block16567 : PLift (thru 16567) :=
  ⟨certify block16557.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block16577 : PLift (thru 16577) :=
  ⟨certify block16567.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block16587 : PLift (thru 16587) :=
  ⟨certify block16577.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block16597 : PLift (thru 16597) :=
  ⟨certify block16587.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block16607 : PLift (thru 16607) :=
  ⟨certify block16597.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block16617 : PLift (thru 16617) :=
  ⟨certify block16607.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block16627 : PLift (thru 16627) :=
  ⟨certify block16617.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block16637 : PLift (thru 16637) :=
  ⟨certify block16627.down (by decide +kernel)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def block16647 : PLift (thru 16647) :=
  ⟨certify block16637.down (by decide +kernel)⟩

end PrimeWindows

theorem OMA.solution : OMA.R_OeisA38098_conjecture2_R1_H2_R1_H2_R1.H1 :=
  PrimeWindows.solve PrimeWindows.block16647.down
