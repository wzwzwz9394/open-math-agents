import OMAReductions.R_oeis_a391205_R3

-- Credit: @dzako (original proof and witnesses)
-- Source: https://lefttosolve.com/r/83353#proofs/oeis-a391205.R3.H1.lean
/- The decimal digit lemma follows the earlier reduction R2. -/

private theorem seven_at {m j : ℕ} (h : m / 10 ^ j % 10 = 7) : 7 ∈ Nat.digits 10 m := by
  induction j generalizing m with
  | zero =>
    have hm : 0 < m := by by_contra! hz; simp [show m = 0 by omega] at h
    rw [Nat.digits_def' (by decide) hm]
    exact List.mem_cons.mpr (Or.inl (by simpa using h.symm))
  | succ j ih =>
    have hm : 0 < m := by by_contra! hz; simp [show m = 0 by omega] at h
    rw [Nat.digits_def' (by decide) hm]
    apply List.mem_cons_of_mem _ (ih (m := m / 10) ?_)
    rwa [Nat.div_div_eq_div_mul, ← pow_succ']

private def units : List ℕ := [1, 2, 4, 6, 8, 9]

private def extend (place n : ℕ) : List ℕ :=
  (List.range 10).filterMap fun d =>
    let m := n + place * d
    if (List.range 15).all (fun k => m ^ k / place % 10 != 7) then some m else none

private def grow (start : ℕ) (seeds : List ℕ) : ℕ → List ℕ
  | 0 => seeds
  | k + 1 => (grow start seeds k).flatMap (extend (10 ^ (start + k)))

private theorem suffix_in_grow {n start : ℕ} {seeds : List ℕ}
    (avoid : ∀ k ≤ 14, 7 ∉ Nat.digits 10 (n ^ k))
    (initial : n % 10 ^ start ∈ seeds) (k : ℕ) :
    n % 10 ^ (start + k) ∈ grow start seeds k := by
  induction k with
  | zero => simpa [grow]
  | succ k ih =>
    let p : ℕ := 10 ^ (start + k)
    let d := n / p % 10
    have next : 10 ^ (start + (k + 1)) = p * 10 := by
      rw [← Nat.add_assoc, pow_succ]
    let m := n % (p * 10)
    have split : n % p + p * d = m := Nat.mod_mul.symm
    have congr : Nat.ModEq (p * 10) m n := Nat.mod_modEq _ _
    have safe : (List.range 15).all (fun k => m ^ k / p % 10 != 7) = true := by
      apply List.all_eq_true.mpr
      intro j hj
      have ce : m ^ j % (p * 10) = n ^ j % (p * 10) := congr.pow j
      have prev := congrArg (fun z : ℕ => z / p) ce
      rw [Nat.mod_mul_right_div_self, Nat.mod_mul_right_div_self] at prev
      have ne : n ^ j / p % 10 ≠ 7 := fun h =>
        avoid j (by have := List.mem_range.mp hj; omega) (seven_at (j := start + k) h)
      simp [prev, ne]
    rw [next, grow]
    apply List.mem_flatMap.mpr
    refine ⟨n % p, ih, ?_⟩
    apply List.mem_filterMap.mpr
    refine ⟨d, List.mem_range.mpr (Nat.mod_lt _ (by decide)), ?_⟩
    dsimp only
    rw [split, safe]
    rfl

private def hasSeven (n : ℕ) : Bool :=
  (List.range 15).any fun k => (Nat.digits 10 (n ^ k)).contains 7



private def fivePowerTail (u k s : ℕ) : ℕ :=
  5 ^ k * (u ^ k % (2 ^ k * 10 ^ s))

private def clearFive (u k s : ℕ) : Bool :=
  (List.range (k + s)).all fun j => fivePowerTail u k s / 10 ^ j % 10 != 7

private theorem clear_five {u k s : ℕ}
    (avoid : ∀ j ≤ 14, 7 ∉ Nat.digits 10 ((5 * u) ^ j)) (hk : k ≤ 14) :
    clearFive u k s = true := by
  have factor : 10 ^ (k + s) = 5 ^ k * (2 ^ k * 10 ^ s) := by
    rw [pow_add, show (10 : ℕ) ^ k = 5 ^ k * 2 ^ k by rw [← mul_pow]; norm_num, mul_assoc]
  have tail : (5 * u) ^ k % 10 ^ (k + s) = fivePowerTail u k s := by
    rw [factor, mul_pow, Nat.mul_mod_mul_left]
    rfl
  apply List.all_eq_true.mpr
  intro j hj
  have hd : 10 ^ j * 10 ∣ 10 ^ (k + s) := by
    rw [← pow_succ]
    exact pow_dvd_pow 10 (by have := List.mem_range.mp hj; omega)
  have mod : (fivePowerTail u k s) % (10 ^ j * 10) = (5 * u) ^ k % (10 ^ j * 10) := by
    rw [← tail, Nat.mod_mod_of_dvd _ hd]
  have eq := congrArg (fun x : ℕ => x / 10 ^ j) mod
  rw [Nat.mod_mul_right_div_self, Nat.mod_mul_right_div_self] at eq
  have ne : (5 * u) ^ k / 10 ^ j % 10 ≠ 7 :=
    fun h => avoid k hk (seven_at (j := j) h)
  simp [eq, ne]

private theorem clear_five_of_mod {u k s m : ℕ}
    (avoid : ∀ j ≤ 14, 7 ∉ Nat.digits 10 ((5 * u) ^ j)) (hk : k ≤ 14)
    (dvd : 2 ^ k * 10 ^ s ∣ m) : clearFive (u % m) k s = true := by
  have residue :
      (u % m) ^ k % (2 ^ k * 10 ^ s) = u ^ k % (2 ^ k * 10 ^ s) := by
    calc
      _ = ((u % m) % (2 ^ k * 10 ^ s)) ^ k % (2 ^ k * 10 ^ s) := Nat.pow_mod .. 
      _ = (u % (2 ^ k * 10 ^ s)) ^ k % (2 ^ k * 10 ^ s) := by
        rw [Nat.mod_mod_of_dvd _ dvd]
      _ = _ := (Nat.pow_mod ..).symm
  simpa only [clearFive, fivePowerTail, residue] using clear_five (s := s) avoid hk

private def advance (b m : ℕ) (accept : ℕ → Bool) (seeds : List ℕ) : List ℕ :=
  seeds.flatMap fun r =>
    (List.range b).filterMap fun d =>
      let n := r + m * d
      if accept n then some n else none

private theorem advance_mem {u m b : ℕ} {accept : ℕ → Bool} {seeds : List ℕ}
    (hb : 0 < b) (initial : u % m ∈ seeds) (selected : accept (u % (m * b)) = true) :
    u % (m * b) ∈ advance b m accept seeds := by
  let d := u / m % b
  have split : u % m + m * d = u % (m * b) := Nat.mod_mul.symm
  apply List.mem_flatMap.mpr
  refine ⟨u % m, initial, List.mem_filterMap.mpr ⟨d, List.mem_range.mpr (Nat.mod_lt _ hb), ?_⟩⟩
  dsimp only
  rw [split, selected]
  rfl

private def binaryFive : ℕ → List ℕ
  | 0 => [0]
  | k + 1 => advance 2 (2 ^ k) (fun u => (u % 2 == 1) && clearFive u (k + 1) 0) (binaryFive k)

private theorem binary_five_mem {u : ℕ} (hodd : u % 2 = 1)
    (avoid : ∀ k ≤ 14, 7 ∉ Nat.digits 10 ((5 * u) ^ k)) {k : ℕ} (hk : k ≤ 14) :
    u % 2 ^ k ∈ binaryFive k := by
  induction k with
  | zero => simp [binaryFive, Nat.mod_one]
  | succ k ih =>
    rw [binaryFive, pow_succ]
    apply advance_mem (by decide) (ih (by omega))
    have odd : (u % (2 ^ k * 2)) % 2 = 1 := by
      rwa [Nat.mod_mod_of_dvd _ (dvd_mul_left _ _)]
    have clear : clearFive (u % (2 ^ k * 2)) (k + 1) 0 = true :=
      clear_five_of_mod avoid hk (by rw [pow_succ, pow_zero, mul_one])
    simp [odd, clear]

private def decimalFive : ℕ → List ℕ
  | 0 => binaryFive 14
  | s + 1 => advance 10 (2 ^ 14 * 10 ^ s)
      (fun u => decide (u < 20000000) && (List.range 15).all (fun k => clearFive u k (s + 1)))
      (decimalFive s)

private theorem decimal_five_mem {u : ℕ} (hodd : u % 2 = 1)
    (avoid : ∀ k ≤ 14, 7 ∉ Nat.digits 10 ((5 * u) ^ k)) (upper : u < 20000000) (s : ℕ) :
    u % (2 ^ 14 * 10 ^ s) ∈ decimalFive s := by
  induction s with
  | zero => simpa [decimalFive] using binary_five_mem hodd avoid (k := 14) (by decide)
  | succ s ih =>
    rw [decimalFive, pow_succ (10 : ℕ) s, ← mul_assoc]
    apply advance_mem (by decide) ih
    have hsmall : u % (2 ^ 14 * 10 ^ s * 10) < 20000000 :=
      (Nat.mod_le _ _).trans_lt upper
    simp only [hsmall, decide_true, Bool.true_and]
    apply List.all_eq_true.mpr
    intro k hk
    have hk' : k ≤ 14 := by have := List.mem_range.mp hk; omega
    apply clear_five_of_mod avoid hk'
    rw [mul_assoc, ← pow_succ]
    exact mul_dvd_mul (pow_dvd_pow 2 hk') dvd_rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem check_five : decimalFive 14 = [] := by
  decide +kernel

private theorem finite_five {n : ℕ} (limit : n < 10 ^ 8) (h5 : n % 10 = 5)
    (avoid : ∀ k ≤ 14, 7 ∉ Nat.digits 10 (n ^ k)) : False := by
  let u := n / 5
  have d5 : n % 5 = 0 := by
    have eq := Nat.mod_mod_of_dvd n (by decide : 5 ∣ 10)
    rw [h5] at eq
    norm_num at eq
    exact eq.symm
  have eq : n = 5 * u := by have h := Nat.mod_add_div n 5; dsimp [u]; omega
  have odd : u % 2 = 1 := by
    have h := Nat.mod_add_div u 2
    have bound := Nat.mod_lt u (by decide : 0 < 2)
    omega
  have upper : u < 20000000 := by norm_num at limit; omega
  have mem := decimal_five_mem odd (by rwa [← eq]) upper 14
  simp [check_five] at mem

private def hasWitness (n : ℕ) (w : ℕ × ℕ) : Bool :=
  (n == 1) || (n == 2) ||
    (decide (w.1 ≤ 14) && (n ^ w.1 / 10 ^ w.2 % 10 == 7))

private def trace : List ℕ → List (ℕ × ℕ) → Bool
  | [], [] => true
  | n :: ns, w :: ws => hasWitness n w && trace ns ws
  | _, _ => false

private theorem trace_sound {n : ℕ} {ns : List ℕ} {ws : List (ℕ × ℕ)}
    (checked : trace ns ws = true) (mem : n ∈ ns) :
    n = 1 ∨ n = 2 ∨ ∃ k ≤ 14, 7 ∈ Nat.digits 10 (n ^ k) := by
  induction ns generalizing ws with
  | nil => simp at mem
  | cons a ns ih =>
    cases ws with
    | nil => simp [trace] at checked
    | cons w ws =>
      have h : hasWitness a w = true ∧ trace ns ws = true := by
        simpa [trace, Bool.and_eq_true] using checked
      rcases List.mem_cons.mp mem with rfl | hm
      · rcases (show n = 1 ∨ n = 2 ∨ w.1 ≤ 14 ∧ n ^ w.1 / 10 ^ w.2 % 10 = 7 by
          simpa [hasWitness, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, or_assoc] using h.1) with
          h1 | h2 | ⟨hk, hj⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr ⟨w.1, hk, seven_at hj⟩)
      · exact ih h.2 hm

-- The nontrivial witnesses in these rows use exponents 2 through 8
-- and positions starting at 8. Zero preserves the two dummy pairs.
private def decode (c : ℕ) : ℕ × ℕ :=
  if c == 0 then (0, 0) else ((c - 1) % 7 + 2, (c - 1) / 7 + 8)

private def validRow (row : ℕ × List ℕ) : Bool :=
  trace (grow 4 [row.1] 4) (row.2.map decode)

private def batch_0 : List (Nat × List Nat) := [
  (1, [0, 202, 251, 51, 200, 207, 167, 37, 209, 37, 93, 43, 132, 101, 95, 52, 37, 51, 23, 23, 23, 167, 101, 45,
    58, 58, 86, 36, 23, 36, 143, 29, 36, 97, 87, 94, 51, 87, 30, 73, 45, 87, 29, 72, 43, 9, 9, 22,
    9, 9, 9, 9, 9, 9, 9, 125, 51, 37, 1, 1, 1, 37, 44, 52, 1, 1, 43, 22, 22, 29, 9, 22,
    44, 29, 1, 15, 15, 15, 15, 15, 15, 22, 29, 16]),
  (2001, [62, 17, 93, 82, 23, 31, 107, 65, 65, 43, 65, 15, 46, 36, 15, 16, 15, 72, 15, 15, 17, 37, 93, 37,
    10, 10, 44, 29, 29, 22, 52, 37, 36, 44, 1, 66, 51, 16, 36, 30, 22, 79, 16, 16, 37, 93, 44, 65,
    24, 22, 30, 43, 37, 22, 9, 8, 8, 8, 8, 8, 51, 9, 15, 15, 22]),
  (4001, [44, 108, 39, 43, 65, 86, 43, 22, 66, 86, 36, 51, 15, 36, 30, 50, 22, 16, 30, 22, 22, 8, 8, 1,
    8, 15, 22, 79, 1, 1, 86, 1, 23, 43, 16, 22, 15, 30, 15, 100]),
  (5001, [8, 8, 8, 8, 15, 15, 15, 15, 29, 2, 44]),
  (6001, [2, 2, 43, 1, 29, 2, 58, 15, 1]),
  (8001, [1, 3, 3, 17, 51, 15, 44, 107, 15, 65, 15, 43, 22, 45, 1, 29, 29, 30, 23, 22, 79, 24, 15, 16,
    1, 1]),
  (201, [3, 44, 88, 36, 8, 1, 1, 51, 51, 86, 51, 30, 36, 8, 8, 50, 9, 72, 1, 43, 44, 1, 88, 36,
    44, 65, 15, 15, 43, 8, 9, 22, 8, 8, 36, 1, 22, 9, 29, 9, 29, 36, 22, 86, 79, 29, 51, 51,
    38, 44, 30, 10, 15, 29, 66, 9, 8, 1, 1, 1, 29, 79, 31, 43, 29, 1, 72, 45, 30, 58, 15, 1,
    1, 8, 10, 43, 2, 58, 22, 43, 16, 52, 9, 36, 8, 29, 15, 9, 73, 67, 9, 1, 1, 16, 86, 29,
    8, 36, 51, 94, 17, 8, 8, 22, 29, 22, 23]),
  (3201, [16, 8, 45, 51, 10, 43, 29, 15, 58, 29, 22, 72, 15, 2, 65, 23, 30, 10])
]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked_0 : batch_0.all validRow = true := by decide +kernel

private def batch_1 : List (Nat × List Nat) := [
  (401, [15, 9, 30, 44, 2, 50, 16, 43, 157, 36, 10, 2, 15, 22, 29, 43, 22, 44, 22, 3, 101, 29, 45, 9,
    108, 15, 9, 65, 9, 22, 93, 1, 1, 1, 23, 8, 16, 9, 86, 2, 36, 44, 58, 29, 1, 31, 2, 3,
    1, 22, 8, 58, 143, 29, 15, 9, 51, 1, 36, 1, 1, 1, 15, 15, 65, 1, 30, 2, 8, 29, 15, 25,
    50, 30, 22, 22, 50, 58, 8, 23, 158, 16, 43]),
  (6501, [2, 15, 2, 2, 58, 16, 15, 15, 43, 36, 45, 58, 2, 86]),
  (6601, []),
  (2801, [10, 23, 29, 15, 36, 43, 37, 22, 15, 44, 2, 23, 50, 9, 93, 43, 15, 1]),
  (21, []),
  (2021, [1, 43, 51, 8, 23, 17, 86, 8, 22, 1, 58, 36, 37, 4, 29, 1, 9, 1, 44, 36]),
  (3021, [22, 29, 16, 43, 29, 15, 150, 1, 36, 9, 2, 2, 22, 16, 58, 23, 37, 30, 10, 3, 29, 51, 1, 23,
    37, 1, 9, 36, 1, 100, 58, 58, 1, 15, 50, 8, 36, 29, 8, 24, 30, 8, 23, 44, 22, 1, 51, 36,
    15, 58, 22, 22, 8, 108, 43, 50, 36, 9, 73, 36, 107, 1, 8, 15, 86, 9, 15, 37, 15, 72, 36, 8,
    36, 15]),
  (4021, [2, 58, 43, 43, 9, 9, 16, 29, 24, 8, 43, 1, 136, 30, 24, 36, 9, 1, 22, 2, 16, 1, 8, 59,
    30, 30, 29, 1, 36, 22, 15, 15, 36, 15, 36])
]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked_1 : batch_1.all validRow = true := by decide +kernel

private def batch_2 : List (Nat × List Nat) := [
  (8021, [23, 29, 37, 16, 1, 79, 8, 8, 2, 36, 101, 72, 2, 52]),
  (4221, [44, 29, 9, 22, 29, 22, 58, 1, 8, 65, 23, 29, 60, 16, 36, 44, 29, 2, 30, 9, 93, 37]),
  (2421, [15, 31, 37, 15, 15, 2, 15, 8, 8, 22, 17, 1, 22, 8, 93, 8, 29, 29, 2, 65, 50, 2, 101, 23,
    50, 3, 8, 1, 29, 30, 10, 65, 23, 1, 9, 43, 37, 8, 37, 23, 15, 8, 15, 15, 15, 29, 8, 9,
    25, 16, 1, 1, 15, 37, 2, 2, 43, 79, 1, 72, 1, 30, 8, 29, 1, 37, 36, 1, 22, 31, 16, 36,
    1, 22, 100, 1, 8, 10, 58, 15, 29, 8, 9, 50, 15, 1, 29, 44, 2, 8, 15, 10, 30, 72, 1, 8,
    8, 1, 8, 15, 22, 58, 107, 22, 36, 24, 65]),
  (4421, [30, 16, 30, 15, 1, 38, 2, 8, 1, 2, 36, 66, 8, 9, 22, 1, 15, 65, 15, 9, 50]),
  (6421, [23, 8, 8, 2, 8, 1, 36, 8, 22, 2, 15, 23, 3, 100, 43, 22, 15, 8]),
  (8421, [2, 107, 4, 22, 44, 22, 9, 44, 50, 36, 8, 39, 8, 2, 15, 51, 79, 86, 29, 109, 8, 22, 9, 22,
    22, 23, 9, 65, 30, 44, 16, 37, 32, 2, 17, 22, 15, 50, 24, 52, 50, 37, 23, 2, 9, 36]),
  (2051, [30, 16, 8, 58, 8, 2, 10, 29, 44, 30, 8, 17, 44, 72, 9, 2, 22, 43, 36, 2, 51, 29, 25, 22,
    15, 38, 29, 30, 2, 24, 2, 15, 23, 51, 29, 36]),
  (9051, [29, 16, 50, 44, 15, 8, 29, 30, 15, 2, 29, 15, 29, 22, 2])
]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked_2 : batch_2.all validRow = true := by decide +kernel

private def batch_3 : List (Nat × List Nat) := [
  (251, [79, 36, 43, 122, 38, 8, 8, 1, 29, 15, 50, 9]),
  (1251, [37, 93, 51, 23, 43, 59, 44, 2, 23, 22, 51, 36, 16, 15]),
  (6251, []),
  (3651, [3, 36, 17, 23, 36, 1, 1, 1, 24, 122, 15, 22, 51, 15, 8, 15, 29, 22, 2, 2, 1, 15, 22, 23,
    37, 50, 24, 15, 50, 17, 2, 17, 44, 9, 15, 16, 8, 1, 1, 8, 23, 36, 22, 37, 86, 9, 51, 16,
    51, 79, 30, 8, 24, 11, 52, 31, 1, 8, 43, 29, 44, 17, 8, 22, 8, 22, 50, 29, 1, 22, 15, 51,
    15]),
  (3851, [72, 9, 79, 8, 22, 79, 22, 37, 30, 86, 2, 31, 107, 36, 9, 22, 1, 8, 80, 22, 58, 65, 9, 24,
    15, 45, 1, 1, 1, 15]),
  (5851, []),
  (8851, [36, 37, 2, 29, 108, 8, 16, 37, 107, 2, 22, 15, 44, 15, 16, 43, 43, 36, 107, 29, 87, 31, 24, 23,
    23, 22, 15, 16, 30, 72, 44, 50, 30, 51, 65, 22, 10, 15, 50, 58, 52, 8, 44, 8, 58, 86, 30, 50,
    37, 24, 43, 1, 1, 59, 44, 5, 72, 73, 1, 1, 22, 102, 30, 22, 51, 2, 79, 15, 8, 23, 36, 59,
    16, 1, 36, 93, 22, 1, 2, 1, 37, 50, 16]),
  (9851, [22, 22, 22, 1, 1, 29])
]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked_3 : batch_3.all validRow = true := by decide +kernel

private def batch_4 : List (Nat × List Nat) := [
  (3361, []),
  (1861, [37, 8, 72, 17, 30, 30, 44, 30, 1, 23, 15, 1, 22, 1, 29, 2, 9, 9, 15, 1, 36, 52, 1, 8,
    22, 8, 1, 3, 43, 51, 109, 93, 9, 94, 51, 1, 29, 8, 16, 29, 50]),
  (5861, [2, 2, 24, 15, 65, 29, 22, 9, 22, 8, 1, 29, 29, 16, 59, 15, 87, 37, 1, 107, 59, 29, 1, 15,
    1, 38, 38, 36, 1, 43, 1, 36, 8, 15, 8, 24, 1, 37, 29, 22, 108, 9, 8, 1, 29, 22, 22, 10,
    1, 9, 22, 44, 1, 29, 79, 31, 51, 2, 1, 15, 58, 22, 43, 29, 31, 8, 53, 36, 16, 9, 1, 30,
    22, 44, 8]),
  (6861, []),
  (9861, [58, 22, 15, 15, 29, 37, 29, 59, 9, 86, 2, 44, 8, 107, 2, 32, 36, 22, 15, 15, 9, 1, 86, 22,
    8, 50, 31, 29, 36, 2, 36, 108, 50, 29, 17, 17, 30, 16, 8, 37]),
  (2, [0, 55, 70, 93, 12, 166, 2, 207, 107, 44, 43, 86, 43, 43, 44, 72, 72, 2, 72, 5, 51, 138, 79, 44,
    51, 108, 79, 2, 50, 79, 37, 50, 172, 79, 45, 43, 136, 30, 50, 30, 2, 51, 43, 44, 51, 36, 94, 2,
    58, 65, 143, 2, 51, 108, 51, 43, 31, 58, 65, 110, 51, 72, 43, 36, 30, 30, 30, 43, 2, 30, 58, 110,
    36, 58, 36, 44, 36, 2, 80, 43, 36, 137, 115, 51, 51, 37, 58, 58, 86, 36, 31, 79, 29, 86, 29, 37,
    102, 50, 31, 36, 30, 8, 29, 24, 8, 8, 8, 8, 8, 8, 22, 43, 22, 86, 2, 44, 30, 2, 3, 79,
    52, 44, 8, 8, 8, 94, 8, 36, 8, 8, 72, 37, 46, 29, 36, 45, 30, 2, 22, 22, 2, 1, 16, 43,
    30, 1, 2, 82, 44, 30, 1, 1, 59, 86, 29, 1, 1, 43, 29, 80, 45, 50, 86, 37, 1, 22, 22, 16,
    1, 16, 16, 16, 43, 1, 1, 16, 36, 1, 16, 29, 16, 16, 16, 16, 1, 50, 16, 16, 43, 59, 136, 1,
    107, 22, 22, 1, 29, 44, 1, 72, 22, 59, 65, 22, 1, 43, 22, 22, 1, 1, 87, 38, 58, 30, 43, 36,
    36, 58, 44, 1, 1, 17, 1, 22, 65, 22, 22, 10, 1, 1, 17, 58, 2, 1, 2, 2, 1, 36, 23, 23,
    43]),
  (1002, [9, 51, 43, 16, 2, 37, 37, 8, 15, 65, 29, 15, 23, 15, 8, 31, 8, 94, 86, 29, 8, 23, 8, 52,
    22, 36, 29]),
  (2002, [3, 23, 24, 46, 37, 3, 44, 4, 72, 52, 93, 44, 36, 93, 66, 3, 66, 44, 23, 2, 44, 51, 50, 8,
    8, 1, 1, 9, 9, 43, 8, 8, 8])
]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked_4 : batch_4.all validRow = true := by decide +kernel

private def batch_5 : List (Nat × List Nat) := [
  (3002, [59, 4, 107, 16, 73, 107, 65, 15, 2, 15, 59, 29, 22, 16, 29, 29, 86, 51, 23, 37, 51, 36, 15, 37,
    15, 1, 9, 2, 36, 1, 22, 22, 43, 8, 1, 9, 15, 15, 36, 58, 16, 51, 43, 3, 16, 87, 50, 72,
    8, 8, 29, 8, 1, 22, 9, 8, 1, 1, 9, 36, 8, 2, 36, 15, 15, 1, 36, 22, 22, 1, 1, 43,
    1, 29, 58, 36]),
  (4002, [8, 1, 1, 8, 8]),
  (5002, [39, 67, 23, 2, 43, 31, 30, 93, 36, 37, 50, 9, 16, 29, 79, 29, 29, 9, 9, 15, 15, 15, 30, 3,
    50, 22, 43, 65, 30, 101, 43, 22, 38, 58, 38, 108, 8, 8, 8, 8, 8, 8, 8, 31, 43, 1, 50, 1,
    22, 1, 43, 22, 17, 1, 10, 29, 23, 22, 65, 1, 36, 29, 23, 1, 22, 50, 22, 1, 44, 1, 65, 36,
    1, 15, 15, 2, 1, 44, 1, 1, 2, 2, 1, 36, 1, 36, 17, 1, 17, 43, 30, 1, 36, 50, 29, 1,
    30, 50, 15, 15, 15, 15, 3, 2, 23, 30, 22, 43, 8, 8, 8, 8, 8, 8, 8, 8, 9, 43, 43, 22,
    9, 29, 15, 15, 15, 15, 9, 9, 8, 8, 8, 8, 29, 22, 36]),
  (6002, [1, 30, 43, 43, 22, 1, 43, 44, 79, 36, 37, 86, 22, 1, 1, 23]),
  (8002, [2, 51, 44, 107, 25, 2, 86, 73, 51, 22, 29, 29, 10, 80, 23, 23, 3, 36, 37, 72, 3, 43, 50, 22,
    9, 100, 22, 30, 44, 80, 22, 79, 9, 23, 23, 65, 50, 122, 2, 30, 93, 59, 43, 100, 23, 43, 2, 50,
    15, 1, 22, 9, 43, 37, 36, 1, 1, 50, 51, 15, 23, 15, 22, 15, 44, 1, 16, 52, 1, 44, 44, 16,
    1, 16, 1]),
  (9002, [3, 24, 16, 65, 22, 16, 2, 22, 16, 29, 59, 23, 29, 29]),
  (102, [87, 1, 1, 43, 22, 8, 22, 8, 9, 37, 37, 29, 23, 22, 86, 29, 93, 29, 4, 22, 65, 23, 9, 16,
    22, 29, 22, 2, 31, 22, 1, 22, 22, 43, 22, 15, 9, 16, 23, 36, 58, 2, 29, 22, 58, 8, 59, 86,
    8, 50]),
  (5102, [15, 15, 2, 59, 65, 44, 36, 30, 29, 37, 22, 2, 37, 15, 15, 15, 2, 16, 79, 22, 16, 79, 51, 58,
    22, 36, 8, 24, 8, 8, 37, 2, 44, 50, 43, 29, 37, 15, 22, 44, 1, 37, 8, 43, 36, 30, 23, 15,
    8, 22, 15, 30, 9, 2, 8, 8, 10, 43, 9, 1, 8, 29, 8])
]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked_5 : batch_5.all validRow = true := by decide +kernel

private def batch_6 : List (Nat × List Nat) := [
  (3402, []),
  (8402, []),
  (502, [19, 30, 45, 3, 2, 45, 107, 23, 50, 79, 52, 37, 38, 100, 50, 44, 86, 122, 65, 15, 43, 15, 43, 36,
    32, 15, 16, 1, 16, 36, 72, 1, 73, 1, 9, 1, 2, 22, 8, 22, 16, 29, 15, 65, 15, 29, 122, 1,
    3, 16, 30, 1, 17, 43, 2, 30, 8, 8, 29, 29, 15, 16, 17, 86, 37]),
  (1502, [36, 51, 94, 58, 79, 86, 44, 43, 30, 31, 15, 22, 1, 58, 23, 1, 23, 29, 1, 1, 29, 36, 29, 29,
    15, 36, 16, 50, 22, 8, 8, 9, 36, 9, 29, 44, 50, 23, 15, 8, 43, 45, 29, 1, 30]),
  (2502, [15, 72, 23, 43, 43, 23, 72, 29, 1, 22, 8, 1, 8, 8, 15, 1, 2, 15, 1, 8, 8, 8, 1, 8,
    22, 15, 1, 8, 8, 43, 1, 66, 1, 93, 24, 50, 8, 72, 66, 65, 58, 37, 22, 22, 80, 36, 22, 3,
    58, 100, 3, 22, 65, 58, 102, 50, 30, 30, 43, 29, 52, 44, 107, 59, 2, 79, 1, 29, 80, 51, 8, 8,
    22, 8, 29, 15, 36, 50, 15, 16, 58, 15, 15, 22, 23, 50, 29, 45, 51, 53, 33, 15, 36, 51, 22, 36,
    51, 22, 58, 22, 86, 37, 15, 22, 22, 2, 137, 15, 72, 15, 29, 43, 50, 15, 87, 38, 36, 29, 45, 45,
    93, 30, 3, 2, 79, 72, 1, 44, 51, 24, 51, 65, 43, 1, 29, 24, 79, 1, 93, 29, 1, 1, 30, 29,
    24, 43, 37, 3, 2, 1, 1, 36, 24, 2, 43, 23, 79, 23, 164, 8, 8, 8, 8, 8, 65, 50, 2, 1,
    72, 37, 1, 10, 24, 43, 29, 22, 29, 1]),
  (3502, []),
  (4502, [24, 38, 15, 65, 24, 22, 59, 16, 30, 16, 86, 22, 8, 8, 8, 8, 51, 37, 37, 3, 22, 36, 2, 16,
    15, 43, 23, 15, 1, 52, 16, 2, 107, 44, 2, 29, 93, 36, 65, 2, 50, 16, 44, 1, 1, 16, 36, 1,
    73, 93, 1, 1, 16, 17, 15, 79, 16, 79, 16, 1, 37, 38, 15, 3, 53, 36, 86, 37, 93, 29, 65, 8,
    8, 79, 36, 52, 36, 43, 43, 44, 29, 37, 43, 1, 36, 37, 37, 16, 51, 1, 38, 30, 37, 58, 50, 37,
    43, 2, 8, 8, 23, 36, 87, 29, 72, 36, 17, 65, 1, 2, 79, 44, 44, 93, 22, 30, 23, 44]),
  (5502, [30, 95, 37, 72, 51, 107, 52, 8, 15, 51, 29, 29, 50, 93, 50, 29, 44, 23, 43, 1, 30, 29, 29, 108,
    23, 15, 29, 22, 2, 37, 2, 1, 15, 8, 86, 1, 3, 8, 38, 22, 17, 43, 101, 79, 43, 23, 50, 9,
    29, 9, 1, 9, 9, 1, 72, 9, 9, 1, 15, 2, 8, 8, 8, 36, 29, 1, 36, 15, 43, 1, 1, 44,
    29, 15, 9])
]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked_6 : batch_6.all validRow = true := by decide +kernel

private def batch_7 : List (Nat × List Nat) := [
  (6502, [58, 2, 23, 87, 44, 3, 8, 8, 58, 44, 29, 37, 65, 22, 44, 22]),
  (8502, []),
  (9502, [8, 8, 44, 22, 2, 8, 43, 17, 43, 23, 50, 44, 1, 2, 73]),
  (2602, [22, 36, 1, 1, 16, 2, 100, 15, 1, 1, 22, 36, 43, 86, 37, 1, 1, 8, 51, 8, 30, 2, 8, 23,
    8, 58, 8, 50, 10, 43, 8, 16, 8, 8, 1, 1, 8, 107, 30, 1, 58, 2, 30, 45, 51, 58, 86, 15,
    3, 51, 29, 58]),
  (902, []),
  (5902, []),
  (222, []),
  (1222, [])
]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked_7 : batch_7.all validRow = true := by decide +kernel

private def batch_8 : List (Nat × List Nat) := [
  (4222, [1, 2, 30, 29, 30, 1, 36, 17]),
  (5222, []),
  (6222, []),
  (9222, [15, 29, 72, 30, 36, 58, 15, 8, 51, 3, 2, 15, 26, 50, 51, 29, 22, 23, 43, 51, 1, 29, 8, 1,
    23, 8, 29, 1, 29, 8]),
  (2152, []),
  (252, []),
  (3252, []),
  (4252, [8, 8, 29, 37, 30, 73, 15, 79, 16, 52, 15, 1, 4, 100, 29, 79, 65, 1, 29, 50, 136, 150, 2, 9,
    23])
]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked_8 : batch_8.all validRow = true := by decide +kernel

private def batch_9 : List (Nat × List Nat) := [
  (5252, []),
  (8252, []),
  (9252, [1, 8, 8, 8, 2, 43, 51, 79, 22, 65, 23, 15, 11, 1, 22, 15, 79, 8, 8, 9, 1, 44, 65, 58,
    51, 15, 1, 36, 93, 17, 50]),
  (4352, []),
  (9352, []),
  (4652, []),
  (9652, []),
  (1852, [])
]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked_9 : batch_9.all validRow = true := by decide +kernel

private def batch_10 : List (Nat × List Nat) := [
  (6852, []),
  (4609, []),
  (8609, [30, 23, 8, 36, 23, 1, 22, 36, 17, 37, 43, 43, 30, 15, 8, 37, 1, 22, 36, 22, 37, 1, 1, 30,
    2]),
  (909, [80, 1, 15, 29, 38, 129, 2, 29]),
  (1909, [15, 30, 37, 86, 8, 58, 1, 16, 22, 15, 93, 36, 1, 43, 58, 22, 8, 50, 2, 79, 43, 1, 1, 9,
    8, 29, 50, 72, 23, 86, 51, 17, 1, 16, 51, 100, 72, 36, 80, 15, 50]),
  (4909, [8]),
  (5909, [8, 29, 30, 15, 29, 9, 59, 93, 36, 24, 16, 23, 86, 1, 51, 29]),
  (9909, [1, 1, 8, 30, 2, 9, 8, 15, 38, 15, 30, 2, 65, 1, 37, 22, 43, 9, 50, 9, 51, 37, 29])
]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked_10 : batch_10.all validRow = true := by decide +kernel

private def batch_11 : List (Nat × List Nat) := [
  (529, [72, 1, 15, 36, 29, 15, 16, 108, 30, 2, 1, 2, 17, 22, 65, 15, 44, 37, 9, 15]),
  (5529, [37, 29, 8, 29, 30, 29, 79, 79, 23, 8, 9, 87, 58, 29, 29, 43, 23, 81, 58, 52, 36, 30, 8, 8,
    79, 1, 2, 1, 37, 58, 29, 8, 50, 58, 31, 10, 43, 36, 37, 15, 29, 43, 58, 30, 8, 36, 23, 36,
    1, 50, 51, 30, 8, 51, 23, 37, 36, 8, 43, 43, 22, 22, 8, 16, 8, 52, 65]),
  (9529, [17, 30, 8, 1, 31, 29, 1, 43, 107, 1, 51, 65, 22, 36, 73, 8, 15, 86, 2]),
  (1049, [58, 15, 101, 43, 36, 30, 58, 15, 16, 8, 22, 3, 37, 23, 1, 16, 72, 23, 30, 8, 1, 66, 29, 16,
    43, 8, 72, 16, 22, 45, 79, 50, 43, 22, 29, 65, 1, 36, 73, 8, 16, 15, 22, 30, 1, 15, 29, 44,
    8, 15, 8, 30, 17, 15, 29, 36, 15, 46, 8, 36, 30, 1, 86, 22, 8, 51, 22, 15, 30, 79, 15, 2,
    44, 22, 79, 51, 2, 2, 79, 30]),
  (2049, [36, 115, 3, 8, 9, 50, 51, 51, 8, 93, 16, 8, 29, 36, 8, 8, 50, 22, 29, 1, 2, 2, 15, 8,
    52, 1, 36, 22, 15, 30, 44, 9, 36, 3, 22, 23]),
  (6049, [10, 11, 9, 23, 9, 22, 1, 1, 1, 17, 22, 15, 79, 15, 30, 50, 8, 8, 36, 36, 15]),
  (8049, [36, 65, 43, 86, 16, 29, 8, 29]),
  (249, [16, 1, 72, 30, 22, 22, 1, 43, 36, 1, 37, 65, 30, 23, 51, 22, 94, 8, 8, 51, 115, 15, 8, 22])
]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked_11 : batch_11.all validRow = true := by decide +kernel

private def batch_12 : List (Nat × List Nat) := [
  (1249, [8, 51, 8, 29, 37, 30, 50, 15, 86, 15, 8, 1, 22, 44, 36, 23, 29, 8, 23, 58, 23, 45, 15, 50,
    1, 29, 30, 36, 50, 58, 50, 30, 1, 107, 31, 15, 22, 15, 50, 1, 30, 93, 36, 50, 9, 22, 9, 29,
    9, 9, 9, 9, 9, 9, 9, 15, 15, 9]),
  (2249, [80, 29, 72, 100, 30, 22, 8, 65, 15, 22, 93, 23, 29, 43, 15, 8, 66, 86, 15, 9, 2, 2, 43, 38,
    44, 2, 29, 36, 9, 36]),
  (4249, []),
  (6249, [16, 16, 22, 16, 16, 43, 16, 15, 65, 22, 73, 30, 36, 1, 15, 31, 8, 29, 43, 129, 8, 8]),
  (8249, [22, 8, 79, 50, 23, 22, 37, 59, 8, 44, 8, 17, 8, 51, 23, 50, 16, 51, 36, 8, 29, 43, 9, 30,
    16, 23, 58, 23, 29, 43, 15, 23, 23, 24, 72, 2, 31, 1, 1, 2, 23, 1, 2, 25, 8, 9, 2, 9,
    36, 45]),
  (4649, [58, 8, 52, 79, 24, 22]),
  (9649, [2, 43, 44, 17, 23, 1, 1, 1, 36, 37, 22, 8, 22, 51, 8, 9, 58, 29, 15]),
  (3849, [])
]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked_12 : batch_12.all validRow = true := by decide +kernel

private def batch_13 : List (Nat × List Nat) := [
  (4849, [29, 8, 43, 16, 58, 15, 29, 51, 3, 16, 8, 2, 107, 1, 100]),
  (5849, []),
  (8849, [9, 44, 2, 2, 1, 30, 15, 50, 1, 86]),
  (2089, [22, 65, 50, 36, 15, 36, 2, 50]),
  (4089, []),
  (9089, [22, 16, 43, 9, 16, 1, 1, 52, 44, 30, 2, 65, 8, 8, 86, 24, 93, 8, 10, 8, 3, 65, 16, 16,
    23, 15, 58, 43, 45, 16, 2, 23, 65, 15, 79, 51, 8, 29, 2, 8, 23, 94, 30, 29, 65]),
  (99, [37, 29, 22, 36, 22, 72, 30, 44, 9, 72, 44, 43, 86, 3, 108, 8, 15, 1, 72, 50, 1, 1, 66, 44,
    29, 43, 15, 22, 58, 22, 29, 17, 16, 51, 65, 8, 29, 79, 22, 16, 22, 50, 94, 15, 15, 2, 43, 8,
    44, 9, 22, 1, 1, 65, 15, 15]),
  (5099, [44, 51, 65, 51, 37, 43, 122, 43, 15, 15, 29, 15, 15, 36, 86, 1, 72, 22, 43, 16, 43, 29, 29, 44,
    36, 43])
]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked_13 : batch_13.all validRow = true := by decide +kernel

private def batch_14 : List (Nat × List Nat) := [
  (8499, []),
  (1699, []),
  (4699, [22, 22, 43, 58, 1, 23, 29, 2, 29, 1, 2, 2, 22, 86, 8, 22, 1, 1, 9, 51, 1, 1, 1, 36,
    23, 15, 22, 1, 1, 8, 10, 15, 3, 1, 1, 36, 44, 15, 50, 30, 93, 9, 43, 15, 15, 93, 23, 1,
    16, 15, 36, 16, 36, 2, 50, 23, 102, 24, 8, 9, 38, 8, 24, 30, 86, 15, 15, 3, 30, 15, 23, 15,
    8, 15, 23, 8, 86, 29, 50, 37, 101, 1, 58, 16, 79, 9, 22, 36, 15, 51]),
  (4899, [24, 93, 66, 2, 8, 16, 51, 1, 1, 16, 15, 43, 3, 59, 15, 15, 1, 1, 36, 23, 22, 23, 8, 15,
    43, 15, 30, 23, 1, 3, 51, 58, 1, 1, 30, 23, 100, 16, 1, 22, 15, 15, 15, 43, 30, 22, 8, 9,
    8, 8, 36, 2, 1, 9, 8, 136, 72, 29, 8, 2, 8, 23, 16, 2, 36, 29, 8, 79, 23, 16, 16, 29,
    15, 15, 29, 30, 22, 58, 1, 22, 36, 38, 29, 1, 1, 65, 22, 29, 51, 1, 1, 1, 43, 8, 72, 1,
    15, 15]),
  (9899, [29, 8, 9, 9, 37, 29, 50, 10, 93, 59, 29, 38, 37, 58, 22, 36, 9, 52, 58, 36, 2, 43, 52, 2,
    16, 58, 37, 31, 45, 29, 8, 23, 23, 86, 1, 29, 29, 43, 8, 8, 29, 51, 29, 16, 43, 15, 30, 8,
    15, 23]),
  (999, [23, 44, 15, 58, 15, 15, 65, 9, 79, 79, 51, 43, 8, 31, 29, 15]),
  (2999, []),
  (4999, [16, 16, 43, 16, 4, 44, 86, 107, 58, 80, 115, 29, 15, 15, 15, 15, 16, 16, 72, 72, 53, 17, 37, 50,
    17, 51, 44])
]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked_14 : batch_14.all validRow = true := by decide +kernel

private def batch_15 : List (Nat × List Nat) := [
  (6999, [45, 22, 22, 36]),
  (8999, [1, 1, 29, 8, 1, 1, 50, 43, 30, 36, 22, 15, 30, 15, 37, 23, 72, 10, 10, 43, 16, 36, 59, 15,
    37, 15, 37, 43, 36, 43, 22, 93, 116, 80, 3, 72, 16, 15, 65, 3]),
  (9999, [2, 30, 51, 50, 50, 50, 29, 72, 79, 36, 36, 36, 36, 9, 1, 93, 66, 15, 2, 15, 50, 2, 37, 51,
    43, 2, 2, 51, 73, 44, 29, 16, 16, 16, 93, 51, 43, 36, 36, 50, 16, 16, 16, 16, 16, 16, 30, 30,
    50, 45, 37, 30, 30, 44, 51, 60, 3, 44, 58])
]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked_15 : batch_15.all validRow = true := by decide +kernel

private def seedRows : List (Nat × List Nat) :=
  batch_0 ++ batch_1 ++ batch_2 ++ batch_3 ++ batch_4 ++ batch_5 ++ batch_6 ++
  batch_7 ++ batch_8 ++ batch_9 ++ batch_10 ++ batch_11 ++ batch_12 ++ batch_13 ++
  batch_14 ++ batch_15

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seeds_eq : grow 1 units 3 = seedRows.map Prod.fst := by rfl

set_option maxRecDepth 8192 in
private theorem seeds_checked : seedRows.all validRow = true := by
  simp only [seedRows, List.all_append,
    checked_0, checked_1, checked_2, checked_3, checked_4, checked_5, checked_6,
    checked_7, checked_8, checked_9, checked_10, checked_11, checked_12, checked_13,
    checked_14, checked_15, Bool.and_self]

theorem OMA.solution : OMA.R_oeis_a391205_R3.H1 := by
  intro n hn limit terminal
  by_contra! avoid
  by_cases n5 : n % 10 = 5
  · exact finite_five limit n5 avoid
  have tail : n % 10 ∈ units := by
    have bound := Nat.mod_lt n (by decide : 0 < 10)
    have n7 : n % 10 ≠ 7 := by
      intro h
      exact avoid 1 (by decide) (seven_at (j := 0) (by simpa using h))
    have n3 : n % 10 ≠ 3 := by
      intro h
      have eq := Nat.pow_mod n 3 10
      rw [h] at eq
      norm_num at eq
      exact avoid 3 (by decide) (seven_at (j := 0) (by simpa using eq))
    simp only [units, List.mem_cons, List.not_mem_nil, or_false]
    omega
  have initial : n % 10 ^ 1 ∈ units := by simpa using tail
  let seed := n % 10 ^ 4
  have mem : seed ∈ seedRows.map Prod.fst := by
    rw [← seeds_eq]
    exact suffix_in_grow avoid initial 3
  obtain ⟨entry, entryMem, eq⟩ := List.mem_map.mp mem
  have valid := (List.all_eq_true.mp seeds_checked) entry entryMem
  have start : n % 10 ^ 4 ∈ [seed] := by simp [seed]
  have final : n ∈ grow 4 [entry.1] 4 := by
    rw [eq]
    have h := suffix_in_grow avoid start 4
    change n % 10 ^ 8 ∈ grow 4 [seed] 4 at h
    rwa [Nat.mod_eq_of_lt limit] at h
  rcases trace_sound valid final with h | h | ⟨k, hk, hit⟩
  · omega
  · omega
  · exact avoid k hk hit
