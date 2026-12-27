import OMAReductions.R_oeis_a136958_R3

-- Credit: @dzako
-- Source: https://lefttosolve.com/r/82948#proofs/oeis-a136958.R3.H1.lean

open OMA.S_oeis_a136958

private def digitsAllowed : List ℕ := [0, 4, 7, 8]

private def fullDigits (n : ℕ) : Bool := (Nat.digits 10 n).all digitsAllowed.contains

private theorem full_digits_iff (n : ℕ) : fullDigits n = true ↔ UsesDigits0478 n := by
  simp [fullDigits, UsesDigits0478, digitsAllowed, List.all_eq_true]

private theorem uses_quotient {n : ℕ} (h : UsesDigits0478 n) (k : ℕ) :
    UsesDigits0478 (n / 10 ^ k) := by
  induction k generalizing n with
  | zero => simpa
  | succ k ih =>
    have one : UsesDigits0478 (n / 10) := by
      by_cases zero : n = 0
      · simp [zero, UsesDigits0478]
      · intro d hd
        apply h
        rw [Nat.digits_def' (by decide) (Nat.pos_of_ne_zero zero)]
        exact List.mem_cons_of_mem _ hd
    have later := ih one
    rw [Nat.div_div_eq_div_mul, ← pow_succ'] at later
    exact later

private theorem digit_allowed {n : ℕ} (h : UsesDigits0478 n) (k : ℕ) :
    n / 10 ^ k % 10 ∈ digitsAllowed := by
  have rest := uses_quotient h k
  by_cases zero : n / 10 ^ k = 0
  · simp [zero, digitsAllowed]
  · unfold digitsAllowed
    have eq := rest (n / 10 ^ k % 10) (by
      rw [Nat.digits_def' (by decide) (Nat.pos_of_ne_zero zero)]
      exact List.mem_cons_self)
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using eq

private def extend (place n : ℕ) : List ℕ :=
  digitsAllowed.filterMap fun d =>
    let m := n + place * d
    if digitsAllowed.contains (m ^ 2 / place % 10) then some m else none

private def grow (start : ℕ) (seeds : List ℕ) : ℕ → List ℕ
  | 0 => seeds
  | k + 1 => (grow start seeds k).flatMap (extend (10 ^ (start + k)))

private theorem suffix_in_grow {n start : ℕ} {seeds : List ℕ}
    (h : IsTerm n) (initial : n % 10 ^ start ∈ seeds) (k : ℕ) :
    n % 10 ^ (start + k) ∈ grow start seeds k := by
  induction k with
  | zero => simpa [grow]
  | succ k ih =>
    let p : ℕ := 10 ^ (start + k)
    let d := n / p % 10
    have next : 10 ^ (start + (k + 1)) = p * 10 := by
      rw [← Nat.add_assoc, pow_succ]
    let m := n % (p * 10)
    have split : n % p + p * d = m := by
      have he := Nat.mod_add_div m p
      dsimp only [m, d] at he ⊢
      rwa [Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self] at he
    have relation : m ^ 2 / p % 10 = n ^ 2 / p % 10 := by
      have eq := congrArg (fun z : ℕ => z / p) (Nat.pow_mod n 2 (p * 10))
      change n ^ 2 % (p * 10) / p = m ^ 2 % (p * 10) / p at eq
      simpa only [Nat.mod_mul_right_div_self] using eq.symm
    have hd : d ∈ digitsAllowed := digit_allowed h.1 (start + k)
    have hm : digitsAllowed.contains (m ^ 2 / p % 10) = true :=
      List.contains_iff_mem.mpr (by rw [relation]; exact digit_allowed h.2 (start + k))
    rw [next, grow]
    apply List.mem_flatMap.mpr
    refine ⟨n % p, ih, ?_⟩
    apply List.mem_filterMap.mpr
    refine ⟨d, hd, ?_⟩
    dsimp only
    rw [split, hm]
    rfl

private def checkSeed (s : ℕ) : Bool :=
  (grow 8 [s] 13).all fun n => (n == 88) || (n == 878) || !(fullDigits (n ^ 2 / 10 ^ 21))

-- Check one branch per index in the computed list of eight-digit suffixes.
-- The list itself is the only source of the seeds.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_at (i : ℕ) (hi : i < 112) :
    checkSeed (((grow 1 [8] 7)[i]?).getD 0) = true := by
  interval_cases i <;> (as_aux_lemma => decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seed_checks : ∀ s ∈ grow 1 [8] 7, checkSeed s = true := by
  intro s hs
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hs
  have len : (grow 1 [8] 7).length = 112 := by decide +kernel
  have bound : i < 112 := by
    rw [← len]
    exact (List.getElem?_eq_some_iff.mp hi).choose
  have cert := seed_at i bound
  rw [hi] at cert
  exact cert

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a136958_R3.H1 := by
  intro n bound endpoint h
  have tail : n % 10 = 8 := by
    have hn := digit_allowed h.1 0
    have hsq := digit_allowed h.2 0
    have mod := Nat.pow_mod n 2 10
    simp only [pow_zero, Nat.div_one, digitsAllowed, List.mem_cons, List.not_mem_nil, or_false] at hn hsq
    rcases hn with h0 | h4 | h7 | h8
    · exact False.elim (endpoint h0)
    · rw [h4] at mod
      norm_num at mod
      omega
    · rw [h7] at mod
      norm_num at mod
      omega
    · exact h8
  have first : n % 10 ^ 1 ∈ ([8] : List ℕ) := by simpa using tail
  let seed := n % 10 ^ 8
  have seed_mem : seed ∈ grow 1 [8] 7 := suffix_in_grow h first 7
  have cert := seed_checks seed seed_mem
  have start : n % 10 ^ 8 ∈ [seed] := by simp [seed]
  have final : n ∈ grow 8 [seed] 13 := by
    have mem := suffix_in_grow h start 13
    change n % 10 ^ 21 ∈ grow 8 [seed] 13 at mem
    rwa [Nat.mod_eq_of_lt bound] at mem
  have ok := (List.all_eq_true.mp cert) n final
  have upper : fullDigits (n ^ 2 / 10 ^ 21) = true := (full_digits_iff _).mpr (uses_quotient h.2 21)
  simpa only [upper, Bool.not_true, Bool.or_false, Bool.or_eq_true, beq_iff_eq] using ok
