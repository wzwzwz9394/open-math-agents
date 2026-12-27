import OMAReductions.R_OeisA234246_conjecture_3_R1_H2_R1_H1_R1_H4_R1

-- Step OeisA234246.conjecture_3.R1.H2.R1.H1.R1.H4.R1.H1
-- Credit: @huynd2210
-- Source: https://oeis.org/A234246 (comment (ii))

/-
Six large primes suffice for the fifty multiples of six in this interval.
For each we give a Lucas certificate, choosing primes whose predecessors
factor into small primes. We do not need the exclusion of summands ≤ 128.
-/

namespace ShortSums

private def power (p a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, n =>
    let t := power p a k (n / 2)
    if n % 2 = 0 then t * t % p else t * t * a % p

private theorem cast_power (p a k n : ℕ) (h : n < 2 ^ k) :
    (power p a k n : ZMod p) = (a : ZMod p) ^ n := by
  induction k generalizing n with
  | zero =>
    have : n = 0 := by rw [pow_zero] at h; omega
    simp [power, this]
  | succ k ih =>
    rw [pow_succ] at h
    have hh := ih (n / 2) (by omega)
    rw [power]
    split
    · rw [ZMod.natCast_mod, Nat.cast_mul, hh, ← pow_add]
      congr 1
      omega
    · rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul, hh, ← pow_add, ← pow_succ]
      congr 1
      omega

private theorem member {q : ℕ} (hq : q.Prime) (l : List ℕ)
    (hl : ∀ r ∈ l, Nat.Prime r) (hd : q ∣ l.prod) : q ∈ l := by
  induction l with
  | nil => exact (hq.not_dvd_one (by simpa using hd)).elim
  | cons r rs ih =>
    rw [List.prod_cons, hq.dvd_mul] at hd
    rcases hd with h | h
    · exact List.mem_cons.mpr (.inl ((Nat.dvd_prime (hl r (by simp))).mp h |>.resolve_left hq.ne_one))
    · exact List.mem_cons.mpr (.inr (ih (fun s hs => hl s (by simp [hs])) h))

private def trial (p : ℕ) : Bool :=
  decide (2 ≤ p ∧ ∀ m < p.sqrt + 1, 2 ≤ m → ¬m ∣ p)

private theorem checked {p : ℕ} (h : trial p = true) : p.Prime := by
  unfold trial at h
  obtain ⟨hl, hd⟩ := of_decide_eq_true h
  exact Nat.prime_def_le_sqrt.mpr ⟨hl, fun m lo hi => hd m (Nat.lt_succ_of_le hi) lo⟩

private theorem certify (p a : ℕ) (f : List ℕ)
    (h : p - 1 < 2 ^ 64 ∧ f.prod = p - 1 ∧ power p a 64 (p - 1) = 1 ∧
      ∀ q ∈ f, trial q = true ∧ power p a 64 ((p - 1) / q) % p ≠ 1 % p) :
    p.Prime := by
  obtain ⟨hb, hf, he, ht⟩ := h
  apply lucas_primality p (a : ZMod p)
  · rw [← cast_power p a _ _ hb, he, Nat.cast_one]
  intro q hq hd
  rw [← hf] at hd
  have hm := member hq f (fun r hr => checked (ht r hr).1) hd
  rw [← cast_power p a 64 _ (lt_of_le_of_lt (Nat.div_le_self _ _) hb)]
  intro hbad
  apply (ht q hm).2
  exact (ZMod.natCast_eq_natCast_iff' _ 1 p).mp (by simpa using hbad)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem prime1 : Nat.Prime 3999999999999982301 :=
  certify 3999999999999982301 2 [2, 2, 5, 5, 7, 23, 179, 733, 26423, 71663] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem prime2 : Nat.Prime 3999999999999858433 :=
  certify 3999999999999858433 11 [2, 2, 2, 2, 2, 2, 2, 2, 3, 17, 179, 983, 29501, 59021] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem prime3 : Nat.Prime 3999999999999991213 :=
  certify 3999999999999991213 2 [2, 2, 3, 3, 43, 257, 313, 1297, 1693, 14629] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem prime4 : Nat.Prime 3999999999999852707 :=
  certify 3999999999999852707 5 [2, 11, 13, 1151, 11969, 31469, 32261] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem prime5 : Nat.Prime 3999999999999922901 :=
  certify 3999999999999922901 2 [2, 2, 5, 5, 149, 1201, 3119, 5869, 12211] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem prime6 : Nat.Prime 3999999999999641843 :=
  certify 3999999999999641843 2 [2, 41, 179, 367, 8501, 8867, 9851] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem cover : OMA.R_OeisA234246_conjecture_3_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro e hlo hhi heven _ hthree
  obtain ⟨m, hm⟩ := heven
  obtain ⟨d, hd⟩ := hthree
  have eq : e = 6 * (d / 2) := by omega
  obtain ⟨i, hi, rfl⟩ : ∃ i : ℕ, i < 50 ∧ e = 4000000000000000002 + 6 * i := by
    refine ⟨d / 2 - 666666666666666667, ?_, ?_⟩ <;> omega
  interval_cases i
  · exact ⟨77101, 3999999999999922901, checked (by decide +kernel), prime5, by decide, rfl, Or.inr (by decide)⟩
  · exact ⟨17707, 3999999999999982301, checked (by decide +kernel), prime1, by decide, rfl, Or.inr (by decide)⟩
  · exact ⟨17713, 3999999999999982301, checked (by decide +kernel), prime1, by decide, rfl, Or.inr (by decide)⟩
  · exact ⟨141587, 3999999999999858433, checked (by decide +kernel), prime2, by decide, rfl, Or.inr (by decide)⟩
  · exact ⟨147319, 3999999999999852707, checked (by decide +kernel), prime4, by decide, rfl, Or.inr (by decide)⟩
  · exact ⟨8819, 3999999999999991213, checked (by decide +kernel), prime3, by decide, rfl, Or.inr (by decide)⟩
  · exact ⟨17737, 3999999999999982301, checked (by decide +kernel), prime1, by decide, rfl, Or.inr (by decide)⟩
  · exact ⟨8831, 3999999999999991213, checked (by decide +kernel), prime3, by decide, rfl, Or.inr (by decide)⟩
  · exact ⟨17749, 3999999999999982301, checked (by decide +kernel), prime1, by decide, rfl, Or.inr (by decide)⟩
  · exact ⟨141623, 3999999999999858433, checked (by decide +kernel), prime2, by decide, rfl, Or.inr (by decide)⟩
  · exact ⟨17761, 3999999999999982301, checked (by decide +kernel), prime1, by decide, rfl, Or.inr (by decide)⟩
  · exact ⟨77167, 3999999999999922901, checked (by decide +kernel), prime5, by decide, rfl, Or.inr (by decide)⟩
  · exact ⟨8861, 3999999999999991213, checked (by decide +kernel), prime3, by decide, rfl, Or.inr (by decide)⟩
  · exact ⟨8867, 3999999999999991213, checked (by decide +kernel), prime3, by decide, rfl, Or.inr (by decide)⟩
  · exact ⟨141653, 3999999999999858433, checked (by decide +kernel), prime2, by decide, rfl, Or.inr (by decide)⟩
  · exact ⟨17791, 3999999999999982301, checked (by decide +kernel), prime1, by decide, rfl, Or.inr (by decide)⟩
  · exact ⟨147391, 3999999999999852707, checked (by decide +kernel), prime4, by decide, rfl, Or.inr (by decide)⟩
  · exact ⟨141671, 3999999999999858433, checked (by decide +kernel), prime2, by decide, rfl, Or.inr (by decide)⟩
  · exact ⟨141677, 3999999999999858433, checked (by decide +kernel), prime2, by decide, rfl, Or.inr (by decide)⟩
  · exact ⟨147409, 3999999999999852707, checked (by decide +kernel), prime4, by decide, rfl, Or.inr (by decide)⟩
  · exact ⟨141689, 3999999999999858433, checked (by decide +kernel), prime2, by decide, rfl, Or.inr (by decide)⟩
  · exact ⟨17827, 3999999999999982301, checked (by decide +kernel), prime1, by decide, rfl, Or.inr (by decide)⟩
  · exact ⟨358291, 3999999999999641843, checked (by decide +kernel), prime6, by decide, rfl, Or.inr (by decide)⟩
  · exact ⟨17839, 3999999999999982301, checked (by decide +kernel), prime1, by decide, rfl, Or.inr (by decide)⟩
  · exact ⟨8933, 3999999999999991213, checked (by decide +kernel), prime3, by decide, rfl, Or.inr (by decide)⟩
  · exact ⟨17851, 3999999999999982301, checked (by decide +kernel), prime1, by decide, rfl, Or.inr (by decide)⟩
  · exact ⟨147451, 3999999999999852707, checked (by decide +kernel), prime4, by decide, rfl, Or.inr (by decide)⟩
  · exact ⟨17863, 3999999999999982301, checked (by decide +kernel), prime1, by decide, rfl, Or.inr (by decide)⟩
  · exact ⟨77269, 3999999999999922901, checked (by decide +kernel), prime5, by decide, rfl, Or.inr (by decide)⟩
  · exact ⟨8963, 3999999999999991213, checked (by decide +kernel), prime3, by decide, rfl, Or.inr (by decide)⟩
  · exact ⟨17881, 3999999999999982301, checked (by decide +kernel), prime1, by decide, rfl, Or.inr (by decide)⟩
  · exact ⟨147481, 3999999999999852707, checked (by decide +kernel), prime4, by decide, rfl, Or.inr (by decide)⟩
  · exact ⟨141761, 3999999999999858433, checked (by decide +kernel), prime2, by decide, rfl, Or.inr (by decide)⟩
  · exact ⟨141767, 3999999999999858433, checked (by decide +kernel), prime2, by decide, rfl, Or.inr (by decide)⟩
  · exact ⟨141773, 3999999999999858433, checked (by decide +kernel), prime2, by decide, rfl, Or.inr (by decide)⟩
  · exact ⟨17911, 3999999999999982301, checked (by decide +kernel), prime1, by decide, rfl, Or.inr (by decide)⟩
  · exact ⟨77317, 3999999999999922901, checked (by decide +kernel), prime5, by decide, rfl, Or.inr (by decide)⟩
  · exact ⟨17923, 3999999999999982301, checked (by decide +kernel), prime1, by decide, rfl, Or.inr (by decide)⟩
  · exact ⟨17929, 3999999999999982301, checked (by decide +kernel), prime1, by decide, rfl, Or.inr (by decide)⟩
  · exact ⟨141803, 3999999999999858433, checked (by decide +kernel), prime2, by decide, rfl, Or.inr (by decide)⟩
  · exact ⟨9029, 3999999999999991213, checked (by decide +kernel), prime3, by decide, rfl, Or.inr (by decide)⟩
  · exact ⟨147541, 3999999999999852707, checked (by decide +kernel), prime4, by decide, rfl, Or.inr (by decide)⟩
  · exact ⟨9041, 3999999999999991213, checked (by decide +kernel), prime3, by decide, rfl, Or.inr (by decide)⟩
  · exact ⟨17959, 3999999999999982301, checked (by decide +kernel), prime1, by decide, rfl, Or.inr (by decide)⟩
  · exact ⟨141833, 3999999999999858433, checked (by decide +kernel), prime2, by decide, rfl, Or.inr (by decide)⟩
  · exact ⟨17971, 3999999999999982301, checked (by decide +kernel), prime1, by decide, rfl, Or.inr (by decide)⟩
  · exact ⟨17977, 3999999999999982301, checked (by decide +kernel), prime1, by decide, rfl, Or.inr (by decide)⟩
  · exact ⟨141851, 3999999999999858433, checked (by decide +kernel), prime2, by decide, rfl, Or.inr (by decide)⟩
  · exact ⟨17989, 3999999999999982301, checked (by decide +kernel), prime1, by decide, rfl, Or.inr (by decide)⟩
  · exact ⟨141863, 3999999999999858433, checked (by decide +kernel), prime2, by decide, rfl, Or.inr (by decide)⟩

end ShortSums

theorem OMA.solution : OMA.R_OeisA234246_conjecture_3_R1_H2_R1_H1_R1_H4_R1.H1 := by
  exact ShortSums.cover
