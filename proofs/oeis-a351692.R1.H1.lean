import OMAReductions.R_oeis_a351692_R1

-- Step oeis-a351692.R1.H1: finite kernel computation
-- Credit: @wqty123

namespace OMA.A351692H1

open OMA.S_oeis_a351692

-- ### Primality certificates

/-- Trial division of `n` by `d, d + 1, ...`, for at most `fuel` divisors, succeeding once
`d * d > n`. Running out of fuel counts as failure. -/
def noDiv (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, d => if n < d * d then true else (n % d != 0) && noDiv n fuel (d + 1)

theorem noDiv_spec (n : ℕ) : ∀ fuel d : ℕ, noDiv n fuel d = true →
    ∀ m : ℕ, d ≤ m → m * m ≤ n → ¬ m ∣ n := by
  intro fuel
  induction fuel with
  | zero => intro d h; simp [noDiv] at h
  | succ fuel ih =>
    intro d h m hdm hmn hdiv
    unfold noDiv at h
    by_cases hlt : n < d * d
    · have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      omega
    · rw [if_neg hlt] at h
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      rcases Nat.eq_or_lt_of_le hdm with rfl | hlt'
      · exact h.1 (Nat.mod_eq_zero_of_dvd hdiv)
      · exact ih (d + 1) h.2 m hlt' hmn hdiv

/-- A sound Boolean primality test. -/
def isPrimeB (n : ℕ) : Bool := decide (2 ≤ n) && noDiv n n 2

theorem isPrimeB_spec {n : ℕ} (h : isPrimeB n = true) : Nat.Prime n := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h2, hd⟩ := h
  by_contra hnp
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  have hne : n ≠ 1 := by omega
  have hmin := (Nat.minFac_prime hne).two_le
  exact noDiv_spec n n 2 hd (Nat.minFac n) hmin (by nlinarith) (Nat.minFac_dvd n)

theorem noDiv_complete (n : ℕ) : ∀ fuel d : ℕ, 1 ≤ fuel → 2 ≤ d →
    n < (d + fuel - 1) ^ 2 →
    (∀ m : ℕ, d ≤ m → 2 ≤ m → m * m ≤ n → ¬ m ∣ n) →
    noDiv n fuel d = true := by
  intro fuel
  induction fuel with
  | zero => intro d hf; omega
  | succ fuel ih =>
    intro d hf hd2 hend hnd
    unfold noDiv
    by_cases hlt : n < d * d
    · rw [if_pos hlt]
    · rw [if_neg hlt]
      have hdnot : ¬ d ∣ n := hnd d le_rfl hd2 (le_of_not_gt hlt)
      have hmod : n % d ≠ 0 := fun hm => hdnot (Nat.dvd_of_mod_eq_zero hm)
      have hfuel : 1 ≤ fuel := by
        rcases fuel with _ | f
        · simp [pow_two] at hend
          omega
        · omega
      have hrec : noDiv n fuel (d + 1) = true := by
        apply ih (d + 1) hfuel (by omega) _ _
        · have heq : d + 1 + fuel - 1 = d + (fuel + 1) - 1 := by omega
          rw [heq]
          exact hend
        · intro m hm h2 hs
          exact hnd m (by omega) h2 hs
      simp [bne_iff_ne, hmod, hrec]

theorem isPrimeB_complete {n : ℕ} (hp : Nat.Prime n) : isPrimeB n = true := by
  have h2 : 2 ≤ n := hp.two_le
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨h2, ?_⟩
  apply noDiv_complete n n 2 (by omega) le_rfl _ _
  · have hs : n < (n + 1) ^ 2 := by nlinarith [hp.pos]
    have heq : 2 + n - 1 = n + 1 := by omega
    rwa [heq]
  · intro m hm h2m hmn hdvd
    rcases hp.eq_one_or_self_of_dvd m hdvd with hme | hme
    · omega
    · subst m
      nlinarith

theorem isPrimeB_iff {n : ℕ} : isPrimeB n = true ↔ Nat.Prime n :=
  ⟨isPrimeB_spec, isPrimeB_complete⟩

/-- `m` has a divisor in `[d, d + fuel)` strictly between `1` and `m`. -/
def hasDiv (m : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => (decide (2 ≤ d) && decide (d < m) && m % d == 0) || hasDiv m f (d + 1)

theorem hasDiv_spec (m : ℕ) : ∀ f d : ℕ, hasDiv m f d = true → ¬ Nat.Prime m := by
  intro f
  induction f with
  | zero => intro d h; simp [hasDiv] at h
  | succ f ih =>
    intro d h hp
    simp only [hasDiv, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨⟨h2, hlt⟩, hmod⟩ | h
    · rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
    · exact ih (d + 1) h hp

/-- Every `m` in `[s, s + c)` is not prime. -/
def allComp (s : ℕ) : ℕ → Bool
  | 0 => true
  | c + 1 => hasDiv (s + c) 64 2 && allComp s c

theorem allComp_spec (s : ℕ) : ∀ c : ℕ, allComp s c = true → ∀ m, s ≤ m → m < s + c → ¬ Nat.Prime m := by
  intro c
  induction c with
  | zero => intro _ m h1 h2; omega
  | succ c ih =>
    intro h m h1 h2
    simp only [allComp, Bool.and_eq_true] at h
    rcases Nat.lt_or_ge m (s + c) with hlt | hge
    · exact ih h.2 m h1 hlt
    · have : m = s + c := by omega
      subst this
      exact hasDiv_spec _ _ _ h.1

/-- Consecutive primes: `q` is prime, `q < q'`, and nothing strictly between is prime. -/
def chainB : List ℕ → Bool
  | [] => true
  | [q] => isPrimeB q
  | q :: q' :: rest => isPrimeB q && decide (q < q') && allComp (q + 1) (q' - q - 1) &&
      chainB (q' :: rest)

theorem count_step {q q' : ℕ} (hq : Nat.Prime q) (hlt : q < q')
    (hgap : ∀ m, q + 1 ≤ m → m < q' → ¬ Nat.Prime m) :
    Nat.count Nat.Prime q' = Nat.count Nat.Prime q + 1 := by
  have key : ∀ t, t ≤ q' - q - 1 → Nat.count Nat.Prime (q + 1 + t) = Nat.count Nat.Prime q + 1 := by
    intro t
    induction t with
    | zero => intro _; rw [Nat.add_zero, Nat.count_succ, if_pos hq]
    | succ t ih =>
      intro ht
      rw [← Nat.add_assoc, Nat.count_succ, if_neg (hgap _ (by omega) (by omega)), ih (by omega)]
  have := key (q' - q - 1) le_rfl
  rwa [show q + 1 + (q' - q - 1) = q' by omega] at this

theorem chainB_spec : ∀ (l : List ℕ) (q i : ℕ), chainB (q :: l) = true → Nat.count Nat.Prime q = i →
    ∀ j < l.length + 1, Nat.Prime ((q :: l).getD j 0) ∧
      Nat.count Nat.Prime ((q :: l).getD j 0) = i + j := by
  intro l
  induction l with
  | nil =>
    intro q i h hc j hj
    have : j = 0 := by simp at hj; omega
    subst this
    exact ⟨isPrimeB_spec (by simpa [chainB] using h), by simpa using hc⟩
  | cons q' rest ih =>
    intro q i h hc j hj
    simp only [chainB, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hp, hlt⟩, hgap⟩, hrest⟩ := h
    have hqp := isPrimeB_spec hp
    have hc' : Nat.count Nat.Prime q' = i + 1 := by
      rw [count_step hqp hlt (fun m h1 h2 => allComp_spec _ _ hgap m h1 (by omega)), hc]
    rcases j with _ | j
    · exact ⟨hqp, by simpa using hc⟩
    · have := ih q' (i + 1) hrest hc' j (by simp at hj ⊢; omega)
      simp only [List.getD_cons_succ]
      rw [show i + (j + 1) = i + 1 + j by omega]
      exact this

-- ### The first 501 primes

/-- The primes up to `2741`, the `399`-th prime (counting from `0`). -/
def L : List ℕ := (List.range 2742).filter isPrimeB

theorem L_chain : chainB L = true ∧ L.length = 400 ∧ L.getD 0 0 = 2 := by decide +kernel

theorem nth_eq (j : ℕ) (hj : j < 400) : Nat.nth Nat.Prime j = L.getD j 0 := by
  obtain ⟨hch, hlen, h0⟩ := L_chain
  have hc2 : Nat.count Nat.Prime 2 = 0 := by decide
  cases hL : L with
  | nil => rw [hL] at hlen; simp at hlen
  | cons q rest =>
    rw [hL] at hch hlen h0
    simp only [List.getD_cons_zero] at h0
    subst h0
    obtain ⟨hp, hc⟩ := chainB_spec rest 2 0 hch hc2 j (by simp at hlen; omega)
    rw [Nat.zero_add] at hc
    conv_lhs => rw [← hc]
    exact Nat.nth_count hp


lemma prime_eq (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ 400) : prime j = L.getD (j - 1) 0 := by
  unfold prime
  exact nth_eq (j - 1) (by omega)

def witnessB (n k : ℕ) : Bool :=
  decide (1 ≤ k ∧ k < n) &&
    isPrimeB (L.getD (n - 1) 0 + 2 * L.getD (n - k - 1) 0) &&
    isPrimeB (L.getD (n - 1) 0 + 2 * L.getD (n + k - 1) 0)

lemma witnessB_iff (n k : ℕ) (hn : n ≤ 200) (hk : k < n) :
    witnessB n k = true ↔ IsWitness n k := by
  unfold witnessB IsWitness
  have hn1 : 1 ≤ n := by omega
  have hk1 : 1 ≤ n - k := by omega
  have hnk : n - k ≤ 400 := by omega
  have hnp : n ≤ 400 := by omega
  have hnkp1 : 1 ≤ n + k := by omega
  have hnkp : n + k ≤ 400 := by omega
  rw [prime_eq n hn1 hnp, prime_eq (n - k) hk1 hnk, prime_eq (n + k) hnkp1 hnkp]
  constructor
  · intro h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨hb, h1b⟩, h2b⟩
    exact ⟨hb.1, hb.2, isPrimeB_spec h1b, isPrimeB_spec h2b⟩
  · intro h
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨h.1, h.2.1⟩, isPrimeB_complete h.2.2.1⟩, isPrimeB_complete h.2.2.2⟩

def anyW (n : ℕ) : Bool := (List.range n).any (witnessB n)

lemma anyW_iff (n : ℕ) (hn : n ≤ 200) : anyW n = true ↔ ∃ k, IsWitness n k := by
  constructor
  · intro h
    obtain ⟨k, hkmem, hkb⟩ := List.any_eq_true.mp h
    have hk : k < n := List.mem_range.mp hkmem
    exact ⟨k, (witnessB_iff n k hn hk).mp hkb⟩
  · rintro ⟨k, hw⟩
    have hk : k < n := hw.2.1
    exact List.any_eq_true.mpr ⟨k, List.mem_range.mpr hk, (witnessB_iff n k hn hk).mpr hw⟩

set_option maxHeartbeats 12000000 in
lemma rows : ∀ n < 201,
    ((1 ≤ n ∧ anyW n = false) ↔
      n ∈ ({1, 5, 7, 14, 16, 17, 18, 19, 33, 34, 43, 54, 77, 78, 80, 101, 127} : Set ℕ)) := by
  intro n hn
  interval_cases n <;> decide +kernel

end OMA.A351692H1

theorem OMA.solution : OMA.R_oeis_a351692_R1.H1 := by
  intro n hn
  have hnot : (¬ ∃ k, OMA.S_oeis_a351692.IsWitness n k) ↔ OMA.A351692H1.anyW n ≠ true := by
    constructor
    · intro hne ht
      exact hne ((OMA.A351692H1.anyW_iff n hn).mp ht)
    · intro ht he
      exact ht ((OMA.A351692H1.anyW_iff n hn).mpr he)
  have hfalse : OMA.A351692H1.anyW n ≠ true ↔ OMA.A351692H1.anyW n = false := by
    cases OMA.A351692H1.anyW n <;> simp
  rw [hnot, hfalse]
  exact OMA.A351692H1.rows n (by omega)
