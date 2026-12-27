import OMAStatements.S_oeis_a200975

-- Reduction oeis-a200975.R2 of A200975: Numbers on the diagonals in Ulam's spiral.
-- Credit: @teamwong111
-- Uses note #715908 for the diagonal blocks.
-- Uses note #2441527 for the gap criterion.

namespace OMA.R_oeis_a200975_R2

open OMA.S_oeis_a200975

/-!
A record gap is one strictly longer than every gap starting earlier. In each
half of the strip from k² to (k+1)² we need only those records which cross
the right boundary of that half. The two bounds below are sharp in the sense
that their conjunction is equivalent to the original pair of assertions.

At the left endpoint p of a gap d, the criterion is (d - 4)(d - 3) < p,
with natural subtraction. A finite chain of primes certifies this through
p = 201², giving an unconditional proof of the window claim for m ≤ 100.
-/

/-- Records crossing the product of successive integers from the first half. -/
def H1 : Prop :=
  ∀ p q k : ℕ, p.Prime → 40401 < p → q.Prime → p < q →
    (∀ r : ℕ, r.Prime → p < r → q ≤ r) →
    (∀ r : ℕ, r.Prime → r < p → ∃ s : ℕ, s.Prime ∧ r < s ∧ s - r < q - p) →
    k * k ≤ p → p < k * (k + 1) → k * (k + 1) < q → q ≤ p + k + 3

/-- Records crossing the next square from the second half. -/
def H2 : Prop :=
  ∀ p q k : ℕ, p.Prime → 40401 < p → q.Prime → p < q →
    (∀ r : ℕ, r.Prime → p < r → q ≤ r) →
    (∀ r : ℕ, r.Prime → r < p → ∃ s : ℕ, s.Prime ∧ r < s ∧ s - r < q - p) →
    k * (k + 1) < p → p < (k + 1) * (k + 1) → (k + 1) * (k + 1) < q →
    q ≤ p + k + 4

lemma next_prime_after (n : ℕ) :
    ∃ q : ℕ, q.Prime ∧ n < q ∧ ∀ r : ℕ, r.Prime → n < r → q ≤ r := by
  have h := Nat.exists_infinite_primes (n + 1)
  exact ⟨Nat.find h, (Nat.find_spec h).2, (Nat.find_spec h).1,
    fun r hr hnr => Nat.find_min' h ⟨hnr, hr⟩⟩

/-- A record staying inside its half of the strip satisfies the bound
by the length of that half alone. -/
lemma record_bound (h₁ : H1) (h₂ : H2) (p q : ℕ) (hp : p.Prime) (hlarge : 40401 < p)
    (hq : q.Prime) (hpq : p < q) (hn : ∀ r : ℕ, r.Prime → p < r → q ≤ r)
    (hr : ∀ r : ℕ, r.Prime → r < p → ∃ s : ℕ, s.Prime ∧ r < s ∧ s - r < q - p) :
    (q - p - 4) * (q - p - 3) < p := by
  let k := Nat.sqrt p
  have lo : k * k ≤ p := Nat.sqrt_le p
  have hi : p < (k + 1) * (k + 1) := Nat.lt_succ_sqrt p
  have ne : p ≠ k * (k + 1) := by
    intro e
    have he : Even p := by rw [e]; exact Nat.even_mul_succ_self k
    have := hp.even_iff.mp he
    omega
  rcases lt_or_gt_of_ne ne with h | h
  · have cut : q ≤ p + k + 3 := by
      by_cases hc : k * (k + 1) < q
      · exact h₁ p q k hp hlarge hq hpq hn hr lo h hc
      · nlinarith
    have hk : 0 < k := by
      by_contra! hz
      have : k = 0 := by omega
      simp [this] at h
    have lt : (q - p - 4) * (q - p - 3) < k * k :=
      lt_of_le_of_lt (Nat.mul_le_mul_left _ (show q - p - 3 ≤ k by omega))
        (Nat.mul_lt_mul_of_pos_right (show q - p - 4 < k by omega) hk)
    exact lt.trans_le lo
  · have cut : q ≤ p + k + 4 := by
      by_cases hc : (k + 1) * (k + 1) < q
      · exact h₂ p q k hp hlarge hq hpq hn hr h hi hc
      · nlinarith
    exact lt_of_le_of_lt (Nat.mul_le_mul (by omega : q - p - 4 ≤ k)
      (by omega : q - p - 3 ≤ k + 1)) h

/-- A chain need not contain all primes. Each consecutive prime gap
starting in its range fits inside one of the certified links. -/
lemma chain_bound (p q : ℕ) (hn : ∀ r : ℕ, r.Prime → p < r → q ≤ r)
    (x : ℕ) (xs : List ℕ) (hx : x ≤ p)
    (hc : (x :: xs).IsChain (fun u v =>
      (2 ≤ v ∧ ∀ t < Nat.sqrt v + 1, 2 ≤ t → ¬ t ∣ v) ∧ (v-u-4)*(v-u-3) < u))
    (hl : ∃ z ∈ x :: xs, p < z) : (q-p-4)*(q-p-3) < p := by
  induction xs generalizing x with
  | nil =>
    obtain ⟨z,hz,h⟩ := hl
    simp only [List.mem_singleton] at hz
    omega
  | cons y ys ih =>
    obtain ⟨⟨hy, hb⟩, ht⟩ := List.isChain_cons_cons.mp hc
    by_cases h : p < y
    · have hpr : y.Prime := Nat.prime_def_le_sqrt.mpr
        ⟨hy.1, fun t ht hty => hy.2 t (by omega) ht⟩
      have := hn y hpr h
      exact lt_of_le_of_lt (Nat.mul_le_mul (show q-p-4 ≤ y-x-4 by omega)
        (show q-p-3 ≤ y-x-3 by omega)) (hb.trans_le hx)
    · apply ih y (by omega) ht
      obtain ⟨z,hz,hp⟩ := hl
      exact ⟨z, (List.mem_cons.mp hz).resolve_left (by omega), hp⟩

/- This certificate uses only primality and arithmetic checked by the kernel. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma small_bound (p q : ℕ) (hp : p.Prime) (hsmall : p ≤ 40401)
    (hn : ∀ r : ℕ, r.Prime → p < r → q ≤ r) : (q-p-4)*(q-p-3) < p := by
  let xs : List ℕ :=
    [5, 7, 13, 19, 23, 31, 37, 43, 53, 61, 71, 79, 89, 101, 113, 127, 139, 151, 163, 179, 193,
     199, 211, 229, 241, 257, 271, 283, 293, 313, 331, 349, 367, 389, 409, 431, 449, 467, 491,
     509, 523, 547, 571, 593, 619, 647, 673, 701, 727, 757, 787, 811, 839, 863, 887, 919, 947,
     977, 1009, 1039, 1069, 1103, 1129, 1163, 1193, 1231, 1259, 1297, 1327, 1361, 1399, 1439,
     1471, 1511, 1553, 1583, 1621, 1663, 1699, 1741, 1783, 1823, 1867, 1913, 1951, 1997, 2039,
     2087, 2131, 2179, 2221, 2269, 2311, 2357, 2399, 2447, 2477, 2521, 2557, 2609, 2663, 2713,
     2767, 2819, 2861, 2917, 2971, 3023, 3079, 3137, 3191, 3229, 3271, 3331, 3391, 3449, 3511,
     3571, 3631, 3691, 3739, 3803, 3863, 3923, 3989, 4051, 4111, 4177, 4243, 4297, 4363, 4423,
     4493, 4561, 4621, 4691, 4759, 4831, 4903, 4973, 5039, 5113, 5179, 5237, 5309, 5381, 5449,
     5521, 5591, 5669, 5743, 5821, 5897, 5953, 6029, 6101, 6173, 6247, 6329, 6397, 6473, 6553,
     6637, 6719, 6803, 6883, 6967, 7043, 7129, 7213, 7297, 7369, 7457, 7541, 7621, 7703, 7793,
     7883, 7963, 8053, 8123, 8209, 8297, 8389, 8467, 8543, 8629, 8719, 8807, 8893, 8971, 9067,
     9161, 9257, 9349, 9439, 9539, 9631, 9721, 9817, 9907, 10009, 10111, 10211, 10313, 10399,
     10501, 10601, 10691, 10789, 10891, 10993, 11093, 11197, 11299, 11399, 11503, 11597, 11701,
     11807, 11909, 12011, 12119, 12227, 12329, 12437, 12547, 12659, 12763, 12853, 12967, 13063,
     13177, 13291, 13399, 13513, 13627, 13729, 13841, 13933, 14051, 14173, 14293, 14411, 14533,
     14657, 14779, 14897, 15017, 15139, 15263, 15383, 15497, 15619, 15739, 15859, 15973, 16097,
     16223, 16349, 16477, 16607, 16729, 16843, 16963, 17093, 17209, 17341, 17471, 17599, 17729,
     17863, 17989, 18121, 18257, 18379, 18517, 18637, 18773, 18913, 19051, 19183, 19319, 19457,
     19597, 19739, 19867, 20011, 20149, 20287, 20431, 20563, 20707, 20849, 20983, 21121, 21269,
     21407, 21529, 21673, 21821, 21961, 22111, 22259, 22409, 22549, 22699, 22853, 23003, 23143,
     23297, 23447, 23603, 23753, 23909, 24061, 24203, 24359, 24517, 24677, 24821, 24979, 25127,
     25261, 25423, 25583, 25741, 25903, 26053, 26209, 26371, 26513, 26669, 26833, 26993, 27143,
     27299, 27457, 27617, 27779, 27947, 28111, 28279, 28447, 28619, 28789, 28961, 29131, 29303,
     29473, 29641, 29803, 29959, 30133, 30307, 30469, 30643, 30817, 30983, 31159, 31337, 31517,
     31687, 31859, 32029, 32203, 32381, 32563, 32719, 32887, 33071, 33247, 33427, 33613, 33797,
     33967, 34147, 34327, 34513, 34693, 34877, 35059, 35227, 35407, 35597, 35771, 35963, 36151,
     36343, 36529, 36721, 36913, 37097, 37277, 37463, 37657, 37853, 38047, 38239, 38431, 38629,
     38821, 39019, 39217, 39409, 39607, 39799, 39989, 40189, 40387, 40591]
  apply chain_bound p q hn 2 xs hp.two_le
  · unfold xs
    decide +kernel
  · refine ⟨40591, ?_, by omega⟩
    unfold xs
    decide +kernel

/-- A non-record inherits the bound from an earlier gap at least as long. -/
lemma gap_bound (h₁ : H1) (h₂ : H2) (p : ℕ) :
    ∀ q : ℕ, p.Prime → q.Prime → p < q → (∀ r : ℕ, r.Prime → p < r → q ≤ r) →
      (q - p - 4) * (q - p - 3) < p := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro q hp hq hpq hn
    by_cases hlarge : 40401 < p
    · by_cases hr : ∀ r : ℕ, r.Prime → r < p →
          ∃ s : ℕ, s.Prime ∧ r < s ∧ s - r < q - p
      · exact record_bound h₁ h₂ p q hp hlarge hq hpq hn hr
      · push Not at hr
        obtain ⟨r, hpr, hrp, hlong⟩ := hr
        obtain ⟨s, hs, hrs, hns⟩ := next_prime_after r
        have hd : q - p ≤ s - r := hlong s hs hrs
        have hb := ih r hrp s hpr hs hrs hns
        exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.sub_le_sub_right hd 4)
          (Nat.sub_le_sub_right hd 3)) (hb.trans hrp)
    · exact small_bound p q hp (by omega) hn

/-- A missed window would give a gap of at least 2m+4 starting strictly
below 2m(2m+1). The parity of odd primes accounts for the extra unit. -/
lemma window_of_bound (m j : ℕ) (hm : 1 ≤ m)
    (hj : (2 * m - 1) ^ 2 + 1 ≤ j) (hj' : j ≤ (2 * m + 1) ^ 2)
    (hb : ∀ p q : ℕ, p ≤ j → p.Prime → q.Prime → p < q →
      (∀ r : ℕ, r.Prime → p < r → q ≤ r) → (q - p - 4) * (q - p - 3) < p) :
    ∃ p : ℕ, p.Prime ∧ j - 2 * m - 1 ≤ p ∧ p ≤ j := by
  have hj2 : 2 ≤ j := by
    have t := Nat.pow_le_pow_left (show 1 ≤ 2 * m - 1 by omega) 2
    omega
  by_cases hj3 : 3 ≤ j
  · let p := Nat.findGreatest Nat.Prime j
    have hp : p.Prime := Nat.findGreatest_spec (P := Nat.Prime) hj3 Nat.prime_three
    have hp3 : 3 ≤ p := Nat.le_findGreatest hj3 Nat.prime_three
    have hpj : p ≤ j := Nat.findGreatest_le _
    obtain ⟨q, hq, hpq, hn⟩ := next_prime_after p
    have hjq : j < q := by
      by_contra! h
      exact (Nat.not_le_of_lt hpq) (Nat.le_findGreatest h hq)
    refine ⟨p, hp, ?_, hpj⟩
    by_contra! hf
    have hd : 2 * m + 4 ≤ q - p := by
      obtain ⟨u, hu⟩ := hp.odd_of_ne_two (by omega)
      obtain ⟨v, hv⟩ := hq.odd_of_ne_two (by omega)
      omega
    have hl := lt_of_le_of_lt (Nat.mul_le_mul (by omega : 2 * m ≤ q - p - 4)
        (by omega : 2 * m + 1 ≤ q - p - 3)) (hb p q hpj hp hq hpq hn)
    have : p + 2 * m + 2 ≤ j := by omega
    nlinarith
  · exact ⟨2, Nat.prime_two, by omega, hj2⟩

/-- The first 100 layers, independently of both hypotheses. -/
lemma first_hundred (m : ℕ) (hm : 1 ≤ m) (hm' : m ≤ 100)
    (j : ℕ) (hj : (2 * m - 1) ^ 2 + 1 ≤ j) (hj' : j ≤ (2 * m + 1) ^ 2) :
    ∃ p : ℕ, p.Prime ∧ j - 2 * m - 1 ≤ p ∧ p ≤ j := by
  apply window_of_bound m j hm hj hj'
  intro p q hpj hp _ _ hn
  have := Nat.pow_le_pow_left (show 2 * m + 1 ≤ 201 by omega) 2
  exact small_bound p q hp (by omega) hn

/-- Necessity of the gap bound, by using the window at the last odd
integer before q in the event of a violation. -/
lemma bound_of_windows (w : ∀ m : ℕ, 1 ≤ m → ∀ j : ℕ,
    (2*m-1)^2+1 ≤ j → j ≤ (2*m+1)^2 →
    ∃ p : ℕ, p.Prime ∧ j-2*m-1 ≤ p ∧ p ≤ j)
    (p q : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (hq : q.Prime) (hpq : p < q)
    (hnext : ∀ r : ℕ, r.Prime → p < r → q ≤ r) : (q-p-4)*(q-p-3) < p := by
  by_contra! h
  obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
  obtain ⟨b, hb⟩ := hq.odd_of_ne_two (by omega)
  have hd : 6 ≤ q-p := by
    by_contra! hd
    have := Nat.mul_le_mul (show q-p-4 ≤ 1 by omega) (show q-p-3 ≤ 2 by omega)
    omega
  -- The last odd integer before q lies in a layer of index at most M.
  let M := (q-p-4)/2
  have hM : q-p-4 = 2*M := by unfold M; omega
  rw [hM, show q-p-3 = 2*M+1 by omega] at h
  have hlt : p < 2*M*(2*M+1) := by
    rw [mul_assoc 2 M] at h ⊢
    omega
  have hj : q-2 ≤ (2*M+1)^2 := by
    nlinarith only [hlt, show q-2 = p+2*M+2 by omega]
  have hex : ∃ k : ℕ, q-2 ≤ (2*k+1)^2 := ⟨M,hj⟩
  let m := Nat.find hex
  have hupper : q-2 ≤ (2*m+1)^2 := Nat.find_spec hex
  have hmax : m ≤ M := Nat.find_min' hex hj
  have hm : 1 ≤ m := by
    by_contra! hm
    rw [show m = 0 by omega] at hupper
    norm_num at hupper
    omega
  have hlower : (2*m-1)^2+1 ≤ q-2 := by
    have hmin : ¬ q-2 ≤ (2*(m-1)+1)^2 := Nat.find_min hex (show m-1 < m by omega)
    rw [show 2*(m-1)+1 = 2*m-1 by omega] at hmin
    omega
  obtain ⟨r,hr,hl,hu⟩ := w m hm _ hlower hupper
  have := hnext r hr (by omega)
  omega

/-- Both subproblems are also necessary. -/
lemma records_iff_windows : H1 ∧ H2 ↔
    ∀ m : ℕ, 1 ≤ m → ∀ j : ℕ, (2 * m - 1) ^ 2 + 1 ≤ j → j ≤ (2 * m + 1) ^ 2 →
      ∃ p : ℕ, p.Prime ∧ j - 2 * m - 1 ≤ p ∧ p ≤ j := by
  constructor
  · rintro ⟨h₁, h₂⟩
    intro m hm j hj hj'
    exact window_of_bound m j hm hj hj' (fun p q _ => gap_bound h₁ h₂ p q)
  intro w
  constructor
  · intro p q k hp hlarge hq hpq hn _ _ hu _
    have hb := bound_of_windows w p q hp (by omega) hq hpq hn
    by_contra! he
    have := Nat.mul_le_mul (show k ≤ q - p - 4 by omega) (show k + 1 ≤ q - p - 3 by omega)
    omega
  · intro p q k hp hlarge hq hpq hn _ _ hu _
    have hb := bound_of_windows w p q hp (by omega) hq hpq hn
    by_contra! he
    have := Nat.mul_le_mul (show k + 1 ≤ q - p - 4 by omega) (show k + 1 ≤ q - p - 3 by omega)
    omega

/-- Selcoe’s second conjecture implies the first. -/
lemma diagonal_of_windows (w : ∀ m : ℕ, 1 ≤ m → ∀ j : ℕ,
    (2*m-1)^2+1 ≤ j → j ≤ (2*m+1)^2 →
    ∃ p : ℕ, p.Prime ∧ j-2*m-1 ≤ p ∧ p ≤ j) :
    ∀ n : ℕ, 1 ≤ n → ∃ p : ℕ, p.Prime ∧ a n ≤ p ∧ p ≤ a (n+1) := by
  have hi : (Set.ofPred OnDiag).Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro r
    refine ⟨4*(r+1)*r + 2*0*(r+1) + 1, Or.inr ⟨r+1, 0, by omega, by decide, ?_⟩, ?_⟩
    · rw [Nat.add_sub_cancel]
    · nlinarith
  have block : ∀ z, OnDiag z → ∃ t j : ℕ,
      z = (2*t+1)^2 + 2*j*(t+1) ∧ z + 2*(t+1) ≤ (2*(t+1)+1)^2 := by
    rintro z (rfl | ⟨k,j,hk,hj,rfl⟩)
    · exact ⟨0,0,by decide,by decide⟩
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    rw [Nat.succ_sub_one, Nat.succ_eq_add_one]
    refine ⟨t,j,by ring,?_⟩
    nlinarith only [Nat.mul_le_mul_right (t+1) (show j ≤ 3 by omega)]
  intro n hn
  obtain ⟨t,j,hx,bx⟩ := block (a n) (Nat.nth_mem_of_infinite hi _)
  obtain ⟨u,l,hy,by'⟩ := block (a (n+1)) (Nat.nth_mem_of_infinite hi _)
  have hxy : a n < a (n+1) := Nat.nth_strictMono hi (show n-1 < n+1-1 by omega)
  -- Every larger diagonal is at least a full step away.
  have gap : a n + 2*(t+1) ≤ a (n+1) := by
    rcases lt_trichotomy t u with h | rfl | h
    · have := Nat.pow_le_pow_left (show 2*(t+1)+1 ≤ 2*u+1 by omega) 2
      omega
    · have hj : j < l := by
        by_contra! h
        have := Nat.mul_le_mul_right (t+1) (show 2*l ≤ 2*j by omega)
        omega
      nlinarith only [hx, hy, Nat.mul_le_mul_right (t+1) (show j+1 ≤ l from hj)]
    · have := Nat.pow_le_pow_left (show 2*(u+1)+1 ≤ 2*t+1 by omega) 2
      omega
  by_cases h : a n ≤ 3
  · by_cases h' : a n ≤ 2
    · exact ⟨2, Nat.prime_two, h', by omega⟩
    · exact ⟨3, Nat.prime_three, by omega, by omega⟩
  have lo : (2*(t+1)-1)^2+1 ≤ a n + 2*(t+1) := by
    rw [show 2*(t+1)-1 = 2*t+1 by omega]
    omega
  obtain ⟨p,hp,pl,pu⟩ := w (t+1) (by omega) _ lo bx
  refine ⟨p, hp, ?_, pu.trans gap⟩
  -- The one extra point of the window is even and greater than two.
  by_contra! hlt
  have he : Even p := by
    refine ⟨2*t*(t+1) + j*(t+1), ?_⟩
    nlinarith only [hx, show p+1 = a n by omega]
  have := hp.even_iff.mp he
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a200975.main := by
  intro h₁ h₂
  have w := records_iff_windows.mp ⟨h₁, h₂⟩
  exact ⟨diagonal_of_windows w, w⟩

end OMA.R_oeis_a200975_R2
