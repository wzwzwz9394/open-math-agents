import OMAReductions.R_oeis_a399375_R1_H2_R1

-- Reduction oeis-a399375.R1.H2.R1.H2.R1 of step oeis-a399375.R1.H2.R1.H2
-- Credit: @billylubanski
-- Source: https://oeis.org/A399375 and https://oeis.org/A364297
-- Written with Codex (GPT-6) for @billylubanski.

/-!
# Removing the two prime-shift searches

The conjecture is due to Antti Karttunen. We use @lightsmite's Lean
formalization, the R1 orbit criterion and @para1lel's prime-power split.
The prime indexing and cube arguments adapt parts of @Cameron-Lyons'
R1.H1 proof as indicated below.

For each zero bit in k record the number of ones strictly to its right.
List these counts from low bits to high bits, then append the total number
of ones minus one. The result is the ordered list of prime indices of the
tree value, with the primes numbered from zero. Two comparable orbits differ
by a constant translation of all the indices.

If t is the first count, subtract t throughout. The resulting list has
the form [0] ++ B ++ [g] with g positive. A prospective collision k must
be the product of the primes with these offsets from some r. Its binary
zeros have positions t+i+offset(i), one for every entry except the last.
In particular t is forced by k+1. Dividing by the full power of two leaves
a test on just the odd part of k+1 and the index gaps. There is no search
over either shift or over t in the two remaining questions.

We also exclude cubes unconditionally. A cube input in a collision would
have a cube tree value, forcing the input into the three noncube residues
2, 4 and 5 modulo 7.
-/

namespace OMA.R_oeis_a399375_R1_H2_R1_H2_R1
open OMA.S_oeis_a399375

-- The binary-tree and prime-shift interpretation is that of the R1
-- reduction for A399375. The index word is ordered from low to high bits.
theorem A003961_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    A003961 (a*b) = A003961 a * A003961 b := by
  unfold A003961
  rw [((Nat.perm_primeFactorsList_mul ha hb).map nextPrime).prod_eq,
    List.map_append, List.prod_append]

theorem A003961_prime {p : ℕ} (hp : p.Prime) : A003961 p = nextPrime p := by
  simp [A003961, Nat.primeFactorsList_prime hp]

theorem prime_iter {p : ℕ} (hp : p.Prime) (n : ℕ) : (A003961^[n] p).Prime := by
  induction n with
  | zero => exact hp
  | succ n ih =>
    rw [Function.iterate_succ_apply', A003961_prime ih]
    exact (Nat.find_spec (Nat.exists_infinite_primes (A003961^[n] p + 1))).2

theorem iter_ne {a : ℕ} (ha : a ≠ 0) (n : ℕ) : A003961^[n] a ≠ 0 := by
  cases n with
  | zero => exact ha
  | succ n =>
    rw [Function.iterate_succ_apply', A003961]
    apply List.prod_ne_zero
    intro hz
    obtain ⟨p, _, h⟩ := List.mem_map.mp hz
    exact (Nat.find_spec (Nat.exists_infinite_primes (p + 1))).2.ne_zero h

theorem iter_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (n : ℕ) :
    A003961^[n] (a*b) = A003961^[n] a * A003961^[n] b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, A003961_mul (iter_ne ha n) (iter_ne hb n),
      Function.iterate_succ_apply', Function.iterate_succ_apply']

private lemma twice_sum (l : List ℕ) (a : ℕ → ℕ) (f g : ℕ → ℕ → ℕ)
    (h : ∀ i t, f i (a t) = g i t * 2) :
    ((l.map a).mapIdx f).sum = (l.mapIdx g).sum * 2 := by
  induction l generalizing f g with
  | nil => simp
  | cons t l ih =>
    rw [List.map_cons, List.mapIdx_cons, List.mapIdx_cons, List.sum_cons, List.sum_cons,
      Nat.add_mul, h]
    rw [ih (fun i => f (i+1)) (fun i => g (i+1)) (fun i u => h (i+1) u)]

private lemma even_sum (l : List ℕ) :
    ((0::l).mapIdx (fun i t => 2^(t+i))).sum =
      1 + (l.mapIdx (fun i t => 2^(t+i))).sum * 2 := by
  rw [List.mapIdx_cons, List.sum_cons]
  have h := twice_sum l id (fun i t => 2^(t+(i+1))) (fun i t => 2^(t+i))
    (by intro i t; simp only [id, ← Nat.add_assoc, pow_succ])
  rw [List.map_id] at h
  rw [h]
  rfl

private lemma odd_sum (l : List ℕ) :
    ((l.map Nat.succ).mapIdx (fun i t => 2^(t+i))).sum =
      (l.mapIdx (fun i t => 2^(t+i))).sum * 2 := by
  apply twice_sum
  intro i t
  rw [Nat.succ_add, pow_succ]

theorem binary_word {k : ℕ} (hk : 0 < k) :
    ∃ (L : List ℕ) (q : ℕ), (L ++ [q]).Pairwise (· ≤ ·) ∧
      L.length = k.bits.count false ∧
      k+1+(L.mapIdx (fun i t => 2^(t+i))).sum = 2^(q+L.length+1) ∧
      A163511 k = ((L ++ [q]).map (fun t => A003961^[t] 2)).prod ∧
      (∀ s : ℕ, A003961^[s] (A163511 k) =
        ((L ++ [q]).map (fun t => A003961^[t+s] 2)).prod) ∧
      ((Odd k ∧ 1 < k) → ∀ t ∈ L ++ [q], 0 < t) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h1 : k = 1
    · subst k
      refine ⟨[], 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp
      · simp [Nat.one_bits]
      · simp
      · rw [A163511]; simp
      · intro s
        rw [A163511]
        simp
      · simp
    let n := k/2
    have hn : 0 < n := by unfold n; omega
    obtain ⟨L, q, hs, hlen, heq, hval, hiter, _⟩ := ih n (by unfold n; omega) hn
    rcases show k = 2*n ∨ k = 2*n+1 by unfold n; omega with ev | od
    · rw [ev]
      have tree : A163511 (2*n) = 2 * A163511 n := by
        rw [A163511]
        simp [show ¬ 2*n ≤ 1 by omega, show 2*n/2 = n by omega]
      have nz : A163511 n ≠ 0 := by
        rw [hval]
        apply List.prod_ne_zero
        intro hz
        obtain ⟨t,_,ht⟩ := List.mem_map.mp hz
        exact iter_ne (by decide : 2 ≠ 0) t ht
      refine ⟨0::L, q, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact List.pairwise_cons.mpr ⟨fun _ _ => Nat.zero_le _, hs⟩
      · simp [Nat.bit0_bits n hn.ne', hlen]
      · rw [even_sum, List.length_cons, show q+(L.length+1)+1 = q+L.length+1+1 by omega,
          pow_succ, ← heq]
        omega
      · rw [tree, hval]
        simp
      · intro s
        rw [tree, iter_mul (by decide : 2 ≠ 0) nz s, hiter s]
        simp only [List.cons_append, List.map_cons, List.prod_cons, Nat.zero_add]
      · rintro ⟨⟨z,hz⟩,_⟩
        omega
    · rw [od]
      have tree : A163511 (2*n+1) = A003961 (A163511 n) := by
        rw [A163511]
        simp [show ¬ 2*n+1 ≤ 1 by omega, show (2*n+1)/2 = n by omega]
      have add : L.map Nat.succ ++ [q+1] = (L ++ [q]).map Nat.succ := by simp
      refine ⟨L.map Nat.succ, q+1, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [add, List.pairwise_map]
        exact hs.imp (fun h => Nat.succ_le_succ h)
      · simp [Nat.bit1_bits, hlen]
      · rw [odd_sum, List.length_map, show q+1+L.length+1 = q+L.length+1+1 by omega,
          pow_succ, ← heq]
        omega
      · rw [tree, add, List.map_map]
        exact hiter 1
      · intro s
        rw [tree, ← Function.iterate_succ_apply, hiter (s+1), add, List.map_map]
        simp only [Function.comp_def, Nat.succ_add, Nat.add_succ]
      · intro _ t ht
        rw [add] at ht
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp ht
        exact Nat.succ_pos _

-- Adapted from @Cameron-Lyons, proofs/oeis-a399375.R1.H1.lean,
-- shift_perm, lower_shift and shift_square_iff. A chosen inverse on prime
-- images replaces the prime-index calculation. No primality test on z is needed.
private theorem undo_prime_shift :
    ∃ f : ℕ → ℕ, (∀ n : ℕ, 0 < n → f (A003961 n) = n) ∧
      ∀ a b : ℕ, a ≠ 0 → b ≠ 0 → f (a*b) = f a * f b := by
  classical
  let g := fun q : ℕ =>
    if h : ∃ p : ℕ, p.Prime ∧ nextPrime p = q then h.choose else 0
  have sep {p q : ℕ} (h : p < q) (hq : q.Prime) : nextPrime p < nextPrime q :=
    Nat.lt_of_le_of_lt (Nat.find_min' (Nat.exists_infinite_primes (p+1)) ⟨h,hq⟩)
      (Nat.find_spec (Nat.exists_infinite_primes (q+1))).1
  have hinv (p : ℕ) (hp : p.Prime) : g (nextPrime p) = p := by
    have h : ∃ q : ℕ, q.Prime ∧ nextPrime q = nextPrime p := ⟨p, hp, rfl⟩
    unfold g
    rw [dif_pos h]
    rcases lt_trichotomy h.choose p with lt | eq | gt
    · exact ((sep lt hp).ne h.choose_spec.2).elim
    · exact eq
    · exact ((sep gt h.choose_spec.1).ne h.choose_spec.2.symm).elim
  refine ⟨fun n => (n.primeFactorsList.map g).prod, ?_, ?_⟩
  · intro n hn
    have perm : (n.primeFactorsList.map nextPrime).Perm (A003961 n).primeFactorsList :=
      Nat.primeFactorsList_unique rfl fun q hq => by
        obtain ⟨p, _, rfl⟩ := List.mem_map.mp hq
        exact (Nat.find_spec (Nat.exists_infinite_primes (p+1))).2
    change ((A003961 n).primeFactorsList.map g).prod = n
    rw [← (perm.map g).prod_eq, List.map_map,
      List.map_congr_left (f := g ∘ nextPrime) (g := id)
        (fun p hp => hinv p (Nat.prime_of_mem_primeFactorsList hp)),
      List.map_id, Nat.prod_primeFactorsList hn.ne']
  · intro a b ha hb
    change ((a*b).primeFactorsList.map g).prod =
      (a.primeFactorsList.map g).prod * (b.primeFactorsList.map g).prod
    rw [((Nat.perm_primeFactorsList_mul ha hb).map g).prod_eq, List.map_append, List.prod_append]

private theorem cube_step {n : ℕ} (hn : 0 < n) :
    (∃ z : ℕ, A003961 n = z^3) ↔ ∃ z : ℕ, n = z^3 := by
  constructor
  · rintro ⟨z, hz⟩
    have hne : A003961 n ≠ 0 := iter_ne hn.ne' 1
    have nz : z ≠ 0 := by rintro rfl; simp [hne] at hz
    obtain ⟨f, hf, mul⟩ := undo_prime_shift
    refine ⟨f z, ?_⟩
    rw [← hf n hn, hz, pow_succ, pow_two, mul _ _ (Nat.mul_ne_zero nz nz) nz, mul _ _ nz nz,
      pow_succ, pow_two]
  · rintro ⟨z, rfl⟩
    have nz : z ≠ 0 := by rintro rfl; simp at hn
    refine ⟨A003961 z, ?_⟩
    rw [pow_succ, pow_two, A003961_mul (Nat.mul_ne_zero nz nz) nz, A003961_mul nz nz,
      pow_succ, pow_two]

theorem shift_cube_iff (n i : ℕ) (hn : 0 < n) :
    (∃ z : ℕ, A003961^[i] n = z^3) ↔ ∃ z : ℕ, n = z^3 := by
  induction i with
  | zero => exact Iff.rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact (cube_step (Nat.pos_of_ne_zero (iter_ne hn.ne' i))).trans ih

-- The oddness proof and binary descent follow the square argument in
-- @Cameron-Lyons' proof of oeis-a399375.R1.H1. For cubes one peels
-- three even levels, and the resulting invariant uses residues modulo 7.
private theorem cube_shift_odd (n : ℕ) : Odd (A003961 n) :=
  List.prod_induction _ (fun _ _ => Odd.mul) odd_one fun _ h => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
    have := (Nat.prime_of_mem_primeFactorsList hp).two_le
    have hnext : p + 1 ≤ nextPrime p ∧ (nextPrime p).Prime :=
      Nat.find_spec (Nat.exists_infinite_primes (p + 1))
    exact hnext.2.odd_of_ne_two (by omega)

private theorem cube_tree_pos (k : ℕ) : 0 < A163511 k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rw [A163511]
    split
    · omega
    · have := ih (k / 2) (by omega)
      split
      · omega
      · exact (cube_shift_odd _).pos

private theorem cube_halve {t : ℕ} (ht : ∃ z : ℕ, 2 * t = z ^ 3) :
    ∃ w : ℕ, t = 4 * w ^ 3 := by
  obtain ⟨z, hz⟩ := ht
  obtain ⟨w, rfl⟩ := Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ z ^ 3 from ⟨t, hz.symm⟩)
  rw [mul_pow, show (2 : ℕ) ^ 3 = 8 by decide] at hz
  exact ⟨w, by omega⟩

private theorem cube_peel {n u : ℕ} (hn : 0 < n) (hu : A163511 n = 2 * u) :
    n = 1 ∧ u = 1 ∨ n % 2 = 0 ∧ A163511 (n / 2) = u := by
  rw [A163511] at hu
  split at hu
  · left
    omega
  · split at hu
    · right
      omega
    · obtain ⟨w, hw⟩ := cube_shift_odd (A163511 (n / 2))
      omega

theorem tree_cube_residue {k : ℕ} (hk : 0 < k) (cu : ∃ z : ℕ, A163511 k = z ^ 3) :
    k % 7 = 2 ∨ k % 7 = 4 ∨ k % 7 = 5 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h1 : k = 1
    · subst k
      have h : ∃ z : ℕ, 2 * 1 = z ^ 3 := by simpa [A163511] using cu
      obtain ⟨s, hs⟩ := cube_halve h
      omega
    rw [A163511, if_neg (by omega)] at cu
    split at cu
    · obtain ⟨w, hw⟩ := cube_halve cu
      rcases cube_peel (show 0 < k / 2 by omega)
          (show A163511 (k / 2) = 2 * (2 * w ^ 3) by omega) with h | ⟨he, ht⟩
      · omega
      rcases cube_peel (show 0 < k / 2 / 2 by omega) ht with h | ⟨he', ht'⟩
      · omega
      have h := ih (k / 2 / 2 / 2) (by omega) (by omega) ⟨w, ht'⟩
      omega
    · have ht := (shift_cube_iff (A163511 (k / 2)) 1 (cube_tree_pos _)).mp
          (by simpa using cu)
      have h := ih (k / 2) (by omega) (by omega) ht
      omega

theorem no_cube {k : ℕ} (hk : Odd k) (hk1 : 1 < k) (cu : ∃ z : ℕ, k = z ^ 3)
    (h : (∃ i, A003961^[i] k = A163511 k) ∨ ∃ i, A003961^[i] (A163511 k) = k) :
    False := by
  have ht : ∃ z : ℕ, A163511 k = z ^ 3 := by
    rcases h with ⟨i, hi⟩ | ⟨i, hi⟩
    · rw [← hi]
      exact (shift_cube_iff k i hk.pos).mpr cu
    · exact (shift_cube_iff (A163511 k) i (cube_tree_pos _)).mp (by rw [hi]; exact cu)
  have hr := tree_cube_residue (show 0 < k by omega) ht
  obtain ⟨z, rfl⟩ := cu
  rw [Nat.pow_mod] at hr
  have bad : ∀ i : Fin 7,
      ((i.val ^ 3) % 7 = 2 ∨ (i.val ^ 3) % 7 = 4 ∨ (i.val ^ 3) % 7 = 5) → False :=
    by decide
  exact bad ⟨z % 7, Nat.mod_lt _ (by decide)⟩ hr

-- The next-prime indexing argument is adapted from @Cameron-Lyons'
-- proof of R1.H1 (receipt 28128).
theorem nP (p : ℕ) : p + 1 ≤ nextPrime p ∧ (nextPrime p).Prime :=
  Nat.find_spec (Nat.exists_infinite_primes (p + 1))

theorem nextPrime_nth (i : ℕ) :
    nextPrime (Nat.nth Nat.Prime i) = Nat.nth Nat.Prime (i + 1) := by
  let p := Nat.nth Nat.Prime i
  have hlt : p < Nat.nth Nat.Prime (i + 1) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self i)
  apply le_antisymm
  · exact Nat.find_min' (Nat.exists_infinite_primes (p + 1)) ⟨hlt, Nat.prime_nth_prime _⟩
  · by_contra! h
    exact (Nat.not_succ_le_self p) ((nP p).1.trans (Nat.le_nth_of_lt_nth_succ h (nP p).2))

theorem iterate_two (i : ℕ) : A003961^[i] 2 = Nat.nth Nat.Prime i := by
  induction i with
  | zero => exact Nat.nth_prime_zero_eq_two.symm
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, A003961_prime (Nat.prime_nth_prime i), nextPrime_nth]

/-- On an arbitrary list of prime indices a shift translates every entry. -/
lemma shift_indices (T : List ℕ) (j : ℕ) :
    A003961^[j] ((T.map (Nat.nth Nat.Prime)).prod) =
      (T.map fun t => Nat.nth Nat.Prime (t+j)).prod := by
  induction j with
  | zero => rfl
  | succ j ih =>
    let f := fun t => Nat.nth Nat.Prime (t+j)
    have primes (p : ℕ) (h : p ∈ T.map f) : p.Prime := by
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp h
      exact Nat.prime_nth_prime _
    have perm : (T.map f).Perm (T.map f).prod.primeFactorsList :=
      Nat.primeFactorsList_unique rfl primes
    rw [Function.iterate_succ_apply', ih]
    change ((T.map f).prod.primeFactorsList.map nextPrime).prod = _
    rw [← (perm.map nextPrime).prod_eq, List.map_map]
    simp only [Function.comp_def, f, nextPrime_nth, Nat.add_succ]

/-- Reading a shift in reverse has no exceptional zero index for an odd label. -/
theorem backwards {k s : ℕ} {T : List ℕ} (hk : Odd k)
    (h : A003961^[s] k = (T.map (Nat.nth Nat.Prime)).prod) :
    (∀ t ∈ T, s < t) ∧ k = (T.map fun t => Nat.nth Nat.Prime (t-s)).prod := by
  let R := k.primeFactorsList.map (Nat.count Nat.Prime)
  have rk : (R.map (Nat.nth Nat.Prime)).prod = k := by
    unfold R
    rw [List.map_map, List.map_congr_left (f := Nat.nth Nat.Prime ∘ Nat.count Nat.Prime) (g := id)
      (fun p hp => Nat.nth_count (Nat.prime_of_mem_primeFactorsList hp)),
      List.map_id, Nat.prod_primeFactorsList hk.pos.ne']
  have pos (r : ℕ) (hr : r ∈ R) : 0 < r := by
    by_contra! low
    have memb := List.mem_map_of_mem (f:=Nat.nth Nat.Prime) hr
    have dv := List.dvd_prod memb
    rw [rk,show r=0 by omega,Nat.nth_prime_zero_eq_two] at dv
    exact (Nat.not_even_iff_odd.mpr hk) (even_iff_two_dvd.mpr dv)
  have eq : (R.map fun r => Nat.nth Nat.Prime (r+s)).prod =
      (T.map (Nat.nth Nat.Prime)).prod := by
    rw [← shift_indices, rk, h]
  have perm : (R.map fun r => Nat.nth Nat.Prime (r+s)).Perm
      (T.map (Nat.nth Nat.Prime)) := by
    refine (Nat.primeFactorsList_unique eq ?_).trans
      (Nat.primeFactorsList_unique rfl ?_).symm
    · intro z hz
      obtain ⟨r,_,rfl⟩ := List.mem_map.mp hz
      exact Nat.prime_nth_prime _
    · intro z hz
      obtain ⟨r,_,rfl⟩ := List.mem_map.mp hz
      exact Nat.prime_nth_prime _
  have ind := perm.map (Nat.count Nat.Prime)
  simp only [List.map_map, Function.comp_def,
    Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime] at ind
  change (R.map (fun r => r+s)).Perm (T.map id) at ind
  rw [List.map_id] at ind
  constructor
  · intro t ht
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (ind.mem_iff.mpr ht)
    have := pos r hr
    omega
  · have eq' := (ind.map (fun t => Nat.nth Nat.Prime (t-s))).prod_eq
    simpa only [List.map_map, Function.comp_def, Nat.add_sub_cancel, rk] using eq'

/-- The forward and backward alternatives lead to the same product,
    parameterized by the least prime index r. -/
theorem origin {k t : ℕ} {T : List ℕ} (hk : Odd k) (pt : 0 < t)
    (mem : t ∈ T) (lo : ∀ u ∈ T, t ≤ u)
    (val : A163511 k = (T.map (fun z => A003961^[z] 2)).prod)
    (hv : ∀ s, A003961^[s] (A163511 k) =
      (T.map (fun z => A003961^[z+s] 2)).prod)
    (rel : (∃ i, A003961^[i] k = A163511 k) ∨ ∃ i, A003961^[i] (A163511 k) = k) :
    ∃ r : ℕ, 0 < r ∧ k = ((T.map (fun z => z-t)).map
      (fun z => Nat.nth Nat.Prime (r+z))).prod := by
  rcases rel with ⟨i,hi⟩ | ⟨i,hi⟩
  · have eq : A003961^[i] k = (T.map (Nat.nth Nat.Prime)).prod := by
      rw [hi, val]
      simp only [iterate_two]
    obtain ⟨greater,back⟩ := backwards hk eq
    have := greater t mem
    refine ⟨t-i,by omega,?_⟩
    rw [back,List.map_map]
    congr 1
    apply List.map_congr_left
    intro u hu
    have := lo u hu
    simp only [Function.comp_def]
    rw [show u-i=t-i+(u-t) by omega]
  · refine ⟨t+i,by omega,?_⟩
    rw [← hi,hv,List.map_map]
    congr 1
    apply List.map_congr_left
    intro u hu
    have := lo u hu
    simp only [Function.comp_def, iterate_two]
    rw [show u+i=t+i+(u-t) by omega]

/-- Pull the common trailing power of two out of the zero mask. -/
lemma factor_mask (L : List ℕ) (t : ℕ) (lo : ∀ u ∈ L, t ≤ u) (j : ℕ) :
    (L.mapIdx (fun i u => 2^(u+(i+j)))).sum =
      2^t * ((L.map (fun u => u-t)).mapIdx (fun i u => 2^(u+(i+j)))).sum := by
  induction L generalizing j with
  | nil => simp
  | cons u L ih =>
    have tu := lo u (by simp)
    have step := ih (fun v hv => lo v (List.mem_cons_of_mem _ hv)) (j+1)
    rw [List.mapIdx_cons, List.map_cons, List.mapIdx_cons, List.sum_cons, List.sum_cons,
      Nat.mul_add]
    congr 1
    · rw [← pow_add, show t+(u-t+(0+j))=u+(0+j) by omega]
    · simpa only [Nat.succ_add, Nat.add_succ] using step

theorem shape {k : ℕ} (hk : Odd k) (np : ¬ IsPrimePow k) (ns : ¬ IsSquare k)
    (len : k.primeFactorsList.length = k.bits.count false + 1)
    (rel : (∃ i, A003961^[i] k = A163511 k) ∨ ∃ i, A003961^[i] (A163511 k) = k) :
    ∃ (r g t : ℕ) (B : List ℕ), 0 < r ∧ 0 < g ∧ 0 < t ∧
      (B ++ [g]).Pairwise (· ≤ ·) ∧
      k = (((0::B) ++ [g]).map (fun z => Nat.nth Nat.Prime (r+z))).prod ∧
      k+1 + 2^t * ((0::B).mapIdx (fun i u => 2^(u+i))).sum =
        2^(t+g+B.length+2) := by
  have hk1 : 1 < k := by
    by_contra! bad
    have h := hk.pos
    exact ns ⟨1,by omega⟩
  obtain ⟨L,q,sort,sz,mask,val,hv,pos⟩ := binary_word hk.pos
  specialize pos ⟨hk,hk1⟩
  cases L with
  | nil =>
    have h1 : k.primeFactorsList.length = 1 := by simpa [← sz] using len
    obtain ⟨p,ep⟩ := List.length_eq_one_iff.mp h1
    have pk := Nat.prod_primeFactorsList hk.pos.ne'
    rw [ep, List.prod_singleton] at pk
    have hp : p.Prime := Nat.prime_of_mem_primeFactorsList (n:=k) (by simp [ep])
    exact False.elim (np ((isPrimePow_nat_iff k).mpr ⟨p,1,hp,by decide,by simpa using pk⟩))
  | cons t L =>
    let T := (t::L) ++ [q]
    have mem : t ∈ T := by simp [T]
    have pt := pos t mem
    have bounds := List.pairwise_cons.mp sort
    have lo (u : ℕ) (h : u ∈ T) : t ≤ u := by
      rcases List.mem_cons.mp h with rfl|hu
      · exact le_rfl
      · exact bounds.1 u hu
    have hi (u : ℕ) (h : u ∈ T) : u ≤ q := by
      rcases List.mem_append.mp h with hu|hu
      · exact (List.pairwise_append.mp sort).2.2 u hu q (by simp)
      · exact (List.mem_singleton.mp hu).le
    obtain ⟨r,pr,prod⟩ := origin hk pt mem lo val hv rel
    have tq : t < q := by
      by_contra! h
      have flat : (T.map (fun z => z-t)).map (fun z => Nat.nth Nat.Prime (r+z)) =
          T.map (fun _ => Nat.nth Nat.Prime r) := by
        rw [List.map_map]
        apply List.map_congr_left
        intro u hu
        have := hi u hu
        simp [Nat.sub_eq_zero_of_le (show u ≤ t by omega)]
      rw [flat, List.map_const', List.prod_replicate] at prod
      exact np ((isPrimePow_nat_iff k).mpr ⟨_,T.length,Nat.prime_nth_prime r,
        by simp [T],prod.symm⟩)
    let B := L.map (fun u => u-t)
    let g := q-t
    have mB : B ++ [g] = (L ++ [q]).map (fun u => u-t) := by simp [B,g]
    have m0 : (0::B) ++ [g] = T.map (fun u => u-t) := by simp [T,B,g]
    refine ⟨r,g,t, B,pr,by unfold g; omega,pt,?_,?_,?_⟩
    · rw [mB,List.pairwise_map]
      exact bounds.2.imp (fun h => Nat.sub_le_sub_right h _)
    · rw [m0]
      exact prod
    · have take := factor_mask (t::L) t
        (fun u hu => lo u (List.mem_append_left _ hu)) 0
      have norm : q+(t::L).length+1 = t+g+B.length+2 := by
        simp only [List.length_cons, B, List.length_map, g]
        omega
      simp only [Nat.add_zero, List.map_cons, Nat.sub_self] at take
      rw [take,norm] at mask
      exact mask

/-- A zero at index 0 makes the reduced mask odd. -/
lemma odd_mask (B : List ℕ) :
    ((0::B).mapIdx (fun i u => 2^(u+i))).sum =
      1 + (B.mapIdx (fun i u => 2^(u+i))).sum * 2 := by
  exact even_sum B

/-- The common trailing exponent is forced by the product alone. -/
theorem normalize (B : List ℕ) (k g t : ℕ)
    (mask : k+1 + 2^t * ((0::B).mapIdx (fun i u => 2^(u+i))).sum =
      2^(t+g+B.length+2)) :
    ordCompl[2] (k+1) + ((0::B).mapIdx (fun i u => 2^(u+i))).sum = 2^(g+B.length+2) ∧
      ordProj[2] (k+1) = 2^t := by
  let m := ((0::B).mapIdx (fun i u => 2^(u+i))).sum
  let h := 2^(g+B.length+2)
  have eq : k+1 + 2^t*m = 2^t*h := by
    unfold h
    rw [← pow_add,show t+(g+B.length+2)=t+g+B.length+2 by omega]
    exact mask
  have le : m ≤ h := Nat.le_of_mul_le_mul_left
    (show 2^t*m ≤ 2^t*h by omega) (Nat.pow_pos (by decide : 0 < (2:ℕ)))
  have fact : k+1 = 2^t*(h-m) := by rw [Nat.mul_sub];omega
  have nd : ¬ 2 ∣ h-m := by
    have odd : m = 1 + (B.mapIdx (fun i u => 2^(u+i))).sum * 2 := odd_mask B
    have even : h = 2^(g+B.length+1) * 2 := by unfold h; rw [pow_succ]
    omega
  have part : ordCompl[2] (k+1) = h-m := by
    rw [fact]
    exact Nat.ordCompl_pow_mul_of_not_dvd t Nat.prime_two nd
  constructor
  · rw [part]
    exact Nat.sub_add_cancel le
  · apply Nat.eq_of_mul_eq_mul_right (Nat.ordCompl_pos 2 (Nat.succ_ne_zero k))
    rw [Nat.ordProj_mul_ordCompl_eq_self, part, ← fact]

lemma pow_two_residue (n : ℕ) : 2^n % 3 = if n%2 = 0 then 1 else 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    split_ifs <;> omega

private lemma large_prime_residue {p : ℕ} (hp : p.Prime) (gt : 3 < p) :
    p%3 = 1 ∨ p%3 = 2 := by
  have bad : p%3 ≠ 0 := by
    intro h
    have := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  omega

/-- The gap of the two prime indices controls their residue classes.
In the odd gap case even the parity of the trailing exponent is forced. -/
theorem pair_residue {p q g t : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lp : 3 < p) (lq : 3 < q) (eq : p*q+1+2^t=2^(t+g+2)) :
    (p%3=q%3 ↔ Odd g) ∧ (Odd g → 2^t % 3 = 2) := by
  have h := congrArg (fun n : ℕ => n%3) eq
  change (p*q+1+2^t)%3=2^(t+g+2)%3 at h
  rw [Nat.add_mod, Nat.add_mod (p*q) 1, Nat.mul_mod p q, pow_two_residue,
    pow_two_residue] at h
  have u := large_prime_residue hp lp
  have v := large_prime_residue hq lq
  simp only [Nat.odd_iff, pow_two_residue]
  rcases u with a | a <;> rcases v with b | b <;>
    rw [a,b] at h ⊢ <;> split_ifs at * <;> omega

private lemma primes_below {B r : ℕ}
    (h : r < ((List.range B).filter fun x => decide x.Prime).length) :
    (((List.range B).filter fun x => decide x.Prime)[r]?).getD 0 = Nat.nth Nat.Prime r := by
  induction B with
  | zero => simp at h
  | succ n ih =>
    rw [List.range_succ, List.filter_append] at h ⊢
    let P := (List.range n).filter fun x => decide x.Prime
    by_cases hi : r < P.length
    · rw [List.getElem?_append_left hi]
      exact ih hi
    have hle := Nat.le_of_not_gt hi
    rw [List.getElem?_append_right hle]
    by_cases hp : n.Prime
    · have hr : r = P.length := by
        simp only [List.length_append, List.filter_cons, decide_eq_true hp, ↓reduceIte,
          List.filter_nil, List.length_cons, List.length_nil] at h
        change r < P.length + (0+1) at h
        omega
      rw [hr]
      have cnt : P.length = Nat.count Nat.Prime n := by
        simp only [P, Nat.count, List.countP_eq_length_filter]
      change ([n].filter fun x => decide x.Prime)[P.length - P.length]?.getD 0 =
        Nat.nth Nat.Prime P.length
      rw [Nat.sub_self,cnt,Nat.nth_count hp]
      simp [hp]
    · simp [hp] at h
      exact (hi h).elim

private lemma prime_cover :
    let P := (List.range 180).filter fun p => decide p.Prime
    37 ≤ P.length ∧ Nat.count Nat.Prime 100 = 25 ∧
    ((List.range 25).all fun r => (List.range 12).all fun d =>
      let y := P[r]?.getD 0 * P[r+(d+1)]?.getD 0 + 1
      let a := 2^(d+1+2) - 1
      let z := y / a
      !(y == a*z && z == 2^z.log2 && decide (2 ≤ z))) = true := by
  decide +kernel

-- Bertrand's theorem supplies a prime strictly between a prime and its double.
-- The upper endpoint is even, so every prime step saves at least one.
theorem prime_step (r : ℕ) :
    Nat.nth Nat.Prime (r+1) < 2 * Nat.nth Nat.Prime r := by
  have hp := Nat.prime_nth_prime r
  obtain ⟨p,hp',hleft,hright⟩ := Nat.exists_prime_lt_and_le_two_mul _ hp.ne_zero
  have hneq : p ≠ 2 * Nat.nth Nat.Prime r := by
    intro eq
    have h2 : 2 ∣ p := ⟨_,eq⟩
    have := (Nat.dvd_prime hp').mp h2
    have := hp.two_le
    omega
  have hlow : Nat.nth Nat.Prime (r+1) ≤ p := by
    by_contra! h
    exact hleft.not_ge (Nat.le_nth_of_lt_nth_succ h hp')
  omega

theorem prime_gap (r g : ℕ) :
    Nat.nth Nat.Prime (r+g) + 2^g ≤ Nat.nth Nat.Prime r * 2^g + 1 := by
  induction g with
  | zero => simp
  | succ g ih =>
    have h := prime_step (r+g)
    rw [← Nat.add_assoc, pow_succ, ← Nat.mul_assoc]
    omega

-- For a collision, replace q by the preceding uniform bound, then use
-- 2^g ≥ 2. Keeping the minus one per iteration improves the linear term.
theorem two_size {p q g t : ℕ} (hg : 0 < g)
    (gap : q + 2^g ≤ p * 2^g + 1)
    (eq : p*q + 1 + 2^t = 2^(t+g+2)) :
    7 * 2^t + p ≤ 2 * p^2 + 1 := by
  have hg' : 2 ≤ 2^g := one_lt_pow₀ (by decide : (1:ℕ)<2) hg.ne'
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hg'
  have h := Nat.mul_le_mul_left p gap
  rw [pow_add, pow_add, hm] at eq
  rw [hm] at h
  by_contra! bad
  have hp : p*p ≤ 4*2^t + p := by
    rw [pow_two] at bad
    omega
  nlinarith only [eq, h, bad, Nat.mul_le_mul_left m hp]

-- For initial prime indices, a 12-step rectangle suffices. A further
-- gap doubles the right side, whereas Bertrand less than doubles q.
theorem two_restriction {r g t : ℕ} (hg : 0 < g) (ht : 0 < t)
    (eq : Nat.nth Nat.Prime r * Nat.nth Nat.Prime (r+g) + 1 + 2^t = 2^(t+g+2)) :
    let p := Nat.nth Nat.Prime r
    25 ≤ r ∧ 100 ≤ p ∧ 7 * 2^t + p ≤ 2*p^2 + 1 ∧ 2^(t+1) < p^2 ∧ 12 ≤ t+g := by
  intro p
  let q := Nat.nth Nat.Prime (r+g)
  let P := (List.range 180).filter (fun p => decide p.Prime)
  obtain ⟨hlen, hcount, test⟩ := prime_cover
  change 37 ≤ P.length at hlen
  have hsize : 7 * 2^t + p ≤ 2*p^2 + 1 := two_size hg (prime_gap r g) eq
  have htwo : 2 ≤ 2^t := one_lt_pow₀ (by decide : (1:ℕ)<2) ht.ne'
  have hr : 25 ≤ r := by
    by_contra! small
    have rp : p < 100 := Nat.nth_lt_of_lt_count (by rw [hcount]; exact small)
    by_cases big : 12 ≤ g
    · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le big
      have hlim : r + 12 < Nat.count Nat.Prime 180 := by
        rw [Nat.count, List.countP_eq_length_filter]
        change r + 12 < P.length
        omega
      have lup : Nat.nth Nat.Prime (r+12) < 180 := Nat.nth_lt_of_lt_count hlim
      have hup := prime_gap (r+12) u
      rw [Nat.add_assoc] at hup
      have pow : 1 ≤ 2^u := Nat.two_pow_pos u
      have hq : Nat.nth Nat.Prime (r+(12+u)) ≤ 180*2^u := by
        have := Nat.mul_le_mul_right (2^u) lup.le
        omega
      have hb := Nat.mul_le_mul rp.le hq
      change p * Nat.nth Nat.Prime (r+(12+u)) + 1 + 2^t = _ at eq
      rw [show t+(12+u)+2 = t+(u+14) by omega, pow_add, pow_add] at eq
      nlinarith only [hb, eq, htwo, pow, Nat.mul_le_mul_left (2^u) htwo]
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hg.ne'
      have h := List.all_eq_true.mp (List.all_eq_true.mp test r
        (List.mem_range.mpr small)) d (List.mem_range.mpr (by omega))
      let y := Nat.nth Nat.Prime r * Nat.nth Nat.Prime (r+(d+1)) + 1
      let a := 2^(d+1+2) - 1
      have hy : y = a * 2^t := by
        have hpos : 1 ≤ 2^(d+1+2) := Nat.two_pow_pos _
        change y + 2^t = 2^(t+(d+1)+2) at eq
        rw [Nat.add_assoc t (d+1) 2, pow_add 2 t (d+1+2), Nat.mul_comm (2^t)] at eq
        unfold a
        apply Nat.add_right_cancel (m:=2^t)
        rw [eq, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hpos]
      have hap : 0 < a := by
        have hlarge : 1 < 2^(d+1+2) := one_lt_pow₀ (by decide : (1:ℕ)<2) (by omega)
        unfold a; omega
      have hz : y / a = 2^t := by rw [hy, Nat.mul_div_cancel_left _ hap]
      have er : P[r]?.getD 0 = Nat.nth Nat.Prime r :=
        primes_below (B:=180) (by change r < P.length; omega)
      have es : P[r+(d+1)]?.getD 0 = Nat.nth Nat.Prime (r+(d+1)) :=
        primes_below (B:=180) (by change r+(d+1) < P.length; omega)
      change (let v := P[r]?.getD 0 * P[r+(d+1)]?.getD 0 + 1
              let z := v / a
              !(v == a*z && z == 2^z.log2 && decide (2 ≤ z))) = true at h
      rw [er,es] at h
      change (!(y == a*(y/a) && y/a == 2^(y/a).log2 && decide (2 ≤ y/a))) = true at h
      rw [hz, hy, Nat.log2_two_pow] at h
      simp [htwo] at h
  have hp : 100 ≤ p :=
    (Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime).mp (by rw [hcount]; exact hr)
  have hq : p ≤ q := Nat.nth_monotone Nat.infinite_setOfPred_prime (Nat.le_add_right r g)
  refine ⟨hr,hp,hsize,?_,?_⟩
  · rw [pow_succ]
    omega
  · by_contra! h
    have mx : 2^(t+g+2) ≤ 2^13 := Nat.pow_le_pow_right (by decide) (by omega)
    have lb := Nat.mul_le_mul hp (hp.trans hq)
    change p*q + 1 + 2^t = _ at eq
    omega

/-- Two prime indices. The odd part of the product plus one
cannot have exactly g+2 consecutive ones. -/
def H1 : Prop :=
  ∀ r g : ℕ, 0 < r → 0 < g →
    let p := Nat.nth Nat.Prime r
    let q := Nat.nth Nat.Prime (r+g)
    let y := p*q+1
    100 ≤ p →
    (p%3 = q%3 ↔ Odd g) →
    (Odd g → ordProj[2] y % 3 = 2) →
    7 * ordProj[2] y + p ≤ 2*p^2 + 1 →
    ordCompl[2] y + 1 ≠ 2^(g+2)

/-- At least three prime indices. Repetitions are allowed.
The first and last offsets are 0 and g. -/
def H2 : Prop :=
  ∀ r g : ℕ, 0 < r → 0 < g → ∀ B : List ℕ, B ≠ [] →
    (B ++ [g]).Pairwise (· ≤ ·) →
    let k := (((0::B) ++ [g]).map (fun z => Nat.nth Nat.Prime (r+z))).prod
    ¬ IsSquare k → (¬ ∃ z : ℕ, k = z^3) →
    ordCompl[2] (k+1) + ((0::B).mapIdx (fun i u => 2^(u+i))).sum ≠
      2^(g+B.length+2)

theorem main : H1 → H2 → OMA.R_oeis_a399375_R1_H2_R1.H2 := by
  intro pairs many k hk np ns len
  have elim (rel : (∃ i, A003961^[i] k = A163511 k) ∨
      ∃ i, A003961^[i] (A163511 k) = k) : False := by
    have hk1 : 1 < k := by
      by_contra! bad
      have := hk.pos
      exact ns ⟨1,by omega⟩
    obtain ⟨r,g,t,B,pr,pg,pt,hord,prod,mask⟩ := shape hk np ns len rel
    obtain ⟨oddPart,proj⟩ := normalize B k g t mask
    by_cases emp : B = []
    · subst B
      let p := Nat.nth Nat.Prime r
      let q := Nat.nth Nat.Prime (r+g)
      have kp : k = p*q := by simpa [p,q] using prod
      have eq : p*q+1+2^t=2^(t+g+2) := by simpa [kp] using mask
      have bounds : 100 ≤ p ∧ 7*2^t+p ≤ 2*p^2+1 := by
        have cut := two_restriction (r:=r) pg pt eq
        exact ⟨cut.2.1,cut.2.2.1⟩
      have lt : p < q := Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
      have mod3 := pair_residue (Nat.prime_nth_prime r) (Nat.prime_nth_prime (r+g))
        (show 3 < p by omega) (show 3 < q by omega) eq
      rw [kp] at proj oddPart
      refine pairs r g pr pg bounds.1 mod3.1 ?_ ?_ ?_
      · intro og
        change ordProj[2] (p*q+1) % 3 = 2
        rw [proj]
        exact mod3.2 og
      · change 7 * ordProj[2] (p*q+1) + p ≤ 2*p^2+1
        rw [proj]
        exact bounds.2
      · simpa [p,q] using oddPart
    · have nc : ¬ ∃ z : ℕ, k = z^3 := fun cu => no_cube hk hk1 cu rel
      rw [prod] at ns nc oddPart
      exact many r g pr pg B emp hord ns nc oddPart
  exact ⟨fun i h => elim (.inl ⟨i,h⟩), fun i h => elim (.inr ⟨i,h⟩)⟩

end OMA.R_oeis_a399375_R1_H2_R1_H2_R1
