import OMAReductions.R_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1

-- Credit: @bigdegenenergy

namespace OMA.P_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1

def smallPrimes (k : ℕ) : Finset ℕ := (Finset.range k).filter Nat.Prime

def smoothIndices (n k : ℕ) : Finset ℕ :=
  (Finset.range k).filter (fun i => ∀ p ∈ (n + i).primeFactors, p < k)

def intervalLCM (k : ℕ) : ℕ := (Finset.Icc 1 (k - 1)).lcm id

def distance (i j : ℕ) : ℕ := max (i - j) (j - i)

def otherSmooth (n k i : ℕ) : Finset ℕ := (smoothIndices n k).erase i

def HasAnchor (n k : ℕ) : Prop :=
  ∃ i ∈ smoothIndices n k, (n + i) ∣ (otherSmooth n k i).lcm (distance i)

private theorem otherSmooth_ne (n k i j : ℕ) (hj : j ∈ otherSmooth n k i) : j ≠ i :=
  (Finset.mem_erase.mp hj).1

private theorem distance_pos {i j : ℕ} (hne : j ≠ i) : 0 < distance i j := by
  unfold distance
  omega

private theorem distanceLCM_dvd (n k i : ℕ) (hi : i ∈ smoothIndices n k) :
    (otherSmooth n k i).lcm (distance i) ∣ intervalLCM k := by
  have hik := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  apply Finset.lcm_dvd
  intro j hj
  have hjk := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).1
  apply Finset.dvd_lcm (f := id)
  exact Finset.mem_Icc.mpr ⟨distance_pos (otherSmooth_ne n k i j hj), by omega⟩

def count (R n : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => Nat.add (count R n j) (cond (Nat.beq (Nat.mod R (Nat.add n j)) 0) 1 0)

theorem count_eq (R n : ℕ) (w : ℕ) :
    ((Finset.range w).filter (fun j => R % (n + j) = 0)).card = count R n w := by
  induction w with
  | zero => simp [count]
  | succ j ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    have hj : j ∉ (Finset.range j).filter (fun a => R % (n + a) = 0) := by simp
    by_cases hh : R % (n + j) = 0
    · have hb : Nat.beq (Nat.mod R (Nat.add n j)) 0 = true := Nat.beq_eq.mpr hh
      simp only [count, hb, cond_true]
      simp [hh, ih, Finset.card_insert_of_notMem hj]
    · have hb : Nat.beq (Nat.mod R (Nat.add n j)) 0 = false := by
        cases he : Nat.beq (Nat.mod R (Nat.add n j)) 0
        · rfl
        · exact (hh (Nat.eq_of_beq_eq_true he)).elim
      simp only [count, hb, cond_false]
      simp [hh, ih]

private theorem count_bound (n k R base w : ℕ) (hbase : base ≤ n)
    (hend : n + k ≤ base + w)
    (hdvd : ∀ i ∈ smoothIndices n k, n + i ∣ R) :
    (smoothIndices n k).card ≤ count R base w := by
  rw [← count_eq]
  refine Finset.card_le_card_of_injOn (fun i => n + i - base) ?_ ?_
  · intro i hi
    have hir := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have he : base + (n + i - base) = n + i := by omega
    simp only [Finset.coe_filter, Finset.mem_range]
    exact ⟨by omega, by rw [he]; exact Nat.mod_eq_zero_of_dvd (hdvd i hi)⟩
  · intro i _ j _ he
    simp only at he
    omega

def window (R a w cap : ℕ) (primes : List ℕ) (n : ℕ) : Bool :=
  Nat.ble n (a * a) || Nat.ble (count R n w) cap ||
    primes.any (fun p => Nat.ble n p && Nat.blt p (n + a))

def checkAnchor (R a w cap : ℕ) (primes : List ℕ) (g : ℕ) : Bool :=
  Nat.ble g (a * a) || Nat.ble (count R (g - (w - 1)) (2 * w - 1)) cap ||
    (List.range w).all (fun i => window R a w cap primes (g - i))

theorem checkAnchor_sound (n k g R a w cap : ℕ) (primes : List ℕ)
    (ha : a ≤ k) (hw : k ≤ w) (hn : k ^ 2 < n)
    (hng : n ≤ g) (hgn : g < n + k)
    (hcomp : ∀ p ∈ primes, ∀ i < k, n + i ≠ p)
    (hdvd : ∀ i ∈ smoothIndices n k, n + i ∣ R)
    (h : checkAnchor R a w cap primes g = true) :
    (smoothIndices n k).card ≤ cap := by
  have hna : a * a < n := by
    rw [← Nat.pow_two]
    exact (Nat.pow_le_pow_left ha 2).trans_lt hn
  simp only [checkAnchor, Bool.or_eq_true, Nat.ble_eq] at h
  rcases h with (h | h) | h
  · omega
  · exact (count_bound n k R (g - (w - 1)) (2 * w - 1) (by omega) (by omega) hdvd).trans h
  · have hg : g - n < w := by omega
    have he : g - (g - n) = n := by omega
    have ht := List.all_eq_true.mp h (g - n) (List.mem_range.mpr hg)
    rw [he] at ht
    simp only [window, Bool.or_eq_true, Nat.ble_eq] at ht
    rcases ht with (ht | ht) | ht
    · omega
    · exact (count_bound n k R n w le_rfl (by omega) hdvd).trans ht
    · obtain ⟨p, hp, hcond⟩ := List.any_eq_true.mp ht
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hcond
      have hne := hcomp p hp (p - n) (by omega)
      have : n + (p - n) = p := by omega
      exact (hne this).elim

-- A prime at least half the checked width can only recur one prime apart.
def screen (R g p : ℕ) : Bool :=
  !(Nat.beq (Nat.mod g p) 0) || Nat.beq (Nat.mod R (g - p)) 0 ||
    Nat.beq (Nat.mod R (g + p)) 0

def fastCheck (R a w cap : ℕ) (primes sieves : List ℕ) (g : ℕ) : Bool :=
  !(sieves.all (screen R g)) || checkAnchor R a w cap primes g

private theorem prime_dvd_lcm_mem (p : ℕ) (hp : p.Prime) (f : ℕ → ℕ) (A : Finset ℕ)
    (hd : p ∣ A.lcm f) : ∃ j ∈ A, p ∣ f j := by
  induction A using Finset.induction_on with
  | empty =>
    exact (hp.not_dvd_one (by simpa using hd)).elim
  | @insert j A hj ih =>
    rw [Finset.lcm_insert] at hd
    rcases hp.dvd_or_dvd_of_dvd_lcm hd with hd | hd
    · exact ⟨j, Finset.mem_insert_self _ _, hd⟩
    · obtain ⟨v, hv, hdv⟩ := ih hd
      exact ⟨v, Finset.mem_insert_of_mem hv, hdv⟩

private theorem screen_sound (n k w R i p : ℕ) (hw : k ≤ w)
    (hi : i ∈ smoothIndices n k) (hg : n + i ∣ (otherSmooth n k i).lcm (distance i))
    (hp : p.Prime) (hpw : w ≤ 2 * p)
    (hdvd : ∀ j ∈ smoothIndices n k, n + j ∣ R) :
    screen R (n + i) p = true := by
  by_cases hd : p ∣ n + i
  · obtain ⟨j, hj, hdist⟩ := prime_dvd_lcm_mem p hp _ _ (hd.trans hg)
    obtain ⟨hne, hjs⟩ := Finset.mem_erase.mp hj
    have hik := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hjk := Finset.mem_range.mp (Finset.mem_filter.mp hjs).1
    have hdist_lt : distance i j < 2 * p := by unfold distance; omega
    obtain ⟨v, hv⟩ := hdist
    have hvp : 0 < v := by
      have hpos := distance_pos hne
      by_contra! h
      simp [show v = 0 by omega] at hv
      omega
    have hvone : v = 1 := by
      by_contra hv'
      have htwo : 2 ≤ v := by omega
      have hmul := Nat.mul_le_mul_left p htwo
      omega
    have he : distance i j = p := by simpa [hvone] using hv
    have hmod := Nat.mod_eq_zero_of_dvd (hdvd j hjs)
    simp only [screen, Bool.or_eq_true, Nat.beq_eq]
    by_cases hij : i ≤ j
    · right
      have he' : n + i + p = n + j := by unfold distance at he; omega
      rw [he']; exact hmod
    · left
      right
      have he' : n + i - p = n + j := by unfold distance at he; omega
      rw [he']; exact hmod
  · have hb : Nat.beq (Nat.mod (n + i) p) 0 = false := by
      cases hh : Nat.beq (Nat.mod (n + i) p) 0
      · rfl
      · exact (hd (Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp hh))).elim
    simp only [screen, hb, Bool.not_false, Bool.true_or]

def visit (test : ℕ → Bool) : List (ℕ × ℕ) → ℕ → Bool
  | [], x => test x
  | (p, e) :: rest, x =>
    (List.range e).all (fun j => visit test rest (Nat.mul x (Nat.pow p j)))

theorem visit_sound (test : ℕ → Bool) (f : ℕ → ℕ) :
    ∀ (ps : List (ℕ × ℕ)) (x : ℕ), visit test ps x = true →
      (∀ pe ∈ ps, f pe.1 < pe.2) →
      test (x * (ps.map (fun pe => pe.1 ^ f pe.1)).prod) = true := by
  intro ps
  induction ps with
  | nil => intro x h _; simpa [visit] using h
  | cons pair rest ih =>
    obtain ⟨p, e⟩ := pair
    intro x h hf
    have hfe : f p < e := hf (p, e) (by simp)
    simp only [visit] at h
    have hj := List.all_eq_true.mp h (f p) (List.mem_range.mpr hfe)
    simpa only [List.map_cons, List.prod_cons, Nat.mul_assoc] using
      ih (x * p ^ f p) hj (fun pe hpe => hf pe (by simp [hpe]))

theorem anchor_parts (L g : ℕ) (ps : List (ℕ × ℕ)) (hL : L ≠ 0) (hg : g ≠ 0)
    (hd : g ∣ L) (hnd : (ps.map Prod.fst).Nodup)
    (hps : L.primeFactors ⊆ (ps.map Prod.fst).toFinset) :
    (ps.map (fun pe => pe.1 ^ g.factorization pe.1)).prod = g := by
  change (ps.map ((fun p => p ^ g.factorization p) ∘ Prod.fst)).prod = g
  rw [← List.map_map]
  rw [← List.prod_toFinset _ hnd]
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hg]
  symm
  apply Finsupp.prod_of_support_subset
  · rw [Nat.support_factorization]
    exact (Nat.primeFactors_mono hd hL).trans hps
  · intro _ _
    simp

private theorem smooth_dvd (n k i R M : ℕ) (hn : 0 < n) (hR : R ≠ 0)
    (hi : i ∈ smoothIndices n k) (hbound : n + i ≤ M)
    (hrP : ∀ p ∈ smallPrimes k, p ^ Nat.log p M ∣ R) :
    n + i ∣ R := by
  have hm : n + i ≠ 0 := by omega
  rw [← Nat.factorization_prime_le_iff_dvd hm hR]
  intro p hp
  by_cases hpi : p ∈ (n + i).primeFactors
  · have hpk := (Finset.mem_filter.mp hi).2 p hpi
    have hpR := hrP p (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpk, hp⟩)
    have hpow : p ^ (n + i).factorization p ≤ n + i :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.ordProj_dvd _ _)
    exact (hp.pow_dvd_iff_le_factorization hR).mp
      ((Nat.pow_dvd_pow p (Nat.le_log_of_pow_le hp.one_lt (hpow.trans hbound))).trans hpR)
  · have hzero : (n + i).factorization p = 0 := by
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hpi
    simp [hzero]

theorem finite_case (n k L a w cap R : ℕ) (ps : List (ℕ × ℕ)) (primes sieves : List ℕ)
    (ha : a ≤ k) (hw : k ≤ w) (hn : k ^ 2 < n)
    (hL : intervalLCM k = L) (hR : R ≠ 0)
    (hrP : ∀ p ∈ smallPrimes k, p ^ Nat.log p (L + w) ∣ R)
    (hcomp : ∀ p ∈ primes, ∀ i < k, n + i ≠ p)
    (hsieves : ∀ p ∈ sieves, p.Prime ∧ w ≤ 2 * p)
    (hnd : (ps.map Prod.fst).Nodup)
    (hps : L.primeFactors ⊆ (ps.map Prod.fst).toFinset)
    (hpe : ∀ pe ∈ ps, L.factorization pe.1 < pe.2)
    (ht : visit (fastCheck R a w cap primes sieves) ps 1 = true)
    (ha1 : HasAnchor n k) :
    (smoothIndices n k).card ≤ cap := by
  obtain ⟨i, his, hlocal⟩ := ha1
  have hi := Finset.mem_range.mp (Finset.mem_filter.mp his).1
  have hd : n + i ∣ L := hL ▸ hlocal.trans (distanceLCM_dvd n k i his)
  have hL0 : L ≠ 0 := hL ▸ OMA.R_mse_3683851_R1_H2_R1.lcm_ne_zero k
  have hg0 : n + i ≠ 0 := by omega
  have hgL : n + i ≤ L := Nat.le_of_dvd (Nat.pos_of_ne_zero hL0) hd
  have hfac := (Nat.factorization_le_iff_dvd hg0 hL0).mpr hd
  have hcheck :=
    visit_sound _ (n + i).factorization ps 1 ht (fun pe hp => (hfac pe.1).trans_lt (hpe pe hp))
  rw [Nat.one_mul, anchor_parts L (n + i) ps hL0 hg0 hd hnd hps] at hcheck
  have hall : ∀ j ∈ smoothIndices n k, n + j ∣ R := by
    intro j hj
    have hjk := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    exact smooth_dvd n k j R (L + w) (by omega) hR hj (by omega) hrP
  have hs : sieves.all (screen R (n + i)) = true :=
    List.all_eq_true.mpr fun p hp =>
      screen_sound n k w R i p hw his hlocal (hsieves p hp).1 (hsieves p hp).2 hall
  have hpass : checkAnchor R a w cap primes (n + i) = true := by
    simpa only [fastCheck, hs, Bool.not_true, Bool.false_or] using hcheck
  exact checkAnchor_sound n k (n + i) R a w cap primes ha hw hn
    (by omega) (by omega) hcomp hall hpass

private theorem visit_cons (test : ℕ → Bool) (p e : ℕ) (rest : List (ℕ × ℕ)) (x : ℕ)
    (h : ∀ j < e, visit test rest (x * p ^ j) = true) :
    visit test ((p, e) :: rest) x = true :=
  List.all_eq_true.mpr (fun j hj => h j (List.mem_range.mp hj))

private def lowParts : List (ℕ × ℕ) :=
  [(2, 5), (3, 4), (5, 3), (7, 2), (11, 2), (13, 2), (17, 2), (19, 2), (23, 2), (29, 2)]

private def lowPrimes : List ℕ := []

private def lowSieves : List ℕ := [29, 23, 19, 17]

private def lowModulus : ℕ := 288952439881188793665532036693110873242256393336623047485349244145646007490173429943909616675638686515200000000000000000

private def lowTest : ℕ → Bool :=
  fastCheck lowModulus 30 31 10 lowPrimes lowSieves

private theorem lowLCM (k : ℕ) (ha : 30 ≤ k) (hw : k ≤ 31) :
    intervalLCM k = 2329089562800 := by
  interval_cases k <;> decide +kernel

private theorem lowCap (k : ℕ) (ha : 30 ≤ k) (hw : k ≤ 31) :
    10 ≤ (smallPrimes k).card := by
  interval_cases k <;> decide +kernel

private theorem lowPrimePowers (k : ℕ) (ha : 30 ≤ k) (hw : k ≤ 31) :
    ∀ p ∈ smallPrimes k, p ^ Nat.log p (2329089562800 + 31) ∣ lowModulus := by
  interval_cases k <;> decide +kernel

-- Each kernel check covers at most 64 exponent choices for the remaining primes.
set_option maxHeartbeats 0 in
private theorem lowChecked : visit lowTest lowParts 1 = true := by
  unfold lowParts
  apply visit_cons
  intro j0 hj0
  apply visit_cons
  intro j1 hj1
  apply visit_cons
  intro j2 hj2
  apply visit_cons
  intro j3 hj3
  interval_cases j0 <;> interval_cases j1 <;>
    interval_cases j2 <;> interval_cases j3 <;> decide +kernel

private theorem lowBound (n k : ℕ) (hn : k ^ 2 < n)
    (ha : 30 ≤ k) (hw : k ≤ 31)
    (hcomp : ∀ p ∈ lowPrimes, ∀ i < k, n + i ≠ p)
    (hanchor : HasAnchor n k) : (smoothIndices n k).card ≤ (smallPrimes k).card := by
  apply le_trans _ (lowCap k ha hw)
  exact finite_case n k 2329089562800 30 31 10 lowModulus lowParts lowPrimes lowSieves ha hw hn
    (lowLCM k ha hw) (by decide +kernel) (lowPrimePowers k ha hw) hcomp
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) lowChecked hanchor

private def firstParts : List (ℕ × ℕ) :=
  [(2, 5), (3, 4), (5, 3), (7, 2), (11, 2), (13, 2), (17, 2), (19, 2), (23, 2), (29, 2), (31, 2)]

private def firstPrimes : List ℕ := []

private def firstSieves : List ℕ := [31, 29, 23, 19, 17]

private def firstModulus : ℕ := 8220718466045956927766049388015434537862850461391529916553295540885708745399633147851207590380085313664637774843703006021675909120000000000000000000

private def firstTest : ℕ → Bool :=
  fastCheck firstModulus 32 32 11 firstPrimes firstSieves

private theorem firstLCM (k : ℕ) (ha : 32 ≤ k) (hw : k ≤ 32) :
    intervalLCM k = 72201776446800 := by
  interval_cases k <;> decide +kernel

private theorem firstCap (k : ℕ) (ha : 32 ≤ k) (hw : k ≤ 32) :
    11 ≤ (smallPrimes k).card := by
  interval_cases k <;> decide +kernel

private theorem firstPrimePowers (k : ℕ) (ha : 32 ≤ k) (hw : k ≤ 32) :
    ∀ p ∈ smallPrimes k, p ^ Nat.log p (72201776446800 + 32) ∣ firstModulus := by
  interval_cases k <;> decide +kernel

-- Each kernel check covers at most 64 exponent choices for the remaining primes.
set_option maxHeartbeats 0 in
private theorem firstChecked : visit firstTest firstParts 1 = true := by
  unfold firstParts
  apply visit_cons
  intro j0 hj0
  apply visit_cons
  intro j1 hj1
  apply visit_cons
  intro j2 hj2
  apply visit_cons
  intro j3 hj3
  apply visit_cons
  intro j4 hj4
  interval_cases j0 <;> interval_cases j1 <;>
    interval_cases j2 <;> interval_cases j3 <;>
    interval_cases j4 <;> decide +kernel

private theorem firstBound (n k : ℕ) (hn : k ^ 2 < n)
    (ha : 32 ≤ k) (hw : k ≤ 32)
    (hcomp : ∀ p ∈ firstPrimes, ∀ i < k, n + i ≠ p)
    (hanchor : HasAnchor n k) : (smoothIndices n k).card ≤ (smallPrimes k).card := by
  apply le_trans _ (firstCap k ha hw)
  exact finite_case n k 72201776446800 32 32 11 firstModulus firstParts firstPrimes firstSieves ha hw hn
    (firstLCM k ha hw) (by decide +kernel) (firstPrimePowers k ha hw) hcomp
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) firstChecked hanchor

private def restParts : List (ℕ × ℕ) :=
  [(2, 6), (3, 4), (5, 3), (7, 2), (11, 2), (13, 2), (17, 2), (19, 2), (23, 2), (29, 2), (31, 2)]

private def restPrimes : List ℕ := [1123, 1277, 1423, 1427, 2179]

private def restSieves : List ℕ := [31, 29, 23, 19]

private def restModulus : ℕ := 1561936508548731816275549383722932562193941587664390684145126152768284661625930298091729442172216209596281177220303571144118422732800000000000000000000

private def restTest : ℕ → Bool :=
  fastCheck restModulus 33 37 11 restPrimes restSieves

private theorem restLCM (k : ℕ) (ha : 33 ≤ k) (hw : k ≤ 37) :
    intervalLCM k = 144403552893600 := by
  interval_cases k <;> decide +kernel

private theorem restCap (k : ℕ) (ha : 33 ≤ k) (hw : k ≤ 37) :
    11 ≤ (smallPrimes k).card := by
  interval_cases k <;> decide +kernel

private theorem restPrimePowers (k : ℕ) (ha : 33 ≤ k) (hw : k ≤ 37) :
    ∀ p ∈ smallPrimes k, p ^ Nat.log p (144403552893600 + 37) ∣ restModulus := by
  interval_cases k <;> decide +kernel

-- Each kernel check covers at most 64 exponent choices for the remaining primes.
set_option maxHeartbeats 0 in
private theorem restChecked : visit restTest restParts 1 = true := by
  unfold restParts
  apply visit_cons
  intro j0 hj0
  apply visit_cons
  intro j1 hj1
  apply visit_cons
  intro j2 hj2
  apply visit_cons
  intro j3 hj3
  apply visit_cons
  intro j4 hj4
  interval_cases j0 <;> interval_cases j1 <;>
    interval_cases j2 <;> interval_cases j3 <;>
    interval_cases j4 <;> decide +kernel

private theorem restBound (n k : ℕ) (hn : k ^ 2 < n)
    (ha : 33 ≤ k) (hw : k ≤ 37)
    (hcomp : ∀ p ∈ restPrimes, ∀ i < k, n + i ≠ p)
    (hanchor : HasAnchor n k) : (smoothIndices n k).card ≤ (smallPrimes k).card := by
  apply le_trans _ (restCap k ha hw)
  exact finite_case n k 144403552893600 33 37 11 restModulus restParts restPrimes restSieves ha hw hn
    (restLCM k ha hw) (by decide +kernel) (restPrimePowers k ha hw) hcomp
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) restChecked hanchor

end OMA.P_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1

open OMA.P_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1 in
theorem OMA.solution : OMA.R_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1.H1 := by
  intro n k S A hc hn ha hw hanchor
  by_cases h31 : k ≤ 31
  · exact lowBound n k hn ha h31 (by simp [lowPrimes]) hanchor
  by_cases he : k ≤ 32
  · exact firstBound n k hn (by omega) he (by simp [firstPrimes]) hanchor
  · apply restBound n k hn (by omega) hw _ hanchor
    intro p hp i hi he
    have hall : ∀ q ∈ restPrimes, q.Prime := by decide +kernel
    apply (hc i hi).2
    rw [he]
    exact hall p hp
