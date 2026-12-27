import OMAReductions.R_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1

-- Credit: @bigdegenenergy

namespace OMA.P_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2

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

def screen (R g p : ℕ) : Bool :=
  !(Nat.beq (Nat.mod g p) 0) || Nat.beq (Nat.mod R (g - p)) 0 ||
    Nat.beq (Nat.mod R (g + p)) 0

def screen4 (R g p : ℕ) : Bool :=
  !(Nat.beq (Nat.mod g p) 0) ||
    Nat.beq (Nat.mod R (g - p)) 0 || Nat.beq (Nat.mod R (g + p)) 0 ||
    Nat.beq (Nat.mod R (g - 2 * p)) 0 || Nat.beq (Nat.mod R (g + 2 * p)) 0 ||
    Nat.beq (Nat.mod R (g - 3 * p)) 0 || Nat.beq (Nat.mod R (g + 3 * p)) 0

def fastCheck (R a w cap : ℕ) (primes sieves sieves4 : List ℕ) (g : ℕ) : Bool :=
  !(sieves.all (screen R g)) || !(sieves4.all (screen4 R g)) || checkAnchor R a w cap primes g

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

private theorem screen4_sound (n k w R i p : ℕ) (hw : k ≤ w)
    (hi : i ∈ smoothIndices n k) (hg : n + i ∣ (otherSmooth n k i).lcm (distance i))
    (hp : p.Prime) (hpw : w ≤ 4 * p)
    (hdvd : ∀ j ∈ smoothIndices n k, n + j ∣ R) :
    screen4 R (n + i) p = true := by
  by_cases hd : p ∣ n + i
  · obtain ⟨j, hj, hdist⟩ := prime_dvd_lcm_mem p hp _ _ (hd.trans hg)
    obtain ⟨hne, hjs⟩ := Finset.mem_erase.mp hj
    have hik := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hjk := Finset.mem_range.mp (Finset.mem_filter.mp hjs).1
    have hdist_lt : distance i j < 4 * p := by unfold distance; omega
    obtain ⟨v, hv⟩ := hdist
    have hvp : 0 < v := by
      have hpos := distance_pos hne
      by_contra! h
      simp [show v = 0 by omega] at hv
      omega
    have hvle : v ≤ 3 := by
      by_contra! hv'
      have hmul := Nat.mul_le_mul_left p hv'
      omega
    have hmod := Nat.mod_eq_zero_of_dvd (hdvd j hjs)
    simp only [screen4, Bool.or_eq_true, Nat.beq_eq]
    rcases (show v = 1 ∨ v = 2 ∨ v = 3 by omega) with rfl | rfl | rfl
    · by_cases hij : i ≤ j
      · left; left; left; left; right
        have he' : n + i + p = n + j := by unfold distance at hv; omega
        rw [he']; exact hmod
      · left; left; left; left; left; right
        have he' : n + i - p = n + j := by unfold distance at hv; omega
        rw [he']; exact hmod
    · by_cases hij : i ≤ j
      · left; left; right
        have he' : n + i + 2 * p = n + j := by unfold distance at hv; omega
        rw [he']; exact hmod
      · left; left; left; right
        have he' : n + i - 2 * p = n + j := by unfold distance at hv; omega
        rw [he']; exact hmod
    · by_cases hij : i ≤ j
      · right
        have he' : n + i + 3 * p = n + j := by unfold distance at hv; omega
        rw [he']; exact hmod
      · left; right
        have he' : n + i - 3 * p = n + j := by unfold distance at hv; omega
        rw [he']; exact hmod
  · have hb : Nat.beq (Nat.mod (n + i) p) 0 = false := by
      cases hh : Nat.beq (Nat.mod (n + i) p) 0
      · rfl
      · exact (hd (Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp hh))).elim
    simp only [screen4, hb, Bool.not_false, Bool.true_or]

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

theorem finite_case (n k L a w cap R : ℕ) (ps : List (ℕ × ℕ)) (primes sieves sieves4 : List ℕ)
    (ha : a ≤ k) (hw : k ≤ w) (hn : k ^ 2 < n)
    (hL : intervalLCM k ∣ L) (hL0 : L ≠ 0) (hR : R ≠ 0)
    (hrP : ∀ p ∈ smallPrimes k, p ^ Nat.log p (L + w) ∣ R)
    (hcomp : ∀ p ∈ primes, ∀ i < k, n + i ≠ p)
    (hsieves : ∀ p ∈ sieves, p.Prime ∧ w ≤ 2 * p)
    (hsieves4 : ∀ p ∈ sieves4, p.Prime ∧ w ≤ 4 * p)
    (hnd : (ps.map Prod.fst).Nodup)
    (hps : L.primeFactors ⊆ (ps.map Prod.fst).toFinset)
    (hpe : ∀ pe ∈ ps, L.factorization pe.1 < pe.2)
    (ht : visit (fastCheck R a w cap primes sieves sieves4) ps 1 = true)
    (ha1 : HasAnchor n k) :
    (smoothIndices n k).card ≤ cap := by
  obtain ⟨i, his, hlocal⟩ := ha1
  have hi := Finset.mem_range.mp (Finset.mem_filter.mp his).1
  have hd : n + i ∣ L := hlocal.trans ((distanceLCM_dvd n k i his).trans hL)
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
  have hs4 : sieves4.all (screen4 R (n + i)) = true :=
    List.all_eq_true.mpr fun p hp =>
      screen4_sound n k w R i p hw his hlocal (hsieves4 p hp).1 (hsieves4 p hp).2 hall
  have hpass : checkAnchor R a w cap primes (n + i) = true := by
    simpa only [fastCheck, hs, hs4, Bool.not_true, Bool.false_or] using hcheck
  exact checkAnchor_sound n k (n + i) R a w cap primes ha hw hn
    (by omega) (by omega) hcomp hall hpass

private theorem visit_cons (test : ℕ → Bool) (p e : ℕ) (rest : List (ℕ × ℕ)) (x : ℕ)
    (h : ∀ j < e, visit test rest (x * p ^ j) = true) :
    visit test ((p, e) :: rest) x = true :=
  List.all_eq_true.mpr (fun j hj => h j (List.mem_range.mp hj))
private def midParts : List (ℕ × ℕ) :=
  [(7, 3), (11, 2), (13, 2), (17, 2), (19, 2), (23, 2), (29, 2), (31, 2), (37, 2), (41, 2), (43, 2), (47, 2)]

private def leafParts : List (ℕ × ℕ) := (5, 3) :: midParts
private def tailParts : List (ℕ × ℕ) := (3, 4) :: leafParts
private def highParts : List (ℕ × ℕ) := (2, 6) :: tailParts

private def highPrimes : List ℕ := [2371, 2437, 2521, 2579, 2659, 2707, 2879, 3221]

private def highSieves : List ℕ := [47, 43, 41, 37, 31, 29]

private def highSieves4 : List ℕ := [23, 19, 17]

private def highModulus : ℕ :=
  5523749218859078340919284974365032364119577051291139985636890301695576404410163081899478220689444773836830402765136226483711825117841289368224436830383858782270447037015003858891446690742457315962288720869595248320601702037786584583892814365065713321088709882328583581148886614409216000000000000000000000000000000

private def highTest : ℕ → Bool :=
  fastCheck highModulus 48 53 15 highPrimes highSieves highSieves4

private theorem highLCM (k : ℕ) (ha : 48 ≤ k) (hw : k ≤ 53) :
    intervalLCM k ∣ 3099044504245996706400 := by
  interval_cases k <;> decide +kernel

private theorem highCap (k : ℕ) (ha : 48 ≤ k) (hw : k ≤ 53) :
    15 ≤ (smallPrimes k).card := by
  interval_cases k <;> decide +kernel

private theorem highPrimePowers (k : ℕ) (ha : 48 ≤ k) (hw : k ≤ 53) :
    ∀ p ∈ smallPrimes k, p ^ Nat.log p (3099044504245996706400 + 53) ∣ highModulus := by
  interval_cases k <;> decide +kernel

private theorem chk_tail3 (x : ℕ)
    (h0 : visit highTest midParts (x * 5 ^ 0) = true)
    (h1 : visit highTest midParts (x * 5 ^ 1) = true)
    (h2 : visit highTest midParts (x * 5 ^ 2) = true) :
    visit highTest leafParts x = true := by
  unfold leafParts
  apply visit_cons
  intro j2 hj2
  interval_cases j2
  · exact h0
  · exact h1
  · exact h2

private theorem chk_branch (x : ℕ)
    (h0 : visit highTest leafParts (x * 3 ^ 0) = true)
    (h1 : visit highTest leafParts (x * 3 ^ 1) = true)
    (h2 : visit highTest leafParts (x * 3 ^ 2) = true)
    (h3 : visit highTest leafParts (x * 3 ^ 3) = true) :
    visit highTest tailParts x = true := by
  unfold tailParts
  apply visit_cons
  intro j1 hj1
  interval_cases j1
  · exact h0
  · exact h1
  · exact h2
  · exact h3

private theorem c_0_0_0 : visit highTest midParts 1 = true := by
  unfold midParts
  apply visit_cons; intro j3 hj3; apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5; apply visit_cons; intro j6 hj6
  apply visit_cons; intro j7 hj7; apply visit_cons; intro j8 hj8
  interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;>
    interval_cases j6 <;> interval_cases j7 <;> interval_cases j8 <;> decide +kernel

private theorem c_0_0_1 : visit highTest midParts 5 = true := by
  unfold midParts
  apply visit_cons; intro j3 hj3; apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5; apply visit_cons; intro j6 hj6
  apply visit_cons; intro j7 hj7; apply visit_cons; intro j8 hj8
  interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;>
    interval_cases j6 <;> interval_cases j7 <;> interval_cases j8 <;> decide +kernel

private theorem c_0_0_2 : visit highTest midParts 25 = true := by
  unfold midParts
  apply visit_cons; intro j3 hj3; apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5; apply visit_cons; intro j6 hj6
  apply visit_cons; intro j7 hj7; apply visit_cons; intro j8 hj8
  interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;>
    interval_cases j6 <;> interval_cases j7 <;> interval_cases j8 <;> decide +kernel

private theorem c_0_1_0 : visit highTest midParts 3 = true := by
  unfold midParts
  apply visit_cons; intro j3 hj3; apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5; apply visit_cons; intro j6 hj6
  apply visit_cons; intro j7 hj7; apply visit_cons; intro j8 hj8
  interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;>
    interval_cases j6 <;> interval_cases j7 <;> interval_cases j8 <;> decide +kernel

private theorem c_0_1_1 : visit highTest midParts 15 = true := by
  unfold midParts
  apply visit_cons; intro j3 hj3; apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5; apply visit_cons; intro j6 hj6
  apply visit_cons; intro j7 hj7; apply visit_cons; intro j8 hj8
  interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;>
    interval_cases j6 <;> interval_cases j7 <;> interval_cases j8 <;> decide +kernel

private theorem c_0_1_2 : visit highTest midParts 75 = true := by
  unfold midParts
  apply visit_cons; intro j3 hj3; apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5; apply visit_cons; intro j6 hj6
  apply visit_cons; intro j7 hj7; apply visit_cons; intro j8 hj8
  interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;>
    interval_cases j6 <;> interval_cases j7 <;> interval_cases j8 <;> decide +kernel

private theorem c_0_2_0 : visit highTest midParts 9 = true := by
  unfold midParts
  apply visit_cons; intro j3 hj3; apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5; apply visit_cons; intro j6 hj6
  apply visit_cons; intro j7 hj7; apply visit_cons; intro j8 hj8
  interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;>
    interval_cases j6 <;> interval_cases j7 <;> interval_cases j8 <;> decide +kernel

private theorem c_0_2_1 : visit highTest midParts 45 = true := by
  unfold midParts
  apply visit_cons; intro j3 hj3; apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5; apply visit_cons; intro j6 hj6
  apply visit_cons; intro j7 hj7; apply visit_cons; intro j8 hj8
  interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;>
    interval_cases j6 <;> interval_cases j7 <;> interval_cases j8 <;> decide +kernel

private theorem c_0_2_2 : visit highTest midParts 225 = true := by
  unfold midParts
  apply visit_cons; intro j3 hj3; apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5; apply visit_cons; intro j6 hj6
  apply visit_cons; intro j7 hj7; apply visit_cons; intro j8 hj8
  interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;>
    interval_cases j6 <;> interval_cases j7 <;> interval_cases j8 <;> decide +kernel

private theorem c_0_3_0 : visit highTest midParts 27 = true := by
  unfold midParts
  apply visit_cons; intro j3 hj3; apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5; apply visit_cons; intro j6 hj6
  apply visit_cons; intro j7 hj7; apply visit_cons; intro j8 hj8
  interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;>
    interval_cases j6 <;> interval_cases j7 <;> interval_cases j8 <;> decide +kernel

private theorem c_0_3_1 : visit highTest midParts 135 = true := by
  unfold midParts
  apply visit_cons; intro j3 hj3; apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5; apply visit_cons; intro j6 hj6
  apply visit_cons; intro j7 hj7; apply visit_cons; intro j8 hj8
  interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;>
    interval_cases j6 <;> interval_cases j7 <;> interval_cases j8 <;> decide +kernel

private theorem c_0_3_2 : visit highTest midParts 675 = true := by
  unfold midParts
  apply visit_cons; intro j3 hj3; apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5; apply visit_cons; intro j6 hj6
  apply visit_cons; intro j7 hj7; apply visit_cons; intro j8 hj8
  interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;>
    interval_cases j6 <;> interval_cases j7 <;> interval_cases j8 <;> decide +kernel

private theorem c_1_0_0 : visit highTest midParts 2 = true := by
  unfold midParts
  apply visit_cons; intro j3 hj3; apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5; apply visit_cons; intro j6 hj6
  apply visit_cons; intro j7 hj7; apply visit_cons; intro j8 hj8
  interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;>
    interval_cases j6 <;> interval_cases j7 <;> interval_cases j8 <;> decide +kernel

private theorem c_1_0_1 : visit highTest midParts 10 = true := by
  unfold midParts
  apply visit_cons; intro j3 hj3; apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5; apply visit_cons; intro j6 hj6
  apply visit_cons; intro j7 hj7; apply visit_cons; intro j8 hj8
  interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;>
    interval_cases j6 <;> interval_cases j7 <;> interval_cases j8 <;> decide +kernel

private theorem c_1_0_2 : visit highTest midParts 50 = true := by
  unfold midParts
  apply visit_cons; intro j3 hj3; apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5; apply visit_cons; intro j6 hj6
  apply visit_cons; intro j7 hj7; apply visit_cons; intro j8 hj8
  interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;>
    interval_cases j6 <;> interval_cases j7 <;> interval_cases j8 <;> decide +kernel

private theorem c_1_1_0 : visit highTest midParts 6 = true := by
  unfold midParts
  apply visit_cons; intro j3 hj3; apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5; apply visit_cons; intro j6 hj6
  apply visit_cons; intro j7 hj7; apply visit_cons; intro j8 hj8
  interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;>
    interval_cases j6 <;> interval_cases j7 <;> interval_cases j8 <;> decide +kernel

private theorem c_1_1_1 : visit highTest midParts 30 = true := by
  unfold midParts
  apply visit_cons; intro j3 hj3; apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5; apply visit_cons; intro j6 hj6
  apply visit_cons; intro j7 hj7; apply visit_cons; intro j8 hj8
  interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;>
    interval_cases j6 <;> interval_cases j7 <;> interval_cases j8 <;> decide +kernel

private theorem c_1_1_2 : visit highTest midParts 150 = true := by
  unfold midParts
  apply visit_cons; intro j3 hj3; apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5; apply visit_cons; intro j6 hj6
  apply visit_cons; intro j7 hj7; apply visit_cons; intro j8 hj8
  interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;>
    interval_cases j6 <;> interval_cases j7 <;> interval_cases j8 <;> decide +kernel

private theorem c_1_2_0 : visit highTest midParts 18 = true := by
  unfold midParts
  apply visit_cons; intro j3 hj3; apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5; apply visit_cons; intro j6 hj6
  apply visit_cons; intro j7 hj7; apply visit_cons; intro j8 hj8
  interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;>
    interval_cases j6 <;> interval_cases j7 <;> interval_cases j8 <;> decide +kernel

private theorem c_1_2_1 : visit highTest midParts 90 = true := by
  unfold midParts
  apply visit_cons; intro j3 hj3; apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5; apply visit_cons; intro j6 hj6
  apply visit_cons; intro j7 hj7; apply visit_cons; intro j8 hj8
  interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;>
    interval_cases j6 <;> interval_cases j7 <;> interval_cases j8 <;> decide +kernel

private theorem c_1_2_2 : visit highTest midParts 450 = true := by
  unfold midParts
  apply visit_cons; intro j3 hj3; apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5; apply visit_cons; intro j6 hj6
  apply visit_cons; intro j7 hj7; apply visit_cons; intro j8 hj8
  interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;>
    interval_cases j6 <;> interval_cases j7 <;> interval_cases j8 <;> decide +kernel

private theorem c_1_3_0 : visit highTest midParts 54 = true := by
  unfold midParts
  apply visit_cons; intro j3 hj3; apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5; apply visit_cons; intro j6 hj6
  apply visit_cons; intro j7 hj7; apply visit_cons; intro j8 hj8
  interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;>
    interval_cases j6 <;> interval_cases j7 <;> interval_cases j8 <;> decide +kernel

private theorem c_1_3_1 : visit highTest midParts 270 = true := by
  unfold midParts
  apply visit_cons; intro j3 hj3; apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5; apply visit_cons; intro j6 hj6
  apply visit_cons; intro j7 hj7; apply visit_cons; intro j8 hj8
  interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;>
    interval_cases j6 <;> interval_cases j7 <;> interval_cases j8 <;> decide +kernel

private theorem c_1_3_2 : visit highTest midParts 1350 = true := by
  unfold midParts
  apply visit_cons; intro j3 hj3; apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5; apply visit_cons; intro j6 hj6
  apply visit_cons; intro j7 hj7; apply visit_cons; intro j8 hj8
  interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;>
    interval_cases j6 <;> interval_cases j7 <;> interval_cases j8 <;> decide +kernel

private theorem c_2_0_0 : visit highTest midParts 4 = true := by
  unfold midParts
  apply visit_cons; intro j3 hj3; apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5; apply visit_cons; intro j6 hj6
  apply visit_cons; intro j7 hj7; apply visit_cons; intro j8 hj8
  interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;>
    interval_cases j6 <;> interval_cases j7 <;> interval_cases j8 <;> decide +kernel

private theorem c_2_0_1 : visit highTest midParts 20 = true := by
  unfold midParts
  apply visit_cons; intro j3 hj3; apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5; apply visit_cons; intro j6 hj6
  apply visit_cons; intro j7 hj7; apply visit_cons; intro j8 hj8
  interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;>
    interval_cases j6 <;> interval_cases j7 <;> interval_cases j8 <;> decide +kernel

private theorem c_2_0_2 : visit highTest midParts 100 = true := by
  unfold midParts
  apply visit_cons; intro j3 hj3; apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5; apply visit_cons; intro j6 hj6
  apply visit_cons; intro j7 hj7; apply visit_cons; intro j8 hj8
  interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;>
    interval_cases j6 <;> interval_cases j7 <;> interval_cases j8 <;> decide +kernel

private theorem c_2_1_0 : visit highTest midParts 12 = true := by
  unfold midParts
  apply visit_cons; intro j3 hj3; apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5; apply visit_cons; intro j6 hj6
  apply visit_cons; intro j7 hj7; apply visit_cons; intro j8 hj8
  interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;>
    interval_cases j6 <;> interval_cases j7 <;> interval_cases j8 <;> decide +kernel

private theorem c_2_1_1 : visit highTest midParts 60 = true := by
  unfold midParts
  apply visit_cons; intro j3 hj3; apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5; apply visit_cons; intro j6 hj6
  apply visit_cons; intro j7 hj7; apply visit_cons; intro j8 hj8
  interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;>
    interval_cases j6 <;> interval_cases j7 <;> interval_cases j8 <;> decide +kernel

private theorem c_2_1_2 : visit highTest midParts 300 = true := by
  unfold midParts
  apply visit_cons; intro j3 hj3; apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5; apply visit_cons; intro j6 hj6
  apply visit_cons; intro j7 hj7; apply visit_cons; intro j8 hj8
  interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;>
    interval_cases j6 <;> interval_cases j7 <;> interval_cases j8 <;> decide +kernel

private theorem c_2_2_0 : visit highTest midParts 36 = true := by
  unfold midParts
  apply visit_cons; intro j3 hj3; apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5; apply visit_cons; intro j6 hj6
  apply visit_cons; intro j7 hj7; apply visit_cons; intro j8 hj8
  interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;>
    interval_cases j6 <;> interval_cases j7 <;> interval_cases j8 <;> decide +kernel

private theorem c_2_2_1 : visit highTest midParts 180 = true := by
  unfold midParts
  apply visit_cons; intro j3 hj3; apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5; apply visit_cons; intro j6 hj6
  apply visit_cons; intro j7 hj7; apply visit_cons; intro j8 hj8
  interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;>
    interval_cases j6 <;> interval_cases j7 <;> interval_cases j8 <;> decide +kernel

private theorem c_2_2_2 : visit highTest midParts 900 = true := by
  unfold midParts
  apply visit_cons; intro j3 hj3; apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5; apply visit_cons; intro j6 hj6
  apply visit_cons; intro j7 hj7; apply visit_cons; intro j8 hj8
  interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;>
    interval_cases j6 <;> interval_cases j7 <;> interval_cases j8 <;> decide +kernel

private theorem c_2_3_0 : visit highTest midParts 108 = true := by
  unfold midParts
  apply visit_cons; intro j3 hj3; apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5; apply visit_cons; intro j6 hj6
  apply visit_cons; intro j7 hj7; apply visit_cons; intro j8 hj8
  interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;>
    interval_cases j6 <;> interval_cases j7 <;> interval_cases j8 <;> decide +kernel

private theorem c_2_3_1 : visit highTest midParts 540 = true := by
  unfold midParts
  apply visit_cons; intro j3 hj3; apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5; apply visit_cons; intro j6 hj6
  apply visit_cons; intro j7 hj7; apply visit_cons; intro j8 hj8
  interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;>
    interval_cases j6 <;> interval_cases j7 <;> interval_cases j8 <;> decide +kernel

private theorem c_2_3_2 : visit highTest midParts 2700 = true := by
  unfold midParts
  apply visit_cons; intro j3 hj3; apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5; apply visit_cons; intro j6 hj6
  apply visit_cons; intro j7 hj7; apply visit_cons; intro j8 hj8
  interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;>
    interval_cases j6 <;> interval_cases j7 <;> interval_cases j8 <;> decide +kernel

private theorem c_3_0_0 : visit highTest midParts 8 = true := by
  unfold midParts
  apply visit_cons; intro j3 hj3; apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5; apply visit_cons; intro j6 hj6
  apply visit_cons; intro j7 hj7; apply visit_cons; intro j8 hj8
  interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;>
    interval_cases j6 <;> interval_cases j7 <;> interval_cases j8 <;> decide +kernel

private theorem c_3_0_1 : visit highTest midParts 40 = true := by
  unfold midParts
  apply visit_cons; intro j3 hj3; apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5; apply visit_cons; intro j6 hj6
  apply visit_cons; intro j7 hj7; apply visit_cons; intro j8 hj8
  interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;>
    interval_cases j6 <;> interval_cases j7 <;> interval_cases j8 <;> decide +kernel

private theorem c_3_0_2 : visit highTest midParts 200 = true := by
  unfold midParts
  apply visit_cons; intro j3 hj3; apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5; apply visit_cons; intro j6 hj6
  apply visit_cons; intro j7 hj7; apply visit_cons; intro j8 hj8
  interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;>
    interval_cases j6 <;> interval_cases j7 <;> interval_cases j8 <;> decide +kernel

private theorem c_3_1_0 : visit highTest midParts 24 = true := by
  unfold midParts
  apply visit_cons; intro j3 hj3; apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5; apply visit_cons; intro j6 hj6
  apply visit_cons; intro j7 hj7; apply visit_cons; intro j8 hj8
  interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;>
    interval_cases j6 <;> interval_cases j7 <;> interval_cases j8 <;> decide +kernel

private theorem c_3_1_1 : visit highTest midParts 120 = true := by
  unfold midParts
  apply visit_cons; intro j3 hj3; apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5; apply visit_cons; intro j6 hj6
  apply visit_cons; intro j7 hj7; apply visit_cons; intro j8 hj8
  interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;>
    interval_cases j6 <;> interval_cases j7 <;> interval_cases j8 <;> decide +kernel

private theorem c_3_1_2 : visit highTest midParts 600 = true := by
  unfold midParts
  apply visit_cons; intro j3 hj3; apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5; apply visit_cons; intro j6 hj6
  apply visit_cons; intro j7 hj7; apply visit_cons; intro j8 hj8
  interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;>
    interval_cases j6 <;> interval_cases j7 <;> interval_cases j8 <;> decide +kernel

private theorem c_3_2_0 : visit highTest midParts 72 = true := by
  unfold midParts
  apply visit_cons; intro j3 hj3; apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5; apply visit_cons; intro j6 hj6
  apply visit_cons; intro j7 hj7; apply visit_cons; intro j8 hj8
  interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;>
    interval_cases j6 <;> interval_cases j7 <;> interval_cases j8 <;> decide +kernel

private theorem c_3_2_1 : visit highTest midParts 360 = true := by
  unfold midParts
  apply visit_cons; intro j3 hj3; apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5; apply visit_cons; intro j6 hj6
  apply visit_cons; intro j7 hj7; apply visit_cons; intro j8 hj8
  interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;>
    interval_cases j6 <;> interval_cases j7 <;> interval_cases j8 <;> decide +kernel

private theorem c_3_2_2 : visit highTest midParts 1800 = true := by
  unfold midParts
  apply visit_cons; intro j3 hj3; apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5; apply visit_cons; intro j6 hj6
  apply visit_cons; intro j7 hj7; apply visit_cons; intro j8 hj8
  interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;>
    interval_cases j6 <;> interval_cases j7 <;> interval_cases j8 <;> decide +kernel

private theorem c_3_3_0 : visit highTest midParts 216 = true := by
  unfold midParts
  apply visit_cons; intro j3 hj3; apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5; apply visit_cons; intro j6 hj6
  apply visit_cons; intro j7 hj7; apply visit_cons; intro j8 hj8
  interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;>
    interval_cases j6 <;> interval_cases j7 <;> interval_cases j8 <;> decide +kernel

private theorem c_3_3_1 : visit highTest midParts 1080 = true := by
  unfold midParts
  apply visit_cons; intro j3 hj3; apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5; apply visit_cons; intro j6 hj6
  apply visit_cons; intro j7 hj7; apply visit_cons; intro j8 hj8
  interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;>
    interval_cases j6 <;> interval_cases j7 <;> interval_cases j8 <;> decide +kernel

private theorem c_3_3_2 : visit highTest midParts 5400 = true := by
  unfold midParts
  apply visit_cons; intro j3 hj3; apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5; apply visit_cons; intro j6 hj6
  apply visit_cons; intro j7 hj7; apply visit_cons; intro j8 hj8
  interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;>
    interval_cases j6 <;> interval_cases j7 <;> interval_cases j8 <;> decide +kernel

private theorem c_4_0_0 : visit highTest midParts 16 = true := by
  unfold midParts
  apply visit_cons; intro j3 hj3; apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5; apply visit_cons; intro j6 hj6
  apply visit_cons; intro j7 hj7; apply visit_cons; intro j8 hj8
  interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;>
    interval_cases j6 <;> interval_cases j7 <;> interval_cases j8 <;> decide +kernel

private theorem c_4_0_1 : visit highTest midParts 80 = true := by
  unfold midParts
  apply visit_cons; intro j3 hj3; apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5; apply visit_cons; intro j6 hj6
  apply visit_cons; intro j7 hj7; apply visit_cons; intro j8 hj8
  interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;>
    interval_cases j6 <;> interval_cases j7 <;> interval_cases j8 <;> decide +kernel

private theorem c_4_0_2 : visit highTest midParts 400 = true := by
  unfold midParts
  apply visit_cons; intro j3 hj3; apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5; apply visit_cons; intro j6 hj6
  apply visit_cons; intro j7 hj7; apply visit_cons; intro j8 hj8
  interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;>
    interval_cases j6 <;> interval_cases j7 <;> interval_cases j8 <;> decide +kernel

private theorem c_4_1_0 : visit highTest midParts 48 = true := by
  unfold midParts
  apply visit_cons; intro j3 hj3; apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5; apply visit_cons; intro j6 hj6
  apply visit_cons; intro j7 hj7; apply visit_cons; intro j8 hj8
  interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;>
    interval_cases j6 <;> interval_cases j7 <;> interval_cases j8 <;> decide +kernel

private theorem c_4_1_1 : visit highTest midParts 240 = true := by
  unfold midParts
  apply visit_cons; intro j3 hj3; apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5; apply visit_cons; intro j6 hj6
  apply visit_cons; intro j7 hj7; apply visit_cons; intro j8 hj8
  interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;>
    interval_cases j6 <;> interval_cases j7 <;> interval_cases j8 <;> decide +kernel

private theorem c_4_1_2 : visit highTest midParts 1200 = true := by
  unfold midParts
  apply visit_cons; intro j3 hj3; apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5; apply visit_cons; intro j6 hj6
  apply visit_cons; intro j7 hj7; apply visit_cons; intro j8 hj8
  interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;>
    interval_cases j6 <;> interval_cases j7 <;> interval_cases j8 <;> decide +kernel

private theorem c_4_2_0 : visit highTest midParts 144 = true := by
  unfold midParts
  apply visit_cons; intro j3 hj3; apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5; apply visit_cons; intro j6 hj6
  apply visit_cons; intro j7 hj7; apply visit_cons; intro j8 hj8
  interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;>
    interval_cases j6 <;> interval_cases j7 <;> interval_cases j8 <;> decide +kernel

private theorem c_4_2_1 : visit highTest midParts 720 = true := by
  unfold midParts
  apply visit_cons; intro j3 hj3; apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5; apply visit_cons; intro j6 hj6
  apply visit_cons; intro j7 hj7; apply visit_cons; intro j8 hj8
  interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;>
    interval_cases j6 <;> interval_cases j7 <;> interval_cases j8 <;> decide +kernel

private theorem c_4_2_2 : visit highTest midParts 3600 = true := by
  unfold midParts
  apply visit_cons; intro j3 hj3; apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5; apply visit_cons; intro j6 hj6
  apply visit_cons; intro j7 hj7; apply visit_cons; intro j8 hj8
  interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;>
    interval_cases j6 <;> interval_cases j7 <;> interval_cases j8 <;> decide +kernel

private theorem c_4_3_0 : visit highTest midParts 432 = true := by
  unfold midParts
  apply visit_cons; intro j3 hj3; apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5; apply visit_cons; intro j6 hj6
  apply visit_cons; intro j7 hj7; apply visit_cons; intro j8 hj8
  interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;>
    interval_cases j6 <;> interval_cases j7 <;> interval_cases j8 <;> decide +kernel

private theorem c_4_3_1 : visit highTest midParts 2160 = true := by
  unfold midParts
  apply visit_cons; intro j3 hj3; apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5; apply visit_cons; intro j6 hj6
  apply visit_cons; intro j7 hj7; apply visit_cons; intro j8 hj8
  interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;>
    interval_cases j6 <;> interval_cases j7 <;> interval_cases j8 <;> decide +kernel

private theorem c_4_3_2 : visit highTest midParts 10800 = true := by
  unfold midParts
  apply visit_cons; intro j3 hj3; apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5; apply visit_cons; intro j6 hj6
  apply visit_cons; intro j7 hj7; apply visit_cons; intro j8 hj8
  interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;>
    interval_cases j6 <;> interval_cases j7 <;> interval_cases j8 <;> decide +kernel

private theorem c_5_0_0 : visit highTest midParts 32 = true := by
  unfold midParts
  apply visit_cons; intro j3 hj3; apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5; apply visit_cons; intro j6 hj6
  apply visit_cons; intro j7 hj7; apply visit_cons; intro j8 hj8
  interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;>
    interval_cases j6 <;> interval_cases j7 <;> interval_cases j8 <;> decide +kernel

private theorem c_5_0_1 : visit highTest midParts 160 = true := by
  unfold midParts
  apply visit_cons; intro j3 hj3; apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5; apply visit_cons; intro j6 hj6
  apply visit_cons; intro j7 hj7; apply visit_cons; intro j8 hj8
  interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;>
    interval_cases j6 <;> interval_cases j7 <;> interval_cases j8 <;> decide +kernel

private theorem c_5_0_2 : visit highTest midParts 800 = true := by
  unfold midParts
  apply visit_cons; intro j3 hj3; apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5; apply visit_cons; intro j6 hj6
  apply visit_cons; intro j7 hj7; apply visit_cons; intro j8 hj8
  interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;>
    interval_cases j6 <;> interval_cases j7 <;> interval_cases j8 <;> decide +kernel

private theorem c_5_1_0 : visit highTest midParts 96 = true := by
  unfold midParts
  apply visit_cons; intro j3 hj3; apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5; apply visit_cons; intro j6 hj6
  apply visit_cons; intro j7 hj7; apply visit_cons; intro j8 hj8
  interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;>
    interval_cases j6 <;> interval_cases j7 <;> interval_cases j8 <;> decide +kernel

private theorem c_5_1_1 : visit highTest midParts 480 = true := by
  unfold midParts
  apply visit_cons; intro j3 hj3; apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5; apply visit_cons; intro j6 hj6
  apply visit_cons; intro j7 hj7; apply visit_cons; intro j8 hj8
  interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;>
    interval_cases j6 <;> interval_cases j7 <;> interval_cases j8 <;> decide +kernel

private theorem c_5_1_2 : visit highTest midParts 2400 = true := by
  unfold midParts
  apply visit_cons; intro j3 hj3; apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5; apply visit_cons; intro j6 hj6
  apply visit_cons; intro j7 hj7; apply visit_cons; intro j8 hj8
  interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;>
    interval_cases j6 <;> interval_cases j7 <;> interval_cases j8 <;> decide +kernel

private theorem c_5_2_0 : visit highTest midParts 288 = true := by
  unfold midParts
  apply visit_cons; intro j3 hj3; apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5; apply visit_cons; intro j6 hj6
  apply visit_cons; intro j7 hj7; apply visit_cons; intro j8 hj8
  interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;>
    interval_cases j6 <;> interval_cases j7 <;> interval_cases j8 <;> decide +kernel

private theorem c_5_2_1 : visit highTest midParts 1440 = true := by
  unfold midParts
  apply visit_cons; intro j3 hj3; apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5; apply visit_cons; intro j6 hj6
  apply visit_cons; intro j7 hj7; apply visit_cons; intro j8 hj8
  interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;>
    interval_cases j6 <;> interval_cases j7 <;> interval_cases j8 <;> decide +kernel

private theorem c_5_2_2 : visit highTest midParts 7200 = true := by
  unfold midParts
  apply visit_cons; intro j3 hj3; apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5; apply visit_cons; intro j6 hj6
  apply visit_cons; intro j7 hj7; apply visit_cons; intro j8 hj8
  interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;>
    interval_cases j6 <;> interval_cases j7 <;> interval_cases j8 <;> decide +kernel

private theorem c_5_3_0 : visit highTest midParts 864 = true := by
  unfold midParts
  apply visit_cons; intro j3 hj3; apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5; apply visit_cons; intro j6 hj6
  apply visit_cons; intro j7 hj7; apply visit_cons; intro j8 hj8
  interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;>
    interval_cases j6 <;> interval_cases j7 <;> interval_cases j8 <;> decide +kernel

private theorem c_5_3_1 : visit highTest midParts 4320 = true := by
  unfold midParts
  apply visit_cons; intro j3 hj3; apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5; apply visit_cons; intro j6 hj6
  apply visit_cons; intro j7 hj7; apply visit_cons; intro j8 hj8
  interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;>
    interval_cases j6 <;> interval_cases j7 <;> interval_cases j8 <;> decide +kernel

private theorem c_5_3_2 : visit highTest midParts 21600 = true := by
  unfold midParts
  apply visit_cons; intro j3 hj3; apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5; apply visit_cons; intro j6 hj6
  apply visit_cons; intro j7 hj7; apply visit_cons; intro j8 hj8
  interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;>
    interval_cases j6 <;> interval_cases j7 <;> interval_cases j8 <;> decide +kernel

private theorem highChecked : visit highTest highParts 1 = true := by
  unfold highParts
  apply visit_cons
  intro j0 hj0
  interval_cases j0
  · apply chk_branch 1
    · exact chk_tail3 1 c_0_0_0 c_0_0_1 c_0_0_2
    · exact chk_tail3 3 c_0_1_0 c_0_1_1 c_0_1_2
    · exact chk_tail3 9 c_0_2_0 c_0_2_1 c_0_2_2
    · exact chk_tail3 27 c_0_3_0 c_0_3_1 c_0_3_2
  · apply chk_branch 2
    · exact chk_tail3 2 c_1_0_0 c_1_0_1 c_1_0_2
    · exact chk_tail3 6 c_1_1_0 c_1_1_1 c_1_1_2
    · exact chk_tail3 18 c_1_2_0 c_1_2_1 c_1_2_2
    · exact chk_tail3 54 c_1_3_0 c_1_3_1 c_1_3_2
  · apply chk_branch 4
    · exact chk_tail3 4 c_2_0_0 c_2_0_1 c_2_0_2
    · exact chk_tail3 12 c_2_1_0 c_2_1_1 c_2_1_2
    · exact chk_tail3 36 c_2_2_0 c_2_2_1 c_2_2_2
    · exact chk_tail3 108 c_2_3_0 c_2_3_1 c_2_3_2
  · apply chk_branch 8
    · exact chk_tail3 8 c_3_0_0 c_3_0_1 c_3_0_2
    · exact chk_tail3 24 c_3_1_0 c_3_1_1 c_3_1_2
    · exact chk_tail3 72 c_3_2_0 c_3_2_1 c_3_2_2
    · exact chk_tail3 216 c_3_3_0 c_3_3_1 c_3_3_2
  · apply chk_branch 16
    · exact chk_tail3 16 c_4_0_0 c_4_0_1 c_4_0_2
    · exact chk_tail3 48 c_4_1_0 c_4_1_1 c_4_1_2
    · exact chk_tail3 144 c_4_2_0 c_4_2_1 c_4_2_2
    · exact chk_tail3 432 c_4_3_0 c_4_3_1 c_4_3_2
  · apply chk_branch 32
    · exact chk_tail3 32 c_5_0_0 c_5_0_1 c_5_0_2
    · exact chk_tail3 96 c_5_1_0 c_5_1_1 c_5_1_2
    · exact chk_tail3 288 c_5_2_0 c_5_2_1 c_5_2_2
    · exact chk_tail3 864 c_5_3_0 c_5_3_1 c_5_3_2

private theorem highBound (n k : ℕ) (hn : k ^ 2 < n)
    (ha : 48 ≤ k) (hw : k ≤ 53)
    (hcomp : ∀ p ∈ highPrimes, ∀ i < k, n + i ≠ p)
    (hanchor : HasAnchor n k) : (smoothIndices n k).card ≤ (smallPrimes k).card := by
  apply le_trans _ (highCap k ha hw)
  exact finite_case n k 3099044504245996706400 48 53 15 highModulus highParts highPrimes highSieves highSieves4 ha hw hn
    (highLCM k ha hw) (by decide +kernel) (by decide +kernel) (highPrimePowers k ha hw) hcomp
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) highChecked hanchor

end OMA.P_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2

open OMA.P_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2 in
theorem OMA.solution : OMA.R_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1.H2 := by
  intro n k S A hc hn ha hw hanchor _h0 _hlast hcard
  have hle := highBound n k hn ha hw (by
    intro p hp i hi he
    have hprime : p.Prime := by
      simp only [highPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    apply (hc i hi).2
    rw [he]
    exact hprime) hanchor
  change S.card ≤ A.card at hle
  omega
