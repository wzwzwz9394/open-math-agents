import OMAReductions.R_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1

-- Credit: @bigdegenenergy

namespace OMA.P_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3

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

theorem finite_case2 (n k L a w cap R e : ℕ) (tail : List (ℕ × ℕ))
    (primes sieves sieves4 : List ℕ) (P : ℕ → Prop)
    (ha : a ≤ k) (hw : k ≤ w) (hn : k ^ 2 < n)
    (hL : intervalLCM k ∣ L) (hL0 : L ≠ 0) (hR : R ≠ 0)
    (hrP : ∀ p ∈ smallPrimes k, p ^ Nat.log p (L + w) ∣ R)
    (hcomp : ∀ p ∈ primes, ∀ i < k, n + i ≠ p)
    (hsieves : ∀ p ∈ sieves, p.Prime ∧ w ≤ 2 * p)
    (hsieves4 : ∀ p ∈ sieves4, p.Prime ∧ w ≤ 4 * p)
    (hnd : (((2, e) :: tail).map Prod.fst).Nodup)
    (hps : L.primeFactors ⊆ (((2, e) :: tail).map Prod.fst).toFinset)
    (hpe : ∀ pe ∈ (2, e) :: tail, L.factorization pe.1 < pe.2)
    (ht : ∀ j < e, P j →
      visit (fastCheck R a w cap primes sieves sieves4) tail (2 ^ j) = true)
    (ha1 : ∃ i ∈ smoothIndices n k, (n + i) ∣ (otherSmooth n k i).lcm (distance i) ∧
      P ((n + i).factorization 2)) :
    (smoothIndices n k).card ≤ cap := by
  obtain ⟨i, his, hlocal, hP⟩ := ha1
  have hi := Finset.mem_range.mp (Finset.mem_filter.mp his).1
  have hd : n + i ∣ L := hlocal.trans ((distanceLCM_dvd n k i his).trans hL)
  have hg0 : n + i ≠ 0 := by omega
  have hfac := (Nat.factorization_le_iff_dvd hg0 hL0).mpr hd
  have h2e : (n + i).factorization 2 < e :=
    (hfac 2).trans_lt (hpe (2, e) (by simp))
  have hcheck :=
    visit_sound _ (n + i).factorization tail (2 ^ (n + i).factorization 2) (ht _ h2e hP)
      (fun pe hp => (hfac pe.1).trans_lt (hpe pe (by simp [hp])))
  have hprod := anchor_parts L (n + i) ((2, e) :: tail) hL0 hg0 hd hnd hps
  rw [List.map_cons, List.prod_cons] at hprod
  have key : 2 ^ (n + i).factorization 2 *
      (tail.map (fun pe => pe.1 ^ (n + i).factorization pe.1)).prod = n + i := hprod
  rw [key] at hcheck
  have hgL : n + i ≤ L := Nat.le_of_dvd (Nat.pos_of_ne_zero hL0) hd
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

private def midParts : List (ℕ × ℕ) :=
  [(13, 2), (17, 2), (19, 2), (23, 2), (29, 2), (31, 2), (37, 2), (41, 2), (43, 2), (47, 2), (53, 2), (59, 2), (61, 2)]

private def p11Parts : List (ℕ × ℕ) := (11, 2) :: midParts
private def p7Parts : List (ℕ × ℕ) := (7, 3) :: p11Parts
private def leafParts : List (ℕ × ℕ) := (5, 3) :: p7Parts
private def tailParts : List (ℕ × ℕ) := (3, 4) :: leafParts
private def highParts : List (ℕ × ℕ) := (2, 7) :: tailParts


private def highPrimes : List ℕ :=
  [4159, 4231, 4297, 4391, 4463, 4523, 4649, 4751, 4813, 4889, 4957, 5051, 5119, 5237, 5303, 5449, 5639, 5827, 6781, 6899]

private def highSieves : List ℕ := [61, 59, 53, 47, 43, 41, 37]

private def highSieves4 : List ℕ := [31, 29, 23, 19, 17]

private def highModulus : ℕ :=
  2558691406368218711275156455550480833087669557151904215174536437321354467890130547660228047569503905619950380209281511249257679982510019426085792465548757253916223087167025515908222832131960502133712709113110446702550599684665977302437725045070941522164336280783716968725830400884667221118409976815437630419588088154167580318361775784157106644977142073736032100753899367658797076620414488370158898641977141171180869663605648728980343855513600000000000000000000000000000000000000

private def highTest : ℕ → Bool :=
  fastCheck highModulus 64 67 18 highPrimes highSieves highSieves4

private theorem highLCM (k : ℕ) (ha : 64 ≤ k) (hw : k ≤ 67) :
    intervalLCM k ∣ 1182266884102822267511361600 := by
  interval_cases k <;> decide +kernel

private theorem highCap (k : ℕ) (ha : 64 ≤ k) (hw : k ≤ 67) :
    18 ≤ (smallPrimes k).card := by
  interval_cases k <;> decide +kernel

private theorem highPrimePowers (k : ℕ) (ha : 64 ≤ k) (hw : k ≤ 67) :
    ∀ p ∈ smallPrimes k, p ^ Nat.log p (1182266884102822267511361600 + 67) ∣ highModulus := by
  interval_cases k <;> decide +kernel


private theorem chk_p11 (x : ℕ)
    (h0 : visit highTest midParts (x * 11 ^ 0) = true)
    (h1 : visit highTest midParts (x * 11 ^ 1) = true) :
    visit highTest p11Parts x = true := by
  unfold p11Parts
  apply visit_cons
  intro jj hjj
  interval_cases jj
  · exact h0
  · exact h1

private theorem chk_p7 (x : ℕ)
    (h0 : visit highTest p11Parts (x * 7 ^ 0) = true)
    (h1 : visit highTest p11Parts (x * 7 ^ 1) = true)
    (h2 : visit highTest p11Parts (x * 7 ^ 2) = true) :
    visit highTest p7Parts x = true := by
  unfold p7Parts
  apply visit_cons
  intro jj hjj
  interval_cases jj
  · exact h0
  · exact h1
  · exact h2

private theorem chk_p5 (x : ℕ)
    (h0 : visit highTest p7Parts (x * 5 ^ 0) = true)
    (h1 : visit highTest p7Parts (x * 5 ^ 1) = true)
    (h2 : visit highTest p7Parts (x * 5 ^ 2) = true) :
    visit highTest leafParts x = true := by
  unfold leafParts
  apply visit_cons
  intro jj hjj
  interval_cases jj
  · exact h0
  · exact h1
  · exact h2

private theorem chk_p3 (x : ℕ)
    (h0 : visit highTest leafParts (x * 3 ^ 0) = true)
    (h1 : visit highTest leafParts (x * 3 ^ 1) = true)
    (h2 : visit highTest leafParts (x * 3 ^ 2) = true)
    (h3 : visit highTest leafParts (x * 3 ^ 3) = true) :
    visit highTest tailParts x = true := by
  unfold tailParts
  apply visit_cons
  intro jj hjj
  interval_cases jj
  · exact h0
  · exact h1
  · exact h2
  · exact h3

private theorem c_4_0_0_0_0 : visit highTest midParts 16 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_0_0_0_1 : visit highTest midParts 176 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_0_0_1_0 : visit highTest midParts 112 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_0_0_1_1 : visit highTest midParts 1232 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_0_0_2_0 : visit highTest midParts 784 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_0_0_2_1 : visit highTest midParts 8624 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_0_1_0_0 : visit highTest midParts 80 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_0_1_0_1 : visit highTest midParts 880 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_0_1_1_0 : visit highTest midParts 560 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_0_1_1_1 : visit highTest midParts 6160 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_0_1_2_0 : visit highTest midParts 3920 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_0_1_2_1 : visit highTest midParts 43120 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_0_2_0_0 : visit highTest midParts 400 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_0_2_0_1 : visit highTest midParts 4400 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_0_2_1_0 : visit highTest midParts 2800 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_0_2_1_1 : visit highTest midParts 30800 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_0_2_2_0 : visit highTest midParts 19600 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_0_2_2_1 : visit highTest midParts 215600 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_1_0_0_0 : visit highTest midParts 48 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_1_0_0_1 : visit highTest midParts 528 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_1_0_1_0 : visit highTest midParts 336 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_1_0_1_1 : visit highTest midParts 3696 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_1_0_2_0 : visit highTest midParts 2352 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_1_0_2_1 : visit highTest midParts 25872 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_1_1_0_0 : visit highTest midParts 240 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_1_1_0_1 : visit highTest midParts 2640 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_1_1_1_0 : visit highTest midParts 1680 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_1_1_1_1 : visit highTest midParts 18480 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_1_1_2_0 : visit highTest midParts 11760 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_1_1_2_1 : visit highTest midParts 129360 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_1_2_0_0 : visit highTest midParts 1200 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_1_2_0_1 : visit highTest midParts 13200 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_1_2_1_0 : visit highTest midParts 8400 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_1_2_1_1 : visit highTest midParts 92400 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_1_2_2_0 : visit highTest midParts 58800 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_1_2_2_1 : visit highTest midParts 646800 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_2_0_0_0 : visit highTest midParts 144 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_2_0_0_1 : visit highTest midParts 1584 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_2_0_1_0 : visit highTest midParts 1008 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_2_0_1_1 : visit highTest midParts 11088 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_2_0_2_0 : visit highTest midParts 7056 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_2_0_2_1 : visit highTest midParts 77616 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_2_1_0_0 : visit highTest midParts 720 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_2_1_0_1 : visit highTest midParts 7920 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_2_1_1_0 : visit highTest midParts 5040 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_2_1_1_1 : visit highTest midParts 55440 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_2_1_2_0 : visit highTest midParts 35280 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_2_1_2_1 : visit highTest midParts 388080 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_2_2_0_0 : visit highTest midParts 3600 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_2_2_0_1 : visit highTest midParts 39600 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_2_2_1_0 : visit highTest midParts 25200 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_2_2_1_1 : visit highTest midParts 277200 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_2_2_2_0 : visit highTest midParts 176400 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_2_2_2_1 : visit highTest midParts 1940400 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_3_0_0_0 : visit highTest midParts 432 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_3_0_0_1 : visit highTest midParts 4752 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_3_0_1_0 : visit highTest midParts 3024 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_3_0_1_1 : visit highTest midParts 33264 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_3_0_2_0 : visit highTest midParts 21168 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_3_0_2_1 : visit highTest midParts 232848 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_3_1_0_0 : visit highTest midParts 2160 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_3_1_0_1 : visit highTest midParts 23760 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_3_1_1_0 : visit highTest midParts 15120 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_3_1_1_1 : visit highTest midParts 166320 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_3_1_2_0 : visit highTest midParts 105840 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_3_1_2_1 : visit highTest midParts 1164240 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_3_2_0_0 : visit highTest midParts 10800 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_3_2_0_1 : visit highTest midParts 118800 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_3_2_1_0 : visit highTest midParts 75600 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_3_2_1_1 : visit highTest midParts 831600 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_3_2_2_0 : visit highTest midParts 529200 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_4_3_2_2_1 : visit highTest midParts 5821200 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_0_0_0_0 : visit highTest midParts 32 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_0_0_0_1 : visit highTest midParts 352 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_0_0_1_0 : visit highTest midParts 224 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_0_0_1_1 : visit highTest midParts 2464 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_0_0_2_0 : visit highTest midParts 1568 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_0_0_2_1 : visit highTest midParts 17248 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_0_1_0_0 : visit highTest midParts 160 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_0_1_0_1 : visit highTest midParts 1760 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_0_1_1_0 : visit highTest midParts 1120 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_0_1_1_1 : visit highTest midParts 12320 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_0_1_2_0 : visit highTest midParts 7840 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_0_1_2_1 : visit highTest midParts 86240 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_0_2_0_0 : visit highTest midParts 800 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_0_2_0_1 : visit highTest midParts 8800 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_0_2_1_0 : visit highTest midParts 5600 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_0_2_1_1 : visit highTest midParts 61600 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_0_2_2_0 : visit highTest midParts 39200 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_0_2_2_1 : visit highTest midParts 431200 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_1_0_0_0 : visit highTest midParts 96 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_1_0_0_1 : visit highTest midParts 1056 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_1_0_1_0 : visit highTest midParts 672 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_1_0_1_1 : visit highTest midParts 7392 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_1_0_2_0 : visit highTest midParts 4704 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_1_0_2_1 : visit highTest midParts 51744 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_1_1_0_0 : visit highTest midParts 480 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_1_1_0_1 : visit highTest midParts 5280 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_1_1_1_0 : visit highTest midParts 3360 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_1_1_1_1 : visit highTest midParts 36960 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_1_1_2_0 : visit highTest midParts 23520 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_1_1_2_1 : visit highTest midParts 258720 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_1_2_0_0 : visit highTest midParts 2400 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_1_2_0_1 : visit highTest midParts 26400 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_1_2_1_0 : visit highTest midParts 16800 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_1_2_1_1 : visit highTest midParts 184800 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_1_2_2_0 : visit highTest midParts 117600 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_1_2_2_1 : visit highTest midParts 1293600 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_2_0_0_0 : visit highTest midParts 288 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_2_0_0_1 : visit highTest midParts 3168 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_2_0_1_0 : visit highTest midParts 2016 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_2_0_1_1 : visit highTest midParts 22176 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_2_0_2_0 : visit highTest midParts 14112 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_2_0_2_1 : visit highTest midParts 155232 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_2_1_0_0 : visit highTest midParts 1440 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_2_1_0_1 : visit highTest midParts 15840 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_2_1_1_0 : visit highTest midParts 10080 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_2_1_1_1 : visit highTest midParts 110880 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_2_1_2_0 : visit highTest midParts 70560 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_2_1_2_1 : visit highTest midParts 776160 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_2_2_0_0 : visit highTest midParts 7200 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_2_2_0_1 : visit highTest midParts 79200 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_2_2_1_0 : visit highTest midParts 50400 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_2_2_1_1 : visit highTest midParts 554400 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_2_2_2_0 : visit highTest midParts 352800 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_2_2_2_1 : visit highTest midParts 3880800 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_3_0_0_0 : visit highTest midParts 864 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_3_0_0_1 : visit highTest midParts 9504 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_3_0_1_0 : visit highTest midParts 6048 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_3_0_1_1 : visit highTest midParts 66528 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_3_0_2_0 : visit highTest midParts 42336 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_3_0_2_1 : visit highTest midParts 465696 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_3_1_0_0 : visit highTest midParts 4320 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_3_1_0_1 : visit highTest midParts 47520 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_3_1_1_0 : visit highTest midParts 30240 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_3_1_1_1 : visit highTest midParts 332640 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_3_1_2_0 : visit highTest midParts 211680 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_3_1_2_1 : visit highTest midParts 2328480 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_3_2_0_0 : visit highTest midParts 21600 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_3_2_0_1 : visit highTest midParts 237600 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_3_2_1_0 : visit highTest midParts 151200 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_3_2_1_1 : visit highTest midParts 1663200 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_3_2_2_0 : visit highTest midParts 1058400 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_5_3_2_2_1 : visit highTest midParts 11642400 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem top_4 : visit highTest tailParts (2 ^ 4) = true :=
  chk_p3 16
    (chk_p5 16
      (chk_p7 16 (chk_p11 16 c_4_0_0_0_0 c_4_0_0_0_1)
        (chk_p11 112 c_4_0_0_1_0 c_4_0_0_1_1)
        (chk_p11 784 c_4_0_0_2_0 c_4_0_0_2_1))
      (chk_p7 80 (chk_p11 80 c_4_0_1_0_0 c_4_0_1_0_1)
        (chk_p11 560 c_4_0_1_1_0 c_4_0_1_1_1)
        (chk_p11 3920 c_4_0_1_2_0 c_4_0_1_2_1))
      (chk_p7 400 (chk_p11 400 c_4_0_2_0_0 c_4_0_2_0_1)
        (chk_p11 2800 c_4_0_2_1_0 c_4_0_2_1_1)
        (chk_p11 19600 c_4_0_2_2_0 c_4_0_2_2_1)))
    (chk_p5 48
      (chk_p7 48 (chk_p11 48 c_4_1_0_0_0 c_4_1_0_0_1)
        (chk_p11 336 c_4_1_0_1_0 c_4_1_0_1_1)
        (chk_p11 2352 c_4_1_0_2_0 c_4_1_0_2_1))
      (chk_p7 240 (chk_p11 240 c_4_1_1_0_0 c_4_1_1_0_1)
        (chk_p11 1680 c_4_1_1_1_0 c_4_1_1_1_1)
        (chk_p11 11760 c_4_1_1_2_0 c_4_1_1_2_1))
      (chk_p7 1200 (chk_p11 1200 c_4_1_2_0_0 c_4_1_2_0_1)
        (chk_p11 8400 c_4_1_2_1_0 c_4_1_2_1_1)
        (chk_p11 58800 c_4_1_2_2_0 c_4_1_2_2_1)))
    (chk_p5 144
      (chk_p7 144 (chk_p11 144 c_4_2_0_0_0 c_4_2_0_0_1)
        (chk_p11 1008 c_4_2_0_1_0 c_4_2_0_1_1)
        (chk_p11 7056 c_4_2_0_2_0 c_4_2_0_2_1))
      (chk_p7 720 (chk_p11 720 c_4_2_1_0_0 c_4_2_1_0_1)
        (chk_p11 5040 c_4_2_1_1_0 c_4_2_1_1_1)
        (chk_p11 35280 c_4_2_1_2_0 c_4_2_1_2_1))
      (chk_p7 3600 (chk_p11 3600 c_4_2_2_0_0 c_4_2_2_0_1)
        (chk_p11 25200 c_4_2_2_1_0 c_4_2_2_1_1)
        (chk_p11 176400 c_4_2_2_2_0 c_4_2_2_2_1)))
    (chk_p5 432
      (chk_p7 432 (chk_p11 432 c_4_3_0_0_0 c_4_3_0_0_1)
        (chk_p11 3024 c_4_3_0_1_0 c_4_3_0_1_1)
        (chk_p11 21168 c_4_3_0_2_0 c_4_3_0_2_1))
      (chk_p7 2160 (chk_p11 2160 c_4_3_1_0_0 c_4_3_1_0_1)
        (chk_p11 15120 c_4_3_1_1_0 c_4_3_1_1_1)
        (chk_p11 105840 c_4_3_1_2_0 c_4_3_1_2_1))
      (chk_p7 10800 (chk_p11 10800 c_4_3_2_0_0 c_4_3_2_0_1)
        (chk_p11 75600 c_4_3_2_1_0 c_4_3_2_1_1)
        (chk_p11 529200 c_4_3_2_2_0 c_4_3_2_2_1)))

private theorem top_5 : visit highTest tailParts (2 ^ 5) = true :=
  chk_p3 32
    (chk_p5 32
      (chk_p7 32 (chk_p11 32 c_5_0_0_0_0 c_5_0_0_0_1)
        (chk_p11 224 c_5_0_0_1_0 c_5_0_0_1_1)
        (chk_p11 1568 c_5_0_0_2_0 c_5_0_0_2_1))
      (chk_p7 160 (chk_p11 160 c_5_0_1_0_0 c_5_0_1_0_1)
        (chk_p11 1120 c_5_0_1_1_0 c_5_0_1_1_1)
        (chk_p11 7840 c_5_0_1_2_0 c_5_0_1_2_1))
      (chk_p7 800 (chk_p11 800 c_5_0_2_0_0 c_5_0_2_0_1)
        (chk_p11 5600 c_5_0_2_1_0 c_5_0_2_1_1)
        (chk_p11 39200 c_5_0_2_2_0 c_5_0_2_2_1)))
    (chk_p5 96
      (chk_p7 96 (chk_p11 96 c_5_1_0_0_0 c_5_1_0_0_1)
        (chk_p11 672 c_5_1_0_1_0 c_5_1_0_1_1)
        (chk_p11 4704 c_5_1_0_2_0 c_5_1_0_2_1))
      (chk_p7 480 (chk_p11 480 c_5_1_1_0_0 c_5_1_1_0_1)
        (chk_p11 3360 c_5_1_1_1_0 c_5_1_1_1_1)
        (chk_p11 23520 c_5_1_1_2_0 c_5_1_1_2_1))
      (chk_p7 2400 (chk_p11 2400 c_5_1_2_0_0 c_5_1_2_0_1)
        (chk_p11 16800 c_5_1_2_1_0 c_5_1_2_1_1)
        (chk_p11 117600 c_5_1_2_2_0 c_5_1_2_2_1)))
    (chk_p5 288
      (chk_p7 288 (chk_p11 288 c_5_2_0_0_0 c_5_2_0_0_1)
        (chk_p11 2016 c_5_2_0_1_0 c_5_2_0_1_1)
        (chk_p11 14112 c_5_2_0_2_0 c_5_2_0_2_1))
      (chk_p7 1440 (chk_p11 1440 c_5_2_1_0_0 c_5_2_1_0_1)
        (chk_p11 10080 c_5_2_1_1_0 c_5_2_1_1_1)
        (chk_p11 70560 c_5_2_1_2_0 c_5_2_1_2_1))
      (chk_p7 7200 (chk_p11 7200 c_5_2_2_0_0 c_5_2_2_0_1)
        (chk_p11 50400 c_5_2_2_1_0 c_5_2_2_1_1)
        (chk_p11 352800 c_5_2_2_2_0 c_5_2_2_2_1)))
    (chk_p5 864
      (chk_p7 864 (chk_p11 864 c_5_3_0_0_0 c_5_3_0_0_1)
        (chk_p11 6048 c_5_3_0_1_0 c_5_3_0_1_1)
        (chk_p11 42336 c_5_3_0_2_0 c_5_3_0_2_1))
      (chk_p7 4320 (chk_p11 4320 c_5_3_1_0_0 c_5_3_1_0_1)
        (chk_p11 30240 c_5_3_1_1_0 c_5_3_1_1_1)
        (chk_p11 211680 c_5_3_1_2_0 c_5_3_1_2_1))
      (chk_p7 21600 (chk_p11 21600 c_5_3_2_0_0 c_5_3_2_0_1)
        (chk_p11 151200 c_5_3_2_1_0 c_5_3_2_1_1)
        (chk_p11 1058400 c_5_3_2_2_0 c_5_3_2_2_1)))

private theorem highChecked : ∀ j < 7, (fun j => 4 ≤ j ∧ j ≤ 5) j →
    visit highTest tailParts (2 ^ j) = true := by
  intro j hj hP
  have hP' : 4 ≤ j ∧ j ≤ 5 := hP
  obtain ⟨hlo, hhi⟩ := hP'
  interval_cases j
  · exact top_4
  · exact top_5

private theorem highBound (n k : ℕ) (hn : k ^ 2 < n)
    (ha : 64 ≤ k) (hw : k ≤ 67)
    (hcomp : ∀ p ∈ highPrimes, ∀ i < k, n + i ≠ p)
    (hanchor : ∃ i ∈ smoothIndices n k, (n + i) ∣ (otherSmooth n k i).lcm (distance i) ∧
      (fun j => 4 ≤ j ∧ j ≤ 5) ((n + i).factorization 2)) :
    (smoothIndices n k).card ≤ (smallPrimes k).card := by
  apply le_trans _ (highCap k ha hw)
  exact finite_case2 n k 1182266884102822267511361600 64 67 18 highModulus 7 tailParts
    highPrimes highSieves highSieves4 (fun j => 4 ≤ j ∧ j ≤ 5) ha hw hn
    (highLCM k ha hw) (by decide +kernel) (by decide +kernel) (highPrimePowers k ha hw) hcomp
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) highChecked hanchor

end OMA.P_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3

open OMA.P_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3 in
theorem OMA.solution : OMA.R_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1.H3 := by
  intro n k S A hc hn _hL ha hw hanchor _h0 _hlast hcard
  have hle := highBound n k hn ha hw (by
    intro p hp i hi he
    have hprime : p.Prime := by
      simp only [highPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    apply (hc i hi).2
    rw [he]
    exact hprime) hanchor
  change S.card ≤ A.card at hle
  omega
