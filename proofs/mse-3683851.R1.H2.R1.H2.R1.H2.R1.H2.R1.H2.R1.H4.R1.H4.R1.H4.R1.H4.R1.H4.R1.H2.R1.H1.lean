import OMAReductions.R_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1

-- Credit: @huurou
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e3661deef36595d7bca3e97f1b98ee8160d42088/proofs/mse-3683851.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H1.lean (adapted from the 68–71 case by @mjkang-estrella)

/-!
# Weak Grimm conjecture, smooth-core case 72 ≤ k ≤ 73

Daniel W.'s question https://math.stackexchange.com/questions/3683851,
formalized by @jarrettbranch. This proves one registered step only.
The smoothness and anchor reductions are due to @faddat and @bigdegenenergy.
The divisibility lemmas, screens and witness checks below adapt
@bigdegenenergy's proof of the 62–63 case:
https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mse-3683851.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H2.lean

最大の素数は71で、最小公倍数には16,515,072個の約数がある。
大きな素因数pを持つアンカーは、同じ区間内にpだけ離れた滑らかな項を必要とする。
pを除いた部分が共通する約数をまとめてこの条件を調べ、残る区間を個別に検査する。
-/

namespace Grimm72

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

/-- If an endpoint cannot be smooth, this window is irrelevant. -/
private def endpoints (R a w n : ℕ) : Bool :=
  Nat.beq (Nat.mod R n) 0 &&
    (List.range (w-a+1)).any fun i => Nat.beq (Nat.mod R (n+(a+i-1))) 0

private theorem endpoints_of (n k R a w : ℕ) (ha : a ≤ k) (hw : k ≤ w)
    (ho : 0 ∈ smoothIndices n k) (hl : k-1 ∈ smoothIndices n k)
    (hdvd : ∀ i ∈ smoothIndices n k, n + i ∣ R) : endpoints R a w n = true := by
  rw [endpoints, Bool.and_eq_true]
  refine ⟨Nat.beq_eq.mpr (Nat.mod_eq_zero_of_dvd (by simpa using hdvd 0 ho)), ?_⟩
  apply List.any_eq_true.mpr
  refine ⟨k-a, List.mem_range.mpr (by omega), Nat.beq_eq.mpr ?_⟩
  exact Nat.mod_eq_zero_of_dvd (by rw [Nat.add_sub_of_le ha]; exact hdvd _ hl)

def window (R a w cap : ℕ) (primes : List ℕ) (n : ℕ) : Bool :=
  !(endpoints R a w n) || Nat.ble n (a * a) || Nat.ble (count R n w) cap ||
    primes.any (fun p => Nat.ble n p && Nat.blt p (n + a))

def checkAnchor (R a w cap : ℕ) (primes : List ℕ) (g : ℕ) : Bool :=
  Nat.ble g (a * a) || Nat.ble (count R (g - (w - 1)) (2 * w - 1)) cap ||
    (List.range w).all (fun i => window R a w cap primes (g - i))

theorem checkAnchor_sound (n k g R a w cap : ℕ) (primes : List ℕ)
    (ha : a ≤ k) (hw : k ≤ w) (hn : k ^ 2 < n)
    (hng : n ≤ g) (hgn : g < n + k)
    (hcomp : ∀ p ∈ primes, ∀ i < k, n + i ≠ p)
    (hdvd : ∀ i ∈ smoothIndices n k, n + i ∣ R)
    (ho : 0 ∈ smoothIndices n k) (hl : k-1 ∈ smoothIndices n k)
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
    simp only [window, endpoints_of n k R a w ha hw ho hl hdvd, Bool.not_true,
      Bool.false_or, Bool.or_eq_true, Nat.ble_eq] at ht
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
    (ho : 0 ∈ smoothIndices n k) (hl : k-1 ∈ smoothIndices n k)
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
    (by omega) (by omega) hcomp hall ho hl hpass

private theorem visit_cons (test : ℕ → Bool) (p e : ℕ) (rest : List (ℕ × ℕ)) (x : ℕ)
    (h : ∀ j < e, visit test rest (x * p ^ j) = true) :
    visit test ((p, e) :: rest) x = true :=
  List.all_eq_true.mpr (fun j hj => h j (List.mem_range.mp hj))
/-- Products that can occur in one part of the factorization. -/
private def products : List (ℕ × ℕ) → List ℕ
  | [] => [1]
  | (p,e) :: rest => (List.range e).flatMap fun j =>
      (products rest).map fun z => p^j * z

private theorem visit_of_products {t : ℕ → Bool} {ps : List (ℕ × ℕ)} {x : ℕ}
    (h : ∀ z ∈ products ps, t (x*z) = true) : visit t ps x = true := by
  induction ps generalizing x with
  | nil => simpa [visit, products] using h
  | cons pe ps ih =>
    obtain ⟨p,e⟩ := pe
    apply visit_cons
    intro j hj
    apply ih
    intro z hz
    rw [Nat.mul_assoc]
    apply h
    exact List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, List.mem_map.mpr ⟨z,hz,rfl⟩⟩

/- Write x for the part on primes ≤ 31. Each nonempty product z on the
nine larger primes has a marked factor p so z = c p. For the anchor
g = x c p the only possible nonzero distances divisible by p are p
itself. Thus x c - 1 or x c + 1 divides the smoothness modulus. Test this
once for the whole group with common c, and only in the surviving groups
check the individual anchors. The cover of all products is itself checked. -/
private def pairTest (R u : ℕ) : Bool :=
  Nat.beq (Nat.mod R (Nat.sub u 1)) 0 || Nat.beq (Nat.mod R (Nat.add u 1)) 0

private theorem pairTest_of_screen (R u p : ℕ) (h : screen R (u*p) p = true) :
    pairTest R u = true := by
  have hd : u*p % p = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_left _ _)
  have hb : Nat.beq (Nat.mod (u*p) p) 0 = true := Nat.beq_eq.mpr hd
  simp only [screen, hb, Bool.not_true, Bool.false_or, Bool.or_eq_true, Nat.beq_eq] at h
  simp only [pairTest, Bool.or_eq_true, Nat.beq_eq]
  rcases h with h|h
  · left
    apply Nat.mod_eq_zero_of_dvd
    apply dvd_trans _ (Nat.dvd_of_mod_eq_zero h)
    change u-1 ∣ u*p-p
    rw [show u*p-p = (u-1)*p by rw [Nat.sub_mul, one_mul]]
    exact dvd_mul_right _ _
  · right
    apply Nat.mod_eq_zero_of_dvd
    apply dvd_trans _ (Nat.dvd_of_mod_eq_zero h)
    change u+1 ∣ u*p+p
    rw [show u*p+p = (u+1)*p by rw [Nat.add_mul, one_mul]]
    exact dvd_mul_right _ _

private def batch (R : ℕ) (t : ℕ → Bool) (x : ℕ) (z : ℕ × List ℕ) : Bool :=
  let u := Nat.mul x z.1
  !(pairTest R u) || z.2.all (fun p => t (Nat.mul u p))

private def covers (xs : List (ℕ × List ℕ)) (z : ℕ) : Bool :=
  z == 1 || xs.any (fun v => v.2.any fun p => v.1 * p == z)

private def packed (R : ℕ) (t : ℕ → Bool) (xs : List (ℕ × List ℕ)) (x : ℕ) : Bool :=
  t x && xs.all (batch R t x)

private theorem packed_sound (R a w cap : ℕ) (primes sieves sieves4 : List ℕ)
    (xs : List (ℕ × List ℕ)) (top : List (ℕ × ℕ))
    (hs : xs.all (fun u => u.2.all (fun p => sieves.contains p)) = true)
    (hc : (products top).all (covers xs) = true)
    (small : List (ℕ × ℕ)) (x : ℕ)
    (h : visit (packed R (fastCheck R a w cap primes sieves sieves4) xs) small x = true) :
    visit (fastCheck R a w cap primes sieves sieves4) (small ++ top) x = true := by
  induction small generalizing x with
  | nil =>
    rw [visit, packed, Bool.and_eq_true] at h
    apply visit_of_products
    intro z hz
    have cov := List.all_eq_true.mp hc z hz
    simp only [covers, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at cov
    rcases cov with rfl | ⟨⟨c,ps⟩,hcs,p,hp,rfl⟩
    · simpa only [mul_one] using h.1
    have hmem := List.all_eq_true.mp (List.all_eq_true.mp hs _ hcs) p hp
    have hm : p ∈ sieves := by simpa using hmem
    have bk := List.all_eq_true.mp h.2 _ hcs
    change fastCheck R a w cap primes sieves sieves4 (x*(c*p)) = true
    rw [← Nat.mul_assoc]
    by_cases hyes : sieves.all (screen R (x*c*p)) = true
    · have hs1 := pairTest_of_screen R (x*c) p (List.all_eq_true.mp hyes _ hm)
      change (!pairTest R (x*c) || ps.all (fun q => fastCheck R a w cap primes sieves sieves4 (x*c*q))) = true at bk
      rw [hs1, Bool.not_true, Bool.false_or] at bk
      exact List.all_eq_true.mp bk _ hp
    · simp [fastCheck, hyes]
  | cons pe small ih =>
    obtain ⟨p,e⟩ := pe
    apply visit_cons
    intro j hj
    apply ih
    rw [visit] at h
    exact List.all_eq_true.mp h j (List.mem_range.mpr hj)


private def midParts : List (ℕ × ℕ) :=
  [(11,2),(13,2),(17,2),(19,2),(23,2),(29,2),(31,2)]
private def smallParts : List (ℕ × ℕ) := (2,7) :: (3,4) :: (5,3) :: (7,3) :: midParts
private def topParts : List (ℕ × ℕ) :=
  [(37,2),(41,2),(43,2),(47,2),(53,2),(59,2),(61,2),(67,2),(71,2)]
private def groups : List (ℕ × List ℕ) := [
  (1,[37, 41, 43, 47, 53, 59, 61, 67, 71]),
  (37,[41, 43, 47, 53, 59, 61, 67, 71]),
  (41,[43, 47, 53, 59, 61, 67, 71]),
  (1517,[43, 47, 53, 59, 61, 67, 71]),
  (2021,[37, 41, 53, 59, 61, 67, 71]),
  (3127,[37, 41, 43, 47, 61, 67, 71]),
  (4087,[37, 41, 43, 47, 53, 59, 71]),
  (43,[47, 53, 59, 61, 67, 71]),
  (65231,[47, 53, 59, 61, 67, 71]),
  (92167,[41, 43, 59, 61, 67, 71]),
  (113693,[37, 43, 53, 61, 67, 71]),
  (134461,[37, 41, 47, 61, 67, 71]),
  (123281,[37, 41, 53, 59, 67, 71]),
  (132553,[37, 43, 47, 59, 67, 71]),
  (133163,[41, 43, 47, 53, 67, 71]),
  (2627,[43, 47, 53, 59, 61, 67]),
  (2911,[43, 47, 53, 59, 61, 67]),
  (176009,[41, 43, 47, 53, 59, 61]),
  (47,[53, 59, 61, 67, 71]),
  (3065857,[53, 59, 61, 67, 71]),
  (2279,[37, 41, 61, 67, 71]),
  (2491,[37, 41, 61, 67, 71]),
  (2537,[37, 41, 61, 67, 71]),
  (2773,[37, 41, 61, 67, 71]),
  (4743659,[43, 47, 61, 67, 71]),
  (6319667,[37, 41, 61, 67, 71]),
  (5143703,[41, 47, 59, 67, 71]),
  (6229991,[37, 43, 59, 67, 71]),
  (6345037,[37, 47, 53, 67, 71]),
  (6258661,[41, 43, 53, 67, 71]),
  (118121,[47, 53, 59, 61, 71]),
  (6260413,[37, 47, 59, 61, 71]),
  (166897,[41, 43, 59, 61, 71]),
  (6175189,[41, 43, 59, 61, 71]),
  (6289223,[41, 47, 53, 61, 71]),
  (7617431,[37, 43, 53, 61, 71]),
  (6199979,[43, 47, 53, 59, 71]),
  (8259827,[37, 41, 53, 59, 71]),
  (241133,[41, 43, 47, 53, 71]),
  (12780049,[37, 41, 43, 47, 71]),
  (136817,[37, 43, 53, 61, 67]),
  (161809,[37, 41, 47, 61, 67]),
  (171749,[37, 43, 53, 61, 67]),
  (196883,[37, 43, 53, 61, 67]),
  (53,[59, 61, 67, 71]),
  (162490421,[59, 61, 67, 71]),
  (2257,[43, 47, 53, 59]),
  (2501,[43, 47, 53, 59]),
  (234766369,[47, 53, 67, 71]),
  (331709033,[41, 43, 67, 71]),
  (2479,[43, 47, 53, 59]),
  (2747,[43, 47, 53, 59]),
  (101639,[47, 53, 59, 61]),
  (106597,[47, 53, 59, 61]),
  (281844947,[43, 53, 61, 71]),
  (333328819,[41, 47, 61, 71]),
  (305613599,[41, 53, 59, 71]),
  (328598887,[43, 47, 59, 71]),
  (4631401,[53, 59, 61, 67]),
  (5062229,[53, 59, 61, 67]),
  (5309167,[53, 59, 61, 67]),
  (5883131,[53, 59, 61, 67]),
  (313240853,[41, 53, 61, 67]),
  (8214629,[43, 47, 61, 67]),
  (9102697,[43, 47, 61, 67]),
  (336799789,[43, 47, 61, 67]),
  (4331,[43, 47, 53, 59]),
  (160247,[41, 43, 47, 53]),
  (308795969,[43, 53, 59, 67]),
  (9870349,[41, 47, 59, 67]),
  (365202913,[41, 47, 59, 67]),
  (12009863,[41, 43, 53, 67]),
  (4757,[43, 47, 53, 59]),
  (310303867,[47, 53, 59, 61]),
  (11849687,[41, 43, 59, 61]),
  (438438419,[41, 43, 59, 61]),
  (12068509,[41, 47, 53, 61]),
  (290177,[41, 43, 47, 53]),
  (10736549,[43, 47, 53, 59]),
  (11897257,[43, 47, 53, 59]),
  (633456391,[41, 43, 47, 53]),
  (59,[61, 67, 71]),
  (115699,[41, 67, 71]),
  (259106347,[61, 67, 71]),
  (9586934839,[61, 67, 71]),
  (338652907,[53, 59, 71]),
  (12530157559,[53, 59, 71]),
  (523982009,[43, 47, 71]),
  (19387334333,[43, 47, 71]),
  (25828479029,[37, 41, 71]),
  (180127,[37, 61, 67]),
  (404684309,[47, 59, 67]),
  (14973319433,[47, 59, 67]),
  (492404383,[43, 53, 67]),
  (18218962171,[43, 53, 67]),
  (485837167,[43, 59, 61]),
  (17975975179,[43, 59, 61]),
  (494808869,[47, 53, 61]),
  (18307928153,[47, 53, 61]),
  (74777,[59, 71]),
  (61,[67, 71]),
  (107543,[59, 71]),
  (106079,[41, 67]),
  (119621,[43, 67]),
  (151951,[59, 71]),
  (385499687,[67, 71]),
  (584803025179,[67, 71]),
  (135407,[59, 71]),
  (145591,[59, 71]),
  (5708471,[61, 67]),
  (6354713,[61, 67]),
  (222017,[61, 67]),
  (16601765209,[61, 67]),
  (18396550637,[61, 67]),
  (509536541,[59, 61]),
  (772966932697,[59, 61]),
  (21698565529,[53, 59]),
  (24044356397,[53, 59]),
  (736179049,[47, 53]),
  (1116783617333,[47, 53]),
  (33573188723,[43, 47]),
  (37202722639,[43, 47]),
  (1577939869981,[41, 43]),
  (82861,[53]),
  (80401,[71]),
  (102601,[67]),
  (117547,[67]),
  (139019,[67]),
  (5622187,[71]),
  (5726009,[71]),
  (67,[71]),
  (5649641,[71]),
  (6874267,[71]),
  (600662303,[71]),
  (1058967640189,[71]),
  (39181802686993,[71])]

private def highPrimes : List ℕ :=
  [5237, 5261, 5273, 5297, 5381, 5387, 5399, 5407, 5419, 5431, 5441, 5471, 5623, 5737, 5779, 5783, 5821, 5827, 5839, 6029, 6037, 6043, 6607, 6833, 6863, 7393, 7499, 8963]
private def highSieves : List ℕ := [71, 67, 61, 59, 53, 47, 43, 41, 37]
private def highSieves4 : List ℕ := [31,29,23,19]
private def highModulus : ℕ := 18088972843650163804417305418832592406886127121794747107667396994586318541079844707516058067154590876560738561745747162974324146476716551577014145789828627833058596779852409231916766458801531071824113529641401809541175163194650834651375549324097807602692597282598774062698438140774279565933717567016051047299622859330778554585482118548527055843499396779502443319588110027542165470857208929886200788664294809333750261480611750355408029945658584943011458320804062566909896720965740559411753371261713407942453658528386482643902935913292584267179696650149072732160000000000000000000000000000000000000000000
private def highTest : ℕ → Bool :=
  fastCheck highModulus 72 73 20 highPrimes highSieves highSieves4
private def combined : ℕ → Bool := packed highModulus highTest groups

private theorem highLCM (k : ℕ) (ha : 72 ≤ k) (hw : k ≤ 73) :
    intervalLCM k ∣ 5624043567677125526551547131200 := by
  interval_cases k <;> decide +kernel
private theorem highCap (k : ℕ) (ha : 72 ≤ k) (hw : k ≤ 73) :
    20 ≤ (smallPrimes k).card := by
  interval_cases k <;> decide +kernel
private theorem highPrimePowers (k : ℕ) (ha : 72 ≤ k) (hw : k ≤ 73) :
    ∀ p ∈ smallPrimes k, p ^ Nat.log p (5624043567677125526551547131200 + 73) ∣ highModulus := by
  interval_cases k <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem largeChecked (h : visit combined smallParts 1 = true) :
    visit highTest (smallParts ++ topParts) 1 = true :=
  packed_sound _ _ _ _ _ _ _ groups _ (by decide +kernel) (by decide +kernel) _ _ h


set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem highChecked : visit combined smallParts 1 = true := by
  unfold smallParts
  apply visit_cons
  intro j hj
  apply visit_cons
  intro k hk
  apply visit_cons
  intro r hr
  apply visit_cons
  intro s hs
  interval_cases j <;> interval_cases k <;> interval_cases r <;> interval_cases s <;>
    decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem highBound (n k : ℕ) (hn : k ^ 2 < n) (ha : 72 ≤ k) (hw : k ≤ 73)
    (hcomp : ∀ p ∈ highPrimes, ∀ i < k, n + i ≠ p)
    (ho : 0 ∈ smoothIndices n k) (hl : k-1 ∈ smoothIndices n k)
    (hanchor : HasAnchor n k) : (smoothIndices n k).card ≤ (smallPrimes k).card := by
  apply le_trans _ (highCap k ha hw)
  exact finite_case n k 5624043567677125526551547131200 72 73 20 highModulus (smallParts ++ topParts)
    highPrimes highSieves highSieves4 ha hw hn (highLCM k ha hw)
    (by decide +kernel) (by decide +kernel) (highPrimePowers k ha hw) hcomp
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (largeChecked highChecked) ho hl hanchor

set_option maxHeartbeats 1000000 in
private theorem primeWitnesses : ∀ p ∈ highPrimes, p.Prime := by
  intro p hp
  simp only [highPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

end Grimm72

open Grimm72 in
theorem OMA.solution : OMA.R_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1.H1 := by
  intro n k S A hc hn _ ha hw hanchor ho hl hcard
  have hle := highBound n k hn ha hw (by
    intro p hp i hi he
    apply (hc i hi).2
    rw [he]
    exact primeWitnesses p hp) ho hl hanchor
  change S.card ≤ A.card at hle
  omega
