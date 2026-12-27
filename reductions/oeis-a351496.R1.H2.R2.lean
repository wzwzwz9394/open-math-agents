import OMAReductions.R_oeis_a351496_R1

-- Reduction oeis-a351496.R1.H2.R2 of step oeis-a351496.R1.H2
-- Credit: @bjquinn
-- Uses: @perturbedmuffin (R1 and R1.H1), @vavo (#330641, desk #2961038
-- and #2961272), @PianothShaveck (parent desk #3199839).
-- Source: Scott R. Shannon, OEIS A351496.

/-!
A sufficient growth test for the two-number process.

Write s < u for the two largest values, and x for the next move above s.
A jump past 2 B u forces *every* prime p ≤ B into s. If p misses both
entries, grow an active divisor of u by powers of p to cross u. If p
divides only u, multiply p by a Bertrand prime above u. Both give earlier
live moves. If s itself was a maximum, the path therefore supplies a
maximum containing all those primes and a later one avoiding all of them.

H1 separates finite continuation from the new growth question H2, which
quantifies only over finite paths starting at (1,2). The trace theorem
justifies the compression, including moves that replace only the runner-up.
The growth condition is sufficient. No necessity or numerical evidence for
unboundedness is assumed in the proof.
-/

namespace OMA.R_oeis_a351496_R1_H2_R2
open OMA.S_oeis_a351496 Finset
open OMA.R_oeis_a351496_R1 (terms_length terms_getD_eq_a terms_extendable)

/-- A finite prefix satisfying the local rules can be continued if its top
has a prime absent from its runner-up. No minimality assumption. -/
def H1 : Prop :=
  ∀ (f : ℕ → ℕ) (k : ℕ), 2 ≤ k →
    (∀ i, 1 ≤ i → i ≤ k → 0 < f i) →
    (∀ i j, 1 ≤ i → i ≤ k → 1 ≤ j → j ≤ k → f i = f j → i = j) →
    (∀ i, 2 < i → i ≤ k →
      1 < Nat.gcd (f i) (largest f i) ∧ Nat.gcd (f i) (second f i) = 1) →
    (∃ p : ℕ, p.Prime ∧ p ∣ largest f (k+1) ∧ ¬ p ∣ second f (k+1)) →
    ∃ g, Valid g ∧ ∀ i, 1 ≤ i → i ≤ k → g i = f i

/-- Unbounded multiplicative jumps in the arithmetic pair process at
states where the lower entry is a previous maximum. A witness for any
given bound is finite. The process has neither a used set nor a list
of small insertions. -/
def H2 : Prop :=
  ∀ B : ℕ, ∃ (L : ℕ) (s u x : ℕ → ℕ), s 0 = 1 ∧ u 0 = 2 ∧
    (∀ i ≤ L,
      let legal := fun y : ℕ => s i < y ∧ y ≠ u i ∧
        1 < Nat.gcd y (u i) ∧ Nat.gcd y (s i) = 1 ∧
        ∃ p : ℕ, p.Prime ∧ p ∣ max (u i) y ∧ ¬ p ∣ min (u i) y
      legal (x i) ∧ (∀ y, legal y → x i ≤ y) ∧
      s (i+1) = min (u i) (x i) ∧ u (i+1) = max (u i) (x i)) ∧
    (∃ j ≤ L, u j = s L) ∧ 2 * B * u L < x L

-- From greedy through splice, reused from @vavo, oeis-a351496.R1.H2.R1.
theorem greedy {n m : ℕ} (hn : 1 ≤ n) (h : Extendable (terms (n-1) ++ [m])) : a n ≤ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [a, terms, Nat.succ_sub_one, List.getD_append_right _ _ _ _ (by rw [terms_length])]
  simp only [terms_length, Nat.sub_self, List.getD_cons_zero]
  exact Nat.sInf_le h

/-- An increasing witness starting at one, adapted from the consecutive-prime
construction in oeis-a351496.R1.H1 by @perturbedmuffin. -/
theorem starts : Extendable [1] := by
  let p := Nat.nth Nat.Prime
  have hp : ∀ i, (p i).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime
  have hs : StrictMono p := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hc : ∀ i j, i ≠ j → Nat.Coprime (p i) (p j) :=
    fun i j h => (Nat.coprime_primes (hp i) (hp j)).mpr (fun e => h (hs.injective e))
  let f := fun n : ℕ => if n ≤ 1 then n else p n * p (n+1)
  have mono : StrictMono f := by
    intro i j hij
    dsimp [f]
    split_ifs with h k
    · exact hij
    · exact lt_of_le_of_lt h (lt_of_lt_of_le (hp j).one_lt
        (Nat.le_mul_of_pos_right _ (hp (j+1)).pos))
    · omega
    · exact Nat.mul_lt_mul'' (hs hij) (hs (by omega))
  refine ⟨f, ⟨fun i hi => mono (by omega : 0 < i), mono.injective.injOn, ?_⟩, ?_⟩
  · intro n hn
    have hl : largest f n = f (n-1) := by
      apply le_antisymm
      · apply Finset.sup_le
        intro t ht
        obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
        exact mono.monotone (mem_Icc.mp hi).2
      · exact le_sup (f := id) (mem_image_of_mem f (mem_Icc.mpr ⟨by omega, le_rfl⟩))
    have hr : second f n = f (n-2) := by
      unfold second
      rw [hl]
      apply le_antisymm
      · apply Finset.sup_le
        intro t ht
        obtain ⟨hne, ht⟩ := mem_erase.mp ht
        obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
        have := (mem_Icc.mp hi).2
        have : i ≠ n-1 := fun e => hne (congrArg f e)
        exact mono.monotone (by omega)
      · apply le_sup (f := id)
        exact mem_erase.mpr ⟨(mono (by omega : n-2 < n-1)).ne,
          mem_image_of_mem f (mem_Icc.mpr ⟨by omega, by omega⟩)⟩
    rw [hl, hr]
    change 1 < _ ∧ Nat.Coprime _ _
    simp only [f, if_neg (by omega : ¬n ≤ 1), if_neg (by omega : ¬n-1 ≤ 1),
      Nat.sub_add_cancel (by omega : 1 ≤ n)]
    constructor
    · exact lt_of_lt_of_le (hp n).one_lt (Nat.le_of_dvd
        (Nat.gcd_pos_of_pos_left _ (Nat.mul_pos (hp n).pos (hp (n+1)).pos))
        (Nat.dvd_gcd (dvd_mul_right _ _) (dvd_mul_left _ _)))
    · split
      · rw [show n-2 = 1 by omega]
        exact Nat.coprime_one_right _
      · apply Nat.Coprime.mul_left <;> apply Nat.Coprime.mul_right <;> apply hc <;> omega
  · intro i hi
    simp at hi
    subst i
    rfl

theorem agree (n : ℕ) : ∃ f, Valid f ∧ ∀ i, 1 ≤ i → i ≤ n → f i = a i := by
  obtain ⟨g,hg,_⟩ := starts
  obtain ⟨f,hf,he⟩ := terms_extendable ⟨g,hg⟩ n
  refine ⟨f,hf,fun i hi hit => ?_⟩
  have e := he (i-1) (by rw [terms_length]; omega)
  rwa [Nat.sub_add_cancel hi, terms_getD_eq_a hi hit] at e

theorem valid_a : Valid a := by
  refine ⟨?_,?_,?_⟩
  · intro n hn
    obtain ⟨f,hf,e⟩ := agree n
    rw [← e n hn le_rfl]
    exact hf.1 n hn
  · intro i hi j hj eq
    change 1 ≤ i at hi
    change 1 ≤ j at hj
    obtain ⟨f,hf,e⟩ := agree (i+j)
    exact hf.2.1 hi hj (by rw [e i hi (by omega), e j hj (by omega), eq])
  · intro n hn
    obtain ⟨f,hf,e⟩ := agree n
    have him : (Icc 1 (n-1)).image f = (Icc 1 (n-1)).image a := by
      apply image_congr
      intro i hi
      obtain ⟨hl,hu⟩ := mem_Icc.mp hi
      exact e i hl (by omega)
    have h := hf.2.2 n hn
    unfold second largest at *
    rwa [him, e n (by omega) le_rfl] at h

theorem eventually_large (m : ℕ) : ∃ N ≥ 3, ∀ n ≥ N, m < a n := by
  induction m with
  | zero => exact ⟨3,le_rfl,fun n hn => valid_a.1 n (by omega)⟩
  | succ m ih =>
    obtain ⟨N,hN,h⟩ := ih
    by_cases t : ∃ i ≥ N, a i = m + 1
    · obtain ⟨i,hi,e⟩ := t
      refine ⟨i+1,by omega,fun n hn => ?_⟩
      have ne : a n ≠ a i := fun eq => (by omega : n ≠ i)
        (valid_a.2.1 (show 1 ≤ n by omega) (show 1 ≤ i by omega) eq)
      have := h n (by omega)
      omega
    · refine ⟨N,hN,fun n hn => ?_⟩
      have ne : a n ≠ m+1 := fun e => t ⟨n,hn,e⟩
      have := h n hn
      omega

theorem second_le (n : ℕ) : second a n ≤ largest a n :=
  Finset.sup_le fun _ hx => le_sup (f := id) (mem_erase.mp hx).2

theorem update {n : ℕ} (hn : 1 ≤ n) :
    second a n ≤ second a (n+1) ∧
    (largest a (n+1) = largest a n ∨ second a (n+1) = largest a n) := by
  have he : (Icc 1 (n+1-1)).image a = insert (a n) ((Icc 1 (n-1)).image a) := by
    rw [Nat.add_sub_cancel]
    have eq : Icc 1 n = insert n (Icc 1 (n-1)) := by
      ext t
      simp only [mem_insert, mem_Icc]
      omega
    rw [eq, image_insert]
  have hl : largest a (n+1) = max (a n) (largest a n) := by
    unfold largest
    rw [he, sup_insert]
    rfl
  rcases le_or_gt (a n) (largest a n) with h|h
  · rw [max_eq_right h] at hl
    refine ⟨?_, Or.inl hl⟩
    unfold second
    rw [hl,he]
    apply Finset.sup_le
    intro x hx
    obtain ⟨hne, hx⟩ := mem_erase.mp hx
    exact le_sup (f := id) (mem_erase.mpr ⟨hne,mem_insert_of_mem hx⟩)
  · rw [max_eq_left h.le] at hl
    have ne : a n ∉ (Icc 1 (n-1)).image a :=
      fun ha => (not_le_of_gt h) (le_sup (f := id) ha)
    have e : second a (n+1) = largest a n := by
      unfold second
      rw [he,hl,erase_insert ne]
      rfl
    exact ⟨e.symm ▸ second_le n, Or.inr e⟩

theorem monotone_second : Monotone (second a) := by
  apply monotone_nat_of_le_succ
  intro i
  by_cases h : i = 0
  · subst i
    exact le_rfl
  · exact (update (by omega : 1 ≤ i)).1

theorem insert_small {f : ℕ → ℕ} {i j m : ℕ}
    (hi : (Icc 1 (i-1)).image f = insert m ((Icc 1 (j-1)).image a))
    (hm : m < second a j) : largest f i = largest a j ∧ second f i = second a j := by
  have h := hm.trans_le (second_le j)
  have he : largest f i = largest a j := by
    unfold largest
    rw [hi, sup_insert]
    exact max_eq_right h.le
  refine ⟨he,?_⟩
  unfold second
  rw [hi, he, erase_insert_of_ne h.ne, sup_insert]
  exact max_eq_right hm.le

/-- Insert a missing admissible value below the runner-up. The remainder of
the infinite sequence still works since every later top pair is unchanged. -/
theorem splice {n m : ℕ} (hn : 3 ≤ n) (hm : 1 < m)
    (miss : ∀ i ≥ 1, a i ≠ m) (small : m < second a n)
    (hc : Nat.Coprime m (second a n)) (hg : 1 < Nat.gcd m (largest a n)) :
    a n ≤ m := by
  let f := fun i : ℕ => if i < n then a i else if i = n then m else a (i-1)
  have before (i : ℕ) (hi : i < n) : f i = a i := if_pos hi
  have here : f n = m := by simp [f]
  have after (i : ℕ) (hi : n < i) : f i = a (i-1) := by
    dsimp [f]
    rw [if_neg (by omega : ¬ i < n), if_neg hi.ne.symm]
  have keep (i : ℕ) (hi : i ≤ n) : largest f i = largest a i ∧ second f i = second a i := by
    have e : (Icc 1 (i-1)).image f = (Icc 1 (i-1)).image a := by
      apply image_congr
      intro t ht
      have := mem_Icc.mp ht
      exact before t (by omega)
    unfold second largest
    rw [e]
    exact ⟨rfl,rfl⟩
  have shift (i : ℕ) (hi : n < i) :
      largest f i = largest a (i-1) ∧ second f i = second a (i-1) := by
    apply insert_small (m := m) _ (small.trans_le (monotone_second (by omega)))
    ext x
    simp only [mem_image,mem_Icc,mem_insert]
    constructor
    · rintro ⟨t,⟨ht,htu⟩,rfl⟩
      rcases lt_trichotomy t n with h|rfl|h
      · exact Or.inr ⟨t, ⟨ht,by omega⟩, (before t h).symm⟩
      · exact Or.inl here
      · exact Or.inr ⟨t-1,⟨by omega,by omega⟩,(after t h).symm⟩
    · rintro (rfl|⟨t,⟨ht,htu⟩,rfl⟩)
      · exact ⟨n,⟨by omega,by omega⟩,here⟩
      · by_cases h : t < n
        · exact ⟨t,⟨ht,by omega⟩,before t h⟩
        · exact ⟨t+1,⟨by omega,by omega⟩,after (t+1) (by omega)⟩
  apply greedy (by omega)
  refine ⟨f,⟨?_,?_,?_⟩,?_⟩
  · intro i hi
    dsimp [f]
    split_ifs <;> first | omega | exact valid_a.1 _ (by omega)
  · intro i hi j hj eq
    change 1 ≤ i at hi
    change 1 ≤ j at hj
    have inj {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (e : a x = a y) : x = y :=
      valid_a.2.1 hx hy e
    dsimp [f] at eq
    split_ifs at eq <;> first
      | omega
      | exact (miss _ (by omega) eq).elim
      | exact (miss _ (by omega) eq.symm).elim
      | have := inj (by omega) (by omega) eq; omega
  · intro i hi
    rcases lt_trichotomy i n with h|rfl|h
    · rw [before i h, (keep i h.le).1, (keep i h.le).2]
      exact valid_a.2.2 i hi
    · rw [here, (keep i le_rfl).1, (keep i le_rfl).2]
      exact ⟨hg,hc⟩
    · rw [after i h, (shift i h).1, (shift i h).2]
      exact valid_a.2.2 _ (by omega)
  · intro i hi
    simp only [List.length_append, List.length_singleton, terms_length] at hi
    by_cases h : i < n-1
    · rw [before (i+1) (by omega), List.getD_append _ _ _ _ (by rwa [terms_length])]
      exact (terms_getD_eq_a (n := i+1) (by omega) (by omega)).symm
    · rw [List.getD_append_right _ _ _ _ (by rw [terms_length]; omega)]
      rw [show i+1 = n by omega, here, terms_length, show i - (n-1) = 0 by omega]
      rfl

/-- A shared prime outside the runner-up comes from the gcd rule. -/
theorem active {x u s : ℕ} (h : 1 < Nat.gcd x u) (c : Nat.gcd x s = 1) :
    ∃ q : ℕ, q.Prime ∧ q ∣ u ∧ ¬ q ∣ s := by
  obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd (by omega : Nat.gcd x u ≠ 1)
  refine ⟨q,hq,hd.trans (Nat.gcd_dvd_right _ _),fun hqs => hq.not_dvd_one ?_⟩
  rw [← c]
  exact Nat.dvd_gcd (hd.trans (Nat.gcd_dvd_left _ _)) hqs

/-- Start with q and multiply repeatedly by p, stopping just above u. -/
theorem power_cross {q p u : ℕ} (hq : 0 < q) (hqu : q ≤ u) (hp : 1 < p) :
    ∃ k : ℕ, u < q * p^(k+1) ∧ q * p^(k+1) ≤ p * u := by
  have ex : ∃ i : ℕ, u < q * p^i := by
    refine ⟨u,Nat.lt_two_pow_self.trans_le ?_⟩
    exact (Nat.pow_le_pow_left hp u).trans (Nat.le_mul_of_pos_left _ hq)
  have hi := Nat.find_spec ex
  cases he : Nat.find ex with
  | zero => simp [he] at hi; omega
  | succ k =>
    rw [he] at hi
    refine ⟨k,hi,?_⟩
    have lo : q * p^k ≤ u := le_of_not_gt (Nat.find_min ex (show k < Nat.find ex by omega))
    rw [pow_succ, ← mul_assoc, mul_comm _ p]
    exact Nat.mul_le_mul_left p lo

/-- At a jump by a factor exceeding 2B every prime through B divides s.
The two possible witnesses against minimality use different primes. -/
theorem jump_forces {s u x B : ℕ} (hs : 0 < s) (hsu : s < u)
    (hg : 1 < Nat.gcd x u) (hc : Nat.gcd x s = 1)
    (least : ∀ y : ℕ, u < y → 1 < Nat.gcd y u → Nat.gcd y s = 1 →
      (∃ r : ℕ, r.Prime ∧ r ∣ y ∧ ¬ r ∣ u) → x ≤ y)
    (big : 2 * B * u < x) {p : ℕ} (hp : p.Prime) (hb : p ≤ B) : p ∣ s := by
  have hu := hs.trans hsu
  have share (r y : ℕ) (hr : r.Prime) (hr1 : r ∣ y) (hr2 : r ∣ u) :
      1 < Nat.gcd y u :=
    hr.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right y hu)
      (Nat.dvd_gcd hr1 hr2))
  by_contra hn
  have cp := hp.coprime_iff_not_dvd.mpr hn
  by_cases hd : p ∣ u
  · obtain ⟨r,hr,hur,hrb⟩ := Nat.exists_prime_lt_and_le_two_mul u hu.ne'
    have nr : ¬ r ∣ u := fun h => hur.not_ge (Nat.le_of_dvd hu h)
    have cr := hr.coprime_iff_not_dvd.mpr (show ¬ r ∣ s from
      fun h => (hsu.trans hur).not_ge (Nat.le_of_dvd hs h))
    have hle := least (p*r) (hur.trans_le (Nat.le_mul_of_pos_left _ hp.pos))
      (share p _ hp (dvd_mul_right _ _) hd) (cp.mul_left cr)
      ⟨r,hr,dvd_mul_left _ _,nr⟩
    have eq : B * (2*u) = 2 * B * u := by rw [← mul_assoc, mul_comm B]
    exact big.not_ge (hle.trans ((Nat.mul_le_mul hb hrb).trans_eq eq))
  · obtain ⟨q,hq,hqu,hqs⟩ := active hg hc
    obtain ⟨k,hk,hkp⟩ := power_cross hq.pos (Nat.le_of_dvd hu hqu) hp.one_lt
    have cq := hq.coprime_iff_not_dvd.mpr hqs
    have hle := least _ hk (share q _ hq (dvd_mul_right _ _) hqu)
      (cq.mul_left (cp.pow_left _))
      ⟨p,hp,dvd_mul_of_dvd_right (dvd_pow_self _ (Nat.succ_ne_zero k)) _,hd⟩
    exact big.not_ge (hle.trans (hkp.trans (Nat.mul_le_mul_right u (by omega))))

theorem im_step (f : ℕ → ℕ) {i : ℕ} (hi : 1 ≤ i) :
    (Icc 1 (i+1-1)).image f = insert (f i) ((Icc 1 (i-1)).image f) := by
  rw [Nat.add_sub_cancel]
  have h : Icc 1 i = insert i (Icc 1 (i-1)) := by
    ext t
    simp only [mem_insert, mem_Icc]
    omega
  rw [h,image_insert]

theorem small_step {f : ℕ → ℕ} {i : ℕ} (hi : 1 ≤ i) (h : f i < second f i)
    (hs : second f i ≤ largest f i) :
    second f (i+1) = second f i ∧ largest f (i+1) = largest f i := by
  have e : largest f (i+1) = largest f i := by
    unfold largest
    rw [im_step _ hi, sup_insert]
    exact max_eq_right (h.le.trans hs)
  refine ⟨?_,e⟩
  unfold second
  rw [im_step _ hi, e,erase_insert_of_ne (h.trans_le hs).ne,sup_insert]
  exact max_eq_right h.le

theorem move_step {f : ℕ → ℕ} {i : ℕ} (hi : 1 ≤ i)
    (hs : second f i < f i) (hne : f i ≠ largest f i) :
    second f (i+1) = min (largest f i) (f i) ∧
    largest f (i+1) = max (largest f i) (f i) := by
  have e : largest f (i+1) = max (largest f i) (f i) := by
    unfold largest
    rw [im_step _ hi, sup_insert]
    exact max_comm _ _
  refine ⟨?_,e⟩
  rcases lt_or_gt_of_ne hne with h|h
  · unfold second
    rw [im_step _ hi, e, max_eq_left h.le, min_eq_right h.le,
      erase_insert_of_ne hne, sup_insert]
    exact max_eq_left hs.le
  · have fresh : f i ∉ (Icc 1 (i-1)).image f :=
      fun hm => h.not_ge (le_sup (f := id) hm)
    unfold second
    rw [im_step _ hi,e,max_eq_right h.le,min_eq_left h.le,erase_insert fresh]
    rfl

theorem distinct_top {i : ℕ} (hi : 3 ≤ i) :
    a i ≠ largest a i ∧ a i ≠ second a i := by
  have out : a i ∉ (Icc 1 (i-1)).image a := by
    intro h
    obtain ⟨k,hk,hka⟩ := mem_image.mp h
    obtain ⟨hl,hu⟩ := mem_Icc.mp hk
    have := valid_a.2.1 hl (show 1 ≤ i by omega) hka
    omega
  have avoid (t : Finset ℕ) (ht : t ⊆ (Icc 1 (i-1)).image a) :
      a i ≠ t.sup id := by
    intro h
    have hpos := valid_a.1 i (by omega)
    by_cases ne : t.Nonempty
    · obtain ⟨y,hy,he⟩ := Finset.exists_mem_eq_sup t ne id
      apply out
      rw [h,he]
      exact ht hy
    · rw [Finset.not_nonempty_iff_eq_empty.mp ne, sup_empty] at h
      exact hpos.ne' h
  exact ⟨avoid _ (by exact fun _ h => h), avoid _ (erase_subset _ _)⟩

theorem same_pair {i : ℕ} {f : ℕ → ℕ}
    (he : ∀ j, 1 ≤ j → j < i → f j = a j) (hi : 1 ≤ i) :
    largest f i = largest a i ∧ second f i = second a i := by
  have e : (Icc 1 (i-1)).image f = (Icc 1 (i-1)).image a := by
    apply image_congr
    intro j hj
    obtain ⟨hl,hu⟩ := mem_Icc.mp hj
    exact he j hl (by omega)
  unfold second largest
  rw [e]
  exact ⟨rfl,rfl⟩

theorem greedy_from_prefix {i y : ℕ} (hi : 1 ≤ i) {g : ℕ → ℕ}
    (hg : Valid g) (he : ∀ j, 1 ≤ j → j < i → g j = a j)
    (hy : g i = y) : a i ≤ y := by
  apply greedy hi
  refine ⟨g,hg,fun j hj => ?_⟩
  simp only [List.length_append, List.length_singleton,terms_length] at hj
  by_cases h : j < i-1
  · rw [List.getD_append _ _ _ _ (by rw [terms_length]; omega),he _ (by omega) (by omega)]
    exact (terms_getD_eq_a (n := j+1) (by omega) (by omega)).symm
  · rw [show j = i-1 by omega, Nat.sub_add_cancel hi,hy,
      List.getD_append_right _ _ _ _ (by rw [terms_length])]
    simp [terms_length]

theorem initial (extend : H1) : second a 3 = 1 ∧ largest a 3 = 2 := by
  have a1 : a 1 = 1 := le_antisymm (greedy (by decide : 1 ≤ 1) starts) (valid_a.1 1 le_rfl)
  have pair (f : ℕ → ℕ) (h1 : f 1 = 1) (h2 : f 2 = 2) :
      second f 3 = 1 ∧ largest f 3 = 2 := by
    have h : Icc 1 (3-1) = ({1,2} : Finset ℕ) := by decide
    unfold second largest
    simp [h,h1,h2, sup_insert]
    decide
  have hi := pair id rfl rfl
  obtain ⟨g,hg,he⟩ := extend id 2 le_rfl (fun _ h _ => h) (fun _ _ _ _ _ _ h => h)
    (fun _ h k => (h.not_ge k).elim)
    ⟨2,Nat.prime_two,by rw [hi.2], by rw [hi.1]; decide⟩
  have h := greedy_from_prefix (by decide : 1 ≤ 2) hg
    (fun j hj hk => by rw [show j = 1 by omega,he 1 le_rfl (by decide),a1];rfl)
    (show g 2 = 2 from he 2 (by decide) le_rfl)
  have hne : a 2 ≠ a 1 := fun e => (by decide : (2:ℕ) ≠ 1)
    (valid_a.2.1 (by decide : 1 ≤ 2) (show 1 ≤ 1 from le_rfl) e)
  have := valid_a.1 2 (by decide)
  exact pair a a1 (by omega)

/-- The whole interval strictly above the runner-up except for the maximum
is unused. Applying H1 to the enlarged prefix makes each live move a
competitor for the actual greedy choice. -/
theorem step_le (extend : H1) {i y : ℕ} (hi : 3 ≤ i)
    (hy : second a i < y) (ne : y ≠ largest a i)
    (hg : 1 < Nat.gcd y (largest a i)) (hc : Nat.gcd y (second a i) = 1)
    (live : ∃ p : ℕ, p.Prime ∧ p ∣ max (largest a i) y ∧ ¬ p ∣ min (largest a i) y) :
    a i ≤ y := by
  let f := fun k => if k = i then y else a k
  have here : f i = y := if_pos rfl
  have before (j : ℕ) (hj : j < i) : f j = a j := if_neg hj.ne
  have pair (j : ℕ) (hj : 1 ≤ j) (hji : j ≤ i) :
      largest f j = largest a j ∧ second f j = second a j :=
    same_pair (fun k _ hk => before k (hk.trans_le hji)) hj
  have diff (j : ℕ) (hj : 1 ≤ j) (hji : j < i) : a j ≠ y := by
    intro e
    have mem : y ∈ (Icc 1 (i-1)).image a := mem_image.mpr ⟨j,mem_Icc.mpr ⟨hj,by omega⟩,e⟩
    exact hy.not_ge (le_sup (f := id) (mem_erase.mpr ⟨ne,mem⟩))
  have hu := pair i (by omega) le_rfl
  have moved := move_step (f := f) (i := i) (by omega)
    (by rw [here,hu.2]; exact hy) (by rw [here,hu.1]; exact ne)
  obtain ⟨g,gv,ge⟩ := extend f i (by omega) (by
    intro j hj hji
    rcases hji.eq_or_lt with rfl|hlt
    · rw [here]; omega
    · rw [before _ hlt]; exact valid_a.1 _ hj)
    (by
      intro j k hj hji hk hki e
      rcases hji.eq_or_lt with rfl|hj'
      · rcases hki.eq_or_lt with rfl|hk'
        · rfl
        · rw [here,before _ hk'] at e
          exact (diff _ hk hk' e.symm).elim
      · rw [before _ hj'] at e
        rcases hki.eq_or_lt with rfl|hk'
        · rw [here] at e
          exact (diff _ hj hj' e).elim
        · rw [before _ hk'] at e
          exact valid_a.2.1 hj hk e)
    (by
      intro j hj hji
      rw [(pair j (by omega) hji).1, (pair j (by omega) hji).2]
      rcases hji.eq_or_lt with rfl|hj'
      · rw [here]; exact ⟨hg,hc⟩
      · rw [before _ hj']; exact valid_a.2.2 _ hj)
    (by rw [moved.1,moved.2,hu.1,here]; exact live)
  exact greedy_from_prefix (by omega) gv
    (fun j hj hji => (ge j hj hji.le).trans (before j hji))
    ((ge i (by omega) le_rfl).trans here)

/-- Wait for the first value above the current runner-up. Existence
uses injectivity, independently of any growth conjecture. -/
theorem wait_move {i : ℕ} (hi : 3 ≤ i) :
    ∃ j ≥ i, second a j = second a i ∧ largest a j = largest a i ∧ second a i < a j := by
  classical
  obtain ⟨N,hN,hbig⟩ := eventually_large (second a i)
  have ex : ∃ j, i ≤ j ∧ second a i < a j :=
    ⟨max i N,le_max_left _ _,hbig _ (le_max_right _ _)⟩
  obtain ⟨hle,hgt⟩ := Nat.find_spec ex
  have keep (j : ℕ) (hj : i ≤ j) (hj' : j ≤ Nat.find ex) :
      second a j = second a i ∧ largest a j = largest a i := by
    induction j, hj using Nat.le_induction with
    | base => exact ⟨rfl,rfl⟩
    | succ j hj ih =>
      have pair := ih (by omega)
      have no := Nat.find_min ex (show j < Nat.find ex by omega)
      have ne := (distinct_top (show 3 ≤ j by omega)).2
      have h : a j < second a j := by
        rw [pair.1] at ne ⊢
        exact lt_of_le_of_ne (le_of_not_gt (fun h => no ⟨hj,h⟩)) ne
      have e := small_step (by omega) h (second_le j)
      exact ⟨e.1.trans pair.1,e.2.trans pair.2⟩
  exact ⟨_,hle,(keep _ hle le_rfl).1,(keep _ hle le_rfl).2,hgt⟩

/-- Every node of a legal finite arithmetic path is attained by the
greedy sequence. The next term of the infinite witness enforces liveness
even when the move swaps the two leading roles. -/
theorem trace (extend : H1) {L : ℕ} {s u x : ℕ → ℕ}
    (h0 : s 0 = 1) (h1 : u 0 = 2)
    (law : (∀ i ≤ L,
      let legal := fun y : ℕ => s i < y ∧ y ≠ u i ∧
        1 < Nat.gcd y (u i) ∧ Nat.gcd y (s i) = 1 ∧
        ∃ p : ℕ, p.Prime ∧ p ∣ max (u i) y ∧ ¬ p ∣ min (u i) y
      legal (x i) ∧ (∀ y, legal y → x i ≤ y) ∧
      s (i+1) = min (u i) (x i) ∧ u (i+1) = max (u i) (x i))) :
    ∀ k ≤ L + 1, 0 < s k ∧ s k < u k ∧
      ∃ n ≥ 3, second a n = s k ∧ largest a n = u k := by
  intro k hk
  induction k with
  | zero =>
    rw [h0,h1]
    exact ⟨by decide,by decide,3,le_rfl,initial extend⟩
  | succ k ih =>
    obtain ⟨hs,hsu,i,hi,his,hiu⟩ := ih (by omega)
    obtain ⟨j,hj,hjs,hju,hja⟩ := wait_move hi
    have sj := hjs.trans his
    have uj := hju.trans hiu
    have hj3 : 3 ≤ j := hi.trans hj
    have neq := (distinct_top hj3).1
    have hlt : second a j < a j := hjs.symm ▸ hja
    have move := move_step (by omega) hlt neq
    obtain ⟨hg,hc⟩ := valid_a.2.2 j (by omega)
    obtain ⟨hg',hc'⟩ := valid_a.2.2 (j+1) (by omega)
    have live := active hg' hc'
    rw [move.1,move.2] at live
    obtain ⟨⟨hks,hkn,hkg,hkc,hkl⟩,hm,sk,uk⟩ := law k (by omega)
    have eq : x k = a j := by
      apply le_antisymm
      · apply hm
        rw [← sj,← uj]
        exact ⟨hlt,neq,hg,hc,live⟩
      · rw [← sj] at hks hkc
        rw [← uj] at hkn hkg hkl
        exact step_le extend hj3 hks hkn hkg hkc hkl
    rw [sk,uk,eq,← uj]
    refine ⟨lt_min (by omega) (by omega),?_,j+1,by omega,move⟩
    rcases lt_or_gt_of_ne neq with h|h
    · rwa [min_eq_right h.le,max_eq_left h.le]
    · rwa [min_eq_left h.le,max_eq_right h.le]

/-- From one finite certificate obtain two actual maxima. One contains
all primes up to B and the other is coprime to that entire set. -/
theorem two_maxima (extend : H1) (jumps : H2) (B : ℕ) (hb : 1 ≤ B) :
    ∃ i ≥ 3, ∃ j ≥ 3, B < largest a j ∧
      ∀ p : ℕ, p.Prime → p ≤ B → p ∣ largest a i ∧ ¬ p ∣ largest a j := by
  obtain ⟨L,s,u,x,h0,h1,law,⟨k,hk,hku⟩,high⟩ := jumps B
  have path := trace extend h0 h1 law
  obtain ⟨hs,hsu,_⟩ := path L (by omega)
  obtain ⟨_,_,i,hi,_,hui⟩ := path k (by omega)
  obtain ⟨_,_,j,hj,_,huj⟩ := path (L+1) le_rfl
  obtain ⟨⟨_,_,hg,hc,_⟩,hm,_,hu⟩ := law L le_rfl
  have xgt : u L < x L := (Nat.le_mul_of_pos_left _ (show 0 < 2*B by omega)).trans_lt high
  rw [hu,max_eq_right xgt.le] at huj
  have bx : B < x L :=
    (show B ≤ 2*B by omega).trans_lt
      ((Nat.le_mul_of_pos_right _ (hs.trans hsu)).trans_lt high)
  refine ⟨i,hi,j,hj,huj.symm ▸ bx,?_⟩
  intro p hp hpb
  have d : p ∣ s L := by
    apply jump_forces hs hsu hg hc _ high hp hpb
    intro y hy hyg hyc hyl
    apply hm
    rw [max_eq_right hy.le,min_eq_left hy.le]
    exact ⟨hsu.trans hy,hy.ne',hyg,hyc,hyl⟩
  rw [hui,hku,huj]
  refine ⟨d,fun e => hp.not_dvd_one ?_⟩
  rw [← hc]
  exact Nat.dvd_gcd e d

theorem max_mono : Monotone (largest a) := by
  intro i j hij
  apply Finset.sup_le
  intro t ht
  obtain ⟨n,hn,rfl⟩ := mem_image.mp ht
  obtain ⟨hl,hu⟩ := mem_Icc.mp hn
  exact le_sup (f := id) (mem_image_of_mem _ (mem_Icc.mpr ⟨hl,by omega⟩))

/-- An arbitrarily late maximum coprime to m, followed by one which
shares a prime with m. Enlarge the bound by a new prime to escape any
fixed prefix even for the maximum that preceded the jump. -/
theorem return_pair (extend : H1) (jumps : H2) {m : ℕ} (hm : 1 < m) (N : ℕ) :
    ∃ j ≥ N, m < largest a j ∧ Nat.Coprime m (largest a j) ∧
      ∃ i ≥ j, ¬ Nat.Coprime m (largest a i) := by
  obtain ⟨_,_,j,_,hbig,hfree⟩ := two_maxima extend jumps (m + largest a N) (by omega)
  have nj : N ≤ j := by
    by_contra! h
    have := max_mono h.le
    omega
  have cop : Nat.Coprime m (largest a j) := by
    change Nat.gcd m (largest a j) = 1
    by_contra ne
    obtain ⟨q,hq,d⟩ := Nat.exists_prime_and_dvd ne
    have hqm := Nat.le_of_dvd (show 0 < m by omega) (d.trans (Nat.gcd_dvd_left _ _))
    exact (hfree q hq (by omega)).2 (d.trans (Nat.gcd_dvd_right _ _))
  refine ⟨j,nj,by omega,cop,?_⟩
  obtain ⟨r,hr,pr⟩ := Nat.exists_infinite_primes (largest a j + m + 1)
  obtain ⟨i,hi,_,_,_,hfull⟩ := two_maxima extend jumps r pr.pos
  have pos : 0 < largest a i := by
    have h : a 1 ≤ largest a i :=
      le_sup (f := id) (mem_image_of_mem a (mem_Icc.mpr ⟨le_rfl,by omega⟩))
    exact (valid_a.1 1 le_rfl).trans_le h
  have hri := Nat.le_of_dvd pos (hfull r pr le_rfl).1
  have ji : j ≤ i := by
    by_contra! h
    have := max_mono h.le
    omega
  obtain ⟨p,hp,hpm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  have hpb := Nat.le_of_dvd (show 0 < m by omega) hpm
  refine ⟨i,ji,fun e => hp.not_dvd_one ?_⟩
  rw [← e.gcd_eq_one]
  exact Nat.dvd_gcd hpm (hfull p hp (by omega)).1

theorem main : H1 → H2 → OMA.R_oeis_a351496_R1.H2 := by
  intro extend jumps m hm
  rcases hm.eq_or_lt with rfl|hm
  · exact ⟨1,le_rfl,le_antisymm (greedy (by decide : 1 ≤ 1) starts) (valid_a.1 1 le_rfl)⟩
  by_contra nohit
  have miss : ∀ i ≥ 1, a i ≠ m := fun i hi e => nohit ⟨i,hi,e⟩
  obtain ⟨N,hN,large⟩ := eventually_large m
  obtain ⟨j,hj,hsize,hcop,i,hi,hbad⟩ := return_pair extend jumps hm N
  apply hbad
  clear hbad
  induction i, hi using Nat.le_induction with
  | base => exact hcop
  | succ i hi ih =>
    rcases (update (by omega : 1 ≤ i)).2 with h|h
    · rwa [h]
    · have hs : m < second a (i+1) := by rw [h]; exact hsize.trans_le (max_mono hi)
      have hc : Nat.Coprime m (second a (i+1)) := by rwa [h]
      change Nat.gcd m (largest a (i+1)) = 1
      by_contra ne
      have pos := Nat.gcd_pos_of_pos_left (largest a (i+1)) (by omega : 0 < m)
      exact (large (i+1) (by omega)).not_ge (splice (by omega) hm miss hs hc (by omega))

end OMA.R_oeis_a351496_R1_H2_R2
